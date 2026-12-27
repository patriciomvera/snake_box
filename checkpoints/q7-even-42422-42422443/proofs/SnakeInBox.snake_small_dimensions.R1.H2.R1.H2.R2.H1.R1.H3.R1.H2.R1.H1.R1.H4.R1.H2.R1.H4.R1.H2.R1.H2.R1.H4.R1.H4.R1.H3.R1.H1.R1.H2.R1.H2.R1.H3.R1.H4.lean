import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s36407 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227975) (lf 891794094777696276) (lf 57349)) (node (lf 99517413499043) (lf 1144050657881211000) (lf 103362683502652) (lf 99517413499043)) (node (lf 68723839311917) (lf 105560633049152) (lf 68723839311917) (lf 68723839311917)) (node (lf 8389501029) (lf 792708309798223880) (lf 8389501029) (lf 8389501029))) (node (node (lf 79791760605869319544422404) (lf 878307490654584856) (lf 765696604954247194) (lf 79791760605869319544422404)) (node (lf 129205167022243) (lf 6198817663272125448220) (lf 129205167022243) (lf 129205167022243)) (node (lf 96718788228421268019740704) (lf 135799081533452) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1728691) (lf 6051225687487578062860) (lf 1728691) (lf 1728691))) (node (node (lf 117108525703317) (lf 878304193193394216) (lf 103358656905248) (lf 117108525703317)) (node (lf 131403384971407) (lf 7084324430306089467934) (lf 131403384971407) (lf 131403384971407)) (node (lf 135254360342726) (lf 93464394358826) (lf 135254360342726) (lf 135254360342726)) (node (lf 139105067180221) (lf 1071933684510654476) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 18143888187405) (lf 102263910432826) (lf 792726997469364266) (lf 18143888187405)) (node (lf 1564851) (lf 1144006672785473576) (lf 1564851) (lf 1564851)) (node (lf 1099008066820260004) (lf 666607513789169672) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3244315) (lf 8560027918612425900046) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1204363) (lf 3318163) (lf 8560054943508725055508) (lf 1204363)) (node (lf 6912548903) (lf 7822131139562495524888) (lf 6308954180) (lf 6912548903)) (node (lf 103916399599773) (lf 1144031961552699464) (lf 103916399599773) (lf 103916399599773)) (node (lf 69826438291503) (lf 891787498916200456) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 774704907278172292) (lf 774704907143184412) (lf 891797393312874522) (lf 774704907278172292)) (node (lf 59926403964941) (lf 756690504137375772) (lf 59926403964941) (lf 59926403964941)) (node (lf 1630279) (lf 1062947927746248716) (lf 1630279) (lf 1630279)) (node (lf 16980549861) (lf 891789696731185164) (lf 16980549861) (lf 16980549861))) (node (node (lf 10268893331) (lf 878304193461829676) (lf 1062958370958917664) (lf 10268893331)) (node (lf 62125695672361) (lf 9371810767442782191646) (lf 62125695672361) (lf 62125695672361)) (node (lf 12691900403601495359512) (lf 108863664209988) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 70927023841393) (lf 76974404648972) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 846763051944411276) (lf 107215269527616) (lf 1062942977796112426) (lf 846763051944411276)) (node (lf 4362543129) (lf 9297996777246626889772) (lf 4362543129) (lf 4362543129)) (node (lf 9076870068535266164902) (lf 6493947543058389352456) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375401) (lf 792711605648752654) (lf 3375401) (lf 3375401)))) (node (node (node (lf 4630814725) (lf 3342703) (lf 1044916484390289428) (lf 4630814725)) (node (lf 31339370061833) (lf 7084324427007554584600) (lf 1044943972181147718) (lf 31339370061833)) (node (lf 9298023808194401632412) (lf 1144030862041284692) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 70926084202601) (lf 1044909888931430408) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 1155209) (lf 1116978478823964700) (lf 1062934181703303194) (lf 1155209)) (node (lf 130303739125925) (lf 7084333436405832597532) (lf 130303739125925) (lf 130303739125925)) (node (lf 57730333745221) (lf 135799216046094) (lf 57730333745221) (lf 57730333745221)) (node (lf 113643749955258445950943288) (lf 738667313292935180) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 84628054252196339615170568) (lf 837765197531136046) (lf 765702101170208804) (lf 84628054252196339615170568)) (node (lf 12953460909) (lf 6420241649148895789096) (lf 12953460909) (lf 12953460909)) (node (lf 69825364418591) (lf 130853897093214) (lf 69825364418591) (lf 69825364418591)) (node (lf 3326211) (lf 8559955861018387841038) (lf 3326211) (lf 3326211))) (node (node (lf 35736342749213) (lf 138551552344136) (lf 846773493277622320) (lf 35736342749213)) (node (lf 33539064422427) (lf 963864885774172204) (lf 33539064422427) (lf 33539064422427)) (node (lf 66527500738633) (lf 74772696530952) (lf 66527500738633) (lf 66527500738633)) (node (lf 3375413) (lf 1044913185855406094) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9597689991) (lf 3391869) (lf 765696601867157530) (lf 9597689991)) (node (lf 8560118009301034123428) (lf 864774698855563288) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12819325103) (lf 1112466082901360648) (lf 12819325103) (lf 12819325103)) (node (lf 811091) (lf 8781289767206029213708) (lf 811091) (lf 811091))) (node (node (lf 29138736029715) (lf 963857191004717086) (lf 93463052107808) (lf 29138736029715)) (node (lf 8707709974640019669132) (lf 1144000075715379228) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14295916691) (lf 98418102239264) (lf 14295916691) (lf 14295916691)) (node (lf 16980598971) (lf 8707655913298387664908) (lf 16980598971) (lf 16980598971))) (node (node (lf 1270046982769172498) (lf 98965375221812) (lf 90166262267940) (lf 1270046982769172498)) (node (lf 101716973625493) (lf 7896071247040891846696) (lf 101716973625493) (lf 101716973625493)) (node (lf 57731139018789) (lf 630578723212591112) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162383) (lf 846754799298019342) (lf 3162383) (lf 3162383))) (node (node (lf 15235113123) (lf 1135032459752079460) (lf 96765613899824) (lf 15235113123)) (node (lf 9224227823600260169882) (lf 1116988373153153070) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 136355080093864) (lf 6936741458422261956616) (lf 136355080093864) (lf 136355080093864)) (node (lf 3178813) (lf 8781695092272004923406) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 286727) (lf 3391829) (lf 1062930883167911956) (lf 286727)) (node (lf 125905692598437) (lf 6346382606463792283672) (lf 1062952873400926268) (lf 125905692598437)) (node (lf 68723570745373) (lf 9298113881832055013440) (lf 68723570745373) (lf 68723570745373)) (node (lf 130307900350637) (lf 846751503045066760) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 92919001325703) (lf 1026904287253135384) (lf 792718202718519322) (lf 92919001325703)) (node (lf 8633913990596238000266) (lf 6862900449926877265948) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 869299194305118384) (lf 1112485874379390988) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8121131109) (lf 7305604284502109274124) (lf 8121131109) (lf 8121131109))) (node (node (lf 99516339626117) (lf 1026913083346157608) (lf 1062952873400696864) (lf 99516339626117)) (node (lf 8781442908838841073806) (lf 9150359766565317345310) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48934106603593) (lf 98418102403120) (lf 48934106603593) (lf 48934106603593)) (node (lf 16980549821) (lf 8560181039900245147660) (lf 16980549821) (lf 16980549821))) (node (node (lf 10478020867438799962132) (lf 1135009370007896122) (lf 8560081977201117233194) (lf 10478020867438799962132)) (node (lf 1564823) (lf 783720900679024684) (lf 1564823) (lf 1564823)) (node (lf 108203214782563847118798886) (lf 6936642379230459625480) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490077) (lf 6494019603950962294798) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597587) (lf 3391845) (lf 792714904183635988) (lf 1597587)) (node (lf 11342766215) (lf 6346436649659320827928) (lf 8590655556) (lf 11342766215)) (node (lf 106115557138589) (lf 1144039658134208584) (lf 106115557138589) (lf 106115557138589)) (node (lf 140203773485287) (lf 8781541966586139164680) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 148437156880390) (lf 837755301926486044) (lf 1062934181703090202) (lf 148437156880390)) (node (lf 33538393350157) (lf 6420241642551826022428) (lf 33538393350157) (lf 33538393350157)) (node (lf 1468229558448218118) (lf 76974404853772) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 16443547829) (lf 1062926485121400844) (lf 16443547829) (lf 16443547829))) (node (node (lf 10671546515) (lf 954857688331354156) (lf 127550328864800) (lf 10671546515)) (node (lf 11216124826914795126824) (lf 1035914782559502366) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1794203) (lf 16576659524) (lf 1794203) (lf 1794203)) (node (lf 70927023743041) (lf 1062926486464200716) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 34636831121423) (lf 1135014321366990912) (lf 93464797315114) (lf 34636831121423)) (node (lf 8120639513) (lf 864785693971841068) (lf 8120639513) (lf 8120639513)) (node (lf 66527500755045) (lf 693629115311538184) (lf 66527500755045) (lf 66527500755045)) (node (lf 3522857) (lf 8781442890692871716878) (lf 3522857) (lf 3522857)))) (node (node (node (lf 10000375941) (lf 3391859) (lf 891794095985967124) (lf 10000375941)) (node (lf 89464347826474012186542088) (lf 9297933715856727310360) (lf 8781695123058330501190) (lf 89464347826474012186542088)) (node (lf 4362592303) (lf 1144031961552912470) (lf 4362592303) (lf 4362592303)) (node (lf 62129722695729) (lf 5682236762817187397644) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1204243) (lf 1144000076588236828) (lf 8781695098869074690074) (lf 1204243)) (node (lf 103915728511141) (lf 810733699665920028) (lf 103915728511141) (lf 103915728511141)) (node (lf 1794243) (lf 806241100255068180) (lf 1794243) (lf 1794243)) (node (lf 136905708437736) (lf 7305676342096147333132) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 828746454143238280) (lf 954870335063883822) (lf 6936768495413189017636) (lf 828746454143238280)) (node (lf 1482931) (lf 774711499716657192) (lf 1482931) (lf 1482931)) (node (lf 1859683) (lf 630578716770140168) (lf 1859683) (lf 1859683)) (node (lf 3178761) (lf 6051225688587089690638) (lf 3178761) (lf 3178761))) (node (node (lf 1297054836638056472) (lf 116561319690324) (lf 96762929381424) (lf 1297054836638056472)) (node (lf 94905178124558541550665754) (lf 1026915280557473836) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66528037642281) (lf 1071931485487104008) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506485) (lf 891790797853736974) (lf 3506485) (lf 3506485)))) (node (node (node (lf 10134610055) (lf 3359103) (lf 891797393312579610) (lf 10134610055)) (node (lf 8560118009301034107016) (lf 954846689523990552) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 17114325167) (lf 98415418048520) (lf 17114325167) (lf 17114325167)) (node (lf 2056437) (lf 6272559594774731063308) (lf 2056437) (lf 2056437))) (node (node (lf 46732801155093) (lf 107212987826206) (lf 1062942977795899424) (lf 46732801155093)) (node (lf 61026184060971) (lf 1144000075715706908) (lf 61026184060971) (lf 61026184060971)) (node (lf 1744981) (lf 16576610336) (lf 1744981) (lf 1744981)) (node (lf 16846250171) (lf 7305757406889440149516) (lf 16846250171) (lf 16846250171))) (node (node (lf 6862900449933387776138) (lf 1026927929504596020) (lf 90168543969316) (lf 6862900449933387776138)) (node (lf 134702322458773) (lf 1026913080728682536) (lf 134702322458773) (lf 134702322458773)) (node (lf 107598678076773038304034852) (lf 6051171642093026263048) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3293455) (lf 78071634067470) (lf 3293455) (lf 3293455))) (node (node (lf 55528894275619) (lf 126456924340326) (lf 96765613948976) (lf 55528894275619)) (node (lf 35738222026781) (lf 7084387492795500675124) (lf 35738222026781) (lf 35738222026781)) (node (lf 16846266603) (lf 8560054936911655288840) (lf 16846266603) (lf 16846266603)) (node (lf 3375425) (lf 693635708623208468) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1138821) (lf 3490135) (lf 6936714443421567451156) (lf 1138821)) (node (lf 6641602578041397330052) (lf 702645109585575960) (lf 8781695117560772362300) (lf 6641602578041397330052)) (node (lf 95509714830349899516968988) (lf 1135012667536048192) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 130307833233580) (lf 846751505326768136) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1171595) (lf 1116999920173121560) (lf 792718205402873882) (lf 1171595)) (node (lf 33538393350187) (lf 7895918118056491204636) (lf 33538393350187) (lf 33538393350187)) (node (lf 106115490054320) (lf 891811141905858572) (lf 106115490054320) (lf 106115490054320)) (node (lf 8389566549) (lf 8707556834106585333772) (lf 8389566549) (lf 8389566549))) (node (node (lf 7822230220957885309074) (lf 1116999921246863400) (lf 6308790304) (lf 7822230220957885309074)) (node (lf 1450033) (lf 783713204097630238) (lf 1450033) (lf 1450033)) (node (lf 48934106505241) (lf 98418102616112) (lf 48934106505241) (lf 48934106505241)) (node (lf 70927023726687) (lf 76972122898444) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 10537361557) (lf 107215269199936) (lf 846770194340085802) (lf 10537361557)) (node (lf 2023575) (lf 7084360466799689891884) (lf 2023575) (lf 2023575)) (node (lf 131407277777095) (lf 666607517949919240) (lf 131407277777095) (lf 131407277777095)) (node (lf 3277089) (lf 765690008287133710) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1409359877) (lf 3178857) (lf 846758098370002964) (lf 1409359877)) (node (lf 11745419399) (lf 7822176175558769311768) (lf 8590704708) (lf 11745419399)) (node (lf 139101174472861) (lf 136347495825480) (lf 139101174472861) (lf 139101174472861)) (node (lf 139654017663206) (lf 1062924286098604040) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 11745353871) (lf 107212853280796) (lf 8707755000186771390490) (lf 11745353871)) (node (lf 59927477723173) (lf 774704902646890524) (lf 59927477723173) (lf 59927477723173)) (node (lf 126457193447558) (lf 98415820406798) (lf 126457193447558) (lf 126457193447558)) (node (lf 974951) (lf 6493992581253686394892) (lf 974951) (lf 974951))) (node (node (lf 14429642887) (lf 1035935128222482476) (lf 127550328913952) (lf 14429642887)) (node (lf 97318524526761) (lf 954849989938020382) (lf 97318524526761) (lf 97318524526761)) (node (lf 2072795) (lf 130853897093188) (lf 2072795) (lf 2072795)) (node (lf 70926621089857) (lf 6051198666989325418510) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 87421577519247) (lf 117660831105096) (lf 1062942977796325418) (lf 87421577519247)) (node (lf 16711622837) (lf 1026915279751938092) (lf 16711622837) (lf 16711622837)) (node (lf 62129454243913) (lf 8781343808202534502408) (lf 62129454243913) (lf 62129454243913)) (node (lf 3309867) (lf 846754801579950094) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1105927) (lf 3408249) (lf 1062930883168370708) (lf 1105927)) (node (lf 128104447402121) (lf 7822203197156533583896) (lf 130849266450520) (lf 128104447402121)) (node (lf 4228341791) (lf 1144039658134306916) (lf 4228341791) (lf 4228341791)) (node (lf 974965) (lf 6493893502061884063756) (lf 974965) (lf 974965))) (node (node (lf 5570256915) (lf 783713205909569566) (lf 90164517175328) (lf 5570256915)) (node (lf 130304007577741) (lf 7822284264148849655836) (lf 130304007577741) (lf 130304007577741)) (node (lf 1925259) (lf 98416223518740) (lf 1925259) (lf 1925259)) (node (lf 136905708339384) (lf 8707628891700623392780) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 101165338624136) (lf 95666840666158) (lf 8707655926492527198244) (lf 101165338624136)) (node (lf 1482805) (lf 9150359772062875484200) (lf 1482805) (lf 1482805)) (node (lf 15772475619) (lf 6936606350433440595976) (lf 15772475619) (lf 15772475619)) (node (lf 3293449) (lf 693632412504244238) (lf 3293449) (lf 3293449))) (node (node (lf 1297071879269613592) (lf 117657073221718) (lf 1071953475719954480) (lf 1297071879269613592)) (node (lf 103916399583387) (lf 1135001672419770412) (lf 103916399583387) (lf 103916399583387)) (node (lf 108807751488355205353373736) (lf 6936714436824497684488) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3424567) (lf 78071634526222) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13356032135) (lf 3539327) (lf 1071941381091754010) (lf 13356032135)) (node (lf 1342097980676988962) (lf 1134990677303164952) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 35738356162593) (lf 1112519958971924488) (lf 35738356162593) (lf 35738356162593)) (node (lf 2023651) (lf 7305577262904345001996) (lf 2023651) (lf 2023651))) (node (node (lf 83418980840616371656237074) (lf 1135014319085289502) (lf 96761587040288) (lf 83418980840616371656237074)) (node (lf 61026049810447) (lf 6346436652957855711262) (lf 61026049810447) (lf 61026049810447)) (node (lf 12544308436063486623764) (lf 806237802793877540) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 70926889492541) (lf 8707709956493916209164) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 8043618172539877081226) (lf 1144021519816441908) (lf 1071946878650351652) (lf 8043618172539877081226)) (node (lf 9002839869819446395028) (lf 1144006672785145896) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134706081112293) (lf 639585918440816648) (lf 134706081112293) (lf 134706081112293)) (node (lf 3227925) (lf 78073915768846) (lf 3227925) (lf 3227925))) (node (node (lf 55528894341157) (lf 136352529055856) (lf 1062946277673500720) (lf 55528894341157)) (node (lf 68723570860085) (lf 9298023803242437673012) (lf 68723570860085) (lf 68723570860085)) (node (lf 16040943787) (lf 6936768480020026228744) (lf 16040943787) (lf 16040943787)) (node (lf 3506497) (lf 693635712381304852) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1138823) (lf 3162463) (lf 6494019607249497178132) (lf 1138823)) (node (lf 8412526040113556504708) (lf 6420178589958019465240) (lf 1044943972181000260) (lf 8412526040113556504708)) (node (lf 139101174472891) (lf 9372081002112122585152) (lf 139101174472891) (lf 139101174472891)) (node (lf 1957999) (lf 1044909887320522760) (lf 1957999) (lf 1957999))) (node (node (lf 1206988891270258692) (lf 711654512359882780) (lf 846761398649716762) (lf 1206988891270258692)) (node (lf 24741897609229) (lf 9371657643955939688476) (lf 24741897609229) (lf 24741897609229)) (node (lf 5704851525) (lf 76973800620044) (lf 5704851525) (lf 5704851525)) (node (lf 16980582645) (lf 765688905285763084) (lf 16980582645) (lf 16980582645))) (node (node (lf 1237015) (lf 878297596391964716) (lf 8590491680) (lf 1237015)) (node (lf 35737416622121) (lf 864777994706092062) (lf 35737416622121) (lf 35737416622121)) (node (lf 66526426865689) (lf 103366106054716) (lf 66526426865689) (lf 66526426865689)) (node (lf 1148555360443678910) (lf 76974404599820) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 103914386137229) (lf 1026926277485690944) (lf 891806189405896746) (lf 103914386137229)) (node (lf 3825639465) (lf 7822257251347178405932) (lf 3825639465) (lf 3825639465)) (node (lf 131407143297191) (lf 666607520231620616) (lf 131407143297191) (lf 131407143297191)) (node (lf 3195173) (lf 765690010568835086) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483134469) (lf 3211631) (lf 846758102396534804) (lf 2483134469)) (node (lf 1384489) (lf 9150341748868272947224) (lf 1071986461069115460) (lf 1384489)) (node (lf 139100905906333) (lf 1144050653250650184) (lf 139100905906333) (lf 139100905906333)) (node (lf 1144045712696983726) (lf 1062924286098653192) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1171597) (lf 963877533110681628) (lf 1062934181703254042) (lf 1171597)) (node (lf 103915728511147) (lf 9150359765465805717532) (lf 103915728511147) (lf 103915728511147)) (node (lf 40136939708425) (lf 806241099852414990) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023655) (lf 738667310608580620) (lf 2023655) (lf 2023655))) (node (node (lf 48930482233365) (lf 1116999921515298860) (lf 1071984262045827104) (lf 48930482233365)) (node (lf 11879702697) (lf 1116979577060458526) (lf 11879702697) (lf 11879702697)) (node (lf 1745053) (lf 108863664685126) (lf 1745053) (lf 1745053)) (node (lf 3195139) (lf 666610814739972110) (lf 3195139) (lf 3195139))) (node (node (lf 104464276209814) (lf 13087146056) (lf 1062942979138617386) (lf 104464276209814)) (node (lf 12416524441) (lf 7896161321232462676012) (lf 12416524441) (lf 12416524441)) (node (lf 57731273269289) (lf 792708304429383688) (lf 57731273269289) (lf 57731273269289)) (node (lf 3244337) (lf 846754803861651470) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4764803079) (lf 3539321) (lf 1071938082557378580) (lf 4764803079)) (node (lf 128105521160357) (lf 7084387477402337886232) (lf 130850474541144) (lf 128105521160357)) (node (lf 12953575611) (lf 1144050653250650224) (lf 12953575611) (lf 12953575611)) (node (lf 974947) (lf 639588118806249484) (lf 974947) (lf 974947))) (node (node (lf 10403111059) (lf 86870747316254) (lf 1044925280483049504) (lf 10403111059)) (node (lf 130304812884109) (lf 1026906483658915868) (lf 130304812884109) (lf 130304812884109)) (node (lf 892941) (lf 135800021352474) (lf 892941) (lf 892941)) (node (lf 8523833403) (lf 7305703363693911605260) (lf 8523833403) (lf 8523833403))) (node (node (lf 10404224882845128286226) (lf 1135014320159031342) (lf 846766896207855652) (lf 10404224882845128286226)) (node (lf 93091568007182266614972436) (lf 8412526037910170271784) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1876069) (lf 630578720930889736) (lf 1876069) (lf 1876069)) (node (lf 3244301) (lf 693632416530776078) (lf 3244301) (lf 3244301))) (node (node (lf 11476967587) (lf 125353654616164) (lf 96763332198448) (lf 11476967587)) (node (lf 7010609527555859234970) (lf 9372080991117006307372) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 136904835899561) (lf 8560027915313891016712) (lf 136904835899561) (lf 136904835899561)) (node (lf 3359035) (lf 1062927584633536526) (lf 3359035) (lf 3359035)))) (node (node (node (lf 40134926082057) (lf 774702708119928856) (lf 8707601877799440515098) (lf 40134926082057)) (node (lf 102816082665643) (lf 1116976278525575192) (lf 102816082665643) (lf 102816082665643)) (node (lf 70922862469153) (lf 806225706555179020) (lf 70922862469153) (lf 70922862469153)) (node (lf 2056403) (lf 8707529812508821061644) (lf 2056403) (lf 2056403))) (node (node (lf 86321931657363) (lf 878296496611885096) (lf 1044931877552914464) (lf 86321931657363)) (node (lf 131403519221903) (lf 756691603649003550) (lf 131403519221903) (lf 131403519221903)) (node (lf 1761367) (lf 135800692932644) (lf 1761367) (lf 1761367)) (node (lf 14020102025499227553852) (lf 76971720081420) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 33537319477275) (lf 107214866546746) (lf 1071946878650400804) (lf 33537319477275)) (node (lf 1564857) (lf 1035920280788975656) (lf 1564857) (lf 1564857)) (node (lf 1099008067021611234) (lf 8707502788712033533960) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3408153) (lf 738668408778031118) (lf 3408153) (lf 3408153))) (node (node (lf 88255274414894044026257412) (lf 139651063988336) (lf 103360401801276) (lf 88255274414894044026257412)) (node (lf 35738221977645) (lf 864793390553235514) (lf 35738221977645) (lf 35738221977645)) (node (lf 1941613) (lf 792708307516522504) (lf 1941613) (lf 1941613)) (node (lf 3260741) (lf 693635715065659412) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 155653) (lf 3260743) (lf 81369766297620) (lf 155653)) (node (lf 125905692565667) (lf 1144052853146370172) (lf 891816086621175868) (lf 125905692565667)) (node (lf 33538661785629) (lf 1116998268757803072) (lf 33538661785629) (lf 33538661785629)) (node (lf 68726792429613) (lf 846751501300236296) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 9740205152083657170950) (lf 83572212432920) (lf 765696605356900378) (lf 9740205152083657170950)) (node (lf 6862972516324592599178) (lf 6346391615862070296604) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 106115691421873) (lf 806234502648332300) (lf 106115691421873) (lf 106115691421873)) (node (lf 9224480056518695862450) (lf 6272586616372495335436) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 99516071190661) (lf 878307491728326696) (lf 103359999082528) (lf 99516071190661)) (node (lf 131404458745999) (lf 774706002158518302) (lf 131404458745999) (lf 131404458745999)) (node (lf 135254360342678) (lf 93466475036714) (lf 135254360342678) (lf 135254360342678)) (node (lf 16980598973) (lf 76974404435980) (lf 16980598973) (lf 16980598973))) (node (node (lf 33537319477269) (lf 107214866874426) (lf 7305703380186586021930) (lf 33537319477269)) (node (lf 1466535) (lf 6641611587432091074604) (lf 1466535) (lf 1466535)) (node (lf 1099008067021611172) (lf 6051198663690790535176) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3277083) (lf 8707601871202370748430) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1335435) (lf 3342687) (lf 8781415872393642328084) (lf 1335435)) (node (lf 6912598055) (lf 8412426949922274918424) (lf 127550328864836) (lf 6912598055)) (node (lf 139100906021037) (lf 1035953265466703944) (lf 139100906021037) (lf 139100906021037)) (node (lf 1648379043718676526) (lf 891787499318853640) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 1171471) (lf 878296495806578716) (lf 84668301475866) (lf 1171471)) (node (lf 33538393350181) (lf 8412471988117571960860) (lf 33538393350181) (lf 33538393350181)) (node (lf 56630687899719) (lf 1112518859728715788) (lf 56630687899719) (lf 56630687899719)) (node (lf 16980549845) (lf 76971719786508) (lf 16980549845) (lf 16980549845))) (node (node (lf 10671562903) (lf 864785695783780396) (lf 1071965570347876384) (lf 10671562903)) (node (lf 62126769446957) (lf 954849988058873886) (lf 62126769446957) (lf 62126769446957)) (node (lf 12691900403601361141784) (lf 135802974158916) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 70927023841345) (lf 8707908114877520871436) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1302559) (lf 1116998270033264704) (lf 1071950177185071146) (lf 1302559)) (node (lf 8120705081) (lf 9371783753541599313964) (lf 8120705081) (lf 8120705081)) (node (lf 9076870067985174806694) (lf 6936669400828223897608) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408169) (lf 792711606051405838) (lf 3408169) (lf 3408169)))) (node (node (node (lf 9463472261) (lf 3457393) (lf 1062930883168206868) (lf 9463472261)) (node (lf 57727649128457) (lf 774702703623634968) (lf 1062958370959065158) (lf 57727649128457)) (node (lf 9298010295745849426076) (lf 9372081013107238862932) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 62129856913457) (lf 1062924287440945160) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1450125) (lf 1116999920441557020) (lf 1071941381092261914) (lf 1450125)) (node (lf 103915460059277) (lf 783712104586002460) (lf 103915460059277) (lf 103915460059277)) (node (lf 48933166948361) (lf 98415820914702) (lf 48933166948361) (lf 48933166948361)) (node (lf 113643749955258445950812216) (lf 6494019602851450667020) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 84628054252200188107210760) (lf 878307492130979886) (lf 765702102512386084) (lf 84628054252200188107210760)) (node (lf 12953460905) (lf 6641602578033813061672) (lf 12953460905) (lf 12953460905)) (node (lf 192420910907422) (lf 5239505895649074839560) (lf 192420910907422) (lf 192420910907422)) (node (lf 3514795) (lf 8707529813608332689422) (lf 3514795) (lf 3514795))) (node (node (lf 35736342749209) (lf 139651063988296) (lf 8707709976285125509168) (lf 35736342749209)) (node (lf 67624059232283) (lf 9150548925446248644652) (lf 67624059232283) (lf 67624059232283)) (node (lf 66527500738601) (lf 74773099184136) (lf 66527500738601) (lf 66527500738601)) (node (lf 3391797) (lf 1062927584633323534) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10134560903) (lf 3416479) (lf 792718200034033690) (lf 10134560903)) (node (lf 8560081976655523119240) (lf 9150449835259330035736) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12819325087) (lf 98415417753608) (lf 12819325087) (lf 12819325087)) (node (lf 679987) (lf 639588121490604044) (lf 679987) (lf 679987))) (node (node (lf 46732801122323) (lf 1026907585788018718) (lf 93464394285088) (lf 46732801122323)) (node (lf 8707709976289488437388) (lf 9150611967044938924060) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698602707) (lf 12013043744) (lf 14698602707) (lf 14698602707)) (node (lf 17114816747) (lf 8781442889593360089100) (lf 17114816747) (lf 17114816747))) (node (node (lf 102815008792731) (lf 107214463893556) (lf 1044925280483311652) (lf 102815008792731)) (node (lf 103915996881045) (lf 8412580081105698816040) (lf 103915996881045) (lf 103915996881045)) (node (lf 59930162274341) (lf 5460875831733246869512) (lf 59930162274341) (lf 59930162274341)) (node (lf 3211535) (lf 78069889237006) (lf 3211535) (lf 3211535))) (node (node (lf 8338730055520019054755) (lf 1135032463510175844) (lf 1044931877553291312) (lf 8338730055520019054755)) (node (lf 1548349) (lf 1144009971320029230) (lf 1548349) (lf 1548349)) (node (lf 136355080077480) (lf 765686708007419912) (lf 136355080077480) (lf 136355080077480)) (node (lf 3277117) (lf 8781713106670514438158) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 286739) (lf 3490133) (lf 1071938082556870676) (lf 286739)) (node (lf 99517145063557) (lf 6420169582758764707864) (lf 1071960072789884988) (lf 99517145063557)) (node (lf 95507501207548606221221916) (lf 9371900858127027437632) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 139104127639725) (lf 8560136001704948105224) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11342651529) (lf 83572212760600) (lf 792718203121172506) (lf 11342651529)) (node (lf 8633913991695749628042) (lf 7084261378811794538524) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 106115624304824) (lf 846775145632071692) (lf 106115624304824) (lf 106115624304824)) (node (lf 8121131093) (lf 693631314334793740) (lf 8121131093) (lf 8121131093))) (node (node (lf 117110136348821) (lf 1026927928699289640) (lf 103362683437088) (lf 117110136348821)) (node (lf 8781505959783715651726) (lf 7084333437505344225310) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 66526426882133) (lf 135801497747504) (lf 66526426882133) (lf 66526426882133)) (node (lf 16980484285) (lf 8707754992490189996044) (lf 16980484285) (lf 16980484285))) (node (node (lf 10478020867438799912972) (lf 1135014320964337722) (lf 8707655929791062081578) (lf 10478020867438799912972)) (node (lf 2023615) (lf 9150368781461153497132) (lf 2023615) (lf 2023615)) (node (lf 108203214782563847118569510) (lf 666607516205088776) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3178785) (lf 6936741461720796839950) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597603) (lf 3457381) (lf 792714904586289172) (lf 1597603)) (node (lf 15503532199) (lf 6420223625954293252120) (lf 127550328913988) (lf 15503532199)) (node (lf 139101174472885) (lf 126451354222664) (lf 139101174472885) (lf 139101174472885)) (node (lf 131407411994799) (lf 891787501600555016) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 148437157003279) (lf 864776899690758172) (lf 1071941381092048922) (lf 148437157003279)) (node (lf 59927477755949) (lf 6641602571436743295004) (lf 59927477755949) (lf 59927477755949)) (node (lf 127008023044231) (lf 135799082319884) (lf 127008023044231) (lf 127008023044231)) (node (lf 16443416757) (lf 1071933684510359564) (lf 16443416757) (lf 16443416757))) (node (node (lf 14429642899) (lf 954870334929666092) (lf 129749620555808) (lf 14429642899)) (node (lf 11216124835161333678124) (lf 86868935376926) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14698569883) (lf 127555362160708) (lf 14698569883) (lf 14698569883)) (node (lf 70926889590897) (lf 1071933685718958092) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 52229017165839) (lf 1144019867797536832) (lf 1044928579018358826) (lf 52229017165839)) (node (lf 12953526453) (lf 9150449846254446313516) (lf 12953526453) (lf 12953526453)) (node (lf 57731273498697) (lf 693629115714191368) (lf 57731273498697) (lf 57731273498697)) (node (lf 3162411) (lf 792711608333107214) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11074117765) (lf 3424627) (lf 8707754996888236507156) (lf 11074117765)) (node (lf 89464347826477860678582280) (lf 9371720692151699734552) (lf 1044943973791891526) (lf 89464347826477860678582280)) (node (lf 4362592287) (lf 1035953266137808996) (lf 4362592287) (lf 4362592287)) (node (lf 70926084186161) (lf 639588115048153100) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1543675923) (lf 1144021518205829148) (lf 8781713113267584204826) (lf 1543675923)) (node (lf 97318390243469) (lf 7084387479601361141788) (lf 97318390243469) (lf 97318390243469)) (node (lf 1925315) (lf 846775146168942612) (lf 1925315) (lf 1925315)) (node (lf 1121531563521933496) (lf 765688908372852748) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 84122707067016) (lf 1026916381881040942) (lf 792723698934480932) (lf 84122707067016)) (node (lf 1532083) (lf 7822194198753371848744) (lf 1532083) (lf 1532083)) (node (lf 6913040483) (lf 6051162634893771505672) (lf 6913040483) (lf 6913040483)) (node (lf 3211529) (lf 6272586617472006963214) (lf 3211529) (lf 3211529))) (node (node (lf 10625612834976808796184) (lf 1117009268907638868) (lf 96763332034608) (lf 10625612834976808796184)) (node (lf 105016045559979) (lf 9150620983040286703660) (lf 105016045559979) (lf 105016045559979)) (node (lf 62129453998121) (lf 74775380885512) (lf 62129453998121) (lf 62129453998121)) (node (lf 3522869) (lf 8707754993589701623822) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11208351879) (lf 3383707) (lf 84668301180954) (lf 11208351879)) (node (lf 1400875) (lf 1026904284635660312) (lf 1400875) (lf 1400875)) (node (lf 17114325151) (lf 135798813392904) (lf 17114325151) (lf 17114325151)) (node (lf 2007267) (lf 6493920523659648335884) (lf 2007267) (lf 2007267))) (node (node (lf 46732801187861) (lf 1116979578335592478) (lf 1071950177184858144) (lf 46732801187861)) (node (lf 61026184060943) (lf 9298275991627431346204) (lf 61026184060943) (lf 61026184060943)) (node (lf 64327403610181) (lf 130853897093152) (lf 64327403610181) (lf 64327403610181)) (node (lf 16846119099) (lf 846753701665669132) (lf 16846119099) (lf 16846119099))) (node (node (lf 8043492070650799079562) (lf 107214464221236) (lf 90166262431780) (lf 8043492070650799079562)) (node (lf 6936804533563976614036) (lf 1035920280117641256) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 130307766132963) (lf 6272532570977943535624) (lf 130307766132963) (lf 130307766132963)) (node (lf 3326223) (lf 1044913185855111182) (lf 3326223) (lf 3326223))) (node (node (lf 29140078370853) (lf 1117019164512288870) (lf 8781695110963702595632) (lf 29140078370853)) (node (lf 68723839311931) (lf 837768491569725492) (lf 68723839311931) (lf 68723839311931)) (node (lf 15906726059) (lf 8707628889501600137224) (lf 15906726059) (lf 15906726059)) (node (lf 3408193) (lf 6493947549655459119124) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204357) (lf 3211609) (lf 738671707312914452) (lf 1204357)) (node (lf 8412526040113757855906) (lf 702645112269930520) (lf 1062952874743267388) (lf 8412526040113757855906)) (node (lf 106115557187765) (lf 1144019866925006912) (lf 106115557187765) (lf 106115557187765)) (node (lf 138554371817644) (lf 891787497708224520) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 1269899) (lf 1134990678310223896) (lf 846761396904886298) (lf 1269899)) (node (lf 26941055131661) (lf 711654510547943452) (lf 26941055131661) (lf 26941055131661)) (node (lf 1630403) (lf 1112497969007476748) (lf 1630403) (lf 1630403)) (node (lf 8389566517) (lf 8781343810401557757964) (lf 8389566517) (lf 8389566517))) (node (node (lf 7822230218758660702340) (lf 1135014319756378152) (lf 127550328700960) (lf 7822230218758660702340)) (node (lf 26941189365801) (lf 9297942726354516951070) (lf 26941189365801) (lf 26941189365801)) (node (lf 66526426882073) (lf 1044933531652653104) (lf 66526426882073) (lf 66526426882073)) (node (lf 115457138711704186634747966) (lf 1044912086343942156) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 103914386186381) (lf 954868683447631936) (lf 8560136020396645777450) (lf 103914386186381)) (node (lf 9076653869361316282518) (lf 810742495758942252) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 131407277777063) (lf 8559955857719852957704) (lf 131407277777063) (lf 131407277777063)) (node (lf 3293473) (lf 8560054940210190172174) (lf 3293473) (lf 3293473)))) (node (node (node (lf 2483101701) (lf 3309929) (lf 846758099712180244) (lf 2483101701)) (node (lf 15503581351) (lf 8412471985918548705304) (lf 1062977062656868420) (lf 15503581351)) (node (lf 103915996946589) (lf 138546787516488) (lf 103915996946589) (lf 103915996946589)) (node (lf 131407344877742) (lf 1071931485487562760) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 783713206178758790) (lf 954848892238331932) (lf 891797397205205018) (lf 783713206178758790)) (node (lf 59926403915789) (lf 7822194192156302082076) (lf 59926403915789) (lf 59926403915789)) (node (lf 1035945575395639430) (lf 135799215751182) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 974935) (lf 6936714439023520940044) (lf 974935) (lf 974935))) (node (node (lf 7895918115861830975622) (lf 94567329038380) (lf 129749620604960) (lf 7895918115861830975622)) (node (lf 106114751783085) (lf 963857189192777758) (lf 106114751783085) (lf 106114751783085)) (node (lf 1794205) (lf 135805658841156) (lf 1794205) (lf 1794205)) (node (lf 14167680482238421401664) (lf 6272559595874242691086) (lf 14167680482238421401664) (lf 14167680482238421401664))) (node (node (lf 105014032031887) (lf 125353654517832) (lf 1071950177185284138) (lf 105014032031887)) (node (lf 12953526441) (lf 94565516771372) (lf 12953526441) (lf 12953526441)) (node (lf 62129454243881) (lf 693629117995892744) (lf 62129454243881) (lf 62129454243881)) (node (lf 3326251) (lf 8560136005003482988558) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1006706695) (lf 3424633) (lf 1071938082557329428) (lf 1006706695)) (node (lf 101716705222821) (lf 783709905562746904) (lf 1062977062656868440) (lf 101716705222821)) (node (lf 8523341883) (lf 1117019159479058534) (lf 8523341883) (lf 8523341883)) (node (lf 1007733) (lf 6936615359831718608908) (lf 1007733) (lf 1007733))) (node (node (lf 10134659219) (lf 878300893987373086) (lf 891802890870751264) (lf 10134659219)) (node (lf 103915460010125) (lf 864776897878818844) (lf 103915460010125) (lf 103915460010125)) (node (lf 128657491771530) (lf 806241100657721370) (lf 128657491771530) (lf 128657491771530)) (node (lf 2056315) (lf 765688911057207308) (lf 2056315) (lf 2056315))) (node (node (lf 1269787) (lf 107214061568046) (lf 792723702961012772) (lf 1269787)) (node (lf 33538661720085) (lf 9297933724652820332584) (lf 33538661720085) (lf 33538661720085)) (node (lf 15504007331) (lf 630578719186059272) (lf 15504007331) (lf 15504007331)) (node (lf 3326217) (lf 693632413846421518) (lf 3326217) (lf 3326217))) (node (node (lf 1335331) (lf 117660831318102) (lf 96765613735984) (lf 1335331)) (node (lf 138001394393259) (lf 1144008871808729132) (lf 138001394393259) (lf 138001394393259)) (node (lf 136904835916005) (lf 738665110243147784) (lf 136904835916005) (lf 136904835916005)) (node (lf 3473719) (lf 1044913185855569934) (lf 3473719) (lf 3473719)))) (node (node (node (lf 7305658333200028598407) (lf 3309953) (lf 6493992588950267789338) (lf 7305658333200028598407)) (node (lf 1342104577880981547) (lf 1143997876692123672) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 35738221944865) (lf 135798813884424) (lf 35738221944865) (lf 35738221944865)) (node (lf 2023635) (lf 666609716570521612) (lf 2023635) (lf 2023635))) (node (node (lf 83418980840614172431630340) (lf 1144001176099864606) (lf 891809487940616224) (lf 83418980840614172431630340)) (node (lf 97318524510375) (lf 6420223629252828135454) (lf 97318524510375) (lf 97318524510375)) (node (lf 14295916693) (lf 806241101328810020) (lf 14295916693) (lf 14295916693)) (node (lf 14020102025499227619436) (lf 8781496932788888633356) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1286173) (lf 864793392365174842) (lf 90168544133156) (lf 1286173)) (node (lf 9002857884217955877012) (lf 8486529186987256873000) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 130307766132901) (lf 639585919782993928) (lf 130307766132901) (lf 130307766132901)) (node (lf 3277077) (lf 6272631653468280750094) (lf 3277077) (lf 3277077))) (node (node (lf 88253503491431971867082756) (lf 138547794247792) (lf 1071953476928258096) (lf 88253503491431971867082756)) (node (lf 33539064438813) (lf 963869282075738164) (lf 33539064438813) (lf 33539064438813)) (node (lf 15772442795) (lf 792708305771692040) (lf 15772442795) (lf 15772442795)) (node (lf 3547567) (lf 693635712783958036) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204359) (lf 3211615) (lf 6936741465019331723284) (lf 1204359)) (node (lf 8412526040113757855876) (lf 6862900447727854010392) (lf 1062958370958917700) (lf 8412526040113757855876)) (node (lf 103916399665325) (lf 116555749425224) (lf 103916399665325) (lf 103916399665325)) (node (lf 69826572574823) (lf 1062924286098440200) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10537246853) (lf 878288799225069596) (lf 8560136011600552755226) (lf 10537246853)) (node (lf 59926403964965) (lf 6346436651858344083484) (lf 59926403964965) (lf 59926403964965)) (node (lf 6778593349) (lf 135799081992204) (lf 6778593349) (lf 6778593349)) (node (lf 16712114405) (lf 792710503452639244) (lf 16712114405) (lf 16712114405))) (node (node (lf 2080579607) (lf 810742500255236140) (lf 108857557303328) (lf 2080579607)) (node (lf 62125695688745) (lf 864777997390446622) (lf 62125695688745) (lf 62125695688745)) (node (lf 66526426767385) (lf 135802303053884) (lf 66526426767385) (lf 66526426767385)) (node (lf 140204511772862) (lf 1044912086343991308) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 10537312397) (lf 1026927930309902400) (lf 93464394498090) (lf 10537312397)) (node (lf 3825639449) (lf 7896044227642150830124) (lf 3825639449) (lf 3825639449)) (node (lf 9076870068535266394310) (lf 693629111553441800) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227941) (lf 6936768483318561112078) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630618117) (lf 3244399) (lf 891794094777991188) (lf 4630618117)) (node (lf 26940786647049) (lf 9371702677753190219800) (lf 129750962896964) (lf 26940786647049)) (node (lf 7084401006900703232156) (lf 1144052852273938504) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 62129856946281) (lf 1071931485487611912) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11879440521) (lf 1026906486276390940) (lf 1071941381092212762) (lf 11879440521)) (node (lf 130304007577771) (lf 9297933718055750565916) (lf 130304007577771) (lf 130304007577771)) (node (lf 57730333745223) (lf 1112485874513608718) (lf 57730333745223) (lf 57730333745223)) (node (lf 2023639) (lf 738667311011233804) (lf 2023639) (lf 2023639))) (node (node (lf 48929945329673) (lf 1135001673426501676) (lf 1071986461069115424) (lf 48929945329673)) (node (lf 12953460911) (lf 1134993975838375966) (lf 12953460911) (lf 12953460911)) (node (lf 2072733) (lf 135802974634054) (lf 2072733) (lf 2072733)) (node (lf 3219847) (lf 7305577264003856629774) (lf 3219847) (lf 3219847))) (node (node (lf 104464276209806) (lf 136348770959432) (lf 1071950178393374762) (lf 104464276209806)) (node (lf 16711622825) (lf 9150539918246993887276) (lf 16711622825) (lf 16711622825)) (node (lf 66528037642341) (lf 846751500763136008) (lf 66528037642341) (lf 66528037642341)) (node (lf 3260721) (lf 891790796243107854) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1543626759) (lf 3187075) (lf 8781713109969049321492) (lf 1543626759)) (node (lf 128104447385737) (lf 864774696171208728) (lf 1062977062656868446) (lf 128104447385737)) (node (lf 12953575599) (lf 1144052852273938544) (lf 12953575599) (lf 12953575599)) (node (lf 974931) (lf 639588119208902668) (lf 974931) (lf 974931))) (node (node (lf 14161240211) (lf 107212987498526) (lf 1062939679260966944) (lf 14161240211)) (node (lf 6936768500368374268044) (lf 85769423749148) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5839167571) (lf 84670382014490) (lf 5839167571) (lf 5839167571)) (node (lf 17114833147) (lf 792710506137124876) (lf 17114833147) (lf 17114833147))) (node (node (lf 1270031589472165906) (lf 1144021519413788718) (lf 8707709969688055742500) (lf 1270031589472165906)) (node (lf 93091568025196665124454420) (lf 8412553059507934543912) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 55531981545509) (lf 8559919828922833928200) (lf 55531981545509) (lf 55531981545509)) (node (lf 3260685) (lf 738668406630514702) (lf 3260685) (lf 3260685))) (node (node (lf 15235063971) (lf 125357412712548) (lf 1044931877553242160) (lf 15235063971)) (node (lf 9224227824150620029098) (lf 864786790799114286) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 136355080093924) (lf 8707601867903835865096) (lf 136355080093924) (lf 136355080093924)) (node (lf 3391803) (lf 1071934784022495246) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9740061028098481635332) (lf 878300893584719896) (lf 6494019610548032061466) (lf 9740061028098481635332)) (node (lf 102815948431523) (lf 1134990677303492632) (lf 102815948431523) (lf 102815948431523)) (node (lf 96716463925156082222497824) (lf 806229005090111500) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 2056371) (lf 8781316788803793485836) (lf 2056371) (lf 2056371))) (node (node (lf 99516071190675) (lf 783718703467708456) (lf 1062946276330831904) (lf 99516071190675)) (node (lf 131403384971431) (lf 8412471989217083588638) (lf 131403384971431) (lf 131403384971431)) (node (lf 52232775721031) (lf 806241101731463210) (lf 52232775721031) (lf 52232775721031)) (node (lf 14020088513050675347516) (lf 76972122734604) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 15944730714125) (lf 954870335869190202) (lf 1062939680603734052) (lf 15944730714125)) (node (lf 1515687) (lf 9150620980841263448104) (lf 1515687) (lf 1515687)) (node (lf 9003074085041039229092) (lf 8781289765007005958152) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3490073) (lf 7305649321597894688782) (lf 3490073) (lf 3490073))) (node (node (lf 88255274414894044227608580) (lf 1135043454868357240) (lf 1044938474622844988) (lf 88255274414894044227608580)) (node (lf 35738221977629) (lf 9298023806540972556346) (lf 35738221977629) (lf 35738221977629)) (node (lf 68727060930661) (lf 8560081958509419560968) (lf 68727060930661) (lf 68727060930661)) (node (lf 3293509) (lf 738671705165398036) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 286725) (lf 3293511) (lf 81370168950804) (lf 286725)) (node (lf 99517413531813) (lf 1144052856904466556) (lf 103360401965116) (lf 99517413531813)) (node (lf 68723570810925) (lf 1144019866924679232) (lf 68723570810925) (lf 68723570810925)) (node (lf 13429788193594314358828) (lf 7305757404690416893960) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 9740205152083657170948) (lf 107212584845336) (lf 765696607638601754) (lf 9740205152083657170948)) (node (lf 8633859947400709554314) (lf 6420178592157042720796) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 106115557171377) (lf 806237801183264780) (lf 106115557171377) (lf 106115557171377)) (node (lf 2007157) (lf 6493947545257412608012) (lf 2007157) (lf 2007157))) (node (node (lf 117108257235077) (lf 107213658587176) (lf 103360401735712) (lf 117108257235077)) (node (lf 7010555477762724118670) (lf 7822194193255813709854) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1108003719927611542) (lf 1071955129014272042) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16980549869) (lf 891789697939456012) (lf 16980549869) (lf 16980549869))) (node (node (lf 33537319477261) (lf 1116994971498381370) (lf 792726998811541546) (lf 33537319477261)) (node (lf 1466519) (lf 7084333445201925619756) (lf 1466519) (lf 1466519)) (node (lf 1892455) (lf 6272559592575707807752) (lf 1892455) (lf 1892455)) (node (lf 3293467) (lf 8781388847497343172622) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1597579) (lf 3514795) (lf 765693309103718420) (lf 1597579)) (node (lf 11342766243) (lf 711652311524687896) (lf 129749620555844) (lf 11342766243)) (node (lf 139100906021021) (lf 125351842578504) (lf 139100906021021) (lf 139100906021021)) (node (lf 1648386740367253550) (lf 8560181037701221892104) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 1215997190170861574) (lf 783712106397941788) (lf 84668704129050) (lf 1215997190170861574)) (node (lf 26941055082509) (lf 756690506821730332) (lf 26941055082509) (lf 26941055082509)) (node (lf 1468229559387750471) (lf 76974404296716) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 16980549813) (lf 76972122439692) (lf 16980549813) (lf 16980549813))) (node (node (lf 10268893319) (lf 878307491996762156) (lf 108860241657888) (lf 10268893319)) (node (lf 62126769446953) (lf 963857187447832606) (lf 62126769446953) (lf 62126769446953)) (node (lf 1794259) (lf 12013207620) (lf 1794259) (lf 1794259)) (node (lf 70927023808625) (lf 1044912087954685964) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 18144022454287) (lf 1116999922857476160) (lf 93467078852650) (lf 18144022454287)) (node (lf 3825541145) (lf 864785691287486508) (lf 3825541145) (lf 3825541145)) (node (lf 1908841) (lf 693629113969360904) (lf 1908841) (lf 1908841)) (node (lf 3424553) (lf 8560081961807954444302) (lf 3424553) (lf 3424553)))) (node (node (node (lf 10000343173) (lf 3482023) (lf 1071938082557165588) (lf 10000343173)) (node (lf 89464347826477860678582308) (lf 774702706307989528) (lf 108860241805382) (lf 89464347826477860678582308)) (node (lf 9298023808193998979228) (lf 1035945569556414550) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 70926084202545) (lf 1071931486695702536) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 1450121) (lf 1134992877333479452) (lf 84670986043418) (lf 1450121)) (node (lf 130304812884139) (lf 6862999529118679597084) (lf 130304812884139) (lf 130304812884139)) (node (lf 57729259970569) (lf 1071955127135223822) (lf 57729259970569) (lf 57729259970569)) (node (lf 113643491687329514818043960) (lf 6936741460621285212172) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 84122774184073) (lf 95666840338478) (lf 8707628904894762926116) (lf 84122774184073)) (node (lf 434227) (lf 6862963506918730334248) (lf 434227) (lf 434227)) (node (lf 192422991355934) (lf 5460866824533992112136) (lf 192422991355934) (lf 192422991355934)) (node (lf 3547567) (lf 8781316789903305113614) (lf 3547567) (lf 3547567))) (node (node (lf 35736342732825) (lf 1026937272601968724) (lf 846773495559323696) (lf 35736342732825)) (node (lf 34638576050203) (lf 9298122878036193493036) (lf 34638576050203) (lf 34638576050203)) (node (lf 57731139051561) (lf 1044909887320227848) (lf 57731139051561) (lf 57731139051561)) (node (lf 3424565) (lf 1071934784022282254) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11208302727) (lf 3441021) (lf 846761396367786010) (lf 11208302727)) (node (lf 8560118005452542083208) (lf 9298023787849274884120) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 17114325179) (lf 135798813097992) (lf 17114325179) (lf 17114325179)) (node (lf 111830139851395718072385586) (lf 666609712812425228) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 29139004497941) (lf 1035914785042776094) (lf 93464796938272) (lf 29139004497941)) (node (lf 1433647) (lf 1116978477548830748) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 16576446496) (lf 14430134419) (lf 14430134419)) (node (lf 17114816731) (lf 792710508821479436) (lf 17114816731) (lf 17114816731))) (node (node (lf 120409073885339) (lf 954870335466537012) (lf 1062939679261229092) (lf 120409073885339)) (node (lf 134702859460773) (lf 9150449844055423057960) (lf 134702859460773) (lf 134702859460773)) (node (lf 107598678076773038304280612) (lf 5682236760618164142088) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244303) (lf 891790796242812942) (lf 3244303) (lf 3244303))) (node (node (lf 1351717) (lf 1144039659006836836) (lf 1062946276331208752) (lf 1351717)) (node (lf 35738222026805) (lf 1035923579323858990) (lf 35738222026805) (lf 35738222026805)) (node (lf 16040960235) (lf 7305676339897124077576) (lf 16040960235) (lf 16040960235)) (node (lf 3309885) (lf 1062927585975828494) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 1161947396767268868) (lf 3539285) (lf 81372450652180) (lf 1161947396767268868)) (node (lf 125906229469349) (lf 6641530511643681980440) (lf 103362683666492) (lf 125906229469349)) (node (lf 95509714830349899919622172) (lf 1035933474928508992) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 139104127590573) (lf 8707709954294892953608) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 756688309476966532) (lf 107212585173016) (lf 8560081968405024210970) (lf 756688309476966532)) (node (lf 1417261) (lf 711654507863588892) (lf 1417261) (lf 1417261)) (node (lf 106115624304816) (lf 98415686483980) (lf 106115624304816) (lf 106115624304816)) (node (lf 8121131061) (lf 693631314737446924) (lf 8121131061) (lf 8121131061))) (node (node (lf 6641530511650192507012) (lf 1035935127954047016) (lf 108856349327392) (lf 6641530511650192507012)) (node (lf 8781505959783715618958) (lf 783713201413275678) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 48934106603545) (lf 891811144321777712) (lf 48934106603545) (lf 48934106603545)) (node (lf 1139548161054703804) (lf 8781541968785162420236) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 86322065875085) (lf 1144021520219095098) (lf 792727001495896106) (lf 86322065875085)) (node (lf 1368215) (lf 9297942734051098345516) (lf 1368215) (lf 1368215)) (node (lf 131407277777123) (lf 7305577260705321746440) (lf 131407277777123) (lf 131407277777123)) (node (lf 3211553) (lf 765690006542303246) (lf 3211553) (lf 3211553)))) (node (node (node (lf 7158066364012550996100) (lf 3359079) (lf 8781442893991406600212) (lf 7158066364012550996100)) (node (lf 11745419427) (lf 7084306412609045069848) (lf 129749620604996) (lf 11745419427)) (node (lf 106115557073053) (lf 1117019159478976584) (lf 106115557073053) (lf 106115557073053)) (node (lf 140203773485231) (lf 74773099642888) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1215997190170861574) (lf 878307490923020316) (lf 84670985830426) (lf 1215997190170861574)) (node (lf 59926672416781) (lf 6862963500321660567580) (lf 59926672416781) (lf 59926672416781)) (node (lf 126458200121538) (lf 1112470481350590478) (lf 126458200121538) (lf 126458200121538)) (node (lf 991351) (lf 76974404141068) (lf 991351) (lf 991351))) (node (node (lf 10671546503) (lf 1026915282369413164) (lf 130849266401312) (lf 10671546503)) (node (lf 11216124835161333678120) (lf 1116979577060130846) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 16846119067) (lf 135805256138820) (lf 16846119067) (lf 16846119067)) (node (lf 70926889590849) (lf 5682263785514463297550) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 17044242358287) (lf 1144021520621748288) (lf 1062942977796276266) (lf 17044242358287)) (node (lf 12416622761) (lf 9298023798844391161900) (lf 12416622761) (lf 12416622761)) (node (lf 57731273498665) (lf 8559982879317617229832) (lf 57731273498665) (lf 57731273498665)) (node (lf 3195179) (lf 846754799835119630) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11074183301) (lf 3252619) (lf 81370169409556) (lf 11074183301)) (node (lf 92919941079177) (lf 7084333434206809341976) (lf 1062958372301406278) (lf 92919941079177)) (node (lf 8523358271) (lf 9150621013826612281444) (lf 8523358271) (lf 8523358271)) (node (lf 70926084153393) (lf 6051171644292049518604) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 1812111379) (lf 756691608145297438) (lf 1071941382300352538) (lf 1812111379)) (node (lf 130304007577765) (lf 837755297430192156) (lf 130304007577765) (lf 130304007577765)) (node (lf 1925339) (lf 98416223354900) (lf 1925339) (lf 1925339)) (node (lf 136905708437688) (lf 765688908775505932) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 101165338640532) (lf 1026927929101942830) (lf 792723700276658212) (lf 101165338640532)) (node (lf 1466531) (lf 8412490009113151242280) (lf 1466531) (lf 1466531)) (node (lf 15504023779) (lf 6272523563778688778248) (lf 15504023779) (lf 15504023779)) (node (lf 3227913) (lf 6493947546356924235790) (lf 3227913) (lf 3227913))) (node (node (lf 1297071879269629980) (lf 1135023667417153620) (lf 1044931877553078320) (lf 1297071879269629980)) (node (lf 105016045559963) (lf 9298194935630231552044) (lf 105016045559963) (lf 105016045559963)) (node (lf 66527500509225) (lf 6272631650169745866760) (lf 66527500509225) (lf 66527500509225)) (node (lf 3359031) (lf 8781541969884674048014) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355835527) (lf 3408255) (lf 1044919782924877850) (lf 13355835527)) (node (lf 32438747504683) (lf 83570400493592) (lf 32438747504683) (lf 32438747504683)) (node (lf 9371810785588751483038) (lf 135798813605896) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 2007251) (lf 6936642381429482881036) (lf 2007251) (lf 2007251))) (node (node (lf 83417800140907063963435012) (lf 1116999920575774750) (lf 93467078639648) (lf 83417800140907063963435012)) (node (lf 25841409253391) (lf 9372062967922403770396) (lf 25841409253391) (lf 25841409253391)) (node (lf 48933972254741) (lf 12013535264) (lf 48933972254741) (lf 48933972254741)) (node (lf 9372081034554964132026) (lf 846753702068322316) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 8043618172539944263818) (lf 1116999922052169780) (lf 1044925280483475492) (lf 8043618172539944263818)) (node (lf 9002857885867424759972) (lf 92366493515816) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 128108474425509) (lf 6493893499862860808200) (lf 128108474425509) (lf 128108474425509)) (node (lf 3178773) (lf 1062927584633028622) (lf 3178773) (lf 3178773))) (node (node (lf 55528357437477) (lf 1135033563021803622) (lf 1044931879163985968) (lf 55528357437477)) (node (lf 33539064504365) (lf 9297996781644673400884) (lf 33539064504365) (lf 33539064504365)) (node (lf 16040943843) (lf 8781415865796572561416) (lf 16040943843) (lf 16040943843)) (node (lf 3440961) (lf 6936669407425293664276) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335429) (lf 3227993) (lf 738671708655091732) (lf 1335429)) (node (lf 8412490009117514285188) (lf 6198817661073102192664) (lf 108857557303364) (lf 8412490009117514285188)) (node (lf 106115557187757) (lf 9298276011418640646208) (lf 106115557187757) (lf 106115557187757)) (node (lf 1135037413930598572) (lf 74772696825864) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1400971) (lf 1135014318682636312) (lf 7305757414586021543962) (lf 1400971)) (node (lf 59926672416811) (lf 9150296715071022415900) (lf 59926672416811) (lf 59926672416811)) (node (lf 1728707) (lf 76971719942156) (lf 1728707) (lf 1728707)) (node (lf 7852564533) (lf 693631317019148300) (lf 7852564533) (lf 7852564533))) (node (node (lf 7822230220957683957892) (lf 1144021519011135528) (lf 129749620391968) (lf 7822230220957683957892)) (node (lf 35737416622125) (lf 9371729702649489375262) (lf 35737416622125) (lf 35737416622125)) (node (lf 66526426865737) (lf 1062947930162167856) (lf 66526426865737) (lf 66526426865737)) (node (lf 140204578824383) (lf 1062926485121859596) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 10537361549) (lf 954870336271843392) (lf 8707709972986590625834) (lf 10537361549)) (node (lf 1515577) (lf 9297969755648862617644) (lf 1515577) (lf 1515577)) (node (lf 128108608413863) (lf 8707529810309797806088) (lf 128108608413863) (lf 128108608413863)) (node (lf 3326241) (lf 8707628892800135020558) (lf 3326241) (lf 3326241)))) (node (node (node (lf 4630585349) (lf 3195245) (lf 846758100114833428) (lf 4630585349)) (node (lf 15503515783) (lf 8486258962213521129496) (lf 1071984262045827140) (lf 15503515783)) (node (lf 139100905971885) (lf 139646433361992) (lf 139100905971885) (lf 139100905971885)) (node (lf 139654017663150) (lf 74775381344264) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 9597722761) (lf 954870333855924252) (lf 84668704292890) (lf 9597722761)) (node (lf 59927477723149) (lf 7895981168451274506268) (lf 59927477723149) (lf 59927477723149)) (node (lf 48933166964805) (lf 1112479277443743758) (lf 48933166964805) (lf 48933166964805)) (node (lf 2040055) (lf 738667309266403340) (lf 2040055) (lf 2040055))) (node (node (lf 1253401) (lf 107213927350316) (lf 130849266450464) (lf 1253401)) (node (lf 11879702701) (lf 1026907583976079390) (lf 11879702701) (lf 11879702701)) (node (lf 16980336797) (lf 12013535300) (lf 16980336797) (lf 16980336797)) (node (lf 14167680482238152966208) (lf 6493920524759159963662) (lf 14167680482238152966208) (lf 14167680482238152966208))) (node (node (lf 855771350710796430) (lf 125357412614216) (lf 8707908131370195288106) (lf 855771350710796430)) (node (lf 12953526425) (lf 1135001672419442732) (lf 12953526425) (lf 12953526425)) (node (lf 66527500755017) (lf 738665108095631368) (lf 66527500755017) (lf 66527500755017)) (node (lf 3178801) (lf 8707709957593427836942) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1543577607) (lf 3449251) (lf 81372451110932) (lf 1543577607)) (node (lf 128104984289445) (lf 7084360455804573614104) (lf 1071986461069115480) (lf 128104984289445)) (node (lf 4228243487) (lf 1144040757645934694) (lf 4228243487) (lf 4228243487)) (node (lf 958563) (lf 639588117464072204) (lf 958563) (lf 958563))) (node (node (lf 10403094675) (lf 837756401438113822) (lf 90165859352608) (lf 10403094675)) (node (lf 130304812884133) (lf 9150449837458353291292) (lf 130304812884133) (lf 130304812884133)) (node (lf 892997) (lf 846775146571595802) (lf 892997) (lf 892997)) (node (lf 8523849851) (lf 6936768482219049484300) (lf 8523849851) (lf 8523849851))) (node (node (lf 32437673631771) (lf 1116988374428614702) (lf 846766894463025188) (lf 32437673631771)) (node (lf 93091568025198314593337380) (lf 9371720700947792756776) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15772442787) (lf 7305541231908302716936) (lf 15772442787) (lf 15772442787)) (node (lf 3178765) (lf 8707556835206096961550) (lf 3178765) (lf 3178765))) (node (node (lf 2885984291) (lf 1135024766928781398) (lf 891809489148756016) (lf 2885984291)) (node (lf 138001394393243) (lf 9298276000423524368428) (lf 138001394393243) (lf 138001394393243)) (node (lf 128108608659625) (lf 738665111585325064) (lf 128108608659625) (lf 128108608659625)) (node (lf 3506487) (lf 1062927584633487374) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1122313) (lf 702645114081869848) (lf 738675005847797786) (lf 1122313)) (node (lf 1342104577746755618) (lf 954846691403137048) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 70922862567473) (lf 806222408020246540) (lf 70922862567473) (lf 70922862567473)) (node (lf 2023603) (lf 666609716973174796) (lf 2023603) (lf 2023603))) (node (node (lf 83418980840616371454885892) (lf 1144021518340046878) (lf 96762929217568) (lf 83418980840616371454885892)) (node (lf 105015240155307) (lf 6862945487022662680606) (lf 105015240155307) (lf 105015240155307)) (node (lf 16443416725) (lf 98417297096740) (lf 16443416725) (lf 16443416725)) (node (lf 114852675792889672658419772) (lf 846753704350023692) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 18143888236565) (lf 878307492936286266) (lf 1044925280483524644) (lf 18143888236565)) (node (lf 93696104730989123072213014) (lf 1026913081534218280) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 134705812644005) (lf 639585920185647112) (lf 134705812644005) (lf 134705812644005)) (node (lf 3293461) (lf 6493992582353198022670) (lf 3293461) (lf 3293461))) (node (node (lf 88255274414894044227608610) (lf 138551552344176) (lf 891816085010546748) (lf 88255274414894044227608610)) (node (lf 68723570860077) (lf 1135006070465953844) (lf 68723570860077) (lf 68723570860077)) (node (lf 16846250155) (lf 7305703361494888349704) (lf 16846250155) (lf 16846250155)) (node (lf 3178821) (lf 8559982885914686996500) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335431) (lf 3244383) (lf 765693305077186580) (lf 1335431)) (node (lf 1368103) (lf 7084261376612771282968) (lf 1071965570347876420) (lf 1368103)) (node (lf 103916399665309) (lf 1144030862041055304) (lf 103916399665309) (lf 103916399665309)) (node (lf 62129856897071) (lf 1071931485487398920) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 11610988677) (lf 756690508633669660) (lf 8707709964190497603610) (lf 11610988677)) (node (lf 33538124898317) (lf 6420223628153316507676) (lf 33538124898317) (lf 33538124898317)) (node (lf 55531042054213) (lf 98415686696972) (lf 55531042054213) (lf 55531042054213)) (node (lf 16712114389) (lf 846753699786391564) (lf 16712114389) (lf 16712114389))) (node (node (lf 5838675991) (lf 878300894926897196) (lf 108857959956512) (lf 5838675991)) (node (lf 62126769446959) (lf 9150449838557864919070) (lf 62126769446959) (lf 62126769446959)) (node (lf 12691900403601495457864) (lf 103359999082547) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 140204243271870) (lf 1062926485121908748) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 12684861589) (lf 1035935129564659776) (lf 93464797151274) (lf 12684861589)) (node (lf 8120639541) (lf 837764096207568940) (lf 8120639541) (lf 8120639541)) (node (lf 9076870068535266394278) (lf 6051225685288554807304) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260709) (lf 792711604306575374) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2483200005) (lf 3285391) (lf 81369766592532) (lf 2483200005)) (node (lf 57727649128485) (lf 6420241640352802766872) (lf 130850474541124) (lf 57727649128485)) (node (lf 9298023808194401697964) (lf 1117009263874408532) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 70926084202605) (lf 8707908112678497615880) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 1171593) (lf 85771236016156) (lf 84670985994266) (lf 1171593)) (node (lf 103915460059301) (lf 9371720694350722990108) (lf 103915460059301) (lf 103915460059301)) (node (lf 48933166964745) (lf 1112492471583473678) (lf 48933166964745) (lf 48933166964745)) (node (lf 2039929) (lf 8560027917512914272268) (lf 2039929) (lf 2039929))) (node (node (lf 48930482233353) (lf 1135014320024813612) (lf 129750962896928) (lf 48930482233353)) (node (lf 106114751766697) (lf 1144001175227334686) (lf 106114751766697) (lf 106114751766697)) (node (lf 16980287645) (lf 12013535320) (lf 16980287645) (lf 16980287645)) (node (lf 3227907) (lf 666610816082149390) (lf 3227907) (lf 3227907))) (node (node (lf 104464276177038) (lf 136352529055816) (lf 846773491532791856) (lf 104464276177038)) (node (lf 16711622809) (lf 9298113870836938735660) (lf 16711622809) (lf 16711622809)) (node (lf 62129454227529) (lf 74771354353672) (lf 62129454227529) (lf 62129454227529)) (node (lf 3309873) (lf 78071231709198) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2617368583) (lf 3219847) (lf 1071938083765469204) (lf 2617368583)) (node (lf 128105521160329) (lf 7822284261949826400280) (lf 130850474541150) (lf 128105521160329)) (node (lf 12953575583) (lf 9372081032898448162936) (lf 12953575583) (lf 12953575583)) (node (lf 1007715) (lf 8559928838321111941132) (lf 1007715) (lf 1007715))) (node (node (lf 7748434236364146507923) (lf 954849991749959710) (lf 90168543707168) (lf 7748434236364146507923)) (node (lf 8707655931444491223180) (lf 1116978477548503068) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14430150867) (lf 98416626221082) (lf 14430150867) (lf 14430150867)) (node (lf 16980599019) (lf 792710506539778060) (lf 16980599019) (lf 16980599019))) (node (node (lf 1270046982769180699) (lf 878304193998700596) (lf 891802890871013412) (lf 1270046982769180699)) (node (lf 103916265447589) (lf 864783492264230952) (lf 103916265447589) (lf 103916265447589)) (node (lf 59930430971973) (lf 8707493781512778776584) (lf 59930430971973) (lf 59930430971973)) (node (lf 3293453) (lf 765690004797390862) (lf 3293453) (lf 3293453))) (node (node (lf 11476983971) (lf 1117018061242564708) (lf 1062946276331159600) (lf 11476983971)) (node (lf 9224227824150620029082) (lf 1026916379263565870) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1117020816129425576) (lf 738665114269679624) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3440955) (lf 78073916276750) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9740205143286557491204) (lf 837753102903230488) (lf 765696603612069914) (lf 9740205143286557491204)) (node (lf 129205167038635) (lf 1143997876692451352) (lf 129205167038635) (lf 129205167038635)) (node (lf 96718788228421268288241712) (lf 1112473779751305228) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1859795) (lf 666609719254876172) (lf 1859795) (lf 1859795))) (node (node (lf 117108257235091) (lf 878297596123529256) (lf 1071953475719790624) (lf 117108257235091)) (node (lf 105015105904783) (lf 756691606333358110) (lf 105015105904783) (lf 105015105904783)) (node (lf 103367511405016791359471638) (lf 98417699749930) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 14020102025498824900668) (lf 1044912086343778316) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 33537051025429) (lf 1026922978950807610) (lf 1071946879858491428) (lf 33537051025429)) (node (lf 1515671) (lf 1116985074618597416) (lf 1515671) (lf 1515671)) (node (lf 1062977070778040484) (lf 639585922467348488) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3162395) (lf 738668410120208398) (lf 3162395) (lf 3162395))) (node (node (lf 95119098552483) (lf 1135043458626453624) (lf 1062952873400762428) (lf 95119098552483)) (node (lf 68723839311925) (lf 1135009369000837178) (lf 68723839311925) (lf 68723839311925)) (node (lf 62129722662957) (lf 8707655911099364409352) (lf 62129722662957) (lf 62129722662957)) (node (lf 3162439) (lf 792714901499150356) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 155655) (lf 3342663) (lf 1044916484389994516) (lf 155655)) (node (lf 95119098552453) (lf 5829873772398985314328) (lf 1044938474623008828) (lf 95119098552453)) (node (lf 68723570810909) (lf 954868681635692608) (lf 68723570810909) (lf 68723570810909)) (node (lf 139104127639781) (lf 846751502642413576) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 10268778631) (lf 954870333587488792) (lf 792718201376342042) (lf 10268778631)) (node (lf 8633913991695816810634) (lf 6641539521041959993372) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 869299194305118384) (lf 806241099718197260) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8389599349) (lf 693631312992616460) (lf 8389599349) (lf 8389599349))) (node (node (lf 117110136316053) (lf 954870334661230632) (lf 1044938474622779424) (lf 117110136316053)) (node (lf 8781505959783715651750) (lf 774706004842872862) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 135254360244374) (lf 846775148047990832) (lf 135254360244374) (lf 135254360244374)) (node (lf 139104664527037) (lf 891789698342109196) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 33537050976269) (lf 1116999922454822970) (lf 792726999214194730) (lf 33537050976269)) (node (lf 1564839) (lf 783720897994670124) (lf 1564839) (lf 1564839)) (node (lf 61029942616135) (lf 6493920521460625080328) (lf 61029942616135) (lf 61029942616135)) (node (lf 3326235) (lf 738668412804562958) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1335443) (lf 3375461) (lf 792714902841458708) (lf 1335443)) (node (lf 11745435815) (lf 9297870665461944008728) (lf 130849266401348) (lf 11745435815)) (node (lf 106115557138605) (lf 1117018059967332424) (lf 106115557138605) (lf 106115557138605)) (node (lf 13503584177088541540398) (lf 8707754990291166740488) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 148436083138566) (lf 878300893853155356) (lf 1044919782925172762) (lf 148436083138566)) (node (lf 59926672416805) (lf 9150341751067296202780) (lf 59926672416805) (lf 59926672416805)) (node (lf 1468220762355195910) (lf 98415686975500) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 16443547861) (lf 1044912086343483404) (lf 16443547861) (lf 16443547861))) (node (node (lf 14429659287) (lf 107213927022636) (lf 6308954144) (lf 14429659287)) (node (lf 11215908654132681343016) (lf 1026907583170543646) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 2056411) (lf 16576610372) (lf 2056411) (lf 2056411)) (node (lf 70927023808577) (lf 8781713105571002810380) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 52229017165851) (lf 1135012668542779456) (lf 8707755008982864412714) (lf 52229017165851)) (node (lf 8120639529) (lf 7896071249239915102252) (lf 8120639529) (lf 8120639529)) (node (lf 62129454243941) (lf 7305604282303086018568) (lf 62129454243941) (lf 62129454243941)) (node (lf 3457321) (lf 8707655914397899292686) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11074084997) (lf 3539313) (lf 81372450947092) (lf 11074084997)) (node (lf 89464347790445215167578120) (lf 9150359763266782461976) (lf 108860241854534) (lf 89464347790445215167578120)) (node (lf 4362592315) (lf 1117010363386036310) (lf 4362592315) (lf 4362592315)) (node (lf 70926084186217) (lf 5460875833932270125068) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 96766553849992) (lf 1135014318951071772) (lf 8707908122574102265882) (lf 96766553849992)) (node (lf 130303739125901) (lf 7084360458003596869660) (lf 130303739125901) (lf 130303739125901)) (node (lf 57730333745161) (lf 98416223059988) (lf 57730333745161) (lf 57730333745161)) (node (lf 136905641238713) (lf 765688907030675468) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 101715094446217) (lf 107214061240366) (lf 765702105196740644) (lf 101715094446217)) (node (lf 483379) (lf 7084324435803647606824) (lf 483379) (lf 483379)) (node (lf 1576329145188270110) (lf 5682227753418909384712) (lf 1576329145188270110) (lf 1576329145188270110)) (node (lf 3383707) (lf 693632410088325134) (lf 3383707) (lf 3383707))) (node (node (lf 10625612834976808796184) (lf 1026937276360065108) (lf 891809487940780080) (lf 10625612834976808796184)) (node (lf 94905178124558541550665770) (lf 8486529189186280128556) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66528037642313) (lf 1062924286098145288) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473717) (lf 78073916063758) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13355786375) (lf 3539325) (lf 84666959003674) (lf 13355786375)) (node (lf 8560118009301034123400) (lf 9371810764144247308312) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12819226783) (lf 806241099449761800) (lf 12819226783) (lf 12819226783)) (node (lf 2023669) (lf 6051198665889813790732) (lf 2023669) (lf 2023669))) (node (node (lf 46731190542357) (lf 86870747643934) (lf 1044928579017981984) (lf 46731190542357)) (node (lf 26941189349391) (lf 1134992876326748188) (lf 26941189349391) (lf 26941189349391)) (node (lf 8043744303020015894674) (lf 12013207584) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17114816699) (lf 846753700323491852) (lf 17114816699) (lf 17114816699))) (node (node (lf 120409073901723) (lf 1026919680415924276) (lf 1071946878650187812) (lf 120409073901723)) (node (lf 134702859460757) (lf 963862685005971496) (lf 134702859460757) (lf 134702859460757)) (node (lf 107598382910851810972958756) (lf 639585916024897544) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3260687) (lf 78071231414286) (lf 3260687) (lf 3260687))) (node (node (lf 29139809902627) (lf 1144039662764933220) (lf 1071953475720167472) (lf 29139809902627)) (node (lf 35738222026797) (lf 1144009971320356910) (lf 35738222026797) (lf 35738222026797)) (node (lf 15906726115) (lf 765686709349597192) (lf 15906726115) (lf 15906726115)) (node (lf 3350935) (lf 1071934785230585870) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1106053) (lf 3359063) (lf 6272631656766815633428) (lf 1106053)) (node (lf 125906229502117) (lf 7084252369413516525592) (lf 1062952873400975420) (lf 125906229502117)) (node (lf 95509714816837451367415836) (lf 1116998268758130752) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 138554371817700) (lf 8781496930589865377800) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1155211) (lf 1116976279800709144) (lf 8707655920994969059354) (lf 1155211)) (node (lf 26941055131685) (lf 7822131141761518780444) (lf 26941055131685) (lf 26941055131685)) (node (lf 106115624272048) (lf 135799081828364) (lf 106115624272048) (lf 106115624272048)) (node (lf 8389566565) (lf 8559982881516640485388) (lf 8389566565) (lf 8389566565))) (node (node (lf 7822122132367603810436) (lf 107213658914856) (lf 5906137120) (lf 7822122132367603810436)) (node (lf 8781505959233624260750) (lf 7895990176750040891422) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 66526426882121) (lf 98418102566960) (lf 66526426882121) (lf 66526426882121)) (node (lf 2089087) (lf 891789700623810572) (lf 2089087) (lf 2089087))) (node (node (lf 103914386186389) (lf 105562444988480) (lf 846770192997908522) (lf 103914386186389)) (node (lf 2023591) (lf 6862999537914772619308) (lf 2023591) (lf 2023591)) (node (lf 128108608643271) (lf 666607517547266056) (lf 128108608643271) (lf 128108608643271)) (node (lf 3244321) (lf 765690007884480526) (lf 3244321) (lf 3244321)))) (node (node (node (lf 872488965) (lf 3408231) (lf 792714906867990548) (lf 872488965)) (node (lf 15503515811) (lf 756688305114120216) (lf 130849266450500) (lf 15503515811)) (node (lf 139101174472877) (lf 1144040757645852744) (lf 139101174472877) (lf 139101174472877)) (node (lf 140203773452463) (lf 1044909887320686600) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10671480967) (lf 85771235688476) (lf 891797394923503642) (lf 10671480967)) (node (lf 33538124849165) (lf 7084324429206577840156) (lf 33538124849165) (lf 33538124849165)) (node (lf 117661100425350) (lf 806229005224329230) (lf 117661100425350) (lf 117661100425350)) (node (lf 1040503) (lf 6272631652368769122316) (lf 1040503) (lf 1040503))) (node (node (lf 14429708439) (lf 1026927928967725100) (lf 8590655520) (lf 14429708439)) (node (lf 11216124835161333661736) (lf 1144001175227007006) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1794261) (lf 129754385449028) (lf 1794261) (lf 1794261)) (node (lf 70926889525313) (lf 666610812324053006) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 52228882915343) (lf 116561319460936) (lf 1071950177185234986) (lf 52228882915343)) (node (lf 12416622745) (lf 9371810775139363586092) (lf 12416622745) (lf 12416622745)) (node (lf 66528037642343) (lf 8707556831907562078216) (lf 66528037642343) (lf 66528037642343)) (node (lf 3244331) (lf 846754801177296910) (lf 3244331) (lf 3244331)))) (node (node (node (lf 738671712145571973) (lf 3375481) (lf 1044916484390453268) (lf 738671712145571973)) (node (lf 128104447402149) (lf 783709902878392344) (lf 129749620605016) (lf 128104447402149)) (node (lf 4228341807) (lf 1117018059967430756) (lf 4228341807) (lf 4228341807)) (node (lf 111225898279995991999184944) (lf 6272532573176966791180) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 1812127763) (lf 774706006654812190) (lf 792723697592205344) (lf 1812127763)) (node (lf 130304812916909) (lf 864776895194464284) (lf 130304812916909) (lf 130304812916909)) (node (lf 1794187) (lf 135799618699284) (lf 1794187) (lf 1794187)) (node (lf 1121531563521933496) (lf 8560054939110678544396) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 101165338640520) (lf 1035935128356700206) (lf 792723700679311396) (lf 101165338640520)) (node (lf 1466515) (lf 774711502401011752) (lf 1466515) (lf 1466515)) (node (lf 15369789603) (lf 6493884492663606050824) (lf 15369789603) (lf 15369789603)) (node (lf 3260681) (lf 6936669404126758780942) (lf 3260681) (lf 3260681))) (node (node (lf 1297071879269629976) (lf 1144030866671910996) (lf 1062946276330995760) (lf 1297071879269629976)) (node (lf 138001528627387) (lf 1116987273641852972) (lf 138001528627387) (lf 138001528627387)) (node (lf 108807456308923179341512744) (lf 6493992579054663139336) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3408183) (lf 891790800135438350) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13355901063) (lf 3441023) (lf 1062934181702795290) (lf 13355901063)) (node (lf 10994520702001000833058) (lf 1116976278525247512) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 1581121) (lf 1112516660436992008) (lf 1581121) (lf 1581121)) (node (lf 2007219) (lf 666609715228344332) (lf 2007219) (lf 2007219))) (node (node (lf 83418980732527781374738436) (lf 1134993976845107230) (lf 846773490995822624) (lf 83418980732527781374738436)) (node (lf 34637770743823) (lf 9372080982320913285148) (lf 34637770743823) (lf 34637770743823)) (node (lf 12544308436063486623812) (lf 16576938016) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2072701) (lf 8560136003903971360780) (lf 2072701) (lf 2072701))) (node (node (lf 8043618171440365453450) (lf 1135014320561684532) (lf 1062939679261392932) (lf 8043618171440365453450)) (node (lf 9002857885867424759956) (lf 1116985074618269736) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 130307497681061) (lf 6936615357632695353352) (lf 130307497681061) (lf 130307497681061)) (node (lf 3195157) (lf 1071934784021987342) (lf 3195157) (lf 3195157))) (node (node (lf 55528894308389) (lf 136348770959472) (lf 8781713125362212110384) (lf 55528894308389)) (node (lf 33539064504349) (lf 7822284277342989189172) (lf 33539064504349) (lf 33539064504349)) (node (lf 16846282987) (lf 765686712033951752) (lf 16846282987) (lf 16846282987)) (node (lf 3473729) (lf 693635711039127572) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1597573) (lf 3277145) (lf 8781388850795878055956) (lf 1597573)) (node (lf 8412526037914533249156) (lf 6346391613663047041048) (lf 108857959956548) (lf 8412526037914533249156)) (node (lf 106115557187741) (lf 9372062987713613070400) (lf 106115557187741) (lf 106115557187741)) (node (lf 138554371768492) (lf 74773099479048) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 1155085) (lf 1144021517937393688) (lf 846761398247063578) (lf 1155085)) (node (lf 33538124898341) (lf 9297870667660967264284) (lf 33538124898341) (lf 33538124898341)) (node (lf 1859779) (lf 98415686647820) (lf 1859779) (lf 1859779)) (node (lf 7852433461) (lf 738667307118886924) (lf 7852433461) (lf 7852433461))) (node (node (lf 7822230220957885309060) (lf 783720902490964012) (lf 130849266237472) (lf 7822230220957885309060)) (node (lf 62125695688749) (lf 7084387480700872769566) (lf 62125695688749) (lf 62125695688749)) (node (lf 48933972287513) (lf 1071955129416925232) (lf 48933972287513) (lf 48933972287513)) (node (lf 140204511772910) (lf 1071933684510818316) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 12684861595) (lf 963877535526600768) (lf 846770197024440362) (lf 12684861595)) (node (lf 4362543157) (lf 7084387488397454164012) (lf 4362543157) (lf 4362543157)) (node (lf 131407143526599) (lf 8781316786604770230280) (lf 131407143526599) (lf 131407143526599)) (node (lf 3178789) (lf 8781415869095107444750) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409392645) (lf 3162479) (lf 8781496937186935144468) (lf 1409392645)) (node (lf 8486285992611741450374) (lf 756688307798474776) (lf 127551939608644) (lf 8486285992611741450374)) (node (lf 139100905971869) (lf 1135043453861691464) (lf 139100905971869) (lf 139100905971869)) (node (lf 139654017630382) (lf 1044909887320735752) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 11879440525) (lf 963856091493089308) (lf 1044919782925336602) (lf 11879440525)) (node (lf 97318390292645) (lf 774704905331245084) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729259987013) (lf 806237801317482510) (lf 57729259987013) (lf 57729259987013)) (node (lf 2089207) (lf 7305649320498383061004) (lf 2089207) (lf 2089207))) (node (node (lf 18143619751945) (lf 1116987274916986924) (lf 1062977062656868384) (lf 18143619751945)) (node (lf 106114751783081) (lf 9298194927933650157598) (lf 106114751783081) (lf 106114751783081)) (node (lf 2072789) (lf 16576938052) (lf 2072789) (lf 2072789)) (node (lf 3162371) (lf 6936642382528994508814) (lf 3162371) (lf 3162371))) (node (node (lf 87421510402190) (lf 9329049672) (lf 8781695107665167712298) (lf 87421510402190)) (node (lf 16711688377) (lf 1144008871808401452) (lf 16711688377) (lf 16711688377)) (node (lf 66527500754985) (lf 765686706262507528) (lf 66527500754985) (lf 66527500754985)) (node (lf 3211569) (lf 8781496933888400261134) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2617319431) (lf 3473785) (lf 1062930883168419860) (lf 2617319431)) (node (lf 101716168319113) (lf 810731500642664472) (lf 129750962896984) (lf 101716168319113)) (node (lf 8523341871) (lf 1135043453861691504) (lf 8523341871) (lf 8523341871)) (node (lf 958515) (lf 7305550241306580729868) (lf 958515) (lf 958515))) (node (node (lf 14161191059) (lf 864777999202385950) (lf 90166262005792) (lf 14161191059)) (node (lf 130303739076749) (lf 9298023790048298139676) (lf 130303739076749) (lf 130303739076749)) (node (lf 565261) (lf 98416626008090) (lf 565261) (lf 565261)) (node (lf 8389615675) (lf 792710504794947596) (lf 8389615675) (lf 8389615675))) (node (node (lf 32437673615379) (lf 1116999921649516590) (lf 846766895805202468) (lf 32437673615379)) (node (lf 93091568025198314593337364) (lf 783718698971414568) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8634112179769926238370) (lf 630578720528236552) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3195149) (lf 8781343811501069385742) (lf 3195149) (lf 3195149))) (node (node (lf 11208532131) (lf 1035953267949748324) (lf 891809491833110576) (lf 11208532131)) (node (lf 105015911211163) (lf 9372062976718496792620) (lf 105015911211163) (lf 105015911211163)) (node (lf 136904835915945) (lf 738665111987978248) (lf 136904835915945) (lf 136904835915945)) (node (lf 3522871) (lf 1071934784022446094) (lf 3522871) (lf 3522871)))) (node (node (node (lf 22541666164743) (lf 878287699444989976) (lf 738675007189975066) (lf 22541666164743)) (node (lf 1342104577880973346) (lf 963853890657894424) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 70922862567457) (lf 1112467182681440268) (lf 70922862567457) (lf 70922862567457)) (node (lf 2056419) (lf 8559955859918876213260) (lf 2056419) (lf 2056419))) (node (node (lf 83418980840616371656237060) (lf 774711504212951080) (lf 96763331870752) (lf 83418980840616371656237060)) (node (lf 131403519221931) (lf 7084306415907579953182) (lf 131403519221931) (lf 131403519221931)) (node (lf 134154714497172) (lf 135800692441124) (lf 134154714497172) (lf 134154714497172)) (node (lf 14020102025499227619388) (lf 891789696731480076) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 18143888236557) (lf 102263910105146) (lf 1062939679261442084) (lf 18143888236557)) (node (lf 1515699) (lf 9150611973642008690728) (lf 1515699) (lf 1515699)) (node (lf 134706081079461) (lf 8559928836122088685576) (lf 134706081079461) (lf 134706081079461)) (node (lf 3375385) (lf 6936714440123032567822) (lf 3375385) (lf 3375385))) (node (node (lf 88255274378863047984037892) (lf 139647305891952) (lf 103359999148092) (lf 88255274378863047984037892)) (node (lf 68723570860061) (lf 1144013269854912564) (lf 68723570860061) (lf 68723570860061)) (node (lf 9224444023324234498218) (lf 792708307113869320) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3195205) (lf 8781343814799604269076) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597575) (lf 3277151) (lf 765693306419363860) (lf 1597575)) (node (lf 3154452519) (lf 711652308840333336) (lf 108860241657924) (lf 3154452519)) (node (lf 139100906021045) (lf 117655261069384) (lf 139100906021045) (lf 139100906021045)) (node (lf 69826572574767) (lf 74775381180424) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 11611119757) (lf 878294296783290396) (lf 846761400931418138) (lf 11611119757)) (node (lf 59927477723179) (lf 7084306414808068325404) (lf 59927477723179) (lf 59927477723179)) (node (lf 11953940565910847266820) (lf 135799082041356) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 16712114357) (lf 76970377609228) (lf 16712114357) (lf 16712114357))) (node (node (lf 5838725143) (lf 837764098019508268) (lf 1044943972181000224) (lf 5838725143)) (node (lf 35737416605737) (lf 9298023791147809767454) (lf 35737416605737) (lf 35737416605737)) (node (lf 12691760790363645214744) (lf 103362079686716) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 70927023841401) (lf 1071933684510867468) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 12684861581) (lf 105562445316160) (lf 1044928579018194986) (lf 12684861581)) (node (lf 4362543145) (lf 9150422824656682041388) (lf 4362543145) (lf 4362543145)) (node (lf 9076843046387410583718) (lf 6272586614173472079880) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3309861) (lf 7305703364793423233038) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630683653) (lf 3309935) (lf 81370169245716) (lf 4630683653)) (node (lf 57727112224777) (lf 6862963498122637312024) (lf 108857960104006) (lf 57727112224777)) (node (lf 9298023808194401697948) (lf 1135023662652325972) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 62129856946225) (lf 8781695088973470040072) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1450127) (lf 107212853608476) (lf 1044919782925385754) (lf 1450127)) (node (lf 95119232770189) (lf 6641611578635998052380) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729259986953) (lf 98415820701710) (lf 57729259986953) (lf 57729259986953)) (node (lf 70926621024345) (lf 8707601870102859120652) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 84628054252200188107210772) (lf 1144021519279570988) (lf 6494019616045590200356) (lf 84628054252200188107210772)) (node (lf 11879686313) (lf 9372080983420424912926) (lf 11879686313) (lf 11879686313)) (node (lf 138553096568988) (lf 16576938072) (lf 138553096568988) (lf 138553096568988)) (node (lf 3318163) (lf 666610816484802574) (lf 3318163) (lf 3318163))) (node (node (lf 18144022470681) (lf 138547794247752) (lf 846773492874969136) (lf 18144022470681)) (node (lf 1531963) (lf 9371900847131911159852) (lf 1531963) (lf 1531963)) (node (lf 62129454227497) (lf 891787497707929608) (lf 62129454227497) (lf 62129454227497)) (node (lf 3326257) (lf 78071634362382) (lf 3326257) (lf 3326257)))) (node (node (node (lf 4764852231) (lf 3375485) (lf 738675003700281370) (lf 4764852231)) (node (lf 6789194545579406164104) (lf 7896071238244798824472) (lf 1071986462277091436) (lf 6789194545579406164104)) (node (lf 17114341567) (lf 806221308240166920) (lf 17114341567) (lf 17114341567)) (node (lf 1007699) (lf 8707502790911056789516) (lf 1007699) (lf 1007699))) (node (node (lf 1220629) (lf 954870333990141982) (lf 792726996127137824) (lf 1220629)) (node (lf 8707709976289488486540) (lf 1134992876326420508) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698586323) (lf 1112519960179884058) (lf 14698586323) (lf 14698586323)) (node (lf 16980599003) (lf 8560081960708442816524) (lf 16980599003) (lf 16980599003))) (node (node (lf 1270046982634954770) (lf 878307492533633076) (lf 90165859614756) (lf 1270046982634954770)) (node (lf 103916265447573) (lf 7822284270745919422504) (lf 103916265447573) (lf 103916265447573)) (node (lf 59930430971941) (lf 8781280757807751200776) (lf 59930430971941) (lf 59930430971941)) (node (lf 3326221) (lf 792711602964267022) (lf 3326221) (lf 3326221))) (node (node (lf 15235080355) (lf 1117018065000661092) (lf 1071953475720118320) (lf 15235080355)) (node (lf 9224218816401005428890) (lf 95665028399150) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 128108541542568) (lf 6494019600652427411464) (lf 128108541542568) (lf 128108541542568)) (node (lf 3522875) (lf 8707908115977032499214) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9740205152082650513412) (lf 878304192119652376) (lf 7305676349792728727578) (lf 9740205152082650513412)) (node (lf 129204361715875) (lf 9372080980121890029592) (lf 129204361715875) (lf 129204361715875)) (node (lf 96718788228421268288241696) (lf 98415686189068) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1859763) (lf 693631310576697356) (lf 1859763) (lf 1859763))) (node (node (lf 99516339658901) (lf 837761898996252712) (lf 96765613572128) (lf 99516339658901)) (node (lf 131404458746027) (lf 6420241643651337650206) (lf 131404458746027) (lf 131404458746027)) (node (lf 118211661586583) (lf 135801095094314) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980599021) (lf 1062926485121695756) (lf 16980599021) (lf 16980599021))) (node (node (lf 33537051025421) (lf 1035935129162006586) (lf 6936768498711723900970) (lf 33537051025421)) (node (lf 2023609) (lf 1134999473396514856) (lf 2023609) (lf 2023609)) (node (lf 1099005867797004452) (lf 5682263782215928414216) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3195163) (lf 738668410522861582) (lf 3195163) (lf 3195163))) (node (node (lf 99517145063587) (lf 1144050654123114616) (lf 1071960072789721148) (lf 99517145063587)) (node (lf 35738221912093) (lf 1144016568389795898) (lf 35738221912093) (lf 35738221912093)) (node (lf 68727060930605) (lf 8781442887394336833544) (lf 68727060930605) (lf 68727060930605)) (node (lf 3211591) (lf 81368424120340) (lf 3211591) (lf 3211591)))))))
set_option maxRecDepth 524288 in
private def p36407 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x134a9bfc22124c51c6e1dc814e87b304ac281436d8d6e119438d42018696106c1b7836d07b2013410080d500594df636a86af0e42187c3895377869203fc1d7836ea64b024c04a834b26ed4bb64c4872d130926ae9769325134e1c7c4d553258e4e1cb45015305a64a4c125afc2ed16bd4dee053937980fa1d863b0885b0e914dde23183d8a6eb117c24448ef91de23429b9c07f26cf21343a646d18d6a1b429aec305046618c2994c08f10d63a6c479c4d721e123be467826d11a921ae9b3886b11e6123420c842f263e4d7c29d8093011e025444c88d1119e23541368ec302ee41ea435c86b012602440db88ee906b217441a48f3a63a23ca94ec6b525394a7e049809501224d72479d29f26e64d549b388f30e52239a94fd31d26ea21ac9b9929f2646224a94fd37526de4d5435b936726524a7c4755375a63a21ac9ba88efa6ce23ba9bad355263a1adc9b89367265223aa9b9d36711ad4dc61de929c93ef1c7c4fb49ff93fe1c844f7486ba6ce21aa9b7c08f00220064048808d018d21ae9aa931d10d6235c47387210e5623cc475936d88be0edc247531f812a024422d931e87930d1c0aa83c8a6d70d1c1e4536986fa0de40da535f812602449af486ba63a4d54397936711cd21a64358868a6cf024c0489367211606947d15367812602440d381ab1e994d9600880190d3a1b341dd808ca6c706bc0ad53618712123a3fbc85d0fed4c8622d9320a6bf1174247837d03694d76233830526b70e340da5359900221343b25357814e001c0ad5355811e4d4e772935189ae474a9a7cf5905ce42123e2c8550f894d3607483568fb321ac3ec534b888e11244a05349844e0c141bc8260a68f024c048808f1d4a39fc0d78e4aa68b0254049841f25914d0e115859ea673116c99c534191821c94464533f9ffe39bc0bb8feea67b39ec7fbc1771fed4cee2b58682a673089c19b8304a66f1ad42ec86caa5f31ad497c53358772022c0a4533388ba123a98dc4690c654a4e1ba92930f411f2e232931a8e8b1d143e54357868a0d5a998c6b70db61c5a993c093011e4c9c9988e7502ee3fca998c093012206ac0d38f2c9013218c404532f91561cc445e49f78e5627da996c3c111a94cae1a4842b07561a941b7532991ae1cc44735327812602447978fe9a00a06bc7f45325a64a1cb4395899ea64b27cc39889a6a647070c98e88eea62b0e9c35693148f4f21143d349338e5624ca990c09501220cec98fc48f06f60c1298ec093012206da98dc09501260d2c37383e0a633231439588bca62f1fb4429c85510a50dce1a48372a6070254049834b26054c5612586c526271e9c4228856a6230d241d5836e9fdb05dc7f6530f874e1ab41a2868d03d61b141aa81bb8f8621420dbc1b7071206ea986c4d71ffd4c2e8369067096e41a2984c75710ba1e32983c45f091d4c164d189fb0e5e27ba981c45907b14c0635a869b0f9a0dec36552ff8d6a1a7c1d886ca901f203c3bb47cd8a9a167a3e1c8630f851c6e373871a8e8f1d1c3e68374a5fb1fb43d2c8550f4920b6435882ca5f70dd49498776a5f31a643654843908a210a97bc6a906e11dee10885808b171acc30e84a30b151d0e3a1877aa5eb0d2c35b86e70d05246e48d81ed03d6259a48dc92d03de246a979c34906d90dc61a48370a5d3025404792e925e34bbc8c582b31d854bbe14c829b1dc14bb64fd89ff0e46268a8bfc2b522fd4bae227826d0dae0f1e1a383c6a5d3025404792e7a2a23ac489fc2a1227d4b9626c8e1a901f21ac407430b8db61c62184c309070e0c2a971c5eb25c302540ec8284a5bf1fe43b9c83d0ee54b7626e84f6a5b714a40b5436b86920daa964c34b0dc20f7a5b2c6bb024e13742814b6186960f625afc44909020dd494987e88b071ad4964457d8d7208bc2a9859c89232d945b0850b16bd05462be866b0b05052e0a8837d029512362488379091909961dc814f071a099262bcc0f18ae1c8c62c52d988be1c6a96bc3b904cd20ce3fd85cf0e7f1cfc41952d5870e1222969c3b70da112c624984b0a5a31ad41dd86d0a59b4b341c4871c8c531ae400b80110c52134c372871aa59f049c0a752cd8d6e140c33c871684d308ac2d0426384c60dec13446cf87761b3a965c3bd0da14b261de86cea58f08cc2a6859ca58b1a6c36452c38eae21743db52a3897e4a8a960c85b0f551eb617b86328e771cec3d68270a57f0eac24552bd834a4aee02f80a6a57300cc11f807e8f631cfc3d852b78bca134a3cfc8210f3d4ad62f28610a56749f413852b190ba1eb2957c05301514ab678c84d724514aae02f92a985d602a2953c0a924fb49f43d652a5808208ec25c92a380b201fa950c2e904e14a7e1dd929d8d321b3294dc041047a15840fb52998776097a94bc3b5091d212643188488ffb216c3fe52958f3221743a5529390d61f32922c4b924894a46015801d0b2212c2947c7ab10b61d52946c05f01514a2e23592898db649ea943c2cd0c214a163aa928390b61d82940c85b0ef949fe3bf927d90ba1d8a3cdc84d0f3549ee35b871aa4f31ae41158392a4ef119437383dca4eb0ed40a752738d6e18bc938c2330b4549be9378c530b7e2dea937c5a70b5a2df2936c5a70b5630c2935c22b0b3949a62d3854b0ac9499e1cb834503e20fe41aa5265824e140a931c54b0b1149860fe82070059) (ReplayFast.packedGroup 6 0x51ce086810f0d564bcaa38c6a906e551be066817b26c551b60f0857ea8d7084410a857706dd51a625482e50b0a18caa33c299275151963de8328a8c713ec25353a983aa4ea2a30d3fb0d0617a4269545f8b822a9aa2ec30105154b362f292cca8b74ecca2cc76100f5515e06b84e6a8ab009c10a5407a80e0dbaa29c4a9022f4d649464111822e004c08854518a4e14a49f2544f8c0e134aa26c52b0d05512e18092e2905f20bc4108564a893183ca23c7050dfe4fbe9fd93ef0d0551160bd92b2a50f17949435443835e029a3bac7b10ee9510601c81d5251f026494792a0a8470b9ca1a87630eae4ac4a118098a87f1d5404c543d89c6140aa1dc6ef0c1d4a169428098a87311943738718a67715c499d54378a9a1672a1ac2e725194abe17892aea86701a41c9543189ba140aa17c5730c2150b60ec8288a85711849f254298a86207c401416582ca14ac296828903c21a0aa13c7fd0e9150960248114a847001413854218dd60f72a0fc393283b04a4096802ca8374a0c05354198f061d9c05352b3819a056a056d2b30159505e0ea8270a82b19f42c054138b2212b2a08c2e50151503e1d792f2a8171d243fe84a6a77f0b9c95389fea767014c95441e983b607a29d4c2f104e121c63ef8870a72303340af53878b0e12a29bfc62326cb20fc40252ef81aa05aa966c5910c651cde02980a683d315b42c6855681e703cc0f48736a4db01b405952638be24e449c3828693ff0b9c13949f7835e4d8c00380a690e716442584863801202b2430d2830151217604a80670926502a42dc6b526c9162e2d8858a90ab02549d9484d812a4e02425c9f713fd2116358937e907b0a3c97748378d6e4b32389c6b124c5162635885888d871ab436146c18d5a1b02362c6ad0d8913f635984fc8d5f1abc38948258b5249b21adc34506b50d561a2835486b30d141ac47f386964ea23f3c095277d1f7e3f987de8f531fcc3d4466590aa19923e7c8550f9d1d063f387408f671f9c3d947878fce1e1a3b5c7e70ed5003642e800c8f3321743cc4811904a2042405c82510151e26412878890572114415482990c62182410c86310511f6e43187da9033208443947e590421f9240bc83d102d1cf6426873c902b213440a4801909a200239bc85b0e6d1f5642d88368fa7216c40c4665909619921bac7d506e91f463e983748f9f1f441ba47398f9e0dd2006c73900191d063a0800c8e7b1cf400647378e6e00329b8c6b526e14df622b937ca6871ae49a143d989ca0f62185c6b706154cde1dd9336a603174c98047cd8d721f3296cc6b725b14b6e04992daa5971ad496552c58d6a4b12969c6b525a51b3e35a86cea58f1ae496342698d7209a20b6c09302d905a6049816882df024c0b74171812605c2144c09505110a0e04a8282895b124c25640b3812202ca38bc6b70e2d0f861a583e087bf0d2c1ef47198d6e1c621edc34b07b50a1e04a8286851702541454285812a0a120b5c09302d5139e24a84e68143023c05046cb8d6a1b2a364c6b50d911c7635b871c81bb0d3c06e46cd8d6a1b321b7c34906dd167e35c859ea4e31ae493845a38d72168a2cdc6b90b35499e34a9266a4d71ae4935459d8d7216722d0c6b90b4112ce24984b2895f124c2574557892e155a0f1c34d03c5499635d92648a031aec28045038d76140a283c6bb0a0d17ce04a85f2a71f19d49c752e385824b8a40fc83d103d09ee049802704f605ba15bc2b725c150363888c58a7f7149c9fd540b808e0764016483f904220faa04c7110c490be617c8632a80f013410a540580c601941c95391812a4e42a01c031027601f23a9c7e70ea5500601b803920214ffe350870ca7db02542f882f705094e2602c9388909301649f6421b86ea199442487ce8427086c00a8212a7fb06c41c953fb8a4a1a0a12ec25d07254fe63d887848faf0dd43f987d68eff21743bf53d786024f5a9d6c027022517ce2f993aca7ef178c2f0854d0b454fd612180828eaf21743ab53f38412098a9f8c47918014fbe24a84d2a7db04f425e807ca4ef0d2c93b53eb8dca49ea961d2c3065d4fa61da93c902910f761a5846307b94f9e09e807ca7cb0d2c1ee45058d7614129f1c683276e125c26953e18f22071a3bec77d01de216c3b653df88e60caa9eec08f057e076414447bf8fce1efa9edc4dd0d054f66336870ca7af17c431a53d5803a08529d9c3010be24eca9e9c24327a304f404153cf827a07229e6c0ef0edf1d2c3a6c85d0edd0216426874d010702140008082a79749d41da93c98712121a9e3c74d109a1ee29e2c46b24f51dc64268770a78700dc01f8ef6a78329541f88a58a77f125c2f984d2a77b071c9ddc77d10b61e2a9dcc3c115111e563f38794a76f17bc2f68682a76b11cc0e653b38516007405953b1819a03b29d7c02909a54eb60f0828aa757023c02582bf01414ea637083daa74f125c34153a38be24e8a9d2c5f109a54e8e15f92e0a74304f40e8539f83b208429cec3b5090d1eae20687ab10b61f829cdc3b309111f8e41e87e2a7330aac1548f0a8ebf1f9c3af4791907a1e429cbc7ab10b61ed29cac3010be24b829c9c09301aa4b6a9c8c5f105154e3e1c1867f0b394e3612b808ca7171cfc3fd5389805e01fa3c1c83d0f054e1e0ec82e2a70b0d3c1a6802c8f7b20843de53838042004c05053818bd6)) (q (ReplayFast.packedGroup 6 0x60c82155eb80da12baaf4c3b50915579e0938504abcb0e241bc814eabc70164a3153afa75e05baaf0c0b91fc952d600794b4abbf0d0424655dd88c60f6aaedc04d02265766013821695a3283c56380e915a1575e0d78736abab061c1578098aba748242b191f6aba30674088540188d61c72201c4031ef23e042ae8f828807100c2b085631fbd100e7e1855f1f8104160cf80a081fb041407e802c87ff0ffc20183f317d10fee1fd95cf15560f945574e6da80239b46a855cf87f60fa41f78b90ab0f561c5b785af16d5543e166952a971f014ca87807e87f72ab45c783fb172d5736664835319e556f614e82a922fe462aacdd5bd2b35572e8bf8ed5053e3b0aae4d15b1dc12e56ae48bad172a0f945d055c9ab922e5c1f88b90ab930fac1fe8b8ea487489492184b91c6145fe150917eab8f135473c55c5a4ee18d2ae1c4c3097a4862092c125024200b2abdc4d52af54de60299379015150961a4834f2849570617d82ff072556fe11e8b74ab7b0ab48ad55bb8ac6157c77e49f7a5024a0c4fb55b989ae409aadbc4d71f3956d611e835303f556ce1a98f38ab6308f411d8d92ab5f15ac9fd55ada8f655bc3b180032b571d5c04c4783806e1e0aad4c05300be3552ad3c4d51df504ae095802cab4b140c25655a3869a07849fd55a189b2415aacfc4d9215156762cb84b2a88b135c70c4783a88a05ec3c1875b01310ac61588ed4a2930ad41599148a2b7456c8e182af22a1456e15482a522b5566eac68ef12b330a8c75f55979d7a158c79140a580a60292acace3d2acf135470c486d8daa54bc37b882910d92ff620383ef17f95586ab39560ab27135c73855919a86135c6b8558f848608f46ed558d855a0a9c1558eb2a9db1a34a76558b8e8a219aac4c7d910bd561e2e485b318592dee2d885c70b962deaac2c4cd2b071ae435b8630ab03014c03f557f899a028400a828885630ac4758557d80de12c2abdc4d9191955e6026810caaef1364737557589b23a1aab9c0cd02fa55baab8c32b2a0e4a32ab7d47b2adb49fc9b1556b89b255a626b9224aacf559cab485cb0b7a2ddaab4d56716fa171462755678b8e17342e08b74aacb16349fd5563a80a0232ab0d5612ac630942e18c30aac716fc2e48c26aac32db45b785bb16d1557e785955d89aa3bdaaadc4d909ae48caaacc473064d555e03384aea9eb017c2544863852a0b9c19587b70f6a4ac4941886329e94e9604a93a4a9b30baca6c555582de547c0b555538e2215123afc75f1081554627d954f80be129aaa6c5eb0511552e0a3835f021955260b780270511551e09b8175019a03bcaa2c76d2506534aaa1c3d102dd550638e871706f219a4366553f80f2173428d9314a5fb1b6c96c46dfa5b219e4932422d805a4e14116839289034bf424046dd8dba1b7c269445788ae1abaa9ec00f003a0862a9dc2e904e554e60338872aa6f17c415b55358d1a1b12a99c6d926d554c634886f6aa5f1b54357552d8d220e841fe934ca6ef19a43368503071249ea225c44b08fd19ce333867309ed4c5e21b93768d871cb41d186c3262e11faa95c5e50c2554a62c3873e8e831d04403473f8b9e1cfc40255278dc20a22165c2cb014154962358718aa47139ca3b55218bca183aa6fc7a70f8d4bbea6f92ee904309144108564aa3f118c3f9551d899a1842410c8210f45546e360931708f9546606492daaa2f01240cd80a0aa2b00c4a475513831a4bbaa88c52902dd543ea0d8748aa1b1ad42ee54758c2e184436e9474a03719f42fb400d83aa0032736c02f006239b2808d01b05324042a85c1d503ed542619480ab2a0f4a0c3da538d828e4e32a82c1ab0155540e173928325824aa400494f4aa034a0c95d54ff803602329dfc295277d52fea5f84d2a9f7179431a54bd8d5253eaa2ec5f128b9502e17294bca7cb1b849f25295a52a07da42cc4bd28151f5e3eb8858a9fb1daca4f54fb841e4bcaa7cc13d299d53de17580aaa9eb0a5413854f385ce09c2a78c3bf04e953be12d8216a9db0e7436054eb85e24a32a0cc1a500be0334a0c54e98ec61dfc0ad54e7819a00fca4e876d2502056aa72c0cd2971538e0d1815aa9c314a40de94df88c605ba953d2a72751537617880aca9b7068c05554d9834a02ac31194d7907e1da2a6ac03100a6523c3a492832945534e0d28736a9a3529c05554cf80a652aaa66c12f0a0d0976128825ca99705dc0d38543103620743bf880102b6001c25354c9875e0dbaa63c49d133553162799476a9870644a60c0d502dd502e424805909f6502aa5fc16f0dd20f6aa5ec1a3016552ee1bc81b8a973069c0ad54b780d201ac1c953fd83664ff2232c4650dce0f6aa0cd41902b552d600e8216a9670bc4a3394b1a4fa02aaa57c4c327cd52b624992b6a95706aca4f94a98392529e3c88766a94b1d24941949ea93b13b4a4e54a3834a029aa50c0cd01dd527e0d580a6a93b04e4077549b85e202aaa4cc70509ea14faa4bc1a501495256a2b8682a92704f4a48c05300f9523e09b807ca91b0a14144822729171184186548985ce02a2070c1d5051e07cc070873ca90f16442ef548585ae012c05054838ee61d6aa40c7710f0151fe34f947d87621b32252c4fb09490bce1798284a8f706bc05541ff83fe00b2a3cc10d0d56043a252c587094951de2f494758bce1a0aa06c6bf2819) (q (ReplayFast.packedGroup 6 0x27dc8b5430f81321d743cf87552d220d4404981f90ab20c3cb4c83c3086623142ad8689217227dc927468989a2183a2adc5fb11790f0e1a880990eba1e7c0fc830f11425a6449d842912465a5c22383e32d22156c49b835101321d743cf81f303f20c3c4509699127623bc43c83a5078651f22adc68f0d865a740d2931d119d0f0e21489232d2e1b5c34783e30d3e24dc2e186c50e5a214441486f6861f02643ae879f06a207e42ac969109a2024c04a92fb2d3a0c3c1e1855b0cd21a941ef8615123e0f04ae9455b878615640f28093012a4bcc1bc8b61123e0f04ae992b524150f0e2ac8095235e4ad4b51430fad2202641a8875d0f3e07cc0fc92fb11de21e41d281e52d425a7449b85c30d121ab4450875525021ec43ac8093012a024430c94671a024644b5292f306e60dec1bc83ab01be042c5b0830f124624a448f89172696466c24e83c3043e0c642ad888ead4b156426880950d4a1854b51d19b0ac646b2b4ec75d0f62024c04a908127525a72b50c3b10d3e4bcab4ec0932176156495a90b90ac6428a97dc0990eba1e7c1a881f90ab207cc11c81e509a2024c047809505c2183c35292f307624bec2f190b70b7e170c4f752fb83ca134404a808f05c202643ae879f06a207e42ac860f0d4a4bcc1d881f304721d54b4889f72d3a466c2b085e32355223e9b3821b111e524498a421b8436014c02d92fb0281086e39e80cf01a2086ab4fd28110ea229445e88c1043e16fc34486c5109e033c3a3569d8dde0d44b4a9204ad3714dc087562187820264b10875cad3310dc21a88a0ad2f10cc20e891ead2b05fc1e08099081e1f8c3ad569181225a42b49c1d503e55a4626b8fbca65f4cbc460568f89b246b2b44c4d1011e02541d6820505c24bcc35486a50c1d055e0ab80a696bf0b9c5af56878d56042c988530388264c0ab42c09309ae428aa41c8690f4123be98e88ef01fe041c267808f012a0244a4196872d0a3b2c72c81a5113205e477583630a7e3ae438584351e2a0a6c4675685ad0e520c47780ff012205dcb425687a90623bc07f8107099e023c04a80911d46438cb43817f22060d8c29f90d52d1610d414c88cead0f520c47780ff01225a16b458898a90702440498f53011e3a2c83588ef01fe520c84b8185113242d60d590b4a90702540499081011e3a2c477836320ee0a6483580911ea603fc08384cf0a7e42d421a81ab119d23be4779685075e04d41a8814d02960e241c681232d120314b43809501220c14a415687812a0244871968d1f1d520e04896871e7a3e8401b80cd02f60a4c076948301315a1eb46900321ea05ecb43568d82ee069444c5689812602540488f531fe242048358181018a4224182968785ce2292477c3af012602540489687083a10cc4778f53210205340a5906b07120e3409190b503565a22b43c093011e0682477c433083a10dcb4283af09a20244309814d02965a1c09180c511de5a2eb458f67034e3f42b45c1af034a449a477c09511de233c8c282ad23595a1e04a8091029a052c1c4838d2d0d5a161d78093011e02540488e731d9639647459685029a052c7518389071a048c0ba81a511321074219968991de5a1e0628304ad0b023c0498e8b012a3b2c73983af06de3bac33483c102fa0f7c0d088a8ad071c2c30954238526508a9bac3b726e95a060608e1aacff08cc1865359a556017c9ac93868edf1dbc2a1567d8ed6208ab3dc42d091959e60559677aa0e0caab3ad1fd05523bfab39c2a327bd59c60cf964cacdf0654050566d83aa4a82aa1c5292a8559ae3848682acc714a40cb9662acb704ecb2d40cf819e046c0ad5669a22a599e0bb90a8accb0d7412c8210acc70f440b6566183aa09d2b2fc23b00f5597609e965b898e020ab2cd3b305d65952b29c17d034a11cc09b9652acaf0b9ca449655aa0e0ca2312c7110c495936025964caca7071cb28d4a70e6d593e2658638ac9b0b4c050564b88de11129bfc58705d24dfab24c3b904bd1f563ea8622ac8f13e42a15645871a097a959c1752565590e1d7836aac830664050538d808e4e3239dc1d50e7558fe0f1802c8e770ca439d87b68c4b1894054563d802605bab1dc3c104e958e602f9386ac6f4e0c96d5635899600b2b19d1a11dfe0a748fe53d5801e4f52312c769107e1892b18c01d0afa12c29bfd37f095158be31187b38f662102b16c067096158ae0f79164ac5315342cd476f90461dac053408181021dbc07656278506009c0b75625a93e1c440d58767103e1512b11c059097e4a8ca139386ac431ec413a54d1834a53440e6561f875a0daab0ec3630421586e0368872849b09340eb8210ac170b542f5960aac3315dc2b78682ac2f06ac5c7561587a20a1a9d7c0930a5a0f549d75613858250b2a34c05f25061ff4a3480a8ac23085410981db06ca1a0aa7ed55100be53f4403560f897a0164253c4fb2852129ab06c1850131582e0ec83d1051112a602c84a8ac1311e40e856078ae6185a7dac0b91f69581626b8d5cac070d4c1518aaaac030d0c9cd55ff82fe27daafec059097201f2afdc027002a044a9d6c04d275a0862989d3130d8957e60ec82189de3135c77855ef89b613c25f7d4df06b12b4656895ef01ce03945f755efabde283aafbc49309a557d609b8a0d86a62832af9c01325b557c6061848cabdf29540758a5cabdb) (ReplayFast.packedGroup 6 0x24472c82e702361f8420584731d45050e047809500763b2c0498e8b02160f040658edb1e3251fc0a181570f964d144d5415792e614ec9764143811e025401d8ecb01263a2c08583c1019e4c0c1a0891e82374b04139410b8076023c75180cf0196023c01d8eeb0866024c74580911cb206940a140cb811e024c01d8e8b0122396408580cb034a046a065c10b019e2284047803b1932325404a8ecb012239640498e8b11de21d417688c5035a3bac21388ab083622a42238157019506b6049809507c60f04b4488a9113a1f2c9818b61264a0e9446488ab08c2226439188a5034a06b45af42ed8216033c047809300763a2c04a8ecb268a5a6445483c11dd5042e08580cf007623bc04782ed061e3bac21a8ea310f20714491430f8216023c049803b1d1623bc008802102fa5a6c73942ed821623bc00880212d364caa085c08f0076042c78c421b90522142085c0cf011e024c01d8e8b012a3b2ca3f93052606042c2138eeb078226044c2872b1311042e49d8933126d0346a5893a8819f00ec04780d1019e39cc0498e8b1e3251fc085932b086e0bb4997410ba8fe00ec0478f1902163c5406880cf1ce6024c74593050852086c176c1751d45086e45e85ff1189042e068828d09a25a0a068c0cf051a023c049803b1d16025476584d11dd60a5c14f83c11d723c54a178f130c261844352934501a21f441768980819f023c01d80951d96086c78a810b051a1344309830f1dd610dc21580cf1e310c3e268828d011e00ec04a8ecb04363c5430993450d4a18440498e8b052e0f0475c8981285e083478987d105db23fc2e4898484370a7c14d8eb906c63baa085c08f00763a8c146808f012600ec74580951d9613440bc8eeb06c63ae414d96831e2900ee085803a82af1a1c361410bad0a05dc02dc4d7221d00ee049810b217a00ec049809100b6046e0db889880b70244b45403b80b600bc01d8e15023623bc062815680b7046c146805b0126042cb4880990eaa4a0c053912f034a42f20abc4332d124dba0a1c1b7119d046e268853b0c26042c26c9256821751fc08593050a764cba085d47f0756042c214842b26322302085c48b08be212c085853b13f627cc3928a0282174d0445e40d1875a1aa41068370819f22ac45e8731019751fc460405b8012000402d405d89ae485202dc0990eb21d5494092832d2223bc187811b10f2228406883e32d3210a4b4b893b1246111c36b83a100b6033c02e800700a6032c1ae836502160694a7188ce8217248c1d081430e861fc4680847e8197024c1e1405dad2e5a440ab873c80b70d1c1f19691012602548408cdb26d641dc3ee83631fe2016c39e80cb0f9e0bb4054405b80b601743e740d182362284477887901325a441a88093011e103c0d0810b1252086c068909720d60ea423b90bc8753024c835875b0f225a4485a81cc81a302643aa80cf01a1086e0478091074a0e841d488f7124624dc1a1869f0d9e5a8409fc25b018d033e94080ce81a302643ae87b10436024c450808f0342037c3aa928301a204fca69814085df1174245421b85de0f1413740d18ef220243bb80990eaa4a04941875901a2194432b86910e8e5a54176805d292e440a068c4f10cc2196c32f866301a2086c02e873c881f046c45080992d2202548c8840f1246104448f83eb0a7624ea208c0950126420499288cf034a438a207c095012642043ad87912d2211bc87181a50399046e04c875d06a2023c04a8481023611bc1a0842705b6083c20784112321103eb48809902360d042ad93288237120418780990eba1ec4b48809502360b54167914329e6453208dc11b1156120418780952d1222742079143059a461419288bc881f5a4404c830f0902103c2ad962122ae0b348df411b89020c3c08d809888231f94268943b0821156e3ae87b129e5103e3ae87b1012602548409077059a53cc844411b8eaa5a4404983c3041e024cb4887550866156c98e875d0fca1ec41a884d1012a183c377811b081e0b943d482712101046e3ae87e509a2183c377835101265a443aa855b08224d14b44809502361ea48409077059a422417388fb064a25423d4c9f7078246a22add09713ee481208dc8ef06a225cc43e8941130223fc4be88d5081e4d2c1d08319043e16fc122811b1a3a347c9494481861e023c04a855b05c20b7cb44820f06820cd43d4853b01321d743d88311108e53c44778481263a340c48b8893235e267c4d348939112222c2fd8892a35f4c7499181c311ce17ec4714d0392e621f40e188d489030c3c04c875d0f625a448d78d03131209bc4b9898111fe25f417682ef0e5e16fc24051af812641aa681c3c12205267e4cc89731a06267a240c39f09020912681c5fb122d34063669304911f0ec41b74847812a5a3a3e8c3b10d951ea618880990eaa4a04b4888ef0126025443a88ab113a22ec45288bd0742087c22485bf048a1ea43d38847111e23149a288a9068e34046819081019e1f42680c8c5268a22a41a386a5113a22ec452844911de21d41d080990eaa0d4468096951a3e51f4b4f4d018d4a227445d88bd0b7e024c85b947d0bc5245e0498095241246b41e090b8911f1cbc2fd91ad05e2193a2adc30f01321d54b48808f012a5a6421384330ab60b74102820f113a22ac46288bb117a17ec19291dc8ab7024c16483c3a0ee)))) (q (q (ReplayFast.packedGroup 6 0x4a0c16382d10152465c17391c48f5b05d4a7247a982ea52823bcc69d0d911ddea3487488edf01ec389c00903ed18de2f887ac8bdf18cc31b846b0bde49ea37bc5eb0509059e0b394208d8708ec02980330d1318b403f465183561dba327c03500a6442c32786510e6e1d949b3948f2a2e40e2330c049014119460d181a5213e0654b1b464f89864832316c749250652222add57d2b4913c60c094f888ff1374280447d897e4e1a23dc2a5013111360ea94dc8847108c13c844988c21fca21cc4530db20f1c43886ae837719840dd94ec886f03540b4441b8e3a0db422f8440881f18b426943a985ee54da1d1c68f0dae17ec37a43178d2a0d5a187c2230c3a1c4a170cead035b135c88c41579cc604fe26b8fc6819f135c856403b89a2023c0118011007624b4067813f13ba06b44848343067226644ec861112961cc4170826d061e25f40ab87cb0432279431a93450c3e27842ff925e85c304fc4ee80cf035a24241a1899913b21cc4268803b0c2224b4049808f0046004404a8ed3210a46e415a85ff0566465c4f0815704320d8c21b902502f622ea0d6c03b125a13440478095035a0b84308830f1da60acc8dc430f85320a6c79442e1835a00ec00880230472085449684d10c22055a0d6c9d9027e2774398872b0e4a26644f092fd13c904fe01d892d09a2008c008947f04322764308813f13c2195c34c929d13320eec484891b02ae1ca44f287cb0db61c3429d843a82af023c04a917b228e0a84760413f89a200ec30889d9019e24b42ff813f02ae24241a183390bae26644a589d70c661cbc30e925e82af04fc2d2803b125a27642ff947f12ce1a4c20284d10c22008c0088219019e0c441cc891b06aa45ec3e3872f0f4e2664122833b043e252a09fc03b125a27642ff84d10c22008c008947f04324b4496989091332246c397917a819f00ec26886110076023c01180110122033c10c82150eee031a067c0cf133204fc98f894a827f0ea401d83171259033e01d892d0046004406789dd28fe08643bc83a8819f033c39889d8819f00ec496877926a900ee04a8091007611344cc813f13ba033c4f0872d26aa055c20d897d088e0b844a583090c320c3c437952f13ca11a44ec8305035a089c484430f80760254224844d133204fc4ee80cf13c21cb4047815705be0b7420d87c50d862762170c31d13b1055e34480cf889a266409f89dd074600ec04780950122033c4be82e102ae0b6c21a89d912ce1cc43469355063a252c1139349060a169423486c113ca213c434840e82af00ec2268999027e277417080cf12fa111c1d18449012602440f2820512ce19843e187eb02ae0b544ec873126aa3ee484f847f063a06941874157889204fc4ee844d13320e8c0f2803b05c208144b386610f861fac067897d088e055c21c88bb13b21cc49aa847f063a0704187c94b253e238a09fc03b011e008c008809528fe11ec09f929d0776085c38582dc827f00eca3f84d1011e008c00880950122183c16e8217027e0c3a23dd47f09a2023c0118011012a0b7c16d821707764a74307444d807613440478095089a277432b83b70d9a1a7423d860f05bd11ee267842d0a7d113601d8093012a0244aef842f082a10b44f0932912fa22ec9af931f11c6252c4ec81550e564d3a224c3e30892577c4cc444987c600ec224896728fe5a244ee82e185c22422224c3e50ab50b864ec81ad864a1cc49aa403b868226640d689e1019e25f417083e507d2259c45d803b28fe1a9498b853d0ca22772170c34113320cd44a58449067e24241cf89d90622113417089dd0b921cc423e847b0fda17e43d286f685c306b44f0834113320cfc484833506220b8429d88ba88f7112404a809108fa465c7dc87ef05e2210c327444d835a27841a08999066a252c22489d9067e242418884350872259c45d844d05c22772226c39f0b921a34398951a85c3252c224821f073e1a649b886c9111216940e2847b0fda26cc3d28079049506b61a08999066a252c224833f12120e7c4ec831109a2023c04a86ef0e5e183c226847d0fda1fa43f5885310d220a43a1937d13ba2794a3f87cb035a13c4170444d89a21bbc307834113320cfc484839f13b20cd44a583e307d60ff44be89670f9651fc4f289dd26fa520c37b441b8f96279406789e10daa023c04a82df05ba0f8c20a841b03ca26644b3844d26520e5c34983550f821d1443488672a5e1bd431f89d88ef30c8c4ec4317862e27623bbc3ad0076096c04589b31112146c4ee869f0d951d0e34385c90d811bde047809505c20b7c0f28311067e0cd4484894b0b921b3e10f82448d8707944f086c30866259c1cb869306a91b0e2379329087e0c9410289088cc71a4c1ab440f8db2111c04a8091081e1abc4a58619066a0c22330c68d06a9197e1d5865b8d4a4bca32bc3b72539194644485191389156e1fe897d019e2782278c97d07c6259c4f0869309031b5c37b44579eba3d841e08f4688231a64364440f8c3e1ca436c8456878b11a438e43c388c20f821d4c08f012a4ba416e892c86bb118431a430f80460044176d47f25a2085a0d6c0230022055c164821882af023c0118011012a086410b833f05bd050e0478f170217135c91340cf8126025421192c88197135477c403b8076023c0a1810b019e0d440658173012a3b2c0498e8b0782) (ReplayFast.packedGroup 6 0x19ac2fb56c5876a0532b61c36308755b0627980d7021d55fe4be8c31185616dc5b6509daafe42740c2906ead7f014ca8a56bd8866044ab5dc38d06f60532b5cc60f26e2178ab5bd2c1282d5ad62f59084ad67001ca3156b1845a08c41c947c582761f12808c1a51afd403e808829d055e403a03bc1f3000e01dc07654db85e2536ab13c3d12c4d5abe0d19662ad5b549c681540f8042004408a940f021d5256a4c853f0dfe5252b1dc1d52c755aae266853ead53124c3f4c09301aa46bc0c885290fd222a2b53c70b0c295a960d79552ad470ef40a6569f88be18d2b4ec46303795a6e35c86b50bc15a661a4834d0421550e0cb9542ad2f4a3430e94f4ad2b1b342f15691847e542ab47d29d0d9a5a2634e853ead0f22a48d7951f263d54361a4950cad0b1d4ca485641832e4b6ab1ec3c104ea002c0ac484ba6be212ca8556378c3a1ff4254524586960d34145523f898612d47144e239c46130c25c923e9c57491471a84b51c5549162619244a4834904b1b84c1096e3882b1bd2411c5e12d47125241898a130c25c9240ac431644a09957d0c62238c281867924f54dee029937aac3b009c00a8114ac27535ca0445838d3a160ab06cd1d02e157e63b288012aa1574eae786a10bc5573e2f185e10a9a1602ae1c5910c6d56f62ba856d0d054f16afb86350a4e4f12adac177034e4ca2711ce2d096a388a974c36325d14c7e0c8931eab4b49dc42a525b877e46ba8bbd25b0ac245daac3c3d1235d55fe0bf81772211552e2308279060d551e24b81db005954de23c81ce91ff192c47f5535860202caa99c52902e154be0bb94b8aa3717c4319550d87560e4a89fc2b3227d53ce152829322892ece16f8bb2a9e30f04a9d462f8c5e1772a73c1d90515527622d8488a76305e409b835327614eee0bc949d27764e1aa72c1992c99162631f8588a9c74a849cb8588a77b069c9de87aca9bb137428247a989da1ea2a61c56116e94c6e09c931aa983117c38e54b18e2230d2a57c6e907bd52960d38544a94305e4a4ec3c12071525e02482c32c814b3e1ec8115021e0ebc967548f88e61622a41c2e90fb520be1e0817915951cce23c87110e65162617482910655152e0c694c086c3152c4178588828f051c1b0547d834e26aaa2ac389071a0c1aa26c5630aba4362a20c37b060d50ee1a4834d042d50be2c39212a85701140a280d3021d50861c381b8a80f0efc13b53df89ea1a0a0c7c18f02dd4ea627d9302a74f048c1c9436186c255e29cac2ab27bd4e4e0ec9392826705140698132a7270af44625387834e4d2a9b7c2bd27294d7e14d94168fb70a443ed5319808e095c98c5355804e0842680c2bd1a014d3e1b195d0a69705e49da5349860649b29a2c3d900594d063d8879f2a160c6ca0b5337826e1eb43c287810edf1e7c9b3876e81eb002c07a532b8246036496d532988f20732992c0d902e14c8e0ca931f8a5214fa98dc18303a14c661b082108efb04dc3d68175019a1df298bc29102f20f04a9d93f920714c0e0d38542a5f70b0c1e881932afe58f405047db88e60f04195811b0f691ce63ed8738a5db1c4460952e981aa063cabc529f832a14a40b652938aea1a0a909c2e90c45483622e8486a40311e419751c5830a07328d7c529298546a623b81cca32f004ca2a425384a60d8410951919f7246440b74fed830a06047f6519181b651da8bfc4cd0c25452635c86bb00da12ca8a3c2cf22171c2c30b50bd8bd60aec308509f8d7212ca842c2cf2d05246e02c891aa073069c0ae502586920d2c2214fb9869e0d2c0b74ef58346384638785449a3f03540c7804d06c6045268ec52d2899340e144942b0509340602683632bf1336e266861499331afc2914c95802e00ac1084c558d524bca5bdc6690cee15fa0b1c43d02c611125afc6b92a19280e308857f0d42184a4fdc5eb051224dca3649f38b0e19043888c5493cb048c0a649e186c6084a4eec03d2b690596266816488374cc420d40d185e203421ffc3ff2b9d276602f93be93af00fca4e49c5852651024d9c035295d26ae0ba94e683770e740dd47438e561d0a4d3c02f2c19267e26395c2933300c4aa3498987c656f24c2c2ad22912606156917e92fb2decac34973808a552a444c2cd285d162e111858a8aab0b0444442818aaa0a021e5c2c507950c3e2d3830e849b011c1264967873a54d24a5c4532a6521162d68844928310a4b43465f8856197a49bc5eb2c2517b6352931683d317b40f443d98d760f62499c69b266d24b693f81609253501c109491f8a5257da48dc4b7270d245e09181bc92131c442a348ff88f20caa47dc45b061923de023825b0ae602342f19265077a19b436648ef8e162282140c6e9050217da471d31b0c6123262a685d524d52316026961c917b1dc43c748bb826e03b2454c191272522963cb92c104e9228629481970a7d0f2e2f583cb050d193e3279200913b001c3c6874d01dd224e27d85429113011c12d81d90fdf15cc10a464f8c9e1fba43ec66b0d3621e62d185de90e304e40e4464f8c9e0304708486f858e0282425c79b0f5d193e327910a908f03ec01648438a62134a3f8c5eb0c21193e900864f0fdf135c77a47ed80a6527a3f4c463297d1f9626987d1892a4e9a3e5c053294a52ba3e2c4ed14d1193e05c8fb9241a014c9008035295e135432787492426)) (q (ReplayFast.packedGroup 6 0x44260d2937a9f6b3ed401a91092412014ca4987492506527c07952b3834a26aa94ac17329f148161479340a38718d431882e50b0a514a8cad27f0f5926064c091950526470a900c033047601fa8fcc56b2e2547060ed85970aad456601992952b01441616b8610a1330a9c0fb4fb18c865cea704c63111c64faa3bbc4b90eed310e23c864e987b193490040f3a20a310cba995170182030c70491c123f203cc11d915905ae30f2079d75301723ec40608e0901e642640d291f9006a2e3c2619204a06b090c5c74c4381e6426481a8c431f62069490289ab23f1483e9598762a4074f843b34eed898a4fd2079c0f31f62310e8fc80b91dd903ce8fc80f31c12030477640f39886480c02f920523f212d48828035027a4f9c9bd874b0e92068c3a687f7115240d42769753093e13540ca920f25b6521406480f322b1310e62181952ea5310e04984930a52134c9ec816f0dd2310a9ecc06f0036036c28184ae988701bc9ec849318854f6603795eb095e006cb4e92da988714a4a1883d9188614fc96d884d2a3d01be03780d9095e04bc96d4c43a862140c9ec853e987f12b4abe9430987b13549074c0b89aa3c2a604cc1b14ea146c61e4c07980e3024605872f1885302639087291811301e61f8c070e463102a16c2ad29e50af615e942cab773ca4772863f1e55565e2898a6ca6cb4d94919923b0c9a473a9b2d365239a191c8e953658c96192491b481bac724d9440d5429835e50a28add5bb1d6926164c2915aa2eb0c242308288a2c7316c62b8c5d98b6317260acc1518ae316c8b14c158e4a1ca43908c14a2db119c1864c5d8e5e317262dc7310e4e316a8b1c7250e3e304262dc72d18b543661c286810a053e06acb855d0ac23afa75ed655015137661738d0529111f868b190d90fc23af48ba80c1017237647c081ab0e6e014c3b29367136645b2bb5c1ab26f5509e25e80592bc6509ca01452d8c5608ccb81418f8a5a063abb4c4732cf15d9e23b81d0aecb49f413b576385b20412bb0c37b2e055d7e3de832aaebb18fcb3c575b8c7e4e52bacc69d0d951f8626b9162881700bc04c411b8782046c3f0840aaa9f08bc2a9859ea85313eca14954eaeaf0edc34d86ccaeab070c2254acb86aa537c1244ac5873603a41ac43ff87fe0aa4152915487ff46f4157914a87f70fec1ff8acb158a0f9c5634acb87f20fb45655753a3f23bb626b8eecaea301341b182188aaf179c2ab53cf834e4f3a165c04b05955d3e34e86ccae9b117c22c86ecae9701b42585749a4fa505aba1c23b0d11026e1c183772e86026c2b98266ae8f0b3412a85730425026e1a6834905ae521404d82188d13014c3445745847e08f46335743869a0d2402582d704215d061788cfaa9df0d341a4857329dd5cfe146954d19e101de0048076ae7b17ac922573ba5420ba49cbd397065133c66788cf3053233ea678c2a5052633c2662c34d0696517265bccc505d20bac65b4cd582ee508a665c34b030205dc66591af19a93416a83832695af0d2c1a48ad7158d331666282e71a095ce60299488ae6f0b14aa6c34d06965532b9ac25b0af12a1604f8a84a6bf49f49af573387060e041a6834b05060a24b98c5f106195cbe2f5834d06960b1c144553386960d3ca99572d83aa07e601e81f8ae57053c0865025833a4092b94cc7503563272b93c381070a0d2c1a78169837a05a2a80d5010ea95c961a6834b05765532b91c4d718bd40963859024ae3b0654b8e54258336509256bcad707e22b2ab90c1972e395c7e16c80a0ae3b14a47dc571b833e1c2c16c9024ae33135c6435717990e135c6845475a8ea1c1430b563f80da124c04895eb09620f642ca963e82cf059c936571585921c2cb0357138ae25182b88c255059a15ccb0382130bc61c14447570f86f60e1c245534580da124c04895eb2c624d12b86c18502ee424ab85c78b0391063e06a83d5031d5c260ce8aa4a03719e480d5707825e140ab82d4310a7d5c0e2a8859cae031aa434156ff8fa61e2ab13c2b92c4d5bf626b9114adf7135474f55af8ae256ba134c2692c5215f410a428180560a042694253ac0e15cc2f1825325391cf60ea873cadf31c4453956f7852e353223ec05908f95bd69b39402ad9f069cb6787acade7069c3c156f187b24b6a39ec0cd07821cf43d79660ad6f5adc3cb491b852e58ea39fc4b90ac2161c11f873f1235588e019823f2c455bbe26b8d48addb13646a956eb874e0912b13c529032e589ab74c71114f95b9e3528372a5671dfc95956e5a8ee5a9a3c3c7870f595b8e38884fb0a8d5b8640f88928f0f4c0c3c38822894b12ec252562fac5e505ab6fd6df1d6a0a848a056df85660a6c76356dd89b23be2b6dc91d03de24bab6cc03d03060d4c07656d7824e141aae7c66d2b9d5b5615a82b322a95b4eb6982af053a4502b69d1550532463a0fcc35303f15aceb598e6f007a3ad2b59c039006e404a40dc5870c76188a0adc4fb034e4c0c0bc881b103a1dfc40096b302b558f626a8ebea7f30a7cb1e4159a7f20562b68c4d51e4d12de25b8f0909823c1225bc4b7096a3c4a63ec6710afd31ee63e8c7b0725280e24b84cb14055b3e3bf881b0a893bbe77781791d4d5b3630986170bce15fab65c12328e51f9637f87050c161f92b64d2f7087959ae09181b8abf715fc35486a72bf51c0e381966aad8f) (q (ReplayFast.packedGroup 6 0x12ce76d84b51db1120e1d7814c83bf1c7c4364087875e021c07d814c8177117462b80bb091d021e41284290856021c93284e32e09021e1d79773010e0e2c062848e810f041c41284290856021c22f93eb0a7d021e41283af010e0d9c0a64089a22606048204087904a10ac21481072eea5dccb559771084e104c1d781350692313c24b808906e2040c8d795170d9a120c0ef845d08b6021c2594553a85a2fb2259c497005a02cc2a984b323e24f6426b9113245648648538fc102ee4daa9eccf2309aa3bf20efc49706925434a0281df0059120e112950d09060982044c677092e19f402393d901125dd6267853eaee70ebc0a74c4fa7f6313a0ffd02f091d0226023808903fd041e1d7810702995dc6412842b084e185aa2fcd4f1dbe08fc75843c988a20f22240c3f7090122c645788b100592b8e045814e8b8b0f047c445c38b862b8c2e2945e95c72b8c2e68aa295b3383477082911da1218e0d588628b87170c56c48259dde12322d8c8250b615dbea5e8612aedb0ab414a8ec4984f309c706575585ce1f6ab85c45d037155fe22d82312a19548e573872b0e3e2ba284ec18502fe419a613d09d184d4c4e28a88c0a137087cb7583a70d164c4a379c21b0de53bbe1d780c5029d2bbe5778eef1d1d2bbe577909b030a41b2577c17f02ee441a575c5730bc52b9e5738aeb0e4a2bba9a8c29d056a4682937d11109ae3a92615cf2109ae48c24becc2b2afe25f42da85cd16f145fe309917f2a45314e22e8168989f139c3768682989b1adc22f950c985b116c35c82332a1930aeabf897d18a616e45be416982d206d2412c82526a230b42dd8c2a8b7f156493785be984f3a440bc8ea898473b9c14f8ec68b872a842e18adc8b63308c2d88c4b0b8e31322d8c5b50b62313a611cc27184616bc61253518b7a17046294229845e08a2937c5c30b76243a2dfc91113e216fc4ef51f1a3e249bc6279351189959d626b8fc0845308d411445ad9aba13546a945ab8b5a2de42d58b6c8b5b16b42e28c2a96d72dacb3a85b30b96308ab3acb6b16d216c45b94b6b8b4e16fc2de8b6a856f0cec15b566d89aa135c78e564589b23bea99ad67505560ab477343618c3a0d82423c4d723ed08a60818846844b08a411250ef87724cd404596449f3706944fb970a9dab4a043c588709be359b476a80c121de37c48de8f9b098646fa44ec1ab295622744385753896a53f2328c0530ca111360d5844c9f37135c76a80f3006a02e47cd81ab26f604f48df5749897a53f2b9dc8e325115cc604a85eb058224dc0ec86110c2615dc2b796ad0dc21f44341852b09a5470e02f91c28d931b2496286990c1d5c4e0d594f6840b081437c4225844a00b2b48c54d0afd1b8e3718716849b0d8c126451d89f61472b45c22706194ade04892b6acdb135c8de566ba19e43eca428e9aa16b5a2c83590b51ea559561db968e850f17ac1434283a4ee0a0c14484692e6107ee019807a83eb07ec00281f4ac771bac6815611a9421e143d8963aabc743040d58f54aaa3455483a83c1228147b68f6911283c7153c0f1544d80665a429bfd067078243829a9d44d23da44da8f4c66923d12cfe59d8b130c3e2cfa9a8c5b316ed47ce0d581a5217d47c68f891f316ea16a45bc51f38b8616dc62551f18b9216bc2dd8b72a3db47b486d8561222947b62ae855f21a147a633b8580a3af4904911899f1c31474e1ec802d095604c4283518d845e154c0f151538b8a42460f787e08cc30664330502f870e0de412f4ee59dca03046e54ee58092138477295172ec602e414682c705ae193c7b890ed21ba014c17381d5047600cca448dd90ec61e6495881f307ca09ba7d5c2e729120a3cba44ee5a27a135488c4e0189aa44f237ec64326fd13868f493531dca475c270902f23a613548f895170172030414682d7058e3eac7009153231a424402986fd03aa03448f680ad23e60b94966509189c240bc0d181af2121478645491af032201bcb4e50ffabca59aa772d3511dca02e40608fab1c0243fc0d587370eca200490491e0a12322a4848546f805e2162270c4e123a549fea37927f2bad4dae02f94aaa5cf06ac43844e1a5ce380427084c323c113869738e0109c204dc87f44e1a6d64b9c70084e11f5600fc9bd536b89c23eac87f81ab23d103be066817d01dd138605c84e08aaf163c2ab52f1896a5542973c0c109c3135c7724303860602ca26fc4e109be05ba330c2d90cc11bf611f86fd212200d426280b921fe3eac0d28b8e8dfb00d426286fd22a608fc05c90ff1f56585c8f446fd832a521426a91f08deb1b5c37a958926d51be61d6865a8ca71be432986fc98b70d241d6839298af11740de4be9880a0fd45f44bf3897a13ec5f9474180b21d049044beda5e24b9a1fcc3e708020fe45f64c13982a315c62d8c12a9e753cca8fc23b04861f82a79ce0b047a37424c4c5630fc126064c48980982b1c3c60a43a187425d5289fc2ad227d53be049891e8efb00c43be52ef851e59b28e0c56f2381332e06a92ee958b061466546978d2e2b12099c04729dd018e0318132a97f0b34b034743874e1d0aa29c12f28614f8604994be810300c404053d9a87658428fec6e309a5383670691fca6831d941218084a41312f4af14fb5860a2bfa778c4bb26b138369048fb5098638340608ef09f6b3bc40608fb51c19) (ReplayFast.packedGroup 6 0xe141c18c7b18fe0d2c0dc8c9d034e286a2a4c0c30135142e22884d70136142c0618c5e8a1700fc26b809b0a16130c09d80c318fe02fc63a972926f5142e0618c96895712e4254445388a2026c061972288a3031404d43c9879206ac0d39533195d0f2666181a52a6633720e4d65103910d36a0d878a81c71c44b67409b8136319c68480c12e31026e68480e319e601d41e48d1501365c6214dc1a502f24ee20f3c67f07060d341c2834f0b3e01cc268863281c75c5c06080e2836b30548b18c1881c70a6c6898c670702038c68690d92bd6504c256967f036a0a34228973d09565c5a071cd09070a1a0425085051a1e319c25e8033070607941bb825f069234449048bf309f61ffc5b387f703ce07bc3a0849f01c613a426b8cc9284a321a14dc1e50cfe19bc2d2857f0a925d141c181e506ee097c1c0834b06922d6c5ac83c91a2a0a6c67d97371a0e0f942438b6285370f2468a9745070607941bb825f16ea169463381b5051a09aca26879725820a6c16d84530c1e1794b8194171a2e18745b9445396ea19bc1bb842f0d9613845b1873116ed0a6e1a48b5906962d6c0da81e505b2341c1e095cd07de334c0c68aa2836b079433f866f07060ddc3148d1304c206d468a857b0abe142cba28b4d16ea0a6c31d8cfb08a6345a285c6291a2606d468a855f03ca19bc33f857b06ee0e0c13080c1190e0acc5e48b4d0b962ec20dac1e50c52344c33f866f036a321cb9f86650ce258b42bf8d090c2215842f2850b178d19c633f866f271e17942bf86108ccb07940da8c872e7e18a4689974506ee07941c1862904c2344c33f866f0afe34242b08b4c836b0ddc0f283830c52098468980c12e8a5c74669954d19f60e0c1c08385069602e46708cb9060a06d40d28af315e209b457a462983ca1144aa68cfb0c5233c414b8c872e3637c2314d71708a255341c18381070a023c0608c671a1202e425583050bca4b3431986351a1a01cc25c89270c524e12255cd1719f602e465c84ab00a64a9a2f9d46724fa4aba2c5c71f135915262b08d088a17345c2c38d0c895732dc68b9741197112061758ebc88a73314b9944519a2a0f2626a8d08845b0b9c9af943483c7078c5538add0b962b920f1c1e31542171c55241e38b9a172456d4107a0863bfc0c091148207040c8c082a11dad040e14a82ad1d8d02eeb668150810f0ebc04380bb041a49e207dc4b71df902ee1d7814d104a0d8c04386a9075e3bbc247845b017615342c08087075e20942158429084e1aa40838363045a3bbc247845b0176153422f838701f6040c1a483cb29f6078c309917f0b4612ac268422d8ce25a6c123857a817720941b180bb020e51fc04386a9084e10a4209842b079208b2227c6130b010f262f0897d0fc2091c15982990af617cc8da422d8176041ca3f8087104a109c214841308560ebc2f0897d029a1aa41b187e1045a091c791857b053617cc7674247ad565a0a116c66102a108a603a814e823f1c8457640bba8fe20942138429082610ac1d780bb15722aec5568a9b0d5a0e9c10d8aa9156e1b6408f884e8437116c19d848e823f21a41a3937d089e087c55e87470dbe114c55a811f150502ee41284270856086c5e8821b28fe20942138bcf043620942138413173a02ec10d8825084e2d3c36b83470d5a1a44412842707c60e9c114845107921f743ef886709021c7c1168c4d0dbe08743e7811f178108b6412842717a508a63488825084e0f8c116824704522f4a123c7df10ce120438f8bd2845b209421383af08a62c1a114d50d160d02ee083947f104a109c2098b4b17762e641d386d704522efc38f80ba8453041c4128413084e2e641a3947f17761ab41f183af189a1b7c229821d17722c1422883c9023e1ce205dc107104a104c2138b990dae51fc5dd868707c60ebc240885f0fb20f240a780bb1609086e083947f104a109c2098229045a2d2c5dd8b990e861a1c395821b090108b61d7882507c6104c2138229010e1a44116845f189a1b7c247821d0622114c123872b0a921d0c1d385c910ae21443d388091052091424081e517364bdc28580df2bdd15265a28bcb15e1091e1168c4d043a1a44a3f8087104a109c20983e3075e2d445cf8bc3068e1b5c35984db16120f243ee87df0f4a1994433854909021bec32385f90b164bdc0a481e500ea091a2c5c6a906c61602229c45f017649ecb85818f029108b6348947f104a109c20983e3045a2e7c5eb872108a621b430f861b171508b63958ba310ca217c42987d90e862d545a286d52a1a0f245784229820e51fc4128427082610ac5a98bd5177a2e841d385c90d1608a45ec87250d5e213c3604229904a10ac0838427177a51fc5ea868b0b920e9c49e893b075e1adc22f8c4d0dbe123c10e8bc50622142c98a86c500ea213c0a4882d020603ec1148bb5045a2f342c58b8c8d5f1f6443486ae8db32ae43a18aba878f09b422783c68d5f209421583e308a61b641e4894b0d5e054cb858b3f167630b430d8b36aa1b252c0a9970a97471a445d144b389663b5aa16c6a90b0108b622d957f0459501605080c6989f4a0c3b64bed97da0a9c6274ba3890254c436a8ba2a4f3022c1a181fe97971b5c1e4958909012e2e5c58c2d1795313e14a8eae89a31344b1a44838bc649e42ed4087875e5dcc241882506ce1b34043808b0bc5))))) (q (q (q (ReplayFast.packedGroup 6 0x3d8c59b8f630b162d2c7ad856316122d4c582886d1ebe0b445a8486d80820c9418e886c96a32d2c7ad8b5316a2249a5aac4cb05b22cea5a9c299051e392c0618f5e960b2c247b184c9002e00946598cb109ae392cbb182b50fca24d22b1cb4b1eb63d8c2b18f6d0ab2162c2658cb31962184430787011ec23dc423a8b0496a33d8c59b84931eca3d8c25c80c11acd2d2e2c58f63166e3dc40618f5f08ea59c47b04b0996123d8a5a4d55525912d1616a97508b173d8c2c58b0989aa3db22c5ccb31962162c4928b091ebe2d147b082a305223d6cb988f5c968b162c4928b091ebe0f4c7258b3f802e5d8a584c58b099632cc6588b0916771c043094b098b16132c7b086130b1624942658497005612546598cb116123dac44486111eb615c414b86832a4e3d72584c58b124a00ac59d93ed1eba0a745844b3b8b4a124c7b28497167e3dba582cb3b1ebd162e2c58b0505692cfe2cd8408960b13240128cb319621f922c5cf6305b22cda22bc4d71ec510262c3899c856b3d847b882b50de23db45828f5f091a11d42048457080e22b42c582d703363d6c1a98f2e8b172cdc7b1445788123d847b88b051ebe11d424682b50de23db47b1858b12ea0fdc4568b37058e065422b458b9ec23dc45828f5f08ea12344af8409056a1bc47b68f63166e0b5c16396a108ca162a204cf611ee22c147af8475091a0ad449283d3081210141fa8e4b115a257c4ba81952a2e199493b858b8b162692582cf711ec20ad43788f6d1ec6132c59d8612856b3d847b18b05056a13547b68b3b85a22cde26b8e4a856b24f45838f6d056a2c260618e4a960f132c3094b059ee23d847af848d08ea26a2380c7010e0e1f4257ad02f27350dbe352836e90bf0a3c42f4af1847600cc42b4aed8ec24eca19cd2e106724e4a56ec5612a152b6e10f831b2dd52af62f286c8957713548fb4847908e030c7754ab9a8fe2baa55ac1910a5222a466581bc9547019c0464829854e08ec4144aa1ad5a184a496c18d0a151f7e0d7892d2bad0beeab695d685070f4c1468ea90bea383414882a321d2436c0608dc72a2e402405c8f6d00a61f7c188828322764ecc3b29367280644aa141c0b9009602840ec808f0be24e8c17f82fb27ba0a0c89094512bed0a0e2f88f6d2386065414147df8182371c3ef91148e83575c0d780cd29d117d62fa90e907a63aa4147967121b517d61e98ea925f6010c2fa90db01723db488a80410e82371c11d87df10d32e3c0d791328fbf130c895474187a6030475445f587a659c475443d3855a1d04b7e42bd8bea0f4c15e40d781ae01340ce836309e604523a0c28d0fbe55342f580950e820aa415284d721a224dc2bb856f220233941e993ee90cb1dfc0ae4809a58e1bda39cc5710e72184a3efc2930f9f135c870474185520a4c14684d721c217acb53910080ff1334a4c94c480871d0483180430f9e417c153906f0546419403f90610bd60a34b4144258bd624dc97194850ae6118421286148e8717ac49b81d91a061b84309407f8e82418c02182931cfe0a44832828d051e417c02581048087419c3ef880920ce1d048318aa31e8e21940219071256a135c73f82c705ae0304830905f1b360104ba1404395463d1c021906910ca01fc836874126b2418a021caa31e8e419c03f906d0e82418c249886920e22a9c6cd962d2aae58c43a1808f0086474a434caa31e8e2194404906700fe41b43a09063256a21a46cd8243006a014cac087492506135ca448aa11cfd2a9e32182432cb12196833807f20da13144328d9a8c4f0bac38886269547419c05c874290db5adca854809a0ce1d0c833807f20da21b4262880890db01fc3e7815101723d1c833905f00821d04831807f20da08f40608d9b04c62a8a404c0c11b351f3e833807f20da1d04831886d20d24c2c4348d9b048600d426b8e7f101256043b087ce90db21b4833807f20da1d0483184c5048600d426b8e7f011e02e47a3958109aa1d248379283290a4ecc838853329592a8eba18b4915430b1c830494b80e21664258485f85d258ba407c2d72a2d202605c8f468f9f1d048319435251a4aac83082e5274641c203fc80f00fe417c2b987cf05ae5214207c53b0c2d01fe404906f10be41c42f2807f20d2124c9668591096218c4471801927d6103a03fc86900fe366a3bbc7772b0124ee3b080a890bf1d04831885f047621b2447d39725dd217e42f886d9b3621a6833886581821d0a42fc03320ce1d04831906b09861d0c05c8f4710af014cac08761255101fe3e79067097201fa429c591187d20a631f965880ff01643a09063047600cc05c807f1e8e1d2431692830ffa4184254928d27661614172951b20e120962f29084901f41bc404c4d520cd1f7e26a906e8f9f419c3a1c4d71cfd1d0683384d7018639fa39cc7010d051b6622c84190915112e0e0844a8d670edc36546af876e5d3a356c45f27d51a46233941e8d17119c9d346818d260ff41aa467f8d3a19c61de86cc8ccb1a7c44741318d3e0ec41b8412b826204aa314c82b0f8d050608e84db01d213f4407814084931a540f78bef0491109621293e48af71b8c99886128a930a44a9d450b809221ba229c4d709aa114404d838307020ddc1c2834b029e142c2298549194231fc64b8c792e4a04f464291af18f615ec1e08c8b059e40922bdc3770702) (ReplayFast.packedGroup 6 0x1f925b8cb05169226845a28b3f0c9e132c4928613179e030c37c8b7109c12d2659f864f160a132c5f189251692030c4ba84e10c2226845018bcf064208344814be3960a030416882d709c2098c481951f17c639025a4c34b01822c142658495124a184c06186e109c218444d08a032c320c841bf838f04ce240a59fcb3f1609101e327809f099200a44568407169226a2582cbf7160907fe1d981fe960b030c582917b09262f440608bef1c861384af0823b17e52c16060849317a22fbc58280c32ce212344c84bffa6ce26ca5f9c03509264934265877710ae497a582cb05018613845fb913d08e659c43274b0597a2030c5828bf30c9d2c1600b858b16092fde26a8bd097e713842398e00960b030c27080c117a2124c58284d517df493425c8e42960b03045e88b050082135472191b92e865782582cb0517a12f8e121823d1bb92f66a63899497af3b948064bd593b6242c2e489de97a303045e880b91f8d2f46249921f1c3e2f445e9c4bd24512f4670f91190926487c02c8bd1208e030c2708bd3215a4af40d287650ece4d9c3c8920122d253949a5864e97a7030c2708493243e01642648017031a544c2a580a103460efc39b876526ce48048b482d7275648ec9df91a497a3387c88c8031026e4dec0d59230979f2f3c49283ed12bd2f3e1f383e512392f361f683f1127918e626586b907160e3c35b83050c712f2e00b8029014222fc0df81c511d2268420a878918a52ede188864f091a11cc4d04b718642240a5a2c4cb0ae64412582c4d522f52b8e26582cf16752b86121885693df48ec26c8f02936313ec4d849bb892e125469a8d370e05219e26a8f289057136491d482189ae411a3f5c4d71a6d1f06456897507ee26a23c4c37d26c11c6e0ce8b448df7024c29494ac8daf0f4416295488d3f017c0d580a7294e4ed2345c2cd0c251a165e087cd0c61197626b8e748cb34744329cbb51f8918a632782a909c117d612196168b7b135c70f45b9870e167c47145ab82262c14b50444b8afe0b342bc44058b5630945ba85b918950e8e01d83a30b7a16ec4dd43a3936e17044f743a189aa3f021b0d209097a5a14403435b85c60d6616d85eb0c1d0d5626b8d4a868b022c38d43178db61a64386430f88a6338a177d2b104e5092674c82951d3509162fa90fa844725643968956828f4c640138146843b1a4c0f5835529be1b3a0f8c69504460d820c5c6532b160d520c4c3550c5249a208ccc3503162dc4342869f17ee1a6c6148189077a087460292cb0b4a1a6461d85fb03de0e641a2821b17c60c6c10f824510421e843d1865902321f0c0a680df06b1062e34e8c1d0d3e2fdc1778ae101d61a6461d8189043a301412483bd0d3630a4342818b06b607940f88bb7067a022c0ff42ef8d3230ec34f8bf70312087460282490d3630a4342830f176e07c40c582ef06b5062e34c8c3b0d3e2fdc0c4821d180a09243e087c70e8a20b4415886703150c3e10e8c05031210b4345808b2bc909261f1840507e22edc5ff833d08b24e720c5c21d180a06241de869b18524b2c2eb818b186a30bc19e830f091e116c5f1421d83121a6c614869f17ee1a6461d839707fa087418b868101be07bc5b882490295087610e8b2f03124b2c34c8c3b0d3e2fdc1fe83970d3630a43e387c30e8a20ac3f58867031630d439783a30c9e112c5ff842115c109260458188843b062496585a50d3e2fdc1cb83bd0d3630a433786b5024627940a780df00ea087422a8b70843b087412442ef81be2b8a0c4c189180a29cc1d082ef165d0e8634f8bf70d3a307434c8c3b2a5a1f2440580e90d0a19b4b838c210a1a57ba177c69f17ee1a7460e8699187654b43e187eb07fa0e843978c3483131a7c5fb8a730d3a3074074869b18521a6461d8685076e4b4c5e5839b0f8e1d1441588670316062459782ef082a2ffc36b86fb0bf630d20c4c1890acb10b4aef418b8b4a1a6c614869f17ee1a6461d8685176e180c0f885650cba1bea0c4ca7317ee3074074839b0f921e245708111037e06240c58153012e135c3eb4bcb87c60fc45ff845909152b8e045814a88ab0ee457141198232048c22a87468d170ecc19e8486843b087410f868b17c52b8e0918ae288ab115459746cf86261b3a5e4c05f1bb12f1e0189034978b3fe45ad8e948cc752dc059439b8736198a43dc0eb01ce21ea3ebd33f16b63a7c0ba8e868d831f5c3604bc3a6d248325e0c631046618d25dfd54f0b3e125c0164bbd8bca18c2279c4f309ea4f8a32ac7612b0115a623a829129c5159e2b386550ad12eee178918a931315744c44bb980822b725dac2e705d6468a5d8d63d1d6920f606085539762154c768883d1d7d2ec62a98bec974721b495b4ba18a7e5aac5bbc4c916ed2e7e16a8616848f1c2c1234b9d85aa5b925cdc07f2d552e664399413001e4b3a5c6c5270dba14fa123d68300fe091a5c5c5270a7d2d161b1961d16892dde436860e96e7135c6d24b678bd60b14b414b5b830205ec0214b5989ae42aa39dc2a505ce1cea5a9c6bb0d7212b25a8c2c50bd6213443696a696970a945534b3786fa0de40de4b05ad7a043a436c525099e47e22c5c2c30209158e1d583b3042d0ad65848f63166e158c15a82d105b212322b1c017020a57c415ac4cb0056005c58485631eba115c72582c72ec659bcb5682b48ac7)) (q (ReplayFast.packedGroup 6 0x2fca31bc9f113d216de2db890e87cf48d48cf82f11f810cc64a989570e5625620f3c2b502ae132cac1833103ce34ac30e8c288663132c36442f989964be4365869b0c1d079e2659583183a079c2c2863305f218dc3188465123a16cc2d78911130e0cc499c952b12720f9c4d2491d83ce161431b8c1d099618c423282f90c66560c4f889830b6e243c19893392a5624d44d083e78c3a0f9c68c41e7856a125c24981e713e227a49a1890f0b9a26e20f3c0bf183a0ad41888497002e124c48e834906960ddc1c083831a3211440f3859f09160cd45e7897e923b132cac18497092624749a18c2f1222172c616491d8996560c48e861d2a5530be0ab872b0b9218744894c2d937a17244824c2997e6184a612cd2d184a560c6994c258926348c35c8c218b0e19044f44c1d8996421215ac4cb210a0ad260cc31513f227c439389a097ef132c26483b72e9a122a5f9c341176f2edc4fa89f10e5a26825f7c8c7117e2f8e39588c296770c544fc872713e10ad626588890622055c0618be3056a0d241a5837707020c3c68c8c8d19ea5c9459d848b08ee33f44ba895f115a0f041a98cd7032233325f1c0c3018a132c44486b50d6e323c6358cf71a36560c1578d3317a60aec67f85f3017e33025e9c93f126a1c9449c42b5818a132c4448493056a3bdc75a8d5300663be474f88591df5108e19a94fa862b2f4c394873114010ad60ab849709260c5415d82b508ca2f8c30684230dc21fcca7d87d1070e1a642d1833f0bb92f8e5eb8be3068226825f1cbd717c61c841a089ac97c72f5c1a089a897af2f5c394872f14092f5e4fc872313e90ad626580c5062a055c15a89830c3a183c4fa8571068226841f5872d1c0627c42ec86711372243c3f2c0791119187618a84c9004a1f9215ac3150992009415a87e50c392f4e4d687251349187606281570996183c2b8833506820cfc5db85d30ce218cc30e84770e5e380c4e0891317a301e444a461d9322240c4ce89431102187403c8e1c976f2edc4d4872b13492ede398872f13f90ad6062831505760a342648029092644046de910d16762edc0b881a3017e0ad4a80840a976f124c886910126fe443c25e897896771324014817302de427218ac4cb092e00945db41578996125c012815716760c5469a8d37176e48ea498c5b312610c5626b8b3b02ae0c542658497004a329c6558f29176f511c3094b4994061b6cb0c4b3b862a13644ddc4d51e0526c6155864e91b7132c59d489b8efe4ac49fc469f8766086a203d4fd1e41055e18a8407092a124c78781571e3212d42808493062a3c3c4d88f208cab125c24a87031141101e26b815782ae195418a8f030d3e101c7e3469f91b61a7c0ab865502ae00ac00b801f005222c44dc80bf016210b42708947063a264234fc89b0d3e3f1c46dc493243e02f45db469f82ae195418a8f03080f1a7c203489b805213240ab889b084205c485691191376236a44dc1570caa4464264802902d6226c85689bb834e48c232ac3151e0634dc88c8d3502ee060432a90ad208e1f444dd84f511411a7e249921f062a3c0c0ab9423234a0b144154407880e138232ac3151e064464265817302ee4ebc85645bda676183a203c2cf1055055e34f83350d3e03140ab41c3a5061ff4b4b415782ae070c32a84070c9e0a3426b91191c3e2edc91e85bd128e58dc3aa41579692070c34f84070c9e0a3418a80c5017e055c26b8bb797a6387a0abc15709ae53d488c8e1f0ffe2dc63ab89a696931a7c2658585066a18ca59fc02f26f1070e34f80c503852c162d785b312212476265863313d60cc43bbc5c91219070e18a869f1ac2070c05f8e62838724743bb8407062a3c0c25c80351d5a1a7c32a84cb160a1d24a4881c3066a4aec3b2880129ea16143198f2b0c3a251a582c31509964a0c3fe94692d2e3caa48ec3410d3d1dde18a8f03123a101a34fc4070c9e1384246869f0eed247625c89908eef0c5475684731e06264425a8f188d3f101c327828d035a06143bb80bd09ae13843278fc70d3e48c23bbc48d09c2193c0d68473030a0c5424980c7132216f43ad87770f22074403c8e2b1c3d16f64d385bc8eef11cc00f875d0eb61ef43c8832728164ed232ac4070c9e0a3418a865509c202fc062877709ae358425c89b88eef0c5488c8f031f8e387c4d3875525061fb49184655862a19545db8eac8cab2edc0d64407862a124c20346398456168a203d21f09ae3c3a18fc57305b50c562658017160a0c5420380c3091a0b64b8f84310c250c5658280c117a2124c18a82d1058e0b5c16c84e10c9e11cc8928dcb21ba43b401a84b92e8602e47b84315960a005cbb180c309c202e458280c117a2124c3278473224a33bc6768dcb17ae0ad401a84b90c721ddc18a831f0caa4a323bbc4b9006a132c49a9731063a0c9448c8777061118e632784cb21ba0a8c11d835311f2247437c8612880f2c142658495167e193c5a48b450c720d2c20389250c22184c06186e109c24cec1518cf8880f18e45828b4913422d1459f84cb05a20b1c2708465080e257c5b889030636250c05c830908c24d725b8c6f9075a52f43074639967e193c4ba8b710c72240c3e0c09f12ea22b43e083ef040a257a31ccb0512ea2dc416884e1058e268459f864f0992009418d89430172027c18488ad0f8218e41f7895f0692) (q (ReplayFast.packedGroup 6 0x5bc376908708be05dc24788bf076e1cea3e0c5bd0812079c8e689911a12342c24a933b0996184c4dc97570e77079c0ab84cb091a59ec87882d9275e3b5c843817717c6231a2dec73b0996183c20481e70b7a47342b8873b02e208e40ab8017003e1f040468df3122a1cbc3f289b8922b2f444e047c182ae1cec2378671176d16f639d846f02e208e40ab8017003e11e43e085bd0ae615c4868823b1b7a2edc338808c8f83055c39d846f176e055c204847523f61cec15ac4cb092e184c30782d505691cee0f381570e7624543e08700922b342c23c8ce48b4f169c3808d0b18d608ec67b473b83ce055c63381e7185a055a2d3cd0918d208ec67a4223817a0c120b8c22302e21ad42658497004a4a7417cc377288d05c60b882f9092e124c48a85a724e6176a2d3c73b0b4e2cec0ab49158e76169c0ab8b3b04460be439d81e702ae125435b86db26761f06684847919c51cee2d389030446055c4d0873b062a0eec94e473b844605c423492888e47280439189fc8447088c17c81570b4e1cea111c5a713d6055a0b8c5a702ae05c4481822302ae079c2d3817112061f0435a88fd0d32243c394831d122a342461047c18f82240a3f9c0b303e11f0648787311221088e489872f121d05c617c84cb092e00940b8924504461ad42ec9448844705c4265802b0516169c0ab822306da196618a89a08447169c0b8815704462cea185c72713f1088e265802b06da0a2a0b8c5a705f2055c0b887c112860c2c32c82228617055c3f9895b0d6e132c38083810616254c31987310bae255a3f9c72912a51f060b885a703ce055c26587c10fe6306435a87010c6a342467e82e91a611fce0f3801f0d6e1fcc38080b31a1233f41738cbe8fe7132c35b87f30e0218cc1c18c4c8fe711ac18547c18b4e0be40f38157003e30bc32c81f101661f043f989fd0e4e500450247f382ae1cb4391940114011f060ab89a9134a1c7ca0089ac82e3169c17c815702e21cee5db86598996176430741f18cb207c45da82f1230107c67c682e91f3905c60ab81e70b4e07c400f8171069611943f986e10716118c3e880b30d320c5439d8c2d13411cee24991bd23ea463c39d91011f5a11e45e4417183e21be40ab81e705f2169c0b887c1124246f439d910108f22492490cbcf185a25d23e0c1e702ae248461687c0924346f48c7892112860b9c05c8fac9243314c0ab473ba37a463c147915482e3132400f802905b60ffc5a48b07124a24e437c87270e6224fc232928b124205c40598bcf2aa246f48c78fad0e763b9a0f8c2f90b4e10240f38157168a280c12d81f1018d08164618731117d07c626585730c22081412781e50bf2007c0598c4d03e231e66168c67a37a314e23c910083e326844af8943133607c44ce4c4d892e124c2d1928b29f530b623a847721e1280e2b985bd8996183a2d3c2f903ce132c26484950b4e0ecc5018c2d09120e2c1c0845f08b216f2625c2e912a530be26586330baa183a616cc2d05f2169c5018b07082a0ecc0f384cb09921254247838108be16f637685bc985b169c1d981e7184b0e2c2474a038b4e0ecc0f38a03091d2d2626585d90c21280e0f3838b0702280a2d3c5a7122a2d240f384cb0056007c48785a908b6117422c94fb11fa02cc145861f0cb1169e5a485a703ce005c35b845f09121c042178d092a9a33f4b4c8cf5051e23e25a4c5a703ce2c161bf837714071c0424645a783ce055c489890f0e561c84488936d12290be60ab82f90b4e280c23783b7076616e632985b91225280e0ab8bb7185a27ae48789030e5e244a329c90f0766268217cc2f90b4f10246958d2d0c390be62d3840903ce47340ab84cb05f2184c3078bb70b520e1c6178652921b541c1964777899600ac16282848ca72434265802b003e116c22f845d08b223f448a964f01660a2c31086528b4f125c24993430b3e0dec2d3891302ae243c17c85b98e5624422d3c5850812079c8e68d2b1a5a055c38085b923f611d42d345b9892e124c35c859f0e0216de1bd92d48b4f125c249899d2686240a204c5a509961b240f381570b4e193468485a5160a102430e8bb6881316940f381570b4e193432091d10b5e102424b84930b520dec1d9859f0eee27aa2d7c4cb092e124c2dc45a983ce123a2d3c5a50812079c24b849313d24d0c2cf837b070e0be42df8a03091e2682204c5a91692169c0ab85a5160a16a45a485b70b0a079c2658c250c9a16bc6848409134a277c47186330766122411388db185f08241304c258b522d244f885b513712c162658c248b6f2c142db89f09693169417c8c2d076e26842d989028b53169426586c91406169e2d485a713e1280e23781e702ae280c5a44c2d87760be25a4c5a5092a27c45db89df0c9a0c543068d091a162d22501c46f0b4a055c24a86bd0e621afc3938bb713b627e430686b70db6280c692961898531adc610c6db0fa11a061cb8680983b03a4809491da38e46641498ef687ff0ffc7738ed705463ad2111c2231285102624991d10b0e471a15ac69b0afd079e18882b5183a079c204849702ae132c0128c21123a5122204c493092e166c0ab837707020c3c68c8d211a5634c42458477081124762658157056a079c48e86130c3a308624984970b36348c6968c211a652fce499821092ff09b431091a2923b125c225860d0d36) (ReplayFast.packedGroup 6 0x940ab8497002e1254014856701be045433f84f506ae1cac390896d1402117c97a95e908860cf416489110b02277c2fd962a86af055c24b849512de27f41ce87250d1a281422f92f52bd2110c1f1833d06660b241ab8913066216043e389e30f4e07bc56d4567816a1226062814a85a7132400b8029021a0ad4357853e856b02d40b8802502ae132424b849500522fbc3eb810702de14fc1a083e70bfa17fc4f189fd0d4e1c9497a8a0482e3005c1a080a0816b11bc01281570992005c014848d02e259ec2138415085e05bc15a848f076e0ecc1da8bef0b7204343eb82d3081202d43259115215205d482140b5802e00a4086888d12d603948098fff04762f2c05a8d8a881343c48438175204d0ad6265802b003e116c22f845d051618d405981f112a6256c390895882e300940ab84cb092e00ac00f849302e2123c1c3845b08be11741428635016607c42d1895312b6253c30d91d10c9648e20b8c48d011200940ab802b002e0dfc1bb83b7076a0eacb328171020a0f9c265802b002e00a42a98289082e0f4415a43e7927a0c4e49c872b12690ace01484c902de2634465889711ea06fe0aa81bf008505c624b84950e05022604495df02e2022401284cb092e00ac24982b306760a1420480bf01860c4c47c89190912166c49883e68913132c24b84930b5e18cc244848a881324d41b2c0c3062758cc61182a126a2463a159c089091905c60448343091902260128157099600ac00f808902e210b4218841708520a241b2936506260ecc247821b08ba16bc1594313804a4d940ab8223192a0c4c2044485922627044f1915312dd10268e79165047a243a1b2c4cb00560a241a1833b0446325418991a122ca1f0447c890104da23f2189c647126a0ade4ed860313e9079e64a8eff234245943e0829911f105c60448025099205c40f384850686088c15b86b325f25a2215bc5bf17a9088e24b802b002e05442bc83650421079e0b88089004a132c015801f26ca079c111848f043611742d7828505671fcc4a94223892e124c1bd83b30b3e18da0f3d2ff076e4be42218459091d05c6012834126ca22fc012834126ca00a4264841502de10bc2138089002e27d44b58171021a22343eb80e52c9a404c82181510abe276a0b8c15725964a5c4f8845f0e3e27e2044c49324320094919817103ce0d049b291cd01123bf4161964d233e1f8411680b91f81022604488be83cf132c00b80a11dfa022445182ad05420acc8e6919f056e1f82044d1131a5634b40448177214e063c32a84f50fa105c62168417099600ac144919f004a48cc24981711dfa0a8449a892726ca03148eb4171802e0412012c1e704460c4c22d92970812009439d8171091a34ac6968239002e007c46d82d52a3e023470c4313804a088c18984cb092e124c2d786330b5212261bd859e86270094189873b02ae102491a86450446079c24687771896467a189c22303ce116c189830706f6123a189c22303ce1224189848c8913122411181e7091a09e41118409004a1cec0b88239002e104c9cf951f017a3862244c22308b610240128d2b1a5a079c2658309061a16dc38082c50c250c4e265802b058a0a2217cc45b060d009611184cb004a183c2b882f9076e1b3217cc4cb004a183c2b8861304461cec0f38157092a0be42d3831326760e2c2b382c509110c4e189848c8b4f088c0f38381091d159e265838b071e33fcac18d33060e0ba419843138996184c20a84c9260e1bb217cc4cb0c26088c0f38157002e00a41bf8377076a0eac3e8848d085a0b649d782b5821a1f5c5f74025844605c411c81e7004a1fbc58282230cbe1cec0b881e705f224d44b5831303d6254c67a8cf705690be6190831b0436246215ac7012939009611181710472079c26584970926183421785b7004a0edc9ba949d0c6a21e2012c1e7044610bc2db8171047218345af84cb092e009424985dd056a168ca7d82f929390ad60b882390c1a2d7c111842f03ce132c24b802508be0be424442238e7616f40b8823902ae159c41382b50446196435b89a1176e0c6c32287010c1a250c3178d3084471ad42b38827058a0b5439d85bd02e2079c4d0831b128620b438085a707020e0c111482d8b7a0ad42b3882705aa1cec0b882390996005c00f84930c1e15c44c887e50ce24574046823b1c250ad62b3840902ae34b46958701056a2eda413c73b0b7a209c0b847ef8056005c3f745678b7a05c439d8567104f249419089a08acf055c5838567104e5a845db48278ace2c1c265820f0c1d159e583873b0b7a05c420485f902ae125c249860d1336268418d864513d6250c0f28567104e20b4422899d24e651fc32c4b078b7a05c411c84cb092e00ac00b802512be2c1c306899b042e07bc67a8cf728912c1e265860f0b7a05c411c8157002e007c2498bb70d3619c4501c99111021f9404680791c2527ae0ab84cb092e00941a496a1176e0c5430686b7289124860aa90928e77132c39d860f03ce342c684861c8f835b6c0f581ed12d11cee0f38d0b1a1210248e685bd099600ac24a85732676452c39d87010c1a1b848de828923020a5c24689248e77079c6848409239a342c24a933b0926471c2de87c10e761f960ab849509262edc980899d094614044cb473b83ce43c46858d0909961324014848d0c262d54b3d84151dae)))) (q (q (ReplayFast.packedGroup 6 0x22418a89a102ae022418a830b02ae022418a89f081cf06240b98497002e125401480e70a6e1c0c4b68115139603ac66743e5831205cc00b802901ce14dc4b68115139603ac8184371831205cc044802502ae005c01483e5062a0fbc1b882cb0a6e045408189f087df055c044865907cb125424b92f5031205cc1cb92770e1214121cbc4c900520db40b743718e461cb43938a048433009416581890112055c1a486a518520c544d083490d4a30a40148173099205bc00b8727131a14dc1f4810f075e08641a486a51852132c0158017086a0d8c05082890b3624fa0bdc18902e6005c01485a70112040c4af8157004a02240c482ed02f61962176c173099234bc7dc8ccd19ae26840ba864b061d05ee36d86b702e6132424b849500521c0c3e886a3132a03ac945903102d60fbc93b89748207055c39387310a6e06240ab810302f640c423b8ffe82f705cc264802902f64a2c0b59277040a0b4c4ae80eb12f50b4e1f48920840b234c07588de820713240b98497092a00a4384810302f61adc94592f50e0605ac66b88e902aa260a0bdc9cf01d625c2081c497092a333c08140e782ae062404489a50a6e272c0b980250992125c24a802906920b2c0b7898707d208140bd889101ce333c381903082f71a941a48173092e12541d794c906e21c0cb268cd9199e05ec647420582e6005c0148205021d0b2e35286e1083e1c32102c3af0d4a05cc264802902de261c1f4820504334bcc8498c7922020b2c0bb8ee6840b132c0158017086a0d8c05082d28313081429d81890a0907be5db81568313081429d83e503de0794176802502ae125c0158017092651fc10c821703121a6c980872f0af219c44f4896b111a243c2d289b904420e5c1fe869300f22b2a1f2d47f02ae0bb42de893303de0794102821903121cbc4b589db0d2a1a0429c85670f9227244e989b91016136c28484ee843300ac00b8bf3043107be10281ef07ca5a840ce813087cb081404481570a762eda169c2d3127107be044815703de16f45db439d892a0d96381833786ee4a720f7c5bd073a0bb410280250b3e25bc1b2891303de4594249891303de45744fa83250bfa452c49e80bf0a720cdc7bc813521a24dac8b0436593821a541768397040a055c24b84950a7227345eb856713aa136c28484ef101a1d14933893d06ca19c497a889513160f949a6459f873a0bb401281570b3e1cbc4b581ef0c0245922cfc39d0d1e0bb40ab872f040a124c4b5890f0ace14e44e989c91372136c28484ef101a1d14a96888d2596167c90a439d840a14ec1768157073a278c39789da873b02240128157041e2eda176c089004a055c24b82ed073a160410786a1176d0e76044899b05da0814044802502ae124c4d0853b13522edc2fd921b22ca16a448181ef03da257c1ce89248b5302242d792d085db16f404485b7133626a40128157092626845db85fb2436159c4cb82ed28fe16a2176c02b002e0bb22dec53b040916de102853b0112055c00b801f09262edc499869b0ce2280c48145af8bae26744c884a30ace265a2d4c9910056005c3f284a3042e175c4ce459f8bae26e425189e88acf1254249850083d7125c0f581ed12de50b44f1450582ae02245db439d88665a821b2c01700521a744e68365112a16ac074903d0a2e27021b2c69d139a0eec24a84930da2579c2eb89d5138227b428484a324290cde44a8017005227342d58c1c841f125c19b418982ae125c00b8495003e062410789330d3625bc4898bd713ea4bd4192898b07ca19c448a808d1c060b246f941898056005c01489e328fe25bc10b83bb2e9e27344e08189112a044c0748517207906264e08695072e07940ab849509264b2c12a85d72bce27d461689ed13aa0624251864b238d0cde34d858085a70a242cd4205811222b40ab8205011222b414f937110ee14dc45a8029002e043c264849509265a3ca3f837d114e141407488b90a1a40f214fc1570992005c24a8029118e14fc39688c30cfe51fc34e81e7821a13da0b8c9f113f21c7c4fa4103999a1c0a05ac103239e46841498efe8113022401280b503ce0a7c1a084cb005605c419d828482e30d0c49a859f126a13240158029082610a40b78171117e166c46287d6853f079c05a8089004a132c24b802b09260b4c49a8337050a254c1a1890f053e0eac245838708be11641ce89f91306168c4bf89e8853f24d42b3896b03d645948aa829f22810cde19d80b485a70d0405a41e7816a079c16985a90682009404484cb092e00ac24985af06ca0a1414493ed066e49c437093ff0bb916be0ab92fd17a516a60f380b50112009426584c90056005c01480c3085e1064218842b0ace0a240b7859b11461f5c2d3c53702290b4e32b81e6856b10ac95f41e783ce51fc0f383ab016a022401281570996125c015834104360d0c1f382850bc60d9435484290b020d8c15a41e7816a0224012815705a6079c2d385a90c7a16bc1a083e68b5f00ac14683650ace030c9f696d51e0116a6706834107ce159c8b280c3055e3bfa2d3c4cb005610b420b83e70512167e06185670b375b7c8d08eff053245922b3c25519290e76265835788b65a7a0f3c3b70d9a19a434d92d9016a00940ab84cb0056005c061834104360d0c142821103ce5b7c49e8721127d0cf62fd892e85a70b4c05a80890b4a) (ReplayFast.packedGroup 6 0x262c35489f501d227f42e3849709260eac11183e325e6107ca5e81e5041a15e449e89130bc20fcc1909273118e25644a089cd0a2a426a111c3ab08be1adc20086e713161b4c35489fd13ea132c24b849302ae088c93983310916123c213834307ce113c48983c703ca1f743d2839484470eac1a4848b091e109c57183430bc2088a0f3c6a1185103a64dc81e7137a03a44e1872502ad03a64dc80e903ce26f40ab873113220d0c1d9930683cf03a41dd80b7253a2702074c0e9016e2702074c4fd137a24144dc84cb0056005c0149371110a055c07381e70a0a270c3948991076e51fc10d86d912c6044c31a8947051625e4074861f0636408c816826d0682249a282c699066e30a227ec905137200ac00b86bd0b9213f42f189b5016e27040ab87310e4a26444e1845f056a258c10b909089fb26e40ab80b70e621c944e0899113861a8422f8c2906ee114c188848e89df272c4de849d13bd136e155828289471a8c6144447a392109626a91dc883f132cbb7860e8803125c24a83492e010fd670689852b3257221f7c38906090fa61be838d04cd0f961848461126d0cf6113916c823b02dc08e8a04856f0adc49e833d12690ade15b85ff0bfa278a0a7c38d06f6053a0f5c1e503d50f26b8a9710874f17ac36b439f806a57f21cdc29129e10e6615f8424872b172456d437583460f221b8c08f27010d96155976c868f12fc37e431588022fa210fc46f043d0c4e3948c5c83db04e40f6430b908e46fa176c4e32e0d02de37780b685a702540478552853f00c499b40e18f36038203bc00100ed092e14b873c84435a6c9fb421f982a458a10ec031117508662a795fa840b130c3e241ef80664ec20f6c03f0f5106260ba93bc82e313348c8413185462772072c67f10b502de0b88141023a02dc0128157092e005c00f84930312117c09889bd13e207b424783b3076a16e4448808d0b9601e4072895724e6178492040e582e205040ab811d0312117c24783ab12da0ed444880b7076616e41ca848d07c627c418d821f043a092c1f387a32cf61f0c07288c283db05c409889f1137a055c08e818902820094265802b09260cec19883410626184c14285ff03da07bc4c3826d234e12e40628dea83df117c37383e1082e0e5a0f6c4651c1a0fd44c341318282055c08e81710312117c05b86870e5626e40f68311040a122c1f181ef0dbe274c2878219121e0e9c2e686c5109e1f64098821b066104c60ab834106260874975896b0262260a10cc14102ae1cac4dc834303d907be0a08157023a05c40c486870e5626e40f68311111a07bc1a1890e83df125c24981ee840b125c24983b50ca622340f7d53f043e0884198927313d107b60ab872b028204740b8818908be02dc246848f07c60ed41d58653111a25ac2e6851b261e259c1f38851085a1f0c5f780e581ca0e6a0c4ca010e5627e20b8c0e702820edc35a811d004a05c45fb848b0702117c3e8869b02a905c60738141023a00940b8975702a905c60a083b7260e030c0a083b7260e0d0c35a80250622114c57183e30996124c10d834125a61694a60818901ce0094a3f8017005608540f78171093a26e449384d7120a17ec0f68ebe82e32534485892f02e225a20f7c907129224ac4b28171873208720a0c1ef016e05c44af8991016e159c4cb80e7132a009424e8509133624cc34d87e5120619c41cc888100f205020bdc1af008505c6a3f81ee82630eac22c8413091504760ab811d0e1e05c4392872113f904760128157023a039c102817b2eae04c44f1417b82ae039c390811d004a5d5c0bd4205939a1c844e441e781ce26ba08ec0b70432055a05bc157016e1c3c5eb40b782ae11bc5db80b7140a125c24a849303ce24cc34d930112264bd44f689f5073e0c94110898b0d6216cc2b38671068e111c4ea8895023a1d1c3d089150495079e05b802513c6039c4e68131893a2702073c017092a00a433f869d2e9e14e41d881e6816f02dc0738131040a055c397817b004908160ab872f092e125424989330d364c043388bd71392243c44689e90ace4bd41cf86b10442274c4c184db023a14341a3844706ea204427e84a313710626980863282f703ac4dc41559386279c24e89ce826314e414f40b782ae11bc05b8bb702e6005c01481310cfe51fc08a413182e6005c014947f021903ae4ed849d1391039e0ab846f176d02de0b9815708de04c45db408990f625940728886804b055c0aa82ed01ce1ad424b849506ca14dc07393710d3205ec075818902e602240128157099200a438686e102de0b4c10280b7253908168188fef02f23ffa05bc173005213240b78ad1040a31e405b936885a70b4c5ad8ee702fa3a1a169d0311fde05fc737420582e600a4264816b15a20814169895d01ca21fa0bdc0eb01ce06240b98017005205ea176cbd702aa02240ab89ad043326a439089a082ab03ac073818902e6005c014815502f7045433f810c82ab0554073818902e604c20aac0e7031205cc264869918520ddcb4741318992125429f869d09ed040e098964d0cc903aea3f80e78112055c5db817b03120dc4081898707d203ac0148173099205bc1f2928b11da055466b80e6820705ec07585050432040c1a486a5185105ee0448157176e02244d280eb031200940ab821905da30a4352817a843308640bd40eb82ae)) (q (ReplayFast.packedGroup 6 0x42a2396c1a3034a22a474847238e162e7a38dc4f52989063e06b8d1f031e4f7a386c5252c311c26385819d05aa0d8c221844508b20f82380c2d52d4d1bf616087f08ddb4b8c76346e780265762370c235177d1b7e2f582c52c291b764fb87968db714a426946d989ae48e22b1c5630379195632a87f08daf56949eb46d38e160b6a367d59718611b16af68e0c8d671da4173975e8d63135481346a386220f8c239848d16b91a6e2f5968308511a6695e81a5241d1a5ea328750801b00f4006445d80be117234ac1a5078205e40ae4691833601244378de28d1f07548ac468d8e160b5438d96a7033a1a041b1844500fe0964612468185aa27822e4c5c91b49197e0e994068cb304dc7394657a17a1956ad7849a874f14a41d346538bd60b14b5343a7832e0e9a31bc1371e7918be3bf87ac872b1794ac183948c3b11cc0c4460585462d3a301c4732635046e174811a8c034bbc6c245ff8b5e138423b8df08bfb3e4c7d292ef1fc117ee3058b9a8bc30ba497787b3281117761d5836a81eb00f415180f48b9b017c7d541f9801607e22e4ce0325f6378a07ac18301e916fe00994fe8b7b00cc42c45b98bd60b1c30845b7806a01046ea45af88e6310a142c301050916a615d86128b4f54d477a93d6802f005c5a8459f802e513a2bcc0171719159e00b88428ac7005ca0e454f802e1a422a5c0172d6104ae00b812a86e3005c1b84225802e0892092c0170249152600b92b68a0b005c8e944fd802e47e2277c01728c103f600b80fc89a7005c9d244cb802e4e12264c0170db9128e00b93e08937005c4264499802e134a24bc01724c100b600b802c892b0efc1e091af0085124e16a960689170e6c2a4925b008512269718e98890b5bbc6de445daada510a137c2e702c30f040d7947b0ec61dfc958826f02c1113e00492a884df002c137443188ce4d6c1864275ac760a220acc15904e90d0e2af823d068510ae37583de885317ac5504395802e179495b839510da1634307973b1779105e0be874087cf0a5cb9643a5a84e43da1cec29505050e5e01780351d3d0e5600b85e501222e8ca2443438c0a07d41fe832e828b13548904087828a021a19bc2e904760a3c4474215842a084c0ed86ab0d050c5e11585d50f9909ee822901d28ce3ce2100c20115ee2c2c18d8b1a84030804579831d15f9080618c8325162104b635393da81ef066ca8b808f0a5203da07ac35301ea07e207bc01701aa01242a5816b199606f459b8123283a04b4a3c810d04f60802078c0f7000603c215bc0170fd10ad659b96cb03790aceb43870b263d08d600b822f046a00b2136c34315e908de4be92c72ac1088e00b93eb23fa49ea107d5610f9a25f20f5cee1037f135476b415780ca08da0aac4d52295050626b91ce823b08ccaa540eb850a4b84a3640b781220254184402589b23bda00fc0c11df1005e012801f002e0502015c4d5226500a63f091b50d8638f200bc0170d5e06fa00bc1bf01d6007c265802b002e00a405b822306860cec1a0811d12260a144ac893d03d6055c0aa88c528fe083c08a82b7082e4514136898a82ab007c07581550b4a02dc111815709120d0449e811d0686244c0f5833b12b227342648895074a1b3c3d187c30d2e25bc214853e84470edc22f839482af117c1db848a82ab4b4c0df411d89960d0430940eb803e0472074c37d2791007e00f81be81cf44ac09b90508113135478a401f8cae125c00f86b50739007e15981550d320cdc2648017003e00a4249937128fe1b341dd80eb041e03a404682230a76039c15a816f2af202240ab84b5098636320abd0031fe205e481940eb8d3251fc9b8833702ae0c5c29d8017092a00a408684f701d50ace94e8337062e0e5c19b815700520ef41d88017022602fc062831702aa132c249853b01d203ac7118b3707ce4c04044863105661c4491f9052866f06fc35a861d066e06fa0aac34b0dc2055220fc4d5226d100626a8f1c87e7060c0bc8ff282ab1ad434c87d081d703a45ec80eb0e5205521f3c8bf115a1ca4465419383265c7a15ac89f115a0c9445f42238446475425c8df6844712d42618df483cf39e473482951cd506fe0f381bf092e005c00f8157023a1a8460c8223056a0d0c34f83b3091e12341c5845d086210bc38080b3280a5cd42c042b5837e055c60c822303ce047435080e9092e005c00f849307ce15fc2bc860d192a0ad41c48087011a49021f3c1571832047426584932d360f9c246833b0c6a5c3c11043e78d42125c0158017085e10ac380877a878f0f044ec41e783ce06fc1cbc5370239079e074849b01d212644e341bf83ce06fc0a0845f078e0e5c24743c7828202dc015801707660eac2b185e309090e5e0df84cb03ce183c0748493018a49042f1833f056e490c25a84c31c4d097612e85e2872b123c0a041e78a6e055c0f381bf01d203ac39884ee83cf1b6c0df80e9072a128c96c8bd8837f06fc0f3839587024a22111c45306220e041bb848e837f03a411181bf02810cc60459648837f117c05b89f513fa171c1b6898b037e577caf49601127a2f3444a89130a364c3a0dfc45f06a2132c0df861325b2125c33491e90af2325412c8255091d06fe05b845f068259ec20a92970f12231c1cb898b112a06fc0dc88f0844702dc111432186f60eb4110422392de050435b84010dce) (q (ReplayFast.packedGroup 6 0x26f6863856120f126e689384172205213e11f884e936b05cc0cf85ff03a126be0cd93aa935b076416089370936005c13a83d728a126a615e8d0101ae4a4a4d2c48d0bfe29824d0d5a304e926768f582f12311266e0d280d082c30bc40b0400daa32003248dc42b1235265e09b813d2029246ea5795f6913705e40d294a311361d8a3bac1ef0eea246a4cac1a52952534a4c8c0330062404a31bc13d0c6d26360bc94f8931700cc0189016930f0694af1498391d23a1a4bfc38d2841187e5398a4f0c3e29b24bdca710e4229ca17ac13d24b104a6b31954305ea04a24a6cb5328e924e609e976a925f14fc44093fa90df14a429d9554825304a40de473d82f61cda383d0fb027a4772376c94d129204ec7fe452b87b2140c295816a8dd305ec49c45a98bd616a20f0c6e903c1039e073813d125d1bae1ed86e910dd1b7e7e194851ef1119e39e8f78850f0aec14343d185ca0bc437641e18dd612620eed737058a17ac36f83d10512009c0ee81e1061a23ec1c5837908ce583438396c90c2925e65c2809f158125d678f8ebb25de3b32476c8ed1e2d212e11e855f007a212a4b8cf9305d23f824b7c47512db1c44602496b86a6061c0764969847a54224b3c4d51cbd25969cc8e0d055a3ba24b1c36513022b62471c8e328f52446175881a8a37146c288891092bf4b8c1f2c3e52cfd25764c4915a903712ec40d495b808e13924acc5f12b8a498a4abd2fb1be1254e0c18870929f162c8c047cb806a1f2a4a6c13d129343d46fb81372051250e09b8942928f0aac14a918e928704f481e4941a292348a49ac1970a5224d249fce9f213a440249ecf631f5a05e47a8418f81aa551c0c745638ac622a249ccd67034e3592495c5910be224aa053c17b014d24d64548ccb122e4ba22b1c529012601340c88ccb0ac524ce324832e89cb096c55144cb82f2210c9a543438c920d0a039c385070601cc265416f89c613940b749138c92244a498cd951c6204e46e3492f827640221a1c2ab068524ae70484d2924f0dec1864925847a157c84c4921803604523d1d51f0f45246609b8188922b180c01b95ab0f191a5e12186972cb5240e1ec89030229244e2af95be9223143c53c490faa521292485c7612805241e09e851e920b060c5064225844a097a481cb65021918e62ed86390bc5240659b89e48a37307c53b851b188d09f6915855f22c109e60d2934a82cf09f413c8167093123f615580f286b30d6430b4077806601da47cd22f09ae3c7a10dc21b08b6510238bc6e30e2e1b9424c407f80fe126247ac2cf048d23c60d188a9111d0be617482f917cd23b676592ef1d711e1676492ef1d6d092e2b38b7680ef0d4c14b824b078205f49c8878500ee1e021e2d439078a0a1a474d5d711c759f4b5248df8bce168a46dc2e72375234e26b8d4e9197135c91a48c79e56230e26b923c917f133429385252c32183a45dc5eb0582184a45ccc31186a1c7c61948b5a5c622b61f2968a90df21bc5b0809309310d76a57835c8d5b133435647438c8650ba0c7d721031d0ec61608742841f169410742378b4a08da190c3b10641229e0bb8f9a848f40941234891a58a22423f4c2af0fd104b635d812c84eb133413a4739a27e229a142c5f105090ce62b5873883171a4c0c54247833a091a00bd737002d0ae615c83388ad319142b446278c8a189a453c5f917d91af635e9522914b4d4c8f648a38cca085a44fd47f253a0964109489798222b4c1fb8bf8912b135c73e463586ae18d2448d2ff25a2084a447c88f1f7e44440d290a4911f05ec7b181a71ea122360099354910f221c5fe8beb07ee2fd21fcc3f9269111962328ad3154a0c64561446588ca0c7418d8a9e88cb2a741928ac086bb11941ae8b60910f2b7c56683f11591221623582228c531384327862911090c0e0d98302910b0a4476948818d76427a43fc0d51a3a05ba31acbc1060a18d243dc8751182144c45b43f988d6119c31a43ed940e2a3c28c8a94862b135c911431387f22e5418a8bf107da2fea0dacc15036a304c189872b182d0fe623783f9172921de26b91108757110c22083ab25ed09be148826e90df1bac1ed479780e21e5a03bc79f0ee201da436cdf106a63cd242dc049031a0282428c9f7287d213e14b804103aa2b741e088a4909b06ac0c291a8908b0a5cb0848438f1a1e2c3bf928326ad20b602287a0904f1234580481188e64712243c37b090d1f963f28ed9051e3b22406c2e7101706acb3c47f3a58602623f7c2e5077e0a1a3f4c2a3052e3b0a3f2c299054a460a3d1c7a31ab5199e3338c7c8fbb2dec3a0927b0d091f6623f85010a4a14fa3e8c5290a911f2625a942888bb11744fb8003287d056e25a815a8f8f0dcc35587050a7d1f161a78349070a0ddcb9547c385b25a0a070c03301c11a6e163886f002a1a6a0bdc1ab02f5150eb3e85428d5b1ab431a425184a21e5a3e0c1ab2dc21d9a3d9c37925111ea60c29422825704ac28340e184765224316876501c201ea07ac55901e91e9e01b8181250a527a3d2c4bb29f91ace35994888f471d1c11e8d4a8f43024c06a802c8f2f18cc47183048ef71afc618440596d610123bbd4f31be11d163a28d688e8f547ca2f4745854635ba3a0c3870f9a238a2a5c54b0cc50f3e381868307260f3c221473d87523e3239dc2350b451cc60d181a51152) (ReplayFast.packedGroup 6 0x52c6de910f22323ffc888813b0c8a5ba2141c2830c8a18fc89e4bcb829643d46dc84e10dda43dc87884c32df1242e26a8dc72256242c80444db85d636f488c9101276631e426d967685072f045b5823b10520a0cb2c4bc19b6a43547fd90d11217130c48549d99b6a435c86e80530c490e965db8bc1074a3d947af8f670182359c02c84bd1ed2509c9048f2f0ffe201ca8b80f725621d4c9008f5b2ce20afc4ec43a581820e946e090f5223633a467393b30eca4d9c88784b9254a13545e590d52256400c2b985fb22092f2e57890d52ce226e4887804309aa0654a42912a874b030430c83a5033603dc5de8043036e2f2c1758bcd1b7e4474578817b21a62c349d58308979b27d45e643a5977a0e925e6cdc322222bc426a90d7290a44ca5e5d0f3285243da5e4caff21e10e965e483a5121636fc4fa8dc2874b43cc1d28db897933ff480089f520092f060618bb6977f12e48874bbd977a36fc261910c977b12d425e8dbc976f18647258bb7177a3ab45df8e9b05d61914b7d8ea9018e3a94aab88e30e2220dc0218be70a52126c1844bbf9d4603146a484c31d3d2ef65db8ea31d4212d474f4bb79c9631fc7518c812df63aa47528bb71d5a2ef43228e9b018a195c6a48e9900a623a41788043015247843b296f51cc92ede7528e9f1d463a8402f92f1100e1dac5db8e9b018a352495d9427014e068c4548e64977b3ab430c89b71d4a1c5ca584bb793ea3a925dacba31aae3be425c8f0497472e8c25e84c31ded2e8e6aa84b51aa52e7e6ac84bd1e0d2e6e6a584bd1d6d2e5677f84b51e152e3675a84b51d6d2d5677d84b51e0d2bb66bc84d51ae105560aa915095bb135473749f5abf24aaa2e8c4d51d2103be09d84ed019a05f42e880ee93bf569c78e45d1a9024d8a244c4890ba2030434791291b8a130c889468f8d1e131c262910e8d1f37042608dbc8ba3122456e85d11ed6371434780df13e91a3e7b58dc500a644a480380c328062bb487c45d195ba12242e895170336030c3478f5f1ec613547b682d7058e3d6c4f48f5c8d1f0a343478aa71b7a13546e382d7058e36d44f48db68d1f0a346dc90f109aa43ecb3582c70ac208fc34790de8ba3030c2e88f5f1ec63d9c7978d67006a13b409d8eed0e964ac43fb84d5093e3db42b08f5b009659c416b88652cde27622e8cb550ba2090c4ef8857006a3ffa2e8cb55171a0bac32186191b8236f46c084ed007e17446da967105ae21946dd83091b6e0a445c445d18c86174435f8dca971b2dac55389df05062dce26a8ffe96d72c146de4b55a1ea36e47fe90f100a600c4a0184ed0e961d2426a87f7250643ec24f80a90ac20b9417890cf25c6437a4fad517018643e49d98af10ec61f8495882bf13ea122c8734add818212267538ea30912130474f44899d4e392c5aa8d4909123a6c121839710ad12267258ea71d462d546a4805319023a7c1cb8a0d16d639945b98e9709120b3456e80a9048e3a643b18e9d056e4ac424a804304ee002c3ef8ea496e7014c95c823f0e922e3c94181a311521cf47524b6b80a613b4a01874b0e921fdc941849f015215842448e9696ab392c7518ea70c32031474d864305d64d6475080672c5a12bcb188b55008a2d841848bde96c302542824b559d3e16147258e9b05d6190c30c8e6509da00fc4198e9709aa3aa41f28bde96a338f45788fde969f2d3c26084c51aad2d3e77c84c71aa52d2625b8ef6968b131477c4b3b9ab6130c77e490b80a6242c9d9496792ce3952492c0891df121863a482f110c11ede2408329001224943db4b1191222c1e320940c8ba308f42b085d12716127a582c4d51b8d283657b8e9e8ff71354770413189da4f0c1888eb70ac2127c3fd879f0f6204c45068b671dd120ce2b0823d1066127a488ceff1df2244472a44a5ac72129472d4afd8ac22bf257fc4d521f52bf63fb849e95ef13547544ae389ae445a56fd149192522d645a939295bb0b342f581d90572158c2144adb85ca4b8c0f8441d883a22b41084acdac6220b2244c2e505e21222542ca8515fd2b2e26b90d0879f0d8c06b819d079d063e049818e838f071c45e80ec959340ac07b908a924b1e6449242b1ab1a0ac2560d3952a061ed2552d21d00be3f12551cf792b663eb2550c18125cd180e73886031dd12a760d29508951f3adc76c8f0913d23b22506c7851db1281676c8ee905d659ca4f4c23d13d12316ba888c911890bce2be82f3286d280e6e996711c052806705855f1ba127f66b782eb1c1d27e62948dac93ef00c49e6808293eb441ca72900693e34dfc88049ed857e59ba4f5c42f05bd27a60ea828f1f61277e12189de93cf3df419b8f8e92e325c417582e7236d278e7eb82e91f1d27864f0813d0276402a4f0d053026e44b20b3c09502cd249e493946a93bf00c442b49ddace217c426981d9057e53bc13a49db8b22504cabe850293b33d84021839b1eb927561638d6a93a724b415b49cf85e2526c0ea9764939b0a3c4cd4071858e01c2144c17716e501c62f5801d00e20a24a4586f6939717ac16386149393402c276912c90cb24dc971849b08c2514215ec65309360af438641598782069443287632946002400381588dd31ba46e18dab034a35d24e3c2af2ded270e16384d51bf901fe294819100fe4c7a4e0c4990a4a13dc33586a7289117ee0cd85fb2a2d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5b8c73141c38386355c78887ed0ece207c0d595531e31070e22681c3043204f42408b53075600cc25491e10e5e130c3dfcefb13063c0a397d76b26f618860d28e8c895304f430c814b0952130c77d8f031cde1fb40d594f90e221d9c3eb81830faa1e440498ee7039e1c5c385872f14fd12a609e80530c32524c44187490e2e4a0ca08861e8757320c32b83aa8903086409e848100660cf4bb5937b0952068c0d288a91d1912a6019813d2ed6524c78d8e751df61d2c2768afc89033aec3e58eb48757014c75a8eaf10c226ca10cc44d0386317c6308d4b1ab206ac10c86571a9a358417881d501a202ac471828d138e1d8c6a38d51256247848a3870b032e09dc1df83aa843308646ad8d590c32358432086bf0e221f54af292cb0e3a316210ccd4b1ab206ac63081350272351410c8d4d01a20a344e382471aa1086615d90bd16ce16a42f5849b043214a4b56415982f205620e1c7bf090200cc5da813d0c325daca49937b1e0e1d240d181a525061ff40e18e8d251a53ac25488a91d9a18840a582bb0af629f23dfcd551ab22ed4a7e444d92ce18643df844d1aae3c547888f1911d218f43888e8b0126478438b814b1ce604dc53e444d8b5a014c09e89df0fda06ac3e587690ece3ad477f844d1e0620fc3c888e90c7a50240e78e8705ca11dcb138ee68fab222c38b8a7c8f7f24942408bb50b5a04f4019976b13bd1ede53b94cd144912065cd8bcb1d6d0cf62618b4f1df904c60b080c502620cf463a8c771ca239342408e550c5e58b42c2858f1cc614b4322885f1c9d18be72c8e5b0c32395c25a8e6308f219143888c01298230d2240c967067b04c419e84b30902555cb168b5321b216142c7862f0a5a1edcb8987630ed24ac441f92ef0c4e3b4a3dbcf211d9a1cb6322885e8a5b0254296462f9d821edc75d448182620cf425982eb0c32120475c8f05251a1d8c3b492b10f7a23b45b38eeb2ce6191478c448189021914396448189020bac3178f071e1e06acb89847911c61da4b3c8e890f7a1f941d38a048e5b3c3c7818f21096a27d2317c2eb0c324a343b187690eca1d9c95887bd1002207cb39862f03564bc4b718f028c5f25d45b380f28967026c644886b1dba06ac25995572c5a13e42c784e10e22151c411876b01560bc4761852d8bd6126cad7944889673b7476d8ed9096653f219ec1eb0c5e0cf475c8f150a5a3c12317c2eb2c5a1614317872d1e523c743dbd71329ae189a396c2a70c7e188c42087bf09aa23fc781462f85d63afc760863f0c462f5442087bf0ed64e5447f94f71d665abc41e433d83d6120419e8f0b172a27d478e433d854e18fc296833d1e0d14b631f82a705d655c423c89ba89033adc5c689f51d750cf617581ab2e2659e43b38479103e224c78741318c3204c472c8e511c9a3974321833d2aae58b472a96310b0a1304020883309da391c42f804516c2393a19ece5d047a190c72c8e57097639542b0890f1cb504c630c81311e263b6c75c8643047a27a4765809500023c542f5833d1e0a555cb1695f72c623c442948b612e263a2c02287630c5e39ca19ec05f09020a3415196831dd5000611e8643054e1edc0008480826318645e9833d02620114296872d0fc23c24aab962d00ce58c44168b611d1e2734767472d8c322f4c19e81310a5a0114321872d2aae58b403396310b0a20b45b08bd513d25364741472d8c322f4c19e81310a5a190c5a48a8f093614a478381b703562caa296c04510d63b6428fd5572c5a58c428241318c3204c473b8efd1dbe3c2409c84ed05d6555cb1684891d1e024c29495f72e0614b41c696bb28622942098c6190a3e190c175872d047a27a409895572c5a13e42c287f9098215842e787d510611fe6763849b0a522c22098ce711dee2d24098472d9d6a3adc73384c12c5a04e42448e81012614a4afb97030a5a5aec527451f9cd63ac476b8ed9027200f427684c10ac2555c24f84f90ff2205c28f433d97a61864aaf962d00ce58c42c28bb127b220b40a8861903d6190c1758bd5047a2f5c2608f8109aa2da45ee872d067a2c9a5ebd4d91d0d2f56a6c8e8097634f640f5864317622f542608041106613542768e7897ab5acc77f87b7847a0bac32182a70f6d2f4e5e684b5179f2f3c5e8cedf13ea3c6a5e7d4fd1de23b725e6ced71de23bf25e5d4fd1d751136b6f8ec7089a3bea5dbc4bb2c712c267378efb0f0e3a1a4ecc053276604f4019823b28b11d865ff876489b71d844244489834a07b462780aa874b131c9d9813d2681021604287648507130c578416189122edc1d280c1050601240cd87c504960584584424b96a6023c2fd824b2bed058606180c105060584175951713b259c415f84db056e010c5e584d51799276606180c10506058417580f700862f2c4ec8bcda26623a489e49d985d618fc41489d89797372c4718dc2921736f488a882921a105868788aff2a2e0a340cd86610a16274c6f890df0086058487b42838182030c0a582831ebe3d9c6b38f711e5e04ec3228f63098629b2141cb530182030c04786190e2e2f2c141967112162f0616b9485081f15cc207490b9216136e88c864509b50a0e1758619011e1c5c5e08283179a2f3c9d98af10ec6130c9588ce725de438c1638654979f2f3430c8dc118c6372c6c08dc309da19143888be718820c242f589c0979b) (ReplayFast.packedGroup 6 0x1fd409e80830ea21ef41978473100a19841638f8a900b05442018b748feb275457645b782960cf451b44478982131c6b8433d827a04e46b140bb82aa03041318d6d1f3a04f411f84c70ac20cf40a58f35146613b44028151146237c4353870b05b202ea19ec4c7047e545c146808309aa1d2c7d38799058e2ee47c441558182098c6b48f791eea04f4a8f84c70c86020c3a887bd09aa3e0c0aa8f770cc2052c51b415588e6523c1978f73051a0dc4a8b8f7f0a523cc448c8f48810b030c06080850fc2055471791db00a608ec41480332766494c3b1876525624d9c977807b235604dc1639517209d05560aa89d9067a0bac0478e190b6e37a416385eb088e545c9208d932bee12244fc45b7851e03440d58e36888f386416395170296364c09c84891b5a4bec70582a314850cf6aca8829050648ca0aacdfb239a1f2c8f14085810a0cf422385b7047a27a43fa81550ff3023c6f382c72a2e363c3fc8e2124824d623fcc5eb2bee38b42949713232a36a23face152336014c01993b3058e1d94a8b9367128601ea2dbd1c91bee16dc262823f2c2e4762223cdd522be4534a8f8035098a215a19ec7f9088e0004718922502ab1314578408584c618640aa833d0fea0bac321823d010a27a443088712ec6067c33080130296222caa1869a91170c246c28139145521c611e88712a2e066c4e9850b051a2a746cf4871898215844388529110620141b88d8491070dc46f04871898215842d6847305462014808967890c3378c34883710296362c70b8529027206ac0db8a148feb2184020856109821fd4029823f0f9626cc5c7874b034a1fdc24f84ed15911fd602088712ec6067c33080131b0e13b4959849f1b421fd497d92db2506536c6ef48719be220146c395170336274c285828d1b4205646ef48619be604f401984c72ed6472a19ec1550abe0bac32180851ba6130431d833d1ba219840a58d83027229b219ec473067a59e231dc1ab1bad0cf614682912a2e373419e852906e1157e6e7914b0f96453a0aac26302a205542af80010c8608f404294c31c35157e0aa815104c6157c260856104c613546fe823f16d1157e6f991cf047e18ec2af8b7482ab0554042885f1ba5021609e951f2766131c042485f89aa376a402c0410272060c1a984ed093e4b7c07847f9a2be1f9626a916e8f7f0bac11d93b308e60a8c6824761898e53520e3c1a5019a071a3a1c1ab2e26529c438472fa0a242e49128e310c5f1314a6a462785e20a02301cdaf1c364acc6ca45ad9c06368c9598d88867b36746c192b31ba50a06029893b136509de02986028263591caab407f82c204c403f80c705020b3419e8281059a09dc72c86191cba396c731857b162109de03f8277018d1136321844c84ef0a041668277067b09542b994bf113e2baa13bc281059a01fc30c857b04ee3c647898f110c821c445a78c3484ef0b342d68053067a189c13b87cb136621847664277991e09da313cb6710c916b66ac8d5b0c3215ec4488b071ac10f4677b94fd1df509de02983d11d8e02a43b1876525624d9ca4996bf000a39bc13b8247056e3b9c1e08e86896726dc38b8c348503259c49284b300fe18642d6813d0502130c77f8efb1e0618f447487111d0e1f548f0814a850304f430c84e505021cbc01a87be89cb014c27292830fda277a140c0930a52158c14091ae8c43114c64646038ec24eca259c92500fe180c6aa84b31e0d180e5da94fd13bd13963a485ad1366545473744b38f963bda134cf0f10b23c8210cc1b50626193a03fc0c5043201fc7288e5504d204cc317426992ce01fe10c826900fe04ceaab806711ed01fe062821904d215cc12d8aeb0e46123425982eb0c3215541848133008e01fc7828ecb1e223bac02f81ab05224c5c0568e8b03a6158c451407f85d612042ef858516be2d540d5971304021da43b3931d036e2cdc41f8791253a189c03f87350c0512065ef8b57064a2f6a134c219090258b42c7804709ca555c062861904d20bac1ec926510ba19e429283090bee1264049931d0c411206492826905d612045ca863f16aa5c4c3b4883f2812557439ac4b51e051206aaf89f513bd09a606281ea843303140238619043239647288e5d0902395426082692aae58b42be83e516c2393c17484a5928a101a134ce5d1cb2130432186191cae161c72d84a509f6201441f87431c9e02540ec82c1025609a462244819cba394472c86190902555cb168e55080e130404a80b7128a0ba472744819cbe394472e8e5709aa244210cc0c5008e186410c8edb1e26190c77c84811e263c1425b93588903555cb168585080e53640498e8a84330314023861904321204aab962d0afa0f94282809310d64c74175862191a212a60d586208903031407d8bcf1db23c2478386432e261da440c8f0f089b11e435f87110e69086606280470c320864aab962d080e024c43580b705d64c744a888d10c7e261a203c57d0a090eae30c886b016e0bac4a24219818a03ecaaf8bd11de21fec5e641c3880e3c3a07dcb49097603ea098c1610262031c30c844d038639646a1813d0432395c72d8e631caa1c4426183ab23c239240db81a711b21c5c59743ab9a86396472a84c318ee31d4723814b040a29cc44186e31381086625e8e5b09f648244018817103e241c9d48e491caa13b472388a90346)) (q (ReplayFast.packedGroup 6 0xb6431345c987c60bac0ca81531b16172409c828f0b8a28f450581a303824a7c20a8a4c8e5f052c0ca85890e5e1d846c4847305461db40d58d908edb0bacb3c86451b311d860ca815f0ec206ac079476189aa383429485c511051cbe6c5815f1c0518ee6c3855f25f6377c2e281ab1bf117160ca80d1139e0a341df966f002654422afc1950b12057c6f844898912157c175827727661da441f91690c8a50248b04489865a065430c8dd31b9e360c175848925f60c2431d82eb29ee1d9c3c885c5013a189e51e8a530646073a2e2c19310bd12266e78dd1090f11cc0c18a0f1416116e47d845b090d055606081550092545c061828d09121714019813d0d4a1c1c0d2862701a24dec6f884c3129d1c1e06180df210e1a463e58ac88c4f04f40bc89948b8b03040aa80490912545c14685c50c4e19842c5862f034a369426a8dae8c5f03446f184d51bd5189ea8b828d03361804317862709aa03446d7850b1b3d18bea8b828d0336069426a94f701a21d9c3c882791c1a142c6f0460185d6545c1468da51c06069423980d12cf21a4431f8e1a8b8b545c14680c31be636840d280d11386377a244d517051a030c244813d0c020bac13b93b30b8a45543b486610f7a459447f91688c0304f48a590730bfb130c40244898186374c244866110bd12266e78d9d034a53dc3b38791269637420aac0c302aa12242fe813d0d4a18bc0e387cb09da266484541c7a10e10240e345fd833e052c2fe87071afe362c0d284d529ee36543b192b10d361802383c2eb033e186409c84311b4a13546d782d90d360c246cf828f147910c60d28175140e10c450545fd829636846c381a502ea04e40db8a06891312242af827720ea404c2dbc175038d12266e98dcf1b063674175848882ab030c2db8155027a1a942fe8df08d4b00cc029823b28b517f62fe862f9fd6409c26187608bfb060ca7c908b038f04f44ca41558c3205547018df11b12368c4fe848882ab17f409c8183038e0e9423981550c4f06ac6d541c786a6060c01e81391b4217fc0e345fd9b0e35fc175847302f253422dbc32d0b6e157c13b91550b8b09dc1d290748b6f37446e783a51b3916261b986a50d564c8a1d0ca4914820fac51f433d830653e2196c13d0272360a0afc139120902ee1f181a502f22a145e18978810b0214b3880bb0186057c7d08fbd1fa63ebc32184d51faa521443281951f1e520c7a9415f818602ecb38861902be3e947d980c11aee04f41968fdf290a0b5c0ca819b0762052c1848f9312e2222a196c0bb0742057e05d80c32ce21864060844702be190c196948502e606540cd814b067a0ec418485fd0b120ba452945899e6635ac2e28f4a865b057c32196710b1216dc7e18e0d1f2a35e423982e9048604f477693c7065916de32186190b6e0adc26a85fd9f5a3e34a418f508b6f135479c81f11ae2251c34b4589888e59c49d58173032a066c19e85890b6e3f0c7a18d791eaa171606684ed048627da2dbc2ab09aa3eb20afd6711be23e7426a8fa7290a05cc0ca819b1e9a3cd406681ed0eda4a040af88650b8916269d582bf0336052c52240bbace2030406180bb0b6e38bc8ed9207276611cc3b187690efe1ef42fe90b7032a4eaca4291ab0b12494a2fed671240e594c34a904f135e46aa2dbd6710c3216dc2fe81952756521431382771c1637a471e84732a061ed42c446279bf6267414045fdace217f417582771c1636b40d2848929ee364c3b195170efe0afc34a8de88bfb37ec84684c3006a04f488445b7ace238648e691fb276604f423987690f7a0e948538195275652148cf858924650e9623981a502f2055205dc0c3018259c402580bb074a16dc0ca966f290a0a3431384248b6f59c406183a50b6e545c14682d70bfa189e26a8aa71c6117f66fb84c50bf916de1d285b709aa1cbc3138035098a2b82313c6430ff2381ca418da88b6f37dc814862f21110e9670a91c923ee4ecc12182eb0c8611cc48640bb818659c430c80bb032a4eaca428309074a0adc0a585b705d609dc26a89311c1a1c1c6ca45b79be216dc6c38627203116de09c818309aa2eec50543a58c320c240f883a50b6e5aa440d43a58c860e947018e1b1582378a40dc14b1be237cc81389430e0f060c50540bb818659c430c80bb290a0b5c0b9819b02961c1c40d82eb0c8609dc2d688711afe04e443283091b3e222e1488a3c90e31f6c95988651b09206e26087611b421f2c8454761834a4acc6c380350dda4dea383c761074a36942d68d8b034a11cc09c81548177030cb3880bb2a2e0a3415f881b098217f4321827709aa37ac70694831b5d17f62fe81a509aa37f43838861806a4dea40dc61903e2180c32183a51b4a380c3ed8de28c0737c48438159230102ee06180bb0982180c3fa8d871fd600d437691088c0709dc26a8602817702ec3b0c761204d02ee1758643074a36942d680bb0c051d866f98761210d201601a91088feb4acc2fec4d5211d16de8e7881b238d055690194f681770aac0d29768810b186406180850182098c05d87e11f4a35dc7e08fd3047604f426184d501062d443a592b10bfa0b1ca8b814b145d02ee0608263011e02ec7d08d731f7a3df4321823d09aa279c7ea85eb058e1264a8b8529029618dc0db90b5142902ee060826302aa02ec321823d088e16dca8b828d13d2) (q (ReplayFast.packedGroup 6 0x1f3c44184d711c7055409e887111c62d9c8549233034a131c2e448e382aa04f4438802f014622b4263888f26f51f3e44f81af10e2055426b87cf11065ad41a6d0a902ee0d323e7c871035e135c44f81552e1a53e426c87cf217a5c942b58d290a5922b68fd8185114753e4915489f814604a443881af09ae14a40aa888309361f3e7068185069b53e491641298252589a187c4d724590aee68e95f6835f21c40aa87cf057621c40d784d7018a31ac32b42bb812a0c3c44f85eb05762d9c2d48705069a0314afb8c6f0a5226821a6c89f16ce0c3c4388155018a38947208e371c16017c0d5834d1099227e438830f2ab5222e0c09418861f21c40aa830f0f9f031426b8dd31bc600e4a5994670532068c0d287b11b4a1d7445480990302362a187c1af0b4a21c430c85eb05760314364857b09ae1e820d7c87109ae0314972415590e206bc04b80a30002055444582cd061e135c67290e1255e0bc43b192b10f9e091c88047cf853a1254139430f86220c3c26b8ce5057317ac15c973082ab21c404b80a30002222c0aa84d72226095612a8ab92e8d055643881af1116025c0518001098e227c3e784c705e2055244fd2e305ca05560aa930c835f06bc4384117822e2eda445c42510e10d8689980e706c24482441c4d910e3028c061807e8f43386470f8b071c2d1186026893725c6076423088ad061a4e4c11887a10761217e8139427238d215e2f582c1126e4b8c0ec948d08c2249a419c4d702c1206e4d4856d1a0103be01a80ee8083010441941ddac16077232bd7250cad201607389308ddb01d4376433b8676086a0fcd2cb03f11fe6188959a8fcb0c444b147bf899a38222abc56b0aad1db633089d28ec300d44c847338122024c447472fa64e024c5ad9347011e05d474680910356392210ad43b04290ce619c86108e5b191439946a5a4663bc490d4695969e2cea179c5eb217a0aec179463b8982130c6fd415582762cfa000c1550c760004348c075018d000600081550c76058426b90d11b7a43c402282a505f61a443b188f129ed1a4686880390eae4ac404c946702e643845b3893f0a5203544548ccb166e06f499594728c770584188830f0d22135c67290d10be6438426c86572229055600081610d2a116c0aa802f098e18ec4794155884a2b2c0aa84d7008a186487889e91de2438488680950a3d1a560b0845b02c21a4401784c7159608fc26b88f1171d1a460b081af89ae03146de415582aa511415282eb09ae08f432189e91bc6542424d8e170a5206bc6d2462789ae4b922e4c02f26f50a0e0d188a902f507e697f8779022100060b0800103f2172434886272b720a0c7ff462789ae404a2e4c16103f2172409d84d7159617cc3529181012a13648e785eb239649fca139087123e471a2e4c161000218020fcc00102c24c340b0862709ae43442f990e103f244045b382fa83f3135c09d82af0b921d743ac879f0ee207e42ac90bd05f518be8ae942722c1157e31e87110fa907e60fc855e80030584986816100020314565842511e618bc03395572c5a220486c85850b1e14b426b91190e5a4382317c4d7221a4aac3b1875725621724a33862e8d23135c6c5463baa3e215a0aac4d71be50006000930d02c100060b0845b090e00040aa81610c4e014c26b85f3098e4ae43a587570b9218be8808b6721c1189e0b0860189ae36f22e4c0392ba9157e01c896a800305840628acb08b605842af82eb0c8608f426b83d313d20004a8490e1222a126c294888e8abf23cc0b0448989b2473a243c42502c1116e26b9112884b135c17dc4d9222907be26c923283271364821415595960582006c16100fe02a4060819301ee030c0f7815525f6003417d93b30d4a1d8c09b845a85f7030c0f7815525f6379c2e281ab1c5900360ca90291bee461402982f1001905560ca86190b120bec175815504764ecc3528769026e1ef4819830b88e60a8c193415585f6381c0aa8d8e85f7052c4a49029120a0c2a0f7c0f71baa030c8a682eb032a18640a59015132e07bc97d830922e6191452941efa29a121c8ab41938182064c024951701860a340f782fb084a19842c58489105242e44cd91ac891336a40d2862e884b0bec1759517051a030c212823b27661da43de85af064d10961759517051a066c30c8e071b52180423984d5017638c4285830885f7545c14680c3033642248e481a501a24614285842483df545c146819b20ee37548a6915f29a61d8c3bf81ef22ae19843f241ef85d6069423986952cf2450c31f850b22dd064e0c981ef033e030c17d8d8f205220a49d990510ec61a6c22dd2b125de407a17dc2fb09120bac6d480cd02ea55bc71642fb9bee4224066817505f647620f7c0c303de363c81987bf205107be0f7845b091304dc352445b83de0bac7038da92ae638b20f7cdf721120c2caa281ee832741dc80a8dd5019a05d417d916a82ab060c1a98473158e116c55f40a982c201fc060815501ee030c0a9814b0912064c029813d0d4a07042af92fb01521f2c14082f1230d02a630c8195230207c4006c5c50152068c006876283831a4481341938186052c24481950c3218ec39792fb061217240e08d8509aa17146ca81a32be6064a0e0c2eb032a04e450584d50c4e068c0e0929f25b6293400984150141189e97d82eb29ee17143b38deb0f22) (ReplayFast.packedGroup 6 0x555c47b90f909821292166c0a90146121a13dc93725c6076420e88568327096c4ad8aeb024e5a8a068c067159902a605180d10326025c0428bc1015104ce16297370bd658b40339557110216dc27183390afa1bdc8ba967e81a3064c0608129035e04cc17580d10326025c05180a92ce23834239827b1b2a060c3a18e3884f759c430c80a303364eac18480c12a2e0a3470680a3056e02ec6d74133835e04a409980d1018237f2099c12902663b84068c4d501a1064e051807f0267135c068c133018206bc06881330326025c05180a92ce209ec70181830e86385a13dc0c11b15064e2b18133814604a40c9807f059a0bac13d813903021d0c0638037026648ac3218ef1242e58b4aab858507b20e948ce829324261d7c04c43a5814616dc42e852922c2223c1528968826706041d2919d138a508c8b08133242d0e965b380f3074a4294294849a84f7034481f80d1059a028c03f81930c3206acb8987630ed21d9c95888190f222044818827b20821134823427b8e162d9c249827b20250b3609491cb014601fc09480d1204e060409c81930c3206ac45392e72956421c3c5805f0a524a0c8e380ab0b6e07c20c9c0d10146122403f819303021d0c15ac4d9245909de09c889c83835aec186838906f20532068c0d1012e070405182cc81a30ad406882771de24aac3e0922a84ef0ad406881c10c06028c30c812904ee118403f92192332247490b86430c7a203416a8363033a1c2cb2542778c4e011415a80a300fe09dc301c627008a0ad406882eb02521864b169557080e02dc399931d11a10346051807f03820ad4094861901a211842b9857b04b61a0409986030c7b06acb8987670f22207c408889323e9180e8ce80f30f52485a068c1c1014601fc15a8627008a034413bc603014601fc15a81ab2e261d8c3b38757103e09dc31e889322b918f6b898767103e06aca598893233109de31e915d04ee4ea483a463d80720a9404c8177112609dc85046038146485c8b092ab00720a943b18757256202649778177233a09dc85240d1814601fcb1695570b1e13e430190d916a6028c8b0852d23c20a948ce888f01a1180e0d585432e2516de04a85eb2bed0b3640780a8838306bc0e0968103820ad40d782cd0182539431f82eb1c06066c9ca93ab0f6a540c6f142cd8382025c16641c1856a06bc0948619014601fc2db804d0c06386c39881c124661a94321962d2aae101c98e88e683831cc4a7b87690f7a1d8c958877f05d6028c12d922d038202d48d082710cbe002ca9790a883830bac051939303824cd431e970d2b5916de051807f0b6e011430191650e6200e415294f729661d8c8d0875704ee599c04c46038146136403f45b7a5ca354a15ac2b50ac706bc09480c11be50ad6094886b035e1864051848900fe37cc022856308c22b6c8c085b7239a045c15a45b78136028c2b9868d239637c40d58185053a02acad68763210e4ac432f4563825206bc24480a300fe37cc8a58039008a028c8e581ab2966460413b8b67210e0ffcb868850891304a4051848900fd0ad628f91c684ef561c45491af01aa06441eb82b4835f158c0d785b7098600d409480a3027a09dc140937b05ca0bc40d284d700fe02a402582d725c659bc83d41af835e158e2db80a3106507060ec8562835f16dc09480a304ee0a041788603035e01fc054804b038213543fa89ed231507062db8035098604f49bd81a504ee04a405181c08c0716dc01a84c3027a4dec0d186031152028c2db8277006a130c09e937b034a1c1a301c0a309ae01fa2dbc0a3035e058409e81290f42180c9d987670f2216dc43889b5290916de3d088712ce201d409e87a10c064ecc3b487bd10e2220c0a582eb0252028c362863d074a16dc81846c58c3206549d5830914161b1431f8a5291070baca72819b2a2e4eac14682b70c7a0e9470688ff0c9d18f6849975b2151180e3d081290c0621c4a42817329f2472a301c1290f4204f403a91cf10e259c427085ff091a18f4301814b14c1180eb38819b2a2e4eac14682b70c0521c60d782cc8f4301d4313c1290af7028c06342cd814602a20d7c0750252028c04b80c6825321c426b80c50c4e169409481af10e2136470d82cd0c3215ec44887a082b305646d24627825203144389445025206bc062887104aa189a129c935056d05565048517156504a60d7887102aa1864029802f027a04a495782f109b21d8c3b2876705022cfc95893670f22131c03d823904a648cc1669237112215ec915884d035647ec0e7870b043d094e04b80a30792197c1a682cd04a50f261e4889e8cbf158c32f91ae825321c40aa8129027a00bc26b88832ed64672441c13d014612f48cc919d29f2229c0c0907d23c24072094c8711106135c45681af10e2055409e8129098e2cfc17292e309ae076404b84d911d104a6441887109ae04a4456c4d911c504a644180a310e2135c0aa81291159220e0aa813d035e21c426b87cf1106136485481771329220e0d787cf10e2135c0ec8155012e220c474c0a30ac6227e916810729f11f3e2b986fc835f21c40d784d70f9e055426c889f11d217cc9578cf722ca1d9c1678791048e404c550916091d333fc8d082cf048e4074278919c913f21c40aa87cf035e5b4c44f85f3255e45545b88762913f463c0c294f923391f3e0d78871113e)))) (q (q (ReplayFast.packedGroup 6 0x3cc1168488815b014c0d59427015a47d40ea8489ace218ba236ce131c0608b4b388dd2889f04e4227803129f2485c26d9434889f385c9b58e12838f14a426981950272071c6f1919f083b131c3248a6c838f04e414a82e7083a060c0e38e19245647ec02981ab2ce202b40ea87e0838f0a5432481c70d2e280a20eca130c92228c70c4131867a00960608025005204e4916810703564b9c0a9878b24361f4c0984025818200920f5c8e10a1e23aa012c13903d6107401480030146009422784d30a521f5c4478152889f009402f8139062202d422784d916a9113e0d5949f0f4e1d9c78187912a6d1076aab84f90052000c051841d09b22c2220ec3112a724d94294814109a6065c05a82df050316bc2468ba883d7030401481eb2a720a020f5c02900060c4405181eb05030094a7e964483d74d940f581b7111e2caa0f5c5290282134c0cb80b51765071e14a884a8053113c01484d51b2a1f2c82b4029889e052c2768139038e000c0518029098612d414081eb1c4e390c71c859110a611e40d5957d14ba315c51041eb896a130c276803f0272028c0f581b708da214c6d3841d1c4511b653a8a210c9606946d941eb81460654294816f09a6388c71581eb1bc90a0601484c10986113c09c80031c7a390423c864b050236b40d281ed117a073a140ce3d000614a42698e3710c637a2014c44f2566135424384d50052071c227852909a6065400180a308da05bc0c18e0d2ce212243e58280891337ac71385cd1bb500a6959844f09aa00a4243cdaf0f964302014c4d5038e113c0a58139000614a4269846d03063834b3880290622098cac78a2e88db13b401f82771c720a068d882e70501113e06081c6880f192c73e433d80060b36188857a838f000c18880a3018e000c05181c7036e0cf42d29539059a1974ba99592859b00fc27682cd09a614bc20384d709522d545914407835609dc5918b31030205d45e2864b17290cf619e84070356135c73b8e79059239f219ec03f09da113c13b833d030205d427c84fb2aae3a22227d2b31d1a1364860433d89da00fc13b8787030217420e3c0030a52134c0e385a52a720cf4166d66d09da00fc13b81812ea63b2478582cd03d70a5423c864b1019071e0e381eb067b0cf4203d5a11ce90cf6ba9904b09b239c20f5c1c7012614a424c84d300060c44051962d028218ac0cb87e505be16bc2468b85174a0b9c2609020838f59b4276803f014609dc0b9818102824f643d28c0a8283555c03783d929c214aa001c001000605048f784d523a105060f581410006101c0e3819b067a0e946f991cb2e92471a19ec141038e028c07b8407000607ac19e8df11be6472c4c69086867b59c46f991cb239a452c09e8033089d071e203800303d60cf40e38df288c306ac2ff848d14390cf600181eb0252101c0a080a3032a0cf4230816f1be6217c8e5433d9be237cc8e5833d204d1186b388df3239647343b0844f898e5daa226c13d0986218220ec17504ed101e00181eb09aa101a0b7c9db282601bc0b7969d0a55101e6fe87cb23c907ae0608141800605040f540038186000a1ead22f1c3a1d84bb543c9896a13049244003800605040008f0100025b42165c4d51e01000e06180c50006050426a82ca85df2e8c25482ee874b214c5cc42ef874a04f443042c98d7e0b22165cd5d0f963c7206ac0930a52064406a88a9235e134c66584a3037a0f5448b839109e60444165931e859315743238b39258a2cd2001c0c3018a050417780031aa62e8c34a859110e6504c77d8c3f001e4a54967400382823bfc17781410146354c029813d1df606aca7c87ed2ed605cc3b3800300661e4475a81cf075211bc76382531d0e226c3ef8ee7077e0b24b6143a59ab253f46aa434d81ae1c0a177c14106720bbc6a98efb0fae533a053c4a90672052cad48b9f014e52ac3b38791103e073c1a68e8902ea39c2177c2ef02820ce4051809317462d4c4a586211aa63bec34a8053295616449488873282605ccabe800f0a562cdc2a785ee869b2e7c25e84fb1ac2151c39487b685df05041774339827204f46a242ef89ca354a166cf0f2a723c920a9d4a92575050626c814109ae0314166815309b20d3470d42cd859a136470d9233027a00bc263976b24590b3626c82cd1c36486ca37922c859b136416680970146570c43990a91c3601448f083c9245a410c2cd87a6859b000491c41af80a626ca0c3c0011b62432409e802f098e5242094c1390dda361a08bc9e10272365a054c1a308d9000605180a902c2135c16680a90146058404b8001035e011c09483d305d6045c30c81872226190c778910d2c5a555cb18858516c24384909883910824ac43b5844f04e1061e7ff8037008e0f4c2b9825b0aaa2bac39190e10cca440410b818703a64a3a0d7c0a3015205840d78600825302a40518161025223ca08bc0a90146058426b80a9014605840d7809700020b3430c812908c2045c17586010612013417791130c863bc4886962d2aae254420342efa1c2338c2b9868d2222440413782b70085045e0518129035e02a40b0809700020b3430c84610c020c2487890df05e20ce487982ef022e43e2177c0a9025218640518161012e000416681af08c20c2430090f121be0bc419c90f30ae61c8c87b8df125e20a7424a82ef0ffd0ce6026962d00ce) (ReplayFast.packedGroup 6 0x73c239813123ea0e948fd4131898e4fd206ac06300ea0cf2031c0d50182018c0ac8e3880c70354060802d004a000c05181ab00c6383426580f71b5d018e0d580d5018200b401280030146018c0f484cb01ee0982031c06301aa0304012802d000606ac18880a3033603dc1d281b704c6054409884cb1b4a36b46ce855d07a104c61318a010eee2bea06ac06300060b340018311005a0b8c3fc80d5026200b40128003014605a40db81c281ab03540018311005a0b8c3fc8025014605a40db81c309b22d542548b0283870c440d585af104d05a636d82b682a73b9cba98ee881ab000c188802d05c61fe4aab953921b2054a031c02d01aa3834012800300c606340608e391c360adc0d584cb090d018e06a8063012b581470d406382d200940268253012a076409585f1000600b470684730622028c36d84d3036e309c031825b0386159c299848d15ad096e0cc825a84a700b400183110fca0b7c001802d1c1a11cc01283110146094c0db848d130e2c020b4c02d00060c44aab953921b205a2098c30f1e390356012802d00060354060818d026107a670197531c09063615f81d92756134c0c6827482630adc0f48295026107a66cf8de103330694265415989aa385a098c4d502b2380a06ac00301aa0b3207dcde309ae353206ad57b01f604c40cc8003005a07a40128311014603540db85af091a14cc26982df16022e940d2888f096a41fa0b4c3d910ba1f9416f8153805a009400180a302d103ee01680a301f64364b93955702a62b142518179191503ee0168003033203ec0f4d33505562594ba980f281f7009405180d5036e01342528063026200b4001831102a603ec24a817702f23b140e1c1e909a61494293958512b21a0c17f95c10d8e15d412e40fb814606dc26c84a901f50666016802500060c4405195572a720f6442e87e505be05a606a8168826300b4001831104d60b7c1738295004a028c098817303320adc1c0838306ea06dc7da4199805a000c188826b05be0b9c14a8025014603540cc95390b5e1234a688ba90c960d9a0ccc02d00060c4413582df052a05a605181b7062216bc2468b01174a06644474131805a000c188826b05be0b9c14a80a302620d3c1a5838507020e0c1ba81691f6904c6012804d026254e40168003062209ac16f8295004a028c06a84a5036e16bc2468495034a2c020ccc4c123e504c60168003062209ac16f82e7052a009405180d50262054c5778649050104c602683112c5a555c35c859712060da42d7848d27f62e14491862b2bed0296029844e805b00b401281990092028416180c129ca000c05181c309120c14029813d079e069427282e7014a1d949b381af02624592272d1a10f9646c21e7c48721510c1601680250332012405082c3051a0304a7280031c3638e46f58ddb03565d4c17381d50156389c3b183a50f324a6c71e41c3805a00940cc804901420b0c06094e507c6000c0e18305074a0f3c23681a5089a139490b919d045a4582272c1a5027a014c3f6960f0eca45749b3813088db135483a90a50b7a42821e7c4d508da378a182c0a3038606dc01680250332012405082c301825394001831104c605441e7813d2a3e13940d28a1515f657940a78989060a2bcc173919f12264502272d51f027a139485387cb217d139602984c709aa020c316907c87a308f457d43cf82a2030418882632ace07e4ab0426189aa36920e1c02501461222016c02d0679051e5d183d0805b051c01280030622028c244802d0386135c90d90a9257a1d9c40f93a92459096e86090b10f4a431a0e1ceff1e165d4c78e414780060c44012802d014612240ce8045036e12940318261051a0ab415384a901f6070c5c6836304b607a412681472d36084cb4c8575079d09860128045033a000c188802d094a028c24481b704c212540d28177038613943258b330a2214242878a25166219fc59c44e58e6a3c3a0e1cb2b0c96070a24ac0a3036e128c1b384790c96125426dc4d7111d1256b3c8b1b16562ccc172850f0d5a595459c4367a15a42ccba990c481f703ec1b3864916550d9e78d8efd2ea63c22016c0a309120674022962d2aae019ca9c86b90b2e12540fc8151036e240c86c83d906ce4fec26982dd107a463401683a323e6233a130c0030622009413080a3091206740a9c025008a000c05181b702a6129628096d72d81054e25281a515222a3454985110c96054c7cd9246894b1364251ce871d1a5d4c74442d3952207e4546850f152909860518489033a0114b1695572a721ae42cc859703f212540a8890321b209841b382d30e724fec2f8849884c3067405181b7120643641af836704c24fec2e184d323e60b745414495833a0d8c4814489ae420352227c23b0c5a07ea056caf9161a0c6458c4029852a595a012c0ad004a00a4001903f035603046c58053027a1fb4a7c87650ece05cc9b38791039e11cc818964d202604c611d81fa815b00940149577208500960148025015a04e40518e1b245a00c4a1394f92ed6486c0b98175098e42a40b79232815b00a4012814b0262000c09c80a3015a06dc44781c7140e060c0ba8da5214a424c02980310fda59c43b2907526ce597a0e3c311033e027c23088fd142d02b605181950a52134c0e3816f015a46746f19427233102b614a82e7089e060c23680ad242e)) (q (ReplayFast.packedGroup 6 0x16b473689388587028c14dc825018d06a696c86348333031400185e52b0601bc00080a3036e06640d08251091a17fc0d484990a4a149c3df82770ace14bca95860f0ae613f42e982db06960e141bb838106ea09ac0a6927b162e0fb45908b1f036a0fdc21c42778a4e17940a085310c1d05060a0868484a3068405181b70bca560ca9c95572c5a43642cb8abd091a17fc0d484990ace2704a248525117e4feca38926526ee2b440da8895208d06a6455872f11ad0666051806f036e031400185e50bf20f8c3858b672d06183c07a81990ae209dc14d8533084210b42198499003200440d482c3011a0c5c12842c3adae19c40f59305034a0d9a0d4c9bf11b225dc4c789610d2606940d484790de90a6e00180a3018a03d40cc85e50e16183c03781b72b061f6414095af093214fc072827d03d6136c254428186920d2c1bb8381091e10fa13ec8af0e5e236213bc5e52b061144435825dab5e12620ccc5e52d060b5438581598fba183a0a0d27b0f7e0e1c3e640f58bca5a0c16a870b0c1e2d9ca9c95572c5a252c2cb857f0cda4ddc28183ef29f501be0a080030eda00040cc825d0282000c08b80c300de029407a84c3097a487207ac001032a52144c5805307aa5dac9f3826120b2479c8bc874b074e16e4276874d0f3203d407940a58002387471d97531c5101be000819904ba0504001814b022e030c0ca94850a5216dc03781591316098426191d122ce02948d1415981460c240008dff1c7603540ac81ab18ae2862130c05300025dac9f391e70c5a46ca12ec0c10283050405181912e4e000c55a839104b714a4049849b09321c6c159414183320504129c00103d2135c9178e1d09e241120f4c0011abe3c043e58f1e838f0004051813909ae48bc55294aa828305041f185290006066424d82b70157000447c8001018a02ac0ef8e7a815706ac05181390306254ca55878d0f16001c3a6928313ae07c405541418a52000c04980a30932126c0a0819105665c9c38d8391156905060018199000205040e384d7245d071e00081c703bf135c82241c7800200dc0c0827709ae13a447791fe8283066400080a31de605b40cb81408333000c05dc5e5004b024c294849880270c44051830908e636c46f682e70175000e13e825d03be004c01280030622000405181b70382098423981c70336066409e825b04a6430a0ccc001033236c20e3c26100060094009827d03d200040e080a3036e09740ef8311022e052c0e3846107e6281a13ec25d03be004c01280030622000405180f7022e052c130847304fa060c82c825b1b2d09f60ca848d141d098600080250026383426a91fe84bb03040ef425b827a06ac3f694a7039d07fe26b91fe83d3000470681992195070e00081c31cf5077e0128001038a04161658f26810f0b9410040138146021c00980f7004a000c18880490b160c24a8b819f018259c400081b70382077c082842f0f12530421392751206574406a8b1314322c5458786af0e3e14445f041df8002077c09e8e44820b0c44051830908f2035458540138026021c0cf80c10296000401281172ce2000c18880a3036e070450381e9143a07fc50a8105144a192c18d905b0862432a0f4c479020b41740ba90cc8027021c0cf80030622028c0f4878918ae4a7c96d8415002604120f4c0030002009404380c1022e4bec0a5815883bf45f472280a52375056618880a30612000406a8a4d08f2497491e87cb1c890356188800101460b9c0f88ded0f9646ca043c02500060c4400080a301aa06740ac8789018e021caab81c502db000478f8f012ea63c32043c0450a06240c04396c082b3056406a819d004a000c00080a3038205b423c8f2b038b136436c416d836e2a2c0b68f2702ee432a0b6c16d02ee2d620b6cf2b0c962c6a0acc0d500060c4405188a902b22cdc9994159804a000c18880a301aa561c184819d0a52332c4548001126a2ad448b8b370aa60b74097968f02b205b423c81c523760b9c554416d974e144c5d541598622028c1848a41147a11e446d40d5804a00040ef80250002056401281e901aa00940018311000214a40cb87892caa5b140b6813903bf39ec26c905a82db1e240cb852907c6028ca608c572cc605b496d83cd082a1064209848f076622342a98a47142e292452586870352077a06ac025000203540acc6d91e4d0356012800101aa056426c8025038507a626c81c3800206bc09c8e931f363c7a0e0c1a50356430a0d7c18102ea3a4a06ac025000600040ac80d508f21364795415989b239ea06ac197004a000c18880a3027203540c080c7004a00040518f1f0356073c3c592832576050478640d5832e0c4450780c7011607042324063898648da016d2cb0ef2044a012c003005a0564079847301aa018c09e8075004a0c44051819b2a2e03dc0db81c303d206bc15f846d034a094e0bc8a8b2796281a0f4c13d00ea48b42fe83ce835f07a40d7844d0e9206949419739210507a6852919d078e485a0e1c0a301aa009407b81b70336000c016815901e611cc0478063027a01d418883a50386277413181512a3e094c0f491772459094e5b193cb146507a64c4827c838703cc03a891b03860f3c14d91b083871354852922b233a1924baa4159804a018c09e8075005a000c0d587cb0fda53e43b2876702e64d9c40087912412) (q (ReplayFast.packedGroup 6 0x183c169871b02ee337a0a9c5b72aae58b4b1883090a0a2344473886b0c9a25c20a6c001038203140f49147118e07fc0c28153235102b6000802100de070405181b70046000c0a681550cc2030c0c380a52c5204f44cf8a1f16522cacaf2814f25ae4f2c1868af9015a16cc8f54187811e57dc304951682ab0534000802100de070405181b70046000c0f488c702aa07a4052813d133e17220aad2c5000207045a981550932239c46c88eb0b8e232a0aad2c50002070430486070dc6091c10f81ff238a054e3c5878f26ce135c0c395ff245d05360608023008a0004010806f0382028c0db8003029a58a406292c5118e126c18481530932239443588d111b223ac2da897082a717a430486070dc606d424682470e12199a0a6c0c50b6e555cb1683092c62141446480ab91ce21ac468831b119900860018021004602ac0a3c5e5011e126402495830336159c29285270a5e52143e292cf0f7e183c99d854d028215fc25786a91241008605580a3018e054c0a680a300de06dc05580030bca008c01081470a7614e4299952b033212641a0930506ce069446e88d90a2a23aa010c5e511124ad4307833f0a6e159cb5c85e3004200442d5414782a602ac00185e52b06008c2b581470a6214dc2b380110f8a4b3ca4a414780de02ac0a6814702a6028c0db80032a5606641a0833529f60554b46930506cd05562f295830932088c1c095ae828f0bbc0a34153829a02ac00185e500de028c0638abd02b2209429d85370ace01cc0aa83a315dd053600185e52c42053405180ab0006008c06385e502a6183c94387050a7614dca07856682a706bc299853b0a7252b4a95950f004200640088b7b0386054c08941c38d5252f4225837d0cfa140cace41af835e006400884cf293212bc25892cf0b2e14dc225952a835f179424c85670a4e14bc3df952b0b2e112c354811102a7579493d8422829b028c055829b000502ae06080aa822f00640108211116103962f280730fba0b54a9540ab8046000c2f280c50156067407285330a76134ca95831f0c1d03960018023014601bc0db80c50156067407285e5022e069413b848d0bfe235c24c40e5aa7212342998539157a17fca568993131e14544d140ab8006008c051806f036e031405580e5091a17fc0a981a5029a2a2a0a9c06f0946054c0c2970d01e65d4c84a4153814601bc0db8acf151606ac44784b5215d05360bc817702a603ca08bc1170945039605181b7008a54e4aab890325fe12342ff80e515de04cc0d584a9030a03ca099cb19163a171c58d40e595aa2b4c5678a8b0b8e47ca055c0c50bca560c051824701ea0b5405581a50e161f642f2860f2b061f742b5857105024fec24c853f01ca07ac46c411789ae429485087a5214d02ae2f29583048e0b54385860f014603d41b387dd0ad615c414093fb093214fc01080e5260a25cc1ab848e802737fc7078ded0522004a011c0ab0266067c0378023029a000408b814b014606dc06184611c76430c82c80f32ca6479a0a6c0c10267008c129802300de00040e181df0046000c03780ab0342070c00081c1014606dc38581730272071caab80c502660c240a68a1909ae07c20a6d265024e19e4b62814d06f20ef41dc8719036a080427040d5835e4cf2055c0010046000c055806f0186030408b814b014606dc0e0869b143e0c2450c80d503e2130c6ff40ab80de008c00180a3036e02ac13e85310002070424c81c303c6226213ec0ab04a60004307827d0d4e4b74aab816d09ae078c0e3904484fb00040e097750e2e070c13e88c28157094c00081c10bd61b8c05581c303fe230c385827d83c62a4c54c8721152d078e0d78ff683531a84b4841298bca023c0d484988047008c0018129014602762f2808f2c42159c060808f0bca54ac307809d03c504a600185e50046023c24c8129035314d404f952a8253000c01180c10296179404784990a4e1f0c03780a3290a1a6c06181a90bfe04a42b385e50f86030c2ff80a30d36023c24c852703520304a4282630f7e463455e835d2a56183c2a6857f28e21a9c568809d0a0a12443bb888702f2225c2e58ff48253098c0a58a0f153e04e419695b10251084645b850f118106662f2952b0c1e174c3198335018d05564599313115d029eaab85052c5901ce34287412511008e0cc80a3018e000c2f281990586008cb1080a31112013c108870500e6029c95a8335067e53ec3d99694814f000c2f288892b06195cb10806f0342028c0db81990296183413e8537014e3fb40aa88750272403a039d583093201ccab287be8423066400185e500462224027806f05860684b1080a3036e052ca95860f0fb2078c13e8335014e18cc7f685d310f5078e2f29583093201ccad740238332028c06380030bca008c0ac86ff0ace0b3496c932129f505662f2868b02b1008e00181990586078c37f87050596004401182cd25b253ec199821125690b36001806f03320b0c0d08abd014606dc0a5853704fa1a547f6968d07da4cbc0d590c48423179496c931129f618c434f8597042215fa165c5e50acd078e037800303320b0c0d085e52a56183c0f180192eea1a9c96e959d0895078e00185e50d16183c0378199058651c42d4835d2a56068455e80a3036e052c24c87bf0b2e112c353833f05961a547f683ed03c647ca165c88701e6) (ReplayFast.packedGroup 6 0x3c14062814d81ea0942055c01f09ae000405185e5004a42d495d87630efe02ac0608dc10d3236a2055cf111d461eb4745401f800202ac00f9224828b01d42bd401f89b2007c05580011df2443c910894303561fb43b380c30f2248a4a9b91c881571354000905109aa007c0a284d701550516061800123ba44ac9279257026704dc0d587ed294e54da077c59302ad01ce0d5932880df01cc03740ab8002022200fc01f0156039e00080e189b24892055c4d7003f007c0008e15003e000426a8e30803f000405584d5003d02ae00080c11e29029e00084d71c2902762cb87be810f52bc215849880e7276c336941480df252c2c894872532176a015c591095a55f4a1e4023a9ca0632010c5910f2e21ca009cdcb02764032001c2a121bd000600080030042445c0008003004233ac00980a3226a008c07b80c30506030402190fd1b92130c01a8b8f2852090c89191390496135489d40238042000c00091350026402c01f84d5227601bc6e480530986278406190fd28064dec3a4817b250614a4b9c837121d5008600980030146008401180750056051c039809d222501ce00180130056179401280430f86008c01080a3013a021a015c02300ea00840098003014600ac888911300e6066c07b83a5008644345de942880e7008c001802b00e643c401091132222445402980131ffe509c88691191256192c87080e1073a4344359967118f100ae01180750026000c05180a7033603dc05583a50056000c02184c328520512055c0030042107a053c02300ea008400180a3029601cc05380ef036e02ac42980e7040a3fa2055c035000602aa073c0750296130c4298a1f1656081480686ed0c96039a077c0350026000c051819502de02aa053c003083d021e0019131200e03bc88340238042004c0478003004617940608c6318ca371424c95af289216343df40238006004c011800300de2c12011c0c11b79008600980030146008403a84c700e6008c0cd951701ee0a340a3804300a6028c5e48243010e223c88a8649171e3af401982e721a24eac8704087848600d426a8868804701cc01084c70026000c01185e5025200943e1869b290a010c0438761014e090cac087492506575c86b86c321c9029e00190f71ffa03bc6f8402380e600842638003014e021c01a8023015713541b040878146223c7ff8bc721e1008e00180130042131c03980a700ea052c2d2802313ba098c0a888a5010e090c26a88051465021e05181b700ea052c87b86ed02f6288a011c035098e000c0438022814f1b6c0538fff21e2438401882430d11029e01a8bc9010f090c26a868921d101ce06180128043004c0018021010e01bc6e18dbd1b7e4bc46e58803100e1afc40b876b0a3a13b46c08283257501be06080128047000c57f40218182008c2f286fb02521f0c021869b290a051c010402381822daa010cdc31b7a36d46c08db71b7615841f3817d0db9004e000800300262b8c755401380260084001806f0046010c26b8003177a4444a14910c80df01bc00980032c421794212406f8026008400180a7177a02ac021806f226250a488f406f8042004c05180a700de179455e80c702b201cc1d18566815700942f2806e814f000c009845b014600840098003014e1a3c03780c7104a180443b802f008605ec39e8b8f0ec608fc3bf84d7127e4404868815d10ca4dfa053c6fb00dd004e09980130bca000c05580432c42029a099c0031d4e02ac0108d491d3e130c1cb8ea502f604cc81a8e9a8267000c0108d490156010c0098ea502f6029c05181b71d4e179474f84c3072e31fc64088251d3a2e3c11f8e972a1e21948e092c91d324cb4a2340ab80063a7c01285e515ed008600180a30046010c0109539014e135c888888f221a13ec2a192ba8043008401180ab0006028c0db80c509ae43c4889888f026612ec8868abd223203d435f864d18f21234607413380062cac3269118815b1afc59640ab80063a9c0018e9f0982008c05181b71d4a05ec0628e9b1656193475640a780063a7c75287c91d4102962448168810f12ec260910c80df000c21240238a52024c24c85e50043000c2128013941a000e010802300de000c043866101860304053819b0002198428580a50025029e00081c102a5029609e84c3006a0982043c08700de008c01080ad0a4a14bc299942b0a06555c0994087800601bc01180210002070404380a70182053405280ab027a48fc430414d8002030c33081c10b6e004c0a68153a156474426591fe829b00043e58d410495029e05380ad815a15ea053c02100de029c099c16d09ae02ae00081c12156487491792bb2cfa4ea2053c0870006008c02280ad014e16dcb1680672aae0f6447b918d09a21844369860e814f000c043806f0046008405181b7015a031c2b98045093600040e080a30612029c0b684d7215648748e88cd52345029eb16918d0baa02ac05340ad804201bc00080c503d202b426b8e1c815b000409e84d72156229c9174087815a0534011800300de008406180010382028c0db85b9061203040618661033652140fc848d0bfe098c58c81331616021c31d9234829b02b4001806f0042028c0a680c7004601140008021000601bc05181b7015a05340e088c702a605b424d830902aa12342ff8b1916160f240f84155833a1c2c252853f0502))))) (q (q (q (ReplayFast.packedGroup 6 0x135402f418d84760c2a0c3c4d51c2905fe26a904482fb1c445c0417b8c8a0cda0b4c64525d9057600f8f168287521416385eb2c065b9ca38861480b71eac139403b8076016a085c4d7207900ee06284d70075039e190865b18aa0d6201dc03b0002488201dc001239200ec000910e8077017c07397130ec64ac43bf875705d606ac01d8001014605740b4915f207a042c138865f001654bc851410b800200ecb8987630eae06ac0ae816922be0bac30c81430216190cbb4416980760004a5980a702ee061481e91f72336561c851415d8c3200ec00082a505260aa48af810b8002028c0854143a2be488c2aa919a8217050c81e40a7807211ea039c2af02fe102a02ec19d0e121c2c5c5405b814e135c073805b09ae01cc02e8001021647240ae825522bd0576000805d021647242f9919b1a4e195a085c00100a60bac085915f054a08ec75e86452451042e9d98763256200042b987cf23360a4c4ff83bf0e4646bc8fb839b214501ce02d84d700ba186400080a3244601cc8af810b23922a9c1548293028747dc45a919a8217135c000805b00e6457c6928d2700ba014c15c815c80e70004911861903ca17ccb11919b242a2d2c8e490bd05e616a4350857f0cfa156a02ec03b000240f202dc001003e042a01dc05b030201740d5803b026e072201dc03b014d017600084d7244100ee00f84d70076031402d8181000248848e48073245100ee02e8169018a016c0c0803b00ce220401b80970002028c3c6878b0eae4a0c26b809909b20ffc0a1801703e25414910416989ae0004913805b0076000406292232442457c8e481ab05d60a9411e86432a11050e00092248077037c02e814302f654e401d81c4828700ec023805d0002007c0a1851e816f024c15d403b808e0174062962d00ce037c00080a30c32016c0b483e525c6135c0f8817b016e0234464926b04ae147c911866b0d960eac4aa85c1007502de02e80df02d205ec02d84d70c32011c06280010146488428f8901035602da0bdc1932aad02de43580b705d6234202ec05d00b7000402d416d803e44b202ec4d700ba017e000801f244d017602e805f09ae000491096252451017602e84d7018a384c26b801f243a014c90b9625243d017600f817b02da135c0c0803701be017444592ab28461d8c3ab80990552039c00080a3214647dc0ee919a82f7230c0b684d7243a060402f922f02df01cca53949e82db135c00091c882d31364000956882bb00048cd9223244248a417886410c49056615489a6829f053c19841578122152a002c24302ae00147d8415785d2190c12183291f621ee4004937281eb08ec01993670f361c4c90040ab82ea069c5034023855624ca00fc0f50002443c0558ef9244206ac00f80a3014a428c0bb884300464724ada92288047008c2f2800101ea42140ac40ab8046007c014c0c1028d008e07a8001244a5b7407a8001221e48840d5801f018603048e48e150e6e014c3b18769106a1e643de80ab2446192412180292336525c01191f70686457a055c0ab0182007c0cd83a481eb135c07a41558002420484b82e70522556207ac15509aa007c0ab80f502ba051c000912b1c62493c929803504861314b0b415d80023a8c6ab8f111e2600d45a785f481eb00040608f151d46000478881ab062202ac05186fb01ea3a2c2658eea82af000426a801f02ba055c76d814723b9055e00084d502ba114c00f80c31e2a3a8c6ab8f110fda1d8c3bf815682bb03040628eda82ab13540558001282613e443980192a72276c27194ad225638c4328924e8197547c717823d1ba902ae055800100b6032c055815500ba000405190b525761d9c3c8801f09ae48946939221214605dc22e828d048e05668fb884d2451055600f80a3014b024c05285290bca126202ec00100b9032e26c80ab8156032c0aa801f0002028ca8b80f70182051c9278e31244a44ac92191dd217200d4b0b823b22de0afcb3891ad04de38320aac0cb015600047888ea31e0a3b6c78a81ab25761d9c3c88001192e326c00f825b1d1605547658b671dd605e49948f1882ab000464d801f192e096c745826f1dd6091c16a85cd1d71032e06580ab003e0004051819b01ee03040db90b509aa485488792212392428c70a81552336525c9d591f722be11cc0bc823b151609b45404155800209bc11691f72ce2457a065c001019502ae00080c31e223a8c78281551e2a05642f2805f035602aca4f4159818a2ed20abcc9b04b620947458eeb02f2528481c8ecb077e0bdc14341558002030c065415385620fd20a6c7a328bd051603a874681571d9c8e1881f1c21007e0a680ab003e1794000903d2442051493f8025214505160558001207a05140a6c0ab0002385405580010182443c81e801f0bca028c01290a30d3203140a692148157135c0a980ab006a007c2f28001209a39cc047849920061fb40d587650ece200440f85450e1e18c42c284ab209200ac82780c3098a17d4814415389ae02ac0a2c0010146007c2f28025216a06dc03a814b02a605143e1848d02aa04dc2ff8a1c82ab00044dc804282a717940128001210a211c06180011e22105c74540ab89ae02ac0008d8f018239ca055c0ab09ae007c2f280250002054c6ab8e2d1b5204a43e180c30d36381c6fb826f1bcd054e051801f0bca009400080c11d46) (ReplayFast.packedGroup 6 0x13401083a9018a0d8426780a50736109c0db8367034e04f403f840f06ba0f040bc88d514362a24af280f90a7603fc1118375005a57a40da407f86ce0d5c010839d104a0cf41648374804301041ab807f07461294020807f07460d5c132833d0bca1f3c010815a894b135419e85e51111099626a8356808301041ab42618c861cfa020c51b0082147c0adc5e507e60d9c25a84cf004a109c19a81b7034e056c27d960f1356103c1cd84d1008a06742528b2480830d5c03f83a3008221cc2c880190f7e52b428d404184c201041cd839d047e133c1b3813d06ae130c1ba86bf04ca4b2c9688a2e84cb2dbc1328a6e80830d5c130851d0a560e74268962d0b0a03141b48367098213b402085358c9a0dd2295d62d0b22147e03f83a28a3b09841b384cf2aae13e4b16858500fe0e8c1ab80c52a7202941b4839d084e0dd411e84c10ac219342e788310fa64c0c19a451b89aa0cf2277c4bd0145111e14b9692831b069488580d70aee13ba078d2c10f6a063201ec353030600f4151823b026e07ec07881f30ee600243a7807a83f704dc3ce879f0ee61d44b6c800703f5000600084468a33000455145178002278a289c0010dbd1446000863688cf0004233450f800224f2285c00110d913f6000959089e700043a244f1800259d2201c001080513960008cc089b7000465e44d18002391a267c0011c95132e0008f52895700047ac44a9800235e2251c0011af512560008fca892300047d3448980023db2243c0011ad911ee0008fa088db000465d4461800232fa22ec0011e85116e0008f3e88af0004796445180023cba227c0011e6911360008f3688970004656443980023f32219c0011f6d10c60008f4e885b00047a8442b80023d2a213c0011c91108e0008f56884300047a6441f8002359220cc0011e91105e0008fa4881f000472943f780023e2a1fac0011f190fce0008e5687e3000479d43ef80023dd21f6c0011add0fae0008f7887cf00047b943e580023dda1eac0011ad10f460008f7c879f000479843cd800232d21e4c0011acd0f1e0008f70875700047af43a3800239821cec0011cb90e6e0008d4286eb00047314369800239421b3c0011cb10d960008f5486c300047274357800239521a5c0011e710d0e0008f40868300047a2433f80023cf219ec0011cbd0cd60008e5a866700047ed433180023ea2196c0011fcd0c860008f96863f00047b7431780023f5a187c0011f5d0c2e0008fac860b00047b042ff80023f1a17bc0011f890bce0008d7085e300047ce42ef80023e22175c0011eb90b9e0008f3285a700047e842cd80023f22165c0011f450b0e0008f68857700047c842b9800235d2158c0011fb10abe0008fdc854300047cf429b80023d92143c0011f9d0a0e0008fe2850300046b1427d80023e6213cc0011ad509de0008f8e84e700047f0426f80023f02136c0011ed509860008e4c84af00047c2425380023d6a128c0011f0d08b60008f7a842300047ea420180023f920ffc0011fbd07e60008d7c83d700047bf41e9800232ca0f1c2a91229077e0f296030f8e5b9ca388cda83bb19142f041c99daa1eb20d7c3eb07e22952086c01b001e04320d5c51b0d9e307a0ccc5072dae140423f837d0cda1b340c9cc09032630c428c8a6c8327145428b8a78830f274438b8c4882ff135c099416f89b2017a0aec00108ad016e02d803a82ab00047b1413f80023efa099c0011f79028e0008fba80bf00047e1405b8c8a014c060807e80a7000409f403b817a000406095b71ca1007e0ca8589155500361e0805a80030574060815d00be05bc051803b02c20034b3882eb02aa18fc000813327661da43de939501e500060aa801f0002014c26a922680a7014c0ae9517051a028c141816f02aa00ec000800d02c20774b388aba82df057400080c303324722099c1550002061a02fc05f02a9014e0cc81c903be057400f8053032659c40e4803b0002028c0b091c9035605540b781af1361014e0e4815d026607940ae81550bf203040298829121606bc70f405382ba03040bf84e121e237cc07181ab00a604dc84385c5295646040c1895682df16bc0b741df82ba04ce060817f003e445c8e88e1d026648f20eec47302dd05b6246816c83830d94ae5417f82aa00ec56e817f02aa030c358417f8382077401d8001014611cc0bf800d2ce240ca0eec15500762b740aa81df018659c426a81dd204d077e0aa84d502aa007c80990450186409c15382eb0c7e202c0e041dd82aa007c82290311ffe0aac0d5816e83832dcc0aa417f82aa007c0bf419989aa05520b7c15505d65d720b6c18306a62b1c04f8b9082ab007c051819903ca00ec006815d0182030c0b681c10002477c719925124b208ec02987ed026605bc3b4876720a605cc3de87910cc21db4285815504f2482a0b6c0a30332079401d800d000205b20e4c0c302b906be0d79712838b51c4b7389ca833306640ae81c50381071e2f486ff0c250716a4280c105ae012c06196712a2e59bc09481c7081e07120e3c001225a38cc90590532176594c8ef41c58076028c0e1c08502c107060ae80c3000207048ee8e31003e495417593b324ae1914b09924e838303040ae41af8ed220fc32282eb2811057601d8001014601fc0ae41a58cfa19ac2b78b9c8333007c0c9c03b0002028c006917080bf)) (q (ReplayFast.packedGroup 6 0x27c060800d003e003c0cf82e905d60b9c09b86190a2e052c20d84c30c3d0126006800f007a056c30c80270612027c060801f00920bac1738137029609dc038c4c3149d012611d803525de0a3c3d7879b2a161564885403d82b600cc013809f0182003400f800f0c320c2401e830507ca11341fb823b051e04dc1748b4121de28f201ec619061200f4174829100921144129823b06a62d04b0f8b82809311cc5c28af527d22d0451e823b026e0f3a01ec03505d60b9c1f38137030608ec151835303f600f40fa81f3093a002400580808067027ca8b8619004e0c24060800d001e025c0199671091a052c0b085af0a222932019d671001a009c00782e905d60b9c019842b07ee11cc48c82ba80670654a424027813e1864038892d00920034007803300e224b4013809f0182547c13185eb0c32184430986a1035227ec07583d728720c341c6837b046205240478137068612c41f89623079d023e51d8a350c3628da042c08f01220082013c00d001e00cc2f5807125f624b4b97801f013e18442b8856b0f9e184ca3886ef004e02b411d80a10546136c04240ad879a0f3c0f580b7026e08b41cf875110321cb412840a1a5f624b45a180a1079a136c1a9844a81435cbc042cd1d06e1009e2f5809f0f9e18442b8808f00e25cbc0608619291a009c00a822501420dfc0b28370806701c497d892d0bd65cbc006801f001e027c18281e908a2021430885710ad61f3ca3880b70066094c14d835309722e4a042c26d001e190c03882c325f60c1404f8619091a0f141e3847525d901c62f5809f16ce184c2f596ad002a14ec0504049809609eca424033860a0a8c129400d813e545c06083c901e2003c04f80c100660fb4239828103061864024804b290a09ecb03966f04f21bbc20f82e905220032024c00f013e030401983ed08e60a040c183d509e60d4c0ef8195083e046c13c81c502d900ce060800f2ce22d9c1ea827903f2077415c401f81820bcc007809f003e198442d803307ea0554185842d262e04fa019c5eb04d6027c00f8049014205cc42d866101be003c0aa80ad08e601c413783990c22184c21483eb0ab21bbc0e9803304760a8c0fb879d0f361f8c3dc840d0fde0c9a038c00f003e027c42d86610b4a190c12180710146588c1d883ea80e309ac06f80ad013e216c330800f018216dc13a81d907d6098c302401f803e003c04f80710bd6055430886130ab21c2c1f5823b06960c2c28c82a303f607d2038c6190612007c007809f01820d2c0f883f507d604cc147813b029628f200fc00f003e191417f401f813e030402594850c3209ec0a5830902aa250c0f88a52801f003c04283aa801f003c1f783ab290a027c06084872c0e0bc4a8b819f0a7a113c0a586ed091a17fc23d84ed14b9003e00f800f013e11b404d8654803f0bc430c81e5001e027c060848704c6105c11f80f90ac2131415080712c6212c44048b68801f070c150801f075611b404d809f2ec6067c38581c7001e00540428ba10aae185c09684ae83870eac060848708f616f4165401f87560bbc0f2809f0182121c6f8829702b6113c28587750306007c210415b813e545a07cc0c12c46121a04fc0c1013d03c604b81c2813f0b6407880f9013e0a84178809b090e0eac125847b029614442ff848d01ff130c52d409f81fe03c424383ab013e0b1c16c815b0cee179c2ff848d004a0bbc6f8842107be20ba0adc46d0136023c0ad85fb089e11eca1382ca82b711b404d944881ff03c407c846d0136023c304825c81f303c424380f9082e0bc411f82c705de0b646f883ab051a2ee442781fb08421db422740f181e20b1c07f827902b6130c13b415b858e03fc16c82eb07ee11cc246827d0c8a300207fc0ff01f20b641f681d50ad207e207fc0f925de4b043da82e9051a08ec19b83270c8a0f1c16c85ae81e303e416382d9051a186417981f1061605541fa80f1282d03e604f8619058e0c2416b82d900ce0f9c07c8512800b131400240f987de0ba41f2825308e60f541e884c3027a2f6c9e58a4e815b0fd418594970695019e0608067012e058405680c3018203e41f783d10c7e04f41f584c304a211e453695e5252e300207cc0c12ce203e423d830f0c7e0aac07f814b0a220cfc0c18a13032a132ca418277057e291207fd671061e066c07b93ab0996520c13b40f9ace2030409e84d505e20c2c31f82ab01f2066c07b93ab085a520c1fa40f982960d2c5228183013e284a056c4d50186030404b816105e60bc4099863f04760a9c01980c1027a0bfc23c832f0f721eec9b3879127a201ec4da81cf015a014425781a32de2223a056c4ef05e501fe26a815480cf1354179404189aa04ca016c5e52a56082430740218a3e0d9c19a84cf00420e6c01683f32412509c40184d1103e02949d48426804303141b4802d07e60d9c19a84fb00420e7425d8067008201fc29a8c1e80ff1404283866d06fa1b2a033c36700420e7435f837480830d9c0628369005a0fcc010839d097614d4618402d866a01041cd84cf2aae13e401684d106ae135419e87870df6109a020c35700420e741b384c7005a134409d83750d7e00c402084ed0a46204c3fb84d5093e0cf42ac92870d2100b61ab8021073a010419a802d0736019c26780a5271a109c0db8375034e0d9c36884c1015900b634883350082) (q (ReplayFast.packedGroup 6 0x3ae23c8168819702dc04881e9126e0784160954d0bd6071c0ad8864810b07a40149439126e09e404286e50bd2071a042c02903d250e449b82791bda549438c80bf070e0de4234845f033206a4133926d1bd237942d086430b0e2f94606831916f100a60e180ab03120664075802908f20772014c199031202ac0e981031abe0ba40d48d5b1ac2317c6308085019603ac0be826b005207ac1488d51031a22446ab814b0d7e0ce453c41eb9752086c5c441e981d605f60be818906a9077e0d480bf03bd05f60c484fd02fa02fc0d441ab8356077e0c484fc838702fc05b417d81d6135c0c4817d004106ae05f81d282fb03ac04881e50312135c6ad80bf0332074c131814d1abe190c0c48d5f1ab2358438b817c8197032c72086431c89032e322864d1c7d00a60558029031235840cc81a91c82074c72281df1c6a032c32181f9012206ac30493f30932009411b8533051211920d5d5610b62098c1f4834503fa081c28281aa8197074c0d48e4125a21b2436892c506f65c0c202402983a606a40cc80ab08f2070c2518e331c7e024432687170052032a0e1c199015611e40e981a90c8a070c0488717005205a47168e370197300426080ea80534b4c246878905aa10bc131802924ea032c0c994310355077e0cc848d058a0b546f789e91bb9077626b8d6083a703ac0cc81a9157a135c0c48d571ab61a546b081c98c9a1dea0e1c189018d06a6081818903520084b0d974b0b1e1654af581c3031235646af80ab18be06646b0883708f21914388852d02d20be46a641c7812212620e2c5e511bd070e1c8837f07160e3c33a86b52d36120c2b9825e8353040c0c48d55035206620dfc1ab08fe064a0d4c1891ab2062462f8021072a06246af8d571ac21914050c711014102de05b82f2833303ac46981898172003407c84a8830f4f5c18083cb27d505b690a91c7027a04c20b2c00d0251057e26b842c802701d40098137027a4152009c013225d056e386870082930c042f893d706da539a0a3c2af017230aa0a1c4fb096a532a094c4d70041046e180936f12b1040e26b80ea81f3135407540f1834e0722075c10301e2007c6a980eb1c3a0bcc2a480bf1be6179470b8c6b18d214a407c83950e162d9cb4180ab1b4a386430788bf1bc6069c0bb855927e6374c3c180a7007208f46c5875d240a5c22078c0f105e5040e17980b91aa64b941798e03017e37cc0558e1701d638743e88da502064eec6f141038fa202449eb88850dad03c670d80b92dd903ae17980eb0172354a075c0f101d503e66358c69055a0a4c15282a91c36378c6e982bd1c0503c60788df30a5203e415682931c36126c6f140f9a5ca14a40788df3015631ac634825b0936362c6f18181006e02643ae87bd01f2191470f40f981e237cc174832b08f2387a078c0bf05e503ae05582f31b4a03ac6a98e171c3e1c44a5288230f2a56d405f8df281d702e417940b789ae00341cd40ad832e1baa055c3c901721212050c4a109f606640c3408f8622023a04fc60f0ba606d204dc09b011f114c05f8460810311e4247816880ef13640104071801a019c158404b89b206fa021c469044500f61e183e108c602ca019d113223244344f9911680532e045be871f16fd007e05c800c801f1f848c981dd2421003600685e5004a00a4060800f01be00cc021801f290a030c2ac9471007a0f5420c81eb07de0f94024c1370c3900f60db80df007a060c1a98a87029657d4374403d836e37c41f6843101e608ec09b8175034e0a7c0c483231525007e0198043036e00a400685e50182003c06f92b50b724414168801f029600f402483ed086203cc09b80aa809306dc0c1835302be42d454340438252003201ec3e7083207ac1f793bb07c900ce014800d0182003c09494850d360f24021830504a601dc1754029801a17943e1400d8066067c006803d04ae030c19880290182128c00780df0cca012411c824315d609ca024c00d007a095c18f80c3066210cc23982d7001e037c025803304f60c8414880c1094604dc01480490c2e15dc1069311168d01261b785ed075a28a201ec033033e003406084a3001e0c7c09b81e50052037c0e284330bba590cb73961f06d60dcc19083790cd20a5c1ed83a105a20cc411d8473145900ce0068029001e037c08180c109460c7c019843305b24e0c19982f70e160c5c276832d08361df40da842308265442019c00d01860cc406084a3290a095c11d802906a2003c01880df07c607ec0e2803c8053003c00680c1094600c406f80c306620c7c0148433030600cca42825704760d4c0fd8143007b111c19040338052003c00680c3063e10cc19884730182128c09b833303120654211402985b2003418f80c30182128c007819f27060ccc3858443088a1164237848f12322cdc96d8422803f179416c82d72dce51c4307400f8182007c007814708b5009e06182f0803f003c0068332801f003c00f802908a1007e00785e5005204a406080250f865214061869b0502115c0db844d089e0d740bc847300ea069c5458a8915ea0f04540823b07cd003e00683412a2e198406180f703360b5c060843306620c7c0db842304ae128c2398179034e08ec5458af5150100360618619003e00340608027061200cc0ad800f0092094c1e78137029601c41e8400f807a056c30c80270612) (ReplayFast.packedGroup 6 0x6606280118052009c000800d0042011c099813f28de0552000c001002209bc008800101f500460208027002200ac439801929590046013800d007e010407c804708c2139412d888f009206dc17f813f05e2031c32287112aae20dc59e40018022011c17b803b004e17940128047001a00840008825085a055417f830b0a1e031423b8029027a07443c6875702b601cc2334001804e169455e8001008e0bc40e482fe8003009c2f28025008e16940998abd05fe06dc4478001018a1afc59c864d05e1004630c8027001a01040248691002100ee013800d02fe0082008c03f004e186402485a5001a008401480450196555cb1686bb0afa016c5b0817f0c3200ec2d2938f004e003401080110b3a017c2608155085a0fd40bb9483138a0c2c0d283ea80bf009c006802102ba18641848027001a0084023842d07ea07c40bb9483052627145c3830b05aa0faa023c165004d01060478027808200fc023805f004e01bc01080c30336030420b8491075600a4033803501f20e941658859054101be26b8027804e017e023803f00be09bc038802100de066c06080f9005202941d2813f111e583c051407182de017e02384d7007e008406080290986017c07c80f702c2019c03881b706ca069c10086451655017e049803f004203040cd805f074a03ba02fc029006a135415888590929011e03f8047098201dc02f40cb807e02940684077819a0002023c0770252011c03b80c3020501de0238027804e05bc0104047819601dc02381008197011c01480eb00bd011e12193d30ea21ef4023805f025200fca8b828d187a0802023d3d30ea21ef4121803f09b213540109517051a011a03fc07f091101be006806700bd014e0ba80f08093003401080c500a500fe01f8155007e0594049403f80de059403780cb00de03b4014814b026e00fc07c804909ae130c010800d00ce030c2488a6d0c8a0802024c0f9025200340338210807f03b40148137029601bc01f82d3022e06dc85a84cb02ea281c26b8021033e0c3c061804908f5045e01285e5022d00fe0768029029601bc26b80210272135c010800d098604dc536803f09aa080201fc4d70042003401f864d0c9607fc1588859092a214c102413981860034081411789aa0842020c0410421040e26a849081db03ac037c06f00be0034010834b01da00a40c0813f026651bc07880a3085a1bec02980c681db017c0068021030204fc09980ed0bca0094078842c81db03b413780c505ee0034010818105e2078c32180f1061610b40cb83a7061207c456140ed801a00840c08133018a04e417881e306161c2c24982ff07d6582498480a680df01bc066c0c100ed01be1a58133027204fc076826f0bf200a40a5803109b2008403382f7019a060c18580c32ce20fac03785bd0145033606681950186284c178864b05fd0406060802881db136401085a50bf20d2c0998139018200a40a5800101da060c18580c32ce20bc4201815104c6547c51940ed806203340ca8a10819b04fc21681b7111e03343d68a070f024a040cf853b0ee21e2c1858a2701da0ff40e540fb89ae008400680ef89aa07fa065c4d508b9023609e960880cb06d49828222802303ac032822f002220b421680cb04de0dec06080c500420554178808d01de166405186d105fe12ec0e440ef80ca08bc416842d04de03bc4af816e81df0bc417b864303e20fd43ed830b049a0b540b7408d82ee0bc413783eb0206029c11e875d0f7a011e61e82fe8023032c11580652d7603bc00880c1018a0234010804709ae09bc1a5815507d60bc409c823d145e145451c401181960044b5d80eb04de0d2c07d80a30976030453480210272057207dc0eb0196004407796bb1296031417b805b032503be1bd86d081d703040944011802203acb5d401184560304010837b01965d641c38383071e0e34ab185bf018a0044077815d0a7214dc24781bd044606d496d8147050e0bfc0a184aa81df0e34a18955681d708ac03280c10042032c117838d105a01140468583020203f40758b652aad03aea6e811702ba05dc0af40cb819603040ae8020819708ac06080210b2a08bc11980ef06f6031407d80eb2d76032c02d974f037d03ae032822f01d503ee032822f01f65aec075c82d045e08cc11580ef018a03040108595070e0dec247871d02fa03ac21c83330286108a075c05b007603ac25a84810313300418c8b6c82fb028c050c2f7027e0bfc02d80a081f708bc119822b01de031406080210b2a0e1c1bd838d0a0e032c02d803b0326123caa080fb01d612d409f80a105fd03ae16680eb050d03ee60d8c1f0a1a29b2049c4d50911023e0b280a280a70574029808f16a6095432b817f005203ec07c813d09ae0bfc1f583f50e220a640be834b0296038c0c0842d0816024c3ad87170f22292c9d082cf08ee0c2a0bec8f504b60c2c422842c80a700a407c815d01f605fc27884c7027a014c388864102fa4b2c3ea417d8c821dea0adc29d134d040e17882a507d503ee26b813e8047090c09893c7004503e60658021001a0a0c26a82f68197135c17b40b793d610d456840ab8cd25b1a04ac1d926de0f74a2e408586f60ecc1104029805203e40c48094810307841f04029816e02fc0148081031203ea040c0b703d24b8c17e81990356021405580cb06fe31cc638808118d9)))) (q (q (ReplayFast.packedGroup 6 0x4c609880a483274cd4025418f9dda02920bcc0eb254505be1a380a4817b02f40ef414d80da567207dcb531a7503ae12180a481b308bc20a8250815702ac80d84f6814b03c406c801101f604f4052804b098a169403a80eb0f1e4d9c40a8263010605340b7810309da32640f5416f802204045a9809b04b603040bc81f081d7004407d80d9022e04f402584c50b4a04045a9809b03d61afc0c780eb0c8206ac0858abd03e6179405d823f0f7e05bc1118597034e083410f81ce814b012c00880f104c603c406c815b027a012c26285a5002204045a9809b03d61afc0c7864102162af40f985e50f7e08fc2cb8223041a02940c185652a55063e61892cb14d905e60bc818502dd0636026818e830706d40f5417f94b629cc3938a6e82eb1334a2b94768203040402584d702b6004408b8011009600d442c80f882b7004402584d701f50406025801109ae04020a1c4d701ed04fe07b80f189ae012a06cc0110096135c07c404b831a012c09f819b002202f40d2819528de00a2025c1930136063406c80bd002200a40d281950096096c0ba817701e2066c9e7878d0eae102c146824681e3065406c8011034a026c0c9804b04b605d40bb80bd005206340f8819b279e1e343ab840b02b608241d8814281b305fc0788195017a00a406c8011034a07c40c185290336012c2db814302b61d6c3c882312741036606c870b009706a4008804a81b305fc06c80f11142047c01c40f1831a05d40bf8195043603c206cc18d002206940ca818101b205d4078c0f103350366b2088a101b200e6a1881d2802f00e40088ea10072004477b8c9104be07940f08f05017a00a45da823b09aa4f44785874b0e9e096c11a92b10f223a247868785002e3c1c9c38ee883c300e40088ef71e1208f4648825f03ca12dcaae8f0b04b63a2405e8129145e3c1c87f81a715f100e6010803909ae443201cc23b00720a9426b8d231a4248540f093d109b21d2c90d875704b602640bb90a083c33484691899f243e136423c921b046a096c90e90a10c8a05dc3f94187888210fc1b1815281df0b9405940d18c860342024c02f054a0122053c18703e5012607780a68033006402440478032011a001c019000502de00c80b6801b0034442414f801a0782040c00d0101012e00c804a808700640a7403d801a010a000c03d0001025604a800082930524000411b8032046c0004187830e0002073c01901cd098e00c87fa828b00640a2415782ae0002130c00d0e75021e006808684bf2b7c000416782ce000212ec0191349095e9a2800084ab00643764253801a1c5a095c00d02550946a2e8000849b0c0c000424b80320d62124c9410001091600c8628847f0fe4000423780321fa211ac395000108ce36b8000846300642ff422f850a0002116c5a70001088e0068222823b006408e40b5803202d20f3c01903cd03a600c80e8844b006463c421b80321022108d535000108360069446841300641ff420180320d6a0ffc0190f1107ee006859e83f300342bc41f78032154a0fac00d0acd053600c814c824b003409241f38a9200020f8c0191be107ae00c84e083d35d2c00041e3ac7e00020eec00d2789074eaf5800083970064a2a41c9a7fa00020e3d26d0001070eb0d800081fb003407e41c1801a13220dfc00d289106f6a258000836f4f5c00041b390aa00020d8c1b3000102ce059800080d701ac000406980d200020d5c0191dc106a600c91ce834b006476b419b803247220ccc0192119065600c90f083270064685418d8032472a0bfc019204d05f6006849882f7006418341758032421a0b7c0191d0905b6180800082cb006424641618032123a0afc00d092d057600c82de82b3006416d415580320b8a0a9c01905b9050e00c9180827f00648e341398032099a099c01904bd02f605e800080c3018400041298032098a08fc1b1000102be0578000816302c4000411780323b72085c0191dc5040e00c8e6a8203006476c40fb80323a6a07cc0191db503de00c8ede80db01b400040ef8eba1dbc3ac40d184860342076c01909c2090c79240eb8032192c3238ede81a354a423e405f8032017a066d4271cc9009e00c802681970034000823528661b82063c01906f60e1c247405b80b60104751407f8032515403f407995362ac403c8a08818b0064add40c38002006425f84c508e6090c00880c302b20aa43ae87590eb61ef49b38791064e0b948e281a324da05b2061c4c7168902e6000831501723c4a060c00d05aa063205fc4c7097a492a056c7112949029635e8ae7023e2b92051c1a7094d028609d910e81270df4a5d407780020f642949431036201dc05692da812322e40488c3b0e4a30da048c7210e5630e2047d439086e21fc334952480ff00041be83890362198a03bc00103624c92039d115245a486ca378efe80e351bc925406f800202e40858e7280cf3a5c7558ea71d3e0984750405f9d36090c753405b827a04ec73240499d563a6c74c8ead02f63a5a023c98103822b62020c13d0cb1000e122824907a6000a01fc4b9223d00ee3858492804f26140a94021800202f40144019817e0002008c0b9000100360488001808e04fc013800d004205fc01380110032031401f8001001a0084052804705e2055417f842d27525bfcada4019804e003401084d70266004400c80a10001) (q (ReplayFast.packedGroup 6 0xfc366974f2d1e05cc04c875926ce018411c811927121c448914067829e4434261911a80c3056c2ef86e7296a03e413080b3029e01344f281de807f0dec1dd81c50bbd00ce00c8165001e00840ad806100ca2af436895410d924b14968837b007a5c0c07c81e9080a00fc019406580ca06d4235846904a61c540e385e503e60504a90406182ca003c2f586c9004a01940da846b0466094a00cc01105c1005600c8e9e801f14c424d80150a6207cc29d870502fa07ec0b285e70c16003c94e841106f60de41dd86eb00ce071c43c40158a6207cc29d817d093607ec0b2860b007a5a3c007c53b000a003c03092b50fe2184438286ff0042005403c95dd0165005601e81cb045201ac1098929232e0dbc00a81d70112043cb60838b042901ae113813280c301ac030953d27aa0eb40994079800a4ad43088253001e00442f3951d0e0a02cc033807903e2193c07980210a6e026c1b78139014e038c118926b0b62441a04dd1af009a25fc12b8133041e2bbc232407987f600841b791af12fe5c0c09991f115de119409f406786fe05c4049400f800a4ad43f880672a3a1bfc29d802900220084ab087e1001e08dc03c83fb25920f6c22495550362006c05940798cb65b9c1bf83af04b62bbc03c400f8c9e003c0794067808a0082002c029017a004411a816504a6019c26685eb0bce026c29b81fb0c1614ec2f18639129a074c27f83d9068a21bca57800503c61be4088804e800b059412c809d275a0fec32780f3014e089411884d70009029e0f8816915a240da04ec36f0416043a04dc01102ca019c014823504a6026c03681d307b20274304820102be178a04ec0bd002200a411a825302ca019c04d81d316a6179c2f485eb2c0e185c0f1812d009e5aac12d8109295e06aa04dc5eb02ca06d4122864f0306179c2d285f90c720b842b9860908e6039c5d58bad17222ebc34394ed0daa1bca033c029046a094c05e81f502fa06d430781472b5e0b8465580fb28de34fa02fc1290441016e09181888033056c75280051d4212e402c80191d561354754805b0072518c3ff880725621d4c02f92011d2d017e7508ea5007232040ad89ad00763a6474e848b0199016e7558ea102b63a9c033816f01a23a642ac86fc80332bdc0028ea100b212e47528035005200e4a318235100e3a9c3a98178800b017c74c80191d4e1354754800503e61794640802900b602740df405b89aa3aa40f985250a4e17942628c8102b61564b0c8e97051e075407a87af04e20b940cd400580be3a640ad8eab05d2006475386432c6207a42c289e9000a188c74b828d052220ec74e9367118a016c0c7401995ee017c0e1803902b6130c04d803b0031017e640802915ee017c0f4858f0a59017e0ad8ea7014e3aac3218af700da04ec059805f258e07a202fcea700be320401486532e623a5c02294c28277126c17684ad0afa02c42f586f705160b140b340a79d4e131457b806d1d4a056c0de80a71d2e3a742b082a301ea2074116409b9d3a3aac75282531d5a05944b7402980420ddc1c081610cde1b3404d838506920d3c114813b19ce34f423c80650a7614dc0148ad119a104ee1c0867b24f607dc1bb83850452058433786cd06920d3c261820919da019429d85370052331c09d817e84130e0433d927b03ee130c01a8377070a08a40b0866f0d9a436409e817f028e21640e98d3883ef0ddc1c282290702058433786cd013634946718d35027a11e45338a610e4a298a0f3c4d7007100a60888115045200a20f0c64b27e1077e886911b040a40020a7c4bd177d02860508ffe816b12fc90a4047a03605f2001c011016a135c01c8003016a098c010814f1e523c7465180b5008e07dc01a84c3027a2164785806d03be3a440c6813914da19143268f2703863c8a0efc14f1e3a02d401a88591e16011c0fb947d03ce01341b1819d03bb240c0e9414f89aa02d2000c14f000106a60938189877a08a202bc5d700ad03e6240818906360c745ae405784560eec0994055898604f40d39303103a208c9b388150f2a26cc9e889070a42073ca9b805500ae090427584710d8103a6074804081c707ec3058212811309fc0bd40759dce3a1c1e08ec680830ed4114403d86f60de40bd40399d4603e478c84791e223be464b8c9b004200e4111803d001a0e241bc845f038e08a478284b918022c6452d864b034e010478a825b1d1500e601080391e323be464b808903e608d455e85310172131404840399e223c6407c8f1704a6191438880390042016c09c8a7c80733c647888f170e2203e432282531d4611e477c8c97004205a4259816503fe131425c819d01723c14574803903d2074c620858f0a06127403a866d09c631442c081fb035100e677c8039011101fe010805b0272157a01ccc9b01c614a405d85b700fe00e2071cc9719363a2c2978ea302fa07cc78c8f110e363c5c0718e72829718fc1748295065501d6026836302e6240a027c075009d04e603a814a826701d409c412980ea04ca022c075025100a6022802880c3018401440b7816e0572033c067020106ae21e8218801f003c0f841a980da24ba0d2c87d0441008e01180a481971ae4065408f8d6e023a0cdc1dd038d02161db8084800b0014052405d856601720cac9891379000e001804680ff0e1403f408b81d65972021c08b0085) (ReplayFast.packedGroup 6 0x11a02ac0051e39012600b8eb6808f00fc0088047007600146058021002200e401a800510b21002023c03b0022008402380a5006e06640bb80f6806f013c0f48595038601b4000803700420014007843b08820d7ca3f81292ba5011e036800116a600fc01d8037000a000c0088029009e01240e181d303d2003c2c784410e06138c023404f80da00045a9803700520d8c06b804d0876110c3818903029a003a024c021000a0544a8f8045169a06540bb8f80807f00ec0028011007e55d4854403f80960044010800502ee00e477d8eff1d8e069cb078ef7007a11e4781403d827a012c00881cf0f261e3c3de9367029604c478081c31df900ee0108011002a00142124037800a00440108037184e00ec26c8014807708c40438005000600440108165174a2e5c01d8039098601d201dc177030a5c342619096806f00840028003010e2ab401b803b09ae27c201dc005000605941188aae806f004401c80750067130c558402da76e14bc0be401fae0a074a00dc00505f5004e26c80728017048c11440099e1a3c3c12994b11e0d0016004800b000a007c7818cab194a3ab465481eb007200a45b38147004200d413481e903a613e400985a50076163c0f18055009e096c74a40138012001400f800b1d5a00e40108f03006a09a40e984f9098604f40a38b670e1603b4041874f102e241c27484ed114239f474a819d00ba069c29f804505da2be2005c013006e00840028b67005a002c00d81d300324b443688033020100de00980050e1606d401682528013002401080f1000a2d9c3858013005a094c0da800b03a6006c00c92d10da200ce01e80f8803700dc00581d3000a1c2c009802d04a606d435a947f004200a400f803b003608a4ba786cd00662284ae8866d070e25fc06e804f02ad006e0e986b5005200145b3870b06f21b1c01e803f0166006cb208081087e14e429984e728ee05f201fc379000a1c2c0dc8163004a182401f403380661b3201bc00b03a600143858013005a094c0da802106fa0e3436886cd007600ce09481a48017004c016800516ce002c28394cd00d2072c059400b804200143858013005a094c0da81a90d7651fc00f8b6703d200cc01d858f013e078c005804e80671b24bb086d0805b00a4002870b046a2af40324013805200140ff8013005a07cc11a80e50a4a140c0e9402d80265d5c06381ff004200145b3870b04a60244016806d03a6003ca1888ee805b001400c803b010a017a00cc99f0172131405a4013818e07fc01080050e16183c30b9521099a179c37185652caa5c1404881d30b4618e42d88056801f07fc19d970b0165002e01480050e365742004c0f1001200145b384d7234900260108009035a00a4002870b001603ac26b8d37247a07cc05d9521117e42b42ac916902ee48a409e80488017002426b8029247a08d491b4009835a0024007800b019d003e01487eb04b62082005c009005200140bb89c509ae34dc82380c122d1002614980370302271404c875d0eb21d6c3d893670ee21e4495080090016008406f80050e160f8c2fc813700f60874120818b027207441928a7a800b00cc00c8165000a004400786d100ca051c32786d1046205940148021005a04e41148389071a048409382230266074c0098061009a032a016c02103d6018c06180eb0d46300452d8045005a190c17a4063817248dc09e80fe80c307a44be80b900e23c92019c01902ca00140088029001e0dfc1bd83790446008400988bb117e1bac0f9817d02f65c0c0f4810100660eec96280f9080a015e4cf80b880670de41bd837f06fa05940da803318b60ee40374033820203e410780bf0171004e010816504964b140da81830c9e0114a8f86a30186018c05c4005800a1ad40148235017a004400c800f02ca5504a3f8013049615c42b585d32b5e1b3429681e902fa0df41bc81590a0e1bac189864f00661c6c0ba4013800a00a411a954128fe006411881650d6a02f4008800f0f9e15ccb0388bf0c1e0a342f4806104720964127820703fa015cba7968f03d205cc095806b00f200cc0d08147002607245338a5f0a82287203cc101003208c40b280110052003c12d83df0226034c1c9806f180e01e42058039027a296c2848a5e80f31d743ad87bd0f220c9c0e682e5015101be11881650c9e01bc09e92ac80df4f04532406b824a0d12030c00f0ae6183c2f39607000a51fc35a823500321b9c2ef8061009a1c6c13081130352074a030c23102ca04e401981eb0c9e004c516825d14ca0c6c0d78a4d023a2962019c13904620594019825d14ca1c845334033826e04f40374019803200449374019801e00a401980050d6a00645bb817c803300cc05e815b005208d4002954128fe00640b2800f099a17ac03082e5007a072c366974f2d1e08a43368571180e05cc2818617051a00441cb8015049601ac04c82390eba074c3de8067064e0ca4394811880d7056c00895db072e0054035864501321d7ca044061899a00cc05e815b005208d4002954128fe00640b2800f00220e5c00a806107a6074c0f481c709f2514c0d4812f2e0a174c02b81a3180e05cc12580992bb61d543e9890900d7272488b406182ca00cc00280bd02b6019c03085d901f101860078617051a00cc05e80670bce13340148235000a5504a3f801902ca00441cb80150496))) (q (ReplayFast.packedGroup 6 0x8cbb386f11dfa1e4c3c588190ffa1cb49048f0103863bda001c03b0042012c0008173000a025c26c92250006064c205875b0f22023491d40038076001426c9225000206740cb90432152014c91640018006135c0108003006a00040088029000a005401c84c3027a002c004800f00322164006801303a6070c41b8105002e29b453987110189005e0108005008649940d495ce801b00440108005001a03a41188155004e2e92007c0090016008400180110072130c00a8035000200a40ec804d0292094c00b800f1035005e0108011002a00e409e8005001a03a411881251802301411480c50e4a0ef460140098016008400880150072000c26180350002006400b8859009a052412b8101001209a43228f0c802f00840028f81028a05440228b6880270084080825f10360122005c0210022005401c813d0006130c09c800b001b05941188a5a8017008409c8011002a00e409e800309860004002800b0db6598c12980b10c3e0412005c001001606dc006836d0365002e0108003002200e42618015027a04e4002840114da094c0628a1114e61c4406a40038006002c00980111df6001477f8f0100fe3c0a009c0010006004477d80131d0e14a43f3800b1e02008400a804b0052561c0478ee708e63c0c0b28168802700440018039004200540058f01027a012c0d38f032a6e5bfc056400b804200440018015007204f40028eff000205b426986db0a4e3a1c77d81a72c1e3bdc01581c71dfa25fc049809501d6002c094895d02a228ca001c001000a006c00986db000605dcacf40038002004c36d8011000a046c000800300261b6c00b816d0096006c23c8021000a11940218a0f15a604f43259224802f05940ff80d92e1600741084013800a094c15a804b0006006c23c8021000a13649129239027a05a4322871103fe010453e4003802200144f74001800a000401f801f002e006c4158017000a0084001813d01c1000e0258479002e22a405781a3235e0efc15b80050006038400981cf16a61e340c692b109b24684b3091648027004401080050025005e45480af03460adc02580110042001400a80391dfe323c7638efb1e0604f40c684791d6a00f42de8016803f00fc02580010a5200140018011004204e40168025002a00e47378eff1df63c0c018864b10b211e412e8a61148a3bdc0ff842f003d0096010803f005a04e400080250a520044002802f015607e429f85f70aa20bec0f48047243e48a4a378146805f0084017803f005a04e402580010a52004400280330a7e0bec0239229028e48ec20e8859246e070c90f40478096000c23c84d9020e410c05b8a08806700040278021027200fc02580050066011c02a903d244a01449144055804204e40258011000a12f4039903b243e014632581811425013e03681d3049a01da023d10f00ce131c0e19112807f135c0008011004200e426180471152047c05780b1056e00448d7836d0042005401c813d000a013c01f805b008211540c680f9014a03dcae98182809f000c97481531485011e0108011002a00e409e84c3000a04e45368033040a040c2038e78806700440028003004204e4521815303ca29b401983e30002009429480290ce602ac29b8a71008e4edc353869d0d5629ac5378a570b761cac0dd404781b6137426f816b03a6105405880af0202057c07c4033804204e4002800300220574521402d92860282000c021000200440168033002a00e401bce6f1d0e014c77d4033805a001417d801100021f5c01080050006102c3ad8791006600dcb7993cf207900de0258021214602348564033800a0ad2016c4d7004200040088005002a00e420095c70022001402985d080330014200400f8022008412f8859193d000601080110002003c01a80050066054c026815d06c6077426a80110072008400a800500aa2164785400f80220004002803302ba054c7438011009a0d8c00781dd1ded003e01c8021002a016425e80a31df5000600280030042135c000840b09b259a2000c04709ae0084017875926ce000467288490491000600880050066054c0ae8363004200bc3ac9367006e0064abc80c9021a1d5494084d7001e000411c80eb0dce15b488990a702ee52e491540018eb24d9c01b8005002200cc0ae815306c600840178019021a0004abc80d30eba1ef400184d7009614dc21f846f2e1603bc193400f80020014008803302ba054c06b83630052003a00cc011000a00cc0a9804d0042006401f802d03fa01aa016c011000a00cc0a9804d02ba035c1b18029042e52d40ed8001001f0d3421f802d001d00fe1c8837f0451006609a8011000a00cc0a9804d02ba035c01480210406049407e8229008201b4028837f06f201f40408019030e0704ade4037800a0044019815302ba011c26b8021009a035c1b1802903f24d3cb0e8115026a0494035813104521b9c1bf95bd03dd00b601484f5005900ce0028003004200ec01f8057006e00cc02e80b901d62a6c027804480bb0084205875b0f221d649b3808b09ae429c9e7922a806700140018011004200e40198011000a012c77f8efd0c922ada02bc03f000a000c008802100ae00e402e84bd1561017600280112abe015e010803f00760014001802f08161d643ad93670f22011c42484d721424f3c90b4047800a55aa01fc03f09ae) (q (ReplayFast.packedGroup 3 0xc002800d10cd001e001800909ae00ec010800f027a004400184c302ca08c40008173000a07443c6878f0e9a1dfc9b389b3000e275c00981e11cf23c740c894b91d21004e01d800102e639f40a3819129723a52007c00300420294008814300420004007819d04aa000c00484c3027207ac5368101038614ec129897a801f00840088003007605940f38231002207ac05281010986135c07b81170386094c4b6810a801b135c001400b8e9a135c73c81ed1d21002600881e70007000c00480111df10026001803b000200240cf819d032e00da004c03b0042000c0008173000a004477f8231027a012c7738f031df6) (ReplayFast.packedGroup 1 0x60004003819f03ce00840008007033a04e40cb819f0076003c0018173000a130c09e8009011a29b43c6864b001500260008007033e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36407 : (runProg 6 (evenMask 217) (s36407,get4 s36407 0) p36407).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1086 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6421 := (m.poolC false [20, 43] [24] 0 0 (by decide))
  have Z6423 := (m.poolC false [20, 43] [58] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h38 h72 h98 h104 h110 h112 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u103 := (R u112 (R u104 (R u72 Z2046 72) 104) 112)
  have u100 := (R u112 (R u104 (R u72 Z2055 72) 104) 112)
  have u46 := (R u110 Z2329 110)
  have u48 := (R u112 Z2435 112)
  have u111 := (R u112 (R u110 (R u104 Z2463 104) 110) 112)
  have u108 := (R u112 (R u110 (R u104 Z2472 104) 110) 112)
  have u128 := (R u112 (R u110 (R u104 Z2475 104) 110) 112)
  have u80 := (R u112 (R u110 (R u104 Z2476 104) 110) 112)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s36407 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3645,(R Z7193 u80 80),(R u1 Z3 1)⟩,⟨Z914,Z4728,(R (R Z7696 u98 98) u128 128),Z914⟩,⟨Z1515,(R (R Z5713 u100 100) u120 120),Z1515,Z1515⟩,⟨(R u38 Z2770 38),(R Z6828 u128 128),(R u38 Z2770 38),(R u38 Z2770 38)⟩⟩,⟨⟨Z165,Z4080,(R Z7325 u108 108),Z165⟩,⟨Z1086,Z5057,Z1086,Z1086⟩,⟨Z1631,(R Z6044 u80 80),Z1631,Z1631⟩,⟨(R u121 Z2944 121),Z6918,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z498,Z4268,(R (R Z7434 u80 80) u98 98),Z498⟩,⟨Z1190,Z5211,Z1190,Z1190⟩,⟨(R (R Z2217 u108 108) u111 111),(R Z6421 u108 108),(R (R Z2217 u108 108) u111 111),(R (R Z2217 u108 108) u111 111)⟩,⟨Z3193,(R Z6999 u98 98),Z3193,Z3193⟩⟩,⟨⟨Z682,(R Z4498 u120 120),(R Z7568 u98 98),Z682⟩,⟨(R u91 Z1383 91),(R Z5414 u120 120),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2592 u98 98),(R Z6749 u80 80),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3445,Z7091,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3756,Z7223,(R u65 Z28 65)⟩,⟨(R u27 Z945 27),Z4928,(R (R (R Z7749 u98 98) u108 108) u111 111),(R u27 Z945 27)⟩,⟨Z1534,(R Z5767 u100 100),Z1534,Z1534⟩,⟨Z2824,(R Z6849 u108 108),Z2824,Z2824⟩⟩,⟨⟨(R Z298 u102 102),Z4130,(R Z7353 u98 98),(R Z298 u102 102)⟩,⟨Z1105,(R Z5078 u100 100),Z1105,Z1105⟩,⟨Z1765,Z6090,Z1765,Z1765⟩,⟨(R u121 Z2977 121),(R Z6937 u80 80),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4324,(R Z7458 u80 80),(R u91 Z541 91)⟩,⟨Z1214,Z5267,Z1214,Z1214⟩,⟨(R Z2248 u48 48),(R Z6534 u98 98),(R Z2248 u48 48),(R Z2248 u48 48)⟩,⟨Z3266,(R (R Z7030 u111 111) u128 128),Z3266,Z3266⟩⟩,⟨⟨(R Z718 u80 80),(R Z4540 u120 120),(R Z7594 u98 98),(R Z718 u80 80)⟩,⟨(R u27 Z1400 27),Z5452,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2645,Z6767,Z2645,Z2645⟩,⟨Z3508,(R Z7111 u108 108),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3825,(R Z7253 u98 98),(R u1 Z45 1)⟩,⟨Z1006,Z4955,(R Z7778 u108 108),Z1006⟩,⟨Z1550,(R Z5813 u120 120),Z1550,Z1550⟩,⟨Z2864,(R Z6880 u128 128),Z2864,Z2864⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z4178,(R Z7389 u111 111),(R u104 (R u72 Z392 72) 104)⟩,⟨Z1128,Z5104,Z1128,Z1128⟩,⟨Z1832,(R Z6132 u98 98),Z1832,Z1832⟩,⟨Z3074,(R Z6958 u128 128),Z3074,Z3074⟩⟩,⟨⟨Z589,Z4374,(R Z7491 u98 98),Z589⟩,⟨(R u72 Z1241 72),Z5313,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2401,(R Z6682 u111 111),Z2401,Z2401⟩,⟨Z3327,Z7049,Z3327,Z3327⟩⟩,⟨⟨Z780,(R Z4584 u100 100),(R Z7638 u111 111),Z780⟩,⟨Z1455,(R Z5484 u120 120),Z1455,Z1455⟩,⟨Z2661,(R (R Z6786 u80 80) u108 108),Z2661,Z2661⟩,⟨Z3563,(R Z7133 u98 98),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3874,(R Z7294 u80 80),(R u65 Z115 65)⟩,⟨Z1037,(R Z5008 u120 120),Z1037,Z1037⟩,⟨(R u91 Z1590 91),Z5956,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u57 Z2926 57),Z6899,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z462,Z4222,(R (R Z7413 u80 80) u98 98),Z462⟩,⟨Z1146,(R Z5156 u100 100),Z1146,Z1146⟩,⟨(R u121 Z2100 121),(R Z6302 u80 80),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z3138 121),Z6979,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R (R Z644 u5 5) u45 45),(R Z4430 u100 100),(R (R Z7526 u98 98) u111 111),(R (R Z644 u5 5) u45 45)⟩,⟨Z1347,Z5365,Z1347,Z1347⟩,⟨Z2557,(R Z6730 u128 128),Z2557,Z2557⟩,⟨Z3382,(R Z7071 u80 80),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z875 65),Z4686,(R (R Z7672 u108 108) u128 128),(R u65 Z875 65)⟩,⟨Z1499,(R Z5548 u100 100),Z1499,Z1499⟩,⟨(R (R Z2698 u100 100) u120 120),Z6807,(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩,⟨Z3598,Z7168,Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3708,(R Z7199 u80 80),(R u1 Z10 1)⟩,⟨Z922,Z4906,(R Z7715 u108 108),Z922⟩,⟨Z1520,Z5723,Z1520,Z1520⟩,⟨Z2786,(R Z6834 u111 111),Z2786,Z2786⟩⟩,⟨⟨Z175,Z4098,(R Z7336 u108 108),Z175⟩,⟨Z1093,Z5061,Z1093,Z1093⟩,⟨(R Z1654 u128 128),Z6056,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u57 Z2948 57),Z6923,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z502,Z4290,(R Z7441 u80 80),Z502⟩,⟨Z1197,Z5219,Z1197,Z1197⟩,⟨Z2225,(R Z6454 u98 98),Z2225,Z2225⟩,⟨(R u110 Z3203 110),Z7005,(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩,⟨⟨(R Z694 u46 46),Z4506,Z7574,(R Z694 u46 46)⟩,⟨(R u91 Z1388 91),(R Z5427 u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2616,Z6753,Z2616,Z2616⟩,⟨Z3456,Z7095,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3776,(R Z7231 u108 108),(R u65 Z32 65)⟩,⟨(R u91 Z970 91),Z4937,(R (R (R Z7753 u98 98) u108 108) u128 128),(R u91 Z970 91)⟩,⟨Z1538,(R Z5778 u100 100),Z1538,Z1538⟩,⟨Z2843,Z6854,Z2843,Z2843⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z4142,(R Z7359 u98 98),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1109,Z5088,Z1109,Z1109⟩,⟨(R (R Z1788 u33 33) u39 39),(R Z6099 u128 128),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u121 Z2981 121),(R Z6943 u80 80),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4334,(R (R Z7470 u80 80) u108 108),(R u91 Z550 91)⟩,⟨(R Z1224 u8 8),(R Z5272 u100 100),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u110 (R u101 Z2311 101) 110),(R (R Z6552 u98 98) u111 111),(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩,⟨Z3273,(R Z7035 u128 128),Z3273,Z3273⟩⟩,⟨⟨Z732,Z4548,(R (R Z7613 u108 108) u111 111),Z732⟩,⟨(R u27 Z1404 27),(R Z5460 u120 120),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2649,(R Z6772 u108 108),Z2649,Z2649⟩,⟨Z3515,Z7116,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3835,(R Z7258 u108 108),(R u65 Z66 65)⟩,⟨Z1013,Z4964,Z7792,Z1013⟩,⟨(R u27 Z1558 27),(R Z5834 u120 120),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2872,Z6885,Z2872,Z2872⟩⟩,⟨⟨Z406,Z4186,Z7393,Z406⟩,⟨Z1132,(R Z5117 u100 100),Z1132,Z1132⟩,⟨(R u101 Z1898 101),Z6186,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R (R Z3099 u108 108) u128 128),Z6962,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R Z612 u80 80),Z4388,Z7501,(R Z612 u80 80)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5317 u100 100),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2488,(R Z6716 u80 80),Z2488,Z2488⟩,⟨Z3351,Z7054,Z3351,Z3351⟩⟩,⟨⟨(R (R Z799 u8 8) u48 48),(R Z4608 u120 120),(R (R Z7645 u98 98) u108 108),(R (R Z799 u8 8) u48 48)⟩,⟨Z1470,(R Z5495 u120 120),Z1470,Z1470⟩,⟨Z2665,(R Z6791 u80 80),Z2665,Z2665⟩,⟨Z3569,(R Z7140 u111 111),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3880,(R Z7298 u80 80),(R u65 Z125 65)⟩,⟨Z1041,(R Z5012 u100 100),Z1041,Z1041⟩,⟨(R u91 Z1597 91),(R Z5990 u98 98),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2931 121),Z6904,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z475,(R Z4240 u120 120),(R Z7420 u80 80),Z475⟩,⟨Z1152,(R Z5189 u120 120),Z1152,Z1152⟩,⟨Z2117,(R (R Z6324 u80 80) u108 108),Z2117,Z2117⟩,⟨(R u121 Z3149 121),Z6983,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z665,Z4448,(R (R Z7530 u98 98) u128 128),Z665⟩,⟨Z1353,(R Z5376 u100 100),Z1353,Z1353⟩,⟨Z2567,Z6734,Z2567,Z2567⟩,⟨Z3388,(R (R Z7077 u80 80) u111 111),Z3388,Z3388⟩⟩,⟨⟨Z892,(R Z4696 u120 120),(R (R Z7681 u111 111) u128 128),Z892⟩,⟨Z1503,Z5587,Z1503,Z1503⟩,⟨(R u101 Z2734 101),Z6814,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3614,(R Z7173 u80 80),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3722,Z7204,(R u65 Z20 65)⟩,⟨Z930,(R Z4911 u100 100),Z7728,Z930⟩,⟨Z1526,(R Z5748 u120 120),Z1526,Z1526⟩,⟨(R (R Z2802 u102 102) u120 120),(R Z6838 u128 128),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4112,(R Z7342 u128 128),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1097,Z5065,Z1097,Z1097⟩,⟨(R (R Z1658 u80 80) u128 128),Z6066,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u57 Z2952 57),Z6929,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z508,Z4304,(R (R (R Z7448 u80 80) u98 98) u111 111),Z508⟩,⟨Z1201,(R Z5231 u120 120),Z1201,Z1201⟩,⟨Z2232,(R Z6474 u111 111),Z2232,Z2232⟩,⟨Z3219,(R (R Z7017 u108 108) u111 111),Z3219,Z3219⟩⟩,⟨⟨(R u110 Z704 110),(R Z4516 u100 100),(R Z7581 u108 108),(R u110 Z704 110)⟩,⟨(R u91 Z1392 91),Z5432,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2626,(R Z6759 u111 111),Z2626,Z2626⟩,⟨Z3472,(R Z7102 u111 111),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3793,(R Z7238 u98 98),(R u1 Z37 1)⟩,⟨(R u91 Z979 91),Z4943,(R (R (R Z7762 u98 98) u111 111) u128 128),(R u91 Z979 91)⟩,⟨Z1542,(R (R Z5783 u100 100) u120 120),Z1542,Z1542⟩,⟨(R (R Z2853 u103 103) u120 120),(R Z6866 u108 108),(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z334 72),(R Z4152 u100 100),Z7367,(R u72 Z334 72)⟩,⟨Z1113,(R Z5092 u100 100),Z1113,Z1113⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z6110 u80 80),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6947,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u91 Z558 91),Z4352,(R (R Z7479 u80 80) u111 111),(R u91 Z558 91)⟩,⟨Z1228,(R Z5281 u120 120),Z1228,Z1228⟩,⟨(R u112 (R u110 Z2358 110) 112),(R Z6562 u98 98),(R u112 (R u110 Z2358 110) 112),(R u112 (R u110 Z2358 110) 112)⟩,⟨Z3282,Z7039,Z3282,Z3282⟩⟩,⟨⟨Z761,(R Z4560 u100 100),(R Z7624 u111 111),Z761⟩,⟨(R u91 Z1424 91),(R Z5467 u100 100),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2653,Z6777,Z2653,Z2653⟩,⟨Z3524,(R Z7123 u111 111),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z88,Z3859,(R Z7275 u108 108),Z88⟩,⟨Z1025,Z4970,(R (R Z7825 u108 108) u111 111),Z1025⟩,⟨(R u27 Z1565 27),(R Z5859 u120 120),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u57 Z2914 57),Z6889,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u1 Z424 1),Z4198,(R (R Z7401 u80 80) u98 98),(R u1 Z424 1)⟩,⟨Z1137,Z5139,Z1137,Z1137⟩,⟨(R u101 Z1903 101),(R Z6206 u108 108),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R (R Z3103 u108 108) u128 128),Z6968,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R Z4406 u120 120),Z7509,(R (R Z617 u80 80) u108 108)⟩,⟨Z1307,Z5324,Z1307,Z1307⟩,⟨(R u121 Z2525 121),Z6720,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3357,(R Z7058 u98 98),Z3357,Z3357⟩⟩,⟨⟨(R (R Z803 u8 8) u48 48),(R Z4634 u120 120),(R Z7650 u98 98),(R (R Z803 u8 8) u48 48)⟩,⟨Z1481,(R Z5504 u120 120),Z1481,Z1481⟩,⟨Z2673,Z6795,Z2673,Z2673⟩,⟨Z3575,(R (R Z7153 u108 108) u111 111),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3886,(R Z7305 u80 80),(R u65 Z130 65)⟩,⟨(R (R Z1065 u5 5) u53 53),(R Z5019 u100 100),(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨Z1614,Z6024,Z1614,Z1614⟩,⟨(R u121 Z2936 121),Z6908,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z482,Z4248,(R (R Z7424 u80 80) u98 98),Z482⟩,⟨Z1164,Z5193,Z1164,Z1164⟩,⟨(R Z2140 u46 46),Z6350,(R Z2140 u46 46),(R Z2140 u46 46)⟩,⟨Z3173,Z6989,Z3173,Z3173⟩⟩,⟨⟨Z670,Z4468,(R Z7550 u108 108),Z670⟩,⟨Z1357,(R Z5381 u100 100),Z1357,Z1357⟩,⟨Z2578,(R Z6738 u98 98),Z2578,Z2578⟩,⟨Z3415,(R (R Z7081 u80 80) u128 128),Z3415,Z3415⟩⟩,⟨⟨Z901,(R Z4712 u120 120),(R Z7686 u128 128),Z901⟩,⟨Z1507,Z5606,Z1507,Z1507⟩,⟨(R u101 Z2742 101),Z6818,(R u101 Z2742 101),(R u101 Z2742 101)⟩,⟨Z3618,(R Z7181 u108 108),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3750,Z7215,(R u65 Z24 65)⟩,⟨Z934,Z4923,(R Z7737 u98 98),Z934⟩,⟨Z1530,Z5752,Z1530,Z1530⟩,⟨Z2806,(R Z6844 u98 98),Z2806,Z2806⟩⟩,⟨⟨(R (R Z268 u5 5) u8 8),Z4122,(R Z7348 u111 111),(R (R Z268 u5 5) u8 8)⟩,⟨Z1101,Z5072,Z1101,Z1101⟩,⟨(R u38 Z1723 38),(R Z6075 u108 108),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u121 Z2973 121),(R Z6933 u80 80),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z512,Z4316,(R (R (R Z7452 u80 80) u98 98) u128 128),Z512⟩,⟨Z1206,(R Z5258 u100 100),Z1206,Z1206⟩,⟨Z2239,(R Z6494 u98 98),Z2239,Z2239⟩,⟨(R Z3259 u128 128),(R (R Z7021 u108 108) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z714,Z4530,(R Z7588 u98 98),Z714⟩,⟨(R u27 Z1396 27),Z5445,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2639,(R Z6763 u128 128),Z2639,Z2639⟩,⟨Z3489,(R Z7106 u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3820,(R Z7247 u128 128),(R u1 Z41 1)⟩,⟨Z989,Z4949,(R Z7766 u98 98),Z989⟩,⟨Z1546,(R Z5787 u100 100),Z1546,Z1546⟩,⟨(R Z2858 u103 103),(R Z6875 u111 111),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),Z4160,(R Z7380 u108 108),(R u104 (R u72 Z383 72) 104)⟩,⟨Z1123,Z5099,Z1123,Z1123⟩,⟨Z1822,Z6122,Z1822,Z1822⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6952 u108 108),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z578,Z4360,(R Z7484 u80 80),Z578⟩,⟨(R u72 Z1233 72),(R Z5307 u120 120),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u112 (R u110 Z2368 110) 112),(R Z6598 u128 128),(R u112 (R u110 Z2368 110) 112),(R u112 (R u110 Z2368 110) 112)⟩,⟨Z3319,(R Z7043 u98 98),Z3319,Z3319⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R (R Z4576 u100 100) u120 120),(R Z7631 u128 128),(R (R Z773 u80 80) u111 111)⟩,⟨(R u91 Z1428 91),Z5473,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2657,(R Z6781 u80 80),Z2657,Z2657⟩,⟨Z3547,(R Z7127 u128 128),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3864,(R Z7285 u111 111),(R u1 Z92 1)⟩,⟨Z1030,Z4991,(R (R Z7832 u108 108) u128 128),Z1030⟩,⟨(R u91 Z1580 91),(R Z5870 u120 120),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u57 Z2920 57),(R Z6894 u108 108),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4214 u100 100),(R Z7407 u80 80),(R u65 Z443 65)⟩,⟨Z1141,(R Z5151 u100 100),Z1141,Z1141⟩,⟨(R u38 (R u37 Z1915 37) 38),(R Z6256 u98 98),(R u38 (R u37 Z1915 37) 38),(R u38 (R u37 Z1915 37) 38)⟩,⟨(R u57 Z3118 57),Z6973,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z639 u5 5),Z4416,(R Z7517 u111 111),(R Z639 u5 5)⟩,⟨Z1331,Z5346,Z1331,Z1331⟩,⟨Z2541,(R Z6726 u111 111),Z2541,Z2541⟩,⟨Z3375,(R Z7067 u128 128),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z862 65),(R Z4678 u120 120),(R (R Z7668 u108 108) u111 111),(R u65 Z862 65)⟩,⟨Z1494,Z5508,Z1494,Z1494⟩,⟨Z2688,Z6802,Z2688,Z2688⟩,⟨Z3589,(R Z7164 u111 111),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z161,Z4062,Z7317,Z161⟩,⟨Z1070,(R Z5051 u120 120),Z1070,Z1070⟩,⟨Z1626,Z6034,Z1626,Z1626⟩,⟨(R u121 Z2940 121),Z6914,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z486,Z4256,(R Z7430 u80 80),Z486⟩,⟨Z1184,(R Z5198 u100 100),Z1184,Z1184⟩,⟨Z2170,(R Z6400 u128 128),Z2170,Z2170⟩,⟨(R Z3182 u46 46),(R (R Z6994 u98 98) u108 108),(R Z3182 u46 46),(R Z3182 u46 46)⟩⟩,⟨⟨Z674,(R Z4476 u100 100),(R Z7559 u111 111),Z674⟩,⟨(R u91 Z1379 91),(R Z5408 u120 120),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2588 u98 98),Z6745,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3433,(R Z7085 u98 98),Z3433,Z3433⟩⟩,⟨⟨Z908,(R Z4720 u120 120),(R (R Z7692 u98 98) u111 111),Z908⟩,⟨Z1511,(R Z5659 u120 120),Z1511,Z1511⟩,⟨Z2753,(R Z6824 u111 111),Z2753,Z2753⟩,⟨Z3637,(R Z7187 u128 128),Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3647,(R (R Z7195 u80 80) u108 108),(R u1 Z5 1)⟩,⟨Z916,Z4730,(R Z7700 u111 111),Z916⟩,⟨Z1517,(R Z5714 u100 100),Z1517,Z1517⟩,⟨Z2771,(R Z6829 u98 98),Z2771,Z2771⟩⟩,⟨⟨(R Z166 u8 8),(R Z4082 u100 100),(R Z7327 u111 111),(R Z166 u8 8)⟩,⟨Z1089,Z5058,Z1089,Z1089⟩,⟨Z1634,Z6046,Z1634,Z1634⟩,⟨(R u121 Z2945 121),Z6919,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z499,Z4272,(R (R Z7437 u80 80) u108 108),Z499⟩,⟨Z1194,(R Z5212 u100 100),Z1194,Z1194⟩,⟨(R (R Z2219 u108 108) u111 111),(R Z6423 u108 108),(R (R Z2219 u108 108) u111 111),(R (R Z2219 u108 108) u111 111)⟩,⟨(R u110 Z3194 110),(R (R Z7000 u98 98) u128 128),(R u110 Z3194 110),(R u110 Z3194 110)⟩⟩,⟨⟨Z683,(R Z4500 u120 120),Z7569,Z683⟩,⟨(R u91 Z1384 91),Z5418,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2593 u98 98),Z6750,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3446,Z7092,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3757,Z7225,(R u65 Z29 65)⟩,⟨(R u27 Z954 27),Z4931,(R (R Z7750 u98 98) u108 108),(R u27 Z954 27)⟩,⟨Z1535,(R Z5774 u100 100),Z1535,Z1535⟩,⟨(R (R Z2829 u39 39) u53 53),(R Z6851 u111 111),(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩⟩,⟨⟨Z300,Z4132,(R (R Z7355 u98 98) u108 108),Z300⟩,⟨Z1106,Z5082,Z1106,Z1106⟩,⟨Z1773,Z6092,Z1773,Z1773⟩,⟨(R u121 Z2978 121),(R (R Z6939 u80 80) u108 108),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4326,(R Z7459 u80 80),(R u91 Z544 91)⟩,⟨Z1216,(R Z5268 u100 100),Z1216,Z1216⟩,⟨(R Z2249 u48 48),(R Z6536 u98 98),(R Z2249 u48 48),(R Z2249 u48 48)⟩,⟨Z3268,Z7031,Z3268,Z3268⟩⟩,⟨⟨Z724,Z4542,(R Z7595 u98 98),Z724⟩,⟨(R u27 Z1401 27),Z5453,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2646,Z6768,Z2646,Z2646⟩,⟨Z3509,(R Z7113 u111 111),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3829,(R Z7254 u98 98),(R u65 Z62 65)⟩,⟨Z1008,(R Z4956 u100 100),(R Z7779 u108 108),Z1008⟩,⟨Z1551,Z5816,Z1551,Z1551⟩,⟨Z2866,(R Z6882 u128 128),Z2866,Z2866⟩⟩,⟨⟨(R u104 (R u72 Z395 72) 104),Z4180,(R Z7390 u111 111),(R u104 (R u72 Z395 72) 104)⟩,⟨Z1129,(R Z5111 u120 120),Z1129,Z1129⟩,⟨Z1833,(R Z6150 u111 111),Z1833,Z1833⟩,⟨Z3075,Z6959,Z3075,Z3075⟩⟩,⟨⟨Z590,Z4380,(R Z7494 u108 108),Z590⟩,⟨(R u72 Z1244 72),Z5314,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R (R (R Z2404 u39 39) u45 45) u48 48),Z6713,(R (R (R Z2404 u39 39) u45 45) u48 48),(R (R (R Z2404 u39 39) u45 45) u48 48)⟩,⟨Z3337,Z7050,Z3337,Z3337⟩⟩,⟨⟨Z783,(R Z4588 u100 100),Z7640,Z783⟩,⟨Z1457,Z5485,Z1457,Z1457⟩,⟨Z2662,(R (R Z6788 u80 80) u111 111),Z2662,Z2662⟩,⟨Z3564,(R Z7134 u98 98),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3875,(R Z7295 u80 80),(R u65 Z116 65)⟩,⟨Z1038,Z5009,Z1038,Z1038⟩,⟨(R u91 Z1591 91),(R Z5970 u80 80),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u57 Z2928 57),(R Z6900 u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z469,Z4230,(R (R Z7416 u80 80) u108 108),Z469⟩,⟨Z1147,Z5180,Z1147,Z1147⟩,⟨(R u121 Z2102 121),(R (R Z6310 u80 80) u98 98),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z3142 121),Z6980,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z647,(R Z4432 u100 100),(R Z7527 u98 98),Z647⟩,⟨Z1350,Z5367,Z1350,Z1350⟩,⟨Z2560,Z6731,Z2560,Z2560⟩,⟨Z3384,(R (R Z7072 u80 80) u98 98),Z3384,Z3384⟩⟩,⟨⟨Z878,Z4688,(R Z7678 u111 111),Z878⟩,⟨Z1500,(R Z5550 u100 100),Z1500,Z1500⟩,⟨(R (R Z2699 u100 100) u120 120),(R Z6808 u98 98),(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩,⟨Z3602,Z7170,Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3713,(R Z7200 u80 80),(R u1 Z15 1)⟩,⟨Z923,Z4907,(R Z7716 u108 108),Z923⟩,⟨Z1521,Z5724,Z1521,Z1521⟩,⟨Z2788,Z6835,Z2788,Z2788⟩⟩,⟨⟨(R u72 Z184 72),(R Z4106 u120 120),(R Z7338 u111 111),(R u72 Z184 72)⟩,⟨Z1094,Z5062,Z1094,Z1094⟩,⟨(R (R Z1655 u80 80) u128 128),Z6058,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u57 Z2949 57),(R Z6925 u108 108),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z504,Z4292,(R (R Z7443 u80 80) u128 128),Z504⟩,⟨Z1198,Z5224,Z1198,Z1198⟩,⟨Z2226,(R Z6456 u98 98),Z2226,Z2226⟩,⟨(R u110 Z3204 110),Z7006,(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩,⟨⟨(R Z697 u46 46),Z4508,Z7575,(R Z697 u46 46)⟩,⟨(R u91 Z1389 91),Z5428,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2619,(R Z6754 u98 98),Z2619,Z2619⟩,⟨Z3469,Z7096,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3780,(R Z7233 u111 111),(R u65 Z33 65)⟩,⟨(R u91 Z971 91),Z4938,(R (R Z7759 u98 98) u111 111),(R u91 Z971 91)⟩,⟨Z1539,(R (R Z5779 u100 100) u120 120),Z1539,Z1539⟩,⟨Z2845,(R Z6855 u128 128),Z2845,Z2845⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z4146,(R Z7360 u98 98),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1110,Z5089,Z1110,Z1110⟩,⟨Z1811,(R Z6100 u128 128),Z1811,Z1811⟩,⟨(R u121 Z2982 121),(R Z6944 u80 80),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4336,(R (R Z7471 u80 80) u108 108),(R u91 Z554 91)⟩,⟨(R Z1225 u8 8),(R (R Z5273 u100 100) u120 120),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u101 Z2320 101),(R Z6554 u98 98),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3275,(R Z7036 u128 128),Z3275,Z3275⟩⟩,⟨⟨Z733,Z4550,(R Z7614 u108 108),Z733⟩,⟨(R u91 Z1421 91),Z5461,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2650,(R Z6774 u111 111),Z2650,Z2650⟩,⟨Z3517,(R Z7117 u128 128),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3837,Z7262,(R u65 Z67 65)⟩,⟨Z1014,Z4965,(R Z7793 u128 128),Z1014⟩,⟨(R u27 Z1559 27),(R Z5853 u120 120),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2874,(R Z6886 u80 80),Z2874,Z2874⟩⟩,⟨⟨(R u1 Z408 1),Z4188,Z7395,(R u1 Z408 1)⟩,⟨Z1133,Z5127,Z1133,Z1133⟩,⟨(R u101 Z1899 101),Z6190,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z3100 u128 128),(R Z6964 u108 108),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4398,(R Z7502 u98 98),(R (R Z613 u80 80) u108 108)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5318,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u57 Z2490 57),Z6717,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3352,Z7055,Z3352,Z3352⟩⟩,⟨⟨(R Z800 u48 48),Z4612,(R (R Z7647 u98 98) u111 111),(R Z800 u48 48)⟩,⟨Z1475,Z5500,Z1475,Z1475⟩,⟨Z2666,(R (R Z6792 u80 80) u128 128),Z2666,Z2666⟩,⟨Z3570,Z7142,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3881,(R (R Z7300 u80 80) u108 108),(R u65 Z126 65)⟩,⟨Z1042,(R Z5015 u100 100),Z1042,Z1042⟩,⟨(R u91 Z1598 91),(R Z5992 u98 98),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2932 121),Z6905,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z478,Z4242,(R Z7421 u80 80),Z478⟩,⟨Z1158,Z5190,Z1158,Z1158⟩,⟨Z2131,(R Z6342 u80 80),Z2131,Z2131⟩,⟨(R u121 Z3150 121),(R Z6985 u108 108),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z666,(R Z4456 u120 120),(R (R Z7547 u108 108) u111 111),Z666⟩,⟨Z1354,(R Z5377 u100 100),Z1354,Z1354⟩,⟨Z2568,Z6735,Z2568,Z2568⟩,⟨Z3390,(R Z7078 u80 80),Z3390,Z3390⟩⟩,⟨⟨Z894,Z4700,Z7683,Z894⟩,⟨Z1504,(R Z5588 u100 100),Z1504,Z1504⟩,⟨(R u101 Z2736 101),Z6815,(R u101 Z2736 101),(R u101 Z2736 101)⟩,⟨Z3615,Z7176,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3726,(R Z7205 u98 98),(R u65 Z21 65)⟩,⟨Z931,(R Z4917 u120 120),(R Z7731 u128 128),Z931⟩,⟨Z1527,(R Z5749 u120 120),Z1527,Z1527⟩,⟨(R (R Z2803 u102 102) u120 120),(R Z6839 u98 98),(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4114,(R Z7343 u98 98),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1098,(R Z5069 u120 120),Z1098,Z1098⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6068,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u57 Z2953 57),Z6930,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z509,Z4308,(R (R Z7449 u80 80) u98 98),Z509⟩,⟨Z1202,Z5233,Z1202,Z1202⟩,⟨Z2233,Z6478,Z2233,Z2233⟩,⟨Z3233,(R Z7018 u108 108),Z3233,Z3233⟩⟩,⟨⟨Z705,Z4518,Z7584,Z705⟩,⟨(R u91 Z1393 91),(R Z5433 u100 100),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2627,Z6760,Z2627,Z2627⟩,⟨Z3473,Z7103,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3799,(R Z7241 u108 108),(R u1 Z38 1)⟩,⟨(R u91 Z980 91),Z4946,(R Z7763 u98 98),(R u91 Z980 91)⟩,⟨Z1543,(R (R Z5784 u100 100) u120 120),Z1543,Z1543⟩,⟨(R (R Z2855 u103 103) u120 120),(R Z6867 u108 108),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R Z352 u103 103),Z4154,(R Z7369 u128 128),(R Z352 u103 103)⟩,⟨Z1114,Z5093,Z1114,Z1114⟩,⟨(R Z1815 u100 100),(R Z6112 u80 80),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6948,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z560,(R Z4354 u120 120),(R (R Z7480 u80 80) u111 111),Z560⟩,⟨Z1229,(R Z5288 u120 120),Z1229,Z1229⟩,⟨(R u112 (R u110 Z2359 110) 112),(R Z6564 u98 98),(R u112 (R u110 Z2359 110) 112),(R u112 (R u110 Z2359 110) 112)⟩,⟨(R Z3288 u48 48),Z7040,(R Z3288 u48 48),(R Z3288 u48 48)⟩⟩,⟨⟨Z764,(R Z4566 u100 100),(R Z7625 u111 111),Z764⟩,⟨(R u91 Z1425 91),(R (R Z5469 u100 100) u120 120),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2654,(R Z6778 u128 128),Z2654,Z2654⟩,⟨Z3525,Z7124,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3860,(R Z7276 u108 108),(R u1 Z89 1)⟩,⟨Z1026,(R Z4975 u120 120),(R Z7827 u108 108),Z1026⟩,⟨(R u27 Z1566 27),(R Z5863 u120 120),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u57 Z2915 57),Z6890,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u65 Z434 65),Z4204,(R Z7402 u80 80),(R u65 Z434 65)⟩,⟨Z1138,(R Z5144 u120 120),Z1138,Z1138⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),Z6246,(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨Z3105,(R Z6970 u128 128),Z3105,Z3105⟩⟩,⟨⟨Z618,(R Z4408 u120 120),(R Z7511 u128 128),Z618⟩,⟨Z1324,Z5325,Z1324,Z1324⟩,⟨(R u121 Z2529 121),(R Z6721 u98 98),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3359,(R Z7061 u108 108),Z3359,Z3359⟩⟩,⟨⟨Z830,(R Z4636 u120 120),(R (R Z7651 u98 98) u128 128),Z830⟩,⟨Z1482,(R Z5505 u120 120),Z1482,Z1482⟩,⟨Z2675,(R Z6796 u98 98),Z2675,Z2675⟩,⟨Z3577,(R Z7154 u108 108),Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z139,Z3891,Z7308,Z139⟩,⟨(R (R Z1066 u5 5) u53 53),(R Z5020 u100 100),(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨Z1620,(R Z6028 u128 128),Z1620,Z1620⟩,⟨(R u121 Z2937 121),(R Z6910 u108 108),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z483,Z4250,(R Z7425 u80 80),Z483⟩,⟨Z1175,Z5194,Z1175,Z1175⟩,⟨(R u110 Z2150 110),Z6354,(R u110 Z2150 110),(R u110 Z2150 110)⟩,⟨(R Z3179 u46 46),Z6990,(R Z3179 u46 46),(R Z3179 u46 46)⟩⟩,⟨⟨Z671,Z4470,(R (R Z7551 u108 108) u128 128),Z671⟩,⟨Z1358,Z5403,Z1358,Z1358⟩,⟨Z2580,(R Z6741 u108 108),Z2580,Z2580⟩,⟨Z3417,Z7082,Z3417,Z3417⟩⟩,⟨⟨Z904,(R Z4714 u120 120),(R Z7687 u128 128),Z904⟩,⟨Z1508,(R Z5609 u100 100),Z1508,Z1508⟩,⟨(R u101 Z2745 101),(R Z6819 u98 98),(R u101 Z2745 101),(R u101 Z2745 101)⟩,⟨Z3620,(R Z7183 u111 111),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3752,Z7216,(R u65 Z25 65)⟩,⟨Z935,Z4925,(R Z7738 u98 98),Z935⟩,⟨Z1531,(R (R Z5757 u100 100) u120 120),Z1531,Z1531⟩,⟨Z2811,(R Z6845 u98 98),Z2811,Z2811⟩⟩,⟨⟨(R u72 Z284 72),Z4124,Z7349,(R u72 Z284 72)⟩,⟨Z1102,Z5073,Z1102,Z1102⟩,⟨(R u38 Z1724 38),(R Z6076 u108 108),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u121 Z2974 121),(R Z6934 u80 80),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4318,(R (R Z7454 u80 80) u108 108),(R u27 Z518 27)⟩,⟨Z1208,(R Z5264 u120 120),Z1208,Z1208⟩,⟨Z2243,(R Z6496 u98 98),Z2243,Z2243⟩,⟨(R (R Z3260 u111 111) u128 128),(R Z7027 u111 111),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨(R u110 Z715 110),Z4532,(R (R Z7590 u98 98) u108 108),(R u110 Z715 110)⟩,⟨(R u27 Z1397 27),Z5446,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2641,(R Z6764 u80 80),Z2641,Z2641⟩,⟨Z3491,Z7107,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3821,(R Z7248 u98 98),(R u1 Z42 1)⟩,⟨Z1001,Z4951,(R (R Z7767 u98 98) u128 128),Z1001⟩,⟨Z1547,(R Z5788 u100 100),Z1547,Z1547⟩,⟨Z2860,(R Z6876 u111 111),Z2860,Z2860⟩⟩,⟨⟨(R u72 Z385 72),Z4166,(R Z7381 u108 108),(R u72 Z385 72)⟩,⟨Z1125,Z5100,Z1125,Z1125⟩,⟨Z1826,Z6124,Z1826,Z1826⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6954 u111 111),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z580,Z4362,(R Z7486 u80 80),Z580⟩,⟨(R u72 Z1235 72),(R Z5308 u120 120),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u112 (R u110 Z2371 110) 112),(R Z6600 u128 128),(R u112 (R u110 Z2371 110) 112),(R u112 (R u110 Z2371 110) 112)⟩,⟨Z3320,Z7044,Z3320,Z3320⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R Z4578 u100 100),(R Z7632 u128 128),(R (R Z774 u80 80) u111 111)⟩,⟨(R u91 Z1429 91),Z5478,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2658,(R Z6782 u80 80),Z2658,Z2658⟩,⟨Z3548,(R Z7128 u98 98),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3866,Z7290,(R u1 Z99 1)⟩,⟨Z1031,(R Z5002 u100 100),(R Z7843 u111 111),Z1031⟩,⟨(R u91 Z1584 91),(R Z5871 u120 120),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u57 Z2921 57),(R Z6896 u111 111),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4216 u100 100),(R Z7408 u80 80),(R u65 Z450 65)⟩,⟨Z1142,(R (R Z5153 u100 100) u120 120),Z1142,Z1142⟩,⟨(R u57 Z2067 57),(R Z6267 u108 108),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z3132 121),(R Z6975 u108 108),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z4420,Z7519,(R (R Z640 u5 5) u45 45)⟩,⟨Z1332,Z5357,Z1332,Z1332⟩,⟨Z2551,Z6727,Z2551,Z2551⟩,⟨Z3376,(R Z7068 u80 80),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z866 65),(R Z4680 u120 120),(R Z7669 u108 108),(R u65 Z866 65)⟩,⟨Z1495,(R Z5532 u100 100),Z1495,Z1495⟩,⟨(R (R Z2694 u100 100) u120 120),Z6803,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,⟨Z3591,(R Z7165 u111 111),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4072,Z7320,(R Z162 u8 8)⟩,⟨Z1073,(R Z5052 u120 120),Z1073,Z1073⟩,⟨Z1627,Z6038,Z1627,Z1627⟩,⟨(R u121 Z2941 121),Z6915,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z488,Z4258,(R Z7431 u80 80),Z488⟩,⟨Z1187,Z5202,Z1187,Z1187⟩,⟨Z2175,Z6402,Z2175,Z2175⟩,⟨(R Z3183 u46 46),(R (R Z6996 u98 98) u111 111),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z676,Z4480,(R Z7565 u128 128),Z676⟩,⟨(R u91 Z1380 91),Z5409,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2589,Z6746,Z2589,Z2589⟩,⟨Z3437,Z7086,Z3437,Z3437⟩⟩,⟨⟨Z909,Z4722,(R Z7693 u98 98),Z909⟩,⟨Z1512,Z5661,Z1512,Z1512⟩,⟨Z2764,Z6825,Z2764,Z2764⟩,⟨Z3639,(R Z7188 u80 80),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3649,(R (R Z7197 u80 80) u111 111),(R u1 Z6 1)⟩,⟨Z920,Z4732,(R (R Z7713 u108 108) u111 111),Z920⟩,⟨Z1518,(R Z5716 u100 100),Z1518,Z1518⟩,⟨(R Z2775 u53 53),Z6830,(R Z2775 u53 53),(R Z2775 u53 53)⟩⟩,⟨⟨(R Z167 u8 8),(R Z4084 u100 100),(R Z7331 u128 128),(R Z167 u8 8)⟩,⟨Z1091,Z5059,Z1091,Z1091⟩,⟨Z1643,Z6050,Z1643,Z1643⟩,⟨Z2946,Z6920,Z2946,Z2946⟩⟩,⟨⟨Z500,(R Z4276 u100 100),(R (R Z7439 u80 80) u111 111),Z500⟩,⟨Z1195,Z5213,Z1195,Z1195⟩,⟨(R Z2220 u108 108),Z6442,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u110 Z3201 110),(R Z7002 u108 108),(R u110 Z3201 110),(R u110 Z3201 110)⟩⟩,⟨⟨Z685,Z4502,(R Z7571 u108 108),Z685⟩,⟨(R u91 Z1385 91),Z5420,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2594,Z6751,Z2594,Z2594⟩,⟨Z3447,Z7093,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3763,(R Z7226 u128 128),(R u65 Z30 65)⟩,⟨(R u91 Z964 91),(R Z4933 u120 120),(R (R Z7751 u98 98) u108 108),(R u91 Z964 91)⟩,⟨Z1536,(R (R Z5775 u100 100) u120 120),Z1536,Z1536⟩,⟨(R (R Z2830 u39 39) u53 53),Z6852,(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4134,(R (R Z7357 u98 98) u111 111),(R (R Z321 u5 5) u8 8)⟩,⟨Z1107,(R Z5084 u120 120),Z1107,Z1107⟩,⟨(R (R Z1786 u33 33) u39 39),(R Z6097 u128 128),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u121 Z2979 121),(R (R Z6941 u80 80) u111 111),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4328,(R (R Z7460 u80 80) u128 128),(R u91 Z546 91)⟩,⟨Z1219,(R Z5269 u100 100),Z1219,Z1219⟩,⟨(R u110 (R u101 Z2307 101) 110),(R (R Z6542 u98 98) u108 108),(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,⟨Z3269,(R Z7033 u128 128),Z3269,Z3269⟩⟩,⟨⟨Z726,Z4544,(R (R Z7596 u98 98) u128 128),Z726⟩,⟨(R u27 Z1402 27),(R Z5454 u100 100),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2647,(R Z6769 u98 98),Z2647,Z2647⟩,⟨Z3510,Z7114,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3830,(R Z7255 u98 98),(R u65 Z63 65)⟩,⟨Z1011,(R Z4962 u120 120),(R (R Z7781 u108 108) u128 128),Z1011⟩,⟨Z1552,(R Z5828 u120 120),Z1552,Z1552⟩,⟨Z2868,(R Z6883 u128 128),Z2868,Z2868⟩⟩,⟨⟨(R u104 (R u72 Z398 72) 104),Z4182,(R (R Z7391 u111 111) u128 128),(R u104 (R u72 Z398 72) 104)⟩,⟨Z1130,Z5115,Z1130,Z1130⟩,⟨Z1834,Z6162,Z1834,Z1834⟩,⟨Z3076,Z6960,Z3076,Z3076⟩⟩,⟨⟨Z593,(R Z4382 u100 100),Z7498,Z593⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5315,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R (R Z2406 u39 39) u45 45) u48 48),Z6714,(R (R (R Z2406 u39 39) u45 45) u48 48),(R (R (R Z2406 u39 39) u45 45) u48 48)⟩,⟨Z3339,Z7051,Z3339,Z3339⟩⟩,⟨⟨Z789,Z4598,(R Z7642 u128 128),Z789⟩,⟨Z1461,Z5486,Z1461,Z1461⟩,⟨Z2663,(R Z6789 u80 80),Z2663,Z2663⟩,⟨Z3566,(R Z7135 u98 98),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3876,(R Z7296 u80 80),(R u65 Z117 65)⟩,⟨Z1039,Z5010,Z1039,Z1039⟩,⟨(R u91 Z1592 91),(R Z5972 u80 80),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u57 Z2929 57),(R Z6902 u80 80),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z471,Z4234,(R (R Z7418 u80 80) u111 111),Z471⟩,⟨Z1148,(R Z5187 u120 120),Z1148,Z1148⟩,⟨(R u121 Z2106 121),(R (R Z6312 u80 80) u98 98),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z3143 121),(R Z6981 u128 128),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z654,Z4436,(R Z7528 u98 98),Z654⟩,⟨Z1351,Z5370,Z1351,Z1351⟩,⟨Z2563,Z6732,Z2563,Z2563⟩,⟨Z3385,(R Z7073 u80 80),Z3385,Z3385⟩⟩,⟨⟨Z883,Z4690,(R Z7679 u111 111),Z883⟩,⟨Z1501,(R Z5577 u120 120),Z1501,Z1501⟩,⟨(R u101 Z2729 101),Z6809,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3603,(R Z7171 u128 128),Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3715,(R (R Z7201 u80 80) u128 128),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z924,Z4908,(R (R Z7717 u108 108) u128 128),Z924⟩,⟨Z1524,(R Z5743 u120 120),Z1524,Z1524⟩,⟨Z2797,Z6836,Z2797,Z2797⟩⟩,⟨⟨(R Z191 u100 100),(R Z4108 u120 120),Z7339,(R Z191 u100 100)⟩,⟨Z1095,(R Z5063 u100 100),Z1095,Z1095⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z6062 u98 98),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u57 Z2950 57),(R Z6927 u111 111),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z506,Z4296,(R (R Z7444 u80 80) u98 98),Z506⟩,⟨Z1199,(R Z5225 u100 100),Z1199,Z1199⟩,⟨Z2227,Z6458,Z2227,Z2227⟩,⟨(R Z3206 u128 128),Z7007,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z702,Z4512,(R Z7577 u128 128),Z702⟩,⟨(R u91 Z1390 91),Z5429,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2621,Z6755,Z2621,Z2621⟩,⟨Z3470,(R Z7097 u98 98),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3784,Z7236,(R u65 Z34 65)⟩,⟨(R u91 Z973 91),Z4941,(R (R Z7760 u98 98) u111 111),(R u91 Z973 91)⟩,⟨Z1540,(R Z5780 u100 100),Z1540,Z1540⟩,⟨Z2847,(R (R Z6864 u108 108) u111 111),Z2847,Z2847⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z4148,(R (R Z7361 u98 98) u128 128),(R (R Z326 u5 5) u39 39)⟩,⟨Z1111,Z5090,Z1111,Z1111⟩,⟨(R (R Z1812 u100 100) u103 103),Z6104,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z6945 u80 80) u128 128),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u91 Z555 91),Z4346,(R (R Z7472 u80 80) u108 108),(R u91 Z555 91)⟩,⟨(R Z1226 u8 8),(R Z5274 u100 100),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u101 Z2322 101),(R Z6556 u98 98),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3277,Z7037,Z3277,Z3277⟩⟩,⟨⟨Z735,Z4552,(R Z7615 u108 108),Z735⟩,⟨(R u91 Z1422 91),Z5462,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2651,Z6775,Z2651,Z2651⟩,⟨Z3519,(R Z7118 u98 98),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,(R (R Z7273 u108 108) u111 111),(R u65 Z69 65)⟩,⟨Z1018,Z4968,(R Z7795 u128 128),Z1018⟩,⟨(R u27 Z1560 27),Z5854,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2877,Z6887,Z2877,Z2877⟩⟩,⟨⟨(R u1 Z411 1),Z4190,(R Z7397 u128 128),(R u1 Z411 1)⟩,⟨Z1134,(R Z5128 u100 100),Z1134,Z1134⟩,⟨(R u101 Z1901 101),(R Z6194 u98 98),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R Z3101 u108 108) u128 128),(R Z6966 u111 111),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4400,(R Z7505 u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5321,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u121 Z2516 121),Z6718,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3353,Z7056,Z3353,Z3353⟩⟩,⟨⟨(R (R Z801 u8 8) u48 48),Z4616,(R Z7648 u98 98),(R (R Z801 u8 8) u48 48)⟩,⟨Z1476,Z5501,Z1476,Z1476⟩,⟨Z2667,Z6793,Z2667,Z2667⟩,⟨Z3572,Z7143,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3882,(R Z7303 u80 80),(R u65 Z127 65)⟩,⟨Z1044,(R (R Z5017 u100 100) u120 120),Z1044,Z1044⟩,⟨Z1603,(R Z6012 u111 111),Z1603,Z1603⟩,⟨(R u121 Z2933 121),Z6906,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z480,Z4244,(R (R Z7422 u80 80) u128 128),Z480⟩,⟨Z1160,Z5191,Z1160,Z1160⟩,⟨Z2132,(R (R Z6346 u80 80) u128 128),Z2132,Z2132⟩,⟨Z3155,(R Z6987 u111 111),Z3155,Z3155⟩⟩,⟨⟨Z668,Z4460,(R Z7548 u108 108),Z668⟩,⟨Z1355,(R (R Z5378 u100 100) u120 120),Z1355,Z1355⟩,⟨Z2571,Z6736,Z2571,Z2571⟩,⟨Z3412,(R Z7079 u80 80),Z3412,Z3412⟩⟩,⟨⟨Z896,Z4704,(R Z7684 u128 128),Z896⟩,⟨Z1505,Z5596,Z1505,Z1505⟩,⟨(R u101 Z2738 101),Z6816,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3616,Z7177,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3727,(R Z7208 u108 108),(R u65 Z22 65)⟩,⟨Z932,Z4921,(R (R Z7734 u98 98) u108 108),Z932⟩,⟨Z1528,Z5750,Z1528,Z1528⟩,⟨(R Z2804 u102 102),(R (R Z6841 u98 98) u108 108),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u101 (R u65 Z239 65) 101),Z4116,Z7344,(R u101 (R u65 Z239 65) 101)⟩,⟨Z1099,Z5070,Z1099,Z1099⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6073 u108 108),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u57 Z2955 57),(R Z6931 u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z510,Z4312,(R (R Z7450 u80 80) u98 98),Z510⟩,⟨Z1203,Z5234,Z1203,Z1203⟩,⟨Z2237,Z6482,Z2237,Z2237⟩,⟨Z3252,(R Z7019 u108 108),Z3252,Z3252⟩⟩,⟨⟨(R u110 Z706 110),Z4520,Z7585,(R u110 Z706 110)⟩,⟨Z1394,Z5441,Z1394,Z1394⟩,⟨Z2630,Z6761,Z2630,Z2630⟩,⟨Z3475,Z7104,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3811,(R Z7243 u111 111),(R u1 Z39 1)⟩,⟨(R u91 Z982 91),Z4947,(R Z7764 u98 98),(R u91 Z982 91)⟩,⟨Z1544,(R (R Z5785 u100 100) u120 120),Z1544,Z1544⟩,⟨(R (R Z2856 u103 103) u120 120),(R (R Z6868 u108 108) u128 128),(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z380 72),Z4156,(R (R Z7378 u108 108) u111 111),(R u72 Z380 72)⟩,⟨Z1115,Z5094,Z1115,Z1115⟩,⟨Z1820,Z6116,Z1820,Z1820⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6949 u98 98),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z565,(R Z4356 u120 120),(R (R Z7481 u80 80) u111 111),Z565⟩,⟨(R u72 Z1230 72),(R Z5299 u120 120),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u110 Z2365 110),(R (R Z6566 u98 98) u128 128),(R u110 Z2365 110),(R u110 Z2365 110)⟩,⟨(R Z3289 u48 48),Z7041,(R Z3289 u48 48),(R Z3289 u48 48)⟩⟩,⟨⟨(R Z771 u80 80),(R Z4568 u100 100),Z7627,(R Z771 u80 80)⟩,⟨(R u91 Z1426 91),(R Z5471 u100 100),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2655,(R Z6779 u80 80),Z2655,Z2655⟩,⟨Z3545,Z7125,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3861,(R (R Z7277 u108 108) u128 128),(R u1 Z90 1)⟩,⟨Z1028,Z4980,(R Z7830 u108 108),Z1028⟩,⟨(R u27 Z1570 27),(R Z5865 u120 120),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u57 Z2916 57),(R Z6891 u98 98),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z437 65),Z4206,(R (R Z7404 u80 80) u108 108),(R u65 Z437 65)⟩,⟨Z1139,Z5145,Z1139,Z1139⟩,⟨(R u38 (R u37 Z1911 37) 38),Z6250,(R u38 (R u37 Z1911 37) 38),(R u38 (R u37 Z1911 37) 38)⟩,⟨(R u57 Z3106 57),Z6971,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z621,Z4410,(R Z7512 u98 98),Z621⟩,⟨Z1329,Z5326,Z1329,Z1329⟩,⟨(R u121 Z2532 121),Z6722,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3372,Z7065,Z3372,Z3372⟩⟩,⟨⟨(R u1 Z836 1),Z4644,(R Z7653 u108 108),(R u1 Z836 1)⟩,⟨Z1483,Z5506,Z1483,Z1483⟩,⟨Z2677,(R Z6799 u108 108),Z2677,Z2677⟩,⟨Z3578,(R Z7155 u108 108),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z141,Z4050,(R Z7310 u98 98),Z141⟩,⟨(R (R Z1067 u5 5) u53 53),(R Z5025 u120 120),(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨Z1621,Z6030,Z1621,Z1621⟩,⟨(R u121 Z2938 121),(R Z6912 u111 111),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z484,Z4252,(R (R Z7427 u80 80) u108 108),Z484⟩,⟨Z1176,Z5196,Z1176,Z1176⟩,⟨(R u110 Z2162 110),(R Z6362 u98 98),(R u110 Z2162 110),(R u110 Z2162 110)⟩,⟨Z3180,(R Z6991 u128 128),Z3180,Z3180⟩⟩,⟨⟨Z672,Z4472,(R Z7557 u111 111),Z672⟩,⟨(R u27 Z1377 27),(R Z5404 u120 120),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2582,(R Z6743 u111 111),Z2582,Z2582⟩,⟨Z3418,Z7083,Z3418,Z3418⟩⟩,⟨⟨Z905,(R Z4716 u120 120),(R Z7688 u98 98),Z905⟩,⟨Z1509,(R Z5615 u100 100),Z1509,Z1509⟩,⟨(R u101 Z2746 101),Z6820,(R u101 Z2746 101),(R u101 Z2746 101)⟩,⟨Z3632,Z7184,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3753,(R Z7217 u98 98),(R u65 Z26 65)⟩,⟨Z936,Z4926,(R Z7739 u98 98),Z936⟩,⟨Z1532,(R Z5760 u100 100),Z1532,Z1532⟩,⟨Z2813,(R Z6846 u98 98),Z2813,Z2813⟩⟩,⟨⟨(R u72 Z285 72),Z4126,Z7350,(R u72 Z285 72)⟩,⟨Z1103,Z5074,Z1103,Z1103⟩,⟨Z1726,(R Z6082 u111 111),Z1726,Z1726⟩,⟨(R u121 Z2975 121),(R Z6935 u80 80),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4320,(R (R Z7456 u80 80) u111 111),(R u27 Z522 27)⟩,⟨Z1210,Z5265,Z1210,Z1210⟩,⟨(R Z2244 u48 48),(R Z6505 u108 108),(R Z2244 u48 48),(R Z2244 u48 48)⟩,⟨(R (R Z3262 u111 111) u128 128),(R Z7028 u111 111),(R (R Z3262 u111 111) u128 128),(R (R Z3262 u111 111) u128 128)⟩⟩,⟨⟨(R u110 Z716 110),Z4536,(R (R Z7592 u98 98) u111 111),(R u110 Z716 110)⟩,⟨(R u27 Z1398 27),(R Z5450 u120 120),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2642,Z6765,Z2642,Z2642⟩,⟨Z3493,(R Z7108 u98 98),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3823,(R (R Z7250 u98 98) u108 108),(R u1 Z43 1)⟩,⟨Z1002,Z4952,(R (R Z7768 u98 98) u128 128),Z1002⟩,⟨Z1548,(R Z5811 u120 120),Z1548,Z1548⟩,⟨Z2861,Z6878,Z2861,Z2861⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),(R Z4174 u120 120),(R (R Z7382 u108 108) u128 128),(R u104 (R u72 Z386 72) 104)⟩,⟨Z1126,Z5101,Z1126,Z1126⟩,⟨Z1827,Z6128,Z1827,Z1827⟩,⟨Z3052,Z6955,Z3052,Z3052⟩⟩,⟨⟨Z583,Z4364,(R (R Z7487 u80 80) u128 128),Z583⟩,⟨Z1238,(R Z5309 u120 120),Z1238,Z1238⟩,⟨(R u110 Z2374 110),(R (R Z6650 u108 108) u128 128),(R u110 Z2374 110),(R u110 Z2374 110)⟩,⟨Z3321,(R Z7046 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R Z4580 u100 100),(R Z7633 u98 98),(R (R Z775 u80 80) u111 111)⟩,⟨(R u91 Z1430 91),Z5479,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2659,(R (R Z6783 u80 80) u98 98),Z2659,Z2659⟩,⟨Z3550,(R (R Z7130 u98 98) u108 108),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3868,(R Z7292 u128 128),(R u1 Z100 1)⟩,⟨Z1035,Z5003,(R (R Z7848 u111 111) u128 128),Z1035⟩,⟨(R u91 Z1585 91),Z5872,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u57 Z2923 57),Z6897,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z455,Z4218,(R (R Z7410 u80 80) u128 128),Z455⟩,⟨Z1144,(R Z5154 u100 100),Z1144,Z1144⟩,⟨(R u121 Z2093 121),(R Z6274 u111 111),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z3136 121),(R Z6977 u111 111),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z4424,(R Z7522 u98 98),(R (R Z642 u5 5) u45 45)⟩,⟨Z1344,(R Z5363 u100 100),Z1344,Z1344⟩,⟨Z2553,Z6728,Z2553,Z2553⟩,⟨Z3378,(R Z7069 u80 80),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z868 65),Z4682,(R Z7670 u108 108),(R u65 Z868 65)⟩,⟨Z1496,(R Z5545 u100 100),Z1496,Z1496⟩,⟨(R Z2695 u120 120),(R Z6805 u128 128),(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3593,(R (R Z7166 u111 111) u128 128),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4074,(R Z7322 u98 98),(R Z163 u8 8)⟩,⟨Z1077,(R Z5053 u120 120),Z1077,Z1077⟩,⟨Z1628,Z6040,Z1628,Z1628⟩,⟨(R u121 Z2942 121),(R Z6916 u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z489,Z4260,(R Z7432 u80 80),Z489⟩,⟨Z1188,(R Z5204 u120 120),Z1188,Z1188⟩,⟨Z2194,(R Z6410 u98 98),Z2194,Z2194⟩,⟨(R Z3184 u46 46),(R Z6997 u98 98),(R Z3184 u46 46),(R Z3184 u46 46)⟩⟩,⟨⟨Z677,Z4490,(R Z7566 u128 128),Z677⟩,⟨(R u91 Z1381 91),(R Z5412 u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2590 u98 98),(R Z6747 u128 128),(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3441,(R Z7088 u108 108),Z3441,Z3441⟩⟩,⟨⟨Z910,Z4724,(R Z7694 u98 98),Z910⟩,⟨Z1513,(R Z5670 u100 100),Z1513,Z1513⟩,⟨Z2766,Z6826,Z2766,Z2766⟩,⟨Z3642,(R Z7190 u80 80),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3651,(R Z7198 u80 80),(R u1 Z9 1)⟩,⟨Z921,Z4904,(R Z7714 u108 108),Z921⟩,⟨Z1519,(R Z5721 u120 120),Z1519,Z1519⟩,⟨Z2784,(R Z6832 u108 108),Z2784,Z2784⟩⟩,⟨⟨(R u72 Z172 72),Z4088,(R Z7333 u98 98),(R u72 Z172 72)⟩,⟨Z1092,Z5060,Z1092,Z1092⟩,⟨(R Z1653 u80 80),Z6054,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u57 Z2947 57),(R Z6922 u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z501,Z4280,(R Z7440 u80 80),Z501⟩,⟨Z1196,(R Z5218 u120 120),Z1196,Z1196⟩,⟨(R (R Z2221 u108 108) u111 111),Z6450,(R (R Z2221 u108 108) u111 111),(R (R Z2221 u108 108) u111 111)⟩,⟨Z3202,(R Z7004 u111 111),Z3202,Z3202⟩⟩,⟨⟨Z688,Z4504,(R Z7573 u111 111),Z688⟩,⟨(R u91 Z1387 91),(R Z5421 u100 100),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2600,Z6752,Z2600,Z2600⟩,⟨Z3449,(R Z7094 u128 128),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3775,(R Z7228 u98 98),(R u65 Z31 65)⟩,⟨(R u91 Z967 91),Z4935,(R (R Z7752 u98 98) u108 108),(R u91 Z967 91)⟩,⟨Z1537,(R Z5776 u100 100),Z1537,Z1537⟩,⟨(R Z2831 u39 39),Z6853,(R Z2831 u39 39),(R Z2831 u39 39)⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z4140,(R Z7358 u98 98),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1108,Z5085,Z1108,Z1108⟩,⟨(R (R Z1787 u33 33) u39 39),(R Z6098 u128 128),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u121 Z2980 121),(R Z6942 u80 80),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4332 u100 100),(R (R (R Z7469 u80 80) u108 108) u111 111),(R u91 Z548 91)⟩,⟨(R Z1222 u8 8),(R Z5271 u100 100),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u110 (R u101 Z2310 101) 110),(R (R Z6544 u98 98) u108 108),(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,⟨Z3271,Z7034,Z3271,Z3271⟩⟩,⟨⟨Z728,Z4546,Z7602,Z728⟩,⟨(R u27 Z1403 27),Z5456,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2648,Z6770,Z2648,Z2648⟩,⟨Z3512,Z7115,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3832,(R (R Z7256 u98 98) u128 128),(R u65 Z64 65)⟩,⟨Z1012,Z4963,(R (R Z7790 u111 111) u128 128),Z1012⟩,⟨(R u27 Z1554 27),(R Z5832 u120 120),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2870,Z6884,Z2870,Z2870⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z4184,Z7392,(R (R u72 Z400 72) u80 80)⟩,⟨Z1131,Z5116,Z1131,Z1131⟩,⟨Z1838,(R Z6174 u80 80),Z1838,Z1838⟩,⟨Z3093,(R Z6961 u98 98),Z3093,Z3093⟩⟩,⟨⟨Z605,(R Z4384 u100 100),(R Z7500 u128 128),Z605⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5316,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R Z2407 u39 39) u48 48),Z6715,(R (R Z2407 u39 39) u48 48),(R (R Z2407 u39 39) u48 48)⟩,⟨Z3341,(R Z7053 u80 80),Z3341,Z3341⟩⟩,⟨⟨(R Z798 u8 8),Z4600,(R Z7643 u98 98),(R Z798 u8 8)⟩,⟨Z1469,Z5494,Z1469,Z1469⟩,⟨Z2664,(R Z6790 u80 80),Z2664,Z2664⟩,⟨Z3568,(R (R Z7136 u98 98) u128 128),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3879,(R (R Z7297 u80 80) u98 98),(R u65 Z118 65)⟩,⟨Z1040,Z5011,Z1040,Z1040⟩,⟨(R u91 Z1596 91),Z5982,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 Z2930 121),Z6903,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z472,(R Z4238 u120 120),(R Z7419 u80 80),Z472⟩,⟨Z1151,(R Z5188 u120 120),Z1151,Z1151⟩,⟨Z2112,(R (R Z6322 u80 80) u108 108),Z2112,Z2112⟩,⟨(R u121 Z3144 121),(R Z6982 u98 98),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z660,Z4446,(R Z7529 u98 98),Z660⟩,⟨Z1352,(R Z5374 u100 100),Z1352,Z1352⟩,⟨Z2564,(R Z6733 u80 80),Z2564,Z2564⟩,⟨Z3386,(R (R Z7075 u80 80) u108 108),Z3386,Z3386⟩⟩,⟨⟨Z885,Z4692,(R Z7680 u111 111),Z885⟩,⟨Z1502,(R Z5583 u120 120),Z1502,Z1502⟩,⟨(R u101 Z2732 101),(R Z6811 u108 108),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3613,(R Z7172 u128 128),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3716,Z7202,(R u65 Z19 65)⟩,⟨Z927,Z4910,(R Z7724 u111 111),Z927⟩,⟨Z1525,(R Z5747 u120 120),Z1525,Z1525⟩,⟨(R (R Z2800 u102 102) u120 120),Z6837,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4110,Z7340,(R u101 (R u65 Z227 65) 101)⟩,⟨Z1096,Z5064,Z1096,Z1096⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z6064 u98 98),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u57 Z2951 57),Z6928,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z507,(R Z4300 u120 120),(R (R (R Z7446 u80 80) u98 98) u108 108),Z507⟩,⟨Z1200,Z5227,Z1200,Z1200⟩,⟨Z2231,(R Z6466 u108 108),Z2231,Z2231⟩,⟨Z3211,(R Z7008 u128 128),Z3211,Z3211⟩⟩,⟨⟨Z703,(R Z4514 u100 100),(R Z7578 u98 98),Z703⟩,⟨(R u91 Z1391 91),Z5431,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2623,(R Z6757 u108 108),Z2623,Z2623⟩,⟨Z3471,(R Z7100 u108 108),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3786,(R Z7237 u128 128),(R u1 Z36 1)⟩,⟨(R u91 Z977 91),(R Z4942 u100 100),(R (R Z7761 u98 98) u111 111),(R u91 Z977 91)⟩,⟨Z1541,(R Z5782 u100 100),Z1541,Z1541⟩,⟨Z2850,(R Z6865 u108 108),Z2850,Z2850⟩⟩,⟨⟨(R u72 Z331 72),(R Z4150 u100 100),(R Z7365 u111 111),(R u72 Z331 72)⟩,⟨Z1112,Z5091,Z1112,Z1112⟩,⟨(R (R Z1813 u100 100) u103 103),Z6106,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6946,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4348,(R (R (R Z7473 u80 80) u108 108) u128 128),(R u91 Z557 91)⟩,⟨(R Z1227 u8 8),(R Z5276 u100 100),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u112 (R u110 Z2356 110) 112),(R Z6558 u98 98),(R u112 (R u110 Z2356 110) 112),(R u112 (R u110 Z2356 110) 112)⟩,⟨Z3279,(R Z7038 u80 80),Z3279,Z3279⟩⟩,⟨⟨Z739,(R Z4556 u100 100),(R Z7616 u108 108),Z739⟩,⟨(R u91 Z1423 91),Z5463,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2652,Z6776,Z2652,Z2652⟩,⟨Z3521,(R Z7121 u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3858,(R Z7274 u108 108),(R Z87 u98 98)⟩,⟨Z1019,(R Z4969 u100 100),(R (R Z7824 u108 108) u111 111),Z1019⟩,⟨(R u27 Z1564 27),(R Z5857 u120 120),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2881,Z6888,Z2881,Z2881⟩⟩,⟨⟨(R u1 Z417 1),Z4194,(R Z7399 u80 80),(R u1 Z417 1)⟩,⟨Z1136,(R Z5138 u100 100),Z1136,Z1136⟩,⟨(R u101 Z1902 101),(R Z6196 u98 98),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z3102 u108 108),Z6967,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4404,(R Z7507 u111 111),(R (R Z616 u80 80) u108 108)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5323 u120 120),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u121 Z2523 121),Z6719,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3355,Z7057,Z3355,Z3355⟩⟩,⟨⟨(R (R Z802 u8 8) u48 48),Z4620,(R Z7649 u98 98),(R (R Z802 u8 8) u48 48)⟩,⟨Z1477,(R Z5503 u120 120),Z1477,Z1477⟩,⟨Z2670,Z6794,Z2670,Z2670⟩,⟨Z3574,(R Z7144 u128 128),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3883,(R Z7304 u80 80),(R u65 Z129 65)⟩,⟨(R Z1063 u5 5),(R Z5018 u100 100),(R Z1063 u5 5),(R Z1063 u5 5)⟩,⟨Z1606,Z6016,Z1606,Z1606⟩,⟨(R u121 Z2934 121),(R Z6907 u98 98),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z481,Z4246,(R Z7423 u80 80),Z481⟩,⟨Z1162,Z5192,Z1162,Z1162⟩,⟨(R Z2138 u46 46),(R (R Z6348 u80 80) u128 128),(R Z2138 u46 46),(R Z2138 u46 46)⟩,⟨Z3158,Z6988,Z3158,Z3158⟩⟩,⟨⟨Z669,Z4464,(R Z7549 u108 108),Z669⟩,⟨Z1356,(R Z5379 u100 100),Z1356,Z1356⟩,⟨Z2574,Z6737,Z2574,Z2574⟩,⟨Z3413,(R Z7080 u80 80),Z3413,Z3413⟩⟩,⟨⟨Z898,(R Z4710 u120 120),Z7685,Z898⟩,⟨Z1506,Z5599,Z1506,Z1506⟩,⟨(R u101 Z2740 101),(R Z6817 u128 128),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3617,(R Z7178 u98 98),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3729,Z7213,(R u65 Z23 65)⟩,⟨Z933,Z4922,(R (R Z7736 u98 98) u111 111),Z933⟩,⟨Z1529,Z5751,Z1529,Z1529⟩,⟨(R (R Z2805 u102 102) u120 120),(R (R Z6843 u98 98) u111 111),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨Z247,Z4120,(R Z7346 u108 108),Z247⟩,⟨Z1100,Z5071,Z1100,Z1100⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6074 u108 108),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u57 Z2956 57),(R Z6932 u80 80),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z511,Z4314,(R (R Z7451 u80 80) u98 98),Z511⟩,⟨Z1205,Z5247,Z1205,Z1205⟩,⟨Z2238,Z6486,Z2238,Z2238⟩,⟨(R (R Z3258 u111 111) u128 128),(R Z7020 u108 108),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨(R u110 Z707 110),Z4524,(R Z7587 u128 128),(R u110 Z707 110)⟩,⟨(R u27 Z1395 27),Z5443,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2632,Z6762,Z2632,Z2632⟩,⟨Z3488,Z7105,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3818,Z7246,(R u1 Z40 1)⟩,⟨Z985,(R Z4948 u120 120),(R (R Z7765 u98 98) u128 128),Z985⟩,⟨Z1545,(R Z5786 u100 100),Z1545,Z1545⟩,⟨(R (R Z2857 u103 103) u120 120),(R Z6874 u111 111),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z382 72),Z4158,(R Z7379 u108 108),(R u72 Z382 72)⟩,⟨Z1122,(R Z5098 u120 120),Z1122,Z1122⟩,⟨Z1821,Z6118,Z1821,Z1821⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6950,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z576,Z4358,(R Z7483 u80 80),Z576⟩,⟨Z1232,Z5305,Z1232,Z1232⟩,⟨(R u112 (R u110 Z2367 110) 112),(R (R Z6568 u98 98) u128 128),(R u112 (R u110 Z2367 110) 112),(R u112 (R u110 Z2367 110) 112)⟩,⟨Z3317,Z7042,Z3317,Z3317⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R (R Z4574 u100 100) u120 120),Z7628,(R (R Z772 u80 80) u111 111)⟩,⟨(R u91 Z1427 91),(R Z5472 u100 100),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2656,(R Z6780 u80 80),Z2656,Z2656⟩,⟨Z3546,Z7126,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3862,(R Z7284 u111 111),(R u1 Z91 1)⟩,⟨Z1029,(R Z4981 u100 100),(R (R Z7831 u108 108) u128 128),Z1029⟩,⟨(R u27 Z1571 27),(R Z5869 u120 120),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u57 Z2918 57),Z6892,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z441 65),Z4210,(R (R Z7406 u80 80) u111 111),(R u65 Z441 65)⟩,⟨Z1140,Z5146,Z1140,Z1140⟩,⟨(R u38 (R u37 Z1912 37) 38),(R Z6254 u98 98),(R u38 (R u37 Z1912 37) 38),(R u38 (R u37 Z1912 37) 38)⟩,⟨(R u57 Z3112 57),(R Z6972 u98 98),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z630,Z4412,(R Z7515 u108 108),Z630⟩,⟨Z1330,(R Z5330 u100 100),Z1330,Z1330⟩,⟨Z2537,(R Z6724 u108 108),Z2537,Z2537⟩,⟨Z3373,Z7066,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z859 65),Z4674,(R Z7659 u128 128),(R u65 Z859 65)⟩,⟨Z1487,Z5507,Z1487,Z1487⟩,⟨Z2682,(R Z6801 u111 111),Z2682,Z2682⟩,⟨Z3579,(R Z7156 u108 108),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z149,Z4052,(R Z7313 u108 108),Z149⟩,⟨(R (R Z1068 u5 5) u53 53),(R Z5032 u120 120),(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,⟨Z1622,Z6032,Z1622,Z1622⟩,⟨(R u121 Z2939 121),Z6913,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z485,Z4254,(R (R Z7429 u80 80) u111 111),Z485⟩,⟨Z1178,Z5197,Z1178,Z1178⟩,⟨(R (R Z2167 u98 98) u108 108),(R Z6364 u98 98),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R Z3181 u46 46),(R Z6992 u98 98),(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩,⟨⟨Z673,(R Z4474 u100 100),(R Z7558 u111 111),Z673⟩,⟨(R u91 Z1378 91),Z5405,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2585,Z6744,Z2585,Z2585⟩,⟨Z3432,Z7084,Z3432,Z3432⟩⟩,⟨⟨Z906,(R Z4718 u120 120),(R (R Z7690 u98 98) u108 108),Z906⟩,⟨Z1510,(R Z5616 u100 100),Z1510,Z1510⟩,⟨Z2748,(R Z6822 u108 108),Z2748,Z2748⟩,⟨Z3633,Z7186,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3754,(R Z7220 u108 108),(R u65 Z27 65)⟩,⟨(R u27 Z941 27),(R Z4927 u100 100),(R (R Z7740 u98 98) u128 128),(R u27 Z941 27)⟩,⟨Z1533,(R (R Z5764 u100 100) u120 120),Z1533,Z1533⟩,⟨Z2815,(R (R Z6847 u98 98) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R u72 Z287 72),Z4128,(R Z7352 u128 128),(R u72 Z287 72)⟩,⟨Z1104,Z5077,Z1104,Z1104⟩,⟨(R Z1736 u33 33),(R Z6084 u111 111),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u121 Z2976 121),(R (R Z6936 u80 80) u98 98),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4322,(R Z7457 u80 80),(R u27 Z531 27)⟩,⟨Z1212,Z5266,Z1212,Z1212⟩,⟨(R Z2245 u48 48),(R Z6507 u108 108),(R Z2245 u48 48),(R Z2245 u48 48)⟩,⟨Z3265,(R Z7029 u111 111),Z3265,Z3265⟩⟩,⟨⟨(R u110 Z717 110),(R Z4538 u120 120),(R Z7593 u98 98),(R u110 Z717 110)⟩,⟨(R u27 Z1399 27),Z5451,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2644,Z6766,Z2644,Z2644⟩,⟨Z3495,Z7109,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3824,(R (R Z7252 u98 98) u111 111),(R u1 Z44 1)⟩,⟨Z1005,Z4954,(R (R Z7777 u108 108) u111 111),Z1005⟩,⟨Z1549,(R Z5812 u120 120),Z1549,Z1549⟩,⟨Z2863,Z6879,Z2863,Z2863⟩⟩,⟨⟨(R u104 (R u72 Z389 72) 104),(R Z4176 u120 120),(R Z7388 u111 111),(R u104 (R u72 Z389 72) 104)⟩,⟨Z1127,Z5102,Z1127,Z1127⟩,⟨Z1828,(R Z6130 u98 98),Z1828,Z1828⟩,⟨Z3069,Z6956,Z3069,Z3069⟩⟩,⟨⟨Z588,Z4368,Z7489,Z588⟩,⟨(R u72 Z1239 72),Z5312,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u110 (R Z2380 u102 102) 110),(R (R Z6652 u108 108) u128 128),(R u110 (R Z2380 u102 102) 110),(R u110 (R Z2380 u102 102) 110)⟩,⟨Z3326,(R Z7048 u111 111),Z3326,Z3326⟩⟩,⟨⟨Z778,(R Z4582 u100 100),(R Z7636 u108 108),Z778⟩,⟨Z1447,Z5480,Z1447,Z1447⟩,⟨Z2660,(R Z6784 u80 80),Z2660,Z2660⟩,⟨Z3551,(R (R Z7132 u98 98) u111 111),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3873,(R Z7293 u80 80),(R u1 Z101 1)⟩,⟨Z1036,Z5004,(R Z7852 u128 128),Z1036⟩,⟨(R u91 Z1586 91),Z5954,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u57 Z2924 57),Z6898,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z459,Z4220,(R Z7411 u80 80),Z459⟩,⟨Z1145,(R Z5155 u100 100),Z1145,Z1145⟩,⟨(R u121 Z2096 121),Z6288,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z3137 121),Z6978,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z4428,(R (R Z7524 u98 98) u108 108),(R (R Z643 u5 5) u45 45)⟩,⟨Z1345,Z5364,Z1345,Z1345⟩,⟨Z2554,Z6729,Z2554,Z2554⟩,⟨Z3380,(R Z7070 u80 80),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z872 65),Z4684,(R Z7671 u108 108),(R u65 Z872 65)⟩,⟨Z1498,(R (R Z5547 u100 100) u120 120),Z1498,Z1498⟩,⟨(R (R Z2696 u100 100) u120 120),Z6806,(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩,⟨Z3596,Z7167,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4076,Z7323,(R Z164 u8 8)⟩,⟨Z1081,Z5056,Z1081,Z1081⟩,⟨Z1629,(R Z6042 u80 80),Z1629,Z1629⟩,⟨(R u121 Z2943 121),(R Z6917 u80 80),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z497,Z4266,(R (R Z7433 u80 80) u128 128),Z497⟩,⟨Z1189,Z5208,Z1189,Z1189⟩,⟨Z2211,(R Z6412 u98 98),Z2211,Z2211⟩,⟨(R u110 Z3192 110),(R Z6998 u98 98),(R u110 Z3192 110),(R u110 Z3192 110)⟩⟩,⟨⟨Z679,Z4496,Z7567,Z679⟩,⟨(R u91 Z1382 91),(R Z5413 u120 120),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2591 u98 98),Z6748,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3443,(R Z7090 u111 111),Z3443,Z3443⟩⟩,⟨⟨Z911,Z4726,(R Z7695 u98 98),Z911⟩,⟨Z1514,(R Z5671 u100 100),Z1514,Z1514⟩,⟨Z2768,Z6827,Z2768,Z2768⟩,⟨Z3644,(R (R Z7192 u80 80) u98 98),Z3644,Z3644⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36407 ok36407)
