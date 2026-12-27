import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s22856 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3187075) (lf 57349) (lf 57349)) (node (lf 88255274414894044227608580) (lf 9372062992111659581512) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 96716463925156082222497824) (lf 666609713483513868) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 141303419314353) (lf 655402) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1433759) (lf 8412471988117571960860) (lf 1433759) (lf 1433759)) (node (lf 33538124898341) (lf 9395658764) (lf 33538124898341) (lf 33538124898341)) (node (lf 117661972979858) (lf 720657308937617428) (lf 117661972979858) (lf 117661972979858)) (node (lf 70926889492541) (lf 15570108496) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 2214797333) (lf 7084387486198430908456) (lf 2214797333) (lf 2214797333)) (node (lf 434227) (lf 846775148047990832) (lf 434227) (lf 434227)) (node (lf 138553297895580) (lf 84669777657882) (lf 138553297895580) (lf 138553297895580)) (lf 9482770506747171569856)) (node (node (lf 121508719730843) (lf 9372026947921477763116) (lf 121508719730843) (lf 121508719730843)) (node (lf 1126004373065261234) (lf 8707529810309797806088) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 108807751488355205487820872) (lf 87968312852512) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3506491))) (node (node (node (lf 89070240841860) (lf 1134999473396146216) (lf 89070240841860) (lf 89070240841860)) (node (lf 3154452519) (lf 9150621011627589025888) (lf 3154452519) (lf 3154452519)) (node (lf 9445602264933595545776) (lf 6493992581253686394892) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 2056419) (lf 96762392526896) (lf 2056419) (lf 2056419))) (node (node (lf 1812111379) (lf 7822284264148849655836) (lf 1812111379) (lf 1812111379)) (node (lf 103915728511141) (lf 16577101844) (lf 103915728511141) (lf 103915728511141)) (node (lf 16510542034) (lf 81371242774548) (lf 16510542034) (lf 16510542034)) (node (lf 139104664395965) (lf 15570157672) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 828750302635278472) (lf 7896161319033439420456) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 6936804533563976614036) (lf 120952453726259) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 17181712544) (lf 1062934181703106586) (lf 17181712544) (lf 17181712544)) (lf 3244301)) (node (node (lf 34636831121435) (lf 8855337974269622157364) (lf 34636831121435) (lf 34636831121435)) (node (lf 68723839311925) (lf 8117288043145546956808) (lf 68723839311925) (lf 68723839311925)) (node (lf 7449976939) (lf 11006197796) (lf 7449976939) (lf 7449976939)) (lf 3195211))) (node (node (node (lf 1351813) (lf 8264916047727113371672) (lf 1351813) (lf 1351813)) (node (lf 57727112224777) (lf 693629112828510216) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436416071) (lf 8117360102938608271372) (lf 5436416071) (lf 5436416071)) (node (lf 16980549813) (lf 140749300564016) (lf 16980549813) (lf 16980549813))) (node (node (lf 83418980840616371454885892) (lf 9150620974244193681436) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1433647) (lf 806241101060374560) (lf 1433647) (lf 1433647)) (node (lf 8120868889) (lf 9932767252) (lf 8120868889) (lf 8120868889)) (lf 70927023841401)) (node (node (lf 102265051635858) (lf 9298275998224501112872) (lf 102265051635858) (lf 102265051635858)) (node (lf 1564823) (lf 120958292443228) (lf 1564823) (lf 1564823)) (node (lf 15906709733) (lf 738678302637850656) (lf 15906709733) (lf 15906709733)) (lf 3244315)) (node (node (lf 4362346525) (lf 9298167921729048674362) (lf 4362346525) (lf 4362346525)) (node (lf 139101174472877) (lf 990866690986557448) (lf 139101174472877) (lf 139101174472877)) (node (lf 138554573168812) (lf 990882084149575716) (lf 138554573168812) (lf 138554573168812)) (lf 3293533))) (node (node (node (lf 756688309476966532) (lf 8486457120597125791768) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 8560118009301034123428) (lf 1062947927477813256) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 876611) (lf 76973196574732) (lf 876611) (lf 876611)) (node (lf 9445854497302812360888) (lf 120952453726278) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 2080579607) (lf 6641602578033813061672) (lf 2080579607) (lf 2080579607)) (node (lf 4362477609) (lf 16577232932) (lf 4362477609) (lf 4362477609)) (node (lf 68725987057693) (lf 720660607472500762) (lf 68725987057693) (lf 68725987057693)) (lf 70926620958785)) (node (node (lf 33537319477261) (lf 9371810775139363586092) (lf 33537319477261) (lf 33537319477261)) (node (lf 12953526441) (lf 630578719991365640) (lf 12953526441) (lf 12953526441)) (node (lf 135255434215590) (lf 792721500716531744) (lf 135255434215590) (lf 135255434215590)) (lf 3244331)) (node (node (lf 1008911880453079192) (lf 8855473088855513284672) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8523341883) (lf 1062924286098456584) (lf 8523341883) (lf 8523341883)) (node (lf 70926084202545) (lf 96762392346666) (lf 70926084202545) (lf 70926084202545)) (lf 3211631)))) (node (node (node (node (lf 286727) (lf 3416479) (lf 286727) (lf 286727)) (node (lf 99517413531813) (lf 9150548947436481200212) (lf 99517413531813) (lf 99517413531813)) (node (lf 96718788228421268019740704) (lf 8707529812508821061644) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 140753663525040) (lf 14764703786) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 5435924489) (lf 9297915703657241051164) (lf 5435924489) (lf 5435924489)) (node (lf 59927477723179) (lf 1044933529236733964) (lf 59927477723179) (lf 59927477723179)) (node (lf 6241820693) (lf 720657311621971988) (lf 6241820693) (lf 6241820693)) (node (lf 114852675792889672658288700) (lf 1062977062656868432) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 84626873552489231146975240) (lf 8486340035802906968104) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1482931) (lf 12013928496) (lf 1482931) (lf 1482931)) (node (lf 6510321697) (lf 96767358402586) (lf 6510321697) (lf 6510321697)) (lf 3195139)) (node (node (lf 103914654638221) (lf 8486340039101441851438) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738222026805) (lf 693629114103578632) (lf 35738222026805) (lf 35738222026805)) (node (lf 128108608659657) (lf 9445723845626832846880) (lf 128108608659657) (lf 128108608659657)) (lf 3277117))) (node (node (node (lf 1409392645) (lf 1080981565829988363) (lf 1409392645) (lf 1409392645)) (node (lf 11342766215) (lf 9298276029010826690656) (lf 11342766215) (lf 11342766215)) (node (lf 581699) (lf 90169349013516) (lf 581699) (lf 581699)) (node (lf 1859763) (lf 1062946276331012144) (lf 1859763) (lf 1859763))) (node (node (lf 82814444134824463330082835) (lf 8855337961075482624028) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 130304812916909) (lf 806241100657721370) (lf 130304812916909) (lf 130304812916909)) (node (lf 6510272597) (lf 96766955749396) (lf 6510272597) (lf 6510272597)) (lf 9445872513899808129212)) (node (node (lf 50031738724379) (lf 9150548923247225389096) (lf 50031738724379) (lf 50031738724379)) (node (lf 9002857884217955877012) (lf 1466448) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15504007331) (lf 1044919782925271066) (lf 15504007331) (lf 15504007331)) (lf 3440913)) (node (node (lf 10805829787) (lf 8855473082258443518004) (lf 10805829787) (lf 10805829787)) (node (lf 33538661785629) (lf 720650714552205320) (lf 33538661785629) (lf 33538661785629)) (node (lf 110016824881924623630630988) (lf 6936768495413189017636) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3342667))) (node (node (node (lf 1122439) (lf 7084360455804573614104) (lf 1122439) (lf 1122439)) (node (lf 97318121824393) (lf 98415417835528) (lf 97318121824393) (lf 97318121824393)) (node (lf 4899528713) (lf 792710507613519884) (lf 4899528713) (lf 4899528713)) (node (lf 991351) (lf 990895278289109052) (lf 991351) (lf 991351))) (node (node (lf 86321931657349) (lf 9298275991627431346204) (lf 86321931657349) (lf 86321931657349)) (node (lf 11879702695) (lf 135800424103968) (lf 11879702695) (lf 11879702695)) (node (lf 8120770585) (lf 1153002877057892372) (lf 8120770585) (lf 8120770585)) (lf 70927023808625)) (node (node (lf 18143888236557) (lf 8855220876281263800364) (lf 18143888236557) (lf 18143888236557)) (node (lf 2023575) (lf 16577822828) (lf 2023575) (lf 2023575)) (node (lf 16443613413) (lf 90170691190816) (lf 16443613413) (lf 16443613413)) (lf 3359007)) (node (node (lf 6510092321) (lf 7896161332227578953792) (lf 6510092321) (lf 6510092321)) (node (lf 9298023808194401697964) (lf 1152996279987814408) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 69826438291503) (lf 11006509092) (lf 69826438291503) (lf 69826438291503)) (lf 3424615))) (node (node (node (lf 900812294652502150) (lf 9150548914451132366872) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 8560118009301034107016) (lf 806229005090111500) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 7315529805) (lf 8707854071681992327180) (lf 7315529805) (lf 7315529805)) (node (lf 8523849851) (lf 7382630470) (lf 8523849851) (lf 8523849851))) (node (node (lf 10268893331) (lf 9371720700947792756776) (lf 10268893331) (lf 10268893331)) (node (lf 106114751783085) (lf 98418102239274) (lf 106114751783085) (lf 106114751783085)) (node (lf 105181121531399715726983196) (lf 720660610156855322) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 141304358969585)) (node (node (lf 51129237020685) (lf 8486457131592242069548) (lf 51129237020685) (lf 51129237020685)) (node (lf 16711622825) (lf 8707493781512778776584) (lf 16711622825) (lf 16711622825)) (node (lf 57731273498665) (lf 846764695573987360) (lf 57731273498665) (lf 57731273498665)) (lf 3178801)) (node (node (lf 11208532131) (lf 9298276011418640646208) (lf 11208532131) (lf 11208532131)) (node (lf 17114341567) (lf 9127460872) (lf 17114341567) (lf 17114341567)) (node (lf 62129722695729) (lf 96764405612586) (lf 62129722695729) (lf 62129722695729)) (lf 3342703)))) (node (node (node (node (lf 548899) (lf 3408255) (lf 548899) (lf 548899)) (node (lf 125906229436549) (lf 9150666041026793046100) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115557171377) (lf 720652909012058124) (lf 106115557171377) (lf 106115557171377)) (node (lf 2056437) (lf 15838576682) (lf 2056437) (lf 2056437))) (node (node (lf 3288604681) (lf 9297933718055750565916) (lf 3288604681) (lf 3288604681)) (node (lf 59926672416805) (lf 806229005626982420) (lf 59926672416805) (lf 59926672416805)) (node (lf 16443482325) (lf 90169885884436) (lf 16443482325) (lf 16443482325)) (node (lf 139105067180221) (lf 1153051255569743952) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 88520954912905) (lf 7822284270745919422504) (lf 88520954912905) (lf 88520954912905)) (node (lf 1482805) (lf 990895284127760444) (lf 1482805) (lf 1482805)) (node (lf 8657838161) (lf 846761397039104026) (lf 8657838161) (lf 8657838161)) (lf 3318163)) (node (node (lf 121506572181645) (lf 8264979113515059462196) (lf 121506572181645) (lf 121506572181645)) (node (lf 33539064504365) (lf 8707556831907562078216) (lf 33539064504365) (lf 33539064504365)) (node (lf 132506789388457) (lf 140748226822176) (lf 132506789388457) (lf 132506789388457)) (lf 3440961))) (node (node (node (lf 10000343173) (lf 6420223625954293252120) (lf 10000343173) (lf 10000343173)) (node (lf 15503581351) (lf 9150666049822886068324) (lf 15503581351) (lf 15503581351)) (node (lf 125358554284164) (lf 76970511908876) (lf 125358554284164) (lf 125358554284164)) (node (lf 8121131061) (lf 1044931877553176624) (lf 8121131061) (lf 8121131061))) (node (node (lf 10403111059) (lf 8855446047466539712540) (lf 10403111059) (lf 10403111059)) (node (lf 130303739076749) (lf 84667764465690) (lf 130303739076749) (lf 130303739076749)) (node (lf 8120967255) (lf 103364025614356) (lf 8120967255) (lf 8120967255)) (lf 115457138711704186634747966)) (node (node (lf 85232590957989897477251082) (lf 9298167911833444024360) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1564857) (lf 129749620490291) (lf 1564857) (lf 1564857)) (node (lf 64328745951333) (lf 8707854079378573721626) (lf 64328745951333) (lf 64328745951333)) (lf 3195157)) (node (node (lf 10671579287) (lf 7896071256936496496698) (lf 10671579287) (lf 10671579287)) (node (lf 95507501207548606221221916) (lf 738665111048454152) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 110016824868412175078228012) (lf 8707655926492527198244) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3293521))) (node (node (node (lf 1368199) (lf 7822284261949826400280) (lf 1368199) (lf 1368199)) (node (lf 128104984289445) (lf 98415418146824) (lf 128104984289445) (lf 128104984289445)) (node (lf 57729796874249) (lf 9395814412) (lf 57729796874249) (lf 57729796874249)) (node (lf 2040055) (lf 8560280145480326545468) (lf 2040055) (lf 2040055))) (node (node (lf 117110136348821) (lf 8486276979910565527582) (lf 117110136348821) (lf 117110136348821)) (node (lf 3288719405) (lf 16577200160) (lf 3288719405) (lf 3288719405)) (node (lf 6107586587) (lf 990873289264693268) (lf 6107586587) (lf 6107586587)) (lf 70927023743041)) (node (node (lf 33537051025429) (lf 9297969755648862617644) (lf 33537051025429) (lf 33537051025429)) (node (lf 4362543145) (lf 140749501890670) (lf 4362543145) (lf 4362543145)) (node (lf 1892455) (lf 87965628186656) (lf 1892455) (lf 1892455)) (lf 3178789)) (node (node (lf 123705863954585) (lf 8265105220901695832128) (lf 123705863954585) (lf 123705863954585)) (node (lf 9298023808193998979228) (lf 846751501434454024) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 62129856946281) (lf 8707854084876131860516) (lf 62129856946281) (lf 62129856946281)) (lf 3342697))) (node (node (node (lf 1155085) (lf 9150620972045170425880) (lf 1155085) (lf 1155085)) (node (lf 90068884532267570048622602) (lf 98415686270988) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7315496973) (lf 140746884644876) (lf 7315496973) (lf 7315496973)) (node (lf 17114833147) (lf 15838576710) (lf 17114833147) (lf 17114833147))) (node (node (lf 10671546515) (lf 9371729708147047514152) (lf 10671546515) (lf 10671546515)) (node (lf 132504104607919) (lf 12013142058) (lf 132504104607919) (lf 132504104607919)) (node (lf 139103322218709) (lf 738675005982015514) (lf 139103322218709) (lf 139103322218709)) (lf 141304224751809)) (node (node (lf 88521223397517) (lf 8486511174787770613804) (lf 88521223397517) (lf 88521223397517)) (node (lf 67624059232299) (lf 6051198663690790535176) (lf 67624059232299) (lf 67624059232299)) (node (lf 66527500754985) (lf 8707709967489032486944) (lf 66527500754985) (lf 66527500754985)) (lf 3359031)) (node (node (lf 29139809902627) (lf 8855401035659521736776) (lf 29139809902627) (lf 29139809902627)) (node (lf 17114325167) (lf 120955406614536) (lf 17114325167) (lf 17114325167)) (node (lf 70926084153425) (lf 1044938474622779434) (lf 70926084153425) (lf 70926084153425)) (lf 3424627)))) (node (node (node (node (lf 1335429) (lf 1080950779503951883) (lf 1335429) (lf 1335429)) (node (lf 8412526037914533249156) (lf 9150621006130030886998) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115288670369) (lf 87970325725196) (lf 106115288670369) (lf 106115288670369)) (node (lf 2056439) (lf 129749754937386) (lf 2056439) (lf 2056439))) (node (node (lf 1225005489071423496) (lf 8855247889082935050268) (lf 1225005489071423496) (lf 1225005489071423496)) (node (lf 33538124849165) (lf 98416223371284) (lf 33538124849165) (lf 33538124849165)) (node (lf 1098999269653364884) (lf 81368558419988) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 141304224653501) (lf 14764851292) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 6789122479188201341064) (lf 9150449844055423057960) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 93091568025198314593337380) (lf 12013142086) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 141302345474209) (lf 846761399723458586) (lf 141302345474209) (lf 141302345474209)) (lf 3211529)) (node (node (lf 8117414157133615939732) (lf 8265006135112823734324) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 68723570860077) (lf 6493974564656153624584) (lf 68723570860077) (lf 68723570860077)) (node (lf 136904835670185) (lf 792723697592254500) (lf 136904835670185) (lf 136904835670185)) (lf 3211591))) (node (node (node (lf 11074117765) (lf 9150341748868272947224) (lf 11074117765) (lf 11074117765)) (node (lf 26940786647049) (lf 9372081028500401651824) (lf 26940786647049) (lf 26940786647049)) (node (lf 12027736550504451858498) (lf 1062926485121482764) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16712114405) (lf 8560280138883256778800) (lf 16712114405) (lf 16712114405))) (node (node (lf 29139004497941) (lf 8486529180390187106332) (lf 29139004497941) (lf 29139004497941)) (node (lf 1062946280693858444) (lf 16577151002) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8120885273) (lf 990873288056553492) (lf 8120885273) (lf 8120885273)) (lf 1153061709118619838)) (node (node (lf 102814874558611) (lf 8855473075661373751336) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564851) (lf 12013387856) (lf 1564851) (lf 1564851)) (node (lf 15638241507) (lf 10335666202) (lf 15638241507) (lf 15638241507)) (lf 3326229)) (node (node (lf 2214846489) (lf 9298023806540972556346) (lf 2214846489) (lf 2214846489)) (node (lf 139100906021045) (lf 9445471630853560107016) (lf 139100906021045) (lf 139100906021045)) (node (lf 139104396091565) (lf 8560136017098110894116) (lf 139104396091565) (lf 139104396091565)) (lf 3178845))) (node (node (node (lf 92919001325703) (lf 9298023787849274884120) (lf 92919001325703) (lf 92919001325703)) (node (lf 128105521225897) (lf 12013600776) (lf 128105521225897) (lf 128105521225897)) (node (lf 745549) (lf 990868890010124300) (lf 745549) (lf 745549)) (node (lf 2039929) (lf 129754989428796) (lf 2039929) (lf 2039929))) (node (node (lf 7822230218758660702340) (lf 9298167906335885885470) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 7583703087) (lf 98417297113124) (lf 7583703087) (lf 7583703087)) (node (lf 53332555817045) (lf 140747421515796) (lf 53332555817045) (lf 53332555817045)) (lf 70926889525345)) (node (node (lf 51131384569883) (lf 8486367059599694495788) (lf 51131384569883) (lf 51131384569883)) (node (lf 12953526453) (lf 630578717441228808) (lf 12953526453) (lf 12953526453)) (node (lf 108203214782563847118798886) (lf 1062937480237760544) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3326245)) (node (node (lf 123708011454617) (lf 8855446067257749012544) (lf 123708011454617) (lf 123708011454617)) (node (lf 4362592287) (lf 74772159971336) (lf 4362592287) (lf 4362592287)) (node (lf 70926084202601) (lf 11006754852) (lf 70926084202601) (lf 70926084202601)) (lf 3260781))) (node (node (node (lf 10470137988) (lf 6641584557038233780252) (lf 10470137988) (lf 10470137988)) (node (lf 26941055131685) (lf 98415686500364) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396716473473078755400) (lf 693635711173345300) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 2072701) (lf 1044956066809086032) (lf 2072701) (lf 2072701))) (node (node (lf 14429642887) (lf 8855247895680004816936) (lf 14429642887) (lf 14429642887)) (node (lf 864788446912544936) (lf 127555362160682) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 138553499295956) (lf 846761396367867930) (lf 138553499295956) (lf 138553499295956)) (lf 141303956250817)) (node (node (lf 103914386186389) (lf 8855473077860397006892) (lf 103914386186389) (lf 103914386186389)) (node (lf 105016045559963) (lf 666607517010395144) (lf 105016045559963) (lf 105016045559963)) (node (lf 66528037642313) (lf 990879885126402080) (lf 66528037642313) (lf 66528037642313)) (lf 3522871)) (node (node (lf 55528894308389) (lf 9150666034429723279432) (lf 55528894308389) (lf 55528894308389)) (node (lf 35738221944865) (lf 9127706632) (lf 35738221944865) (lf 35738221944865)) (node (lf 111225898279995991730552880) (lf 573482) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3375481))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 155653) (lf 155653)) (node (lf 95119098552483) (lf 9372081006510169096264) (lf 95119098552483) (lf 95119098552483)) (node (lf 96718788228421268288241712) (lf 6493920523659648335884) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 140753663525096) (lf 127550328799274) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 11678236806) (lf 8486258964412544385052) (lf 11678236806) (lf 11678236806)) (node (lf 24741897609229) (lf 12013633548) (lf 24741897609229) (lf 24741897609229)) (node (lf 1744981) (lf 720657309608706068) (lf 1744981) (lf 1744981)) (node (lf 70926889361469) (lf 15838576720) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 1677893641) (lf 7822257249148155150376) (lf 1677893641) (lf 1677893641)) (node (lf 483379) (lf 98418102419504) (lf 483379) (lf 483379)) (node (lf 1843297) (lf 6936768489915630878746) (lf 1843297) (lf 1843297)) (lf 9482770504547611443392)) (node (node (lf 88521223348365) (lf 9298276000423524368428) (lf 88521223348365) (lf 88521223348365)) (node (lf 9224227824150620029082) (lf 5903651732698609958920) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 108807456308923179341512744) (lf 1153009474127659040) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3522875))) (node (node (node (lf 872488965) (lf 837768491234181172) (lf 872488965) (lf 872488965)) (node (lf 6912598055) (lf 9150666047623862812768) (lf 6912598055) (lf 6912598055)) (node (lf 9445602264933595480224) (lf 6936714439023520940044) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 2056403) (lf 990888681219342384) (lf 2056403) (lf 2056403))) (node (node (lf 5570207763) (lf 8265006121918684200988) (lf 5570207763) (lf 5570207763)) (node (lf 97318390243469) (lf 1062947928283119636) (lf 97318390243469) (lf 97318390243469)) (node (lf 135254360342678) (lf 6936768486617095995412) (lf 135254360342678) (lf 135254360342678)) (node (lf 139104127525053) (lf 15838593132) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 828750302635262088) (lf 8265096200508301541416) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 9002857885867424759972) (lf 120958292295760) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6913040483) (lf 84669777887258) (lf 6913040483) (lf 6913040483)) (lf 3260685)) (node (node (lf 10551816850933027127318) (lf 8486511179185817124916) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 35738221912093) (lf 87970057289736) (lf 35738221912093) (lf 35738221912093)) (node (lf 7315742763) (lf 1044925280483098660) (lf 7315742763) (lf 7315742763)) (lf 3244363))) (node (node (node (lf 1105927) (lf 8486276976612030644248) (lf 1105927) (lf 1105927)) (node (lf 57727649128457) (lf 806229004821676040) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729796874311) (lf 96766418878476) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443547861) (lf 8707908134668730171440) (lf 16443547861) (lf 16443547861))) (node (node (lf 83418980840616371656237060) (lf 9150666010240467468316) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 61026184060971) (lf 846764694902824992) (lf 61026184060971) (lf 61026184060971)) (node (lf 8120967241) (lf 1044916484390387732) (lf 8120967241) (lf 8120967241)) (lf 70927023841393)) (node (node (lf 102265185853586) (lf 9372062974519473537064) (lf 102265185853586) (lf 102265185853586)) (node (lf 2023615) (lf 15570108467) (lf 2023615) (lf 2023615)) (node (lf 130307766132901) (lf 6936714450018637217824) (lf 130307766132901) (lf 130307766132901)) (lf 3277083)) (node (node (lf 6509830173) (lf 9371981919621785370682) (lf 6509830173) (lf 6509830173)) (node (lf 139100905971885) (lf 9127149576) (lf 139100905971885) (lf 139100905971885)) (node (lf 138554371768492) (lf 11006427172) (lf 138554371768492) (lf 138554371768492)) (lf 3342685))) (node (node (node (lf 900803497552822404) (lf 9150539907251877609496) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8560081976655523119240) (lf 98415418392584) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 876635) (lf 1152998479011381260) (lf 876635) (lf 876635)) (node (lf 1153058410315284664) (lf 655430) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5838675991) (lf 6862963506918730334248) (lf 5838675991) (lf 5838675991)) (node (lf 7583834161) (lf 1062947929356861476) (lf 7583834161) (lf 7583834161)) (node (lf 68725718556701) (lf 720660608143589402) (lf 68725718556701) (lf 68725718556701)) (lf 70926084087873)) (node (node (lf 51129505521677) (lf 8265042159511796252716) (lf 51129505521677) (lf 51129505521677)) (node (lf 12953526425) (lf 8117197971152999383048) (lf 12953526425) (lf 12953526425)) (node (lf 1908841) (lf 8117360113933724549152) (lf 1908841) (lf 1908841)) (lf 3260715)) (node (node (lf 1008911880453062808) (lf 9150666030031676768320) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 8523341871) (lf 74774173237256) (lf 8523341871) (lf 8523341871)) (node (lf 62129856716849) (lf 11811553322) (lf 62129856716849) (lf 62129856716849)) (lf 3244399)))) (node (node (node (node (lf 155659) (lf 3539325) (lf 155659) (lf 155659)) (node (lf 95119098552453) (lf 9150593983432754987092) (lf 95119098552453) (lf 95119098552453)) (node (lf 96718788228420168508112928) (lf 666609718046916620) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 140753663492272) (lf 1062970465587003434) (lf 140753663492272) (lf 140753663492272))) (node (node (lf 3288604685) (lf 6641602571436743295004) (lf 3288604685) (lf 3288604685)) (node (lf 59926403964941) (lf 1062947927746248716) (lf 59926403964941) (lf 59926403964941)) (node (lf 14832804051) (lf 738671707447132180) (lf 14832804051) (lf 14832804051)) (node (lf 141304224768237) (lf 127550731649104) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 88520954929301) (lf 9150422822457658785832) (lf 88520954929301) (lf 88520954929301)) (node (lf 1532083) (lf 1044933531652653104) (lf 1532083) (lf 1532083)) (node (lf 70925010313297) (lf 8560081968405024210970) (lf 70925010313297) (lf 70925010313297)) (lf 3227907)) (node (node (lf 121506840682637) (lf 8855301942174068244526) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738222026797) (lf 693629114774667272) (lf 35738222026797) (lf 35738222026797)) (node (lf 128108608659625) (lf 127554087092256) (lf 128108608659625) (lf 128108608659625)) (lf 3350935))) (node (node (node (lf 2483134469) (lf 6346382606463792283672) (lf 2483134469) (lf 2483134469)) (node (lf 15503532199) (lf 9372063005305799114848) (lf 15503532199) (lf 15503532199)) (node (lf 15369674953) (lf 8707601870102859120652) (lf 15369674953) (lf 15369674953)) (node (lf 1728691) (lf 96764405792816) (lf 1728691) (lf 1728691))) (node (node (lf 10134659219) (lf 9150485866255372320796) (lf 10134659219) (lf 10134659219)) (node (lf 130304007577741) (lf 846761396367941658) (lf 130304007577741) (lf 130304007577741)) (node (lf 8120885333) (lf 792714905660030996) (lf 8120885333) (lf 8120885333)) (lf 9335178535360133824700)) (node (node (lf 50031738707987) (lf 8486511172588747358248) (lf 50031738707987) (lf 50031738707987)) (node (lf 516153) (lf 974928) (lf 516153) (lf 516153)) (node (lf 1876069) (lf 1062934181703188506) (lf 1876069) (lf 1876069)) (lf 3490065)) (node (node (lf 105014166282395) (lf 9298194940028278063156) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723570810925) (lf 9445453616455050592264) (lf 68723570810925) (lf 68723570810925)) (node (lf 110016824881924623630630956) (lf 792723699068698660) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3178833))) (node (node (node (lf 10134560903) (lf 8264952076524132401176) (lf 10134560903) (lf 10134560903)) (node (lf 128104447402121) (lf 806241099449761800) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729259986953) (lf 103363488743436) (lf 57729259986953) (lf 57729259986953)) (node (lf 1040503) (lf 12617039932) (lf 1040503) (lf 1040503))) (node (node (lf 99516339658901) (lf 9372062967922403770396) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819243183) (lf 10737836064) (lf 12819243183) (lf 12819243183)) (node (lf 12691900407449651839000) (lf 120956211920916) (lf 12691900407449651839000) (lf 12691900407449651839000)) (lf 70927023808609)) (node (node (lf 33537319477275) (lf 6862999537914772619308) (lf 33537319477275) (lf 33537319477275)) (node (lf 9076653869361316282518) (lf 2023534) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15906676901) (lf 8560027928508030550048) (lf 15906676901) (lf 15906676901)) (lf 3490079)) (node (node (lf 87046201075363972919820312) (lf 8265096213702441074752) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 9298023808194401697948) (lf 6936768480020026228744) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 13503584177088541573222) (lf 1062939679261327396) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 3211625))) (node (node (node (lf 106507) (lf 8486511163792654336024) (lf 106507) (lf 106507)) (node (lf 25841543503907) (lf 1112473779751305228) (lf 25841543503907) (lf 25841543503907)) (node (lf 5436448781) (lf 127552744914956) (lf 5436448781) (lf 5436448781)) (node (lf 8389615707) (lf 14764703814) (lf 8389615707) (lf 8389615707))) (node (node (lf 10671562903) (lf 6641611585233067819048) (lf 10671562903) (lf 10671562903)) (node (lf 132503030849709) (lf 103366105989162) (lf 132503030849709) (lf 132503030849709)) (node (lf 105181121531399715726917660) (lf 9445453626350655242266) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 141304358969569)) (node (node (lf 51131384569877) (lf 8855392013067104190508) (lf 51131384569877) (lf 51131384569877)) (node (lf 16711622809) (lf 630578722004631560) (lf 16711622809) (lf 16711622809)) (node (lf 66528037642343) (lf 8117414157129253093408) (lf 66528037642343) (lf 66528037642343)) (lf 3211569)) (node (node (lf 15235063971) (lf 9372062987713613070400) (lf 15235063971) (lf 15235063971)) (node (lf 12819325103) (lf 1044909887320621064) (lf 12819325103) (lf 12819325103)) (node (lf 70926084186193) (lf 103358791122986) (lf 70926084186193) (lf 70926084186193)) (lf 3441009)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6641602578041397330052) (lf 8486511197877514797142) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115557105825) (lf 6493974566855176880140) (lf 106115557105825) (lf 106115557105825)) (node (lf 2007267) (lf 901162) (lf 2007267) (lf 2007267))) (node (node (lf 5436088329) (lf 6862999529118679597084) (lf 5436088329) (lf 5436088329)) (node (lf 33538393350157) (lf 98416223141908) (lf 33538393350157) (lf 33538393350157)) (node (lf 14832803989) (lf 738671710131486740) (lf 14832803989) (lf 14832803989)) (node (lf 139105067049149) (lf 140746079191120) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 101715631349909) (lf 7896071247040891846696) (lf 101715631349909) (lf 101715631349909)) (node (lf 31339638464533) (lf 1112510066856788028) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510223393) (lf 8117414153830718210074) (lf 6510223393) (lf 6510223393)) (lf 3326211)) (node (node (lf 121508719730837) (lf 8855274923874838855732) (lf 121508719730837) (lf 121508719730837)) (node (lf 33539064504349) (lf 693629116787933192) (lf 33539064504349) (lf 33539064504349)) (node (lf 136904835899561) (lf 8707908125872637149216) (lf 136904835899561) (lf 136904835899561)) (lf 3506497))) (node (node (node (lf 11074084997) (lf 6641584554839210524696) (lf 11074084997) (lf 11074084997)) (node (lf 8486285992611741450374) (lf 9150666050922397696102) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15302557828) (lf 76971182997516) (lf 15302557828) (lf 15302557828)) (node (lf 8389566565) (lf 1062946276331094064) (lf 8389566565) (lf 8389566565))) (node (node (lf 14161240211) (lf 9150593952646429409308) (lf 14161240211) (lf 14161240211)) (node (lf 130304812884109) (lf 98416626106394) (lf 130304812884109) (lf 130304812884109)) (node (lf 6510272537) (lf 8707709960891962720276) (lf 6510272537) (lf 6510272537)) (lf 14093889002893577470014)) (node (node (lf 85232590957988797898440714) (lf 8486529186987256873000) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1515687) (lf 129754385449040) (lf 1515687) (lf 1515687)) (node (lf 59930430971941) (lf 990876587799576602) (lf 59930430971941) (lf 59930430971941)) (lf 3227925)) (node (node (lf 12819095707) (lf 8265006138411358617658) (lf 12819095707) (lf 12819095707)) (node (lf 95509714830349899919622172) (lf 8117306057544056471560) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 110016824881924623227781164) (lf 846766894597242916) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3342673))) (node (node (node (lf 1122313) (lf 7896071238244798824472) (lf 1122313) (lf 1122313)) (node (lf 101716168319113) (lf 990866690986631176) (lf 101716168319113) (lf 101716168319113)) (node (lf 7047028745) (lf 1044912086343794700) (lf 7047028745) (lf 7047028745)) (node (lf 2089207) (lf 8707854098070271393852) (lf 2089207) (lf 2089207))) (node (node (lf 6641530511650192507012) (lf 7084360459103108497438) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737416622121) (lf 98417296883748) (lf 35737416622121) (lf 35737416622121)) (node (lf 8255135771) (lf 127553281785876) (lf 8255135771) (lf 8255135771)) (lf 70927023611969)) (node (node (lf 51129237069845) (lf 7084387488397454164012) (lf 51129237069845) (lf 51129237069845)) (node (lf 4362543129) (lf 5682227753418909384712) (lf 4362543129) (lf 4362543129)) (node (lf 61029942616135) (lf 87966299275296) (lf 61029942616135) (lf 61029942616135)) (lf 3227941)) (node (node (lf 123708011454623) (lf 9150548936441364922432) (lf 123708011454623) (lf 123708011454623)) (node (lf 1564735) (lf 8117414143935113560072) (lf 1564735) (lf 1564735)) (node (lf 70926084202605) (lf 990882085357715492) (lf 70926084202605) (lf 70926084202605)) (lf 3178861))) (node (node (node (lf 3020136461) (lf 9150666008041444212760) (lf 3020136461) (lf 3020136461)) (node (lf 90068884532266470469812234) (lf 135799081615372) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 6510223433) (lf 8707908114877520871436) (lf 6510223433) (lf 6510223433)) (node (lf 16980598971) (lf 901190) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429642899) (lf 6862999535715749363752) (lf 14429642899) (lf 14429642899)) (node (lf 106114751766697) (lf 16576544810) (lf 106114751766697) (lf 106114751766697)) (node (lf 123709890928797) (lf 738675006653104154) (lf 123709890928797) (lf 123709890928797)) (lf 141304224686305)) (node (node (lf 103914654638235) (lf 8855446056262632734764) (lf 103914654638235) (lf 103914654638235)) (node (lf 94905178124558541550665770) (lf 666607514460258312) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66528037642341) (lf 846764698258341920) (lf 66528037642341) (lf 66528037642341)) (lf 3408183)) (node (node (lf 55528088969251) (lf 8855446071655795523656) (lf 55528088969251) (lf 55528088969251)) (node (lf 17114325151) (lf 8707854069482969071624) (lf 17114325151) (lf 17114325151)) (node (lf 70926084153393) (lf 103361475477546) (lf 70926084153393) (lf 70926084153393)) (lf 3506547)))) (node (node (node (node (lf 1204359) (lf 837761893560287243) (lf 1204359) (lf 1204359)) (node (lf 8412526040113556504708) (lf 9150666042126304673878) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197695649) (lf 8707583855704349605900) (lf 141300197695649) (lf 141300197695649)) (node (lf 2023651) (lf 8117414165925346115632) (lf 2023651) (lf 2023651))) (node (node (lf 1225023082331373576) (lf 9150395794262824747036) (lf 1225023082331373576) (lf 1225023082331373576)) (node (lf 59927477723173) (lf 98416223453204) (lf 59927477723173) (lf 59927477723173)) (node (lf 1761367) (lf 81369229508628) (lf 1761367) (lf 1761367)) (node (lf 141304224522429) (lf 140752253354076) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 720660063086346376) (lf 9298023796645367906344) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 93091568025198314593337364) (lf 120958292295750) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 17181712604) (lf 84667764621338) (lf 17181712604) (lf 17181712604)) (lf 3227913)) (node (node (lf 8117414155484147122316) (lf 8486367063997741006900) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 68723570860061) (lf 6936696422425988169736) (lf 68723570860061) (lf 68723570860061)) (node (lf 9150666052579048063144) (lf 846766893926006820) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3227975))) (node (node (node (lf 1155205) (lf 9371702677753190219800) (lf 1155205) (lf 1155205)) (node (lf 57727649128485) (lf 9372081032898448162936) (lf 57727649128485) (lf 57727649128485)) (node (lf 12027664485213765386246) (lf 76973196263436) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16712114389) (lf 127555160834096) (lf 16712114389) (lf 16712114389))) (node (node (lf 83417800140907063963435012) (lf 9150611967044938924060) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1062952877965025420) (lf 1062947928685772826) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 6510256201) (lf 9932685332) (lf 6510256201) (lf 6510256201)) (lf 140754603131070)) (node (node (lf 837756402579759250) (lf 9150620980841263448104) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1466535) (lf 140749501890640) (lf 1466535) (lf 1466535)) (node (lf 15906676963) (lf 140747824168986) (lf 15906676963) (lf 15906676963)) (lf 3424537)) (node (node (lf 35736342749209) (lf 8486403096093294919738) (lf 35736342749209) (lf 35736342749209)) (node (lf 139100906021037) (lf 846751500763217928) (lf 139100906021037) (lf 139100906021037)) (node (lf 138554573168868) (lf 8707709969688055742500) (lf 138554573168868) (lf 138554573168868)) (lf 3195229))) (node (node (node (lf 92919001325701) (lf 8855337958876459368472) (lf 92919001325701) (lf 92919001325701)) (node (lf 128104984289417) (lf 16577003528) (lf 128104984289417) (lf 128104984289417)) (node (lf 876621) (lf 9395896332) (lf 876621) (lf 876621)) (node (lf 8658034793) (lf 12617367612) (lf 8658034793) (lf 8658034793))) (node (node (lf 7822230220957683957892) (lf 8855473070163815612446) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3288703017) (lf 90165322604580) (lf 3288703017) (lf 3288703017)) (node (lf 53332555816989) (lf 1044916484793237524) (lf 53332555816989) (lf 53332555816989)) (lf 70926889525313)) (node (node (lf 18143888187405) (lf 8855301941074556616748) (lf 18143888187405) (lf 18143888187405)) (node (lf 12416622761) (lf 6493884492663606050824) (lf 12416622761) (lf 12416622761)) (node (lf 135255501365474) (lf 87968312541216) (lf 135255501365474) (lf 135255501365474)) (lf 3424553)) (node (node (lf 864779649745649816) (lf 9150593972437638709312) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 8523358271) (lf 990866690986786824) (lf 8523358271) (lf 8523358271)) (node (lf 62129856913489) (lf 1062939679395774500) (lf 62129856913489) (lf 62129856913489)) (lf 3309933))) (node (node (node (lf 11543879812) (lf 6862945485923151052828) (lf 11543879812) (lf 11543879812)) (node (lf 33538393350187) (lf 98415686582284) (lf 33538393350187) (lf 33538393350187)) (node (lf 14430150867) (lf 693635711844433940) (lf 14430150867) (lf 14430150867)) (node (lf 68727732019261) (lf 1062970465587003472) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 7895918115861830975622) (lf 9150395800859894513704) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1080969475564880044) (lf 129754385449002) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 123160135106716) (lf 84667764391962) (lf 123160135106716) (lf 123160135106716)) (lf 141303419248833)) (node (node (lf 121506572230805) (lf 9298194935630231552044) (lf 121506572230805) (lf 121506572230805)) (node (lf 138001528627387) (lf 8117233999950018412552) (lf 138001528627387) (lf 138001528627387)) (node (lf 66528037642281) (lf 10738073632) (lf 66528037642281) (lf 66528037642281)) (lf 3359035)) (node (node (lf 88253503491431971867082756) (lf 9298239987019668127816) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 70922862567473) (lf 140746616209416) (lf 70922862567473) (lf 70922862567473)) (node (lf 141303419347177) (lf 127550328717354) (lf 141303419347177) (lf 141303419347177)) (lf 3408249))))) (node (node (node (node (node (lf 286725) (lf 3375485) (lf 286725) (lf 286725)) (node (lf 125905692565667) (lf 8265105231896812109908) (lf 125905692565667) (lf 125905692565667)) (node (lf 96718788228421268288241696) (lf 666609716033650700) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1153054011597586608) (lf 129749620490282) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 2214699017) (lf 8855193845887406506012) (lf 2214699017) (lf 2214699017)) (node (lf 59926403964965) (lf 9396215820) (lf 59926403964965) (lf 59926403964965)) (node (lf 6241820755) (lf 87970862596116) (lf 6241820755) (lf 6241820755)) (node (lf 68727329366077) (lf 901200) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3825410069) (lf 7896044225443127574568) (lf 3825410069) (lf 3825410069)) (node (lf 417827) (lf 98418102501424) (lf 417827) (lf 417827)) (node (lf 6510321745) (lf 792718201510559770) (lf 6510321745) (lf 6510321745)) (lf 9482761497348356702400)) (node (node (lf 103914654638229) (lf 9372062976718496792620) (lf 103914654638229) (lf 103914654638229)) (node (lf 1126004372998078618) (lf 6051225685288554807304) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 108807751488355205487591464) (lf 120957017227296) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3178813))) (node (node (node (lf 1409359877) (lf 1080962874132160564) (lf 1409359877) (lf 1409359877)) (node (lf 11342766243) (lf 9298240000213807661152) (lf 11342766243) (lf 11342766243)) (node (lf 9445602264933327044768) (lf 738667309400621068) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 2056371) (lf 11811733552) (lf 2056371) (lf 2056371))) (node (node (lf 1812127763) (lf 8486367050803601473564) (lf 1812127763) (lf 1812127763)) (node (lf 130304007577765) (lf 1153019920830693396) (lf 130304007577765) (lf 130304007577765)) (node (lf 135254360342678) (lf 792714902975676436) (lf 135254360342678) (lf 135254360342678)) (node (lf 9445872513900345131228) (lf 1062977062791118952) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1269787) (lf 9150539916047970631720) (lf 1269787) (lf 1269787)) (node (lf 9002857885867424759956) (lf 120954265763920) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15504023779) (lf 990876586591518746) (lf 15504023779) (lf 15504023779)) (lf 3293453)) (node (node (lf 10551816850933027127318) (lf 8855446060660679245876) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 68723839311917) (lf 8560009900915381501960) (lf 68723839311917) (lf 68723839311917)) (node (lf 7449960491) (lf 1062939679261016100) (lf 7449960491) (lf 7449960491)) (lf 3260747))) (node (node (node (lf 4764803079) (lf 8855211858086892765208) (lf 4764803079) (lf 4764803079)) (node (lf 89464347826477860678582280) (lf 806232303356608520) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 44535120453641) (lf 8560081960708442816524) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443547829) (lf 1044931877956026416) (lf 16443547829) (lf 16443547829))) (node (node (lf 86321931657363) (lf 9298239962830412316700) (lf 86321931657363) (lf 86321931657363)) (node (lf 61026049810471) (lf 846764698862321696) (lf 61026049810471) (lf 61026049810471)) (node (lf 6510157849) (lf 1062930883168305172) (lf 6510157849) (lf 6510157849)) (lf 70927023841377)) (node (node (lf 1286173) (lf 9372080988917983051816) (lf 1286173) (lf 1286173)) (node (lf 1368215) (lf 15570231400) (lf 1368215) (lf 1368215)) (node (lf 16443580645) (lf 738678304516898848) (lf 16443580645) (lf 16443580645)) (lf 3293467)) (node (node (lf 4362346521) (lf 9298239979323086733370) (lf 4362346521) (lf 4362346521)) (node (lf 139100905906333) (lf 1062924286098227208) (lf 139100905906333) (lf 139100905906333)) (node (lf 1135039063399366828) (lf 1062939679261245476) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3318163))) (node (node (node (lf 900812293645844612) (lf 8265105198911463276568) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 8560118005452542083208) (lf 1153019920025387016) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12175328519691929403402) (lf 120955675049996) (lf 12175328519691929403402) (lf 12175328519691929403402)) (node (lf 1121531563521933496) (lf 127550328799302) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 5838659603) (lf 7084324435803647606824) (lf 5838659603) (lf 5838659603)) (node (lf 91882494649641645491191848) (lf 98417297440804) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 105181121531399715726983244) (lf 87971265249306) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 116061638501487749844697152)) (node (node (lf 51131384602653) (lf 8486403088396713525292) (lf 51131384602653) (lf 51131384602653)) (node (lf 16711688377) (lf 76974940848136) (lf 16711688377) (lf 16711688377)) (node (lf 62129454243941) (lf 96767761055776) (lf 62129454243941) (lf 62129454243941)) (lf 3309867)) (node (node (lf 1335331) (lf 9298239982621621616704) (lf 1335331) (lf 1335331)) (node (lf 12953575599) (lf 1152996279988043784) (lf 12953575599) (lf 12953575599)) (node (lf 70926084186217) (lf 1044931877552914474) (lf 70926084186217) (lf 70926084186217)) (lf 3285391)))) (node (node (node (node (lf 286739) (lf 3359103) (lf 286739) (lf 286739)) (node (lf 125905692598437) (lf 8855473099850629562452) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115691421857) (lf 693631313797922828) (lf 106115691421857) (lf 106115691421857)) (node (lf 111830139851395718072385586) (lf 120953661784106) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5436088333) (lf 7084324429206577840156) (lf 5436088333) (lf 5436088333)) (node (lf 33538393350181) (lf 98415686828044) (lf 33538393350181) (lf 33538393350181)) (node (lf 121510330785941) (lf 738671708118220820) (lf 121510330785941) (lf 121510330785941)) (node (lf 141304224768221) (lf 1153049056546455632) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 84122774184073) (lf 9297996775047603634216) (lf 84122774184073) (lf 84122774184073)) (node (lf 1466531) (lf 1062947930162167856) (lf 1466531) (lf 1466531)) (node (lf 53332555735073) (lf 8707655920994969059354) (lf 53332555735073) (lf 53332555735073)) (lf 3260675)) (node (node (lf 121508719763613) (lf 8486511175887282241582) (lf 121508719763613) (lf 121508719763613)) (node (lf 35738222026781) (lf 8117261021547782684680) (lf 35738222026781) (lf 35738222026781)) (node (lf 136904835915977) (lf 129753110380576) (lf 136904835915977) (lf 136904835915977)) (lf 3375425))) (node (node (node (lf 2483200005) (lf 7822122132363240767512) (lf 2483200005) (lf 2483200005)) (node (lf 11745419427) (lf 8855473108646722584676) (lf 11745419427) (lf 11745419427)) (node (lf 14228717700) (lf 792710503452721164) (lf 14228717700) (lf 14228717700)) (node (lf 9224480056518695862450) (lf 990888681219424304) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10403094675) (lf 9298059818845317169180) (lf 10403094675) (lf 10403094675)) (node (lf 103915460010125) (lf 846775146571595802) (lf 103915460010125) (lf 103915460010125)) (node (lf 5839167513) (lf 846758098504220692) (lf 5839167513) (lf 5839167513)) (lf 9445872510601273245884)) (node (node (lf 85231410240267290920763402) (lf 8855446054063609479208) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 93696104730989123072213014) (lf 2023504) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 59930430972003) (lf 84669777969178) (lf 59930430972003) (lf 59930430972003)) (lf 3522835)) (node (node (lf 10805829783) (lf 9150666023434607001652) (lf 10805829783) (lf 10805829783)) (node (lf 68723570810909) (lf 738665108498317320) (lf 68723570810909) (lf 68723570810909)) (node (lf 110016382146554406048989228) (lf 792723699739787300) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3211601))) (node (node (node (lf 11208302727) (lf 8486313005409049673752) (lf 11208302727) (lf 11208302727)) (node (lf 101716705222821) (lf 846775145363636232) (lf 101716705222821) (lf 101716705222821)) (node (lf 7047094345) (lf 76971183226892) (lf 7047094345) (lf 7047094345)) (node (lf 974951) (lf 12617121852) (lf 974951) (lf 974951))) (node (node (lf 117108525703317) (lf 9372080982320913285148) (lf 117108525703317) (lf 117108525703317)) (node (lf 104465417232550) (lf 12013797408) (lf 104465417232550) (lf 104465417232550)) (node (lf 8255152219) (lf 8560280123490093989908) (lf 8255152219) (lf 8255152219)) (lf 70927023808577)) (node (node (lf 51129505521691) (lf 7084360466799689891884) (lf 51129505521691) (lf 51129505521691)) (node (lf 4362543157) (lf 1062977067421630568) (lf 4362543157) (lf 4362543157)) (node (lf 16443547813) (lf 8707601881097975398432) (lf 16443547813) (lf 16443547813)) (lf 3277089)) (node (node (lf 88521357631641) (lf 8855392024062220468288) (lf 88521357631641) (lf 88521357631641)) (node (lf 9298023808194401632412) (lf 792708306576998408) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 13503521126143666995246) (lf 90167336108068) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3228009))) (node (node (node (lf 221195) (lf 9150593950447406153752) (lf 221195) (lf 221195)) (node (lf 90067113590792198824411146) (lf 806232303625043980) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7315628109) (lf 129751768203276) (lf 7315628109) (lf 7315628109)) (node (lf 8389615675) (lf 1062970465587003462) (lf 8389615675) (lf 8389615675))) (node (node (lf 10268893319) (lf 7084333443002902364200) (lf 10268893319) (lf 10268893319)) (node (lf 106114751783081) (lf 12013060138) (lf 106114751783081) (lf 106114751783081)) (node (lf 105181121517887267174711324) (lf 6493992588950267789338) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 141304358904001)) (node (node (lf 51131384569869) (lf 9150539918246993887276) (lf 51131384569869) (lf 51131384569869)) (node (lf 1531963) (lf 5682263782215928414216) (lf 1531963) (lf 1531963)) (node (lf 62129454243881) (lf 103364830920736) (lf 62129454243881) (lf 62129454243881)) (lf 3391797)) (node (node (lf 1017911383462019235) (lf 9372081002112122585152) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 12819325087) (lf 1062924286098538504) (lf 12819325087) (lf 12819325087)) (node (lf 70926084186161) (lf 990895278289027114) (lf 70926084186161) (lf 70926084186161)) (lf 3359091)))) (node (node (node (node (lf 1106053) (lf 3539327) (lf 1106053) (lf 1106053)) (node (lf 8412526040113757855906) (lf 9150593984532266614870) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 141300197728433) (lf 720652911562194956) (lf 141300197728433) (lf 141300197728433)) (node (lf 2007251) (lf 1062977062656868394) (lf 2007251) (lf 2007251))) (node (node (lf 5436219401) (lf 7379508363183486566428) (lf 5436219401) (lf 5436219401)) (node (lf 59927477755949) (lf 806241100255068180) (lf 59927477755949) (lf 59927477755949)) (node (lf 134705007206549) (lf 792714901499232276) (lf 134705007206549) (lf 134705007206549)) (node (lf 141304224719069) (lf 127558113624156) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 101715094446217) (lf 8265006128515753967656) (lf 101715094446217) (lf 101715094446217)) (node (lf 33538661720085) (lf 1062952878165819452) (lf 33538661720085) (lf 33538661720085)) (node (lf 8657838113) (lf 103364428267546) (lf 8657838113) (lf 8657838113)) (lf 3383707)) (node (node (lf 121508719730829) (lf 9297996781644673400884) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723570860085) (lf 6051252706886319079432) (lf 68723570860085) (lf 68723570860085)) (node (lf 128108474212521) (lf 1044923081863004192) (lf 128108474212521) (lf 128108474212521)) (lf 3547567))) (node (node (node (lf 1122437) (lf 7084306412609045069848) (lf 1122437) (lf 1122437)) (node (lf 1384489) (lf 9298276037806919712880) (lf 1384489) (lf 1384489)) (node (lf 56630687899719) (lf 9395585036) (lf 56630687899719) (lf 56630687899719)) (node (lf 8389566517) (lf 96764405874736) (lf 8389566517) (lf 8389566517))) (node (node (lf 7748434236364146507923) (lf 9298167905236374257692) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 846773498580074636) (lf 84670381948954) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8120885321) (lf 846758101188575252) (lf 8120885321) (lf 8120885321)) (lf 140754603163894)) (node (node (lf 87421711769747) (lf 8855464068462118993960) (lf 87421711769747) (lf 87421711769747)) (node (lf 1515671) (lf 129750358917200) (lf 1515671) (lf 1515671)) (node (lf 64328745918501) (lf 127553684439066) (lf 64328745918501) (lf 64328745918501)) (lf 3277077)) (node (node (lf 855771900802187414) (lf 8486367067296275890234) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 106115557187757) (lf 90169080578056) (lf 106115557187757) (lf 106115557187757)) (node (lf 139104396091621) (lf 8117414159328276348964) (lf 139104396091621) (lf 139104396091621)) (lf 3227993))) (node (node (node (lf 2751668233) (lf 8265006119719660945432) (lf 2751668233) (lf 2751668233)) (node (lf 128104447385737) (lf 990890333439754248) (lf 128104447385737) (lf 128104447385737)) (node (lf 15638012041) (lf 1062926485121712140) (lf 15638012041) (lf 15638012041)) (node (lf 2023655) (lf 990895279497248828) (lf 2023655) (lf 2023655))) (node (node (lf 7822122132367603810436) (lf 7084387480700872769566) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3288719401) (lf 806241101328810020) (lf 3288719401) (lf 3288719401)) (node (lf 12765696388745191374874) (lf 129752305074196) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 70926889590897)) (node (node (lf 33537051025421) (lf 9297996777246626889772) (lf 33537051025421) (lf 33537051025421)) (node (lf 8120705081) (lf 5903588682303826657288) (lf 8120705081) (lf 8120705081)) (node (lf 61029808365639) (lf 10737762336) (lf 61029808365639) (lf 61029808365639)) (lf 3260709)) (node (node (lf 106113677893785) (lf 9298122889031309770816) (lf 106113677893785) (lf 106113677893785)) (node (lf 4362592315) (lf 103363220307976) (lf 4362592315) (lf 4362592315)) (node (lf 62129856946257) (lf 127554355527716) (lf 62129856946257) (lf 62129856946257)) (lf 3195245))) (node (node (node (lf 81000834017453136196747268) (lf 9298239960631389061144) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 90068884532267569981440010) (lf 806241099718197260) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7583965257) (lf 9445777877827245113356) (lf 7583965257) (lf 7583965257)) (node (lf 17114816699) (lf 129749754937414) (lf 17114816699) (lf 17114816699))) (node (node (lf 10671546503) (lf 7084360464600666636328) (lf 10671546503) (lf 10671546503)) (node (lf 132503030833321) (lf 120958292295722) (lf 132503030833321) (lf 132503030833321)) (node (lf 139103322218653) (lf 90170288537626) (lf 139103322218653) (lf 139103322218653)) (lf 141304224686273)) (node (node (lf 121506840682651) (lf 9150593961442522431532) (lf 121506840682651) (lf 121506840682651)) (node (lf 94905178124558541550665754) (lf 6936642379230459625480) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 62129454227497) (lf 87966299504672) (lf 62129454227497) (lf 62129454227497)) (lf 3424567)) (node (node (lf 29140078370853) (lf 8486529204579442917448) (lf 29140078370853) (lf 29140078370853)) (node (lf 1581121) (lf 127552476479496) (lf 1581121) (lf 1581121)) (node (lf 62129454063665) (lf 5369282602) (lf 62129454063665) (lf 62129454063665)) (lf 3539315)))) (node (node (node (node (lf 1335431) (lf 837761894164414504) (lf 1335431) (lf 1335431)) (node (lf 8412526040113757855876) (lf 9298239994716249522262) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 141300197630113) (lf 720652913575460876) (lf 141300197630113) (lf 141300197630113)) (node (lf 2023635) (lf 103365904662576) (lf 2023635) (lf 2023635))) (node (node (lf 1204243) (lf 8412553052910864777244) (lf 1204243) (lf 1204243)) (node (lf 59926403915789) (lf 135799618797588) (lf 59926403915789) (lf 59926403915789)) (node (lf 5839151175) (lf 990873288056324116) (lf 5839151175) (lf 5839151175)) (node (lf 139104664527069) (lf 1062970465721352284) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 828750302635278484) (lf 9371810772940340330536) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 103916265447589) (lf 2023494) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101296800) (lf 990876586591436826) (lf 15101296800) (lf 15101296800)) (lf 3178765)) (node (node (lf 8117414157133615890572) (lf 9298023803242437673012) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 35738221977645) (lf 720650711867850760) (lf 35738221977645) (lf 35738221977645)) (node (lf 9150634525732254580904) (lf 90164651442212) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3293511))) (node (node (node (lf 11074183301) (lf 6641602569237720039448) (lf 11074183301) (lf 11074183301)) (node (lf 31338833158153) (lf 806221308240166920) (lf 31338833158153) (lf 31338833158153)) (node (lf 12027736542807803314182) (lf 792710504929165324) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16712114357) (lf 129754184122416) (lf 16712114357) (lf 16712114357))) (node (node (lf 83418980732527781374738436) (lf 9298185919634883772444) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1062952877763625100) (lf 98416626352154) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8120967253) (lf 81371243003924) (lf 8120967253) (lf 8120967253)) (lf 140204511772862)) (node (node (lf 86871888846994) (lf 9150666016837537234984) (lf 86871888846994) (lf 86871888846994)) (node (lf 1466519) (lf 140754065293392) (lf 1466519) (lf 1466519)) (node (lf 15369789605) (lf 1044919783328120858) (lf 15369789605) (lf 15369789605)) (lf 3162395)) (node (node (lf 4362346527) (lf 8486466146488078221370) (lf 4362346527) (lf 4362346527)) (node (lf 139101174472885) (lf 74771488653320) (lf 139101174472885) (lf 139101174472885)) (node (lf 1135039063399366828) (lf 846766897281597476) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3244381))) (node (node (node (lf 110511187370117) (lf 7896161310237346398232) (lf 110511187370117) (lf 110511187370117)) (node (lf 128105521160329) (lf 1044933528968298504) (lf 128105521160329) (lf 128105521160329)) (node (lf 630795) (lf 1044912086343876620) (lf 630795) (lf 630795)) (node (lf 113643749955258445950943288) (lf 140750105870396) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 7822230220957885309060) (lf 9298239963929923944478) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4362477613) (lf 98417297195044) (lf 4362477613) (lf 4362477613)) (node (lf 51133398294557) (lf 1062930883302752276) (lf 51133398294557) (lf 51133398294557)) (lf 70926621089889)) (node (node (lf 33537319477269) (lf 9150449846254446313516) (lf 33537319477269) (lf 33537319477269)) (node (lf 12416622745) (lf 6936606350433440595976) (lf 12416622745) (lf 12416622745)) (node (lf 1108013067185963174) (lf 1153009474127347744) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3162411)) (node (node (lf 1008894837821505688) (lf 9298167925027583557696) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 4228341807) (lf 9127378952) (lf 4228341807) (lf 4228341807)) (node (lf 62129856913457) (lf 846773490995822634) (lf 62129856913457) (lf 62129856913457)) (lf 3342701))) (node (node (node (lf 11544002701) (lf 7084306414808068325404) (lf 11544002701) (lf 11544002701)) (node (lf 26941055131661) (lf 135799081926668) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916691) (lf 84672327663636) (lf 14295916691) (lf 14295916691)) (node (lf 68727731888189) (lf 120953661784144) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 1253401) (lf 9297969753449839362088) (lf 1253401) (lf 1253401)) (node (lf 1080969475564880040) (lf 12013387818) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1135030266232471708) (lf 990876586591207450) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 9482770506747171700960)) (node (node (lf 103914386186381) (lf 9150666019036560490540) (lf 103914386186381) (lf 103914386186381)) (node (lf 138001394393243) (lf 81372987424776) (lf 138001394393243) (lf 138001394393243)) (node (lf 62129453998121) (lf 1044923081460154400) (lf 62129453998121) (lf 62129453998121)) (lf 3391803)) (node (node (lf 88255274378863047984037892) (lf 9372026963314640552008) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 70922862567457) (lf 1062924286232985608) (lf 70922862567457) (lf 70922862567457)) (node (lf 132507057856689) (lf 129749620408362) (lf 132507057856689) (lf 132507057856689)) (lf 3424633))))) (node (node (node (node (node (lf 155655) (lf 3391869) (lf 155655) (lf 155655)) (node (lf 125906229436579) (lf 8855401042256591503444) (lf 125906229436579) (lf 125906229436579)) (node (lf 96718788228421268288176160) (lf 81373255860236) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 132506990739632) (lf 7382630442) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 3288440841) (lf 9150341751067296202780) (lf 3288440841) (lf 3288440841)) (node (lf 33538124898317) (lf 16577036300) (lf 33538124898317) (lf 33538124898317)) (node (lf 7852499029) (lf 8560009907512451268628) (lf 7852499029) (lf 7852499029)) (node (lf 68726792364093) (lf 17180917840) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 2214797321) (lf 8264979106917989695528) (lf 2214797321) (lf 2214797321)) (node (lf 417811) (lf 990890336124108848) (lf 417811) (lf 417811)) (node (lf 8657838173) (lf 792718202181648410) (lf 8657838173) (lf 8657838173)) (lf 3162371)) (node (node (lf 121506840682645) (lf 9372080991117006307372) (lf 121506840682645) (lf 121506840682645)) (node (lf 1548349) (lf 6936669400828223897608) (lf 1548349) (lf 1548349)) (node (lf 108807751488355205353373736) (lf 8707854082677108604960) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3244349))) (node (node (node (lf 2483101701) (lf 1080969471201902603) (lf 2483101701) (lf 2483101701)) (node (lf 11745435815) (lf 9372026976508780085344) (lf 11745435815) (lf 11745435815)) (node (lf 9445602263833815416992) (lf 738667310071709708) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1859795) (lf 1044931877553094704) (lf 1859795) (lf 1859795))) (node (node (lf 5570256915) (lf 8855301932278463594524) (lf 5570256915) (lf 5570256915)) (node (lf 103915728511117) (lf 806234503587856410) (lf 103915728511117) (lf 103915728511117)) (node (lf 16510541974) (lf 792714903646765076) (lf 16510541974) (lf 16510541974)) (lf 9445872513900345131196)) (node (node (lf 32437673631771) (lf 8265105207707556298792) (lf 32437673631771) (lf 32437673631771)) (node (lf 9002839869819446395028) (lf 655411) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15369789603) (lf 10335420442) (lf 15369789603) (lf 15369789603)) (lf 3326221)) (node (node (lf 88521357615255) (lf 9298167918430513791028) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723839311901) (lf 8707583853505326350344) (lf 68723839311901) (lf 68723839311901)) (node (lf 1941613) (lf 90167335796772) (lf 1941613) (lf 1941613)) (lf 3293515))) (node (node (node (lf 4764917767) (lf 9150359763266782461976) (lf 4764917767) (lf 4764917767)) (node (lf 92919941079177) (lf 806234502379896840) (lf 92919941079177) (lf 92919941079177)) (node (lf 7047028807) (lf 8707655913298387664908) (lf 7047028807) (lf 7047028807)) (node (lf 16443416757) (lf 1062946276465541168) (lf 16443416757) (lf 16443416757))) (node (node (lf 117108525670547) (lf 9372026939125384740892) (lf 117108525670547) (lf 117108525670547)) (node (lf 61027123585067) (lf 98417028759584) (lf 61027123585067) (lf 61027123585067)) (node (lf 8120967193) (lf 81371243085844) (lf 8120967193) (lf 8120967193)) (lf 70927023841345)) (node (node (lf 18143888236565) (lf 7084333445201925619756) (lf 18143888236565) (lf 18143888236565)) (node (lf 2023591) (lf 16577790056) (lf 2023591) (lf 2023591)) (node (lf 15638241445) (lf 738678305187987488) (lf 15638241445) (lf 15638241445)) (lf 3326235)) (node (node (lf 6509830169) (lf 8486403099391829803072) (lf 6509830169) (lf 6509830169)) (node (lf 7084401006900703232156) (lf 74774173007880) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 62129856897071) (lf 990882084149657636) (lf 62129856897071) (lf 62129856897071)) (lf 3514795))) (node (node (node (lf 7379454317793297612932) (lf 8855401009271242670104) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8560118009301034123400) (lf 806225706555179020) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 6241787981) (lf 8560280119092047478796) (lf 6241787981) (lf 6241787981)) (node (lf 1153058410315186360) (lf 129749620490310) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 5838725143) (lf 7379472340983537303592) (lf 5838725143) (lf 5838725143)) (node (lf 97318524526761) (lf 1153019921904435236) (lf 97318524526761) (lf 97318524526761)) (node (lf 105180088500219139439820828) (lf 8707583863400931000346) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 141304359002353)) (node (node (lf 33537050976269) (lf 8855337969871575646252) (lf 33537050976269) (lf 33537050976269)) (node (lf 12416524441) (lf 8559919828922833928200) (lf 12416524441) (lf 12416524441)) (node (lf 66527500755045) (lf 8560081971703559094304) (lf 66527500755045) (lf 66527500755045)) (lf 3326251)) (node (node (lf 2885984291) (lf 9372026958916594040896) (lf 2885984291) (lf 2885984291)) (node (lf 12953575583) (lf 990866690986868744) (lf 12953575583) (lf 12953575583)) (node (lf 62129722695761) (lf 1062946276330831914) (lf 62129722695761) (lf 62129722695761)) (lf 3309935)))) (node (node (node (node (lf 548883) (lf 3383707) (lf 548883) (lf 548883)) (node (lf 125906229469349) (lf 9150621005030519259220) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115691323553) (lf 84671790792716) (lf 106115691323553) (lf 106115691323553)) (node (lf 2023669) (lf 15570108458) (lf 2023669) (lf 2023669))) (node (node (lf 5436219405) (lf 8264916049926136627228) (lf 5436219405) (lf 5436219405)) (node (lf 26941055082509) (lf 1153019920293822476) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916693) (lf 8117306064141126238228) (lf 14295916693) (lf 14295916693)) (node (lf 139105067180253) (lf 129749754937424) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 88520954929289) (lf 9371783751342576058408) (lf 88520954929289) (lf 88520954929289)) (node (lf 1466515) (lf 103366106071100) (lf 1466515) (lf 1466515)) (node (lf 70925010313249) (lf 792718204194914330) (lf 70925010313249) (lf 70925010313249)) (lf 3293443)) (node (node (lf 103914386137229) (lf 7084387492795500675124) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723839311931) (lf 84671522357256) (lf 68723839311931) (lf 68723839311931)) (node (lf 132506789388489) (lf 10738319392) (lf 132506789388489) (lf 132506789388489)) (lf 3408193))) (node (node (node (lf 9463472261) (lf 9297870665461944008728) (lf 9463472261) (lf 9463472261)) (node (lf 15503515811) (lf 9150621013826612281444) (lf 15503515811) (lf 15503515811)) (node (lf 15302459524) (lf 846753699786473484) (lf 15302459524) (lf 15302459524)) (node (lf 8389599349) (lf 11811815472) (lf 8389599349) (lf 8389599349))) (node (node (lf 14161191059) (lf 8486511165991677591580) (lf 14161191059) (lf 14161191059)) (node (lf 130304812884133) (lf 98416626024474) (lf 130304812884133) (lf 130304812884133)) (node (lf 6510272585) (lf 8117414150532183326740) (lf 6510272585) (lf 6510272585)) (lf 2089087)) (node (node (lf 85232590831888008332066826) (lf 9150593959243499175976) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1515699) (lf 127555362160720) (lf 1515699) (lf 1515699)) (node (lf 59930162520101) (lf 120956614574106) (lf 59930162520101) (lf 59930162520101)) (lf 3178773)) (node (node (lf 12819112095) (lf 9298239976024551850036) (lf 12819112095) (lf 12819112095)) (node (lf 68723570745373) (lf 738665110377365512) (lf 68723570745373) (lf 68723570745373)) (node (lf 110016824881924623630434348) (lf 96768029491236) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3244369))) (node (node (node (lf 1237127) (lf 8855247886883911794712) (lf 1237127) (lf 1237127)) (node (lf 97318121808009) (lf 98415418064904) (lf 97318121808009) (lf 97318121808009)) (node (lf 5436416009) (lf 990868890010042380) (lf 5436416009) (lf 5436416009)) (node (lf 974935) (lf 120958896275516) (lf 974935) (lf 974935))) (node (node (lf 117110136316053) (lf 7084324430306089467934) (lf 117110136316053) (lf 117110136316053)) (node (lf 1450033) (lf 10738393120) (lf 1450033) (lf 1450033)) (node (lf 6241869851) (lf 8707854076080038838292) (lf 6241869851) (lf 6241869851)) (lf 70927023743073)) (node (node (lf 15944730714125) (lf 8486313016404165951532) (lf 15944730714125) (lf 15944730714125)) (node (lf 8120639541) (lf 127555362209896) (lf 8120639541) (lf 8120639541)) (node (lf 9003074085041039229092) (lf 846764694902751264) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3326241)) (node (node (lf 106113677910169) (lf 9150539929242110165056) (lf 106113677910169) (lf 106113677910169)) (node (lf 9298010295745849426076) (lf 96766150443016) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1974385) (lf 120957285662756) (lf 1974385) (lf 1974385)) (lf 3309929))) (node (node (node (lf 352267) (lf 8855473066865280729112) (lf 352267) (lf 352267)) (node (lf 90068884478223274941366282) (lf 806234502648332300) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6241755149) (lf 9396142092) (lf 6241755149) (lf 6241755149)) (node (lf 8523833403) (lf 15570108486) (lf 8523833403) (lf 8523833403))) (node (node (lf 14429659287) (lf 9297942731852075089960) (lf 14429659287) (lf 14429659287)) (node (lf 132503030849705) (lf 5369126954) (lf 132503030849705) (lf 132503030849705)) (node (lf 105181121531399715324264476) (lf 6936714446720102334490) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (lf 141304224751857)) (node (node (lf 88521223397525) (lf 8855401020266358947884) (lf 88521223397525) (lf 88521223397525)) (node (lf 33539064422427) (lf 5903624711100845686792) (lf 33539064422427) (lf 33539064422427)) (node (lf 66527500755017) (lf 8560136014899087638560) (lf 66527500755017) (lf 66527500755017)) (lf 3424565)) (node (node (lf 1351717) (lf 8855392028460266979400) (lf 1351717) (lf 1351717)) (node (lf 17114325179) (lf 74774173319176) (lf 17114325179) (lf 17114325179)) (node (lf 62129722499121) (lf 12616957994) (lf 62129722499121) (lf 62129722499121)) (lf 3391859)))) (node (node (node (node (lf 1204357) (lf 3277185) (lf 1204357) (lf 1204357)) (node (lf 8412490009117514285188) (lf 8855473100950141190230) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 141300197728417) (lf 8117288045344570212364) (lf 141300197728417) (lf 141300197728417)) (node (lf 2007219) (lf 127550731649066) (lf 2007219) (lf 2007219))) (node (node (lf 5436219425) (lf 8412526031313100505116) (lf 5436219425) (lf 5436219425)) (node (lf 59926672416781) (lf 846775146168942612) (lf 59926672416781) (lf 59926672416781)) (node (lf 16443416725) (lf 846758097832984596) (lf 16443416725) (lf 16443416725)) (node (lf 141304224653533) (lf 129757136912476) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 101715631349897) (lf 8855301938875533361192) (lf 101715631349897) (lf 101715631349897)) (node (lf 64325524299813) (lf 103366106398780) (lf 64325524299813) (lf 64325524299813)) (node (lf 70925010214945) (lf 8707709964190497603610) (lf 70925010214945) (lf 70925010214945)) (lf 3178761)) (node (node (lf 6936696433977169445004) (lf 7896071253637961613364) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 33539064438813) (lf 720650709988802568) (lf 33539064438813) (lf 33539064438813)) (node (lf 132506789159081) (lf 9445777888822361391136) (lf 132506789159081) (lf 132506789159081)) (lf 3162439))) (node (node (node (lf 10000375941) (lf 8486258962213521129496) (lf 10000375941) (lf 10000375941)) (node (lf 22542605918217) (lf 9372063014101892137072) (lf 22542605918217) (lf 22542605918217)) (node (lf 56630687883271) (lf 1044912086343565324) (lf 56630687883271) (lf 56630687883271)) (node (lf 16980582645) (lf 120958090969136) (lf 16980582645) (lf 16980582645))) (node (node (lf 1220629) (lf 9371954881531346681884) (lf 1220629) (lf 1220629)) (node (lf 1062952877965025444) (lf 990890334647713818) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 5839069209) (lf 81369229738004) (lf 5839069209) (lf 5839069209)) (lf 1153061709118619838)) (node (node (lf 102815008792731) (lf 9150611973642008690728) (lf 102815008792731) (lf 102815008792731)) (node (lf 2023609) (lf 135805524607056) (lf 2023609) (lf 2023609)) (node (lf 130307766132963) (lf 129752707727386) (lf 130307766132963) (lf 130307766132963)) (lf 3293461)) (node (node (lf 1318945) (lf 8855301948771138011194) (lf 1318945) (lf 1318945)) (node (lf 103916399665325) (lf 8707601867903835865096) (lf 103916399665325) (lf 103916399665325)) (node (lf 132507057823917) (lf 103365099356196) (lf 132507057823917) (lf 132507057823917)) (lf 3490139))) (node (node (node (lf 79791760605869319544422404) (lf 9150449835259330035736) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 101716705222793) (lf 990866692798906376) (lf 101716705222793) (lf 101716705222793)) (node (lf 15570903176) (lf 76973196492812) (lf 15570903176) (lf 15570903176)) (node (lf 2023639) (lf 127555966140476) (lf 2023639) (lf 2023639))) (node (node (lf 7822230220957885309074) (lf 9298023791147809767454) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4362477615) (lf 846775147242684452) (lf 4362477615) (lf 4362477615)) (node (lf 1810525) (lf 9933013012) (lf 1810525) (lf 1810525)) (lf 70926889590849)) (node (node (lf 51129237069837) (lf 7896071249239915102252) (lf 51129237069837) (lf 51129237069837)) (node (lf 8120639529) (lf 6051162634893771505672) (lf 8120639529) (lf 8120639529)) (node (lf 61029808136231) (lf 1044923081459843104) (lf 61029808136231) (lf 61029808136231)) (lf 3309861)) (node (node (lf 123705863938201) (lf 8486511185782886891584) (lf 123705863938201) (lf 123705863938201)) (node (lf 4362592303) (lf 8707709954294892953608) (lf 4362592303) (lf 4362592303)) (node (lf 62129856946225) (lf 129753378816036) (lf 62129856946225) (lf 62129856946225)) (lf 3244397))) (node (node (node (lf 94568470126724) (lf 6346436651858344083484) (lf 94568470126724) (lf 94568470126724)) (node (lf 1417261) (lf 846775145632071692) (lf 1417261) (lf 1417261)) (node (lf 7584096337) (lf 1062926485256241164) (lf 7584096337) (lf 7584096337)) (node (lf 139654890217658) (lf 14764703824) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 14429708439) (lf 8264952085320225423400) (lf 14429708439) (lf 14429708439)) (node (lf 132504104607917) (lf 2023466) (lf 132504104607917) (lf 132504104607917)) (node (lf 139103053717661) (lf 792718200034115610) (lf 139103053717661) (lf 139103053717661)) (lf 141303956250849)) (node (node (lf 86322065875085) (lf 9371954890327439704108) (lf 86322065875085) (lf 86322065875085)) (node (lf 94905178115550791936065562) (lf 666607516339306504) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 66527500738601) (lf 10737991712) (lf 66527500738601) (lf 66527500738601)) (lf 3506487)) (node (node (lf 55528357437477) (lf 8855473093253559795784) (lf 55528357437477) (lf 55528357437477)) (node (lf 35738222010401) (lf 129751499767816) (lf 35738222010401) (lf 35738222010401)) (node (lf 70926083956785) (lf 120952453644330) (lf 70926083956785) (lf 70926083956785)) (lf 3252619)))) (node (node (node (node (lf 1335443) (lf 1134999473395925003) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 8855473106447699329120) (lf 1368103) (lf 1368103)) (node (lf 7121298999747529801888) (lf 738667307521572876) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 2023603) (lf 8707709976285125509168) (lf 2023603) (lf 2023603))) (node (node (lf 1543675923) (lf 7379562406379015110684) (lf 1543675923) (lf 1543675923)) (node (lf 59927477723149) (lf 990890334245060628) (lf 59927477723149) (lf 59927477723149)) (node (lf 5839052823) (lf 9932455956) (lf 5839052823) (lf 5839052823)) (node (lf 139104664527037) (lf 129757942218856) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 828746454143238280) (lf 8855337967672552390696) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 103915996881045) (lf 129754385449030) (lf 103915996881045) (lf 103915996881045)) (node (lf 140752589652128) (lf 10335338522) (lf 140752589652128) (lf 140752589652128)) (lf 3195149)) (node (node (lf 1302559) (lf 8486403092794760036404) (lf 1302559) (lf 1302559)) (node (lf 35738221977629) (lf 720650712538939400) (lf 35738221977629) (lf 35738221977629)) (node (lf 9150666052578913616040) (lf 90165322530852) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3162443))) (node (node (node (lf 1220741) (lf 7822194189957278826520) (lf 1220741) (lf 1220741)) (node (lf 57728185999397) (lf 806225706286743560) (lf 57728185999397) (lf 57728185999397)) (node (lf 1646665) (lf 792710505600253964) (lf 1646665) (lf 1646665)) (node (lf 16980549845) (lf 11812061232) (lf 16980549845) (lf 16980549845))) (node (node (lf 83418980840616371656237074) (lf 8855473069064303984668) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 8707709976289488437388) (lf 1153019921233346586) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6510256153) (lf 990873288056635412) (lf 6510256153) (lf 6510256153)) (lf 2105473)) (node (node (lf 102265185861787) (lf 9372026945722454507560) (lf 102265185861787) (lf 102265185861787)) (node (lf 1564839) (lf 1062970470351863900) (lf 1564839) (lf 1564839)) (node (lf 134706081112293) (lf 1062934181837635610) (lf 134706081112293) (lf 134706081112293)) (lf 3195163)) (node (node (lf 6509830175) (lf 8486511182484352008250) (lf 6509830175) (lf 6509830175)) (node (lf 106115557073053) (lf 74772159741960) (lf 106115557073053) (lf 106115557073053)) (node (lf 131957302001836) (lf 90165322760228) (lf 131957302001836) (lf 131957302001836)) (lf 3277149))) (node (node (node (lf 110512261243017) (lf 8265096191712208519192) (lf 110512261243017) (lf 110512261243017)) (node (lf 6789194545579406164104) (lf 1112516660436992008) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 745539) (lf 1062926485121794060) (lf 745539) (lf 745539)) (node (lf 1153058410315284712) (lf 1044938475025793084) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1237015) (lf 6420241649148895789096) (lf 1237015) (lf 1237015)) (node (lf 7583703085) (lf 990890335318802468) (lf 7583703085) (lf 7583703085)) (node (lf 68725718605853) (lf 6936696432321592819738) (lf 68725718605853) (lf 68725718605853)) (lf 70926621089857)) (node (node (lf 51129505521685) (lf 9298023798844391161900) (lf 51129505521685) (lf 51129505521685)) (node (lf 16711622837) (lf 630578719320277000) (lf 16711622837) (lf 16711622837)) (node (lf 135255501365414) (lf 6936768493214165762080) (lf 135255501365414) (lf 135255501365414)) (lf 3195179)) (node (node (lf 1008911880453079196) (lf 9371954901322555981888) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 4228341791) (lf 1044909887320539144) (lf 4228341791) (lf 4228341791)) (node (lf 70926084202577) (lf 96761721258026) (lf 70926084202577) (lf 70926084202577)) (lf 3162479))) (node (node (node (lf 94568470126724) (lf 7379454319987958022172) (lf 94568470126724) (lf 94568470126724)) (node (lf 59926672416811) (lf 990890333708189708) (lf 59926672416811) (lf 59926672416811)) (node (lf 14430134419) (lf 6936696429023057936404) (lf 14430134419) (lf 14430134419)) (node (lf 70926889492573) (lf 1153042459476590672) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 18143619751945) (lf 9371756729744811786280) (lf 18143619751945) (lf 18143619751945)) (node (lf 1080969475564863656) (lf 140749501890602) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 138553499295900) (lf 10335109146) (lf 138553499295900) (lf 138553499295900)) (lf 9482770506747171700928)) (node (node (lf 121506572230797) (lf 9298239971626505338924) (lf 121506572230797) (lf 121506572230797)) (node (lf 855787295844221082) (lf 8559955857719852957704) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 66527500509225) (lf 1062937480238071840) (lf 66527500509225) (lf 66527500509225)) (lf 3440955)) (node (node (lf 88255274414894044026257412) (lf 9298276015816687157320) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 70922862469153) (lf 6051198665889813790732) (lf 70922862469153) (lf 70922862469153)) (node (lf 141303419347121) (lf 120952453726250) (lf 141303419347121) (lf 141303419347121)) (lf 3449251))))))
set_option maxRecDepth 524288 in
private def p22856 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2004396470790021c1a3d2c8010fbd18363fa860c8f471fcc30647a18fe2183226ac7b709a911963d284648f3f1e8c23247778f4211923bac7a708c91cb63cf8464865b1ddc196470d8eea0cb2054c72d0151004e38680128e131c2400947138e26004a387c70f00251c2e38580128e0f1c1c00944a38ca23c3223fc47f09451ade32986b686d30da478042318caa08c2494c6551d950d5e1ab8ee49243194476448638ca224a235ec65110c508ae32a822a8d6b194c35a438586160e1235dc6530d79199632886648cc31944330465f8ca2197a30fc6530d7502d618780b4864b0c2419245618caa15822adc6550ab5157e32a855e83db0c340f644a18cae1282253c657094d157630f855c8b27164c49045598c921562782c06b029e028478280748fcf0104248854d0865013e0888f6504ae0924790804f03b508ce1648232881f06a409e81df003602c4207841901060b241a547c58f8a1f9a7c3c5390a8a18b27c2c4571e493e0e22b842e9f0301ac2d1828b1e393dfe0d4813c83e3015c0f880ba809f3c8420782ed0696013c04147ef82221fbc06a4f7d8aa616023f7c01b00c11dce0c5821d805e01e210ac32d0c1a1fbc3b94019843a006410a4f7b83620d2a7bccf310b613dde0438b9e9eeb09741a54f738eca1d127b8c02d1edf0c540604779865a1e543bc473f90061cfa617cc2f02b205946714c2f9af2052c6924b13852e30ba38fc8030e3d01a6024806896232c44589834a9edb01042174c2f84fe30ba1c1c30b07053dae7b58c6502b2303a7b5c15502da34ba7b4c1a91db13d9e34385ae9ecb012401880609ec7196c63549238ca2248a1c0c30b0701129632b84a48f931ffc3e44859803a085a3a5c7c70e9506e646b81b910b13d8622a8f249ebf02445f44f5d8a5616b27adc0eb1e453d662738f578f761eb23eac7d510061eb27aac7190e63200c3984f538682107a7a8c22705993d3e01f84328e671fdc3994f4d809200bc032474f8f161d3a770c6571dc13d2e05080ba9e9319cc1c04f478e7a1f4a78ac90d071223f23aec0571e2a1d727a2c363083d3d0e76387d29e83044403147898fca1e22393c78b0e4d1d363f2874c9e7f1d7440087688f77200c3dd4f3d82ca13aa79dc03b0a8e10ba79cc18b00f1157619d86290ab93cde0c681e28e871f943a14f35806a019a799c2a105f13cc63ed87c09e5f0c3c18680209d4f3a9c2d74f2d8a0a144c6c24f2b8a0a3192794cf271e52141474d4f299d0e3c9e28885071ced3c9601f849308593c8e032806306ce0472790c1ad035e0d2a78fc035085d3c76238802900ea3a9c2d647db8f8a1f6a78dc0410861128e07984a29de3194c1f78ef08d73194c35c4f19815a00821bfc30b06fd3c5e247862c9e2b200438b47a98f521192789c7270f161eca1bfc3ed06fd198e32886628e371fdc38d46678ca2199a788c48309f13bde1b08060901b3bdc4064f0f90061f52760c6511d813c361b58ec086eb0c0c1ba4f0b8f1a3c26407880c9e0f1e5c3e94f05825e1cf438e476f8ffe1dba3bdc80f0ef53c0e3f6831a9e0319442c986609dff17dc2f685e11d1d190632083269dfb2a240448a5c9df716dc15e431b86020c6a77cc6530ce21ad21dec309077a0d6432083249def203c3fc4ef58f221ff63ff87fc86530c241944ef386120d6419247ed8eda1fea38ac7150fda18323b6c8090ed93bc633a86b88eb71ffc3ad42318462157a39dc73b0ffe1e42777c62506953bb632983f10d750c8e1848322864f0c241934de79dd6379c14e8c2c9dd70a0c1428c469dd30a7c6ee437386060dca773cdb118420a2c6cc487d88e20a2c2d185ae8d6f19c435b473581d2047a119c1e904651ab63f2873486430c2419046a98d5a1844354439390fa23d41c989009dcb0d541a788f49dc7195c0778ee188f6128a490c6510c72218a489c30b06fd24463288ee087af0f5c2048771865a1dc43c645298ca22482117c655045e14a42ae44279232244c25589108247184431184988237048c19a811a8847109c19884229d63119403a8eb10f3d3b861b4863b0cc93b7e4ef8a270dbe28aa76ec9e3146a1b1c51b4edb830e124c27d4ed9815a04f276bc18b1dab00ec03c4ed383061f3a768c0cd0f9f00dc03c47118e221f3a767c2b1007201ea766c037032201e2494c3650ccd249e01d842e90db19444364925807601ea436c3690ccd21a63ea88030f9509a6151807a845708ac2af426384c60ccc134486386d2199242fc85f10c621a4254886c92470dac333492186d61992432c865125224bc254892490cb219449384ab1245219625884bd1241217e42e88650956217a42ec4b1097a2172765c5250ab93b2631c865e84df01bc1374ec790021d72762c7230f7f1f943df47658e221d923abc7c50ead1d7e401875e9d871694161826e9d8318dc331425b84b6019275fc06500c63af61b382609d770d8c21247ef90121fba3cbc8010f2d3ae62eb85ac9d6f168c2d64771901e1dc275ac24f00c93ace3ae8eb190021c72757c25500c93ab62a989649d57152c2df4ea9821e0d2a39ec8010e793a9e3ed87c50e49286639087538fee1d4a064c5330b59031606280c900410e0e1f78675070524ee1b181d5023915d650c8a330aea24ea50cc5650ad224f22acc64d0c9e2862105c5230ab1080e101820b0041) (ReplayFast.packedGroup 6 0x1bc5ba8bd31daa2f5c2828467091205140b885a3170e133c7c641f1a092115c72681f108ce11a4134803b1abe35ac6b882ab0a8217f4291c07f086613dc2e2426984d23b5c70d42699dae40ea0f8d04903e23b4c6b641f1a09239340f88cad1ad23b5c0128e491daa1414244814502e2040c8008d1083e341247268045085210fc01d8ed5124a09dc6cd806f03e2357c5618ac518fe09a415580250206350c6b881e70b462aac65184790f5a1eac3d78f0f0ebe1c243bb87970e3616b42d7827304de028c04f843d00ae148c29a866b04460f747b44ca3828a10a42828d6b02fe337c05087090e0e1e643979014955717546b941f19daa051401d8ed702e2406c72987ad0f561ebc3988caf03e2328c6818025020612247f541f1808a1e5c21d849d0c9e10f476a8171124a09dc0a2803b08523ecc1348d19155632cc8208d17004a040c0f84aab8ebe3c3c03785a30b5a16bc3bb85230c6619ac2678cef15563fdc8034caf808a10a46578e1b1a26009408181f104d236d280dced70a0a393a729ced502e23b5c0a284791ca634646518d03004a040c2449001899e02848004d199daa05c40a2804508523ecc68c8cb32082345c012810320a134662d185d5196a040c2448d19004a406a729ce1b1f66394c2ea8e549b3705140228429192e353c6cd8f39004a040c0b88ded19f21414828c489099e07c43de84e6a09f19442cd504d8bfa16fa825c541100541268248bd4877b17f42a085c504a2412c1de8018a097094415282fea02b10ec80a84b30179412672690478112312a822c0410a8e10ca821c1030179410601d892504d20aac6dd503f8e5a1eaa81ec0a1099e3e4a81cc285207140ee7d98e52a07311a42f385a30a6616b481a8ddd8eb21f723cfc85d0b421e7a6cdcddd04d2366a7f7c54b1fdd40de2a58f82a06b079c0fe50338f361eba818c4cf0eed40be16082709f573eac099502d8b4609fc2d687db0ee940ae11681eca053168c396479f8f361e7a7f0c4551fc1409e0bb8ed4a04b168c13f826ea047168c1375021805e407e0bf8078a03b0d3c32441f1814201b438d873303e21c2a2c5c58b04551dc6155807a88071dc4201501b80da028426780bd0e721ea280cc53b0a9218b280bcfa708653d6e7ad8062a02b12ec254843aa02705fc76a50118a8e0862807c7430025403601d8268a01700c4249880301aa036c3228115064506ce3938074836306c40d987ff20130d2c08a8f6481ef03dc2534eb98b423ae2803c1e70b4609cc137872d07ba13341ba4f7584963dd2802c0ad004207a41a581b30596020a801c35d064940062738fff817a3ff639c87c29ff701244034eb58066012475a4ff982f602b40a0412181b606c40904207840e00827fbc7830c193fd619881b49fe716941374f7b83663dea7f8c0ad1db214040a081b30f293fbe15280189fdb007410c4fe989123fa2400c17b10013fae05080bc9fd3040405e44958d3a12542804fe79f9618b27f2c54b100504861ae81209fc71d943874fcd8c7a3f327f0c5411e3d3f7e1ad83229fbb154c4bc4fdb8aa610e27ecc64506513f5e2ff8fd58d2e17027e9c0350a960a9412784330032085c323801d00c2044408b83249fa316943bb4fcf8b7e170c34b860a9f9b0d7c3314fcb815e12027e4c01f042d3ea62a58f6c81bb0a947d440d781ba005c06b4fc787d61e527cfc14f1f3d3f163b287369f87154c22389649f8317343f087e30ebe1e6c32e8fbf801210f27dec049039a06bc0d68fbb8ffe01827dcc6970b753ede08180569f6b0d6c32383249f670aac4924fb18082152c21946758ce21aea1f7c3ef0cea1aea7d7c45712c93eb6017807a9f571d0c2324ea9822e3aa27d4c5fd0a8616fa0fbc58503ee16027d3c48301793e963cb87169f4711f405a4fa18fb61c3a07ac0a102a604ba078c0f101ea00827cfc0a1025d3e7601b80769f3711b433f85ed0b653e660f3826e9f2f10b4321c6430a9d3e56236867f0bda16ba7c9c5a303ce1c4c3d44f918f521d9c389826f00860b040414f8f902609ba7c6c72d1f171ee427348138ece1ea23c5c78b10253e2613b89249ed3183411e87789e93171c21e4f1d899e04c2786c169005201d22a6c53d0a9a18b2782c00d03f93c0608787fe9dd7137c2d74ec98e7a133c764812e9dcb1c344094ecb8e7a133c0998ec9801e1cb2761c4cf16270284099485d8aa610f240bc43d101f17343e2879c900f00cc40348098d5e172a403c24f00c1200e01f84930865042e08581130695200605680d48fff092412b834a8fef094417f47f58b4210a439647f380d63c723f8c0291e091f9614a8b128fbf09e477547c7898e2172136c06f04d909ce037827284171934105427580de09d2138c06f04e119760378ec28c93192432e46b38c961aca358c64b0d610dde1818376825b01b4096413380da04ca098c06d026110e62148438887b10a421e412f80da04ba18cc301063110ee214843a80eb01ac03a47a182de3da23cac30b1e9102a63ca80a88f071e543c1478b8ffe1e82386c7ff0e191c4e3c587128ecf1e2c3b347598f161d623a3c78b0e8d1ce63c587388eef200c3bb470990061c2226ac7c709a91cae3e3872a8f9b2024403477d90121df23a4c80f0e911ede3f288168e171fdc38547b58fee1f323d3c7f70f691e6e3fb879a8e5b)) (q (ReplayFast.packedGroup 6 0xa547b350fb8d0216ba87cc36900413ade13f8eb6a1e7133c8794aab8b42175c55550f780de168c0f3872d0ea207fa87ac00d018143ce0a684e6a1e303ac058813ca1df41243d550ed812e30f2875c14b200d034e056817901a543a60c0813ea1cf0b0c2e64211809200cc79742078422081a7e4c0171f914396184830d0435438e14382991b3d43866e38e7d1fe637fa86fc31f030a437620983d0a1b706a409f50d98bbe144423c50d78b4a1d7c3bb81292169435616581af0105434e2678b8ea1a3106412c82fea19f04447b250cd8552432e35185bca193142c6c85071855241c27f9c1e71fe5431e2ed8478863b093418e50c5899e349a861c30f0616050274dc5171d35094e1298060a18302b40bc803d063e036a7a0c0491e8142fe32d84caa17b1d9c3d9431d863a006285dc6450645413e32a904e95df061408581da8b2b165417f4adb95b62bbc1418302917b1d9445e50b9821a3d9285bc0eb0239421618f80189d970564765502d853e40b2100c02d040108861a882209d9301b4764507f9df242127b9c27b1ee541262348d6a9fa301bc7e847ed869e1fb222fc4cf20910046008845e87af0a5c1eb45b3852e16ca054c3070151082e2b2820aa07700c481d4f0d87b641fa50ac51914293b0e2378f0c8caf054c761447f807610b2076c35d01d90da632b847e860b18e41b4430386060c1485ac5a504e542ce20982fea16305d427f50af84aa01a278dc5471e351c4e38987b2a15b1ab400950ab8e721eca854c17b1db1429e2228f68a14b060428050a382e60de40d5813a9e03428c0318f0100c9428e026804b1d521ffc03450a1856601ea84fc18f04393d060188f40a13b04444034eaf80663aba84dc36b0cc54266024825b806a115412d47ef80621fba84bc48909cd42560b88ed48e2b1c5440286889fd7051c7f55091804e424232fc63b0cbd1e7e225879ea12714ac0f88926a123090481c508f807e3e0a846c47b0941422e221885ca113112c42e4ec180ca16447c647ed9d821fb442f4fab80da0dbc2d28faaa10f02b409d50858c3e3bc41f483cca10719b434442238c8e033c801420b8446171c105463d87c218f218dc63506353b0631883188de31bc41b28ec09f43168c0f38fa10b59420614e828b1b3d18de31b865ea0ff1b1c352c6690d65048e09186a4a0fb1a8c15483d0a07b00b481e507b8c7214a2136cec70e7a09c41368463001a04ca3fbc6010fed41e634487cd0ff5286650c81fe864f1a6c27f420f86b6191410783268c7b19bc359435f8c7a0d7c332507786be18f4191507585820bf2839c3eb122541c635185c0a0df0a2c836c47100e941ae31d8528a0d3248c43680689ee7133c1b790491ee632b2833c345059941964918060a0c700bc820407f832a01fa830c1e70cb91a86350862ca0bf14a40f1407f807201fa82ec039055a01ea03fc2ad00fd3cde1fd8f36995b1694656505b8dea078a3f4c35d064109be2d281e7050617343f4826e839b012410e81cd0105416628984789d9701b41b785a51d9506ee09681bb07613d5e7ab84eaa07f0a6403a4859a07e11e200ac01510b1203e4078f68a0af17343f4c7670fd11496292855aa0ab015c7aa80ba9f4b3e9402b4f218092095c1248f2101053cde34183b288c3104c79b445f88be003c230904906de414e3a290518eca09ca824c36f02b204ca0d3c0b1034e04f2820c18900ed40ee055810d01b140de01a8430a05b1a1c2d08d10a03b0d74067811ea0370f04354500780da168c144836f08ca1dd43a18765026600346575001856601f2097c4cf029a04ba7fbc7d50b593e3622a8f1e9ed3011421e4f178cf216a2240c0b3090118fe31f84989dd31a642de44118822093417f421586e20852753c03b0865394e00a8fec9c3f007c10c4e1b9fda01826ddc03508651a96278863f0d4936a60ca807e9b371534505c0410865258e56e8095148d25565748af1012a292223bc30b0612282a239c47312e611d44b1447388e611dc4b34953831a0f324a5c94b12be25441c489549297252c4a983951299252e1c783a112952276037902c8b670a2c77440ed819e2272074c0ed01d200822d5c5ab08b616ca611c187092600fc06d4a15831a1a6c27e4a0b831a105c34d83ca941308ec49a420184760c5410048bd8e4a01d2079c0f300410c9610c861306492276323832687af0a7c14e8da885a70b4c70f82991b610b4e149828f1b750886169822107ad225e45e8897072a2272502c29705220a54611485f8c6240723e3c77b1009034e01e80d288a7111c226845317b112fe42f87c7097e12cc2568a0a897f282425f8a148f8f13043e384b9140935ae2d0872c844f018c03282271d7935a601787709abf1ee427545c582fe01e427f80170282171409e4d43832a3466153807c9a2f0d9c1324d1188e23a9c03a4d0382ea04f2677c04900c503d626780f499671c7403a4113822610640f14caf8b4609ca21dc045087508b60108f2f045a0d2a358c3e30d61007600a801d043532b616182709947164c488843098ff0f6c2024bcb808240da3cfc4290f3d2b162c187110f392b0e28585df08f12aae39687d30b5d17161f68794881f05d420741f183e22f52291c4971e2d09a62fe803b0556150429141f19c9a024c726904903e22f445e58bbb173610a47698ed71f66) (q (ReplayFast.packedGroup 6 0x1d9438887970e661d347f98fdb10ba0b14003804707b6173c2ec8fe91a810f6e2e5810107b602f432d84830b0214ac6dd44039a06116c2378e630aa60b0470081e71f321d843af87530fc217342e785d9198200ac6a043db8c9604048ce80bb017a0c0418984a903960f6c2014d419d0639dc743869720e1340e6bd82c1005638042d28f990eca1c9489a807499c3338417582f111a206f44ac4ce192f2236c17481bd13c130462d290571fe5070e84c8ce103863044614828b011a3502608d081184d070e13b8049053a0a1461b85d10a6630cc23481c3010630c42218553182200d440382350b061c44600c7b120b1201e030880705f107d601a8f5a838711a429985d1050a0a741608c31180230442218553005a44bc3f087e30f8a1cc43cd87b50f6221746818479000e07d40e381c3017533866708dc91852468e0468d4899c3168484c8049234e08d412b82490456468c2e88533235611a42d687d30fae1f7476387970ea61ed439391ad01063dec6708c511a07110c6814ce1805601d40fe8ce10012422a8d6c2c105ce0bbc7cc8fdd186202346a851aba34614cc2e89099234e08d42d08c5b005611c42d687d70ea640d470051a3a132468c8d4d0991d01469e01a804900ca10fc8d285d10a66469c23491450fa61f5c3ed87970f6a1ec486391a90a2630628d4c7b1218e02346bb85531fb612c42c051a798b614cc2e885a1005611c42d687dd0e4e01d489a8d7aa34b3a048d1d18518d546862418dba8c47188c35341cd9d520b240e6519d805a05748ce519fa17a11e28cec315017503be07784a6a337079c85a505386de079c2d2828120a62c4a8ccc04921aa3aa4164918aa0e341c42dd8e4d0a56465e18a81fe9433059c18a8a1900e946563ea914480ef0a9c03b5193850a40d2116c2cb04594646017833d06923c84173807a94d729ac534834a94e729cc538834aa31f00cc8b6518d94e20a0453b5165986a0a046254fdd8bb63f726f8c6ad0ea936e608e806085fb0124165808307ce0bf26d1cdf11b460a1c6dc515183c2076c2df8503028a173c8a8514b8352459202ec05d2295462e0248083039e0bf2804d0b9201145be154916ea31302040a151879c020a0c6e442fb855217fc17d5185811a362a8c1c0490106073c17c5181925a06a40f0851b22fe050c308867307de1af437f517f828604f40b98380a2df17fc8b746a1853a16842e887f28d271a4c35050e3a102438a74dc50d1d35143e2878e7699c333840ad814918f122d645188b50d8e22da670cce1029e3202777c6191ddd456e1d08890a17f012404182fd100f03ac246c363023902be24680af01a904b60968131001a118c13943118a2242fa00ac24f002a0064403831122b5438e6e582831c09433626784ec9be30a0c14c8df0a167063420982a90d460f44866820f21653f9e1a2833302390ef615283bc912b438c726426b84d61c22347c3a11129128e25186f103c5125624a85010d1e3f9a099c133001a09ca8bec4f10b7545ee15485be8f2b43343ca85ba9dd30aa47745179972a0a0c5cb43b98772036a865c69b07a11a2e345862c8cf717f486543718cf60dc41d95177a22e1f5486c40d9861e036289fc193227d45d61b590b6a2e7056c03a517182f23b628b7c41505fd45b6184830d04251fde20a87f6a2d70a7c1458bbaa09f090481a4359a09e08641848358a2d30a840c08fc902790bee20a82faa2cf06a40a1516582e6076a8b1c41d0c020bf28b0c16d02aa34928aec6bf22ba179474551178d02445a18ec2a106393cce2098f328c830f3432083c6a2bf19fc88b515d8ba2174c7464a5f8f7e13b252eca5f14ba0d2a8adc0fd018545662d085d30b51455e23184e4a2ab174c2d0868102ce34428a9c5110bd611e28a8c0751e273c4c23c51178ba6445a842c2a12109453e3d68f0f228d450e2099142a29b3c4c03a514b9e5e3aa28a4c1e301d6077a86fc2a121bd451e2d085d50b5d45162d085d50b593ac62678eb0a2870a8417f502d82da40b2659c36f02aa09b4659503b8c9619342e540d3863e034a7f8c17b1fe111ee0438be881f703ec055c4a10c2a11ec055903b030a0c8a89fc4fb227e14028a0c36f04d944fe34d8520a27b02145e644fd830e13f289dc17521b544e60b4867f1a213dde0458f768bd3175c2f48e8aa26f07ac01040d98612036289ac15b1981447605180a1223944ce044808d17310d661ac834a9b4b0a3c13e8da4a08300e482051318206054c05e4cad86de32b2897c5a10b9944b679885aaa2571f5423c5041855a4102894c06d099e2aaa104c20901ad3e3e16185a503ce3e3a7bacf751d5201a2814c06f2051340e2a98582925b06a46814253925a0b844ec41178066045c129512788f244963ea85aa9e97133c803414b829603fc18a8f4aa243120c890512387f6360a890c15d0179447e2d0877687d30fa430f511d89aa1e8a88dc36f2169444e0369112a2331a1c88bc5a10b5d44562818478a227133c82450efa1de11e2833c34120cd44460be82b6a21f0c241868218a21b065415b50e78aa6439a885c0971c5101de0c78076815700c408680ab01a905060bc814081f7043405580faa21314944fb51078b460a147cc5105899e056480351038bce17547225101899e43aa752c5e30bea3a9287fc3eb0599439e2d290e6a1fb) (ReplayFast.packedGroup 6 0xa641ec835308021cec08440478092038c86a80351e0210fc84c81c3041e06dc02982cf082a316c25480831e423ef40308ea92332073c0e89183043e09dc0238c6d0bfe0aa42dc861f18e2312c181c4ff0a223dac45a40478bb6154c2d085330b5a1f4c3eb8ec70f2e1e943da885d0b9a40ec2c18c35008e0b1c11f809906061c32254c5db00924354780843f0aa60b041648c351d5216947dd80610b9a06b417687c503c21ec488a44158092038c86a8f01087e154c84c841501060b24754855f00c208d417382ed05de078428184090bb6431c43787b10f561c443cb858509723f6a204c1e1036e014c1678409112a1344871440990862564468897901360f641a985d90e561e4c2044415805a012407190d51e0210fc84c81c3035a3ef43ff8fbb01fa3aa48cc81cf03a20b242e782f904ee105435087150142053c03a871d0e421c7c3cb87330f5a3f6c05e84a908f11c5669b85ff055216e430f8d3b1a2a14440b388b48d43154c2c0c5a10a6616b43e987d70fb61e5c3da87b11fb616042588478882b105474185ff055216e42db892312261fa47268167062a225c43c85771135105629986a107b7053c693420fa1323754107804901c6435484c803523520f6c04182c105923aa403082e705da0bbc0ed81e1028a1c5420a8cd28e2b11ac2338c7318ce193e27a85c0882b1054327828318d5193e61b8e151b4613462e090b30d32146a20ac02d18d601d439287651fe6383a1edc04921aa070c0cf81ad1f7a1ffc7dd8ea92332073c0e882c905f2334c1ed846b08ce31cc63384038b7213fa1edc2771d3e31ac69a85b90fe213fc2678e94841f42646ea820f0baa46a2107c04901c6435401a8f01087e42648d48469041e020c16082c91d52018417681e10a0611e43d6875f220e383a107d09901c600d40e191a90b4e012486a819f035a1ffc7dd8ea92332073c164860305f21afc13b82bd070e334c23485a1005a2d146358b431a6a053c3f887f31a2219ac26884cf0a6a14bc38a41c3809243540d4808305923aa47dd806101620bb4177918081c7038c0e18d692132083c2018dcb1a9a176c6e2855307b5100e10785d10b42038c0e1802f2132249413b84031b7e35146458469089a144c08084790f5a1ebc78787a70b5a14ac21984830996159c1ed44038386083c07190990aa617441ed8d48841f038c84c8dd481c7038c0e18d69041e39c2180c31506de264a107d0990386038c73785330ba216840178049041e020c2018061046a0c046ba8d51190200b481c4301924a0a9c017804900c2095c19082f5046a17441808e63207200b465d4301993210546f5420f924a09dc1608df9220e3b1c3e985ad08d2398a071c1c32132083c07185531ad20c041ed8d8c8603176c74140e38ba2154c49282a704ee00bc038804900a60b3c1ed8d5518220b1c16282c10106192c20180f700c2095c17982f5064227844378a17135202641a980e30c9e0c04386c70d0e510f6e492802f00920f6c041864b0806018417982f513c2071443743db924a09dc017804905920b9c2af806108063382107c1c31ad2426474f90991b16070c49282a7005e4264024820f0106100c030825705ea0c841ed8cd31cae10560808315109d100e76a802f216e03ac1998331036a408409a802103da189c3098527093210ca107c2c105ce3d3421f820f07b71754740420f9c1e441c3b287b11d0211a482c41c387b630a41ed81c318a107d632d8a2283870f6c10781c32132100c60c8c5b18d609dc63680490106176c2a98513180e00d40fa8101100e192c02f886f10d617fc2904403a132070c10783db18320b242af82c118b631ac63684430bb6154c61a85a5050217343f187b503ee301c01681c18886176c2a985a50b9a1f8c3cd885d000e3f6c3f087310202196c2558c4b18e202f42ff8415038227821edc40323460f6a201c20f08060f6a3aac5211b22196c2888a2088070a0c0468d5487b7461c107c20f1852083c628820f1832083c60383db2132070c01a820f190e31ac02485db0886154c3aa8d0308ce020c32585530092020c289810118da319420182a918960c546a0825700be0c844264d418092020c03090b7217e0d742ff852113451d56032822b0ea9340e02480830c96301c60c85530886144c08090c718da1eb43d587310f2e2174003919d18960bec154852112e1321e6358c510582176c2a98c111869083e1ed91a307b6083c0468d768eab27dc17a8964841f42640e183db041e461423585db011a154c0248083006a192c6c68d5503ce1d542908d910cb614444b88a1f14420bd48324755990a00ac2ff82fb1ada059c18a8a19117e26a4295819d06521244219420f8582083c2ed8553011a30446aa420f805611ac0468d93190e355c2d28f9908821d9439287b100ea43640a281671b2e35bc2ff8699055245bc7748415041e0f421edcc5b1b920f6c73144039eb6201c7eb805f0a4221021edcd7b038646a402490990806020c01a83db08de38043258cc103ce00d402480831eb610fc2a9802b02b63a0c0808d030d7e17fc17d8d411c9a1d443aa83150f2e1ab405d800710b9340e74385210cb6145443591751441192e115855f00c20ccc85b43db806a01240418f5b087e067c7008cc103ce16942a9802b059e056c03a87250e3a1c8439187570f8a)))) (q (q (ReplayFast.packedGroup 6 0x110c234822d1c2506b604d804f041d04260468d8e8137011c08481ad18de012486a809a835b0424024825b008e06b46498cdb1816331c64484431ad2249466e8ca104ee11a40f041ad8212011c0d68e8508d207de6378d691d4506b608480471bb206b474281f70092096c2208c6f1ad2249413b82a71d46079c01685a30492095c6ca8d730a66179c18a81ff1bba16b212bc0a103ce144c080822d1cbe0dbc8ce8fc5195d09266748d3d03c3144c0f0423f862a0dbc449422d850a07820fbc04904b634040508c3b1ad2249470c8d5b1c2e0a9c22185e71be6070e289810108f242ac8ce41ad8092096c6378e851d4235a4492902108863a8c70982771e5a0782084c047041e335c0238dd9008e04242358e84821300a402490d5006a3c0421f825b0386011c7428e131a720a0c0a780750e4a1c7439087570eca1cf4399810901060b041648cb3220e3aa472d8ea300c2104c1549151046a07da084c0a1009243540cf8fbd035a03d47dd8e9901fa0744084420f808e363c0468e8483ef14ac81a41e18b4614cc2f38ff708f105de1418e06808f01240238081806a3cba023c0470062013c0408ecd1ad201dc0f08ed5124a05dc13b8e6303ee35dc7358e711bf2347c72584cf002243aa0fbc46908ce39b20f0c047010235a4766804f00923b5412d8925213e05dc13b80cd087e078479681f708d2119c74b41f783ee083c74f8e111d2e39648638ecb0f55083e21485d508f21eb43d58f0f2226451474a85331b9d07de69a8cf51a6e431c299919483c310a47268d7b1d0638046938e7701f7133c23690ea819b3b540188063019a11fa040c047009e02046288d77011a398a06fc1550399013e018804921aa433c02787ff04ae3ef407d40818092096c06f8429234a078462d8c19181e110c289808118ca119c26790c70f5a3f4461a408183c2316c06f804904b646942218553008e200c2958c5b0bb6303c6148081186a08d40f3858301c61f2c8b28c4b0ebe446a0f0c0df0092096c8d2855303c235246728d7b005611ac2ed8443041e3cb46c290c7099e055c3d687b10f561c7c3dd87110f2e01d427381f7043f12ac7ed420f808e037c024825b234a07846bd84430bb6154c401852b1a9200ac0408d55046a0a0c81a85830eb21f420f0c08d01be349c0a48dc90056037c693806b0852461c70085a503c239dc2378eb083c3079c0238803010214ac11a903501c61d447268ec722350736015903e8103200c02490b901c6020404181b185920b2c8044081836a0f9c04082fd1df60be2071c493227d037e024825b0852011c01880ad004208bc06f8f652172019408a822d087e020c0d8821f01de038c0e6851d18b631ac5428a81185230d46328f2d0bb6154c03785a508ce284c495898d218e127c11f82c70f5a1ec43bc87770f8a205426685cb0d661afc32d8923144107360358049008e00c4056802101be3d9408a90b9045a020c032843f01fa096c117842901de038c28e81cd0aa607846a48d551af62b2c5678d8500560a0c2d2846b0bb63cb41378a1f08f2284c495897105ee1eb43d7849f13ae1c7c3bb87a7044201d426e831083c31474046819f01fa461c6e48e77005611bc0b1850900ea22bc39180cb02f204dc3a689a31c9a26fc1c481ca839b461474040e3892644fc7f840df8492095c0188049015a3dec04191890596008476c81ed02f218841c040478092038c86a8047013700bc04d81cd00c1026e02490d523221ffa023c0471976011c6e1804701c6012473180df08d211ac233803518aa313c0f080831e423ef404d806083c3012486a82c91d523eec03081ad05ce0bb417781db0c9e078206fc20f008e398c628802d0092038c86a80df01063c840cf81ad035200d47dd8fbd01fa460c0e882771a3e02840a787f100ea133c39083031cd5037e016804901c643541648ea9006a3c047dd8061087e06b417681db03c2051428190c70f5a1c7c03a82831bf1026e8cc918303a2100a023c0471922011c04d80df08d630a206fc09b008e083c0719099009200d40e180df01063c840cf8fbd00c203f48c181d104ee30a40148cf50142053c3f88075099e1c846e783038e6604267d384fa81bf110c2ed85530092038c86a82c105923aa47dd8061035a0bb40f08503218e1ec43e285cd0b4a368204dcdc9008f011c04d80df08d6301a06fccc10137011c01a820f0aa6012407190d5036e426402982cf0136037c2ed846908ce04247dd8061035a08ac79082e705da0bbc46d8fdd13c221bc61a828101320f641a984010e561e4a084c04921aa3c0402f8ea923320b2404191831f7a0744636840318c9037e1078035008e316c04dc45b08b2426407181c30aa6012486a847108d611bc04d8fbb00c206b41158f2105ce0bb41778408813700b402490d51e0210fc2a981b700a60b3c07e805f1d52466410f82c90b9e020c8c1819f1f7a074406f80a1029e3e7c04d87450e821cac3e287650e661e6c2e685cb20762b6c05d8fdb07c60c4c24f832c81bf34ac2018d24808f42640718035041e011c603804921aa3c0421f81c31982037c0418f211f7a01848cc81cf03a2460c13b810919aa17fc15485b90c3e33641818cb08213176c35040df8bb6154c02490d5036e014c16782c91d52157c7dd806101be06b417382ed05de236c7ee89e110de) (q (ReplayFast.packedGroup 6 0x7e60428c5a8027009c0f38fa10e12004c38c86ad00ae07e405d42338652191483b832906420d6c2cd86130666158210ac2330429095e00a8ba2849314147898ec2846708cc0e1c01516c9002e14d84690baa10a42208513038611e400587ad1e1e447c8a391450cd61a14297911c846700540468ba284430aa42a0867a842b00545f4420f81420dbc3858761233506c614081b083ef05146a1817f1c9a2e2c0f4c28103770c54050836f23361d843b187330e861e240dd919c83c3133c1b787a90ece466a0e8d0ad2339073e8808cf28397079c2d087db0eae1d942d881ff072a466a0e0cbc117a62e340d8c36f2335056e022879e829306cc3ee411588da457a086c5530ba2112c1208533158a3da2084c44b008a09047d2885c818f217478385ac814720ac3f4888a813f11b4037903c81370c540f3806f005a1cdc39787570eca1c1c0ff81fb220e42d4051809f0a5e14d411b823d058e0852027c16b008f1a1c2774015802a2d2c00a8047201a31bc04d804f002a042204dce85002b005458e8015018e2d24023824f0136012484e80150c3a186430783431f620a942a58fd309323f2420986a3125a0e144a940c7808e00548068a870092096c06385d50b4e011c127809b1ff6427400a86530ca23ad421f810d0aa62bdc145805d0582020c8c581a903a2073c30187010cf221f43e987dd0f2e1c9c42e800120de2a840a78ab8821b012412d8b470029031e596801481370054023900d150e005404d8b2c80bb16842e687e10fc61d7c3cd8fbf2045005600a804f808e3fec024909d022e435412780331d6a096c02e8233059207a4292855b1e660c9200ac015008e403460c8047201a00546288149008e40340248081002a093c7fd804f021a04540d88083036a31b41f382a505f1013e0a48047201a012400a824f0066056c06380471d6a10fc0f0804f0bb60b042a981cb08b617343f1879b10ba001c00087e10e62012412d82c90abe052480680151ff603f41278c3503ee0e1c2a9900d0a2631b46038fef22de07041af8521144107de6368c07189644847d841cb809e011c8068eb5002a10fc2ed8553186a16940fb85cc82b7011c1528c6c8293011c00a900d18a2013c23485a7008e4034024808104b600541278ffb0852056c0868115036203bc04181b5067e0f4c17e83ed07e60f9c2af860305f21afc15081490aa6303c5428a81186a312c875836f09a626244de8909136a270c35982c5093e0d44772415b808e4034024825b009e0054127803303c2072c0ad804f008e3ad40f0855308d2175421f912f03ef1f1460041cb808e3ad421f8553085211a42ea85a11ff603f4019804904ee0a840fb8083033e192c85b80ef180e0dac2ac8a81186a312c289806f02ba431c3d687b10f561ecc787911f0f8a1e5c3a79147228a172c7ed81cb0c6619ac786852d093a1e2a0fbc4690baa011c75a843f05820b2417582e9225e157c4f087c503921ec486341e1808e4034024825b002a31aa0a4c0470092096c8068c6a809f0054023900d18b5005600a804f1aed005600a80471ff6093c019804904b6052402781e10aa636347d882a50a963fbc10b835f044608bc8b7875483c3012412d8d8a82b70b040634149808e0124040825b049e3fec2d3804f0292043408a81b101de355404181b5067e0bf41f683e70abe180c17c86bf05422b3c5658d8b19ca35b42a9836f131226f448489b5093e08820a4c04f002a011c75a804904b610fc7fd8d550baa03f4642802902923394050814f1f0241bc29587210e66468405e4149990a362c5658acf0b4e04940ad814502ce05a46b681491b09056e0148553051617542d0842908d601ac7c0906f1a2214b4298871d0e3e1e5c82487ad087219ac863849d0f46141426a4149a1e20a8408e841106c60d748658602809f023400ace63002a11c42378149009e35ea0a4c0471d063f9473b404f802a11c48d48553008e012412d846f1ff6093c0198e831cee0a942a587e7009e400c00c40159af6011c1278ffb0292056c00a8e831f620a942a580cf0031056e0a48e012352154c023804904b6093c0198277050e3934027ce830a9645bc10b831d1d0e1484333822f0cb614545104015808e3a0c6608fb1054a152c014815b009e120c3908733002905268d48553008e0124040825b0852093c7fd85a703ee0784086811516562c9c0778e011a4e05240d88083036a0cfc1e982fd07da0fcc1f3855f0c060be435f82a11c9a401c1b784d3131226f44da89c30d660b1424f83f71dc906c6023824f036107de1458e0083c3011c7fd80fd1d6a10fc0198e0119821744014815b1f02013c295871d0e421e5c399885d000e405a0d6c52b0fe504560238ffb022a0434024808100664012063c8070105013e0149172808f011c5a58047018e2a1c0238b1d008e012412d804f165a00d45a384430bb6154c570802b085211ac30e861b068e0d2402481ed15ee00840f3828304de0b0404181a9157202d48678235035a1e643d687cb0872431c2588584835b01ac38f90d700e9013e0638047009e2a1a063c0350092096c023861d0c36183c1a383491ad23b542a781ed1d4e00840638499204202d2027c04f008e026e0468ad0809f2cb4023c0490102013c0238e72809f011c024825b0136013c0d68e851b1e376475081f70a26) (ReplayFast.packedGroup 6 0x11ac14f902d0d0e00048a38f070879038e00a80a501522d545cf800b01f6038c5d08b97002a07445ca8311174e0a742ea85a1005611ac21481210f5a11042ea81318a0a11e2090c06b0e3e3c3c3bb8eeb20dd03ee00a80a501522d545cf846b00162e6c07d8ba70bfa00fc2a0880308662e84241850502da03742dd8b950cf2073476284ee81f7005405280a916aa2e7c235800b0baa0a7c01f80fb0a56151c8a28b950fba00ac393902d01be2e845c18493024103ee2ea880317421a1c2208505062502a6054808901f5048605690a902f6048440040fb814a35ea054cc19014b002c2148015014a02a4766803700ee1dc48068ed5124a409c0a2827701f606845f98467026106860d084410a1a11a42ea8429063a11e45c391130f55068623485d5176607042208513233d03ee5f38bbf1c9a2fb407d8b8a826300dc3b88015178a16940378ecd17e601dc5eb90271722133c1b787a91f561d9c00690b481530294054808d038502a600a80a517d1029e1158525045e085a052c1f9001600dc3b88077201a024c2248e4d124a09dc76a8145204e3b340228429015211740e58027026238145988b351a5639ec0f3810706de466c3b087630e361e6c38587430f12015c21e80a7014a3c7411b823d0aaa06f40d083b107661de418b867d0c1904c6013845d08b20114214846d1a4a37fc5908b2506de079c083919b0ec21d8c38d879b0e161d0c3c48057087a029c0528131046e08f42aa81bd03420ec41b88779062e18320e5cdcb08da371a054ce4d124a09dc8138ecd0852073c0548e051a5639ec072c06f0b4a0782054ce4d124a09dc76a8145204e02dc21483210d0e02a467d850900da133c6b58d5e81531a1c0138045085201bc0f3910115622ad4284832509de13ac2418485090e1334753852b03961e74387843b087a039405485550c190c962d087c10f721f6c3b287970b5e3d247f943219d9a39da0e7cd9f1b96073c6e341f9812607e2188c5410bfa45ea122c1930d46124c28042338a96423a0f4c2a50a96413484741d184a2151c84241059e4a200c2a38456813300dc03b4013a2da0944544400b842a002c009892505563632009c00b0622074410a801500262e545cb81e7050a0c845ca8b6f005a11a42ea8071059e2e6c18a81e90a5614cc29a8ba5124e10fc08d917717561804119884f0132041439487fd0eb619244d685990b1a23e44d485570489004e0e8800b062208540098325021a362a192c21503a20c44005801308d200546a582c50f3224947878277228a14ac173c457124d004e64289251a92005413b82a70026355476a81451ada079c0138469062a07a42958ea70906361434391470fb21efc79684ee83d311a48a28ddd03fd004e1538277088a11a42ea80131a9e0c5408d810322ee0b9c6ae40139daa01bc1538277088a011423485d5085205140bf811b03d2337c0508103002507a60138445008a11a42ea8429062a07dc081917705ce33aa005c1d1042a0c94005831103a2085400a846901260cb40f48b7316fe3b544928285088614cc11682a7228a14345ba87d316f63b1c0bf919b06de2db20f4c015042a0744188800b01260cb449282a708ae07a2196c09304d1002e0e8821500160c960498925002a0aac5fb400b83a20054005844516fa085418881d100161114134843f064207a62348015124a249c13b852b228a1f5c3a98bc3005a079c0ff831517a9002e00a821503a20c440f4800b01262dec5b88b73124a0a14153831d16e9002e049826900160c86153892480170054492827701262f54049831d14a6295c005431d88d2175428686870627453c23c4269802a2ed20f4c1d10882085418881d1002a07a422c846901263b54189826917010c4e1928d43028a05fc190826917ae414c5e241e9842a350c18881d1002a0c4c0f48b7116e62dd41408ed504d205fc5c08b6d0baa144c1b78479217a466a0f4c313042a0c4418e8ed5028a05fc00a8321064a350c13481e917ad0c961348bb6864309a45c841e983d22f1218ec2151daa08540e88311062617542d08d43002a0b3c0a2817f063a1eb43d88f0f0e621f1481d8bb5005a0c84050892504ee16b429589271d4e07c42418f6e8643135c5c38a4100150c762ea90588627024c0e8420f86da3b1c81741d1842a00541888d7b03a2083c5bc8cc3191a04347d98cc4841f00545f48d7b03a20c4401280ff1b92042474041f783ce01bc10741d1998200540e88be9087e0c4410a802501fe3b54492847f124e051413b82a7090614ac7268dc9062a030c39b8757063a07fa0e8c311042a00540fb8ed5124a051413b82ab054e2fa40e88e82860f120c23f41d183a211b473b41d19c0239342148dc9062a03fc012804500de079c0e883070626030c241847f1d4e163c2c4852b02361474119884f109a43dc0ff884b0b8e1d4426c8ec721c10c4e02284290e5e026c3cb864d1ed107de1888215002a350c76a8313176207dc5df431382fe0c4a18ec1e71c010c4e7268dc91c0203fc0128045085201bc0f381d10142349a188d00d04290c0e00a8bca85fb115c7b642f985162e5a176c2a10fed0926235824880ab01540fd425b8a563c5a10ac21505da096a08ac46915861f5408a42ed8126022460c42e78c0208cc42742c78c02150477442c5808a422212dcd7b042a))) (q (ReplayFast.packedGroup 6 0x10062018edd0802279a272c48309c9163611c82431ba9100e3578402863b010418e41cb872a072a052c1b70149160e2f5915c8b0311a48a245618bde17a22acc469228d155e0478f768aab023c89945438bde3a9229ac5ef220514c628690c88a5f10a47e8452d84f241821a8c18906a1074602081d083c301040f0423f87c208fa275c5ff1dd1139e0e18ac689bb04ec59944d980de3e4226ac06f1f41134e0378f9289a3009482a4109804e0422266c48909623ff489844b188ce141484b44a9806a151c12a84310032088c79a449f8baa44ba243c487093e005470e449f9c9a127c0478c4a893f392c24380151c3a396c24f8e59005e01ec6f782c304ee3b3c6db8e4d0bc630442a98fe11cad127e24380151c3a396c72684691daa392c0a28429012e35b43b98ed306be393c6588d150a0a122426791131f15127622a8f3a890f2f547269047093a121c7d98e1c893b127472c8e4d0baa396a24ece5917aa39340448093189635b472684871c3a40346db8def1cb60a142d190951a2a11a476b8e4f03e2249c29585ad0fa6444c2148e4a890f2f5404a8e4c890b189c2a7445d8aa60b0c407445b87fe397221ec6270c26126221cc2971b491056088818503b50f5e0b681cc85a70f5c169441188023b74204c4010811100e2088edd0802100a208c6c90da21b0c4f444098db628ea200c6df0d9a1002201c6c90d822792200c6d714710fde198840d07d619021a4c035015a05ec249900b069242920e0c1c10f710f4e2958ea6879f0acc6d443c9831e1f3a1dcc5a108da175c87e43b3805e42821adc36f04da1e141d84349832602b41dc8ff8861f09e47c740ab8156129a139c273061e276c3688a2a861f1b3c37189ea84e71b7c36e86c913bd00f601e831f0435019e0198fed00cd08fe33783728467060c10e41338e8e1d9c099419b808209440e8413b838602040cd834906b6025409d8a8b1da62a8a09dc13b14ce3ecc54a413b83860cec19c832f067a0c241878c23007e3b4c53f81f908ce08fc1198a7914e629dc8c681e7085201bc09d8a69099e0dbc1d9881304e50ece2d28a8c82770c2c187813a86b728f47698a3e8693066c04081c306160c24187846b011e02245308a4b147e308c01f8a4914aa08fc526816d063a291c0e6871d0692290c09dc1a902de04ea1a4cecb14c50c7618483b306b508fe0c283ce833702040cd808914b1066e04083f70336070c0fc823d063a0dc476b8ed5124a010c11f895502e209dc0f3802d00de0f2404a8a4d14aa0d2452143c980de2c045838aa906930dbc1e9423f92c62b520fcca75012a28f20cdcfb3033608cc0208a6e8337070c7d98a3d004a066c0fc804514f107e61a48a77062a0c2c1848339065e0cf419d8a7306c629a41b78823231a07dc546419b83860c2c187916714fe119c19c832f067a0cec539806f03860c2c1848a69099e054c0cd841305520f240fc8679151e2a3428585a509d61ee4396842914f1066e53f8a6902a602dc185830914ee066c11f43f78102070c5308a8b012a009411e8ed71daa24945868043167e06240b882a3163e2c5455d8ae315f610a403680a103ce1c2c3a0845e87c7079c1b7802d07a70284008900f0cad0f3e185830908260aa41e3434985520d221d9c2a504a2150c00c4385848208ec5254371831240021b1c17521850d461858309054e0d421afc171043908ce7d9823314dd0d6e19d832f03c20d6c152826683f30c2c18482a903f10d6e18683090a9608621a9c6170c56151c24c8ea686a3104c1e3434986160c24351818d079d0d0e1a18ad505062ba21a1c28f04fa2b4a199c27f14e5016e545827d15f5016602d805900410cb62a085ba862f010415781e083870c5c0e18097011e29b2192c39f11e50c5e0e18097062d0c861d0838f13250c7601d82b103c10c5e0e18317009208f218bc09514890c4e1ca8cae849f1d4c0fd41c3838600541278a5885f33f8c657424f81262b3211ec03b1e5d08de0f3802d232d0666153819881b300fc24980d884670a940f041f98d320f220f0c30d0612152c10d41d1861a0c2480841cf849e463a0e5c6352105070e560809314960206024808083831cf422f40d581aa0d7406d407780ee002c00a808d01262d7a03bc00b002a01da0a0c46d0fa61ee42d684e70a56120c218412188da3b2a07dc0ad06fa0502023c165008d002600490b481cb11c414f911681c7151c7b640a9811a2d7a03bcbd9010a3132005c015014a2e8c054800b006e1dc403b8ecd014a10a48068925204e09dc0718d7f1ae2361c6ac8d4d19ce119c07240e38152249413b8ed5028a002c813803700ee3b340528429002a0b3c2d080e3088a175423480fb024216bc2d686872125048623485d50fb61ec409840fb9d9a3612071cd531af23934671846d1e9502a6052800b002a02a45cf8b5501c62e9407d8121172a00ac0d08ba7048a0aa48478ba10a4a45e4221855308d625947ee842b0bfe16d44b48bab12f62b0c271914c8343110c2ed855308d60a742c0412181c602a4052800b002a04840548015014a002c07d803f01c60a840538b9f174a2d5417c84430aa63eba07dc0a5002a02a45cf80e3174a110c2ed8b5508d6002c5cd80fb172a3e145d0816d039a1c7c3d6813081f72e7c5d284430bb6154c7c28ba101f604861198ba681f7) (q (ReplayFast.packedGroup 6 0x298a0e5cb39039607460448a8c83972ce409d8469038603d42e78351162e40345729095047e2bf455e909103ce0dbc5a78caf0c023b1c5a887d321f5062e0438a60830700e415690e481eb03d419d832f030603d40c585910102249c0fc418b86760cbc2cb818384c2084413340f5810203d409d85a70c0e07e409d85a7074d03d658480f5030602045284183848608e459781d115b903d658486090b9e189430b83091652070c09d85a70c0e158c07a81cb070e0c640f7831b057e062c0c186ab0cd60c9433a86870df21bec0ea8a9f062a23ec47b84c710650c9633586850cfa246a18dc30b0612238c4708389072a2394342867c86330c640e88ae4863304ec23481c30b42023c18c831b03a229ba18dc3870b4e189430b818b0d5619ac172876b1e1e43f42d68adf0a56192218cc2c303a22b4a0e5c1cb0102025452641cb8386062404081f881eb158c09d81cb01ea08fe2d185a115f9072e1858309064a0e4c37c867d03960e541cd887883970c2c18488f3075a21ea07ac5630d7e0c2c184831b01ea2404479887b0dda1be437a86fb121e242c48689070cd218c442f84e120f103d618d8563027611a40e186bf0b9e0d341b9831906ae08fc19583dd07be0f84172876b1e1e1cfc3af85af01ea2464376894281eb19b442f87ed0b9a1fec7cc87cd06ee03d40e543198d7e1bd437386ef123a18ac48c423f8636070c1a683730ac604ec2d386bf06160c241ab8355069e217c3f687f90ff61db411f88e512360f2c18c423f8d7e173c20b86ed162e08fc4a2831911d108fe11f854d0a5a3cfc17243558d7e24641aa89410dda20144a18f090d490d5e35f86f90dd224741ab867b10090dce2b186bf0efe1e0c3fe880b10be0d5c1aac9190dea0d521abc6bf0df21bdc34289150a0a072a1aac6bf1232221c4a086fb03961384497434d8d7e0c2447a8879082e1bb437c86f50df62c5c47f88fb11fa23dc1aa866f07c218bc27083730f8e1a2218dc1c3036e1afc185830907ea0c6c47983d5069a23f41e5866d162e0d541b9877d10221e3c202835711f61ba478688fe86ab0cec19c830905860b34475434d87aa1afc37386ef11fe23ec1aa838d08090c6e1fa8563038606dc35f834d09be0f5420287910f1a1e3c3b787fd0ef63c243e6885f06361b9c377863c863704ec23486bf06160c241e58b170636072c861881f10422224556812915550c6e2d384db0cda0c6c18c837502a621da26dc81f104222244a08aab0dee136c49843198c6a0c640f782b689bf0fd42b181c3036e0cec19c832f067a0c2c184887b0b6a24341e584e309be2c42271c3f50616070c0db85630b6a24341a686bf09c61ba44878f0d1e1631fa271c5190c4a0ce434544df8616206c40e813b08d2173c19e84e109be138c42c890712061bdc770890b096a24122dac34d0d7e1b9c377890f121616d463f463d8c7a250a1c6cf0b0c790c9618583090d420e3419246a186160c2443c838910f51a2e35d87008d0b1be4377891a8cfb1afc18583090dda1bd44a2890d11fa2504315c62b10bd19ee784863c8ceb0c2c18488f5072a2402335c30b06123c541858309071e0e8447946098c4a0cec19c832f0d7218242d3813b16722c1459d82cd15e20b0c33a88df15ba0abc210866b1c9919d62e7833b06720b0c29682cd11be23c476385b90ed223bc36382e48cd70fec47646678a6629ba32bc52b06760ce4197833d14ba14cc523864f8082443a326c13b1609192e8038ae88c9300e488743a783860d4e7698ed71daa24941a983a683f307e453a857f960a15f60448a4a83f315f404781f88afb29ec0438a508af7062476a4579888211e22b8c709025632ba2abc557110e22ac2be88c28aaf155c43f85791109155e2bf857b115105de6e6817718c10e761ce82910ae10f961f383e50c81155603885550c66155c89e45779ace38c40468c448ae309fc60f45678ace310460b809718b1159e2b38d63011e35e221cc4390739159e045808d1c590ebe2b383af1175159e2b888810ace220a2b8c5710aee22e2320c049010518ce31985570aaa3582319cc1316aa025460a462b901a18f2310c1eb0c591876726816b02b231ea2bacb8d16c605545e9456b850e32ca2b4c5690daa1b044634569918a232436488cc875f23042b4888685930ebc2ba8a310ad628ba028c0510592020a114c0510105089611482248a9b19bc3bd8f09047e0b0c3584307887e0c1a293c46921dd0ec6012848922610d6e88987d30b010896112802085ab149c010424f83ce0dbc1ad83b105aa093c3c345378bf614da29fc54d1b3618b4323821a8a6f16fc2e0853f0a6e1a2a0dec61d13ba06f446c461d839206fc46b45738a4e07b22b6c9a7071227720e2c027209d06e60dc81bd038a20ba2b5c56d126d0ebe1d7856b126a159c49c456b8aee15c451643af8af615ac2b98932831f063c1d7445d8b4a177422e461ba326377475b461982661f0a309c1330f51133605084cf004a1332307c7d70e661d4c78280bc8c1b04047f543af85663e721d4ced5124a0e9e0c482b6873f0e7c1d383af075226721d3c39f12be0eb44a6439f87460e9c1cf89508bd31f243f5440b87e219d2203c40b0656101a1ccc3ab0732263a2e6c6311e06217a2dacef510bd166636686d112790e766f38ee687170e2c1d2839d1329) (ReplayFast.packedGroup 6 0x190a179c36105e61082193c1d51e89082e1b082f3083d06962e3820b0bd217e2093c127034908be1178020864b01147db431d84ce10e461c87df1855099e21c839c84cb099c132431b855e16f217bc49309f900f6348869f1f62152c247862100790bd65118a250dae27620a7c2f5029e0bdc5c743198a320c9a186c63b20bd0bde17b83da86170dec1e542f7802a0bda184c9210cbe10ca180c03508aa3e34216853909161a4c27f42f7829e023c68442f581120f6a13ec6a30d361812133c26712be1b044ae42678d9a1b1c4c14265930e258436b898484bf113428290c6847f154c2928a32847b168c14285ac807b0abc01e421188c616a20fcc17d1a31032e06587e8834b0f7c1ba81a50e961e020f0c92d0352006c04141d18aa637520e7c0a10761072e3198555187e024c5ad41c383863e2460d41c384fa023c6a9419b8336232c36988b283371b3437088b68333119c7ac8478823b154c1618c1080bb154c161805c81d303a408e418b88aa038a0c1c5a305123d9a0adc92503323b52063c5a10ba2111c06340f98c76426a079c0f901e504663438558822b120c1e940f5924a443476a404d81ea01340258f7481eb018c032824b1d51016e03785a50f5100661288018808700cc00a803314b2010c0448b288087010c53d803b0c4a185c185830900b63ecc1a88ed7201a3b4c03c84dd1c9a2c8c3558add15362bc40b88687062a2acc1b7899480b72c640058b388087010c02d81c3124a09dc80682f50275016e53c8043808600ec541404380b62a0c79780430386425479c8ed306a201e40a281190c4a185c09d85a70d56004c184815b01ea062c08a8aad03062a420c5c01306122bac5498183862a1a1c4d7415b80260cec19c832f067a0c2c1848adf15ea2c4454f8301156d046609d85d515fa2af45a0811581ea133c214813b08d2027c8038a9681eb10a409d846915a62b5c7a58aa680b74034541403380662b5458281c3027611a458184290082016c53a90951e723b4c5548b0720822a5426781530c962c0202dcb05010215f2019c08100662c2c58281c30276169c2bf835314e900e6201841113d900ce0f786290c2e158c01981150a9d00ce01985330c9900ce326838500260cec0f7832f04be24d42f38b048027004c0198119161a016c58580f504ee056c56a8ae905160a2453a84870072060c2c8916c8233004c01981158b4e1932019c0f5022a169c09d819b022a169c09d803315b9045601980f509ba0a4413f8ad2806703d401985a71d9e04ec53d827d15e100ce01980f5022a0a5c0c541158066045407a827706760ce4197830d067a0c240e585910232086a0e5c0f504ee0cec19c832f061a0cf41848213023300e41998a8a822b004c07a827706760cbc13381188067016c07a8277006645b412a81cb169a0a5c08a8a888397016c2d3813b165d016e02d8013039603d413b81e10685016e0e5801301ea016c586828b15d1016e0e5807101ea0a5c02d41cb8ac60cec19c832f067a056c0e581cf022a29ca0e7c4dd002603d413b833b065e09fc1448a7515aa121c08c826720c6070c58241cb82b6169c09d821114f5056e00980f502b6169c09d8b05033709e4578415b802603d40ad8b0d04f22bea0adc01301ea0a141488ae882330c3418480410425004e07a86250c2e0cec19c832f067a004c0ad85a70bfa17fc09d855d16721ae43308b3b15e22cbc56e8283050229ec7268d6906a2063c528826509ce2a6c08c824101fe20dc41d88390b921b3441882f11069056e07a8f890026137407a815b14de0a2c569415b81ea1374142829d14e104567c480f48027066c08a815b09ba03d413b8041201a004c1458af882b7180c0e781cb02b640340e841cf89ba03d413b81cf201a28f41458a4882b713740e581c3083a11a407a827706760ce4197833d06160c24806808914e601bc1448a7708ee0f1c53f817314d6133c0ad8a788397137407a900d14f60a2c578411581ea09dc0e7831c81eb03d409d8b2881eb03d400a81cb047e045459481f9065604542208b2883f3070c00a823d06a2425476982f5008610a42228487148e28fc5248a43005a07da08ac0f503f2072c300823f165200540e1811506560bd611e8351212a3b4c76b8043161e2abc54c8b1b15b22bb4008809e822b070c00a8429022a299457380450112009c5478351212a3b4c57f8e5d157e07dc55241158852070c00a833b06720cbc19e811505ea2b7c52a8027008a022453f8351212a3b4c57a8b11156e07dc54f42f58386005476b8a5901122a0a11fc0f5033607e607a8015039607e45288b2f1632043411f8add08e2403453d41f98b4e03d40fc82f505ee157400a81cb06323bf418d834d0656154c1858309064a271c4cf89bb05420e24243434d88a2110c52743258b4e185c314854f064a0cac2a989f486570cac53c43258cae02243338a88863318a430b82a30076153c7c141f981ea249400a833b06720cbc19e831903f229740448a8883f30c6407a8925002a072c1928a3d14f20b14086879914de3c3c0fc852b0b010c962ae80f5002a072c18d832506570224527432588863ab218dc0f5002a115a18cc925165e29ec2388b19047f03d400a8a51039616842e782c5021a1e6456e8f0f1eba07e2108cecf15b907e6020864f05ea43920e5c1cb0102))))) (q (q (q (ReplayFast.packedGroup 6 0xe241d0839513650e264c8838f13310c8619089af071227121c8c3911c990e4e1c98c5902d630121c9c16d02ce32fa1c8d1610c1a31621c5c2731dbe288c36689d886e70e2c4a58393133a0e444dc4039880600e420083730daa27aa1c5c3f50716252a232ce9b08c91916720865b1c71190e2888e408c7b146c511463b8126095a31ac0971b5518c604b808d187918be62e865b18c518ae0188f188c5345bc2c986fe87c701bc1f1433d8bea0cf21eec28d050230b20e0c0a1038109ee1b7827a8687146c4f9427b84f6056479b91410f0907ee0a881fa85cb0fec17241c183820d0a1c2c3290c8e15246dd434f862a0d3c1c283dd0e4118960ba8609113108060168315040237c40604623a11a14022f8c50b0be211e22aac03b2141072e2aa86330396024404b8b6086eb01bc1ba46218d9a231a0fdc27903f5156604b825686eb00b40f3836f05020dd405085588c2f00ac0148c8c8c1b056460646098652191c34e850080fb05fc03e4605829e055463d45b5806a04440c380af0926200c25085b48bf32a7454d862c8bd339341fe91231ac115362a68e428aeb03745e5401d815a0b3c021804105420c7c07d91370a7a007218dc54b0635148e5c781570ae9081e10380da81f703ec29190c0807b152c01e455d8aba16fa0cdc19b1145173608880d28abb15742e1431b8d460c6a29fc041054206048b4813d027e14f400f80b306fa14fa2e4c17306fa04fa21ac5e70869171e00b8e1e8b7b00545b545b58a7612522d4c46908ce31a22cecbb51fc2375a2cbc5410bfa3ee22bfc1a90afd06be0d78640818714ac061458d8d1a13fa2bec06f0af9162628283128aff0b04320457d83ce0be22b8c195043915962a9845c8abb1a6430545598e1e118c828454d8bce176c723450d8a1a095a2a1c6451d4d13f600a8b7086eb0544050806d03ce0dbc38587411625082608882090fdd04ce0ac813284233f8415d8374822b084408a804689cf31ac6368fe116c9138e2d284a884231a1c10884da88b717ec29043fd88b639041fe848684170f9410541bb805a06ea270c1e7050a168c036875f0ae21dda26ec5a30512137226fc015043a44447d644dd8d0e00ec23f842f090614ac7bc8046853705f476a41198536046226dc6871e791366161902489ab002c74e44c7862a122426344cd862a000a263c101000512c6016860c88b70fe422d44a980da40c21adc46b22a61a041ad4409853a03221adc7ad1e1e21f212bc35b0812095a01ec2af007a170a252c6550ca216721adc35b011e359224cc5a3220e3d0c064435b86b6306223bc1310faa060a232c5311b11065e7a88060827304e40cb445d84f60b0c2d28fc0819311a4064444ba02a11e2064c5e701911046220813086b7102412b841108960d6c6bb4439802244121adc5a706b603d424e85351b1e355421c8d6486b7359476a89250b4e17bc6c7835b02fa0adc24e8d55087310d46c5435b8bde10a413b803b19ca3614889835b0f5614ac21c842e828310fc0a0444b88122e8a21cc43f026110d613f844300b910466c68d65086a363c6bb85e31d9e3f8449282771aaa10446a444359daa05144928277007610245cc8ba9173a2e9c5cb85e31d9e42845ca8b9b0a5a04743b08765174a1ccc3d88541085e10cc21f848302622e84766901f16de33940508f708263119c09841fb805a0c540fd4411823a362a207c7bd0e66000a204c40907c30f846c74409812a3592099c5a5099e0dbc099805a877b0a9c6d44237850208da0f4c1e9077910162a585bc86271a1c234912b0b5d07fe2d8831303fd0f860058d7687bf05d4280416f82de421a1eec73321e90ede7cb8f1e860f191c779412f825e121c34381651f5a38bc13b83b70a1a38fc23685d50b021f643ed87bf0f6213bc1838478825f00ec2bd8d6520ba0f244928ed5214236bc6548277032a05f471e802d1bc638dc684846d00de079c2d184cf0142389421484d908ca067c3a1812e876f38bc286852b1d4e120c493843f08da0edc5e784551c76179c29984791b5e1eb415687bb008e121a1dbc0931c5d030e2419036817f13cc27883d08007030c00180be848700a40a780748483163471d8243048236ba111c3b704450f6e20b870487ab0cd47a943d3985e39320e1c29503850f2e1e38e310ac23a221e3c5430a6a390a1d8ce311c42154c71a43ad83b23aea1d3c52900c10e7e32886530dfd0e7621a8e64870b00b41c2439b84f632b218cc18d0631097e233825e830711b40c1405b8852016a1ccc44b08b90e4e1d2839886e71b441b9438d82a613321b0c02906c1026e142809a83ef0a1426a41bb850207da0a3c14703750c3e037830e870b0a6450c422d88d208b21bdc02922710dde234917686eb115425443738b9e10221b1c15f1fd1011e236804680ef06dc03b4361853e45520a5c02702950806146820086af0d8c20743558c8e0ca2127c6930a0107ee1b781e7049e0b8416b81fb04da1d42025c04b09490d4e6068c0502a63162051c2651cba0e7c446915b01450d4623e8498869f059c0e6434d8c2a188a1a1c4cf02a612c219ec5f11c810cee19d833d12ee1b244ba433d8d9e1b744c2433b92fa26043658972867311b423f8927090614ac89684ec86673c3c3dd84690a1619fc8ab8f94865f162429241a58aca0692195c47f087a) (q (ReplayFast.packedGroup 6 0x12be2e8902c84a725cc4b384c5095e12ec422896f1dc625aa0ebc04900c20c9c0eb82528987130c4b9454f9dae156224dc9271d4e120c21f819888ff11042268c52861b14640c6841707b60c3450a43b79b8e0c5465f40ab894e0cd4055425d806a11fc21e83b681e7423424d83d101e609721edc5190d360f6a264c96b108a12b44b744858c2a12121cecca3041a162c1e8896712f225f44b7856f073908a605a81a9045112d601a8cee835731642448c04827f06ac1bc813e893f11c42368c5888a7114c5f584491cc9033602489250076249c0668f4d00c63c8c10683451d790c9e1f2832688f714cc50440b981722682228c4b510e503ce25086150c4e153c07784a7066a03cc332820512fa1304422425d92d6281c10290f881d31154493849d006a01247a680cd00c6092c12e857301d10d3e0b3834e886b27c443384c914350f4614b827f1865090615c8972835b0a4414b8c26801306b421a83d11c82002423d849f1dae38f471b8e3b093e2f3c22885e704824104243857f0f5a04c22bfcf0f0306378a120ce3b179e1144131824108ae247a24fcbcf0126359223dcbcf025f022462140099c7a38ec2f3847b00123b54769835f1dae15ec0a28ca91a12249471b8487099e09dc3438339087e1932004ce3d1c7635942f38469025e08747d68e371c4a05fc0ca827708863424243851308f21eb43d5875f0f2e38fc6f1908b06de002223dcc430b1a01ac71d85e7009238942268429034236bc08b8e3f0b42154c23d8e370fce0c6428c8edb0cca121c2d98ca90052059c688906d0cf21c9437e87c5101111ee28281310a1e1ec426787c51a1215fc24f41a1834238fa21ac1ad012a023c30783d1086a3a7c5fb8c6d0bea1dcc76a8ed306be3a5c0a28cd51a6e1134267864c886b06b404a860f0bde10d42f08ed71da615ec84a8bf116fa121c5c780a11786117c7a38182886b06b41e8860f0bde19543b98ed306be15ec76a81450c9e249413b8487089a11ec2148659086a16842c48e088cb3384c74c82791a71195e2c48dce8c9f3a546698d35099e193c7374655811e31ac6288c6f086a30d2329c05f10de12b425c8a0d122228ca324d0951da63b5c69b8cd5071a3a5a310c02916f911ee2f784871cde39ac6fc844d08ed0f460d6847b07a2192484a8d091da63b5c6548e370c420e345e746499c7a310c0448bcf08aa062c71f8daf1c4a175414e84410ac70ae44b343d187a211ec2b181ad011e025476b8c7116ca139c0c584550bde146418c8a05057e25cc4b38649097625aa324c51906320afc502896712e6131425788451dc625ba1e8c47b035a0f443248621012a2fda324c3d108f606b42f78ed3212a3b540a286210c9202545f88b7d21a6193e220864d8a0a12240cc46499cd62f7465d838d1a3d1886492857b093a0ada1e8c1ad07a2178604785e087a306b41e8861b811e31b21e8c1ad0bde0f4423d803508aa023c0c58f41009230a460380651f1a00b411a852b0c3630d223dc1ad08f6183c6b286210a8a38dc6b28e3d025e18860498bce8c1f15640d6458d8c1a359223dc1ad0c1a095a0d6c6491d0e3a0c0d6847b1dae3a0c23d8e2f1af63d7c2a2c49d01e911ee7178c5b052e188428c8e850bae168423d8b2d165200d422a8f611f1a10b4660852b0a72151424587f30c5a05142c641ad8c923a0c0d6860f0af639dc7318429090e3a0c84a8d2704f23802325c0c11ffa13b2307ce771c5e35ec7af803b08da127422a8f8d1b9211fc295829109063b540a280491e9a018c0668e85046a03f46608eb9005a183a0d6ce770c9218847428e2f18b611ec74185a11c5e175c62d8297006a11547a08cc102d206b421746499d0a3a0c7178e811cc6111c02e8e008a6b0aec4bf43e98d7e06bc01c41978092065a1d0c54b21750b6635f82d907d2218c1c942d98d7e0e8429a82d88b7b16f40468089002a2ea22dec5bd183918866bd8c5b011638ba306c08d012e310a1fec52108460ff44ec45bd812616f22f8cb8f17862df40fd8bb4825b0554143836f0ad601d416087250e3a19043b2873d033e04b22f0c09516c909a61348dae8b33012408b8420835f187c77681ae88430f94210454d922e166449f433d867a15342f08e3087471b344ad427384e60e2c1d186e10da628da1d1c38b04e6279c36589e2872f0e8c1cb89b68bc31784745413f82e604fa152c2a51d5516a6794851b071515b64618621114d119623288c2880b0a94202456993f227f436089fa8a9b17642f98e34867b17dc19e85df1c8914d630f86b50662184433045318cbe3ec2293c5350a99148e23385f089b701c429144398bba439a1eec46d09b5084624e8210862f11b421c427988da441202ec27f00b9047613c811c85330a641ee403d862e00f224cc28509310c96224832487a311ac2d440a387a2028a133c5a704cd01762eb805c823b177408e450f8baa149a0a3c281028d12362349152864b009419244658cb215a2201c2571ae9100621f8fa887ab10041ea850f1af50e4e5118393144910062328e8687ab145c2988d848743289c51286c713b10e4e3608a2685eb0e4c72642df87aa123216cc2f505b228a436f89dc85b31b6c36c86d513b50b5e456868f113d0b4616b82df05ba0b444c542d785b2252416b895a85b30b8c16c8946871f0e242b689c08713) (ReplayFast.packedGroup 6 0x33bc75f822700ca1214087822904490136019804b0bd611a401686bf0c8602e46108c41187a15e43d687bb1e1e099c33f85eb08d200d402685ab0b5e3114295846308aa139421840b9805a014c1348033009617ac01686bf0c860a7428d8240809b110c262404b9c5e00b6025804d005a00cc05c84550ca902e62f680350d7e10b467780f90a2206bc05b844118a102de4f984f10ad1012e0268c290522012c22a86550059012e026802d006617b435f80b7189e110402540b7805a013423480330bda142c05b87ad0af2314205bcf0f01860cca026c08f005b00b422a803500661afc18485ed035a02e401985ed005a1154026805f0d7e11ec740404d805a115401a80330d7e0c242f681ad016e013405ccdd50cb60ae44be40b78d7e0c24219848500c71284740865b10e628442568a1a809b115401a86bf061217b42158e810cb614cc518402d835a00cc2f6802d0ac5012e7948342805b00b401985ed006a018c53d8a7d18b210b405c804b01da013462e8447189901360c68035085a122c0268f1e809700d4216848b1e3e012c0194063806a048c2168063006606b405b80b90d7e03e40c685ed035e01a4278825303570f04139406988ca00e40a781d92161013629c83011f0e013434981d90615018e0918033006a10b42f6848b1e3e012e35f806300d2012c1828435096e114205cc1ad0bda393415f80b907f61a044bf86f112b5048e0168e76816f00b405b8f25198102e672682bf0d0225fc4be84f1098502de7a08cbe805b06b401985ed08da0774016843f06f500b60ee80b7006619fc26b81ad0bda1afc25181ab0a0e00b44fd89ef024627ca016c0330cfe11b40ee80b901fa06b425184d7016e06ac2838c27005a0d4c2f683cb14fa29ec01a8c4d05a2111c0268c5c86a702dc26b8353181a13bc0508ffe85a310340b982b907ee0b4205cc1dd006617b40d684d7079611b433f83c301720dee22a856f09120dea05cc85b12ce02e44fd44a388da17b41bd8ec309061c9481b87db0a563e6a0eec0330bda1afc27381dd0222323428384a308aa017c661847b8cb611ea251c4d7006617b435f834283bb139c01985ed035a135c1e581dd191a12d422a8cc30476196c2ac41dd8cfe135c0d685ed0a0e061435f851b144a07744b981d507ce128a2b7c1ad0bda1afc6138c5d0c5e08ec2acc5330b0e21a47cd447b847611ec490893c89cf0f0c0888cc0878710fc25a40c381863e6a05cc3c5078602e445443cb8d7e393434082bf0795131629984c489471afc251901b0d6e09ca262c5eb0cfe449429143cb8d5225fa1bdc1690cfe3b0c1bd872308c6297a1d1c3a3130108ce19c844d099e342a0f1d1091e3d054e2828489099e054c0cc41d58222078a06cc5dd079500ce06c8033005e01ec13b821d03121dcc119835f03aa11d671b8487195211d471284bb88ce378c0998d0888eb343c0e08de883ab002406c8033043a06243b982331d9e0d7c7f081d504020b2423a8e491b8234740fd8df688eb081c6da8ded023a3942103c2071c110b2665c8c8f193a047466642019caa374c6688d3303f638320eacfe1046600bc767821d03120e1403d8277028a0d7c16483db090e178c233847503aa37e41008011104a0c5467844758bc6119c23a8133088211742a98d3488eb110424485050332133c67f43db890e119c1ed8c9918f20754008820087b7119c64f813318f90b2610e818906be0b2424383239c26070469c42c98466335a103cd2f03f6373a100c30f1b8507562678d1e81b338bc0048033043a0624726802f0ee608cc767835f1fc20e141a480d903aa32dc68d8dbf03f637d20eac1d51cf237fc08e8dc683ab04ec0ea85dd0aa6111c4d4845d062a367a0eace03015634a209dccc3191a047464d40d9998e035e6968e0703f63732055c0a11ee500ce00480d7006602ac62185a70276014c2738c71150e146434b82070b6a13e48588487180e120c60781511f720284295854b040230a2055c0331886035c0198009006a3f842d3805301560d242738c6f18ca3144603844d0bea154c24489f7141a42342158a170092194c030906b059102ae06b803300123f842d380530222139c6378c6518a211342fa825f0aa602aa06bcc5b006700242d380330276035c04780d91c81035e0198009006a3f8404780d7069238fc71b8e3b1c4a32a42ed8553089a122412489f7141a09dc21585be81af0024019808f1fc2044471f8e371c7638942ed855304be1134055c7ab1e823d943cb822b0ca63f6a019c0090156035c720803301b1035e00480ab01ae3f847438b291d02330428c8697040e13e48588e4d0906053c6938fb9014214ac2a582011b9103661038fd51f72152c15a40d7900604447f2849301b2061c2a485b501ae0cdc3288b3d07b60c8a055ce2f001200d47f080ab06923a1473b8e631d0233042ee84470aa605a424489f7141a01248468a170ca6075403043498a4a156c21e843283ab22fc49c81d505c22782055c0091fc204440558e851cc63a042ee85531e823d941158653142d0a3e015828f00e902ae8468fb101550ce621f8475067109e66838e21085209e46f04207882e1a6c1cf8206861b1c7483641e3830a078a103c519031a0c04186417b806a200c1a4849302f602b4103441b8a321e840ba81a9125a07740ef841b0e69))) (q (ReplayFast.packedGroup 6 0x41ba019c035005a012405a80ab005a182c28c80330c0e1a5c858806701ae121c3b980e1188503b6292855f045e10cc1a28fa281c311ac65480291a1204b46f140d7890e019c055877301c200b430380ab00ce035c7d4843f0ee6173c047812318dd035e3b980d701c3023c62840d78ee6023c63780c398d630a408e8c3480cf38bc726802d0c0e173c03380f31f51018e0318e8480671464088818700660bda055c049006a00b405580b588aa3b02055c02d0b9e181c0558e2f016a03e421f80c306be3eb413b8474818738dc2438ca9188609241438de2816b38dc3d08ed3090e310c71f8e251bc60a1c25d40ab805a181c2e780b506be3b4c7678fad01f209dc21f80ab090e030c10082070591030e0618cbb1a3e07046fc40c381860f6c06b855308ba054c67f40d79baa34d40fd8e0e81870c8c66b40ab9c9a03b405580c301ae018e74080631b9102ae68d8df5196e02ac73440b5805a181c07080b501f210fc24385cf011e31bc0478c51024731ac08bc565186902d6070802d090e3d0421f87a10092173c0478c651ed631bc6288c6b1e56303c12f80b5099e1eac0cc8797043d038601686070b9e393407080f901e710fc0798e0081f3012401a8cef00ca3c7c2168fa91d7a15241a8822481e7398c74285651d010386726802d0b9e3d0421f80ed01c2318462e8c4d0aca30ca070ce4d05260382076ce611cf239f42b28dfe81c31e84726846f1cc63a1469381331c01030e09d8cc681731a1c282804a80e700a41a7404d862a059c05d40338de6416a016c073005a00cc35f8fe1067a013402485111c7611347128e3f0cb602d429184791c6e11ac3b98c42816b154c01a87b10f5e1c443d38f7d0b0a14ac11a843300c2120c07e84ca80e738bc026c02d00661afc7f0833d00e601347d8854b1d9e14c404780b51ec614448be8a22809b00b403980330d7e3f8419e8035011e02d43b98309185231446378c6b1ec6013205ac073011e00b401986bf035e3f8419e80351e4e146c16c86370b52288c1f28f631daa15ec49282f303ad01ce01680330d7e3f8419e80731f6214c402481af022e02d418d842107d213c413940b58d7e14c428d8f2903ea3a02039c073005901362a9823b009901ce7f080679d0a37247318e8100c70474700404d946608ac49e402d805a38f4026877300cd0136019804d0bee00b435f80670af6121c3548f2700c61a0c74b4067809a00b430d404d9d0600b601a80330d7e00b402687731daa0d7c820849d124a02d40a286a904ee019c243868100e617ac3218a350c8a08cc025407384f238b2033c02d009a1dcc01986bf20821aa401a849d016a17b479380630cfe1a040618e5080c700cc35f80b8809b018c026803500661afc016818b06121f9c07085eb009206bc288811701da01cc33c803907260f940334073831600d435f83090bd638940c68511035e03cc0c685110bd611a401a86bf03160c242bc87ad1e1e01cc32d8c4510fa3792039c8c3144613c4219852b0b5645640398c4881e728d43118039072628740ec84b910e903b62f58469006a1afc24384210d0200e41c586a709ea13c4339856d085a10cc1cb843f0a56449a070ce2f00c7018c016818b0ca9018e019804d006a1afc016818b0612018c33c86811c9a063427f8049035e00e4206806783b2074c0308641048e0b32031c0630066013401680e118b61afc0d78049031600d418480670bda0a5c07684f1086614ac07985ab0fb21edc07c81230782076426441238d7e06bc0c6856d074606341dd82092276053c32d8cc281f325f437283c1041a0b842a640ed835625ca070c033005a01340c580350d7e0c2403180670a0606bc13983c107a20cea033c18d070e17b435f81b7118a0f444bf80f9144a06bc01c8a39076a07640e989c510ea237433780e1024d018e016804d031600d401986bf061217b403387e70d4e19c4339834d1c9a0fec14a80ed00c6012489d8117084209cc4ad84f509e2082430288a680c71afc3178a2313c613c40ec806280cf00cc72683fb0d7e019a076ce4d052a013401a80330d7e00b40c583090fce140c07686a70ce20aec19d40ed806617b407640f98a0613fa061c65b0c79013601980c30d7e00b402680f90bd600d405a86430a36288c087c65b1c7503e601986bf005a01340618035187e38b4718867f0bca196c07c80b5146a230c35483c51bc20a2c4be40f982ae05a40b68d07194e173472640c380661afc016804d0caa030a026c455009903b63f28534818700cc2f6802d018619fc076843f08aa398473c8dff00ba39f2076c6bf009a41a473c865b13f2111c73040c3806617b435f80c301da115431b83d11e52146c4b9901b035e16a2076c033005a030c2f680350d7e01341e8804919de3d040328f290a3603bc4b9839d040610c423e863e818717b435f8f290173146c51240b592463f3443689211c35019e2cc89e4809b09542a38f1b0b3e3f3407c8066805b0ea4016404b88d20c4c2318f5708f100b60168c43005a36bc0268033009617ac01680350d7e0a740158511009202e422a8f611f1a10b467780650a5606bc245810f01f208d412580b50cf200e40ec8392816b01242d587d70ea607f40f28021016a44ec0d490ff0c8102e628880b9087e030c713822d1bbd030e0d08e3a8173012401a8f251e3e) (q (ReplayFast.packedGroup 6 0x154c012806d0142031c3cc826b101d039e22b8f2501ce31cc62a8c2b1812042e081810881cf039c6128c53212230c206dc0f318de036c02081050a8e09440718a0b023231440858c6c823305d449681a9034e45a42e3901d060e076a085c483087e01142148251180e303c61a8025020601b4050810b090e0a84176821718e20794389848c82170284144815106ee02f4638872f0c02107483a914081b731b42ea85a118a211140558c2908d21754543844502160d5c0f08503058211e43d6875f01b5042e0138045088a10a42348c07181e30d403680a103ce138414284d305f21c1c3cc87ad02521cbc22540ab88d202ac3ed87b1222a3b6a055c187015503e60d4801a81e7022463240e18d46063428040db9852441c61a4019831a0a8423084132292407400c40ab8926200c12d850081270fbc83f8699079900b60508151062a134200ec01d179e0074097809304ae02ac76a8189090e4254769892504ee12ec01640aba12a3b4c652838d1a0901e60a684cf05120382016ccab071a343a00ec079003a00b405580b980162fe2055c02d212a2494153848704ee3ecc806846701b603cc07c402d924a0a9c24382771f66119c5de8be10b4600b412b850d09ba10fc18985d517c500b65de8925054e121c769909516ee07045c4401d97ba007400585bc803b2f74055801d16ca2fe405c842908ce2e3c5fb85d5222600b43e9871d176a2f0c145887d048619e486f8b7c805b00ac0ab802c8173119c8698b8f02ae15d4134802b1786016c14181b2803b2d945fc81a9082601448a58043003a05a452d8b7d015a428c085401d817204645e18a5b17ee007414585d516fa110412441198352119c5e18bf704d20a2c01588bd003502e626b812281572f7405584870172119c09d80f9023245ac079c5d501e6104207cc0f917f904ee05c84d709b615d45fc84670276119c0e6871d17863b2c5c7413b970a00445d640b98852119c5b58b5d16a605642678b590172030c7d5852f16d2001c3cc81e921162d9a055cb6502761e840558bd48277121c5fb857517f205b40d48467178604b413440ab97f2188405541318b42175426791130282143a008c157099e01ac008412382e606a420981df0a360b1c34c85ff080a048a096c287039a3acc00d41278886431a06dc46701b62ff208ccb91099e046205ccb5916a602e45ae411989ae2da45e28487172201ac26d80118b4a0a1c1b780110c2504365c081c1178903e65c980c3178d03ce3d68f0f0f5644645c88ecb1789036e2438b91176e03cc5e240d580560a740a48408817303cc5ab409f807e3d3c06a83a101b501e603c809e81073ff487940798c7602e48068079010603e408c8e0f021a368208cc0f9088a02e4093808281cf31ac0868c28817301e40448143027501e604185d50232002c22280e7124a00ec03c857b1da6425413b8145024e02e467c838d192d049e2bd812681cf046422280830112039c61a81278baa11dc24340e7823202940058043010617542d0808901ce049c0368c0e81cf104c1c384d7008604940d481732296077c07781270a361afc3008829104e206420383d901ce1e343a481a2824f10a4222841308ce135c7958a870af221643d584cf0f2e303c85381a902e6452c8b885c90aa2077c7bf81a7023e0d9c1b5851b016618047c3859a823318ec07cc0890106314449282a704ee40342ea80f902321f6c3d8844f026104662ea85a108ce16b408c90928107135c09680830016054c8068fb31da6115c0934153810604b40448143888a119c26b8c6b1e5602d2041c4670276249415380830c7504ee0448c50825b0224096800b02763ecc324413b8276002c63680dd08ce050c6148c35090e03cc6074143808a10a40d48c29186a121c01381e7050201bc00d87610e661c2c04e87a11efe301c0a284890206133209dc00b0af60c44636412d811218ec096846701063142096c63b0af60c4462a4083a01a3ecc84a8dc5090e37f40798d20803716947cc919b05820db4041801b0285049e195892681f3309449290950af609dc07c8cf0822310b42a08456813f18ec044812718de15ec8068ed3212a04442148045013e34e2088cd23071a32f204fc111013e0e34650409f8186027c65a41278112049c806857518ed049e044812702760114214812d1f6631ba09dd09518dd04b669f8ddb18ee38642bd8ed3090e0dd466e412798ae3ecc73a41238352014420981732296077c68b916f0a35038607083dc8223369c0618dbc81f336cc18b8d9c808f057c207804681e7133c2d2806f03620a043b280110ee903861b7861881870a2418b40b5858a40cc86340ab8baa40b2019c04904160c9c030402d853a444c1864013802600b422a803500923b02009c013006615ec6218c6f015631442bd80c280c714b461a4013806600b4305831901c202d4016860b0066181c0318e3b01f210fc01a83491952173c71b816901e6105c00981a902e6452c32081df00be04fc86d8f7f0dee0b341be80b3075e0d1c80c40f39952054c68440e1805a00cc30580b500c611ac20b85cf1e821e840ea8415087e140c0cf84790f5a1eac0708ddf1c56388c68285a502ae3b22070c4291c6e34246f184e31c7d035e67b8153192902d604780639cc638bc03180ab805a181c019854b055e1572033d0290e3a) (ReplayFast.packedGroup 6 0x54009850d04ae00d4029804b00ca025c243808f1fc201e476789250a3a09dc25d9027070a0d246548e3b04d2154c18a89a2811f006400a801304ae025c03c808f01d2149a047c019002a004c025807904ae025c28689250032005424384670026012415b8211019a10fc23c87ad0f763c3c08a8e3c80f3006400a80698026095c0468097011d019600c80150026095c04b8e248097006400a801304ae00d404b808d0096428403c404b80320054009825700d2023404b84290a1a012c032905d011f006403cc0151885019600c8015006a36c46108d99124a3b5426f806f04ee05140988cec8097006400a801304ae01a40468097085214340f7806500960f2426f825d087e00a4233847901ae1eb42d284a91a1608b4686404b8032004c2bb8c47009630b2032c019002a004c0748019006a012422a8065002a004c15c831d1f1a14742c8847280d3006400a801304ae02340348019002a004c12b807920ba18d2034c019006a01a4850807880d3006400a808f0052006400a80130a1a119c0348925019a09dc21f84790f5a3c3c3af80a90a5a38a41168e26815337f46fd85a10191023e00c8015002603a4034c069003101e600c801500d3004c876825680ab00e428d404b888608b2014c5db078d006600c808f005201545b24029803201542a780290032153c02a8bf10032025c12b857b1daa05c403c842900d217bc0a2805508d2434c24d852b113a2eec76a8145124a09dc03480190bde1a1c02540798032025c12b8ed502e2051449282770af6153c02a80690bde2f6c5e88b890d0e133c025c339009501a602a80690032025c12b808f16d242545c8857b090e153c5f98ed3021901a603c8019012e095c76a817106e23b4c767805500d102562db893880f3178400c40698be2121a02ac095003100e615480930d3217fc31484ea805314145f8401d8b4601e200cc019179e00a401d801d1e7218ea00ec019003a38da014c12f0033015400e8bf100323b5c12b803b077a40342438ecd203e02e45f18bbd175e2ddc0a38b888033015400c82570b7a002c054401980aa2fe400e805500322fc40148b6500723e145fb857508d62f0c5fa8b7d176a16942a985db050609bc16081e1029e2e3c121809f0e4a1c7c24387c50f5a063415486a305f6172c09388910d8a2fea01ccbf70aea165c11085fd090e412c2358bc30b3a2df45fd809f062a059c2ef8625171d00a65af8bbd17c211ac2ba8baf050600a47c28b7701be2f44209818d05521a8c0708fd70126197c1328be48053412c1108b7701be2f4200ccbf917e2169c2ea85a100323e140148b65007201a40f0841b08ae1104118860313ee154c5fa40699f0a17545da82fd0a562f0c0638b7c807310a42ea84690b4e00ac01c892d03c2106c22b8441002e02741b482310c0610bc4f889f70a5610dc0fb8bc28073168407980b4805311a45af8bbd17be0a2c5bb8029175e0bf42958f810b5a053c3e9913b041e0782014c4690932035416081e1029d00662ea804317e22f745b28039015600640ba913b125a06a40f0841b07de005c059802908260df48a581df0e6a0dac1ae833704b23e1c29f843309fa2ee427880bf05d601a2014c1a900a224b4058841b03c244ec2d3916b1f8e048c1ef854704a2046200cc5a10baa11a40148413031a2ed4020854704a211041508f331416085c160801903ca140c2788479079a1eb41b6875f04ea2f0a014c0ab176a038c128844103e22e3c2ea846917862df41ad802917f6039c2b540398baa11a42d381ef053a03043d08175227624b40d481e108360fbc00b80b301620144091841306fa452c0ef873506d6140c19b835d1f0e10bc219843f017e13c423c82eb0f5a00e43af801b1791048e1f58175057a0e047e386111dde0ca420c81db01fa426c05140c1818202ac079c18d053a00ac2d085d508d22df40a782431a221c7c33c87ad09fe140c2bc40ab8b42175405540df813e059c5c481a9025902d62348b8f090e02d45fa40c1971e0a7401585a10baa11a424380df02aa02ac3908d1116fa1ccc33c868101420c545fd80c10a323c42073c2c122c502d60aa80d481573c9421f80aa813f02d406f40898a76027c1b4849480ab022400e805501e6039a085c14b1f8a06c2073cfb3124a0a9c243900d1cda37447058429008a135484a8ed31a620dd4667405581e6015205dc3290922150a02ac63b124a0a9c13b900d00aa374c6e084870b421754222865680ab403476980e7212a11a476a8145124a0a9c13b810b199601547248e551a2607c421480450baa0284493852b03ed015684a8ed3124a09dc1538ed5028a4034073810b199634bc18a81e701420dbc65787610e661d4c02a80ba821738346fb8c9d19fa37b42148445008a0c54081806d014200b405d87370e5e1f6c38381f30b0103ce76b863a81cf009c0128c8e81b7009c0128c92818f053c7c040b7862a20f205aceb30361022600e808901e602d431d8c6f18a201142148575016e115c7928c6b180e042c61440b7a09608842a085fd090e02dc89d81e11f8e16ea05bcc07185230d40dd8c0e816b18ec63780db01e6039c0828c6d0082115c2168f6d0a56113c23485d518a22a1c063913b06ae106c1f785030cbe180c05b80b518e9031e2ea8469089e011421485a118d6301c6078c35058a)))) (q (q (ReplayFast.packedGroup 6 0x2e406a90951da6057c05f80a11ee6031a016c487002600b4103820901ce03cc84a8ed304721124022815900fe0762016c48700260254016824b01be075c84a830502a500b62438027030e4254016812f02a2062c0a68449008a040c11c875d0a5904be84a81b10ec21ccc183402d825e079409d81890892011408182390059061e04b81d501ea08e40818489064a3d541684095890e004c769825b0496023404b80f5051a08e422480950a823d3c2478241056a14b416185370b7e3b1c11e85cf0ed20b9204ac0f5012e023c1318457211e17742a988e70a4a025207cc5410bf63d3c170832c813f121c0098297030e0c5c14382ed08de1c9404f87650a5a03e40a641878026061a18cc7a102a10c5e1048303810e039a14bc0130276021c0a0418781aa021c06640e181ba0c0a044c4931006061c0708088848711c41214285862a269a127c9250af609dc24383e304510196244806484773f2c12742198d021a1c0fd406f83ce0a1403741eb8e5e411424182fc821b004c06f40ef802607a2057c4a101de02ba07dc29704fe0902069c10d0476045202cc0ad007e03ec18f80d30a7a07ac02c8218838b14cc14281c4808f142406b804703c50076093801d02e10c4e013802517fd09567678fe10192051c08e8402819f11542a38f1b04aa3abc85780cf1ca50c4626b846f0032095a170c48305c10c367ec83290c8e3a9a185c22b025e00740a842e18cf20b82183c1e3039e057210dc5cf1dfe086a182c0a11ee60502180c16b05f9026e04d800280670efc01942fd804a410a17cc16b098d013e236804e802311bc008421b859e0022037c06f05f1085e77c84f8817b085c7da821a801f11b4343816b09da1ee43de872d0e66003c05e42fb8a92125c7a742f78e06102c38242f58fea1ee2179d0cd02a50bb623783d6839b122423781cd0e421ccc168810303d10b86277845909d1073615381cd090d0b4615384cd090d0136015804c85930a7c8364107820e04040eb405d888e017205bc101016d0b1e46a839511a50afe0c5839b03c9006600c849e8577006422942b780320eda157c01907210a9e00c82f4853b006430b4293803217a2148c01921890a2600c862e850700642fc427980320ec213ac01907a5069600c81a484df006430e4177803205da135c019112909a600c908084cf006455a426580322ac212fc0191d1d097600c8b3684b7006453d42598032318212bc01918bd094e00c8d80849700645b0424980323052123c0191819090600c8c32847b006463142378032330a11ac019165908ce00c8ac884630064744422f80322fb2116c0191b9508ae00c8e6684530064702422780323a0a112c0191d21087e00c8d7e841f0064662420d803238ca105c0191c69082600c8e2c840f006462c4201803239ea0fec0191cf107ee00c8e7e83ef006473b41f58032316a0f9c0191d0d07c600c8d7a83d300645f441e58032326a0f1c0191981077600c8cc683b3006465f41d780322de20eac0191809074e00c8cc88383006464141bb8032329a0d9c0191d0906be00c8bee835b006473e41ab80323a4a0d1c0191c5d068600c8d60833f00646c14199803235e20cac01915e5062e00c8c7a8313006467d417f803234aa0b8c0191a59057e00c8cf282bb00646934159803234920a9c0191715054600c8d1a829b0064683414b803238c20a4c0191d01051e00c8d7c82870064746414180322efa09dc0191bc104c600c8dfe825f00646fa412d80323802094c0191aa5049e00c8e06824700647314119803232da08ac0191b7d043600c8e6481eb006462640f380323982076c0191c41039e00c8be681c700645cf40df80322f3206bc0191b91035600c8dac819b00645d840c98032351a063c0191b3d030600c8dc6817f006464640b98032309a055c0191b99025e00c8c3e811f006462e408d803229f203fc103005901e63ab823680d31bec305404f8912013a032c315099e0284325404b82fe13fa023c489062a040402340299bba08f200cc07900520064009806504ad00a600c804b006a00a403c801304ae01a41e7860c80d3006403c801304ae00a40348ecf0c1901a600c80790026095c04b808d009601a47668c4280d3006403c801304ae025c24380291fc2012c1c280ab1daa408449280cd087e38ec03f85530bb600a400c8035009601e4009825700923f8404b80ed0a2636bc0348315195101a60a28fe1011e268c2db806881570064025807f005201e40098257012e121c1c2808d1fc215dc23f8c211806176c2a98513062a0574047860b0d2e0ad42e18525129e26ac4d183a50df6266a047c1e31352269444c832f00d313cc6dd40298032012c03c801304ae01a476a81950156062c30380290032004c04740ab80f2012c07a806980d20062054cfd9065212446dd407f809601e403f8ecd015101fe03f807901563b3c05440ab809601fc03c80ab0032004c12b80a90a9e40846d58ca51bbe34140a384868157006401a83cf015101fe00c80790026095c88580790096006405c818b0c0e02ac03f854f124a389c2438277089a0ddc00440b980f2012c07a80aa816b065476a40ab80f202a600c80130c62095a047c0090d7e145c1fe4079802a0062025c04b003200540098257012e38da025c019002a004c12b804b00cb025c71f404b8032) (q (ReplayFast.packedGroup 6 0x6e00381f5002a04b40f481b3052211bc18381230e72016a008c007090e0a9c00881f5002a04b414381e908de04b401180750e4a1c743b287970366048c0d4801b01ae0b1406e81488023001c24380150022075412582470142073c397873d08be0902008c12d036600440ae4007859e010c0038027082600940d4816f06f2014411a8aee804b001c1888025002a07a4018822700460a44091812d0852019a013c7a1090e089c09680c302b9001e17d8027082606140fa800705520614209803901263ca428d81130cc600b4018c15702b900b60cd81f2804f1e840fa8487002a009c0d7815300220502013c023055e04b40d9846f090e0a1c03a87270522016c24380110631001e0d4800580aa077a000c005000206b41048567000e03a449280f303fa111c01684870566009c100402d841206b40fe85dd0aa61174098402780ba04c2003c1990412024407340018346001401380310002001c0be821c800f00140f8808b03e900060138001006207c42848007043a03a449283c50c0e086c28e82d90011001e0f8802d0002001c0f880370622142404581d5048e03d4244806d099e0bd48794031804e072c14d8001000e07c404f846d0a1200c40d781dd007a05c2018c0270002001c0f8809f08da013c13f811b020e072c2848031055a02440eb8153019a122403184b0809f14240a081e5031200f62448083039d00c628e8840800f009c0f883c9000e00b60458258800f00040038027079207c42848081009200b410d851d006203ec01e816303e900f631580ad02f2223c45882b90406181c02c820508aa1292018c31104ba095c114805902c600c4116402d87920c4401b808b048200b406780f500ba023a01bc08b04ad00c62968eb3051d001e01383c9039500060d18027006207c4032803707663f840ea825901ea023c2a985dd088e090416185a50872205c3f08001000e1cc41b14037804e15540e54031804e063c01b8fe100620964046808f007a02e4120811d01e900c60458030806f009c0c781ca8063009c1298233006200f47f080c9028e100c08e81288063063c31940278346009c03f8487006207c428483f9006e013c0178056809f121c034809f0a120ee43ec87bf009e02440eb403784ae09640ea83b91e62013a018c02700fe121c01f80310a120fe40fa803700af087407489250c0e00cc28e805713b1027e048822e803b007412f403780fe009c01b803080d302440d7405781b2158412f4031890e0924129821f038611b43439027080633942149128804f068c03f8487004e14241fc803100d2015c7d6802f043a3b3c019851d01d20c341a4899913ae025418a80ab03a2045204ac1dd017e046411b811d03c9015e24383f902ca142412c819d03aa12240808095087a3f842ad808f01ea17742a98056812b20b416f88a080d300c424380270396024476781d7035e050406682f900c73f142964031804e00dc031851d0366121c1fc85090f9e00c47d68033204e0bec07481490bba27642db85b90c1636ec4ee8ed101a20e247b283830d7a1c02031c027006e121c03f82591fc2023c07a85dd0aa6111c22e824080af22fc4528069115d00de04881e8804f01fc1248253004e3b3c0648037025214b43af87e100c500de24381c101920c540b5848901c6040c00187370eca14b4094402780fe09241298487006e02540718ecf204e01ec064827519ca09dc094802704720b0c1cd836f1ee609b413d8761000e1c5c3a887b9033e1e6c81a852b124e10fc22b840300ae10ec25980f8812b094c12a812880ff068c032c08b03e1018e129840302523f8421c8146800b001403f857b03e900b612380b901ea09042678429061d009676981f4801f1ccc04e82fc800b004c243802d00c6001410081ad0412039c14a800f040e42547698ed502b207640a280a101e604c41cc82c303fa45040f5400f8412004c1814005890e0014007825904be42540b880c3024d003e24380050026019404a8097021a06ec10690950206122401285a1029a01b4267800e812b121c04a846d0d0e0ee43ec87bf013e092c0eb9095091205ac179409f890e0ee43eb87330fa63b1c14a809f018342540fa409f813e062c24483010312003432e409f824a073c15f4095841e095c84a817f01423dcc11440659da6095c03287a1048d01967698097090e0ee43e98121048100160098095090e0014086820d004640b42e785d3001100162438013010e08bc1dc85d70fa640b4763800509b20502031c4870026018c04f80c7018206bc055825904be077406d909508da1a1c0b5806502e1031e1d482068183121c060809701aa04340dd820d212a009c0b5846d0d0e01940a640c180260ea424382570172092c0ea83b9020612243eb873305a1027e0098071062e027c05581cd03b9027e03882a7053a0b4c243801308de01d439287db013e0ee406a81cd0375027e038820f039a08b2031c487013e3b4c12b80b904b2081c04b83b90fa63b1c031409f890e004c169809500260c5c009809f045e033406f85d7005640b204fc46f02da008c03a87250fb6021c106902d01ca173c004402d805a3b3c03f81f4812b06bc043820a80ff004c0f48087034500b62438013005a06bc10581ad010e096484a8ed302e2077405081cf0e5e1cf422f8126805b121c04f802d0182) (ReplayFast.packedGroup 6 0x532008c01d0022022c01b401d8022002424380010ae207d2008c009090e000400e8d43002100760db81cb0012121c05a8000801307a4001c003070e0054024800101ae002401b801d0422022c07a8257011e096402e8240803b035c20080370012022c0248387002a084412c808f01ea177408b4009802a002c10e8ecf09e613dc2a28037002a181c004821b0a2a0b62001c001036e07a4005801500063b34810821d005e13cc27b807b00660e1c0f7800b06aa06dc00e838f0392071c01081e3062a212485b80eb1fe900861c781bf03920b1c0de401d86fe41cc32040038016124c00a8299070e07bc0058355056a009400e802102c2120c7f0802b037604ec18a81011f9e000c29580790e6d00ae1c381ef06aa0ad4045802480430e1c0db820f0042083200ec1610039009614c8387036e075404b8021862a02dc1fc82df129900760058483002a00ac16487250fb61d5c3b2801d0a5614cc7c6808b02950076238802b00e600740f240138e660132005c001006a10b422a802100160cd400a80130682109401a8309002a182c009861f0a4200b2005c6bf00420d1401a842d08aa36ec00a800b1f6214ec01281ed01e21902012c01520cd008601a842d08aa005401280210d7e002c34b84f8804300d421684550612005430580250042085c1f2802d84e607ca012c0150026148401280210d7e0cc419f8035085a115400a80130092002c7d8824504c236e2012c021066200d421684551b760054243802d004a129c018800b007a0fd401c86971b7615241988035085a115433286ff07e2190201ec331006a10b422a8dbb005a005400585490cca0cfc7d88261125201541f2803d009e109a02ac035085a1154016802500620cc46dd80150016121c01cc03907d61902027c0d301d900c6012802d090e00d421684551b760cc400a83e707e60fb4018800b00731bcc1d080548063002434b85490cca1bfa012c01500261482010c035085a115400a8013004a008435f84230526182c184833d139a148400a80130d7e108c14989e3097a2762016c01500261afc2904021804a121c01a842d08aa36ec0408015002601240f98021094e06d4810817b090200e40278fb10d2e14ec2a4832f0152140409b80550b8200cc1cf862d0cee1bac016803105c6068a018c015002600f40f8803101d900b6190802d139a12ac4f140558b6e1bec1b9404f802a00d42168455001500e6024817b204200d46dd852b0102005427c84fb0d1a1a5434b8145026a002416a85cf0c5a0a0c0ca825d1f020232010c025006a10b425380210072121c00a80ed0026100c1fc8035085a11546dd8fb10a92034c320804f1e8a017c2948426809f00540cb4031811603d2010c4a703e600940108487002a00c41fc81a28063005400981f08043005400981f1006a10b422a8dbb002a004c024803100720cbc010803d1e8a3bdc20f402d93aa1bfc1f789b1005a0e540658996807b068c0a481b30bba154c4f040219b76152429d86971f6216dc37d86f71f5a0084320402d93a6214c26089c88043121c01a801500260124016850101960dcc81580c502720082016c035085a36ec197848708aa012400a80611fbe00b40dc89570756265a01cc455002a002a018c0150026012401c8031007a164c31c83a6807b00540d184bf00be190443281bf05b613e400582f70b72233a01ccf45083e0d9425f40319396274425584ad13b641ec42a4025806200942b88015002600e411e8e410116067a01cc69b214a06d2012c571006a10b422a80150d7e0c24012833d0072043c01a842d08aa0054009865b0116051a01cc035085a115435f83091b7600e401a8309002a182c0098403028e08fc1294039802a1afc30580130a2a14845114025802a1afc30580130512092404b808f0a2a00942f98a2313c6284407b83ad143612b44394031806a10b422a8015094e00c401c84bf09f613e40c9893b0d361a8c77c827d04e6002a01cc3090d3613e2018c0150026148434d8035009219042808193006201847f382cc806f00540d14031802a3d44320402d806212b4255884710ae00b44384031806212e4507896d005a273a018c851107e2184016c2dd04f1009e0948403028e032408e8252804b025c1ff823c803b168c0f381fe803702440dd400b8c0e0022002c48704520a7c120400183ee00040028fb30036007484a83e1201a07e4243804704be002c115401d8002001400d801d036e056a00ec001000a006c7d9801507c215ec8068925090e09bc13b801d08da1a1c012815302e209941338189031605440af8103091210a402283150135009626780250912028427687b90f7a1cf4399845f06020502012c1dd023204cc0f2401d845e05fc107822b045a0114127401b9f66409c04c84871da60f84284830b00160072002c0050001004600a8077035d00160028214801f0214006c259001603d2003c1f1036602940914005802a001c002800d002206a40fa81e903c604b40b4848900461724113906f0e4204fc007917e80230c440fa801503d201ac148822702460c1c39787f503650036002800703ea00540f482a7090e0c441678023025a0a1c03a87250e3a1c843ed87650f2e1ccc0f182270366048c244836105fa1a1c2d18183089200342d88f69034a408a002c0110826006c0d481730009))) (q (ReplayFast.packedGroup 5 0x7c017800f00320a9c243800500ea1c943ed822703c600ac01c8361006a049a015c1fb028612bc0d5400f805a06a4017801f0c060144001800d090e00540f481e1227624b40ba81a705820b2c776836d1f8e005c04e80050576115c18483811dde00cc018824d0286006c2ab4003801a121c00f802f002a07a40019095124a0a8c8099027061a1aa428f83d5001e08644d382b708da011c015400f844a08b4100820f0d060a12006c03b001e07e4006403b801e0302015c19f028e1794015400f80e2003c0d48214801f00040c0813d0162027401790e906da45c4038801f002a07a4007841303c2452c160811f06ba0d9c83e860322860bfc13b80328073160c12f85d90461007e00f8000806b086443e401f805a06a402887a1227624b40f08175002e007c05882cb006a00e41289143208a151c05e85c706b2088c0ed4039805a42540fa8039006a00b40f082cb058224b4058809d22760db40d48051059e010c84a801503d200cc13b826921a209741a54039806a00b40f082cb227615043ca4033804601ac0918429008a00cc01c812d0afa035a01cc229045a16940f38fe304e100d60169095007200d407a4039805a078417582ef125a007c00b81a902ea0bc40ed80b1002a1e8408f835d042617f404e913b06da42540f48429008a00d412b8241062601bc05c4035805a07844968017035205d417881db0162077c00a87a1023e0cdc1678043016644ec01a803783c20bac177892d003e005c0d4817505e2076c05880150f42047c1ae821306d603f4017913b1de2437413580a2806b13c43398f87086500ce12f8127015605dc2be400f801e0f82016c3e10002003e017801503d21484016800e806315a40188a030d9227fa018c6c30daa2802017c001202608540d4841d000205d428c81de805b350c2e2402b828e03240148128800b121c1438004805314cc01481c4804f3b5c00040258906053c00ec0a105f90066038846f0032080200dc1670f42074a004c0ef002a07a2001c0011dae000c004902100fa16e42db804b08b60b9a004cecf004a0e1c0008ed5032202ec76b8fb300160024029811b003a035c00d802d005d002e0008ed703e1000e0008ed71f66009476a800b09ee2494158802b00a6000c013402b804a000476a89250562002c27b8ed71f66009c004802b005f0244105402783420cb4013402b9f6600040158ed50322002c27b89250562009476b802f02360e1c05d801d005a035a017c1bb065a0252016c0090122042c09d400b80763a9c00581108057404c00040258076428424340218122004200ec01102be062c0c480ff062a0244140883d0556) (q (ReplayFast.packedGroup 4 0x440f8400780160084002400380a6000c0e540058346000e11a800d00020b3c02180050006001c0f1400581c20032001c00302ba0284006801503d2040c000800501ae005c0a4800f04421d840098486802f035c00a81e9020606cc0848122800f0224003400f801a17f40d9800302ba000411082a5090e04b40d880d6801b0014001801503d20574000800d001e1c8400b873301ae0414822802503c5003e0078005044e001c096828b001a0004001815d08e200540f4802300ea090c0aa81e3090e3c9440184130b1e1652007c005044e001c096828b001a000411a82cf0086000c00782a1031a035c00b824303c600fc4018493015e14e411d4017825a079c0028227051606cc001815d08e200540f4802300d61c9438e87652336048c21480450fea04ac383400f801a089c00280010006057400a81e9004601c424382bd02aa0b2408290450e42078c2418733003900360968005044e11c40a4801503d206cc2e8802901ae003424382a100820a2c0918457014e3f0a006c1b3000605740028227002a07a4011815505921c743cb82c5024500160fa8027000d000e01680c10f4200b40068487003e00bc00a80030002078489d892d02ea15d47768fc7002e182415d8457061200dc2e0803105d2006c16b4003802a07a40118003001a) (ReplayFast.packedGroup 0 0x2001400480070005001676b8009000a021c0fa40098012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22856 : (runProg 6 (evenMask 217) (s22856,get4 s22856 0) p22856).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4237 := (m.poolC true [14, 55] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4305 := (m.poolC true [19, 61] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 46] [58] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h44 h47 h71 h85 h98 h103 h108
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u104 := (R u103 (R u101 (R u71 Z1988 71) 101) 103)
  have u99 := (R u103 (R u101 (R u71 Z1997 71) 101) 103)
  have u111 := (R u103 (R u101 (R u71 Z1999 71) 101) 103)
  have u119 := (R u103 (R u101 (R u71 Z2000 71) 101) 103)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s22856 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3866,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z909,Z5787,Z909,Z909⟩,⟨Z1627,(R Z6904 u85 85),Z1627,Z1627⟩,⟨Z2903,(R (R (R (R Z7607 u47 47) u85 85) u104 104) u111 111),Z2903,Z2903⟩⟩,⟨⟨(R u103 (R u71 Z346 71) 103),Z5082,(R u103 (R u71 Z346 71) 103),(R u103 (R u71 Z346 71) 103)⟩,⟨Z1100,(R (R Z6081 u47 47) u111 111),Z1100,Z1100⟩,⟨(R (R Z2112 u97 97) u109 109),(R Z7193 u99 99),(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,⟨Z3173,(R (R (R Z7808 u47 47) u104 104) u111 111),Z3173,Z3173⟩⟩,⟨⟨(R u44 Z578 44),Z5352,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6450,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R Z2380 u102 102) u109 109),(R (R Z7330 u85 85) u119 119),(R (R Z2380 u102 102) u109 109),(R (R Z2380 u102 102) u109 109)⟩,Z3313⟩,⟨⟨Z707,Z5505,Z707,Z707⟩,⟨(R Z1495 u85 85),Z6761,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2668,(R (R Z7466 u104 104) u119 119),Z2668,Z2668⟩,Z3595⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z4307,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u27 Z941 27),Z5844,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1654,Z6947,Z1654,Z1654⟩,⟨(R u121 Z2939 121),(R (R Z7652 u99 99) u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u1 Z411 1),Z5139,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1132,(R (R Z6216 u47 47) u111 111),Z1132,Z1132⟩,⟨(R (R (R Z2217 u99 99) u108 108) u111 111),(R (R Z7225 u85 85) u119 119),(R (R (R Z2217 u99 99) u108 108) u111 111),(R (R (R Z2217 u99 99) u108 108) u111 111)⟩,⟨Z3203,(R (R (R Z7844 u47 47) u111 111) u119 119),Z3203,Z3203⟩⟩,⟨⟨(R Z616 u108 108),Z5382,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1354,(R Z6605 u104 104),Z1354,Z1354⟩,⟨(R (R (R Z2486 u104 104) u108 108) u111 111),(R Z7367 u99 99),(R (R (R Z2486 u104 104) u108 108) u111 111),(R (R (R Z2486 u104 104) u108 108) u111 111)⟩,Z3375⟩,⟨⟨Z727,Z5613,Z727,Z727⟩,⟨Z1513,Z6787,Z1513,Z1513⟩,⟨(R u37 Z2703 37),(R (R (R Z7496 u47 47) u85 85) u111 111),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3663⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4959,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1005,Z5965,Z1005,Z1005⟩,⟨(R u44 Z1823 44),Z6976,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u121 Z2979 121),(R (R Z7681 u47 47) u111 111),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z484,Z5184,Z484,Z484⟩,⟨Z1148,Z6302,Z1148,Z1148⟩,⟨(R u44 Z2239 44),(R (R (R Z7267 u47 47) u104 104) u111 111),(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3265⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z5415,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R u91 Z1388 91),(R Z6666 u119 119),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u98 Z2579 98),(R Z7398 u85 85),(R u98 Z2579 98),(R u98 Z2579 98)⟩,Z3445⟩,⟨⟨(R u8 Z791 8),Z5691,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1541,(R Z6812 u85 85),Z1541,Z1541⟩,⟨(R (R Z2803 u102 102) u117 117),(R Z7533 u99 99),(R (R Z2803 u102 102) u117 117),(R (R Z2803 u102 102) u117 117)⟩,Z3747⟩⟩,⟨⟨⟨(R Z188 u72 72),Z5024,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1037,Z6018,Z1037,Z1037⟩,⟨(R u37 Z1883 37),(R (R Z7014 u104 104) u119 119),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z3100,(R (R Z7770 u99 99) u104 104),Z3100,Z3100⟩⟩,⟨⟨(R u27 Z518 27),Z5314,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u8 Z1218 8),(R (R Z6384 u47 47) u111 111),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2345,(R Z7298 u99 99),Z2345,Z2345⟩,Z3283⟩,⟨⟨Z685,Z5463,Z685,Z685⟩,⟨(R u91 Z1425 91),(R Z6723 u104 104),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R (R Z2646 u99 99) u119 119),(R Z7426 u104 104),(R (R Z2646 u99 99) u119 119),(R (R Z2646 u99 99) u119 119)⟩,Z3521⟩,⟨⟨(R Z828 u72 72),Z5743,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u27 Z1566 27),(R Z6853 u99 99),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2868,(R (R Z7570 u85 85) u104 104),Z2868,Z2868⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3875,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z920,Z5793,Z920,Z920⟩,⟨Z1631,Z6914,Z1631,Z1631⟩,⟨(R (R Z2909 u104 104) u119 119),(R (R (R Z7618 u47 47) u85 85) u111 111),(R (R Z2909 u104 104) u119 119),(R (R Z2909 u104 104) u119 119)⟩⟩,⟨⟨(R u8 Z366 8),Z5086,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1104,Z6086,Z1104,Z1104⟩,⟨(R u44 Z2130 44),(R Z7200 u119 119),(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨Z3181,(R Z7812 u104 104),Z3181,Z3181⟩⟩,⟨⟨Z586,Z5358,Z586,Z586⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z6474 u47 47) u111 111),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2448 44),(R (R Z7338 u47 47) u111 111),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3319⟩,⟨⟨Z711,Z5527,Z711,Z711⟩,⟨Z1501,(R Z6770 u99 99),Z1501,Z1501⟩,⟨Z2676,Z7478,Z2676,Z2676⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4633,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z970 91),Z5850,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6954 u47 47) u111 111),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u121 Z2943 121),(R Z7657 u99 99),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z429,Z5153,Z429,Z429⟩,⟨Z1136,Z6246,Z1136,Z1136⟩,⟨(R u44 Z2224 44),(R (R Z7233 u47 47) u111 111),(R u44 Z2224 44),(R u44 Z2224 44)⟩,Z3208⟩,⟨⟨Z628,Z5394,Z628,Z628⟩,⟨Z1358,(R (R (R Z6610 u47 47) u104 104) u111 111),Z1358,Z1358⟩,⟨(R u121 Z2529 121),(R Z7373 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3394⟩,⟨⟨(R u71 Z752 71),Z5643,(R u71 Z752 71),(R u71 Z752 71)⟩,⟨Z1517,(R Z6791 u119 119),Z1517,Z1517⟩,⟨Z2774,Z7501,Z2774,Z2774⟩,Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4980,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1021,(R Z5978 u85 85),Z1021,Z1021⟩,⟨(R u44 Z1827 44),(R Z6980 u119 119),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7699 u99 99),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z496,Z5190,Z496,Z496⟩,⟨(R u71 Z1180 71),(R Z6320 u104 104),(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u44 Z2243 44),(R Z7271 u104 104),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3269⟩,⟨⟨Z673,Z5427,Z673,Z673⟩,⟨(R u91 Z1392 91),(R (R Z6680 u47 47) u111 111),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u98 Z2584 98),(R (R Z7406 u47 47) u111 111),(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3460⟩,⟨⟨(R u8 Z797 8),Z5717,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1548,(R Z6817 u85 85),Z1548,Z1548⟩,⟨Z2824,(R (R (R Z7541 u47 47) u104 104) u111 111),Z2824,Z2824⟩,Z3787⟩⟩,⟨⟨⟨(R Z192 u72 72),Z5033,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1041,Z6038,Z1041,Z1041⟩,⟨(R u37 Z1908 37),Z7024,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨(R u57 Z3106 57),(R (R (R Z7774 u99 99) u104 104) u119 119),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u91 Z541 91),Z5326,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1229,(R Z6402 u85 85),Z1229,Z1229⟩,⟨Z2352,(R Z7305 u119 119),Z2352,Z2352⟩,Z3295⟩,⟨⟨Z689,Z5476,Z689,Z689⟩,⟨(R u91 Z1429 91),Z6728,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2651,(R Z7435 u99 99),Z2651,Z2651⟩,Z3545⟩,⟨⟨(R u65 Z859 65),Z5750,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1586 91),(R (R (R Z6858 u47 47) u104 104) u111 111),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2872,(R (R Z7576 u85 85) u119 119),Z2872,Z2872⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3882,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z929,Z5811,Z929,Z929⟩,⟨Z1643,(R Z6933 u85 85),Z1643,Z1643⟩,⟨(R u121 Z2931 121),(R (R (R Z7624 u47 47) u85 85) u111 111),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u8 Z370 8),Z5100,(R u8 Z370 8),(R u8 Z370 8)⟩,⟨Z1108,Z6170,Z1108,Z1108⟩,⟨(R u98 Z2160 98),(R (R Z7210 u47 47) u111 111),(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨Z3193,(R Z7816 u104 104),Z3193,Z3193⟩⟩,⟨⟨Z602,Z5364,Z602,Z602⟩,⟨Z1307,Z6510,Z1307,Z1307⟩,⟨(R u44 Z2452 44),(R Z7344 u99 99),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3326⟩,⟨⟨Z715,Z5591,Z715,Z715⟩,⟨Z1505,Z6776,Z1505,Z1505⟩,⟨Z2686,(R (R Z7482 u47 47) u111 111),Z2686,Z2686⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4938,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z980 91),Z5857,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u98 (R Z1762 u97 97) 98),(R (R Z6962 u85 85) u99 99),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u57 Z2950 57),(R Z7663 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z443 65),Z5174,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1140,(R Z6261 u104 104),Z1140,Z1140⟩,⟨(R u44 Z2229 44),(R (R Z7243 u47 47) u111 111),(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3233⟩,⟨⟨Z642,Z5401,Z642,Z642⟩,⟨(R u91 Z1379 91),(R Z6617 u104 104),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2552,Z7385,Z2552,Z2552⟩,Z3413⟩,⟨⟨(R u71 Z761 71),Z5655,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1521,(R Z6798 u104 104),Z1521,Z1521⟩,⟨Z2778,Z7509,Z2778,Z2778⟩,Z3694⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5003,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1028,(R Z5998 u104 104),Z1028,Z1028⟩,⟨Z1837,(R (R (R Z7004 u47 47) u99 99) u111 111),Z1837,Z1837⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7719,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z504,Z5217,Z504,Z504⟩,⟨(R u8 Z1204 8),(R (R Z6332 u47 47) u111 111),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u37 Z2294 37),(R Z7281 u119 119),(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3273⟩,⟨⟨Z677,Z5441,Z677,Z677⟩,⟨(R u27 Z1399 27),(R Z6710 u119 119),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2594,(R (R Z7414 u85 85) u99 99),Z2594,Z2594⟩,Z3488⟩,⟨⟨Z810,Z5725,Z810,Z810⟩,⟨Z1552,(R Z6830 u99 99),Z1552,Z1552⟩,⟨Z2860,Z7554,Z2860,Z2860⟩,Z3800⟩⟩,⟨⟨⟨Z247,Z5048,Z247,Z247⟩,⟨Z1066,(R Z6050 u85 85),Z1066,Z1066⟩,⟨(R u37 Z1915 37),(R (R Z7030 u47 47) u111 111),(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R u121 Z3132 121),(R (R (R Z7788 u47 47) u99 99) u111 111),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u91 Z550 91),Z5339,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1236,(R (R Z6418 u85 85) u104 104),Z1236,Z1236⟩,⟨Z2367,(R Z7311 u99 99),Z2367,Z2367⟩,Z3303⟩,⟨⟨Z699,Z5489,Z699,Z699⟩,⟨Z1456,Z6750,Z1456,Z1456⟩,⟨Z2656,Z7441,Z2656,Z2656⟩,Z3572⟩,⟨⟨Z885,Z5764,Z885,Z885⟩,⟨(R u91 Z1597 91),(R (R Z6869 u47 47) u111 111),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2876,(R Z7584 u85 85),Z2876,Z2876⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4237,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z933,Z5829,Z933,Z933⟩,⟨Z1649,(R (R Z6941 u47 47) u111 111),Z1649,Z1649⟩,⟨(R u121 Z2935 121),(R (R Z7630 u85 85) u119 119),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u8 (R Z374 u7 7) 8),Z5123,(R u8 (R Z374 u7 7) 8),(R u8 (R Z374 u7 7) 8)⟩,⟨Z1112,(R Z6198 u99 99),Z1112,Z1112⟩,⟨(R Z2166 u108 108),(R (R Z7218 u85 85) u99 99),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z3199,(R (R (R Z7835 u47 47) u111 111) u119 119),Z3199,Z3199⟩⟩,⟨⟨Z612,Z5370,Z612,Z612⟩,⟨Z1329,(R (R Z6570 u99 99) u104 104),Z1329,Z1329⟩,⟨Z2477,(R Z7351 u119 119),Z2477,Z2477⟩,Z3352⟩,⟨⟨Z720,Z5601,Z720,Z720⟩,⟨Z1509,Z6781,Z1509,Z1509⟩,⟨Z2693,(R Z7489 u85 85),Z2693,Z2693⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4949,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1001,Z5871,Z1001,Z1001⟩,⟨(R Z1786 u39 39),(R Z6968 u85 85),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u121 Z2974 121),Z7674,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z471,Z5178,Z471,Z471⟩,⟨(R Z1144 u85 85),(R (R Z6276 u47 47) u111 111),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u44 Z2233 44),(R Z7259 u99 99),(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R Z3260 u111 111)⟩,⟨⟨Z650,Z5408,Z650,Z650⟩,⟨(R u91 Z1383 91),(R (R Z6622 u104 104) u119 119),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u98 Z2570 98),(R (R (R Z7390 u47 47) u111 111) u119 119),(R u98 Z2570 98),(R u98 Z2570 98)⟩,Z3420⟩,⟨⟨(R u8 Z782 8),Z5661,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨Z1533,Z6805,Z1533,Z1533⟩,⟨Z2794,Z7518,Z2794,Z2794⟩,Z3742⟩⟩,⟨⟨⟨Z175,Z5010,Z175,Z175⟩,⟨Z1033,(R (R Z6010 u47 47) u111 111),Z1033,Z1033⟩,⟨(R u37 Z1875 37),(R Z7010 u104 104),(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z3052,(R (R Z7724 u47 47) u111 111),Z3052,Z3052⟩⟩,⟨⟨Z509,Z5296,Z509,Z509⟩,⟨(R u8 Z1211 8),(R Z6366 u99 99),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2330,(R (R Z7286 u47 47) u111 111),Z2330,Z2330⟩,Z3278⟩,⟨⟨Z681,Z5459,Z681,Z681⟩,⟨(R u91 Z1421 91),(R Z6718 u85 85),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2616,(R Z7420 u85 85),Z2616,Z2616⟩,Z3496⟩,⟨⟨Z822,Z5734,Z822,Z822⟩,⟨(R u27 Z1559 27),(R (R Z6848 u99 99) u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2864,(R (R (R Z7559 u47 47) u111 111) u119 119),Z2864,Z2864⟩,Z3814⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z5075,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1096,(R Z6066 u99 99),Z1096,Z1096⟩,⟨(R Z2032 u39 39),(R Z7179 u99 99),(R Z2032 u39 39),(R Z2032 u39 39)⟩,⟨Z3158,(R Z7804 u104 104),Z3158,Z3158⟩⟩,⟨⟨(R u91 Z558 91),Z5348,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1248 u72 72),(R Z6434 u85 85),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R (R Z2376 u102 102) u109 109),(R Z7321 u85 85),(R (R Z2376 u102 102) u109 109),(R (R Z2376 u102 102) u109 109)⟩,Z3308⟩,⟨⟨Z703,Z5499,Z703,Z703⟩,⟨Z1476,(R Z6756 u104 104),Z1476,Z1476⟩,⟨Z2664,(R Z7462 u104 104),Z2664,Z2664⟩,Z3579⟩,⟨⟨Z898,Z5783,Z898,Z898⟩,⟨Z1620,(R (R (R Z6876 u47 47) u111 111) u119 119),Z1620,Z1620⟩,⟨Z2884,(R (R (R (R Z7600 u47 47) u85 85) u99 99) u111 111),Z2884,Z2884⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3868,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z910,Z5788,Z910,Z910⟩,⟨Z1628,Z6905,Z1628,Z1628⟩,⟨(R (R Z2906 u104 104) u119 119),(R (R Z7608 u85 85) u104 104),(R (R Z2906 u104 104) u119 119),(R (R Z2906 u104 104) u119 119)⟩⟩,⟨⟨(R (R u71 (R Z347 u69 69) 71) u72 72),Z5083,(R (R u71 (R Z347 u69 69) 71) u72 72),(R (R u71 (R Z347 u69 69) 71) u72 72)⟩,⟨Z1101,(R (R Z6082 u47 47) u111 111),Z1101,Z1101⟩,⟨Z2117,(R Z7194 u104 104),Z2117,Z2117⟩,⟨Z3174,(R (R (R Z7809 u47 47) u104 104) u111 111),Z3174,Z3174⟩⟩,⟨⟨(R u44 Z580 44),Z5354,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6458 u99 99),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2435,Z7332,Z2435,Z2435⟩,Z3315⟩,⟨⟨Z708,Z5506,Z708,Z708⟩,⟨Z1496,Z6764,Z1496,Z1496⟩,⟨Z2670,(R Z7467 u104 104),Z2670,Z2670⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4423,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u27 Z954 27),Z5847,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1656,Z6948,Z1656,Z1656⟩,⟨(R u121 Z2940 121),(R Z7654 u99 99),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u1 Z415 1),Z5141,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1133,Z6222,Z1133,Z1133⟩,⟨(R (R Z2219 u108 108) u111 111),Z7227,(R (R Z2219 u108 108) u111 111),(R (R Z2219 u108 108) u111 111)⟩,⟨Z3204,(R (R (R Z7846 u47 47) u111 111) u119 119),Z3204,Z3204⟩⟩,⟨⟨(R Z617 u108 108),Z5383,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1355,(R Z6606 u104 104),Z1355,Z1355⟩,⟨(R u57 Z2490 57),(R (R Z7368 u99 99) u119 119),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3376⟩,⟨⟨(R Z745 u7 7),Z5633,(R Z745 u7 7),(R Z745 u7 7)⟩,⟨Z1514,(R (R Z6788 u47 47) u111 111),Z1514,Z1514⟩,⟨(R u37 Z2710 37),(R Z7497 u85 85),(R u37 Z2710 37),(R u37 Z2710 37)⟩,Z3665⟩⟩,⟨⟨⟨Z88,Z4961,Z88,Z88⟩,⟨Z1008,Z5966,Z1008,Z1008⟩,⟨Z1824,(R (R Z6977 u47 47) u111 111),Z1824,Z1824⟩,⟨(R u121 Z2980 121),Z7682,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z485,Z5187,Z485,Z485⟩,⟨Z1152,Z6305,Z1152,Z1152⟩,⟨(R u44 Z2240 44),(R Z7268 u104 104),(R u44 Z2240 44),(R u44 Z2240 44)⟩,Z3266⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z5416,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R u91 Z1389 91),(R (R Z6673 u47 47) u111 111),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2580,Z7400,Z2580,Z2580⟩,Z3446⟩,⟨⟨(R u8 Z792 8),Z5701,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨Z1544,(R (R (R Z6813 u47 47) u85 85) u111 111),Z1544,Z1544⟩,⟨(R (R Z2804 u102 102) u117 117),(R (R (R Z7534 u47 47) u99 99) u111 111),(R (R Z2804 u102 102) u117 117),(R (R Z2804 u102 102) u117 117)⟩,Z3749⟩⟩,⟨⟨⟨(R Z189 u72 72),Z5026,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1038,(R Z6022 u119 119),Z1038,Z1038⟩,⟨(R u37 Z1885 37),(R Z7015 u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z3101 u108 108),(R (R (R (R Z7771 u47 47) u99 99) u104 104) u111 111),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u27 Z522 27),Z5315,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u8 Z1221 8),Z6390,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2348,(R Z7299 u104 104),Z2348,Z2348⟩,Z3284⟩,⟨⟨Z686,Z5466,Z686,Z686⟩,⟨(R u91 Z1426 91),Z6725,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2647,Z7428,Z2647,Z2647⟩,Z3522⟩,⟨⟨(R Z829 u72 72),Z5747,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u27 Z1571 27),(R (R Z6854 u99 99) u119 119),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2869,(R (R (R Z7573 u47 47) u85 85) u111 111),Z2869,Z2869⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3879,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z921,Z5799,Z921,Z921⟩,⟨Z1632,(R Z6915 u119 119),Z1632,Z1632⟩,⟨(R (R Z2910 u104 104) u119 119),(R Z7620 u85 85),(R (R Z2910 u104 104) u119 119),(R (R Z2910 u104 104) u119 119)⟩⟩,⟨⟨(R u8 Z367 8),Z5089,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨Z1105,Z6090,Z1105,Z1105⟩,⟨(R u98 Z2148 98),(R Z7206 u99 99),(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨Z3186,(R (R Z7813 u104 104) u119 119),Z3186,Z3186⟩⟩,⟨⟨Z592,Z5360,Z592,Z592⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6478,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2449,Z7339,Z2449,Z2449⟩,Z3321⟩,⟨⟨Z712,Z5538,Z712,Z712⟩,⟨Z1502,(R Z6771 u104 104),Z1502,Z1502⟩,⟨Z2677,(R (R Z7479 u47 47) u111 111),Z2677,Z2677⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4906,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z971 91),Z5851,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u98 Z1752 98),Z6956,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u121 Z2944 121),(R (R Z7658 u99 99) u119 119),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z434 65),Z5154,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1137,Z6249,Z1137,Z1137⟩,⟨(R u44 Z2226 44),(R Z7236 u119 119),(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3209⟩,⟨⟨Z637,Z5398,Z637,Z637⟩,⟨(R u27 Z1363 27),(R (R (R Z6611 u47 47) u104 104) u111 111),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2541,(R Z7374 u104 104),Z2541,Z2541⟩,Z3397⟩,⟨⟨Z753,Z5645,Z753,Z753⟩,⟨Z1518,Z6792,Z1518,Z1518⟩,⟨Z2775,(R Z7503 u99 99),Z2775,Z2775⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4984,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1025,Z5982,Z1025,Z1025⟩,⟨Z1828,(R (R Z6987 u47 47) u111 111),Z1828,Z1828⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R (R Z7700 u47 47) u99 99) u111 111),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z497,Z5191,Z497,Z497⟩,⟨(R u71 Z1182 71),(R (R Z6329 u47 47) u111 111),(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u44 Z2249 44),(R (R Z7278 u47 47) u111 111),(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3270⟩,⟨⟨Z674,Z5431,Z674,Z674⟩,⟨(R u91 Z1393 91),(R (R (R Z6684 u47 47) u111 111) u119 119),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u98 Z2586 98),Z7407,(R u98 Z2586 98),(R u98 Z2586 98)⟩,Z3465⟩,⟨⟨Z800,Z5718,Z800,Z800⟩,⟨Z1549,Z6818,Z1549,Z1549⟩,⟨(R Z2827 u39 39),(R Z7543 u104 104),(R Z2827 u39 39),(R Z2827 u39 39)⟩,Z3794⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z5037,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1043,Z6040,Z1043,Z1043⟩,⟨(R u37 Z1909 37),(R (R Z7027 u47 47) u111 111),(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨(R u57 Z3111 57),(R (R (R Z7782 u47 47) u99 99) u111 111),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u91 Z544 91),Z5327,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1231,(R Z6406 u85 85),Z1231,Z1231⟩,⟨Z2353,Z7306,Z2353,Z2353⟩,Z3296⟩,⟨⟨Z690,Z5477,Z690,Z690⟩,⟨(R u91 Z1430 91),(R Z6729 u119 119),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2652,Z7438,Z2652,Z2652⟩,Z3546⟩,⟨⟨(R u65 Z866 65),Z5751,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1590 91),(R Z6859 u104 104),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2873,(R (R Z7579 u85 85) u99 99),Z2873,Z2873⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3883,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z930,Z5818,Z930,Z930⟩,⟨Z1646,Z6934,Z1646,Z1646⟩,⟨(R u121 Z2932 121),(R (R (R (R Z7625 u47 47) u85 85) u111 111) u119 119),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u8 Z371 8),Z5115,(R u8 Z371 8),(R u8 Z371 8)⟩,⟨Z1109,(R Z6182 u85 85),Z1109,Z1109⟩,⟨(R u98 Z2161 98),(R Z7213 u119 119),(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨Z3194,(R (R Z7817 u104 104) u119 119),Z3194,Z3194⟩⟩,⟨⟨Z603,Z5365,Z603,Z603⟩,⟨Z1321,Z6512,Z1321,Z1321⟩,⟨(R u44 Z2453 44),Z7347,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3327⟩,⟨⟨Z716,Z5594,Z716,Z716⟩,⟨Z1506,(R Z6777 u119 119),Z1506,Z1506⟩,⟨Z2688,Z7483,Z2688,Z2688⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4939,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z985,Z5863,Z985,Z985⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R Z6963 u85 85) u104 104),(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨(R u57 Z2951 57),(R Z7664 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z450 65),Z5175,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1141,(R Z6262 u104 104),Z1141,Z1141⟩,⟨(R u44 Z2230 44),Z7245,(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R Z3234 u47 47)⟩,⟨⟨Z643,Z5403,Z643,Z643⟩,⟨(R u91 Z1380 91),(R Z6618 u104 104),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2554,(R Z7386 u119 119),Z2554,Z2554⟩,Z3415⟩,⟨⟨(R u71 Z764 71),Z5656,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1524,Z6800,Z1524,Z1524⟩,⟨Z2779,(R Z7513 u99 99),Z2779,Z2779⟩,Z3696⟩⟩,⟨⟨⟨Z141,Z5004,Z141,Z141⟩,⟨Z1029,Z6005,Z1029,Z1029⟩,⟨(R u44 Z1838 44),(R Z7005 u99 99),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7720,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z506,Z5236,Z506,Z506⟩,⟨Z1206,(R Z6350 u85 85),Z1206,Z1206⟩,⟨(R u37 Z2296 37),(R (R Z7283 u47 47) u111 111),(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3274⟩,⟨⟨Z678,Z5443,Z678,Z678⟩,⟨(R u27 Z1400 27),Z6715,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2600,(R (R Z7415 u85 85) u104 104),Z2600,Z2600⟩,Z3491⟩,⟨⟨Z813,Z5729,Z813,Z813⟩,⟨Z1553,Z6833,Z1553,Z1553⟩,⟨Z2861,(R Z7555 u119 119),Z2861,Z2861⟩,Z3810⟩⟩,⟨⟨⟨(R u8 Z261 8),Z5051,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1067,(R Z6052 u85 85),Z1067,Z1067⟩,⟨(R u8 Z2029 8),Z7031,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨(R u121 Z3138 121),(R (R (R (R Z7789 u47 47) u99 99) u111 111) u119 119),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u91 Z554 91),Z5340,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1238,(R (R Z6420 u85 85) u104 104),Z1238,Z1238⟩,⟨Z2368,(R Z7312 u104 104),Z2368,Z2368⟩,Z3304⟩,⟨⟨Z700,Z5490,Z700,Z700⟩,⟨Z1469,(R Z6751 u85 85),Z1469,Z1469⟩,⟨Z2658,(R Z7442 u119 119),Z2658,Z2658⟩,Z3574⟩,⟨⟨Z887,Z5770,Z887,Z887⟩,⟨(R u91 Z1598 91),Z6871,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2877,(R (R Z7586 u85 85) u119 119),Z2877,Z2877⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4265,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z934,Z5832,Z934,Z934⟩,⟨Z1651,Z6943,Z1651,Z1651⟩,⟨(R u121 Z2936 121),Z7637,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u8 (R Z378 u7 7) 8),Z5124,(R u8 (R Z378 u7 7) 8),(R u8 (R Z378 u7 7) 8)⟩,⟨Z1113,(R Z6202 u104 104),Z1113,Z1113⟩,⟨Z2170,(R (R Z7219 u85 85) u104 104),Z2170,Z2170⟩,⟨Z3200,(R (R Z7836 u47 47) u111 111),Z3200,Z3200⟩⟩,⟨⟨(R Z613 u108 108),Z5371,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1330,(R Z6578 u99 99),Z1330,Z1330⟩,⟨(R (R (R Z2482 u104 104) u108 108) u111 111),(R (R Z7362 u99 99) u104 104),(R (R (R Z2482 u104 104) u108 108) u111 111),(R (R (R Z2482 u104 104) u108 108) u111 111)⟩,Z3353⟩,⟨⟨Z722,Z5603,Z722,Z722⟩,⟨Z1510,Z6782,Z1510,Z1510⟩,⟨Z2695,(R Z7490 u85 85),Z2695,Z2695⟩,Z3645⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4951,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1002,Z5872,Z1002,Z1002⟩,⟨(R Z1787 u39 39),(R (R Z6969 u85 85) u119 119),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u121 Z2975 121),(R (R Z7678 u47 47) u111 111),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z480,Z5180,Z480,Z480⟩,⟨(R Z1145 u85 85),Z6282,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u44 Z2234 44),(R (R (R Z7260 u47 47) u99 99) u111 111),(R u44 Z2234 44),(R u44 Z2234 44)⟩,(R (R Z3262 u111 111) u119 119)⟩,⟨⟨(R Z665 u69 69),Z5409,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1384 91),(R Z6626 u104 104),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u98 Z2573 98),(R (R Z7391 u47 47) u111 111),(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3434⟩,⟨⟨Z783,Z5667,Z783,Z783⟩,⟨Z1535,(R Z6807 u85 85),Z1535,Z1535⟩,⟨(R (R Z2800 u102 102) u117 117),Z7519,(R (R Z2800 u102 102) u117 117),(R (R Z2800 u102 102) u117 117)⟩,Z3743⟩⟩,⟨⟨⟨Z181,Z5017,Z181,Z181⟩,⟨Z1034,(R (R Z6012 u47 47) u111 111),Z1034,Z1034⟩,⟨(R u37 Z1876 37),(R (R (R Z7011 u47 47) u104 104) u111 111),(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R u44 Z3069 44),(R (R (R Z7725 u47 47) u111 111) u119 119),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z510,Z5303,Z510,Z510⟩,⟨(R u8 Z1213 8),(R Z6369 u104 104),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2333,(R Z7288 u119 119),Z2333,Z2333⟩,Z3279⟩,⟨⟨Z682,Z5460,Z682,Z682⟩,⟨(R u91 Z1422 91),Z6719,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2641 u99 99) u119 119),(R (R Z7421 u85 85) u119 119),(R (R Z2641 u99 99) u119 119),(R (R Z2641 u99 99) u119 119)⟩,Z3510⟩,⟨⟨(R Z824 u72 72),Z5735,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u27 Z1560 27),(R Z6850 u99 99),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2865,(R Z7564 u119 119),Z2865,Z2865⟩,Z3816⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z5076,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1097,(R Z6070 u104 104),Z1097,Z1097⟩,⟨(R u121 Z2093 121),(R Z7180 u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z3167,(R Z7805 u104 104),Z3167,Z3167⟩⟩,⟨⟨Z560,Z5349,Z560,Z560⟩,⟨(R Z1251 u72 72),(R Z6438 u85 85),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R (R Z2377 u102 102) u109 109),(R (R Z7324 u85 85) u104 104),(R (R Z2377 u102 102) u109 109),(R (R Z2377 u102 102) u109 109)⟩,Z3310⟩,⟨⟨Z704,Z5501,Z704,Z704⟩,⟨Z1477,Z6758,Z1477,Z1477⟩,⟨Z2665,(R (R (R Z7463 u47 47) u104 104) u111 111),Z2665,Z2665⟩,Z3589⟩,⟨⟨Z904,Z5784,Z904,Z904⟩,⟨Z1621,(R (R Z6877 u47 47) u111 111),Z1621,Z1621⟩,⟨Z2896,(R (R Z7601 u85 85) u99 99),Z2896,Z2896⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3873,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z916,Z5789,Z916,Z916⟩,⟨Z1629,(R Z6909 u104 104),Z1629,Z1629⟩,⟨(R Z2907 u119 119),(R (R Z7609 u85 85) u104 104),(R Z2907 u119 119),(R Z2907 u119 119)⟩⟩,⟨⟨(R u8 Z364 8),Z5084,(R u8 Z364 8),(R u8 Z364 8)⟩,⟨Z1102,(R (R Z6083 u47 47) u111 111),Z1102,Z1102⟩,⟨(R u44 Z2118 44),(R (R Z7197 u47 47) u111 111),(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨Z3176,(R (R (R (R Z7810 u47 47) u104 104) u111 111) u119 119),Z3176,Z3176⟩⟩,⟨⟨(R u44 Z581 44),Z5355,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z6462 u104 104),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 Z2446 44),(R Z7334 u99 99),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3316⟩,⟨⟨Z709,Z5507,Z709,Z709⟩,⟨(R Z1499 u85 85),Z6765,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2672,(R (R Z7474 u47 47) u111 111),Z2672,Z2672⟩,Z3598⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4455,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u91 Z964 91),Z5848,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1657,(R Z6950 u99 99),Z1657,Z1657⟩,⟨(R u121 Z2941 121),(R (R (R Z7655 u47 47) u99 99) u111 111),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u1 Z417 1),Z5143,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1134,Z6230,Z1134,Z1134⟩,⟨(R (R Z2220 u99 99) u108 108),(R Z7229 u99 99),(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,⟨Z3205,(R Z7849 u119 119),Z3205,Z3205⟩⟩,⟨⟨Z618,Z5387,Z618,Z618⟩,⟨Z1356,(R Z6607 u104 104),Z1356,Z1356⟩,⟨(R u121 Z2516 121),(R Z7371 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3378⟩,⟨⟨(R Z747 u47 47),Z5634,(R Z747 u47 47),(R Z747 u47 47)⟩,⟨Z1515,Z6789,Z1515,Z1515⟩,⟨(R u37 Z2716 37),(R Z7498 u85 85),(R u37 Z2716 37),(R u37 Z2716 37)⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4962,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1014,Z5970,Z1014,Z1014⟩,⟨Z1825,Z6978,Z1825,Z1825⟩,⟨(R u121 Z2981 121),(R Z7683 u119 119),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z486,Z5188,Z486,Z486⟩,⟨Z1161,Z6307,Z1161,Z1161⟩,⟨(R u44 Z2241 44),(R Z7269 u104 104),(R u44 Z2241 44),(R u44 Z2241 44)⟩,Z3267⟩,⟨⟨Z671,Z5417,Z671,Z671⟩,⟨(R u91 Z1390 91),(R (R Z6675 u47 47) u111 111),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u98 Z2581 98),(R Z7402 u99 99),(R u98 Z2581 98),(R u98 Z2581 98)⟩,Z3447⟩,⟨⟨(R u8 Z794 8),Z5703,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1546,(R Z6815 u85 85),Z1546,Z1546⟩,⟨(R Z2805 u102 102),(R Z7536 u99 99),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3756⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5029,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1039,Z6026,Z1039,Z1039⟩,⟨(R (R u37 Z1888 37) u39 39),(R (R Z7022 u47 47) u111 111),(R (R u37 Z1888 37) u39 39),(R (R u37 Z1888 37) u39 39)⟩,⟨(R Z3102 u108 108),(R (R Z7772 u99 99) u104 104),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u27 Z528 27),Z5316,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1223,(R Z6394 u119 119),Z1223,Z1223⟩,⟨Z2350,(R (R Z7302 u47 47) u111 111),Z2350,Z2350⟩,Z3290⟩,⟨⟨Z687,Z5468,Z687,Z687⟩,⟨(R u91 Z1427 91),(R (R Z6726 u47 47) u111 111),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2648,(R (R Z7429 u47 47) u111 111),Z2648,Z2648⟩,Z3524⟩,⟨⟨Z830,Z5748,Z830,Z830⟩,⟨(R u91 Z1584 91),(R Z6855 u99 99),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2870,(R Z7574 u85 85),Z2870,Z2870⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3880,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z922,Z5807,Z922,Z922⟩,⟨Z1635,(R Z6924 u104 104),Z1635,Z1635⟩,⟨(R u57 Z2929 57),(R (R Z7621 u85 85) u119 119),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u8 Z368 8),Z5091,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨Z1106,(R Z6094 u119 119),Z1106,Z1106⟩,⟨Z2150,(R Z7207 u104 104),Z2150,Z2150⟩,⟨Z3187,(R Z7814 u104 104),Z3187,Z3187⟩⟩,⟨⟨Z593,Z5361,Z593,Z593⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6482,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2450,Z7340,Z2450,Z2450⟩,Z3323⟩,⟨⟨Z713,Z5567,Z713,Z713⟩,⟨Z1503,Z6773,Z1503,Z1503⟩,⟨Z2681,(R (R Z7480 u47 47) u111 111),Z2681,Z2681⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4912,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u91 Z973 91),Z5853,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),(R Z6959 u85 85),(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨(R u121 Z2945 121),(R Z7661 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z437 65),Z5155,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1138,Z6250,Z1138,Z1138⟩,⟨(R u44 Z2227 44),(R Z7239 u99 99),(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3210⟩,⟨⟨Z639,Z5399,Z639,Z639⟩,⟨(R u27 Z1377 27),(R (R (R Z6612 u47 47) u104 104) u111 111),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2542,(R (R Z7375 u104 104) u119 119),Z2542,Z2542⟩,Z3410⟩,⟨⟨(R u71 Z755 71),Z5647,(R u71 Z755 71),(R u71 Z755 71)⟩,⟨Z1519,(R Z6793 u85 85),Z1519,Z1519⟩,⟨Z2776,(R Z7504 u104 104),Z2776,Z2776⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4986,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1026,Z5986,Z1026,Z1026⟩,⟨(R u44 Z1835 44),(R (R Z7001 u99 99) u104 104),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R (R Z7707 u47 47) u104 104) u111 111),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z498,Z5192,Z498,Z498⟩,⟨(R (R Z1196 u85 85) u119 119),(R (R Z6330 u47 47) u111 111),(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u37 Z2284 37),Z7279,(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3271⟩,⟨⟨Z675,Z5432,Z675,Z675⟩,⟨(R u27 Z1395 27),Z6690,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u98 Z2587 98),Z7408,(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3472⟩,⟨⟨Z804,Z5721,Z804,Z804⟩,⟨Z1550,(R Z6821 u104 104),Z1550,Z1550⟩,⟨(R Z2829 u39 39),(R (R Z7544 u104 104) u119 119),(R Z2829 u39 39),(R Z2829 u39 39)⟩,Z3795⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z5039,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1063,Z6042,Z1063,Z1063⟩,⟨(R u37 Z1913 37),(R (R Z7028 u47 47) u111 111),(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R u57 Z3112 57),(R Z7784 u99 99),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u91 Z546 91),Z5329,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1232,(R (R Z6414 u85 85) u99 99),Z1232,Z1232⟩,⟨Z2354,Z7308,Z2354,Z2354⟩,Z3299⟩,⟨⟨Z691,Z5478,Z691,Z691⟩,⟨Z1447,Z6748,Z1447,Z1447⟩,⟨Z2654,(R (R Z7439 u47 47) u111 111),Z2654,Z2654⟩,Z3564⟩,⟨⟨(R Z878 u85 85),Z5752,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u91 Z1591 91),(R Z6860 u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2874,(R Z7582 u85 85),Z2874,Z2874⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3886,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z931,Z5820,Z931,Z931⟩,⟨Z1647,(R Z6938 u104 104),Z1647,Z1647⟩,⟨(R u121 Z2933 121),(R Z7627 u85 85),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u8 Z372 8),Z5117,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1110,Z6186,Z1110,Z1110⟩,⟨Z2162,(R Z7215 u85 85),Z2162,Z2162⟩,⟨Z3196,(R (R Z7833 u47 47) u111 111),Z3196,Z3196⟩⟩,⟨⟨Z605,Z5366,Z605,Z605⟩,⟨Z1324,Z6522,Z1324,Z1324⟩,⟨(R u44 Z2454 44),(R (R Z7348 u47 47) u111 111),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3341⟩,⟨⟨Z717,Z5596,Z717,Z717⟩,⟨Z1507,Z6779,Z1507,Z1507⟩,⟨Z2689,(R Z7484 u119 119),Z2689,Z2689⟩,Z3620⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4941,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z989,Z5869,Z989,Z989⟩,⟨Z1773,(R (R (R Z6966 u47 47) u85 85) u111 111),Z1773,Z1773⟩,⟨(R u57 Z2953 57),(R (R Z7665 u104 104) u119 119),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z455,Z5176,Z455,Z455⟩,⟨(R Z1142 u85 85),(R Z6263 u104 104),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u44 Z2231 44),(R Z7246 u119 119),(R u44 Z2231 44),(R u44 Z2231 44)⟩,(R (R Z3258 u111 111) u119 119)⟩,⟨⟨Z645,Z5404,Z645,Z645⟩,⟨(R u91 Z1381 91),(R Z6619 u104 104),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2559,(R (R Z7388 u47 47) u111 111),Z2559,Z2559⟩,Z3417⟩,⟨⟨(R Z773 u111 111),Z5658,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1528,(R (R Z6801 u47 47) u111 111),Z1528,Z1528⟩,⟨Z2790,Z7516,Z2790,Z2790⟩,Z3727⟩⟩,⟨⟨⟨(R u8 Z158 8),Z5005,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1031,Z6006,Z1031,Z1031⟩,⟨(R u98 Z1860 98),(R Z7006 u99 99),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7721 u119 119),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z507,Z5247,Z507,Z507⟩,⟨(R u8 Z1207 8),Z6354,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R Z2299 u47 47),(R (R Z7284 u47 47) u111 111),(R Z2299 u47 47),(R Z2299 u47 47)⟩,Z3275⟩,⟨⟨Z679,Z5452,Z679,Z679⟩,⟨(R u27 Z1401 27),Z6716,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2606,(R (R (R Z7418 u47 47) u85 85) u111 111),Z2606,Z2606⟩,Z3493⟩,⟨⟨Z815,Z5730,Z815,Z815⟩,⟨(R u27 Z1554 27),(R (R Z6834 u47 47) u111 111),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2862,(R (R Z7557 u47 47) u111 111),Z2862,Z2862⟩,Z3811⟩⟩,⟨⟨⟨Z272,Z5052,Z272,Z272⟩,⟨Z1068,Z6054,Z1068,Z1068⟩,⟨(R u8 Z2030 8),Z7033,(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨(R u121 Z3144 121),(R (R Z7794 u99 99) u119 119),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u91 Z555 91),Z5341,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1240,(R Z6426 u85 85),Z1240,Z1240⟩,⟨Z2371,(R (R Z7315 u47 47) u111 111),Z2371,Z2371⟩,Z3305⟩,⟨⟨Z701,Z5491,Z701,Z701⟩,⟨Z1470,Z6753,Z1470,Z1470⟩,⟨Z2660,(R (R Z7453 u99 99) u104 104),Z2660,Z2660⟩,Z3575⟩,⟨⟨Z894,Z5774,Z894,Z894⟩,⟨Z1606,(R (R Z6874 u47 47) u111 111),Z1606,Z1606⟩,⟨Z2878,(R (R (R Z7597 u85 85) u99 99) u104 104),Z2878,Z2878⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4267,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z935,Z5833,Z935,Z935⟩,⟨Z1652,(R Z6944 u119 119),Z1652,Z1652⟩,⟨(R u121 Z2937 121),(R (R Z7638 u47 47) u111 111),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z406,Z5132,Z406,Z406⟩,⟨Z1114,(R Z6204 u104 104),Z1114,Z1114⟩,⟨(R u44 Z2172 44),(R Z7221 u85 85),(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨Z3201,(R Z7840 u119 119),Z3201,Z3201⟩⟩,⟨⟨(R Z614 u108 108),Z5372,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1344,(R (R (R Z6584 u47 47) u99 99) u111 111),Z1344,Z1344⟩,⟨(R (R (R Z2483 u104 104) u108 108) u111 111),(R Z7364 u99 99),(R (R (R Z2483 u104 104) u108 108) u111 111),(R (R (R Z2483 u104 104) u108 108) u111 111)⟩,Z3372⟩,⟨⟨Z723,Z5606,Z723,Z723⟩,⟨Z1511,(R Z6784 u99 99),Z1511,Z1511⟩,⟨Z2697,(R (R Z7492 u85 85) u99 99),Z2697,Z2697⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4953,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1003,Z5954,Z1003,Z1003⟩,⟨(R Z1788 u39 39),(R Z6973 u99 99),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u121 Z2976 121),(R (R Z7679 u47 47) u111 111),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z481,Z5181,Z481,Z481⟩,⟨(R Z1146 u85 85),(R Z6286 u119 119),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u44 Z2235 44),(R (R Z7263 u99 99) u119 119),(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R (R Z3263 u111 111) u119 119)⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z5412,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R u91 Z1385 91),(R Z6628 u104 104),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u98 Z2577 98),(R Z7393 u119 119),(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3441⟩,⟨⟨(R u8 Z785 8),Z5682,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1539,(R (R Z6809 u85 85) u99 99),Z1539,Z1539⟩,⟨(R Z2801 u117 117),(R Z7520 u119 119),(R Z2801 u117 117),(R Z2801 u117 117)⟩,Z3745⟩⟩,⟨⟨⟨Z182,Z5021,Z182,Z182⟩,⟨Z1035,Z6014,Z1035,Z1035⟩,⟨(R u37 Z1877 37),(R Z7012 u104 104),(R u37 Z1877 37),(R u37 Z1877 37)⟩,⟨Z3074,(R (R Z7726 u47 47) u111 111),Z3074,Z3074⟩⟩,⟨⟨Z511,Z5308,Z511,Z511⟩,⟨(R u8 Z1215 8),(R Z6370 u104 104),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2336,(R Z7290 u119 119),Z2336,Z2336⟩,Z3281⟩,⟨⟨Z683,Z5461,Z683,Z683⟩,⟨(R u91 Z1423 91),Z6720,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2642 u119 119),(R Z7422 u85 85),(R Z2642 u119 119),(R Z2642 u119 119)⟩,Z3517⟩,⟨⟨(R Z825 u72 72),Z5736,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u27 Z1564 27),(R (R (R Z6851 u47 47) u99 99) u111 111),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2866,(R Z7567 u85 85),Z2866,Z2866⟩,Z3817⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z5077,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1098,(R Z6072 u104 104),Z1098,Z1098⟩,⟨(R u121 Z2100 121),(R (R Z7183 u47 47) u111 111),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z3168,(R (R Z7806 u104 104) u119 119),Z3168,Z3168⟩⟩,⟨⟨Z565,Z5350,Z565,Z565⟩,⟨(R Z1252 u72 72),(R (R Z6442 u85 85) u119 119),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R Z2378 u109 109),(R Z7326 u85 85),(R Z2378 u109 109),(R Z2378 u109 109)⟩,Z3311⟩,⟨⟨Z705,Z5503,Z705,Z705⟩,⟨Z1483,(R (R Z6759 u47 47) u111 111),Z1483,Z1483⟩,⟨Z2666,(R Z7464 u104 104),Z2666,Z2666⟩,Z3591⟩,⟨⟨Z906,Z5785,Z906,Z906⟩,⟨Z1622,(R Z6881 u119 119),Z1622,Z1622⟩,⟨Z2898,(R (R Z7602 u85 85) u99 99),Z2898,Z2898⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3874,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z918,Z5792,Z918,Z918⟩,⟨Z1630,(R (R Z6912 u47 47) u111 111),Z1630,Z1630⟩,⟨(R (R Z2908 u104 104) u119 119),(R (R (R Z7610 u85 85) u104 104) u119 119),(R (R Z2908 u104 104) u119 119),(R (R Z2908 u104 104) u119 119)⟩⟩,⟨⟨(R u8 Z365 8),Z5085,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1103,(R (R Z6084 u47 47) u111 111),Z1103,Z1103⟩,⟨(R u44 Z2129 44),Z7198,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨Z3178,(R (R (R Z7811 u47 47) u104 104) u111 111),Z3178,Z3178⟩⟩,⟨⟨(R u44 Z583 44),Z5356,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6470,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2447 44),(R Z7335 u104 104),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3317⟩,⟨⟨Z710,Z5508,Z710,Z710⟩,⟨Z1500,Z6768,Z1500,Z1500⟩,⟨Z2673,Z7476,Z2673,Z2673⟩,Z3601⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4537,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z967 91),Z5849,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1658,(R Z6951 u104 104),Z1658,Z1658⟩,⟨(R u121 Z2942 121),(R Z7656 u99 99),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z424 1),Z5144,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1135,Z6238,Z1135,Z1135⟩,⟨(R (R (R Z2221 u99 99) u108 108) u111 111),(R Z7230 u104 104),(R (R (R Z2221 u99 99) u108 108) u111 111),(R (R (R Z2221 u99 99) u108 108) u111 111)⟩,Z3206⟩,⟨⟨Z621,Z5390,Z621,Z621⟩,⟨Z1357,(R (R (R Z6609 u47 47) u104 104) u111 111),Z1357,Z1357⟩,⟨(R u121 Z2523 121),(R (R (R Z7372 u47 47) u104 104) u111 111),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3380⟩,⟨⟨Z751,Z5636,Z751,Z751⟩,⟨Z1516,Z6790,Z1516,Z1516⟩,⟨Z2753,(R (R Z7499 u85 85) u119 119),Z2753,Z2753⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4963,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1018,Z5974,Z1018,Z1018⟩,⟨(R u44 Z1826 44),Z6979,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u121 Z2982 121),(R Z7685 u119 119),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z492,Z5189,Z492,Z492⟩,⟨Z1163,(R Z6318 u104 104),Z1163,Z1163⟩,⟨(R u44 Z2242 44),(R (R Z7270 u104 104) u119 119),(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3268⟩,⟨⟨Z672,Z5420,Z672,Z672⟩,⟨(R u91 Z1391 91),(R (R Z6676 u47 47) u111 111),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u98 Z2583 98),(R Z7403 u104 104),(R u98 Z2583 98),(R u98 Z2583 98)⟩,Z3449⟩,⟨⟨(R u8 Z795 8),Z5712,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1547,(R (R Z6816 u85 85) u119 119),Z1547,Z1547⟩,⟨Z2813,(R Z7540 u104 104),Z2813,Z2813⟩,Z3763⟩⟩,⟨⟨⟨Z191,Z5032,Z191,Z191⟩,⟨Z1040,Z6034,Z1040,Z1040⟩,⟨(R u37 Z1907 37),Z7023,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨(R Z3103 u108 108),(R (R Z7773 u99 99) u104 104),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u27 Z531 27),Z5317,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1228,Z6398,Z1228,Z1228⟩,⟨Z2351,Z7304,Z2351,Z2351⟩,Z3292⟩,⟨⟨Z688,Z5469,Z688,Z688⟩,⟨(R u91 Z1428 91),Z6727,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2649,Z7430,Z2649,Z2649⟩,Z3525⟩,⟨⟨(R u1 Z836 1),Z5749,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u91 Z1585 91),(R Z6857 u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2871,(R Z7575 u85 85),Z2871,Z2871⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3881,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z924,Z5808,Z924,Z924⟩,⟨Z1640,(R (R Z6927 u47 47) u111 111),Z1640,Z1640⟩,⟨(R u121 Z2930 121),(R (R (R Z7623 u47 47) u85 85) u111 111),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u8 Z369 8),Z5095,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1107,Z6098,Z1107,Z1107⟩,⟨(R u98 Z2152 98),Z7209,(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨Z3192,(R (R Z7815 u104 104) u119 119),Z3192,Z3192⟩⟩,⟨⟨Z596,Z5362,Z596,Z596⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6498 u99 99),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2451,(R Z7341 u119 119),Z2451,Z2451⟩,Z3325⟩,⟨⟨Z714,Z5587,Z714,Z714⟩,⟨Z1504,(R (R Z6774 u47 47) u111 111),Z1504,Z1504⟩,⟨Z2685,(R (R (R Z7481 u47 47) u111 111) u119 119),Z2685,Z2685⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4935,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z977 91),Z5854,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),(R Z6960 u85 85),(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨(R u57 Z2947 57),(R (R (R Z7662 u47 47) u104 104) u111 111),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z441 65),Z5173,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1139,(R Z6258 u99 99),Z1139,Z1139⟩,⟨(R u44 Z2228 44),Z7242,(R u44 Z2228 44),(R u44 Z2228 44)⟩,Z3211⟩,⟨⟨Z640,Z5400,Z640,Z640⟩,⟨(R u91 Z1378 91),(R Z6614 u104 104),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2548,(R (R Z7383 u47 47) u111 111),Z2548,Z2548⟩,Z3412⟩,⟨⟨(R u71 Z758 71),Z5648,(R u71 Z758 71),(R u71 Z758 71)⟩,⟨Z1520,(R Z6797 u99 99),Z1520,Z1520⟩,⟨Z2777,(R (R Z7507 u47 47) u111 111),Z2777,Z2777⟩,Z3691⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4987,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1027,(R Z5994 u99 99),Z1027,Z1027⟩,⟨(R u44 Z1836 44),(R Z7003 u99 99),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7718 u47 47) u111 111),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z501,Z5211,Z501,Z501⟩,⟨Z1201,(R (R Z6331 u47 47) u111 111),Z1201,Z1201⟩,⟨(R u37 Z2285 37),Z7280,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3272⟩,⟨⟨Z676,Z5438,Z676,Z676⟩,⟨(R u27 Z1398 27),(R Z6694 u119 119),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2589,(R Z7412 u85 85),Z2589,Z2589⟩,Z3475⟩,⟨⟨Z809,Z5722,Z809,Z809⟩,⟨Z1551,(R (R Z6824 u47 47) u111 111),Z1551,Z1551⟩,⟨Z2859,(R (R Z7552 u47 47) u111 111),Z2859,Z2859⟩,Z3799⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z5047,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1065,Z6046,Z1065,Z1065⟩,⟨(R u37 Z1914 37),(R (R (R Z7029 u47 47) u111 111) u119 119),(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨(R u57 Z3118 57),(R (R (R Z7787 u47 47) u99 99) u111 111),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u91 Z548 91),Z5338,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1234,(R (R Z6417 u85 85) u104 104),Z1234,Z1234⟩,⟨Z2355,Z7309,Z2355,Z2355⟩,Z3301⟩,⟨⟨Z698,Z5484,Z698,Z698⟩,⟨Z1455,Z6749,Z1455,Z1455⟩,⟨Z2655,Z7440,Z2655,Z2655⟩,Z3566⟩,⟨⟨Z883,Z5757,Z883,Z883⟩,⟨(R u91 Z1592 91),(R (R Z6861 u104 104) u119 119),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2875,(R (R (R Z7583 u47 47) u85 85) u111 111),Z2875,Z2875⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3890,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z932,Z5828,Z932,Z932⟩,⟨Z1648,Z6940,Z1648,Z1648⟩,⟨(R u121 Z2934 121),(R (R Z7628 u85 85) u119 119),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u8 Z373 8),Z5121,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨Z1111,Z6190,Z1111,Z1111⟩,⟨(R u98 Z2163 98),(R Z7216 u85 85),(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨Z3198,(R (R Z7834 u47 47) u111 111),Z3198,Z3198⟩⟩,⟨⟨Z608,Z5369,Z608,Z608⟩,⟨Z1325,(R Z6526 u119 119),Z1325,Z1325⟩,⟨Z2455,Z7350,Z2455,Z2455⟩,Z3351⟩,⟨⟨Z718,Z5600,Z718,Z718⟩,⟨Z1508,(R Z6780 u85 85),Z1508,Z1508⟩,⟨Z2692,Z7485,Z2692,Z2692⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4947,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z992,Z5870,Z992,Z992⟩,⟨Z1785,(R Z6967 u85 85),Z1785,Z1785⟩,⟨(R u121 Z2973 121),(R (R Z7673 u47 47) u111 111),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z459,Z5177,Z459,Z459⟩,⟨(R Z1143 u85 85),Z6270,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u44 Z2232 44),(R (R Z7257 u99 99) u104 104),(R u44 Z2232 44),(R u44 Z2232 44)⟩,(R Z3259 u119 119)⟩,⟨⟨Z647,Z5405,Z647,Z647⟩,⟨(R u91 Z1382 91),(R Z6620 u104 104),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2568,(R (R Z7389 u47 47) u111 111),Z2568,Z2568⟩,Z3418⟩,⟨⟨Z777,Z5659,Z777,Z777⟩,⟨Z1531,Z6803,Z1531,Z1531⟩,⟨Z2792,(R (R Z7517 u47 47) u111 111),Z2792,Z2792⟩,Z3739⟩⟩,⟨⟨⟨Z165,Z5009,Z165,Z165⟩,⟨Z1032,Z6007,Z1032,Z1032⟩,⟨(R (R (R Z1869 u99 99) u104 104) u108 108),(R (R Z7007 u99 99) u119 119),(R (R (R Z1869 u99 99) u104 104) u108 108),(R (R (R Z1869 u99 99) u104 104) u108 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7723 u47 47) u111 111),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z508,Z5266,Z508,Z508⟩,⟨(R u8 Z1209 8),Z6358,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2329,(R (R (R Z7285 u47 47) u111 111) u119 119),Z2329,Z2329⟩,Z3277⟩,⟨⟨Z680,Z5456,Z680,Z680⟩,⟨(R u27 Z1403 27),Z6717,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2613,(R Z7419 u85 85),Z2613,Z2613⟩,Z3495⟩,⟨⟨Z816,Z5733,Z816,Z816⟩,⟨(R u27 Z1558 27),Z6836,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2863,(R (R Z7558 u47 47) u111 111),Z2863,Z2863⟩,Z3813⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5073,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1095,Z6058,Z1095,Z1095⟩,⟨(R u8 Z2031 8),(R Z7034 u119 119),(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨(R (R Z3155 u109 109) u117 117),(R (R (R Z7803 u47 47) u104 104) u111 111),(R (R Z3155 u109 109) u117 117),(R (R Z3155 u109 109) u117 117)⟩⟩,⟨⟨(R u91 Z557 91),Z5345,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1242,(R (R (R Z6432 u47 47) u85 85) u111 111),Z1242,Z1242⟩,⟨Z2374,(R Z7320 u85 85),Z2374,Z2374⟩,Z3307⟩,⟨⟨Z702,Z5493,Z702,Z702⟩,⟨Z1472,(R Z6755 u99 99),Z1472,Z1472⟩,⟨Z2662,(R (R (R Z7456 u47 47) u99 99) u111 111),Z2662,Z2662⟩,Z3578⟩,⟨⟨Z896,Z5779,Z896,Z896⟩,⟨Z1618,(R (R Z6875 u47 47) u111 111),Z1618,Z1618⟩,⟨Z2879,(R (R Z7599 u85 85) u99 99),Z2879,Z2879⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4305,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z936,Z5843,Z936,Z936⟩,⟨Z1653,(R Z6946 u85 85),Z1653,Z1653⟩,⟨(R u121 Z2938 121),Z7640,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z408 1),Z5138,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1115,Z6210,Z1115,Z1115⟩,⟨(R u44 Z2179 44),(R (R (R Z7222 u47 47) u85 85) u111 111),(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨Z3202,(R (R Z7843 u47 47) u111 111),Z3202,Z3202⟩⟩,⟨⟨(R Z615 u108 108),Z5378,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1350,(R Z6590 u99 99),Z1350,Z1350⟩,⟨(R (R Z2485 u104 104) u111 111),(R (R (R Z7365 u47 47) u99 99) u111 111),(R (R Z2485 u104 104) u111 111),(R (R Z2485 u104 104) u111 111)⟩,Z3373⟩,⟨⟨Z724,Z5612,Z724,Z724⟩,⟨Z1512,(R Z6785 u104 104),Z1512,Z1512⟩,⟨Z2699,(R (R Z7493 u85 85) u104 104),Z2699,Z2699⟩,Z3661⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4957,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1004,Z5962,Z1004,Z1004⟩,⟨Z1818,(R Z6974 u104 104),Z1818,Z1818⟩,⟨(R u121 Z2978 121),(R (R (R Z7680 u47 47) u111 111) u119 119),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z482,Z5183,Z482,Z482⟩,⟨Z1147,Z6290,Z1147,Z1147⟩,⟨(R u44 Z2236 44),(R Z7266 u104 104),(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3264⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z5414,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R u91 Z1387 91),Z6662,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2578,(R Z7395 u119 119),Z2578,Z2578⟩,Z3443⟩,⟨⟨(R u8 Z786 8),Z5688,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1540,(R (R Z6810 u85 85) u104 104),Z1540,Z1540⟩,⟨(R (R Z2802 u102 102) u117 117),(R (R Z7531 u99 99) u104 104),(R (R Z2802 u102 102) u117 117),(R (R Z2802 u102 102) u117 117)⟩,Z3746⟩⟩,⟨⟨⟨Z187,Z5022,Z187,Z187⟩,⟨Z1036,Z6016,Z1036,Z1036⟩,⟨(R u37 Z1882 37),(R Z7013 u104 104),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R Z3099 u108 108),(R Z7728 u119 119),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z512,Z5313,Z512,Z512⟩,⟨(R u8 Z1217 8),Z6378,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2339,Z7296,Z2339,Z2339⟩,Z3282⟩,⟨⟨Z684,Z5462,Z684,Z684⟩,⟨(R u91 Z1424 91),(R Z6722 u99 99),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2645 u99 99) u119 119),Z7423,(R (R Z2645 u99 99) u119 119),(R (R Z2645 u99 99) u119 119)⟩,Z3519⟩,⟨⟨(R Z827 u72 72),Z5737,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u27 Z1565 27),(R Z6852 u99 99),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2867,(R (R Z7569 u85 85) u99 99),Z2867,Z2867⟩,Z3818⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z5078,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1099,Z6078,Z1099,Z1099⟩,⟨(R u121 Z2106 121),Z7191,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z3172,(R Z7807 u104 104),Z3172,Z3172⟩⟩,⟨⟨Z576,Z5351,Z576,Z576⟩,⟨(R Z1253 u72 72),(R Z6446 u85 85),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R (R Z2379 u102 102) u109 109),(R (R (R Z7327 u47 47) u85 85) u111 111),(R (R Z2379 u102 102) u109 109),(R (R Z2379 u102 102) u109 109)⟩,Z3312⟩,⟨⟨Z706,Z5504,Z706,Z706⟩,⟨(R Z1494 u85 85),Z6760,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2667,(R Z7465 u104 104),Z2667,Z2667⟩,Z3593⟩,⟨⟨Z908,Z5786,Z908,Z908⟩,⟨Z1626,Z6903,Z1626,Z1626⟩,⟨Z2900,(R (R Z7606 u85 85) u104 104),Z2900,Z2900⟩,Z3861⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22856 ok22856)
