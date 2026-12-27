import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s28431 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3178765) (lf 90119) (lf 90119)) (node (lf 15503581351) (lf 9150503889449974857772) (lf 15503581351) (lf 15503581351)) (node (lf 15503843527) (lf 9371981942711529554020) (lf 15503843527) (lf 15503843527)) (node (lf 6241787937) (lf 7305658328797149446158) (lf 6241787937) (lf 6241787937))) (node (node (lf 927837191354310794) (lf 3309881) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 105015240155307) (lf 9150620984139798331438) (lf 105015240155307) (lf 105015240155307)) (node (lf 122609573945487) (lf 1044959918052671508) (lf 122609573945487) (lf 122609573945487)) (node (lf 109412288176133264657432618) (lf 8560280123490093989908) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 50031738707979) (lf 3342697) (lf 50031738707979) (lf 50031738707979)) (node (lf 855785096216887446) (lf 8043744288718243676218) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 9003002018649834291348) (lf 846773493613166640) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 958515) (lf 6936723457217891975200) (lf 958515) (lf 958515))) (node (node (lf 86441664369572064459407374) (lf 9150422816960100646942) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12819325103) (lf 9150566958536455831630) (lf 12819325103) (lf 12819325103)) (node (lf 68725718605909) (lf 8117261023746805940236) (lf 68725718605909) (lf 68725718605909)) (node (lf 8120901689) (lf 7674692308155511570480) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 172037) (lf 3162391) (lf 172037) (lf 172037)) (node (lf 3959775267) (lf 8412697176895033917484) (lf 3959775267) (lf 3959775267)) (node (lf 1908953) (lf 9372081032898448162936) (lf 1908953) (lf 1908953)) (node (lf 59930430971941) (lf 8117423154432903200782) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 10134659219) (lf 3293509) (lf 10134659219) (lf 10134659219)) (node (lf 11216124826914795094032) (lf 9298077846437966217268) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 5436465169) (lf 1022413882771505178) (lf 5436465169) (lf 5436465169)) (node (lf 7584194661) (lf 8560027923010472411158) (lf 7584194661) (lf 7584194661))) (node (node (lf 10805797005) (lf 3252619) (lf 10805797005) (lf 10805797005)) (node (lf 16711622837) (lf 1116994970223247418) (lf 16711622837) (lf 16711622837)) (node (lf 135804653084887) (lf 1044959920468590648) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056419) (lf 7231979448788838760480) (lf 2056419) (lf 2056419))) (node (node (lf 122608365592727) (lf 954849989938020382) (lf 122608365592727) (lf 122608365592727)) (node (lf 17114325151) (lf 9371909876321398472788) (lf 17114325151) (lf 17114325151)) (node (lf 1135028616763703500) (lf 8117396131735627300876) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 1007707) (lf 8560289146082511536176) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1812045835) (lf 3244321) (lf 1812045835) (lf 1812045835)) (node (lf 33538124849165) (lf 9372062976718496792620) (lf 33538124849165) (lf 33538124849165)) (node (lf 13893197963) (lf 1022431474018287628) (lf 13893197963) (lf 13893197963)) (node (lf 65427989127207) (lf 6789122476433113088020) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 10182981059645284720644) (lf 3457359) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 31339638579221) (lf 9371927873127721943092) (lf 31339638579221) (lf 31339638579221)) (node (lf 14698602707) (lf 1130507970812559392) (lf 14698602707) (lf 14698602707)) (node (lf 1135037413527748780) (lf 6936696432321592819738) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 14832279693) (lf 3506559) (lf 14832279693) (lf 14832279693)) (node (lf 33539064504365) (lf 9371900864724097204300) (lf 33539064504365) (lf 33539064504365)) (node (lf 5973401625) (lf 1022424880303865918) (lf 5973401625) (lf 5973401625)) (node (lf 16980582645) (lf 6936768495413189017636) (lf 16980582645) (lf 16980582645))) (node (node (lf 11476967587) (lf 1026907583976079390) (lf 11476967587) (lf 11476967587)) (node (lf 104465954111648) (lf 1144030862041284692) (lf 104465954111648) (lf 104465954111648)) (node (lf 52232909873183) (lf 7969660050658608447502) (lf 52232909873183) (lf 52232909873183)) (node (lf 2089087) (lf 8560172059089269456956) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11610988683) (lf 3457325) (lf 11610988683) (lf 11610988683)) (node (lf 8707709976289488486564) (lf 9150512897748741242926) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707800064226900869260) (lf 1022425976594284558) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13282196222757368004648) (lf 8560081965106489327636) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 117658348609682) (lf 3539291) (lf 117658348609682) (lf 117658348609682)) (node (lf 134702591025317) (lf 918836586081779770) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510599237843) (lf 1022431475628900388) (lf 121510599237843) (lf 121510599237843)) (node (lf 17114718383) (lf 8560145018799807512602) (lf 17114718383) (lf 17114718383))) (node (node (lf 52229017165847) (lf 1144052852273938437) (lf 52229017165847) (lf 52229017165847)) (node (lf 16980091061) (lf 9150621000632472748108) (lf 16980091061) (lf 16980091061)) (node (lf 104576584816600607743361050) (lf 1022435876628267088) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 8523800663) (lf 8560136017098110894116) (lf 8523800663) (lf 8523800663))) (node (node (lf 125906229502117) (lf 783720900679024684) (lf 125906229502117) (lf 125906229502117)) (node (lf 11953940565911115702276) (lf 9298276023513268551766) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1004422578034032798) (lf 8191048001141289992206) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 991345) (lf 8117504245614475083838) (lf 991345) (lf 991345))))) (node (node (node (node (lf 286731) (lf 3293453) (lf 286731) (lf 286731)) (node (lf 3825541159) (lf 927836088755142700) (lf 3825541159) (lf 3825541159)) (node (lf 127008023044291) (lf 9298276031209849946212) (lf 127008023044291) (lf 127008023044291)) (node (lf 729121) (lf 7969786151448175050766) (lf 729121) (lf 729121))) (node (node (lf 5435957263) (lf 3440955) (lf 5435957263) (lf 5435957263)) (node (lf 131403519221927) (lf 1144009971320356910) (lf 131403519221927) (lf 131403519221927)) (node (lf 122609439662223) (lf 1022413882503069718) (lf 122609439662223) (lf 122609439662223)) (node (lf 1941707) (lf 7674539171474529533974) (lf 1941707) (lf 1941707))) (node (node (lf 12550660251) (lf 3457387) (lf 12550660251) (lf 12550660251)) (node (lf 1107989974287171734) (lf 8486484160886587736122) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 65427317923927) (lf 1022424879364341808) (lf 65427317923927) (lf 65427317923927)) (node (lf 811091) (lf 7231916398394055458848) (lf 811091) (lf 811091))) (node (node (lf 88521357582479) (lf 918821192918990878) (lf 88521357582479) (lf 88521357582479)) (node (lf 1564831) (lf 9371972923417646891086) (lf 1564831) (lf 1564831)) (node (lf 8389369933) (lf 7674566187574735667212) (lf 8389369933) (lf 8389369933)) (node (lf 136905775325369) (lf 8560136023695180660784) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 188423) (lf 3293463) (lf 188423) (lf 188423)) (node (lf 12550774955) (lf 9371927868729675431980) (lf 12550774955) (lf 12550774955)) (node (lf 6107537483) (lf 1022399588180606988) (lf 6107537483) (lf 6107537483)) (node (lf 107598678076771388835266596) (lf 8117504219226196017166) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 10403111059) (lf 3227975) (lf 10403111059) (lf 10403111059)) (node (lf 1466419) (lf 9371873829932193398836) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 1022424877887946778) (lf 1728595) (lf 1728595)) (node (lf 8389501029) (lf 8191183113528157863958) (lf 8389501029) (lf 8389501029))) (node (node (lf 12684845205) (lf 3219847) (lf 12684845205) (lf 12684845205)) (node (lf 94905178124558541550665754) (lf 9372062984415078187066) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 118211661586583) (lf 891816086956720188) (lf 118211661586583) (lf 118211661586583)) (node (lf 9224480056518695862450) (lf 8191210140623480274976) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 8191210140627843104918) (lf 8043744273325080887326) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819341473) (lf 9150566961834990714964) (lf 12819341473) (lf 12819341473)) (node (lf 8523604059) (lf 8560136003903971360780) (lf 8523604059) (lf 8523604059)) (node (lf 2056411) (lf 8191201146618365050936) (lf 2056411) (lf 2056411)))) (node (node (node (lf 9597722763) (lf 3178789) (lf 9597722763) (lf 9597722763)) (node (lf 97318390292645) (lf 9371756733043346669614) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679437) (lf 1044959917515800588) (lf 1679437) (lf 1679437)) (node (lf 131407277777063) (lf 8191075026037589147668) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 14295670933) (lf 3473749) (lf 14295670933) (lf 14295670933)) (node (lf 33538930286629) (lf 9371972909123995729972) (lf 33538930286629) (lf 33538930286629)) (node (lf 14698569875) (lf 1022438072430329888) (lf 14698569875) (lf 14698569875)) (node (lf 7584211023) (lf 8191075029336124031002) (lf 7584211023) (lf 7584211023))) (node (node (lf 990879889287708812) (lf 1117004865827602437) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 12685107381) (lf 9371909871923351961676) (lf 12685107381) (lf 12685107381)) (node (lf 136903762043093) (lf 1044959920871243838) (lf 136903762043093) (lf 136903762043093)) (node (lf 16980549861) (lf 8191147092427720228900) (lf 16980549861) (lf 16980549861))) (node (node (lf 1351717) (lf 1035914783230836766) (lf 1351717) (lf 1351717)) (node (lf 14161584323) (lf 981902374027870294) (lf 14161584323) (lf 14161584323)) (node (lf 69825364353055) (lf 6789077437138304417806) (lf 69825364353055) (lf 69825364353055)) (node (lf 140203773386943) (lf 8191291220809935880252) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1171471) (lf 3457327) (lf 1171471) (lf 1171471)) (node (lf 8707709976289488437388) (lf 9150539919346505515054) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1695823) (lf 1044959917650018318) (lf 1695823) (lf 1695823)) (node (lf 16712016103) (lf 8191183112428646236180) (lf 16712016103) (lf 16712016103))) (node (node (lf 5972893719) (lf 3375461) (lf 5972893719) (lf 5972893719)) (node (lf 9002857885867424759956) (lf 8412643141396086767674) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 117112149942421) (lf 1044959919126413348) (lf 117112149942421) (lf 117112149942421)) (node (lf 62129856913457) (lf 8191291202118238208026) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 17044242358287) (lf 9297933719155262193694) (lf 17044242358287) (lf 17044242358287)) (node (lf 12685058221) (lf 1144026463994773580) (lf 12685058221) (lf 12685058221)) (node (lf 122610245066907) (lf 1022438076188426328) (lf 122610245066907) (lf 122610245066907)) (node (lf 16712130775) (lf 8117504231320823922724) (lf 16712130775) (lf 16712130775))) (node (node (lf 1026919682631049378) (lf 8043591158634331406380) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 14295867589) (lf 1026940569324912730) (lf 14295867589) (lf 14295867589)) (node (lf 778333) (lf 6789122473134578204686) (lf 778333) (lf 778333)) (node (lf 3260675) (lf 8191327250706466537534) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244303) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046766629) (lf 8412670155297269645356) (lf 7046766629) (lf 7046766629)) (node (lf 1712327) (lf 1135033558256975974) (lf 1712327) (lf 1712327)) (node (lf 843875) (lf 7231952417295469838350) (lf 843875) (lf 843875))) (node (node (lf 3288604689) (lf 3309887) (lf 3288604689) (lf 3288604689)) (node (lf 7010555477762724118670) (lf 7822257255745224917044) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8781587041621250719886) (lf 1022431474689376278) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1958091) (lf 6936696430122569564182) (lf 1958091) (lf 1958091))) (node (node (lf 12550627467) (lf 3375473) (lf 12550627467) (lf 12550627467)) (node (lf 1405154423310975000) (lf 8486529196882861523002) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 52232641372183) (lf 1022439173015715888) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023669) (lf 6936804522011184791584) (lf 2023669) (lf 2023669))) (node (node (lf 122608365609119) (lf 7896134291938117009438) (lf 122608365609119) (lf 122608365609119)) (node (lf 17114325151) (lf 1135020364117442638) (lf 17114325151) (lf 17114325151)) (node (lf 14832853205) (lf 8191093036038052151308) (lf 14832853205) (lf 14832853205)) (node (lf 1121531563521933528) (lf 7674737344151785357360) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 204807) (lf 3277083) (lf 204807) (lf 204807)) (node (lf 11745452171) (lf 9298185928430976794668) (lf 11745452171) (lf 11745452171)) (node (lf 6107521091) (lf 1022408384273760268) (lf 6107521091) (lf 6107521091)) (node (lf 9003074085041039229124) (lf 8191327224318187470862) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 14161240211) (lf 3375437) (lf 14161240211) (lf 14161240211)) (node (lf 12148170915) (lf 9150539922645040398388) (lf 12148170915) (lf 12148170915)) (node (lf 5839151171) (lf 1022439171539320858) (lf 5839151171) (lf 5839151171)) (node (lf 8389500973) (lf 8560136009401529499670) (lf 8389500973) (lf 8389500973))) (node (node (lf 14832607387) (lf 3441021) (lf 14832607387) (lf 14832607387)) (node (lf 103916399648923) (lf 9150512914241415659596) (lf 103916399648923) (lf 103916399648923)) (node (lf 9076798002144061571222) (lf 972880880249536572) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121131093) (lf 8191291205416773091360) (lf 8121131093) (lf 8121131093))) (node (node (lf 1318945) (lf 9298122870339612098590) (lf 1318945) (lf 1318945)) (node (lf 12685090993) (lf 9150611997831264501844) (lf 12685090993) (lf 12685090993)) (node (lf 6376054815) (lf 7969930265536739541004) (lf 6376054815) (lf 6376054815)) (node (lf 8389566525) (lf 8191246182614638837816) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 11476787339) (lf 3162407) (lf 11476787339) (lf 11476787339)) (node (lf 97318390243469) (lf 9297996778346138517550) (lf 97318390243469) (lf 97318390243469)) (node (lf 51132727140365) (lf 1022407284896333838) (lf 51132727140365) (lf 51132727140365)) (node (lf 9076843046387410583718) (lf 7010501419716539875348) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 47830836371475) (lf 3424599) (lf 47830836371475) (lf 47830836371475)) (node (lf 93091568025198314593337380) (lf 1116991671688364084) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 51133264076821) (lf 1022408385884373028) (lf 51133264076821) (lf 51133264076821)) (node (lf 7449927727) (lf 7969786158045244817434) (lf 7449927727) (lf 7449927727))) (node (node (lf 990895282853150860) (lf 1144030862041055237) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 103916399665325) (lf 9150566957436944203852) (lf 103916399665325) (lf 103916399665325)) (node (lf 1794139) (lf 1022438074846249028) (lf 1794139) (lf 1794139)) (node (lf 16443547829) (lf 7674674287159932289060) (lf 16443547829) (lf 16443547829))) (node (node (lf 55528894308389) (lf 1134993975838375966) (lf 55528894308389) (lf 55528894308389)) (node (lf 1613893) (lf 1026938370301657174) (lf 1613893) (lf 1613893)) (node (lf 140202699612367) (lf 7674521152677973508110) (lf 140202699612367) (lf 140202699612367)) (node (lf 9408965512754617893054) (lf 8560262131081817030716) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 81605370723245044590043142) (lf 3375413) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 34637904994319) (lf 981880383795314734) (lf 34637904994319) (lf 34637904994319)) (node (lf 52232104501263) (lf 1022418280415428628) (lf 52232104501263) (lf 52232104501263)) (node (lf 1007725) (lf 8191201126827155750932) (lf 1007725) (lf 1007725))) (node (node (lf 3825475609) (lf 3506533) (lf 3825475609) (lf 3825475609)) (node (lf 12416606359) (lf 9298086856935755857978) (lf 12416606359) (lf 12416606359)) (node (lf 119311307415701) (lf 855775195309785126) (lf 119311307415701) (lf 119311307415701)) (node (lf 7584161841) (lf 6493992592248802672672) (lf 7584161841) (lf 7584161841))) (node (node (lf 52228882915343) (lf 6862999530218191224862) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564735) (lf 954876378217087054) (lf 1564735) (lf 1564735)) (node (lf 9224371956933029609626) (lf 1022439175968505948) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2089207) (lf 8560081975002093977638) (lf 2089207) (lf 2089207))) (node (node (lf 56628003266595) (lf 9371756731943835041836) (lf 56628003266595) (lf 56628003266595)) (node (lf 1026937276964839618) (lf 1135026961187209306) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 6376071201) (lf 7969714093854136991758) (lf 6376071201) (lf 6376071201)) (node (lf 3514795) (lf 8191345268403510935620) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335443) (lf 3195157) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 8412679162496524402732) (lf 1400875) (lf 1400875)) (node (lf 1777861) (lf 9372081023002843512934) (lf 1777861) (lf 1777861)) (node (lf 1892579) (lf 7969840194643703595022) (lf 1892579) (lf 1892579))) (node (node (lf 1543675923) (lf 3178821) (lf 1543675923) (lf 1543675923)) (node (lf 8781505959233624260750) (lf 7600977391653600460852) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1712209) (lf 1044959918186889238) (lf 1712209) (lf 1712209)) (node (lf 2056395) (lf 8560009908611962896406) (lf 2056395) (lf 2056395))) (node (node (lf 120409073901723) (lf 3391859) (lf 120409073901723) (lf 120409073901723)) (node (lf 11511308765289616048152) (lf 1035930176393625658) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 103367511432038939215052822) (lf 1022424879901212728) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2007219) (lf 7674692299359418548256) (lf 2007219) (lf 2007219))) (node (node (lf 122606218076303) (lf 9298086841542593069086) (lf 122606218076303) (lf 122606218076303)) (node (lf 140200551866543) (lf 9372081009808703979598) (lf 140200551866543) (lf 140200551866543)) (node (lf 139103053717709) (lf 8191147079233580695564) (lf 139103053717709) (lf 139103053717709)) (node (lf 1121531562716496056) (lf 8560226095687728234544) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 335897) (lf 3490079) (lf 335897) (lf 335897)) (node (lf 33538393350181) (lf 1116987273641852972) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698520779) (lf 1022420478901846028) (lf 14698520779) (lf 14698520779)) (node (lf 1892455) (lf 6936651393026784149524) (lf 1892455) (lf 1892455))) (node (node (lf 46732801155093) (lf 3490125) (lf 46732801155093) (lf 46732801155093)) (node (lf 1466515) (lf 9150548929844295155764) (lf 1466515) (lf 1466515)) (node (lf 14430150867) (lf 1022413883174158368) (lf 14430150867) (lf 14430150867)) (node (lf 15906676909) (lf 8560145016600784257046) (lf 15906676909) (lf 15906676909))) (node (node (lf 12684894349) (lf 3383707) (lf 12684894349) (lf 12684894349)) (node (lf 9224227824150619963546) (lf 8486457149184428113996) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1777753) (lf 999902478013808700) (lf 1777753) (lf 1777753)) (node (lf 8389566517) (lf 8191345248612301635616) (lf 8389566517) (lf 8389566517))) (node (node (lf 1319071) (lf 9150566932148176764958) (lf 1319071) (lf 1319071)) (node (lf 855787295642878112) (lf 9150621005030519259220) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 52232909938767) (lf 8191345237617185357836) (lf 52232909938767) (lf 52232909938767)) (node (lf 1139548161054703804) (lf 8560289150480558047288) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 7453250302387237781643) (lf 3309863) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304007577741) (lf 9150503890549486485550) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939107644646129676) (lf 846754801915494414) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 66527500755045) (lf 8191093040436098662420) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10671546515) (lf 3391835) (lf 10671546515) (lf 10671546515)) (node (lf 103915996995749) (lf 9372062981116543303732) (lf 103915996995749) (lf 103915996995749)) (node (lf 102762089264516544363790356) (lf 1022420480512458788) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114718439) (lf 8560136011600552755226) (lf 17114718439) (lf 17114718439))) (node (node (lf 34636831121435) (lf 138546787516421) (lf 34636831121435) (lf 34636831121435)) (node (lf 139100906021037) (lf 1026932872743518284) (lf 139100906021037) (lf 139100906021037)) (node (lf 52232909840411) (lf 1022438074980466758) (lf 52232909840411) (lf 52232909840411)) (node (lf 8523817079) (lf 7674692301558441803812) (lf 8523817079) (lf 8523817079))) (node (node (lf 88255274414891845003001860) (lf 9372080983420424912926) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11953868503918561476612) (lf 9371981935014948159574) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 122609976598687) (lf 6936669404126758780942) (lf 122609976598687) (lf 122609976598687)) (node (lf 1040497) (lf 7674728344649111994430) (lf 1040497) (lf 1040497)))) (node (node (node (lf 95668115988618) (lf 3178809) (lf 95668115988618) (lf 95668115988618)) (node (lf 91277957880799342247591950) (lf 1026916380069101614) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 100949364644899552838074382) (lf 1022425976996937748) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 909355) (lf 8191291198819703324692) (lf 909355) (lf 909355))) (node (node (lf 32437673615379) (lf 3457383) (lf 32437673615379) (lf 32437673615379)) (node (lf 16577405079) (lf 954865383100809274) (lf 16577405079) (lf 16577405079)) (node (lf 8117540287063797563540) (lf 1022438072832983078) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 974965) (lf 7231862355198526914592) (lf 974965) (lf 974965))) (node (node (lf 52231030431767) (lf 9297969747952281223198) (lf 52231030431767) (lf 52231030431767)) (node (lf 69823216607263) (lf 963883577471844430) (lf 69823216607263) (lf 69823216607263)) (node (lf 6241869909) (lf 7969633027961332547596) (lf 6241869909) (lf 6241869909)) (node (lf 2039929) (lf 6936804530807277813808) (lf 2039929) (lf 2039929))) (node (node (lf 10847144907794660253702) (lf 9371783753541599313964) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 12027736546106338197510) (lf 9372081016405773746266) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 6241853521) (lf 7231862345302922264590) (lf 6241853521) (lf 6241853521)) (node (lf 3227913) (lf 8560280156475442823248) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 155655) (lf 3195149) (lf 155655) (lf 155655)) (node (lf 126455515504802) (lf 9298077842039919706156) (lf 126455515504802) (lf 126455515504802)) (node (lf 15503909063) (lf 1117018059967430756) (lf 15503909063) (lf 15503909063)) (node (lf 761889) (lf 7969741115451901263886) (lf 761889) (lf 761889))) (node (node (lf 1140973581) (lf 3326265) (lf 1140973581) (lf 1140973581)) (node (lf 97318524510351) (lf 9371981913024715604014) (lf 97318524510351) (lf 97318524510351)) (node (lf 122609439695047) (lf 1022401787874983958) (lf 122609439695047) (lf 122609439695047)) (node (lf 1958125) (lf 5903651740395191353366) (lf 1958125) (lf 1958125))) (node (node (lf 10404368998033136959498) (lf 3359083) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1107989974287270054) (lf 8486466146488078221370) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1761367) (lf 1022420481317765168) (lf 1761367) (lf 1761367)) (node (lf 974947) (lf 8560036935707285307424) (lf 974947) (lf 974947))) (node (node (lf 88521357615255) (lf 9297996769550045495326) (lf 88521357615255) (lf 88521357615255)) (node (lf 12819325087) (lf 1026933972255146062) (lf 12819325087) (lf 12819325087)) (node (lf 68725718605901) (lf 6493974566855176880140) (lf 68725718605901) (lf 68725718605901)) (node (lf 66527500640313) (lf 7969840213335401267248) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 303109) (lf 3211543) (lf 303109) (lf 303109)) (node (lf 3959775243) (lf 981879284283686956) (lf 3959775243) (lf 3959775243)) (node (lf 1044953874766020804) (lf 138001326563388) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 57731139018789) (lf 8191210130727875624974) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 10403094675) (lf 3342661) (lf 10403094675) (lf 10403094675)) (node (lf 11216124826914660876304) (lf 9371864822732938641460) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 7583965261) (lf 846761398985261082) (lf 7583965261) (lf 7583965261)) (node (lf 8389533805) (lf 7674638250666331865110) (lf 8389533805) (lf 8389533805))) (node (node (lf 12684894363) (lf 3408249) (lf 12684894363) (lf 12684894363)) (node (lf 1531963) (lf 1135009369001164858) (lf 1531963) (lf 1531963)) (node (lf 122610110881943) (lf 855787289937690684) (lf 122610110881943) (lf 122610110881943)) (node (lf 1859795) (lf 7305766425083811184672) (lf 1859795) (lf 1859795))) (node (node (lf 122608365592719) (lf 9150539910550412492830) (lf 122608365592719) (lf 122608365592719)) (node (lf 140200551768223) (lf 8412697198885266473044) (lf 140200551768223) (lf 140200551768223)) (node (lf 1826911) (lf 7010609501709550452748) (lf 1826911) (lf 1826911)) (node (lf 1007675) (lf 7010609525898806263864) (lf 1007675) (lf 1007675)))) (node (node (node (lf 2885787659) (lf 3277089) (lf 2885787659) (lf 2885787659)) (node (lf 90673421238059478307651620) (lf 9372080991117006307372) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698504387) (lf 1022435872064864268) (lf 14698504387) (lf 14698504387)) (node (lf 57731273252903) (lf 6936696429023057936404) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 12147925139) (lf 3490127) (lf 12147925139) (lf 12147925139)) (node (lf 33538661834789) (lf 8486529193584326639668) (lf 33538661834789) (lf 33538661834789)) (node (lf 14430134467) (lf 1022424878290599968) (lf 14430134467) (lf 14430134467)) (node (lf 1957999) (lf 7010483408616565243930) (lf 1957999) (lf 1957999))) (node (node (lf 14832607381) (lf 3539327) (lf 14832607381) (lf 14832607381)) (node (lf 68723570860085) (lf 963882477960216652) (lf 68723570860085) (lf 68723570860085)) (node (lf 8120901717) (lf 1022431477373730878) (lf 8120901717) (lf 8120901717)) (node (lf 16712114405) (lf 7010555471708161441828) (lf 16712114405) (lf 16712114405))) (node (node (lf 12013838499) (lf 9150611968144450551838) (lf 12013838499) (lf 12013838499)) (node (lf 103366442483872) (lf 9298276022413756923988) (lf 103366442483872) (lf 103366442483872)) (node (lf 69825364451359) (lf 8191020979543525720078) (lf 69825364451359) (lf 69825364451359)) (node (lf 8523604031) (lf 8560181066288524214332) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 13758472331) (lf 3522861) (lf 13758472331) (lf 13758472331)) (node (lf 8707655931444491223180) (lf 9371873826633658515502) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898132620) (lf 1022431474152505358) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13282196226605860044840) (lf 7010591491709087449108) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 1677910037) (lf 3318163) (lf 1677910037) (lf 1677910037)) (node (lf 134702591025301) (lf 9150503897146556252218) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311307530389) (lf 1022435873675477028) (lf 119311307530389) (lf 119311307530389)) (node (lf 16040714415) (lf 8117450182627737239578) (lf 16040714415) (lf 16040714415))) (node (node (lf 34636831121423) (lf 1144052852273938439) (lf 34636831121423) (lf 34636831121423)) (node (lf 1548461) (lf 9371981929517390020684) (lf 1548461) (lf 1548461)) (node (lf 104576584825607806998102042) (lf 1022438075651555408) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 7986798679) (lf 7674701308757696561188) (lf 7986798679) (lf 7986798679))) (node (node (lf 98967590576290) (lf 9371729710346070769708) (lf 98967590576290) (lf 98967590576290)) (node (lf 117111747289283) (lf 9372062999808240975958) (lf 117111747289283) (lf 117111747289283)) (node (lf 1144036915530088606) (lf 6051252710184853962766) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3162371) (lf 8191291221909447508030) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 548875) (lf 3326221) (lf 548875) (lf 548875)) (node (lf 7046766631) (lf 9150512896649229615148) (lf 7046766631) (lf 7046766631)) (node (lf 127008023109831) (lf 9372063007504822370404) (lf 127008023109831) (lf 127008023109831)) (node (lf 663585) (lf 8117360104038119899150) (lf 663585) (lf 663585))) (node (node (lf 2214731789) (lf 3473723) (lf 2214731789) (lf 2214731789)) (node (lf 105015240155279) (lf 9298276001523035996206) (lf 105015240155279) (lf 105015240155279)) (node (lf 131406606491791) (lf 846759199962005526) (lf 131406606491791) (lf 131406606491791)) (node (lf 1941675) (lf 8117261029244364079126) (lf 1941675) (lf 1941675))) (node (node (lf 14698143899) (lf 3506539) (lf 14698143899) (lf 14698143899)) (node (lf 1107989973884518550) (lf 981886980865081402) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 52232775720983) (lf 1022431476434206768) (lf 52232775720983) (lf 52232775720983)) (node (lf 811059) (lf 7674638256163890004000) (lf 811059) (lf 811059))) (node (node (lf 105014166282391) (lf 9150503881753393463326) (lf 105014166282391) (lf 105014166282391)) (node (lf 2089151) (lf 1035941171509903438) (lf 2089151) (lf 2089151)) (node (lf 68725718556749) (lf 7969714092754625363980) (lf 68725718556749) (lf 68725718556749)) (node (lf 136905641238745) (lf 7969849220534656024624) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 319495) (lf 3326231) (lf 319495) (lf 319495)) (node (lf 11611234443) (lf 8486529189186280128556) (lf 11611234443) (lf 11611234443)) (node (lf 5302214723) (lf 1022401787203895308) (lf 5302214723) (lf 5302214723)) (node (lf 130307766132901) (lf 8191291195521168441358) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 12013723795) (lf 3260743) (lf 12013723795) (lf 12013723795)) (node (lf 3959857203) (lf 7896161325630509187124) (lf 3959857203) (lf 3959857203)) (node (lf 5839167571) (lf 1022425977399590938) (lf 5839167571) (lf 5839167571)) (node (lf 7315693645) (lf 7674692293861860409366) (lf 7315693645) (lf 7315693645))) (node (node (lf 14832328853) (lf 3375485) (lf 14832328853) (lf 14832328853)) (node (lf 94905178124558541550600218) (lf 9372080998813587701818) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 122609976533143) (lf 1022425979681292348) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007157) (lf 8560145022098342395936) (lf 2007157) (lf 2007157))) (node (node (lf 8191210140627843104910) (lf 8412679154799943008286) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819308721) (lf 9298140914424935563348) (lf 12819308721) (lf 12819308721)) (node (lf 6376087583) (lf 7674701295563557027852) (lf 6376087583) (lf 6376087583)) (node (lf 2056379) (lf 8560145035292481929272) (lf 2056379) (lf 2056379)))) (node (node (node (lf 10403029131) (lf 3195173) (lf 10403029131) (lf 10403029131)) (node (lf 97318390292621) (lf 8412553062806469427246) (lf 97318390292621) (lf 97318390292621)) (node (lf 42336231399437) (lf 1022398488803180558) (lf 42336231399437) (lf 42336231399437)) (node (lf 128108608413863) (lf 8560009907512451268628) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 116560313360530) (lf 3490133) (lf 116560313360530) (lf 116560313360530)) (node (lf 33538930286613) (lf 1035926877858742324) (lf 33538930286613) (lf 33538930286613)) (node (lf 8043744303020015894674) (lf 1022439171941974048) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7584210991) (lf 6936714446720102334490) (lf 7584210991) (lf 7584210991))) (node (node (lf 990895282853200020) (lf 1117004865827602439) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 12685107373) (lf 8412697194487219961932) (lf 12685107373) (lf 12685107373)) (node (lf 16711885015) (lf 1022425980218163268) (lf 16711885015) (lf 16711885015)) (node (lf 16980549845) (lf 8560081973902582349860) (lf 16980549845) (lf 16980549845))) (node (node (lf 55528357404707) (lf 9298194927933650157598) (lf 55528357404707) (lf 55528357404707)) (node (lf 14161600707) (lf 9298140915524447191126) (lf 14161600707) (lf 14161600707)) (node (lf 122610245099727) (lf 6936651389728249266190) (lf 122610245099727) (lf 122610245099727)) (node (lf 1148555360443678942) (lf 8560226102284798001212) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 43433863667727) (lf 3506479) (lf 43433863667727) (lf 43433863667727)) (node (lf 1433647) (lf 9371900848231422787630) (lf 1433647) (lf 1433647)) (node (lf 52232238784583) (lf 1022399588717477908) (lf 52232238784583) (lf 52232238784583)) (node (lf 16712016101) (lf 7010609506107596963860) (lf 16712016101) (lf 16712016101))) (node (node (lf 2214797333) (lf 3391845) (lf 2214797333) (lf 2214797333)) (node (lf 9002839869819446395028) (lf 8486430117691059191866) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 121510599237829) (lf 1022413883576811558) (lf 121510599237829) (lf 121510599237829)) (node (lf 7584210993) (lf 8560226083593100328986) (lf 7584210993) (lf 7584210993))) (node (node (lf 34636696870935) (lf 783713204097630238) (lf 34636696870935) (lf 34636696870935)) (node (lf 139100905971885) (lf 9298276018015710412876) (lf 139100905971885) (lf 139100905971885)) (node (lf 122610245001371) (lf 999917871176597592) (lf 122610245001371) (lf 122610245001371)) (node (lf 2040055) (lf 6789194543922755797030) (lf 2040055) (lf 2040055))) (node (node (lf 125356406571173) (lf 810742498443296812) (lf 125356406571173) (lf 125356406571173)) (node (lf 15369609413) (lf 9150612001129799385178) (lf 15369609413) (lf 15369609413)) (node (lf 6376103969) (lf 6936696425724523053070) (lf 6376103969) (lf 6376103969)) (node (lf 3293443) (lf 8560262132181328658494) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204363) (lf 3260687) (lf 1204363) (lf 1204363)) (node (lf 3825606697) (lf 954857686519414828) (lf 3825606697) (lf 3825606697)) (node (lf 1777863) (lf 1144040757645934694) (lf 1777863) (lf 1777863)) (node (lf 811075) (lf 8191183109130111352846) (lf 811075) (lf 811075))) (node (node (lf 5436088337) (lf 3350935) (lf 5436088337) (lf 5436088337)) (node (lf 8781505959783715651750) (lf 837768494254080052) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8781650092566125297806) (lf 1022435872735952918) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1958059) (lf 7010483406417541988374) (lf 1958059) (lf 1958059))) (node (node (lf 14698111115) (lf 3457393) (lf 14698111115) (lf 14698111115)) (node (lf 1405189058262892584) (lf 1026922977138868282) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 103367511432038939215151174) (lf 1044959919931719728) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056437) (lf 7010591498306157215776) (lf 2056437) (lf 2056437))) (node (node (lf 87421577519247) (lf 8486430102297896402974) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819325103) (lf 1144027563506401358) (lf 12819325103) (lf 12819325103)) (node (lf 139103053766861) (lf 6936768482219049484300) (lf 139103053766861) (lf 139103053766861)) (node (lf 1121531563521933496) (lf 7969930285327948841008) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 204805) (lf 3408159) (lf 204805) (lf 204805)) (node (lf 12550758563) (lf 9371972904725949218860) (lf 12550758563) (lf 12550758563)) (node (lf 6107521035) (lf 1022413881831981068) (lf 6107521035) (lf 6107521035)) (node (lf 9003074085041039229092) (lf 8560262105793049591822) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 7748434236364146507923) (lf 3391821) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148170899) (lf 9371900851529957670964) (lf 12148170899) (lf 12148170899)) (node (lf 5839151123) (lf 1130525562596212762) (lf 5839151123) (lf 5839151123)) (node (lf 7315497005) (lf 7674701301061115166742) (lf 7315497005) (lf 7315497005))) (node (node (lf 10805747853) (lf 3473789) (lf 10805747853) (lf 10805747853)) (node (lf 105015911276699) (lf 9371873843126332932172) (lf 105015911276699) (lf 105015911276699)) (node (lf 9076770979996205891734) (lf 1022435875286089788) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121131061) (lf 8560226086891635212320) (lf 8121131061) (lf 8121131061))) (node (node (lf 2214846489) (lf 9371909846634584522782) (lf 2214846489) (lf 2214846489)) (node (lf 12685090977) (lf 9298185950421209350228) (lf 12685090977) (lf 12685090977)) (node (lf 8523604047) (lf 8191291194421656813580) (lf 8523604047) (lf 8523604047)) (node (lf 114852565098911132447113276) (lf 8117504242315940200504) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 13624270987) (lf 3211559) (lf 13624270987) (lf 13624270987)) (node (lf 130304007577765) (lf 9371783754641110941742) (lf 130304007577765) (lf 130304007577765)) (node (lf 51132458639373) (lf 1022408384407977998) (lf 51132458639373) (lf 51132458639373)) (node (lf 9076870067985174806694) (lf 7231862348601457147924) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10256524826167014998022) (lf 3473751) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 93091568025196665124454420) (lf 1135006070466281524) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48933972254741) (lf 1022413883442593828) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523735119) (lf 8560081968405024210970) (lf 8523735119) (lf 8523735119))) (node (node (lf 1302559) (lf 1144030862041055239) (lf 1302559) (lf 1302559)) (node (lf 12685107381) (lf 9298140910026889052236) (lf 12685107381) (lf 12685107381)) (node (lf 52233044189267) (lf 1022439174357893188) (lf 52233044189267) (lf 52233044189267)) (node (lf 16443416757) (lf 8117396144929766834212) (lf 16443416757) (lf 16443416757))) (node (node (lf 55528894341157) (lf 1144001175227334686) (lf 55528894341157) (lf 55528894341157)) (node (lf 55530505150531) (lf 9150611998930776129622) (lf 55530505150531) (lf 55530505150531)) (node (lf 122610245034143) (lf 8117243010447808053262) (lf 122610245034143) (lf 122610245034143)) (node (lf 8523849849) (lf 8191345264005464424508) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 96217938911371) (lf 3424565) (lf 96217938911371) (lf 96217938911371)) (node (lf 34637770711055) (lf 9150566940944269787182) (lf 34637770711055) (lf 34637770711055)) (node (lf 100949364644900102929465414) (lf 846758100450377748) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 893003) (lf 8560136008302017871892) (lf 893003) (lf 893003))) (node (node (lf 5972959257) (lf 3539301) (lf 5972959257) (lf 5972959257)) (node (lf 12819308711) (lf 9371873833230728282170) (lf 12819308711) (lf 12819308711)) (node (lf 134704738771093) (lf 1022421580158320678) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129454063665) (lf 6789140497428692369440) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 52231030431771) (lf 8412526032412612132894) (lf 52231030431771) (lf 52231030431771)) (node (lf 34638576082975) (lf 9150539936938691559502) (lf 34638576082975) (lf 34638576082975)) (node (lf 9224362949183415074970) (lf 1044959922884509788) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 16577781975) (lf 8560118003799113007142) (lf 16577781975) (lf 16577781975))) (node (node (lf 10846892702916925472774) (lf 7822257251347178405932) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1630279) (lf 1144034160576168026) (lf 1630279) (lf 1630279)) (node (lf 778321) (lf 8191075022739054264334) (lf 778321) (lf 778321)) (node (lf 3383707) (lf 8117540284307098763344) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597603) (lf 3277077) (lf 1597603) (lf 1597603)) (node (lf 3154485291) (lf 963864885774172204) (lf 3154485291) (lf 3154485291)) (node (lf 1908933) (lf 1135043453861691504) (lf 1908933) (lf 1908933)) (node (lf 1859779) (lf 8191201123528620867598) (lf 1859779) (lf 1859779))) (node (node (lf 1812111379) (lf 3195205) (lf 1812111379) (lf 1812111379)) (node (lf 1450033) (lf 8043699249423435006004) (lf 1450033) (lf 1450033)) (node (lf 5436465229) (lf 1130491477735243802) (lf 5436465229) (lf 5436465229)) (node (lf 1663147) (lf 6789140491931134230550) (lf 1663147) (lf 1663147))) (node (node (lf 120409073868939) (lf 3424627) (lf 120409073868939) (lf 120409073868939)) (node (lf 1515701) (lf 9150620990736868098106) (lf 1515701) (lf 1515701)) (node (lf 103367511432038389123694614) (lf 1022431476971077688) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023651) (lf 7969840204539308245024) (lf 2023651) (lf 2023651))) (node (node (lf 122608365592731) (lf 9371873817837565493278) (lf 122608365592731) (lf 122608365592731)) (node (lf 140200551866527) (lf 8043744303011894837332) (lf 140200551866527) (lf 140200551866527)) (node (lf 14832804045) (lf 8560081960708442816524) (lf 14832804045) (lf 14832804045)) (node (lf 1121530463204868280) (lf 8117540266714912718896) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 9740061028098951397380) (lf 3522847) (lf 9740061028098951397380) (lf 9740061028098951397380)) (node (lf 26941055082509) (lf 1135001672419770412) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980235) (lf 1022421578413490188) (lf 13758980235) (lf 13758980235)) (node (lf 65428391796839) (lf 8191029990041315360788) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 10182836929063844724740) (lf 3359055) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12550824099) (lf 9371909858729212428340) (lf 12550824099) (lf 12550824099)) (node (lf 14698586323) (lf 846764697520144416) (lf 14698586323) (lf 14698586323)) (node (lf 16980484301) (lf 8560226081394077073430) (lf 16980484301) (lf 16980484301))) (node (node (lf 14832377997) (lf 3408255) (lf 14832377997) (lf 14832377997)) (node (lf 9224218816401005428890) (lf 954875278705459276) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 5973401685) (lf 1022439173821022268) (lf 5973401685) (lf 5973401685)) (node (lf 7852564565) (lf 7969741127546529169444) (lf 7852564565) (lf 7852564565))) (node (node (lf 2617548835) (lf 9298140884738121613342) (lf 2617548835) (lf 2617548835)) (node (lf 104466222612656) (lf 9371981933915436531796) (lf 104466222612656) (lf 104466222612656)) (node (lf 69825364451415) (lf 5534689832924518449166) (lf 69825364451415) (lf 69825364451415)) (node (lf 1139548161054572732) (lf 7674701321951836094524) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1155085) (lf 3326247) (lf 1155085) (lf 1155085)) (node (lf 103915460010125) (lf 9298077843139431333934) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323533) (lf 1022420479036063758) (lf 130306155323533) (lf 130306155323533)) (node (lf 66528037642343) (lf 6789194534027151147028) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 118208171532435) (lf 3440987) (lf 118208171532435) (lf 118208171532435)) (node (lf 99517816152213) (lf 9372080995515052818484) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974726248130400632852) (lf 1022421580024102948) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16040911055) (lf 7674701303260138422298) (lf 16040911055) (lf 16040911055))) (node (node (lf 52229017165851) (lf 138546787516423) (lf 52229017165851) (lf 52229017165851)) (node (lf 16980091067) (lf 9150611993433217990732) (lf 16980091067) (lf 16980091067)) (node (lf 104576584825608357357961290) (lf 1022439174492110918) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8121147495) (lf 7969840206738331500580) (lf 8121147495) (lf 8121147495))) (node (node (lf 99517413499043) (lf 6862972516317008347180) (lf 99517413499043) (lf 99517413499043)) (node (lf 11953940561512599404548) (lf 1117010363386036310) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 140202699579551) (lf 7010456380421731205134) (lf 140202699579551) (lf 140202699579551)) (node (lf 8389599345) (lf 7969876249829001691198) (lf 8389599345) (lf 8389599345)))) (node (node (node (lf 113260302033034) (lf 3211577) (lf 113260302033034) (lf 113260302033034)) (node (lf 91277957943850287122169870) (lf 9150611976940543574062) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 122609573945543) (lf 1022431474555158548) (lf 122609573945543) (lf 122609573945543)) (node (lf 811083) (lf 8560226080294565445652) (lf 811083) (lf 811083))) (node (node (lf 32437673615371) (lf 3211625) (lf 32437673615371) (lf 32437673615371)) (node (lf 12013854871) (lf 9150539925943575281722) (lf 12013854871) (lf 12013854871)) (node (lf 9003002018649834406036) (lf 1022439172344627238) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1007733) (lf 8191093047033168429088) (lf 1007733) (lf 1007733))) (node (node (lf 52231030431759) (lf 9371756724247253647390) (lf 52231030431759) (lf 52231030431759)) (node (lf 1432179320012783646) (lf 9150548944137946316878) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 6241869901) (lf 6051198665889813790732) (lf 6241869901) (lf 6241869901)) (node (lf 66528440295481) (lf 8191183127821809025072) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10847144907794593103878) (lf 7600977387255553949740) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12027736550504384708614) (lf 1035953266137808996) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 761945) (lf 7969732108252646506510) (lf 761945) (lf 761945)) (node (lf 3260681) (lf 8560289163674697580624) (lf 3260681) (lf 3260681)))))) (node (node (node (node (node (lf 548871) (lf 3244301) (lf 548871) (lf 548871)) (node (lf 2751782949) (lf 9371864818334892130348) (lf 2751782949) (lf 2751782949)) (node (lf 118211393151171) (lf 1135032458745348196) (lf 118211393151171) (lf 118211393151171)) (node (lf 729169) (lf 6936768483318561112078) (lf 729169) (lf 729169))) (node (node (lf 2214731791) (lf 3359035) (lf 2214731791) (lf 2214731791)) (node (lf 105015240155303) (lf 1116988373153480750) (lf 105015240155303) (lf 105015240155303)) (node (lf 113813078204559) (lf 1022407285433204758) (lf 113813078204559) (lf 113813078204559)) (node (lf 1941731) (lf 6936669408524805292054) (lf 1941731) (lf 1941731))) (node (node (lf 10671579283) (lf 3391851) (lf 10671579283) (lf 10671579283)) (node (lf 1107989974287270038) (lf 963872582355566650) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 52232775721043) (lf 855780692867924016) (lf 52232775721043) (lf 52232775721043)) (node (lf 974931) (lf 6936768493214165762080) (lf 974931) (lf 974931))) (node (node (lf 88521357615247) (lf 7600977379558972555294) (lf 88521357615247) (lf 88521357615247)) (node (lf 17114325179) (lf 9150611994532729618510) (lf 17114325179) (lf 17114325179)) (node (lf 6241820749) (lf 6789122472035066576908) (lf 6241820749) (lf 6241820749)) (node (lf 113643491687329514818043960) (lf 8117414165925346115632) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 565253) (lf 3227927) (lf 565253) (lf 565253)) (node (lf 11745468587) (lf 9150566939844758159404) (lf 11745468587) (lf 11745468587)) (node (lf 1663051) (lf 1022395190134030348) (lf 1663051) (lf 1663051)) (node (lf 107598678076773038304280644) (lf 8560145012202737745934) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 12013707411) (lf 3162439) (lf 12013707411) (lf 12013707411)) (node (lf 11879702701) (lf 927840486801653812) (lf 11879702701) (lf 11879702701)) (node (lf 14027448525) (lf 1022421579353014298) (lf 14027448525) (lf 14027448525)) (node (lf 7584194637) (lf 8560081966206000955414) (lf 7584194637) (lf 7584194637))) (node (node (lf 14832378011) (lf 3449251) (lf 14832378011) (lf 14832378011)) (node (lf 34638710399003) (lf 1144016568390123578) (lf 34638710399003) (lf 34638710399003)) (node (lf 119311441649815) (lf 882808887701962812) (lf 119311441649815) (lf 119311441649815)) (node (lf 1859763) (lf 7674701306558673305632) (lf 1859763) (lf 1859763))) (node (node (lf 7010483411371519295630) (lf 9298113863140357341214) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12819341497) (lf 8486484175180238897236) (lf 12819341497) (lf 12819341497)) (node (lf 6376087639) (lf 7674692288364302270476) (lf 6376087639) (lf 6376087639)) (node (lf 2072827) (lf 7674692312553558081592) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1812062219) (lf 3359011) (lf 1812062219) (lf 1812062219)) (node (lf 90673421238059478307651596) (lf 810743597954924590) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14698504331) (lf 1022438071088152588) (lf 14698504331) (lf 14698504331)) (node (lf 108203214782563847118798918) (lf 7010483405318030360596) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 14295408787) (lf 3375445) (lf 14295408787) (lf 14295408787)) (node (lf 33538661834773) (lf 1026919678603984948) (lf 33538661834773) (lf 33538661834773)) (node (lf 14430134419) (lf 1022431475360464928) (lf 14430134419) (lf 14430134419)) (node (lf 7584211047) (lf 7674566195271317061658) (lf 7584211047) (lf 7584211047))) (node (node (lf 14832607373) (lf 1144013269854748677) (lf 14832607373) (lf 14832607373)) (node (lf 68723570860077) (lf 9150548943038434689100) (lf 68723570860077) (lf 68723570860077)) (node (lf 8120901657) (lf 1022439173955239998) (lf 8120901657) (lf 8120901657)) (node (lf 16712114389) (lf 7674638258362913259556) (lf 16712114389) (lf 16712114389))) (node (node (lf 11476983971) (lf 9298185920734395400222) (lf 11476983971) (lf 11476983971)) (node (lf 4765294659) (lf 9372062998708729348180) (lf 4765294659) (lf 4765294659)) (node (lf 69825364418639) (lf 5682272792713718054926) (lf 69825364418639) (lf 69825364418639)) (node (lf 115457101795695841518534718) (lf 7969930291925018607676) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13758734477) (lf 3408175) (lf 13758734477) (lf 13758734477)) (node (lf 8707709976289488486540) (lf 7896161322331974303790) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854107422429315212) (lf 1022435872199081998) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136904835916005) (lf 7674674278363839266836) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 2214797335) (lf 3473761) (lf 2214797335) (lf 2214797335)) (node (lf 6936804533563976614036) (lf 9298077849736501100602) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 121510330785989) (lf 1022438072698765348) (lf 121510330785989) (lf 121510330785989)) (node (lf 1144045712428351662) (lf 7969930273233320935450) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 52229017165839) (lf 8412490003615593103390) (lf 52229017165839) (lf 52229017165839)) (node (lf 16980091053) (lf 1117004865827897420) (lf 16980091053) (lf 16980091053)) (node (lf 122610379350227) (lf 1022439175163199568) (lf 122610379350227) (lf 122610379350227)) (node (lf 17114800375) (lf 8117423166527531106340) (lf 17114800375) (lf 17114800375))) (node (node (lf 125355869642914) (lf 7527082324569524437036) (lf 125355869642914) (lf 125355869642914)) (node (lf 125907840311491) (lf 9372081014206750490710) (lf 125907840311491) (lf 125907840311491)) (node (lf 1144036915530023070) (lf 6125039686479826386958) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3195139) (lf 8560226103384309628990) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 286739) (lf 3162383) (lf 286739) (lf 286739)) (node (lf 3288670245) (lf 9371873825534146887724) (lf 3288670245) (lf 3288670245)) (node (lf 1035945575865442498) (lf 9372081021903331885156) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 12986931216839938277408) (lf 8560081961807954444302) (lf 12986931216839938277408) (lf 12986931216839938277408))) (node (node (lf 3288473613) (lf 3506491) (lf 3288473613) (lf 3288473613)) (node (lf 131404458762415) (lf 9372062977818008420398) (lf 131404458762415) (lf 131404458762415)) (node (lf 8781650092566125297862) (lf 1022424877619511318) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1958115) (lf 8191048005539336503318) (lf 1958115) (lf 1958115))) (node (node (lf 12550627475) (lf 3539307) (lf 12550627475) (lf 12550627475)) (node (lf 1515577) (lf 9150566947541339553850) (lf 1515577) (lf 1515577)) (node (lf 48934106488855) (lf 1022435874480783408) (lf 48934106488855) (lf 48934106488855)) (node (lf 679987) (lf 7969786161343779700768) (lf 679987) (lf 679987))) (node (node (lf 122606352326807) (lf 9298077834343338311710) (lf 122606352326807) (lf 122606352326807)) (node (lf 12819226783) (lf 9371981930616901648462) (lf 12819226783) (lf 12819226783)) (node (lf 121510733455565) (lf 7010501415318493364236) (lf 121510733455565) (lf 121510733455565)) (node (lf 136905641107641) (lf 8117423173124600873008) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 581639) (lf 3162395) (lf 581639) (lf 581639)) (node (lf 11745452195) (lf 1026915280557473836) (lf 11745452195) (lf 11745452195)) (node (lf 6107553867) (lf 1022405085738827788) (lf 6107553867) (lf 6107553867)) (node (lf 134705812644005) (lf 8560226076996030562318) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 14161207443) (lf 3293511) (lf 14161207443) (lf 14161207443)) (node (lf 1482931) (lf 8412670159695316156468) (lf 1482931) (lf 1482931)) (node (lf 6107603027) (lf 1022431474957811738) (lf 6107603027) (lf 6107603027)) (node (lf 7315693613) (lf 8117414151631694954518) (lf 7315693613) (lf 7315693613))) (node (node (lf 12684845197) (lf 3391869) (lf 12684845197) (lf 12684845197)) (node (lf 94905178115550791936065562) (lf 8412643151291691417676) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9076798002144061571270) (lf 936852083230507068) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389599349) (lf 7969930276531855818784) (lf 8389599349) (lf 8389599349))) (node (node (lf 8191210140627843072142) (lf 963857189192777758) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819308705) (lf 8486529211176512684116) (lf 12819308705) (lf 12819308705)) (node (lf 6376054863) (lf 8117423153333391573004) (lf 6376054863) (lf 6376054863)) (node (lf 2072701) (lf 7674728341350577111096) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13624254603) (lf 3260709) (lf 13624254603) (lf 13624254603)) (node (lf 95119232770189) (lf 837765195719196718) (lf 95119232770189) (lf 95119232770189)) (node (lf 51132727140421) (lf 1022399588314824718) (lf 51132727140421) (lf 51132727140421)) (node (lf 9076870068535266394310) (lf 6493992585651732906004) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1237015) (lf 3359063) (lf 1237015) (lf 1237015)) (node (lf 31339638464533) (lf 9150620987438333214772) (lf 31339638464533) (lf 31339638464533)) (node (lf 1744981) (lf 1130525562998865952) (lf 1744981) (lf 1744981)) (node (lf 8523735143) (lf 7969732114849716273178) (lf 8523735143) (lf 8523735143))) (node (node (lf 990895282853200012) (lf 1144026463994478597) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 1548475) (lf 8486484170782192386124) (lf 1548475) (lf 1548475)) (node (lf 16711885013) (lf 1022431477776384068) (lf 16711885013) (lf 16711885013)) (node (lf 16980549813) (lf 6936804524210208047140) (lf 16980549813) (lf 16980549813))) (node (node (lf 55528894275619) (lf 9371981904228622581790) (lf 55528894275619) (lf 55528894275619)) (node (lf 14161633475) (lf 9371927891819419615318) (lf 14161633475) (lf 14161633475)) (node (lf 140202699612375) (lf 7010438366023221690382) (lf 140202699612375) (lf 140202699612375)) (node (lf 1148555360443678910) (lf 8117540273311982485564) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 81604190059559036492267526) (lf 3244337) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 34637904994343) (lf 9150548926545760272430) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535523106831) (lf 1022407285298987028) (lf 44535523106831) (lf 44535523106831)) (node (lf 136355080093924) (lf 7674692292762348781588) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 3825410069) (lf 3424613) (lf 3825410069) (lf 3825410069)) (node (lf 9002857884217955877012) (lf 927843785336537146) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134705007239381) (lf 846767996055027750) (lf 134705007239381) (lf 134705007239381)) (node (lf 7584194609) (lf 8191327230915257237530) (lf 7584194609) (lf 7584194609))) (node (node (lf 52228882915351) (lf 9297942726354516951070) (lf 52228882915351) (lf 52228882915351)) (node (lf 16980091061) (lf 9372062994310682837068) (lf 16980091061) (lf 16980091061)) (node (lf 9224371956933029675210) (lf 1022439175700070488) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17114783975) (lf 7674638259462424887334) (lf 17114783975) (lf 17114783975))) (node (node (lf 1368103) (lf 9150395803058917769260) (lf 1368103) (lf 1368103)) (node (lf 15369674949) (lf 1035947768579670106) (lf 15369674949) (lf 15369674949)) (node (lf 6376071249) (lf 7010483402019495477262) (lf 6376071249) (lf 6376071249)) (node (lf 3326211) (lf 8117504248913009967172) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1335435) (lf 3293455) (lf 1335435) (lf 1335435)) (node (lf 7046832169) (lf 9150539918246993887276) (lf 7046832169) (lf 7046832169)) (node (lf 1908935) (lf 9298276032309361573990) (lf 1908935) (lf 1908935)) (node (lf 811043) (lf 7231970431693979353102) (lf 811043) (lf 811043))) (node (node (lf 5436219409) (lf 3547567) (lf 5436219409) (lf 5436219409)) (node (lf 8781505959783715651726) (lf 9150422829054728552500) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8781650092566125265038) (lf 1022438071759241238) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1859787) (lf 7674566193072293806102) (lf 1859787) (lf 1859787))) (node (node (lf 14698373275) (lf 3482023) (lf 14698373275) (lf 14698373275)) (node (lf 11511308765289616048152) (lf 9150611983537613340730) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 103366625961301253300994070) (lf 846777891659677752) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2007267) (lf 7674674284960909033504) (lf 2007267) (lf 2007267))) (node (node (lf 122606218076311) (lf 927828392173748254) (lf 122606218076311) (lf 122606218076311)) (node (lf 12819325087) (lf 9298276019115222040654) (lf 12819325087) (lf 12819325087)) (node (lf 14832853197) (lf 7010555458514021908492) (lf 14832853197) (lf 14832853197)) (node (lf 1121531563521802424) (lf 8117504237917893689392) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 204817) (lf 3440927) (lf 204817) (lf 204817)) (node (lf 12550758539) (lf 1035922479812231212) (lf 12550758539) (lf 12550758539)) (node (lf 13893214411) (lf 1022418279878557708) (lf 13893214411) (lf 13893214411)) (node (lf 9003056068993060733092) (lf 8560280120191559106574) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1220629) (lf 3440973) (lf 1220629) (lf 1220629)) (node (lf 1532083) (lf 8043744285419708792884) (lf 1532083) (lf 1532083)) (node (lf 6107586627) (lf 1044959918455324698) (lf 6107586627) (lf 6107586627)) (node (lf 16980484325) (lf 8117423158830949711894) (lf 16980484325) (lf 16980484325))) (node (node (lf 12684894357) (lf 3506557) (lf 12684894357) (lf 12684894357)) (node (lf 9224227824150620029098) (lf 8043735291414593568844) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9076798002144061472918) (lf 990895278759051324) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389566565) (lf 8117540257918819696672) (lf 8389566565) (lf 8389566565))) (node (node (lf 2214846481) (lf 8412697169198452523038) (lf 2214846481) (lf 2214846481)) (node (lf 12685025441) (lf 9371972926716181774420) (lf 12685025441) (lf 12685025441)) (node (lf 6375989279) (lf 8560226075896518934540) (lf 6375989279) (lf 6375989279)) (node (lf 139104664527069) (lf 8191291218610912624696) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 11476885643) (lf 3227943) (lf 11476885643) (lf 11476885643)) (node (lf 103915728511117) (lf 7600977388355065577518) (lf 103915728511117) (lf 103915728511117)) (node (lf 100344827939109294114947140) (lf 1022413881966198798) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1908841) (lf 7674584206371291693076) (lf 1908841) (lf 1908841))) (node (node (lf 84023517438318590189256710) (lf 3490135) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101716973740197) (lf 1144013269855240244) (lf 101716973740197) (lf 101716973740197)) (node (lf 51132995510293) (lf 1022418281489170468) (lf 51132995510293) (lf 51132995510293)) (node (lf 8523735087) (lf 6936804518712649908250) (lf 8523735087) (lf 8523735087))) (node (node (lf 18144022454295) (lf 136347495825413) (lf 18144022454295) (lf 18144022454295)) (node (lf 139100906021045) (lf 9371927886321861476428) (lf 139100906021045) (lf 139100906021045)) (node (lf 52233044189211) (lf 1044959921273897028) (lf 52233044189211) (lf 52233044189211)) (node (lf 9298276040562678857908) (lf 8560118002699601379364) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 88253503491431971867082756) (lf 9298275992726942973982) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 55531042021443) (lf 9371972927815693402198) (lf 55531042021443) (lf 55531042021443)) (node (lf 140202699612319) (lf 8191029986742780477454) (lf 140202699612319) (lf 140202699612319)) (node (lf 1040509) (lf 8560280145480326545468) (lf 1040509) (lf 1040509)))) (node (node (node (lf 113810124955787) (lf 3473717) (lf 113810124955787) (lf 113810124955787)) (node (lf 61027123585063) (lf 9298140893534214635566) (lf 61027123585063) (lf 61027123585063)) (node (lf 100949364644900102929465358) (lf 1022420479438716948) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 892971) (lf 8560145015501272629268) (lf 892971) (lf 892971))) (node (node (lf 5973155865) (lf 3408231) (lf 5973155865) (lf 5973155865)) (node (lf 12819308695) (lf 8412670162993851039802) (lf 12819308695) (lf 12819308695)) (node (lf 134704470204565) (lf 1022424878693253158) (lf 134704470204565) (lf 134704470204565)) (node (lf 7583965233) (lf 6936714450018637217824) (lf 7583965233) (lf 7583965233))) (node (node (lf 34636696838159) (lf 810734801861902366) (lf 34636696838159) (lf 34636696838159)) (node (lf 69823216705583) (lf 9371900865823608832078) (lf 69823216705583) (lf 69823216705583)) (node (lf 9224371956382669815962) (lf 1044959923018727518) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023655) (lf 7969840207837843128358) (lf 2023655) (lf 2023655))) (node (node (lf 88859811084653856798556166) (lf 8412553061706957799468) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 56630687948871) (lf 9298276025712291807322) (lf 56630687948871) (lf 56630687948871)) (node (lf 6376005665) (lf 8560009904213916385294) (lf 6376005665) (lf 6376005665)) (node (lf 3178761) (lf 8191327260602071187536) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 106663500726410) (lf 3293461) (lf 106663500726410) (lf 106663500726410)) (node (lf 3959791659) (lf 9150548925446248644652) (lf 3959791659) (lf 3959791659)) (node (lf 1777873) (lf 1144050653250650224) (lf 1777873) (lf 1777873)) (node (lf 1859747) (lf 7674701296663068655630) (lf 1859747) (lf 1859747))) (node (node (lf 5570207763) (lf 3227973) (lf 5570207763) (lf 5570207763)) (node (lf 62125695688749) (lf 918833287546896436) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843434573) (lf 1022407285701640218) (lf 62127843434573) (lf 62127843434573)) (node (lf 9224444023323630321834) (lf 6936714444521079078934) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 8043618172539877081226) (lf 3473779) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16711622837) (lf 9298194943326812946490) (lf 16711622837) (lf 16711622837)) (node (lf 119311441748119) (lf 1022435875017654328) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023635) (lf 8117414157129253093408) (lf 2023635) (lf 2023635))) (node (node (lf 105014031999119) (lf 7896161313535881281566) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819226783) (lf 963886876006727764) (lf 12819226783) (lf 12819226783)) (node (lf 16980353237) (lf 7231952416195958210572) (lf 16980353237) (lf 16980353237)) (node (lf 1024123) (lf 8560262124484747264048) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1138699) (lf 3178785) (lf 1138699) (lf 1138699)) (node (lf 33538393350157) (lf 1144008871808729132) (lf 33538393350157) (lf 33538393350157)) (node (lf 13893198019) (lf 1022424876948422668) (lf 13893198019) (lf 13893198019)) (node (lf 61029942616103) (lf 6936669407425293664276) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 10182981044251920580612) (lf 3408207) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12550824083) (lf 981883682330198068) (lf 12550824083) (lf 12550824083)) (node (lf 14295916739) (lf 1022420480244023328) (lf 14295916739) (lf 14295916739)) (node (lf 16980484269) (lf 8191327228716233981974) (lf 16980484269) (lf 16980484269))) (node (node (lf 14832607393) (lf 3441023) (lf 14832607393) (lf 14832607393)) (node (lf 9224227823600260169882) (lf 9150539935839179931724) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 66526426882133) (lf 1044938474623098940) (lf 66526426882133) (lf 66526426882133)) (node (lf 7852564533) (lf 8560036937906308562980) (lf 7852564533) (lf 7852564533))) (node (node (lf 87650737709102135901454371) (lf 9371927861033094037534) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 104466222612640) (lf 1117009263874408532) (lf 104466222612640) (lf 104466222612640)) (node (lf 52232909938719) (lf 5903624714399380570126) (lf 52232909938719) (lf 52232909938719)) (node (lf 1139548160517701820) (lf 8560145037491505184828) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 9887652990688889487364) (lf 3375405) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 130303739076749) (lf 9371864819434403758126) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132676) (lf 1022421578547707918) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 66528037642341) (lf 6936768486617095995412) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 14429642899) (lf 3473755) (lf 14429642899) (lf 14429642899)) (node (lf 103916265447589) (lf 7600977394952135344186) (lf 103916265447589) (lf 103916265447589)) (node (lf 102762974726246480931749908) (lf 1022424878559035428) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16040911023) (lf 8117423161029972967450) (lf 16040911023) (lf 16040911023))) (node (node (lf 18144022421519) (lf 139646433361925) (lf 18144022421519) (lf 18144022421519)) (node (lf 12685058221) (lf 9371972922318135263308) (lf 12685058221) (lf 12685058221)) (node (lf 104576584825608357357961242) (lf 1044959921408114758) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8121147479) (lf 8117414159328276348964) (lf 8121147479) (lf 8121147479))) (node (node (lf 125905692565667) (lf 8412499018511429255212) (lf 125905692565667) (lf 125905692565667)) (node (lf 11953940565910645915652) (lf 1135024762163953750) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 140202699514015) (lf 7674539167076483022862) (lf 140202699514015) (lf 140202699514015)) (node (lf 1024121) (lf 7969885257028256448574) (lf 1024121) (lf 1024121)))) (node (node (node (lf 113261375774858) (lf 3227961) (lf 113261375774858) (lf 113261375774858)) (node (lf 91277957943849737030778894) (lf 9371972905825460846638) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 114912858267791) (lf 1022435872601735188) (lf 114912858267791) (lf 114912858267791)) (node (lf 811051) (lf 8191327227616722354196) (lf 811051) (lf 811051))) (node (node (lf 50031738740763) (lf 3260777) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819161239) (lf 9298113878533520130106) (lf 12819161239) (lf 12819161239)) (node (lf 9002984002601856041108) (lf 1044959919260631078) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 958563) (lf 8560027928508030550048) (lf 958563) (lf 958563))) (node (node (lf 86441664369572614550798350) (lf 8486340030305348829214) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1432213954964602910) (lf 9371909873022863589454) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 8389369947) (lf 6936642381429482881036) (lf 8389369947) (lf 8389369947)) (node (lf 8121032793) (lf 8560118009296671146032) (lf 8121032793) (lf 8121032793))) (node (node (lf 11745419427) (lf 8043699245025388494892) (lf 11745419427) (lf 11745419427)) (node (lf 12027736550504854511622) (lf 9150621013826612281444) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 6241853473) (lf 8117306060842591354894) (lf 6241853473) (lf 6241853473)) (node (lf 3293449) (lf 8191345279398627213400) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 155659) (lf 3260685) (lf 155659) (lf 155659)) (node (lf 3288670247) (lf 8412643133699505373228) (lf 3288670247) (lf 3288670247)) (node (lf 127007486173379) (lf 1144039658134306916) (lf 127007486173379) (lf 127007486173379)) (node (lf 5973352481) (lf 7674638246268285353998) (lf 5973352481) (lf 5973352481))) (node (node (lf 3288473615) (lf 3391803) (lf 3288473615) (lf 3288473615)) (node (lf 97318524477583) (lf 1135002771931398190) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609439694991) (lf 1022408384944848918) (lf 122609439694991) (lf 122609439694991)) (node (lf 2056429) (lf 7010456384819777716246) (lf 2056429) (lf 2056429))) (node (node (lf 10671579275) (lf 3441003) (lf 10671579275) (lf 10671579275)) (node (lf 1107986675349635222) (lf 9371909862027747311674) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 52232775721031) (lf 1022421580829409328) (lf 52232775721031) (lf 52232775721031)) (node (lf 974899) (lf 7010555469509138186272) (lf 974899) (lf 974899))) (node (node (lf 122606352326811) (lf 8043699237328807100446) (lf 122606352326811) (lf 122606352326811)) (node (lf 1564847) (lf 9298185947122674466894) (lf 1564847) (lf 1564847)) (node (lf 8389369941) (lf 6936696424625011425292) (lf 8389369941) (lf 8389369941)) (node (lf 136905775456473) (lf 8191201142220318539824) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 122887) (lf 3277079) (lf 122887) (lf 122887)) (node (lf 11611234467) (lf 9298140892434703007788) (lf 11611234467) (lf 11611234467)) (node (lf 5302231115) (lf 1022398488668962828) (lf 5302231115) (lf 5302231115)) (node (lf 107598678076773038304280612) (lf 7969885230639977381902) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 14161191059) (lf 3211591) (lf 14161191059) (lf 14161191059)) (node (lf 11879694508) (lf 9150512901047276126260) (lf 11879694508) (lf 11879694508)) (node (lf 14027440332) (lf 1130507970409906202) (lf 14027440332) (lf 14027440332)) (node (lf 7584194605) (lf 6936804516513626652694) (lf 7584194605) (lf 7584194605))) (node (node (lf 10403094669) (lf 3187075) (lf 10403094669) (lf 10403094669)) (node (lf 94905178124558541550665770) (lf 9298276008120105762874) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122609976631447) (lf 1022424880169648188) (lf 122609976631447) (lf 122609976631447)) (node (lf 1728691) (lf 7969849211738563002400) (lf 1728691) (lf 1728691))) (node (node (lf 8191075032088930599054) (lf 9371900839435329765406) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819341489) (lf 981901274516242516) (lf 12819341489) (lf 12819341489)) (node (lf 6376087631) (lf 8191201122429109239820) (lf 6376087631) (lf 6376087631)) (node (lf 2089211) (lf 8117414170323392626744) (lf 2089211) (lf 2089211)))) (node (node (node (lf 5033385995) (lf 3457315) (lf 5033385995) (lf 5033385995)) (node (lf 90673421238057828838834188) (lf 9150395804158429397038) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8043708269824413548682) (lf 1022439170599796748) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 108203214782563297027211302) (lf 7674566191972782178324) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 117110136283283) (lf 3424597) (lf 117110136283283) (lf 117110136283283)) (node (lf 29140480991253) (lf 9150611980239078457396) (lf 29140480991253) (lf 29140480991253)) (node (lf 14698569923) (lf 1022435873407041568) (lf 14698569923) (lf 14698569923)) (node (lf 8523751535) (lf 7969714100451206758426) (lf 8523751535) (lf 8523751535))) (node (node (lf 846764701211852940) (lf 1144013269854748679) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 68723570810925) (lf 9298122895628379537484) (lf 68723570810925) (lf 68723570810925)) (node (lf 14564384981) (lf 1130525565012131902) (lf 14564384981) (lf 14564384981)) (node (lf 16712114357) (lf 7969786163542802956324) (lf 16712114357) (lf 16712114357))) (node (node (lf 8338730055520019054755) (lf 9371972897029367824414) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97322144410151951708749891) (lf 9372081013107238862932) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 69825364418591) (lf 5903633721598635327502) (lf 69825364418591) (lf 69825364418591)) (node (lf 140204310257855) (lf 8117504244514963456060) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 112161729912970) (lf 3440943) (lf 112161729912970) (lf 112161729912970)) (node (lf 8707709974640019669132) (lf 954858786031042606) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898083468) (lf 1022438071222370318) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15638257893) (lf 8117396136133673811988) (lf 15638257893) (lf 15638257893))) (node (node (lf 3825410071) (lf 3514795) (lf 3825410071) (lf 3825410071)) (node (lf 9002857885867424759972) (lf 9371864826031473524794) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121510330785941) (lf 1022439172210409508) (lf 121510330785941) (lf 121510330785941)) (node (lf 7584211049) (lf 8117504225823265783834) (lf 7584211049) (lf 7584211049))) (node (node (lf 52231030448159) (lf 9150359766565317345310) (lf 52231030448159) (lf 52231030448159)) (node (lf 2072765) (lf 1135019264605814860) (lf 2072765) (lf 2072765)) (node (lf 122610379350171) (lf 1044959922079203408) (lf 122610379350171) (lf 122610379350171)) (node (lf 16712130791) (lf 8560145024297365651492) (lf 16712130791) (lf 16712130791))) (node (node (lf 125356406513826) (lf 7822230229749414133804) (lf 125356406513826) (lf 125356406513826)) (node (lf 125908377182403) (lf 8486529214475047567450) (lf 125908377182403) (lf 125908377182403)) (node (lf 1144036915261587614) (lf 6493974567954688507918) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3227907) (lf 8117540274411494113342) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 548883) (lf 3211535) (lf 548883) (lf 548883)) (node (lf 3825541157) (lf 7896161321232462676012) (lf 3825541157) (lf 3825541157)) (node (lf 1630405) (lf 1117019159479058534) (lf 1630405) (lf 1630405)) (node (lf 827491) (lf 6936804512115580141582) (lf 827491) (lf 827491))) (node (node (lf 5435957261) (lf 3522875) (lf 5435957261) (lf 5435957261)) (node (lf 131403519221903) (lf 9372080992216517935150) (lf 131403519221903) (lf 131403519221903)) (node (lf 8191291231262545068174) (lf 1022425977131155478) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2056431) (lf 6789122477532624715798) (lf 2056431) (lf 2056431))) (node (node (lf 14698111123) (lf 3285391) (lf 14698111123) (lf 14698111123)) (node (lf 66524279119897) (lf 9371927876426256826426) (lf 66524279119897) (lf 66524279119897)) (node (lf 65427317907527) (lf 1022438073504071728) (lf 65427317907527) (lf 65427317907527)) (node (lf 111830139851395718072385586) (lf 8560081971703559094304) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 122606352326799) (lf 9371864810638310735902) (lf 122606352326799) (lf 122606352326799)) (node (lf 17114325167) (lf 1117005965339525198) (lf 17114325167) (lf 17114325167)) (node (lf 139103053766869) (lf 7674584201973245181964) (lf 139103053766869) (lf 139103053766869)) (node (lf 136904835801273) (lf 8560145030894435418160) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 139271) (lf 3244315) (lf 139271) (lf 139271)) (node (lf 12550791339) (lf 9150611975841031946284) (lf 12550791339) (lf 12550791339)) (node (lf 5302214667) (lf 1022407284762116108) (lf 5302214667) (lf 5302214667)) (node (lf 128108474179749) (lf 8117540248023215046670) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 12013756563) (lf 3342663) (lf 12013756563) (lf 12013756563)) (node (lf 12550840499) (lf 954862084565925940) (lf 12550840499) (lf 12550840499)) (node (lf 6107619411) (lf 1022438072027676698) (lf 6107619411) (lf 6107619411)) (node (lf 8389501005) (lf 8191201127926667378710) (lf 8389501005) (lf 8389501005))) (node (node (lf 14832328845) (lf 3416479) (lf 14832328845) (lf 14832328845)) (node (lf 94905178124557991190806554) (lf 927853680941187148) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8191327264458147414166) (lf 1022431477239513148) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121131109) (lf 8117504229121800667168) (lf 8121131109) (lf 8121131109))) (node (node (lf 8191210140077751713934) (lf 9150548917749667250206) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819243169) (lf 1026937270790029396) (lf 12819243169) (lf 12819243169)) (node (lf 8523604055) (lf 8191237151226128269324) (lf 8523604055) (lf 8523604055)) (node (lf 8389566557) (lf 8117450199120411656248) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 10403045515) (lf 3309861) (lf 10403045515) (lf 10403045515)) (node (lf 103915728511141) (lf 9150422825756193669166) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535388872717) (lf 1022401787338113038) (lf 44535388872717) (lf 44535388872717)) (node (lf 9076870068535266394278) (lf 6936714443421567451156) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 47830836387863) (lf 3408215) (lf 47830836387863) (lf 47830836387863)) (node (lf 33538661720085) (lf 9298194940028278063156) (lf 33538661720085) (lf 33538661720085)) (node (lf 51133264076869) (lf 1044959918857977888) (lf 51133264076869) (lf 51133264076869)) (node (lf 7449927759) (lf 7674638252865355120666) (lf 7449927759) (lf 7449927759))) (node (node (lf 990895282450497676) (lf 1144026463994478599) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 16980091067) (lf 981896876469731404) (lf 16980091067) (lf 16980091067)) (node (lf 136354006221012) (lf 1022435875822960708) (lf 136354006221012) (lf 136354006221012)) (node (lf 16443547861) (lf 7010591500505180471332) (lf 16443547861) (lf 16443547861))) (node (node (lf 55528357437477) (lf 1116979577060458526) (lf 55528357437477) (lf 55528357437477)) (node (lf 8338874188302428700867) (lf 8486529212276024311894) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 122610245099679) (lf 7305586271203111387150) (lf 122610245099679) (lf 122610245099679)) (node (lf 1148555360443547838) (lf 8191327249606954909756) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 81605370651179753903570950) (lf 3309873) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 26941189316623) (lf 9371909855430677545006) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232238784527) (lf 1022408384810631188) (lf 52232238784527) (lf 52232238784527)) (node (lf 893027) (lf 8117414150532183326740) (lf 893027) (lf 893027))) (node (node (lf 5972893717) (lf 3457381) (lf 5972893717) (lf 5972893717)) (node (lf 9002857885867424645268) (lf 9150512904345811009594) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 121510599237781) (lf 1022420480646676518) (lf 121510599237781) (lf 121510599237781)) (node (lf 7584161873) (lf 6125057710773940551712) (lf 7584161873) (lf 7584161873))) (node (node (lf 34636696870927) (lf 9371729702649489375262) (lf 34636696870927) (lf 34636696870927)) (node (lf 16980091053) (lf 9372081008709192351820) (lf 16980091053) (lf 16980091053)) (node (lf 9224371956933029675162) (lf 1044959922616074328) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17114783959) (lf 7969786164642314584102) (lf 17114783959) (lf 17114783959))) (node (node (lf 56628003282983) (lf 9297969755648862617644) (lf 56628003282983) (lf 56628003282983)) (node (lf 125908377247941) (lf 1117012562409291866) (lf 125908377247941) (lf 125908377247941)) (node (lf 778329) (lf 7674566188674247294990) (lf 778329) (lf 778329)) (node (lf 3416479) (lf 8191291225207982391364) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1597579) (lf 3178773) (lf 1597579) (lf 1597579)) (node (lf 7046897705) (lf 9371900847131911159852) (lf 7046897705) (lf 7046897705)) (node (lf 1712325) (lf 9372063008604333998182) (lf 1712325) (lf 1712325)) (node (lf 1876195) (lf 7674692289463813898254) (lf 1876195) (lf 1876195))) (node (node (lf 1204243) (lf 3359043) (lf 1204243) (lf 1204243)) (node (lf 8781505959783715618958) (lf 9371783757939645825076) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8781650092016033906830) (lf 1022439171270885398) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1859755) (lf 8191075027137100775446) (lf 1859755) (lf 1859755))) (node (node (lf 102815008776331) (lf 3359091) (lf 102815008776331) (lf 102815008776331)) (node (lf 1405189058262794264) (lf 9298185936127558189114) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 103367511432038939215151126) (lf 1022420481854636088) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007251) (lf 8191183119025716002848) (lf 2007251) (lf 2007251))) (node (node (lf 105014032031887) (lf 9150512888952648220702) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114325179) (lf 9372062995410194464846) (lf 17114325179) (lf 17114325179)) (node (lf 16980353243) (lf 7674638245168773726220) (lf 16980353243) (lf 16980353243)) (node (lf 9187586568371679461560) (lf 8191291214212866113584) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 335889) (lf 3473695) (lf 335889) (lf 335889)) (node (lf 1417261) (lf 9150620983040286703660) (lf 1417261) (lf 1417261)) (node (lf 13758980291) (lf 846753702403866636) (lf 13758980291) (lf 13758980291)) (node (lf 9003074083391570215076) (lf 5903633724897170210836) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 46732801122323) (lf 3457357) (lf 46732801122323) (lf 46732801122323)) (node (lf 1466531) (lf 963869283820683316) (lf 1466531) (lf 1466531)) (node (lf 6107586579) (lf 1022407286104293408) (lf 6107586579) (lf 6107586579)) (node (lf 15906676941) (lf 8191210135125922136086) (lf 15906676941) (lf 15906676941))) (node (node (lf 14832378005) (lf 3359103) (lf 14832378005) (lf 14832378005)) (node (lf 9224227824150620029082) (lf 8412670172889455689804) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9076798001593970114710) (lf 1022438074309378108) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389566549) (lf 8191327234213792120864) (lf 8389566549) (lf 8389566549))) (node (node (lf 1297054836638023696) (lf 981871587702292510) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 12416589985) (lf 1035944470044786772) (lf 12416589985) (lf 12416589985)) (node (lf 8523603999) (lf 8191327223218675843084) (lf 8523603999) (lf 8523603999)) (node (lf 1139548161054703836) (lf 8191345261806441168952) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 13624369291) (lf 3260711) (lf 13624369291) (lf 13624369291)) (node (lf 130304812916909) (lf 918829989012013102) (lf 130304812916909) (lf 130304812916909)) (node (lf 100344827939109294114947084) (lf 1022418280012775438) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129454243941) (lf 8117306064141126238228) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10256777027746147745798) (lf 3359067) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 101716973740181) (lf 9298276004821570879540) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762974726248130400632900) (lf 846766896543399972) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7449731119) (lf 8191201130125690634266) (lf 7449731119) (lf 7449731119))) (node (node (lf 18144022454287) (lf 136347495825415) (lf 18144022454287) (lf 18144022454287)) (node (lf 12685107373) (lf 8486529206778466173004) (lf 12685107373) (lf 12685107373)) (node (lf 52232909905947) (lf 1022435875957178438) (lf 52232909905947) (lf 52232909905947)) (node (lf 2023543) (lf 7010609514903689986084) (lf 2023543) (lf 2023543))) (node (node (lf 88255274378863047984037892) (lf 9372062969021915398174) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 55531042086981) (lf 1035945569556414550) (lf 55531042086981) (lf 55531042086981)) (node (lf 140202699579599) (lf 5903651735997144842254) (lf 140202699579599) (lf 140202699579599)) (node (lf 1040505) (lf 8560289152679581302844) (lf 1040505) (lf 1040505)))) (node (node (node (lf 113811198828687) (lf 3522869) (lf 113811198828687) (lf 113811198828687)) (node (lf 91277957943850287122169894) (lf 8486529190285791756334) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100949364644900102929432590) (lf 1022424877485293588) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 909387) (lf 8117504222524730900500) (lf 909387) (lf 909387))) (node (node (lf 1269787) (lf 3424615) (lf 1269787) (lf 1269787)) (node (lf 12416508055) (lf 8486457139288823463994) (lf 12416508055) (lf 12416508055)) (node (lf 9003002018649834406084) (lf 1022431475763118118) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 111225344864161882050265136) (lf 7010501426313609642016) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 52228882882575) (lf 9150395795362336374814) (lf 52228882882575) (lf 52228882882575)) (node (lf 69823216705567) (lf 8412679181188222074958) (lf 69823216705567) (lf 69823216705567)) (node (lf 1810525) (lf 6936615359831718608908) (lf 1810525) (lf 1810525)) (node (lf 2023639) (lf 7969849215037097885734) (lf 2023639) (lf 2023639))) (node (node (lf 10847144904496058220550) (lf 837764096207568940) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12027664488512300269574) (lf 9372063002007264231514) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 778273) (lf 6936714440123032567822) (lf 778273) (lf 778273)) (node (lf 3211529) (lf 8191345275000580702288) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 106501) (lf 3326229) (lf 106501) (lf 106501)) (node (lf 3959808043) (lf 9371909854331165917228) (lf 3959808043) (lf 3959808043)) (node (lf 1908945) (lf 1144052852273938544) (lf 1908945) (lf 1908945)) (node (lf 1876069) (lf 7969849201842958352398) (lf 1876069) (lf 1876069))) (node (node (lf 1812127763) (lf 3260741) (lf 1812127763) (lf 1812127763)) (node (lf 11215841098488869093392) (lf 9150503893848021368884) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 7583965263) (lf 1022408385213284378) (lf 7583965263) (lf 7583965263)) (node (lf 1941613) (lf 8191093041535610290198) (lf 1941613) (lf 1941613))) (node (node (lf 10805797013) (lf 3506547) (lf 10805797013) (lf 10805797013)) (node (lf 2039993) (lf 9371981919621785370682) (lf 2039993) (lf 2039993)) (node (lf 122610110881991) (lf 1022438074040942648) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023603) (lf 8191201133424225517600) (lf 2023603) (lf 2023603))) (node (node (lf 122606218043535) (lf 8043735266125826129950) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114325167) (lf 9150548947436481200212) (lf 17114325167) (lf 17114325167)) (node (lf 16980353229) (lf 7674674273965792755724) (lf 16980353229) (lf 16980353229)) (node (lf 1040507) (lf 8560280138883256778800) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1006739467) (lf 3211553) (lf 1006739467) (lf 1006739467)) (node (lf 59927477755949) (lf 9298276000423524368428) (lf 59927477755949) (lf 59927477755949)) (node (lf 14698537163) (lf 1022425976460066828) (lf 14698537163) (lf 14698537163)) (node (lf 65427989127239) (lf 6051252713483388846100) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 83418980840614172431630340) (lf 3440975) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1482805) (lf 9150566944242804670516) (lf 1482805) (lf 1482805)) (node (lf 14295916691) (lf 855771896774901792) (lf 14295916691) (lf 14295916691)) (node (lf 15906480301) (lf 6493974574551758274586) (lf 15906480301) (lf 15906480301))) (node (node (lf 12684796045) (lf 3473791) (lf 12684796045) (lf 12684796045)) (node (lf 1548349) (lf 9298113888429124780108) (lf 1548349) (lf 1548349)) (node (lf 8120901719) (lf 1044959920737026108) (lf 8120901719) (lf 8120901719)) (node (lf 7852433461) (lf 6789194542823244169252) (lf 7852433461) (lf 7852433461))) (node (node (lf 11208532131) (lf 8486529181489698734110) (lf 11208532131) (lf 11208532131)) (node (lf 104466222547104) (lf 1135023662652325972) (lf 104466222547104) (lf 104466222547104)) (node (lf 69825364451407) (lf 6936642382528994508814) (lf 69825364451407) (lf 69825364451407)) (node (lf 9335178535360133824700) (lf 8191237177614407335996) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 9887797105876965343236) (lf 3440941) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 6936768500368374268044) (lf 927837188266770478) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8117504253868195217548) (lf 1022424877082640398) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129454227497) (lf 7674638249566820237332) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 14429708439) (lf 3490139) (lf 14429708439) (lf 14429708439)) (node (lf 101716973625493) (lf 8486421110491804434490) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762974726248130400518164) (lf 1022425978070679588) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 17114718415) (lf 8191210137324945391642) (lf 17114718415) (lf 17114718415))) (node (node (lf 34636831121431) (lf 139646433361927) (lf 34636831121431) (lf 34636831121431)) (node (lf 1548469) (lf 1035940071998275660) (lf 1548469) (lf 1548469)) (node (lf 104576584825608357357895706) (lf 972891875365814352) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8523800679) (lf 8191201135623248773156) (lf 8523800679) (lf 8523800679))) (node (node (lf 125906229436579) (lf 8486285994806401679404) (lf 125906229436579) (lf 125906229436579)) (node (lf 97926681115943859833552900) (lf 1144031961552912470) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1144036915530088654) (lf 8117261024846317568014) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 1024113) (lf 7969930293024530235454) (lf 1024113) (lf 1024113)))) (node (node (node (lf 113261375897743) (lf 3277113) (lf 113261375897743) (lf 113261375897743)) (node (lf 97318524510375) (lf 1035923579323858990) (lf 97318524510375) (lf 97318524510375)) (node (lf 131406606508239) (lf 1022439171136667668) (lf 131406606508239) (lf 131406606508239)) (node (lf 614443) (lf 8191345242015231868948) (lf 614443) (lf 614443))) (node (node (lf 50031738707987) (lf 3309929) (lf 50031738707987) (lf 50031738707987)) (node (lf 16577257623) (lf 9371900854828492554298) (lf 16577257623) (lf 16577257623)) (node (lf 9003002017000365523092) (lf 1022418282294476848) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 958547) (lf 6494001599448057430048) (lf 958547) (lf 958547))) (node (node (lf 86441664369572614550765582) (lf 837756399626174494) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1564859) (lf 981897975981359182) (lf 1564859) (lf 1564859)) (node (lf 51133398294605) (lf 6936651388628737638412) (lf 51133398294605) (lf 51133398294605)) (node (lf 8121032761) (lf 7010609521500759752752) (lf 8121032761) (lf 8121032761))) (node (node (lf 15503515811) (lf 918828889500385324) (lf 15503515811) (lf 15503515811)) (node (lf 14430101703) (lf 9298194966416557129828) (lf 14430101703) (lf 14430101703)) (node (lf 761937) (lf 8191093037137563779086) (lf 761937) (lf 761937)) (lf 3326217))))))
set_option maxRecDepth 524288 in
private def p28431 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2df25a9cb530af215ec59f4b5396a616145d550d585420c5c43e886ca0d71cf448dc92512361c3a406c927101919163b1851320d61912401c92910052dde4018929104516fe2dd85bf16ed434e46284daa1a31e942ce900ca19f0cac41b8562a19b0c2c280c0a901c113e627c87170a01432685e85730d3a132426390c78456406e113801c92070424468c3572035223e3d386e1120520de447889511c120d641b84770c0a182c28c817f11a2249441a4837917e2304492891511a220dc28c860902fd42ae3d3876d0db21f3283ac7a920e9420e3d2874b0b3a1eda83dd0ab0f9941e649288d09213242454a907115b21a2c3438683070a1f3438f908293db1b2424e8681120a11ca461c8e7118524263438683121241c456c87710f952426568907b12122afc2d1907915ae1af44f6821d0d6a2b1c30786bb153e2b443d1869f0d0e43242ea85cd0ba225dc55c8aa70936109c340890b11ce230c7ff8475159a01ac8634909a0f22b5c35d8a9f0af62422865c895111d2426568907b20f22b5c35d8a9f0852168c35e89ed043a1ad4563860f15a21e8c34f90c90d02242448a88dd0abe156c07e84af12ee176c55c50c98d0e1b143658acd218f291c3b69054a18b0a9414a48f9922a23e2861d0451255430625785a50ab542fe3d180fd0b56157a854c34d022a42a245dc939117541fe308907ea17b1a543918572a1770fd432250b987c6007285bc7ab056a0dfc19e50b5886a1172859c7ab06fe0ad419b458d887212ec2c68572a0171eac803833b20160aec15e908ea0671eac3dd87bd0e3240ca416c927105942c642187fb8ff600ea803c7ab0d3608cc11a9006a15f210443ec92110f942661a69098920b241449788bc9103238c44050ad895e145a855c71f066942364848680925b1eac39382bb057a42342ba47ef8fde24b2854c7ab045e0e0419c50a788761a72852c3ef08b942660849098a1471afc032826491af24e446b50a18816400a84fc74b0b3a1eea84ec35b0f561aec2cf87bca04f1eac813509b8a76145a84cc7ab056a0e5419b44bf897a12fc00e45358eee037c185452f8a6a1c74297443d888210f400e46478c22191a84bc6190db6102c3b98652a12b1dbc3e5490387321f3246fc6190c3a080a3f9c7f312061a023f8c7f111bd424e0328266a12324bc46c508f888a4236221801c887710ec21b801ca087410c46c508ba10224f2844c61b0c3a007245bc915116d3bf635f8efca10f12b42bf855aa10b1ddc06f8304a1070d3419a5081924a23da80ad0150d0141fe1fa8646a0d723e448a88d28d1f1a4c347837f066909de3e2906b04ed41f634088dd122a242283dc7d915b141e63ef8ad0a0ef12ac28950758e96163c3db507391ae24e44584fa18dea1bbc7d050718fb22b42837c8d7127224aa434c91510d141b63cf821f06ea09f43e2906b90d2245449f50698142032a833c317007621fc3fdc90f0ff5419615c8729015a0c12324c6490512080a177c1bf03cd0b96172871905dd20fe40c8929107d418e260856e814b029c0528728a0c30abc19a505f8eee038282ec2ad0609400e3ba9002a0b706fc0f24f03844a089c1014efd8f5608a434e4eef9dde3c0c1028efc9ddf082c1088eeea0b3049c0968e429e671bc437a8f32909724a442548a5924e229282bc7a70eca4152443c887125e20ca442c79d110a22343f987f11256237c2ae855f0dfe19cc3d950558dc20e3c3e6505386e601ac0be50518f4a1ad43a487b8a09f0c7c1c383bca09b412c3d9892b0fe6221448b83270cfa1c3a825c66f0cea1c3c193891b124a2222824c8b90d021fc44855047895614ec289504592722212821c7ef127506be06f81ae88af126c2138456a00b40142ba501d8c1e1cf4356901ca0831eac1a783830f7240ce345833497db304c8198beca07f0abc176503d91ae12b41eb87f3118a135a819c7d50fae304460790178f4a1af41b787410f712fb66098a3517da1fcc80b8c110f4a1f5c607874106ce40ca814c6170c61409e19b83390e321a2c3df501f8eee1ca280bc7d518252fee3d484390ae52fb6609902706ce304c46b90170f4a240c80f89c920522fb40858bfb207a1efa5fdd03b16be1acc3d2879f0d121a2c35a857120162fec2e98b190c1e2e2c10e86d3084e1a0281ec7410fae303a81dc7a50d7610e43df87170ae540a63d28c1320522d7c35d87bca05316a43d288d70f3e15ec214855b095a2edc3a587baa02f1e7c2cb8bed0b52405a80fcc130f3e16dc80f8c0f20521f5460887a50e821eec81d87f311ae165c80b8beca0771e943a090338f721ad45fd86bb16be1a7c81987baa0730c841745033918a22c42bb859d0b2e2edc5f6873b095a0f5c21484550c0a135a80bc59d202e40ca81bc4190f2140d607e832ea06715dc2cb859f17da2d7c214855aa0631ea426085cb087e15b2817c7a90982172c21f8574a05b0784815c61707de18da814cc1306ce409e3ea8c10a04b24ec811c92f110d40861558326a03f1f5c609501d83a618a280dc2290671406607e821f0aba1c341975017895a2eda80ac92f1209404e3d084ad0b02156a808c7a101fa0caa49bc939126d403e06482e8a01b1d2c3df500b8ae61c9c19d50098b0a135a803c573200b131c264801ca007186436e82010ca540063b887d09fff16b421383f508e5) (ReplayFast.packedGroup 6 0x40a28b8c79f06ee0aac3e28919127545be3f8870ea2db0f5c846516b809e01e28b4c7412182459e2108794a2cb1d142a68794a2c708a419d51618a2641e446d486f90de1fda8afc22f066945768a8855ea2b7013c040515989720fbc2cd84f6a2af1fdc43782a0a2ab1964836c6ab20d942362bf908d11f9454e84888fca2a341bc3d9514f8d621eca804c3d70a7612ac39d9008a29b1d1c174514b81ae20843f651498e9e40a2852c6b72149451e027807aa28b0d9c3de51438af610a448551418af6432289fc38f0dc2400289ec2ab065d44ee1b387baa273189489bc4d7119623c288bc6b70e9e0fbc814492189362482888c8c111b9441e35d87b8a1e71b7c84a50f18d7616643db50d98b3e1aec3de50cf895e160c864c4290ab50b0616084daa1831d043c950bb895a424e216855aa11b135c843c8c711b541ee3fb886f054541b61eb8624a0b31aa43d9504d843e0cba825c6df0f9522fe45f90790a25123e10d890081a31a4424740cf819e03443f187ec91fb10a447e48358b6a20d281ac7a9219140863d190ce93db109c4f642778f3e09da80cc373203140163ce904c9fff087489b46458c22191249cc7a9200919c6338904a8c63185c318492f8ec642ea494c7a720f5249e36a906c924b1e8c81a49218d9e3ffa48fc71d222124763d49116922f1eac87949158f464082489c02921b1243e15a90f0921b1e7c883490b8f424302483c6bf212523f63d0908691d7048482c432b8f460caa312c60f0c4902ee01080ba83af008c0eb41d9804607620eac02303a90f7e01283de87b700941ed43d9804a0f621eec02507b9017600f805c80bf007c02f40d78052035a06ac02901a9034e01480d2817f008405f406d804e01b2037c02700dd01c6013807083eb00ac0fa41f7805607da0f9c02b03e507ee01581fa8183008406043e1804a0f820fcc02b03f102f601080bc87f300b41fc43fb805a0fea1fbc02d07ed0ff601683fc916724bc45948e7925e23aa423c939108d0f1e49c83c68ffb24e43fe48cd927223323f4c90f0fd1227e487889e90af243c42b484d921e2132403c90f100d22ae48788fc9027243c40948a9921e22aa3f3c9210fcd2276490889c90ab248442a48259242209244ac921115121de44a887690c72254431483b912a20ea46ac8e711a9232e47388ca9173239c45c483991ce20e2480c915211906f648a81bc91db24544894873924a21ca463c925118d228e49288ec9127224c45148ff91262402457c893115d238e47188fe9123238c448486f91c621ba42cc8e310b1213e471884e8fcb24a43f2489b9252226a3f1c9270fc5214649388508e1f247c3874897923a1c3a423c9170e1d1a064868680908b242c34047ff920e1a021e3c897078d06f642381bc8ffb21140de403b8ffe00ea3fbc7fd00751fd63fb803a8fdb1fd401d40118fda00423f4c7e900211fae3f580108fcf1f9c00847e58fca004288cc9430f8923662e1837701fa0ca4386879f065619fc38386790f8a24ec49788d90ac50c9e3d18326865f1e8c19743298f460ca2196c7a306591ece3ce87b28f8b1e7c3e2455f8f42157a2b1c7a10ac5156e3d0855a8abb1e842ae45618f421582313c60f0c4d18a63078628a13f186c88c48d18f562342481c7ab120542563d390948d1f0ad4347500d8f4a4032831c7a5213d41863d49062a0ab1eac830503b8f4e41523e7c7a70f9d1f363d387cc8f971e9c3e547d18f4e1f42800c7a7200115c63d485708adf1ea42b7433d8f560cf22bac7a90ae915b63d4856c8ae71ea42b945938b2640ea3ddc7a50f75071e30e81c6879f186c1e746538c32194a319c6170c6518d630b86348ca31864328464f8c32193a326c6190c990cd63d58334866f1eac19b43398f560ce219dc7ab067518de30b86368f7f1e943df47bd8f4a1ef23dcc7a50f711ede3d287b6a23f1e7488f458d8f52163285ec7a9217944de1a29134920b2414340513581fa221480847e38fc60042899c07900a2014c34e5131807602ec40c87f6a25f1a5c11a82330e52131626184c5003944b68968f190c0a3c6a896c60b0c123f12895c6970d2a01648444447879a111c00984caa25305440a591278096019a892c7150e361e42891c05300f509fe140827f0605448635681d30485447e3d0879f17f140de213849b08e918c63a190370c6144763b487450a921e523cdc4b909f91e663cc87110f35446e220807500b144662098419079d445e3a284bb0e51445677d8e49059a3c5a791cf231bda11b479250ef8ed643ba430c933053624544308242a22703b483351118e2e14743ca510f8e6a1aa4307879d11d221c4495862905a613543d9488f8eca223a886c875221724544305109885a404a810c21f2041441e25785bb0ab9230648a88c0a20b04f42325103863e0f02880c2d111df23bc48a8874a1ff23b4492885ea1fb3c943028f26a1f721a444550f99bd20b346de50f783a6336287ac20519f943ce141828b067943c618f837f060543be18f8389060543b618f8389078143ae8398454a1d30c7c3b5879291ef23dc49288bea1cf245447747f992421fe401d50e586be0ba2871c8ed124a24c2870c285040520864938820923324bc48c870e903324a440c50df93e20d0c4fc50dd8426419a86dc86f11c6205286cc09901a9435e2d285a70b52)) (q (ReplayFast.packedGroup 6 0x46e68dc8aaea43f0ad41bf8334a43b1b6c3b9840b0c99485e1a782b506fe0d2c19b915f024a485615383bea3ff1f5c54251df83a61cf431351b98e762b128aacbc116d2301c256873b22da0f5c29c85430c4a307432a87690f21413e0be904f22a9468633f832ea2ab46e40a985510aee178c8aa8b2301fa42fc2ae8429095a2d9c2cd8bbea2ab15dc8d087d5164a2f0407e9206a09f05f48dc87f1128224d447090cb209e475c8ef8c1ea09f15dc8ff91551646307c1bb88d9067e413c54386d5237a47c638387c4a2ab054c2a885e324260c7c3bb9217067e0d8c1af915523e2485429187b3060a19d435882a9148a27da90bc31f02a615442f18777077a48542a591e0a3ff15440a985e32426168418f8577027a04dc8a691ff1646307c56988d905560d048de8a3b23962a1a8ffc1530aa2178c909831f0eee47c48ff87950e861f545928ad5180e0d0c82c521586e20e1c3ea8b2515122b54904c343122947fe0a985510a96178a8a6c2ad229946e61bf82b52372307c3eb8c1b063e0d3419b91d1824a0ef28dcc37f056a0d3419b8125077a0c7c8eb51a1a426475a8aac777063e47ac3ca91f10e8648243d9434b8696468241dc74d0f71166632a862685470e141a791b723721ee211fc771207505f60be91f702a61dc43d38551071640ec85587cd0d061b0c34686df22aa47fc07e82a3047e12e42f042a38aee47442af8599085a2e4211fc8dd11c220ec865823f0e960a8c39451ffa1062c8a8aac77107161f3436f86c30d0642ac81d817d23ee15dc8ff88dd11c220ec865921722aa08fa902c31f0e821e528aad2190aee47fc47090cb11ba2304873855102a6178490a859f06ce41443dc872b22aa48148de515594ce295c5428a7f22aa29e290dc75b123548663a683610f710a8e07e871905521ee48de833f06ca0cb410e89e0847f230443487a112b625645438c1117220dcc10f8611085a01ac1519011120208fc13d5215863e1d0490a85230f29485e2bb877107161f3436f91ff11ba2304361903b16462934576806b206e167c5705215863e471e1828309056e080a807c31b055a1d4c1af900ea37b0dcc10f892482fb47dc0be877107161f3436f868d20761e9c2a8857702a6178425c9213242a1ca43a991bd01fa166c8e391d106e6087c46e88e11182432c49292058556481290ac1530aa21dc41c587cd0dbe1784909903b0aee0aa42cd91bd01fa471c8e88373043e23848658924a4270c7c88e520f8cea1eca437c22505290a8e1b982a282fb47dc0be42a3843e03f436b806b2382414c8e6818104fa024c10382a301ca21ba0bec7710aee0e2c3e686df23fe23843f890cb126a05f419f836306be47c43d986750d6227ac4fb82ab148b03f4196417d8aee1dc41c587cd0dbe47fc34990ab2076483c2bb91ff0fe224d447090cb0f5a15442d0921523e2485c18f91bd01fa05f43d98675065a40441558373148905f6909834306e605f4552521787760c0c1538203037e241a90ac31b077a0eec1818137054e0b940ed8202a3ff47fc07e8af921762bb2907c77107161f3436f90ab2076483a908c0fd15c1483e3f882ad23e20aa43d0855102a61784907921101fa2be458c8b21095a18443ad870ea42315dc3ee9210a42729341a18a44a4232c845428b8f06e605f2907c2b70e320c7c87487950776148c3248308a41b074c16851f7872e0ad43b891f70f99482e3a2831f0f29482635486b11459481e256855ca40b2a748e48aa4a4070f5c31451d3953a126c55251d1a3a6157c2eb91d0a3b30d4c8ec51b1819246c2900c42d0dae11e28ffc55d0abe12b42168b70a3fb10a485f51998db646628fdc751205119ee33d855aa3b71ce435891daa3f30dc43e751f78d260cf40988334a3eb1d943e751f3809200728d5c6e1235547c639c8737155d47be3b391e0a39f0e048e751ed854a0efa8f5c76923c11f4e3e98beea3d31d948f051e78d5e1eca8f2c53d0a2d478e3579150a3c31d1c1908794a3bf1f5c60d51dd8faa2fca8edc3470f6547661578336a3af1f743ea8c1c891f1b5c24751d58ea6032427e51d38abe157421484af168547462168429165d40b63a7902ca39f08bc8cb51cd80d61b5c13d51cb80ca1afc11282a504c91cb63968737177942c685881b6a15b14fc856417d885a05f42af88dd0c1623048e051c980d61b5c81b509b8956426a8e3c7dd150940e63a39038a38b1a6c13251c3895e12b45ce51c1885a01ac36b8474a37f221419451bd8fba2c820bec42d00d6157c0be883b11c146ee21a85e0a3731a0c3458928a36f1c4438c87cd0d260cd28daca850fba2a1a8d9c6e1045e24a28d8c75305d146be1f184f6a35b0abc174516386ae458a8d5c38f0fa146a621c9192a34f04548cf51a5843a0aac19651a3883213fa8d0c2290669467e21c85950ae546760288080a0ab08a482a519b846608d425f5199881612328cbc34920a946563b686d90f95464e35f806508c5464639f891aa31f1e44326853907e6144a8c6c7f10ab9462e25d84f6a313045480551878386078a8c2c11523070d3480551818d5614ec39d84ab0b0a45fe1eb84d708aa22dc46448d591aa1c3a8bec72f095e14f48b6517b8db21db420984210c9945e625c84f6a2ef02a482f517587b2224c01d51738d6a1d243db46318cd618c21f5c6b707d6) (ReplayFast.packedGroup 6 0x4222997c697265d345e18e930c98eb31d466a8d17059e31c2631c08518c54cbe9868266975b196c5d6532d859603b405d532b81c64ca604c80d2a63f195c5b04ac38c2e18645618ac70cb62b1287ad31f21ea33a2922c2cf24894c9e40d80bca64b012403c532381164c86020805ca6374c6c5664c75a64231d41648c6ca6430b2c1668cd8a63f08441058cd0a63b022c0498c40a4eb1fe43fa88051acb206493a4d6185be4c3267ec04900f933ae6758d13040e33f2675c215041633aa2f8d31d1ac217c46b2531d8c0e17d46b64bb98aaa325259ccbb10cae2ee259bcb3d1672196459b531b8cae2b4298cc83d1042034a98bd04510e14c563118cc2a627039406a5311913e209a68ec09120f51e063c0877d0efe34723c0cd210f0235ba980d3010c0e18046b453019ac617f46b052fda5fa4c02987c67f0ac14c3630b861d03cd4c2e2ae908709b544e635583d722714c169828cc2a613120493153078b4a12bc2ae53058c163532981c60b1acd4c066628605198d4bfe47187f6a5fb18243058d60a5f733a464082cd1a414be66b386f51a254bde1778292a5eb1cf431182d0a5e7356c6b6850d192d4bc605192ef80964222976c7150f6d4bae47090cb06514ba63a487bea5cf044c087801ca5cb1b7c2ee9000960316bc58052e38d061a2c14a52e18d7240a296fc1bf03c543c63a590f0a4af12bc92b52dd857608cc19a4a558946127c52a51ff8d6e0f9431b4f878eca47fa6d3cda71ebe08ec7c352db822a165480552d9823224b408c92d7067924b6393892ca5af1a6c1198235127118961eb8624a45310e42b651e38e8248a241dc3551075433e3b58304a00f433c2c191e2925f184449745658e4e15942b4900706794b563778472a5a71dbc3e752d18b9a1f42496c575088a24b2967c42708e54b361a7921ea0571d3c81552cb8ea207841aec35d05cd4b2610183029247248c31352c78bb2037c29752c5856a0cd2961c901112d4b063b4866b0f214afe87388dc8c4b189422a91f9917223c237dc7010dfa1bec37f884512021fc4445855b064e168c8fc52bd918211ca95dc21d064d4ae63ba8728a05b1afc81652b787c60f3a491c8e712454ad615980c305d14ace35b866b20514ac63b5831d20b94abe260919ea55b02ac05687878f161e1c39452ab84e607ca954c08502ae06da953c0ad01561ca2952c6dd05254a8e29280e088cf1a0c348846088bf119c344845ea5430aec119833aa53f02ec188929d9102207294dc64303e94a6635c8632a52f208442880d303e6054c94ac26b00f149be93787f488c71a2c34d8462a5270b7c06552918ea218da415c8af1055125605a82cd09a613f41758aac81a3034424a528f8db21f42405c3d91126202a946c6e107464002945c6830d22118a507d28b0a8614fc507528b942a14ec50e52898b3613ea882c6910d0604e48825287855a497a942c7710f9d4a0e3ba86dd0402193a184c74d0f7d0c06184871f06014a0607780990a1a035a93fc47d00f923e647c8896a4fb02bc394527b813202f293cc2ad0e5149de0e181e6a4eb02ec003805ca4e70be41788728a4e3026c05e526f903202f2936c1f710a22122417c03f105d203e401880e8fa702ec3e980d4a4d70ae400e52698e320c12417c06f24ce203a412c09f02060354412882ea4cf200c02f526580820174081882d1001498e024807aa4c31c9438d8306a4bf1dac181525d8092019a92dc20703ed496639d873d0e5e2ac292bc75d0a7e16942895255813e034a929c087010a3c2a928c0930112379a927c82501a5394e01080250046394a268c4d1017949369258ad90e7e2f12925c7310e662aca924c4c50a61491e10f827aa48b06ec0ea524384a20792920cc81059e33a20bec17d0ace48fe1a690b2a47b08a491e9228a03f1eac15a901ea47b1c6419d523b8956136a90bc6db03fe194a8fbc0bb0fa72064411417d82fa47dc5f99217069a2fc4859837f024a0ef418f87d2a4730de491bc6d50f8948d60b48deca4671d341aa82af0f721a2c19d523184221fea917c34f2165479e39b91e6a29f1cdc8a751b9856a0e5c8dc9204a4071aac9014807900e206a8d9c42908b10e661cc91b2a45b48ac5ce854317b548ae29f853b177948a635e83590f71489e3b591e0a44b08041855223843647328a6c31d22994886576849b15c148462f086df240b1dc48ffc3970f9946e6349833ca2ab087c808504f8d7a1ee23dac60508a9120e0e483d10c6d05f60be904f0b3a120a3acc6bd06cb0d943dc4483a42e15dc241859f0eb22be48fe8b3a8eb312b447e92110ab9120e0a985510bca178c90b87a50aee237447087f121ce432c4a0859f06ce41448aa922323721c5439587410f6a4884241922515f1120e07e8377055646f419791ff043219e437187c50d3a1d7c3ac84832006303a8dcd05111c2432c3dc869f0d7a46e457c8aaf14260d0446c51b991c2432c46d88c711ba439c8dc8777240a488491288d906821f5c51c52259642150c9135205a1d2481432a8539244946e639f91b8a44b12b426d9225244e23641a082cf0c4e28b2913c4ad15c245b45895225895a2a748b68ac4a44741443d2874d24321a1435e82ad0eee0c6c39482e70a4e416c183515597822da460384ad0e7645b4355854322aa1d0460e52218fae2b4213bc6d504ed))) (q (q (ReplayFast.packedGroup 6 0x4b945c754278dae240242bc1f310ae209aa11c581284550960f08b64a847170485d435786ae08a2a10c1bf0405507e07b8180a3ef47dc069540d81fa50329f4c61127d1507615b93dea83708c4116801ca83312749d15417816a136a231c06508c6428a387c4d711961c3aa0ac4c10e51504e36787f2a36715fc8d95411a5be0adc29a46518eea1942a07c67f06595006371843f0d39367e10083029b3b367c2268d9c829f016c05a814ea7fb4ef493e53e98ec6246a948c0a3019519f63d188db11c2246c865867d065d49f62bf9400a3cb1a2434d8266a0ab4fa408e4633a522106c3194ea98eba4792747d27d023936867d9844f1b4139262bf93fc9c6f1acc4804e1b9bd63a440bb8f1e9c27384c75781651b95384e0b0815d1c3537266e48f171d1e05dc6f44dc99c263aa40b28dc89b7b38dc72481771b790d461a89054a81b12b42e0842d0ac54b5e2e088fc925b4b5c496833aa817306ca04cc050cb23042a03c65d1829501619e86930d361f44a01c71d0ae94ff639d83d727fa500625684290ac14ffe42388e8a7fb4afc31453fb8d061a4422e515f83be00721c9c39322bd4fe6204801ca7ef1a442ba53f5a0fa15829f9c65718314a9610092a4a44b1dd49124c018cb630029f8c4ad0ac14fbe1e684ca86631c9c1988572a7db01ec14c53eba7c6106c0f18632a7d3005c26553e7a5ae24b419e53e580ee06aa9f1c1e30c6d0e5615a839506794f8605080e0a7bf08b40fe81c68c4f1aa439a8626a7bb4f5c973856f0ae24f6e26493d9888a00729ebc4c7088615b29eac43900ca1afc23253d3855e458a9e8d3d10e4e15b29e8c5710ada1c5c26382e703b64b9a902c21b224140d6902869320694f3e3b287cc845308a496253cda0061054941515d8852160c8ae53cb8d961b545e053c98f7a1eec34193c78e221f3295dc2ab06824aea9e2c2a514cd2eb632e8bac819f00a406742e38c220b8a959c74325651fde10587f6a53f03b494f512f8f5644ba4f6c6a513d940663d1901883c30da40f053b181064ec2134c20b04d14ae646f92b8960316a458052a981e24aa2846c4ad211945b639d916c86bb0c6c1ae534581da4d129a3c0e9268d49161029244a78703ac05e482f810620ba94dc20b253505f62d1817ca39316d48e4520b8ed6482a9dbc7df23ad0f1e30983c6837b18540de47fd8c2a1ff29d7c481276d4e9e1b693a6a65f1a14997533783324cda943c31d250d24be367892ea47b0d6491e52178eea485a929c08924a5494604a9250a3970d8c8e5491381c6244a487c76b121d4b961d092e4a51f1db49474e1382ba05847095035872e4b12159c2b3275d406e0328617087240d4232869d021e044c1f2901aa38317048e051ff86de1ef20f0c75103c2241c8ff822b044e007415980c305d94f062cb92e8a77f10e42ca8570a77b20dc1965043a0861f12965c2ad06364b2a9ddc7750ca513d604a87ec89d313a427a8728a773012493186e300f14ede0cf807ea3f7078c8fd81e4a76b082c31181bb03ad14be2ec852ea767120444ec199228d1346371849087b3026c07784d0800b009444e87f9000a0f629d8c453105d4cce0ab933280af015c02a869ca75f0ac400e53ad819605429d5c6af0852160c22a53a98dc20e8c3e653a78b3e0c229d2c111021a42229d1c42708a90d76156835ca7431c5c38e8794923f14bc3b4891f0a594e7e1b39062852f2034410806f000e034a148c2970d260a4213dc6cb04f54e763329282a7371eec3de87410e9a2422974c6b525d14b8e11282a525c609929c7c76b271d4e662b885730982179a9cbc2b506fe0d2a9cac2b506fe4e3a8afc2b522bd4e4e26085cd0ad94e4618d905ca71f0c7c182464587ea195c322538d87ea1964322538b8baa1f3a994c09926514d861e2846b26c149ee071927aa71314ac0705387915a21640fc527d816249f29c2c451270700fc9c14d938106364a815c6b7205509a61398268a707020c02f424d849a1a729c0c1bb03e54dfe3c4878d01494c260cf930884d3190c0fc425f84be1a2c134537d90560fea988c4d3078a4a0498883dca573006410182b925714dee2098536a6f3475c60d537783c64b840f35319a63206da9bac08f089e017a9b9c04100bd175e3b785d726954dc62c8936f897615ca9b6c0e7042e034c18b888110514dae4e787dd13a14ca60719328a6d31dc43e65367870e01e29b2c1830a014d8e01f808300dd4a9e95380e0a65302f440b882126514d8628883f6a6bf02840ce80e0a6bb138c2799272a6b712ec2b753598dbe4002170c02d0ff10b5617082d50e514d4e0ca93529acb200c6b2529da53a0302007c00f000e114c405805e91eb114c02f4647a54e4d0a171c91911ea191a16bc0cb05ae0b8c39453578db6193a9aac0eb24e14d4e2918500a6a309cc036526f804249ba9a7c3c50c860fe20cbc19722d54d3644d88a6a6971b7c3e850f38bae43ca5a9c3c907e12cd69a58b530b0e162459a534b8afa2d4a141c283051e1a729a4c1950a014d1e28680d4a68b026c16680ba8c5b18b417753438a4603823fbc02b0c861fdc42c81f6a683149c99fc0ad01c14cf61c585e30bce10fc2b9533b8406005403c5339840a06ec0ec53378912451a028c051050601f299ac0250ff54cce022806c86cb1af438a836491cf239c47a5331809e) (ReplayFast.packedGroup 6 0x1d0489d497d8b3e165c4be4adf8936109c8c0497d95be15dc4be8b1915ee2c243da8b1116070d9c82847b591fa237445b842907ae1aac3da916c8cc74bfc3314aeb91fa4afc901497d963e25f42da85b10b6e2baca8c8b02aa5710fc2e8856c963b0e2ca524b1996324e7c3ef8b1c9d1f015c74755298152549e027811caa47165c8a24b1faa461a0c58c87d90fc22c7c58d876507221f32a91d523163654963f08b18aa475474a90c7412989547e085858caa3b2c743ef8b18aa370e849425401863e1dac3ca43ff845a5002068c5d900ee03441ff92c681a3104c20e80d0aa3343cc58f406d807e01b29bfd37f01951fde0dd87f6aa2f0d6c831551586aa52ca8b7c7a1228612bc8b754cda3b60d1c0e994cd1261544e08a902ea35b0d4c06487532359544625785b92125543e1e880b509fd030641f80c0aa1b0264937549788522402a44c59d25d1519e3569496a5b31e84a33439b87364b62a00c7a92801094e3b08252a35316548d4533d870e5222901c73b24050cde1c18336a0db1cec83651df8d5a477a24ac30d09294b063a192c08323064499e550b86c60a941e1550983720ee2880c6ad23be074c88055078b3a0dbc806c6bd2019541635594eeaa031754a8055038eda40eaa80c39129f947b61b191eca9ff020471554fd8f9e400438886830f7153ee8b7890aa3ff1af48ff54f986c6290aa7bc36721b153d61a08a42a48f055c92354f38cb6196456254f1872242aa71bc6cf1c6d53be1eb94eea0371ea42ca901aa093109c82454ef89364e8aa76c58516dd4ef610e93bc920b109c48254eb88ee230c43554e9816a052aa73d0d915451f4e04c87d28ee7087c19345c58ee61712a72c689201951de2cb9476a9c716a45f851a1a04642448d054e18e9e4b82a6fc49f16cd4b3e24d92ce93fb15f42c489fca6b716449ad51a1a342158aa6ec7a9087e50042b9810f2111536e30786ab0f461b5410f8900a9b31e8c10e86a71201535e24d8fe0965b127c2518b2c9533128c54c54d587a213fa437c077071a0a94371886ea9a7432c4a1888d0fe212bc2dd87c50cee158a2e2c40b0a6d094e36985c50f89092612482530d391c3e30783d70e1d51ee08280db03510f96262843b07ca0072911c29d2445172603585c91c455146a3d9450a2a7454c46746338ea218caa68c21f2931533e30786ab1201500e2e8843f28065182a4cc3272187430c3d9501ba932406aa66c87305a151a62ca9468a5171a0c94550c58dc24312945d28b2997105c23254c98d161ee2a63c405079d483e1b3920ea98b0d9c3dc53c186ce4f02a08c76f2075483e2cb93c88cf724c4495891b11ae19ea3f7d0230fde483c19344f58fc613d29f1c7790fb6475a987d30f065d0ce61ad8109067138de3d1821d084e38da96cc5d525b118de3a4863728224f8aa61c6ad108953061b98914a97f1a8414e91df297b43fc89054638eee0e2ca3154358eea50d2a5dc29b061a0f02a5cc1d323be23be47782d2a62f0aac10e81d3065a4c5c16954b786ee4aea869c75d0e6212ac29e884721a540ce1bf9032a8e30d6ca3854b5871242121b6c1b907120efa184c36d0611421e26d90870ab552ce3a687baa9630cb4a57d04511d152b6156831b060552ae1d094578ee2515aa54c74d06da1eea118c2310531529e1a69034a84f10b4a1354a58ee2528e3e687cf0dbe1782a50d031024a40baa0fc69304c948a62ca9228a7f3507c8cf53d983fa0c0a1f2d3f907ca0f3a9ebd3d727b215b2a4fc113088a15d2a4ec1fd27d9526e152826524c621baa09c6112825526634990a2a92f19648ef4337869a0cdaa4ac35f06360ef2a49c39325ba080aa48c115247d14c69bd8530a91f0aac10f832ca72716549c9548da0d2051a9eac59527a9522e1b9806b1c3d522611282a52549521e3508900a90b4114522548382960544025811ca90341f4a06515586e64552802c58b200951fe3bb84c101be173c298547d83861ca23dec6bd06de1ef2935c2b724d551de085947686d71d3435e836b0f7151ee3489474a8f310fc2e98570a8ef173c83054718b2e1eec38b871928e151d626085cd0ae951ce9c9869128a151c608a859706761a6c2b947bd8b2e1ef2968c6e125a14d2e2e8934aa5a31dbc96841af873a06baa37c077052151b63f888fca8d71064296546980ca0532a33c611085a504a8ecc11523b151963b794638b9a1f3aa30c5d12095517e3b8945d87424e2aa2dc5a3232951662d1904aa8af176c3e75455821217829d3c6bb274d514e38a87b8a8a3173484a536987424da2a02c5d507360464a02544f8baa042c9df541b887216548cf90bd098e1324a0d869ca89b20dc903544b81ee50ba1acc43508c108a61ac8228a3ef026407191f6a89317749a55445945a196451a54418af25112824d0492745457e3b786e10bb65102319d15f0c650cde0848336a88f0e6c48154458b4e42eaa21c6e128830e8c3e8516d895a45b2a1fc3f50a253aa62558ea8a87b06fc131543b8c221b3c2168900a437184490d512f8eee44baa1cc58b0b022d52a1bc6950e5150d636d864ca8671cdc3ce943189564fa29efc7e31001142600a82b727be07f40e08691087e4fb2198c50912350aee117833d06720aec15e908f066150be2c09206a7e316049f8542d8e2e15caa15c7670c99505e29c9416a853)) (q (ReplayFast.packedGroup 6 0x1dc43a38361063652b4173905120b5530e30787a3043a530aa9cc60f0d56109c4224e0f82ae383a71cce3902ba36faa49c2b50e8e0c6c1a482e6a893383c0ae8ea6a82b168c9ac43e787ce13fa49bc8d7126e157c2ae86770e0a1f1283fc6cf20fd4f1e1a6839292070e0c48153918f52505296ac1c924051ffe36783f50c221ffc80a9081117a4b5449752858a8614ec5f14b9b8352013c0d64633888a18ca59cc653082a193a3a8c2ad16711d361c592848e8f1d1c2a894930a06512458e93c68e8f1d1c3a68b9b2a721c449e3946117361d443a3874d0fc22e423a9c38b27211d463a387dd29264f1c3a687530e8e1d4429e87e1095616b49c6838b2a6f42ac608538d8d9e4e32a24d5370e8e524c3ae8753278e1d343888391289254ec2d19391019a426c46790910fba1f845c8944117e154ee9e387110f9d54dea2f93c69167183c4594d1d8f463472a49d4932a6e54ec3a387dd0e8e1d343f08bdcaa772e6c9e387470e9a5194a9cc7e117e154de1c593c6a9274f1c1c593c7047e1d1c3f087dd0ea21d3438c87110f9a42ac4ac895b150e1b7ca49953717222c8c0d989d0aa6f2ce45ee47538e8e1f743a953f7a7ee1f42a9ac0fd148a1c342ae4d1d8b8203f42169393111623742b1c563237906ce2da81b28ea71d343a987470fc22efa482c60f0d56241481b41b386e603f421688330366222c46e95348ac71c342b141b3836601ac36b842d06e6087c3d1860f10d24e4c24791cd04fa1a841038d1c906703f421690531066424481195358ac61c3482653c78e8e1f749e355338fc2307aa98c31b07854f1e9e3874d2a62307a247c60f091d48ee355906d0b0a48eaa98c7e10e8d54b622e814508c1542634d845ca9df0e2c8554b9b8fba1d1a4cecb9b133e16ec4ce4b9b8b86171c5cd54db848e02341215481812a023c122427786ea09da247c6ad091d42be8578310a8471094a6d4277843e09da9fcc6c70daa299a9e3c7d70e8d4eae1c69508a47747e4a7752178a7648ea884c12f08b917162e09108829f03dc0a744858b8a102c8cc921701ba10f214cc69b090a0a62824c3d720914e4e10f9426a21344242c091508cfb19f42b148b387ae1aac2c288b2a32f12ac8cb52d18216467a8f8c4ad07ae15fc26e51978a76135a89dc655250543ae3cf86d3084e2404445893f23e20c9a459c49b2091198e214857f095a1aac1eb879f0c1e2bac47e916d11ba236c87388b71202231c836845908aa1b3426e8211011e03bc331474791661f5445987470e9a1f6460d4bc38d4215e41eb842911fa128c8754bad87125462459c8b317861d1c5d687df171d2eb6a98838b2a621b7c9e348b397862eb43a388b30fbe273a459c8b30e8e465c590913b2a61469e81d8a84a32f1f7c5e14fe78cae24ba459cbc30e8e1d4ca968bc30fbe54c43a388b31b3f08fc54248b39b3e1d1c5ed875117861aa43ce88b32a62183c38886d700d60dcc10f838b295a07b413e886521224054a11842527262fba6cfcbc30b0e16d423488b32a622eb43a387530a0614ec2a78d9f0fbe2a141b9838b1fce3fa42ca85e09b3f08fca984bc3916654c45d687510e8e1d343a987111786306c4ea919717ea0e2c9a58b950d9216d48d392d117c212ac29d8d9f0c8a30528d3c7470e9a1c5c4ea8a8b2756469c59353ab8e8e1d34388934b172a01ac38b85b506e6087c9c894ad019a07b413e886b10724fe28cbc7510d421d1c3a689d50ea62f0c30787110f424eac5ca86c9085a40ec5459197070a2c9c10f9480a32f1a8430786c9093e465a9d5c7110dbe4b5e1c587cc916754c45d687510e8e1d343a9871127562f0c60d89d516d61a841eb88b315161b84a998b95093a109ca9a8bf50afe4b5c8399418aa6b1f2c2e6918117c154cea99842928c22fd2a99cc1b21e654ca459c74d0e8e1d4c9d58bc30ea22dac1eb8bad13aa54c4395871111662e5482590f328c2168c5f08bf50a764232459cc1b17862dac1eb86a1239222f44598585283154ce5f084a323014eae9d587530e8e54b29d5c7df275654c45d68747139e2d945f7858b0ea21aa43a3871128c22e3ca7788b1207622eca2cd1c915094eae3a886a92a622eb43a382bf0e561c4425685810fbe273c4aa895716ca0f5ca2c88dd11b61fc487388b7118e24d4901906d275646cc26e84d70f66084404780ef048249d2a2cd42311fa51645c755318e8e1d34a97d3b7184154962c5906d21c61ecaa1fc5dd20952eb63a8860f0e8e1d343a98711175a30845e18c1b072251243508b950d92127c8cb938b17e9465e3d0842d2882169c46e88c1120211d410c8069232e2c9c10f821d1516431451f4bad8e8e1d4c5d695252a5a1d4c3a3871107225124a9784ad0fbe2e3c2d3944111b641e4a5590ab17b6303c9158763287d54be3ef8beeaa5b1f7c5de55258e8e4edaa75c3d720da1bbc9d54bad8e8e2eb49db5043854e0f025d6c71128b91d465d687470ea2410c3ef8c02a4471b2c0359223093e53aaa8ec43f0ae9367e18d83870e321c446cf551983725252a49c3490e220dfca4994aca5ff101429b513b870a0d248db50438fba2eb2604c5230a9d2eb63a887470e9a30243f08c0496730c6ca5a490d8b76410c4864b1f8d921b2c5314b1b975e2ef432c8bb696332eb459c4b098cb6195c604497daa3a25f4a928b1b15ef) (ReplayFast.packedGroup 6 0x16c42da8b0521e62bb2237c39702330464a32846f0b6a16b44d6446fa82a26542d88b788233168c0a9846f0b4604642d694571609046608c94050e3e1c9c9fb446f8f9e400438e86910dbe15d44ca811915d910be141913288571dac48e439ba6ba41a21aec45108de20ba0f8c5d9035107860f089b90b6e2fda0f0c5a90b56275a067c1e117de033c59081f116ca08be1a692da83df07845f780cf164207c45b28bfb201615941a781ee83e3033c59081e117de07c41174353822a0aee1a6892c845f033c59081e117de0d4c1ae822f1472033c59081e117de51c408a94d323b2306c60e8ad10b120e6c2e891db139e2e3c499817d11820aeca2c435d8892033c59081e117de0d74a388c1b0b124edc1cd85d1139e2e3c253817d29ad0d760678b2103c22fbc1a9c11527cd08be0678b2103c22fbc117811511a108be0678b2103c22fbc0f8d471019e2c840f7c35d1835033e117835303de2ef411781e117de165c067822f03e230743d181e117de40c48b991ff171e300c51c86d3043a22ca1c0c5852a0908be067937883e3033c60e822f03c22fbc2cb8bdb03de2ef4255922b019e30743b087a322e6300ca548ad1055607c41a9d4f716c907c639d85850e1d07be0f7939f183507be06793b682ff084c86a40cf9b3e1c34067888920f2222c460886906a6273c1b9821f03c22fbc4ab895517b61dc4a308b8f0dae01ac8e6827d02fe081c03586d70ec60fd40f884b2819f033c0bfd4ef181d033e1a989cf06e6087c0f08bef12aa1b443b89461171e16d4035838103de07c43868bdb02fe1d8c1fa88d3118211dc23c84a1085e10ac067883482ff0d4c4e781e117de1dc4a308b8f043e0dcc1c081ef03e205fc43591cd00d616d436886110f46255c4aa8bdb0ec60fd425988bd0a3213d45b28427202a1a7c3579075183514665de922b20ed13d61a989cf06e6087c0f08bef0b1a43c407b8c1b06560cfc3b644b38b6a11dc23c84a1085e10ac067851b0a3212cc2a084f482ff273c0f08bef0ee251845c7806b0b6a1b444aa883911861c345ed876307ea11dc23c84a1085e10ac067817f0c0e1462386c1e128c62fba1c0c9cf03c22fbc3b89461171e01ac368827d10ce420483f946317b50d4e0f0945f17dd08be3ea8c1a83c307841b381e1045e167c5b2859d177a15dc1a98c1d0b522212117c1e122e6300c3d881e106ce07841178b2129522b440e983410c3e08dc1c0874b177a198e2bc835783d63d72117c353183a16a40f0895712aa0d6c9748c03045e2a1410d835715a21cf41c0874b177a198c81643818f7607821abd51503c108be0f0835b29660784117835b25d2300c11b8ad103a60e040f0835b25d20d4c60e94d325ba0cd40f487191eca441c2bd8b6486a70d4c3868bbd03c21ebc2cf8b650af20d5c590835b110b41443da8c028f5f1c340f08357164240b45de81e106ae2c841ad92e9180615e41a987b48e1b07841ab951716410d5e0f0939f06a607843d08bbd0ee20d5c5b2842911fa23741b3838b234e41443e6821f18061b0ca674357a9ee07821a9c5a70b4a0d4a0f0c1e10b52169c2d291d686a72e3c8798bda83c3306c0f08ad10e1a28e49db835306860d5a1a9c35306af2c841c2835686a71ce42be82ab06a6273c07e91bf110a0dcc5228a850cea472c8ae8b6486a70aac39c857d0f4206e41c894ab23da42ac5ed8a85181e12bc9f4888911b60d4a386c1e115a2306c2be91db1256411446b93b71b3e0d4e1a989cf072252ac3d78bdb2002544436f8b8e874712bc9f44353a032529c59041e1983607845908353206a4eda0f0c1e11472306c3868371074630741bb9519139d0e8e60d81e114721c341d189cf06e6367a1d1cc1b03c228e43868371068a0874358857d074624ac46b87af251e303c96c9359171d1c361a2821d0d6215f47ff89cf276e0e8c49588d7208a0c9c38690932851078660d93b703c203dc9e98b2101fa273c1c895188f5f176c2ee8bdb2a222e3a0f0cc1b276e306c0f0837106a22c843b89519234e0dcc4e741e183c22c841a8835d870a4eda0f0c57d03c22d94214855f11ba439c807835d177907861b487af0afa472c0f08a851806183c8af855d0abe12bc21687d523af2f6c5c790f31839457e10f87a111ba23849c990cb171e0cac9db92e521e61db2816d09d16c90e8e1d187b28f5f1aa435787ae8f6347fc51c435d8e8e4b2c1ae92d518051ebea128c028edb1dc41a18ad10e8e0ab43a9831b27c20ba2396c53527d91bee9a683fa8a27055c71143a3a5ca2e3c1d186d70d9e2a14607876d27510e8e8168bef0df21ec49728b8f085a1ebc39686ff0df62a148af83a3251a2f6c85585a32a22303c46e88db07ea230483c85130c0a11ca37dc42d043e1dc437d502da8be475a396c73915a21cd4601872d0d621abc51c902d16c9534e9e38a8506f242644e751a1869a487a2ddc5bb095e534c8d0832f1276553633c87c4aa970aac39c9498aa931d842e387c4a0ff1d8c83f54378f5250dc2ba5547867e0d049cd55458ebe1f12aa1c71d0ad21f2aa43d0bd0f5215bc2b9843f088611142f3926b0ee21ca2319c1ff2775131e26384c90d1218ca8c8c38d23d9125e256919080eb110403a8496a1f7183ca435011843e473487d9010aa83018c232553f9266439c8ef553da156080aa9dc38b06d6)))) (q (q (q (ReplayFast.packedGroup 6 0x187429588271026345c684828718be05d40368071187a11b49218d4b19ba10541088d549a2f185c30c820d042a33746aa8d170cd914ae1798d4105ee323446f868d0d2e4a349958d09052a05e40b582151aa632a46aa93371a9610849408d4e84d300843468697104609a417b82f3251a48ac46f8c8d1a823424995829501c605e40b58d5319524ecc99b8d4d1a96025494087f51a9e085420642a1812a1bd4150426999ea1c6c34692d505ea350413490e486a3064c8b5426985ea35044298351007203ac0778cc31a9e104c0c693431a96004c134840d88423552134c2690c86317c94a81f886a30bd46a088530042185c30e91d7239a355493092ab0376337498681e505ba0d44693840d18be021c04192d8881b186430d847919520c944be86431a961224295840ca5574aac0fb81f318be190c135819f00fe12246a551cd85ea3504015885325b633740dd92ab03e6317c135819f00f2012461e91cd0fe94b6e30b861d083e35343fa808f012a4b6661e92431a11475e1058d55083e475a96accf50056008438d8725191a0c2c07183ab1a12081c1d68cc301221fd2965c50b0a22353c2098d4aa51b0bcc46f82f7050e35046468c5f02ea4caa930c02b04161fd2915c02b005233d417b8c8ca3af353421091d6a3b30c340f6871b0e4a0ebc18151d78c0a353a8e6c08f083e35328dfc7250e2a2344174930ca263026489851a785164c928b7c1391a4d255e34a868512ae49728b3cd61261a31dc15f915f81d602ea8abcd9f046e017287bc107211143966a987d10f871f0c1874c55810a024462a50df8cb2195c06750d58e361c54849d1670f2541d630e861b009e028c00e502d8d461aa4603501f81fa16ac2be91bea0330874a4c480d901a405641e81b6981f303c59594f515b5402e6438c990c86323a800c7df151d337e6a5862319bd234e4698cce98031cec6004885980e221456a4bdb8d2e1c945ed4fffa3be52bc95d4d9f8c2e18740f24cd1987a11446a64c1d997208e465e4c1b827a4bf2607d0df068e0d1454b4c039872349c2278d2e98031aa4a924bef985a32e411d8cb697b74e9419d4bbd8fba2b625c7c20f0426334a27ec3d109f92c86668862319e9275e2c385891681273e5dd86591789255638d87250c32187418290e124c1234e98a8cb6906b1d8c8b743658af62fe2187c715061e0d9432a89d68f634fcc606436591a6185c30e87b1057e20d4690895506ca07a467482c906ce34fa4aac8d3106a34843d882bf16421c6c392861712aa0c0c1778ce9171e0b241b18d3e92ab2c8430b8c0d0f620c3c1c3837f151e2cac4aa833f0e1a53e24aacb2111a620d469087b1057e1c6c39286170c3a186c69f82cb05920d046408ce914860bbc997830700c2255241ac8d310691ec6469871b0c2e186438a87b1139e0d9c4e78b2106be2b6a4e7c715139e2d96342945291a72c8434287150636234ca628ada91a70c3c18f88d30c32185c336831b16422d941b1930d19d2185c1b38b8e96cb186430b831f0cda0c3c469831b261a33a459086970d0a1c5490f8d3f24822d943dc8b8f981a074c5214b659a7e1a5c342836504c2099c59583ab25e235241928cb496431f7c1874aed859a4a7a568c7250e2a4392542c57d0b122d5251cc6950d0a55024ebd0e911a5273e87484a0923b187430d891c93730aac1a182d092af04ec22e495581420072469c61911a5247697390bc91a7234c32e8657182d234e30b86191802302a468c6170c3a093c0f248c3811a49ba442c1d314791e06155873d043a074c890910d05a11db667286231aa10c3e30b8c070c32304c34b86850c3a0c3c3c0921f164a22141e1831b1186079c3b6488590d61e0438d86850e2a234444283ab0f721e4c25048d18d2e1e0490f8b250c2e301c30c8c130e4a187438a82a503ca28f446182e715aa0d0487b48858d2e1e0490f8b250c2e301c30c8c130e361c9430e8885147a4b24461c30d063e0c6c0678ad50e5e19641a082ab2201221643586970f02487c5928617180e1864609871b0e4a0d9460f88df060652b418f8ad5019e0d0c32c8d3e90d7186430b886a8f03186430b878110d719b418f88348f03185c603861918261e0418f831b019e4c3456a865919d2074c1b18a3c8f030c3c30b8c070c32304c38d87150f0210743c980cf0cb21ebe9818cce8f031c6c38a87970f02033a23cc0a926610c3e30b8c070c32304c38d87250e2a06c43d7847907520c0c41a8793019e19643c08d21076a18646098617180e1964689821312ba257c20e88df1ace09ac04a9157061e0d7c56a48358e36185c30c87150f63459c336447983621ebc38d871508f2033c8b381b10f5e11e4067871b0e2a1e4a23cc6850e2a1ee423c47af8c2e301c30c8c130d2e1a1418f831b0cda033c9868ad50cb233a466781d307660edc3b6c26114791c3e16582cd1eb91c3610d94be8a37146c30586091fe515962b280cf0fbe2c2460a45658fba1f84a04451b9e6a1814797451997822f1432e8bb489eb022c259c0eb036d07be0f784a1aa5e11e69f1953283df1f5c3ec81ee872b1f640674117846a045c1ca447789721d2c80f40bf817e00340ec43538b5e16a45e441198232168c1a9411982322c9423b87d5164511de08c8b250b5e16dc582947712fd11be3eb80ce823304641c8846f12fe) (ReplayFast.packedGroup 6 0x31dc0a181411a4e30f40039323249e2012137c153000631dc2a8810b195242f404f8143026e05046938cc3187a022c003926484b7000c63b815502ba32a483a8c5e83ab028484441978d0a4bb2006cd53001a35440018c770d0a1c540ea81970f7d075634a8685001a096c2328c3d1aa635440ea8ca90aaa1c8c2b6800318ee185c30e8b35019209bc0f48cdd0bd6330c09a8d27048227f4513426f801a000c63b80c91aa2096c6a9932f032f04d40cb425b9aa600346a8800318ee04cc0cb41d5800631dc0068d511aa6047c0cbc5eb198500366a9800318ee04dc2fb8cc2800f08dc1208d9f19b9000e00180071a3202d4109820f1a1246fc66e4003800635340038d1901da0034646809903aa30f412d80bb032e02544aa8d0884b7001c68c86170c3a0afc16682cb19ba349c12d81e883ab00346468099000635340038d1901da023c0cb826f0175065e01480071a3203b401087fb103500360018d4d000e34640768021032e206c170852b18be009c3fa880310961bcc66e82cd268a02ec6548097001a07549778c3d270609046688d651a4d1bce0018d4d05c200840038d1901da14ac62f80270fea200c0cb881b016a1c9430e861b0e2a4c3415f82e90176025c04d801d1952012c61e90e5270514ae0cb881b000e3464076852b19ba11e4654809b01760afc986452b832e206c0038d19268a11e465442e1800e346404a8089011e024c6848c5f187a330c8ec8049031233d41438078832f000c6a6884d032e0254044852b1a12317c67a8269850e237a0cbc0031a9a001c68c80ed00421c6c38a87fb005a00ac0138d4b19ea317c209841511be353c6aa8797050e1e0c68486f3019d000e0018ca90136001c68c8269057e065c94f4269800632a404d80071a3203b413480bb103a22040cb831085430104046805c84d3001c1348d188007001c68c800319860a8416581231a4d0a860018cc3000e02d434a87230e4a1a1430e861b0e2a0a8461e886d19ba0bac1708d27265e090409292e71aa213fc23289e913ce15fc4f2486d8006330c1508007016a1a5c30b86850c3a46fc43681e902460992436c0070e4a02d438a82e905c3000c8ab42a1800604846614003800e346407680b50006024404580851a1230f462f91bf025a4ecc23c8c751aa6323496581610fa5000e0038d19032e000c137c2bf04d30b348af4197842e45ba001c0071a3203b40108311253e21fc00187fa80db03b410782cd0621001e1348803103201b413782a11a12345c66180eb032e001c42082e122dd001e04881b710da35040038c3d025e204a436c16702c6354c9d98c5e9027180c6a842e18542342410a8d1719860244075922b00421fe20cbc2a11a12345c66180eb00da008443680910c12353c20f84131aaa352c10a82e0800f0244409805d000e00fc8b38c5f19ba065c106826b053d345e1508d0904de01b41348803016a1a5439186850e2a048c09081251a4e30f42328d5109fe1efc11e808d00ba00fc62f93b30ada2cd2150c26f04d2206430b861d054230f40259243025a337469382cf02424a02150cd1704d2200c1508c5f007e017411b8d9f19ba09048e642a1854209bc1348819009e0edc940ccc301d602ec04b90889a2f022c68b51578246330a4abc28b032d0a8615f930d19ba0b3c8e6426f84de09a4654809b00da20648ab426f84de330c15f930d19ba0b3c1d98d2684df32a41378c3d04d2200c07593232502204c1508d2684df32a404d922b00da09a440c8957198603ac05d82bf261a3374137821122df107c6aa495792ae45bc940c09b04d2206405d82bf059e457e9868cdc92af255c03651578176255e077841d1a9d09be654809b04d2206466180eb01760afc9868cdd059e349c13782a187623422137ccc301d632a401080910ff220441508c5f266609bc1388cf505e63502150c021198603ac0488ca900da02d439187250c3a186c024801d01664c246a9815b216101b698282a11a1201b467a868d0d2e0eb46a0829304da34246a6871b0d1a1a1438a83b30f9a1ee437a8a890faa2a1a409c6170c3a08dc11d81e519b90a86134884b00da33d429588030542317c4ab8c3d007e455c661805d046e367c4098cdca2af0a8462f8957187a00fc134884b00da33d4295802b1a9a200c01080eb22ae33749c182050ff220448af8163075635028afc49b00dd255e1d8861d0c2e490c66e806d19ea09a442588191a4e0b3c922823712ae012c654809b017603ac68bc3b71985255e34a868500ce1174097813b1952330c04d915e854309a4425806d19ea14ac40c8d1719ba0a8466180eb12ae0124844809723ae349c930c2cf0175475e34a868504aa051422e925c92af01b467a8269109614ac68b8cdd187a255c8e6c3b11a4d43966688d658262354268bc2691006185c30e930d03ca490c15f8237187a359499080e3195211e464642a184d2212c0368cf519ba0a8461e88139026349c4abc2412489204e61e8269109601b467a852b1006048c09e8ca91aa233449b942a18272255c1508d268a57353430b861d012a022404780931a12317c61e8cc30272490c4ab8d2719ba0a8611b924480db353446f806d012a0224684828718bd01b603682f7191a038c46f826b245600843fc87fb10da209c94682a11a1101b646f826b05e6350417b8c8d0c2e)) (q (ReplayFast.packedGroup 6 0x185c26a80bd102e206c452889f01762e8c5d9858307c102ee00183d119be4d3c590407d993233a45618c811a7e35740b08511059e1f4a02cc0492112041403d4009809242244368269083e187430b9243005e1c6c392805901a601ec03e826b0516245c23e841101764c24004944319ce1f0c66d40bb812e000c34a87230e4a186464180b3190a321c647900b028206ec1e2929b12fa15cc1fb88528013000c23e86230092034c03e886d00f64224134871b0e461c9430b86190e2a075498480db286e510c208830f001231fc63785bf18f10026024807b0e3601f4a21830f0e4a1c5439194370006188c13581532112025c13486170c32002416780bb1a7633bc69585bf8b7e190c5f340bb8006188c0249089012e09a401a814504aa019c22480bb1142224c42c881f017a135467c8d5903764a6a05dc00307c20f6c26a83c51ab1002601a80370c2e02ec40b881b105a213499c81d9193e33ec00485bf020511f6436804901a601f4145807b00b2107c38d8c991a924c24a2187c31ae9034e02c80492112025c436841f0c3a185c921871b0d1a11a4240847d01a6209c64c88570fa21f0c6a448278c3a21b430b9243083e0124844809700b211a4240847d01a620a40ad8826905309a4001871b0d1a1a5c3928619193e32746418cab269e06ec42b8643115a1f4419e8ca512fa216418783752535209e30e886d0c2e490c20f80492112025c02c8469090211f406987250e2a1c6c391943704d200dc00183d10d1a20a442b87d1104e0c3c03c826b11522c8466f934f0c864e1a454c6170b5226d242bc19d051601e2414c0030e461c9430b86190166321480581410c462ee45f348278092422424081b101b206a21fbc003004a185c30c81bb0c461f940808be681a71c9438a871b0e4650dc4368269005e000c01286970c2e186467d8ce71962325c6ad8d750376034c1e286230c864d3c4df8be7114e06743f2833d02022c42069c15302b201e41458d4480b301640a9815502c2498c2408cb080b321b402490890e461c9406680b30c3a185c92180970282215c414807d08d2120423e8097006a034c41388a900b217ac6ad4059819a000c1e283f7083a01624cec3c507ed20a630e886d0c2e490c02490890e461c9406680b304d200dc13589f31052267442c8c9f270232724f9c097006a034a4cec86d051609ac09f82690c3a185c92180371052224442c89f3133a336c9c08cf293e733bc9c08cd8933b0c941bd485790da09a401a803719ca33e465781bb02aa0b8403e826b10ae034a170c0cd006a000c234848108fa0b846ac80d5078a209c45483f690db024404987230e4a31544368d0b0092422457480cd133a343c09781410165267604880931a16000c4ce84cf083a34324cec86d18aa15dc024908900060f443918715133a031427f499d812221b462a80931a1615dc57480cd0092422434687230d2e1c944ce85eb1a224ecc0d18481194202cc19e8d0700fa0a4c34b86170d0a04fc0618d0305de0c94669826115222bd40e989f2933b012438d872324c601e448e848108fa46ac6888537133a0c3a574cc89261217dc6884ac3996a31a49d98d7493d3022c9aa880726e5279e30b861d19d6490c87a49e5813649ba4aac73d297121b6048808b1865203e0498c62881b1864561886d21be197456540038006203c20b840c91bf33242fd8cc690471bbc97c480f80061064001841b101e208a436c61926362b0a411c6850e2a21b409e87b9224a045c411486d8d0a1c543db9125022e359c2ff8d72904b06249f048239ace18146b748138e361a341d787cc901f105c00147fb86d20792379c10521ed15965c38a07068a2ba22aac4190f2d14ae071950c8a17216440a440d88324bf2184c3450f650b866b88d590a223252031c375061d016697980590a0e142c64740599aae1444649400d81524bba003c80f00b9000e0018c77001a353c00381370c12330a003c00318ee001c050800d0e461c546a884f7123a0162003cc8d001a353c0038d51000631dc03187150e4613dc12d840c84df27f4501425b8d2a1a1438a826e80b31a1484480cb14720c2459a400d85c21a1402c800d0a463234003871504b61efc0318d510d2a2cd420e845c84b7001c6a880590a06000c63b8135025204fc6618ca9187a039412d808b013e01040698825104615ec93342e180b200342918c8d000e152438a84211aaa1a143db81178c2e18642b2405985c2000c63b805927c232340038d511a9e045c85e811f081b17f466142e1800631dc02c93e1191a001c6a885ff083a353208bc00318ee01649f08c8d000e354434a87230d0a1c5427b8117198609be099813508ca1efc59a4117800631dc02c93e1191a001c2958d4e800f000c63b812b000d018e0018c770c3a186c48e92e7000f04dc6548cc304b6001a02cc00d000631dc34a87230d2e185c34286190c3a1c5413780a1031a4d240d0819f2112330c65481171a82317c02c8063028204fc0308d510ae6349c3df8325166a25f406484f703d2104c66e8d4b05c20bdc68c80f12552083c16490ae85c333d4321840c84df3234170826f195114ae2fe8d5085c3000c63b80a321ed09be137800d000631dc34a86850e2a03dc1708137026604d40c78d5108ca1efc59a80c522550b8666181531026001e072809f0006) (ReplayFast.packedGroup 6 0x1d04067435b8e820d6a614c44f1b010d6e1ad87be984f12e42a486fe984b1a0c3448490979f058c0ba8e948a671c4438b85329773180c2ff8f30976723f495f906c970f450c88889209643122c243869c85d71d1c1754b11a68249ca57ac07f091644ca29ad26b0a692ba683290a6854308f41504ac3841a09b49c04a91804a024c07887f493e71dac3cb452d8eee14b429980df0bc927961fa9256903b23dc23946ff8e8a13ea28cc08b26e5003e5da81d30e7a1ab44a982ab043a0d0400791df01a652e488088e911e603b4109904510c60cb4a6d89e4801f1bfc1a0821d05562ed40e9873d0d5a254c5e3851913e6476c54889b905a6207410b80ed065a222c873910b203a536c007824695231ab41a0821d03a621d488582430de22f0240ecbc706820aac0e9873d13720b4c10b80ed013602f440e88810ef20c5a4f9c341043a0aac0e9873d0d5a24cc498892b221621cc822824329b626e4169832d042603b44f246ff8a3219543a090e889bf008c918435586aa40fa26cc4df0dfe13624dfc25f04ca07040f349b5860a438418349ab8e6e16048a893f092e70094227917492e31a0c3498266922f38347c782731ee1244e03583731c49234639c834329a122a614e9204913f1f7c436c7dd019d215e36f884c801f003c937484d8ee24b5a418c73d241920a61c090732881209e216907d2881203e1eb858b101d206e3a383210f25203e8ed90e320391f4e3f894c28f871dac941900304021e3c183925f073a4a8a295c0290a551896014914a8be34bd480e45bf8c1e41aa288c23d1e91125615580fd277a42fa23ed0bf0cfe54d223cc6af22b90fde0b881691d2d0f866f9816d1b8d0cf677982cf1e210cee39384fe866b1c4438e84fe85c33b0c91a8e9284d34bac2ae41d787ea41da0dac6b12031067630787f310ba448206dc73b2271034e8ef8341297901f6155873f0b161abc03e40bb8eee1d1c156939081670f5c80e407d8686430c194406382aa039498c4059a0d2138c2798728805f1aac312400d8c3a186c8f940098006022c042886d00124c74612841f04d231246188411187e0f14321800d185200bc615809f02aa01641fd882b262501662088c3f0a1a1074621402f8006104461f83c520ea4ecc6138c4702c214449be8912801b022c0048085184a11e4004808b10da0214612826918624c7420f8c49082230fc321871b0e461a5c3928619185600340178c39067625f41928c3b05164d7c9d78037883a14b2017c00d03aa0024045886d010a30941348c31263a107c6248411187e190c00188d1185e188c1d38c2b0e361a3434b87250c2e186461d833d02b225f44df819f00e61f440318a76801b022c0048c2b10da0214612826918624c7420f8c49082230fc32180030c2e186400688d1185e188c0178857211230ec0ac80d9137d00be004808b10da02146128269186230bc0dd8003263a107c6248623184e026c2088c3f0c860f1401780250c2e186401e80371876056400887e9137e22bc418819f269e0fec08185b9188d00de001841f189230bc3118c270e4a185c38a828b033a4ebc17a8c47186a0bac0ad82cd12e500360d88146801321b4049800307a21a5c39286170c3a1c549218009101e475c670804904d234bc67b800d0c46359c01b807d195a0cec02c81d510ae0bb463d8d43059e0c940ac8971033e10842f8407d8c3a185c9218ce100060f4434a868525e231ec92282372212019a02cc093001221b4001861d0c2e490c670800d0c46359c407804921121c8c39280b302821084980403781260024001861d10da185c9218ce1101e09a467b81bb0092422404b83d123ae00d401b8849109a206c02c92971921016605d8d2e801b024c30e886d0c2e490c0048ce1101e09a467b81bb0092422404b800307a2475c69780350d2e1c94006833500b22124426881b00fa324405dc1d524c231ea03ec035006e4a5a02cc1bb006e185c38a933903ae08dc1a3834100ce441c58b400d90da0eac004809310da203c1348cf700060f448eb8d2f0c3a185c9218ce1006a00dc68d82c92672212c43d831080131874436861724860214001871b0c321c5420f800918d23144311841118c2016420e8c650176438462e80d3001a0bdc627879718ae01f40ac8783170a270c1fa80df17a5034e62e8c6518c206c4001871b0e46185c62685330a1a4c440af8c4b13564bc40d240bb810a002420e8c6508223184001886d083e31a430e861724863144311871b0c321c54629864301761e445fe40bb883e1df4634407d98ca31a438d86170c321c543cb8c570f062ff202cc41d00121874436861724860214628841100b200342348c610006107c63486230d2e1c9430c807d05ee0ec46298c5b06764d3c32188a712fa212c99c8341276901f6042800918ca000c436841f18d2187430b924318a2188c1e887230e4a1c5462b84950bfa312c0a08c6680b30214630800310da107c634862303621c6c39186170c321874626841d18ca14cc2868bcf0c8606d462989ab21c21bcc0d2400988221a144368009025a1c5409787bf00060f44978872309fe1a549d9856d001a03dc0249089012e09a420f861d0c2e490c04280350e36186429b805908d201f406980bb18d631fc6368c6f18f2188c3218511179d034e64a8d7102c20b8205dc0350006))) (q (q (ReplayFast.packedGroup 6 0x202a31bc6170e861ca2319c19d0b52463229bc19d0b5251b2247cacb091e1f84566448f8d062b2c3ef9521159d123615682e6880b148c1f2c18d27c109a61ba9236833b16a43e08941035a1f5c3ec87d517da033c0ce87c50daa12341188a86833b16a44a087d70fb21f5406781ad0f822fb40ce888d11e21c1c3b0826907ca2bdc36d861917ba2a1c202831f243a425c01b84930caa1764602906d13a22d9c8de843516463bf451d905b23be524c56943e584d216a44a087610e0e1f5c3ec87d5019e06b43e08bed111a1e7c2468a871722101418f842d288223742498c05091e28ec9cb8b230ee646f419f83e489271d9c33287430f2512363ec819d0fae2bdc06742698b5225043ec81ad0f822fb43eb80cf046319a4941419d846212143a0819d0fb209a41b394c9273e4b3457c4269890a16a44a081ad0fb21f041188bed0ece405c3a0819d111a0d9c3dc90510d7612349cf8b3b14262ebc214821d0682530c55793f90642478462682691342249415487c2891b1f64118848506ce067444688d9273e0e744d044858fae0e52118c7d70fb2033c0ce87d9046210163ea8bbf24262f72118c2310ece06742bb85a912821f644788761095e1f1433b86c30daa1f5448588db20f22efc3a28405150e1954332933d04020e1c6028a3b295a477c56944058ece463a195c1b9065509a61c681b9077906762d48941033a09a43ea87d9080a06b43e08bed0fae033c3b38409863e45a2202c7d70fb2033c07b90b3164603f41f2c9d1073b06e418f832b87120ef2134c32f0faa0c8c1b387d9111a0cac1af836315a64aec51d419d833a09a4197c34d06ce0cae3ea82998fb22c8a134c19d0faa1f641348b2304d2067414c4269865608c426682690fb230ac34592cc84d315dc2a885a104d21f543eb8a8b121a2f8415a837f243e42cc89792dd046a04341f28754865706741c987d90faa2c8c14cd0510fb216a46158b130d761ed45704269863e0dfc8e890b2846325042d481ad0f821f645f641ad8d9a55120cec5a90aee24dc46284ad128222343e0819d067e06b433c86c70d9a0cbc38082a905561f545f687d7095a15dc13480cf04622b4a134c7d7095a16a48288c2b019e1aec1188ac50f6a2a72118d1ef282e40e20d6c577095a16a44a0888d033a0cfc3e087c50faa1c1c3af87d9065e413410e8bed035a41443ec85a918561af435d8a2d0f6a27fa0d6ca87267a28ea0cec26906561c1caa64077881e2d4ca3540758b4601d48ca85a300ea1dc42d385ab2096546c4c940758b4e16ac2d485a50b4601d45ec89cd171a01dc18f8c170fc22fb203bc38901be1ddca5a87270a6e101493581b9173501d603b80750b52169c2d190d70b56266c5c9826b033a2ccc3a8838901be1f7c5cc81b928f606b467e90f10b3e0d9c9d6419d84d62c7c3a88aa921322bcc10f87a1089215ec21484a30d4a129c14c8a0d053a0d040ce8b8904621d44554909915e628341a0842907121e8431b83d108aa22c43f983671a590a6611890170fc22e5a118c7df173101d603b85a90b4a168c01b8bdf00ea287c3ef87e117ca405c5f140758b461dd42d585a50b5200dc4d9807507120a743ef87e117ca2f8c18f90c10caa192c33294ad121e2f5455d80d3160d041e5cd926a8163041c88d4075a86a1b6c03a8435053101d6135803700ea50d436d93bb0c6602c45d0823105321a6495c843c8533107c24642318e8a1d2c25040b1806e2d242bd94350caa12b43338669053101d62a880370db601d431984bf046231bc06c80b1071206e40d44299a50a036c5ea4231883e50d201bd097243a07fc01b84c50882107c8cc403788161dd401b848480ef169c2d585a90b4a168c491877504621b6c03b8a6f12de425c20580df03fe01d4262853680ef1b6c9419003040242844d9839d00ee0a6420f84928463169c2d585a921ae266c531839d01be400c10086dd244a102493580730461248e5418bd9139a03445c647858e5e248c3c241f398a6142c0f94c898f42525a2dcc6a90b7231da643c0a5019523be477901c990b008c012873d0c51320e8fc901c917f0b4c88682468b73438c01180250e6a18a2239c76307ea1b3c2dc842d095e22fc239490d8daa243263fc71f0f2931ee11e82391b1d31e639194d5000531de39a905884a741fc845825298df4fbc26583cb091931b637086d9040531ae11f953c98d3094418d92de98cb16d491144978f42125a031c09f00c5234615588d098c70d0caa545bb8ec216ea630c373202120ce1b988328b8b1cdc2e2490d8ec2243262fc7a1272526e639c94cc8f6b15e43da49558d5a2552069c21d01a51e061a0878090471ce44dc44998932208a184c6b106112ce63488b3898bb1cec8f842998dc60a6261dc3411875316e3558e4898af026c99643558e8e0d5262ac287054d314e04293328ea71dc43a94c51855a54ea627c4c3298d2c7e3638b1e800b0e3c0024c4d8e8e4ad2173c74705cd0bb63a382ec85d31d1c17447558e8e1d520c2c18522d5312e38987150e2e1c4427982d68d6b0894a4d46378d6a18da623c6b7203530fe348928a8cf71e8433d4c3d8e7a44022e4c3790b9130ee39e931692e71e84a13400b8d4a5062002c225218900062278005100a017c000800b12e518b63a3862c986b0a949d54c31a67e0c2a615c7d70f72) (ReplayFast.packedGroup 6 0x2c3e5838f6b04163df2583c209042e084c7b84af785960b3c7a74af38fb21282576c821268d2b7615a912e8c6712b43194acf819e128c24f8b3095970aac1a080d3297630f2564cdeb1d8205a47484ac19d0e3b0c0ae8dda87ef0fdc0b7815902d6371a1fbc2e102ae05546e643e182ee0fdc0aa815b1ba905de0bb83f707c105de6eb8e8302ee3b2255acb2f167651045a74a83826e04d43dd42b3879e0aca4e7c579139d29f62bd91fc8707087c1c14a6fa32a25f2531c6e10f9928ce25791612a2128c63a386190eea49e2517c2250c2e1ae434e4a2da6f64922515c581285e41bc8a74a298d2a1a342484a238026036403c40bf81da0b3405f4a21804249d24f4c44913d10fde0ab83f6943f183c15587a30ec64ffc1574a1983a6448487f9202942318443b1853b0956233e1fa8919119e41da506c49b1411281e772860b1d8d27d658385a5161d27b62f185e10dbe4f3a4f1d2ad01c1277632a90e8939f16ac07e944d1489273639d903d24f9070e0e181e8937b288c5f48fff161526ce0cd85e293530e041eb8c82922731ec489499b8b5216bc55a49939582169455d49918e761cfc56445119b4e144411c82411b3114462888d908be30d042f849738c1618247fa496f84822596311834e92834884492c4a3093e2b72491c9230dea1bc477549239d9e1bbc76949139eb208ec6d248f18de23e5a007cab3142e003c57f48d991b216dc2d885ab1799236646c89bd0b4a26ca46cc5af0b5226a2204c76b0811232e3ec82348be30aac7ff92bb0caa222c444879921ce21cc18685f0917316d42d88b7c90cf219c4cd85ad1365219e2db85b30b5e2642432cf2b0c463c8241dcf131dee0b34722481da1fa18243058fde8f0b3a340ae8de089b30f5c47888cb09b11dfe64488dd228519be214857b0abd13de7ab8fa3059a39aa24bc2b103c90d5624b88da869f0d3c51987d914590d3e1aa834f13e90d563b8838b0f9a1b7c503868d0d0642ac5158a2d047e1d343d38355145e19b432d84f729564e2c50c8a21093e14fc23944f7940e27744b28af512250d563b8838b063e0d540f683030e320b1a1aac31f0ee20e2c3e686df140e1b0c8558a2b145a08fc4ee874d0b460d544b294ab27162864510849f07ea41fc216881c86ab087c3a6837300d609f443388652102424483f8a190b9a4474510940d14210d3e3e0823514621f7c51643398e5213dc1e88002855f195c8ef4235869e0a8c11a82af29ce0a8c157823529220d3c8288ad50fc24e6c56c87410f721a2c19c84490b3a1dfa157c34f20a252441518747055e48cc9d394a9107641042bb869f273e04ac3c283550cde072446c89230e5e1f8445c82c117e5248e5e28bf703c21ed246ccb690fc22db2337c66f181522e615187e117811e161a78779046a4e6c828949105461dfc15792330256248a3bfcac112f62acc5648ad50c9a2a8a11ac34f20a208d2347ce71059a3d7a11ac34f046a1d043bf43838d961fca19cc383067119362d58bc2846b4e5c11a44778fc22da211ad491054608d45fb82a329221f845f942c1895a10a41eb920315d60b0447885ed058722e422a4235928223642bb82a3069e08d438484af095a0b0ca8b8ba1259a48bc1c99099043203dc53589a70b5611dc46e855f0852167c5a044778d5a439c4b991df16ea195490e89ce85870c3c5da847717a908d646c82a3046a0b0c2ce8bb4858708d446c859f11b20a8c161859d16810b0e91780f7259a08641a7839312821ab430788d90aee0a8c21489250b3a4f2c53542c187ae44dc90142358f42250446c8577057e5244151834f259a1a3c917839304321a6c119823501ee07a4161860f03a61ab462d909d16da297408681090a8600744c782c10b562d8c2ae877511ba439c4b991df16661954203864c85831ab40e9860f0e7e1d6c32c94670f0a23a4478884711960b02161c39314fa167c6058543099a03dc39f8b5d021a04ac084927d003a271c46e88db0b56230484691c907a22e246278bd50bc6153c3ae82c31ad6125a4a0c8d9054628cc3079491145215dc1a792cd245e0e4c10c80f713c625042cf8a050d5610a449286cb1479250618784af095a287c23b8a16924b1e849fa490b8af216ac2ae48d9869e40ca3bfd4c925991be68288c068cdf1f8460344a9947a1f8452042c78eca424a073c21501ce1dfc83342c5921616444928941124a236416382c5121616442ce911f09c212a42cd85770cde1f74807920b15b119be39c896f15ce1be4155866f0ce653ea4b7c6af0df21f749058b288163018411580b092831f7c5f949378fbe2b52492c59d121613849059533184123668cd91a0858f242c2ce84e109720b1a37cc73905560d0c3d989310cf6246c3088074858b242c27084b90b3a0b14163cbe50fba482c5f142c5858a1be4485859b0b3a16443ae88d917ee2db461085a5200e0d1c1a18a41272e2ca2162c90b09c212e42ce82c517ca2b6c3ae922718410b163ef87dd12161384162900f15b10b169138ad485870b1416182c71ce10b1672c82c51ebd248e1af903892171f5c3ec80cf11b31384905480b855616fa3e2c5af0b522f2a3e1d1a309f51dce23d85de8eab4964563873f17610b7616e81e2814f4dbc2b980a701951c0604d8aec8d33020c9904677a86a4382332c61107ea27b2325d375089e)) (q (ReplayFast.packedGroup 6 0xe6c3a087b902621eda026c41d05ba153c3b2804d0f4e0e8482b8d27158234bc03282a70932346c3c683210826321c20c8d3b1a8205142ca83bf0bc21f242484d41a7f6052c1d2c3a50f9934ee1d6813b27f61f3268dc2dd0a9e415c693804d00ca0a9c1d08ac10eca346c697854f0832108409d84130f264fec38b849117f61782697c4392375349e02683a1163a16546814d198a9e032c3a38d0b88421e4a1d0c2dd0a9e01341d0831f0722153c3b293a900ca06e482144678c0626321d0c04d05ba0e842a787650f9a106423342dd809a163416e8b1c99df33bc72d82c91c99342611f8ac085bb0e44026859b083a0b742cd8ca188324fec19a87cc987b1afc13242dd89e24fec9b4404d85ba153ca77804d05ba328461e84090f4e17541c885a1279e0ef40a5868d06424dfa650c1b922f630f661e8c6e993b32747448ddd02ea3b6a64ecc9d1a12374264ec16f02d23aca513c9850dde29544928a9906e6289a637c31f07161f0a61ec76526860064055831f04ab0e2c12a4c2b8e82413a052c793014a0b5a1cdc5a119410b7602682dd09de13b4270859107362c72513cfab1f7a0b2c73a439b8f4e06e41c88147077a08fc9b48ac10d1a49cc0d242dd85ba0134513814b029a403c3d38391077a08fc9b48ac10d1a0e6a513c1b905bb0e2c3b882dc9407280c2bd8a2693372f2c491815513362dd637a8c3c93372f2c63786f11a150136695804c829330ac3788b74809b013420e81490842153c2778d188fef1bc475d47c3847e32721cdc39b034912ce3f08ace84ab31ac18141499a5601340a4841d0a9e164409e8145163a305c2a784cd02a610844918bcb09662ed20a4c149076a0954243c23f054d10be243842e829301342a7814907ef1c4438e87c2829305241c582dd8f9a528c348936e829313340a9943f2752129c0dc814915820e441b183c1034a019c209842105ee00544918bcb08320b741fb8e530966266c3fb4bb5976a266e378899a809b01340a18d271a5708fc6864d27883a01342108d19826a345e4c686031795328659a898d99422632026cd17009a500c58e4ca18dea3282026c765009a40ec6864d0b9a16248a026c04d027a0e2c881449988421262026cd170bc21d9468c804d04aa40ec153404d9a2e178468c814906c6019c02685730e2e43a43c78d1b87160f0268cc76508420ea41d987930f9a1c5c34885729a2f1d949d48d11922e34361b182a6922f06e487647f7894e2ed407589171f223d147b687f71f31245e48b8a5499431bbc7cf498d9f2a1bc47fc4987994226342be89869a17055475d4d0982d6387248bc6ef122d126697c84990de2342a5e5cf3317950b6616c91869a0f161c2bc89ba80af013c6738056886b10fc21a85a09a07106422f4cfd88a235fa67dc13b08cd33e648e856b056533de2b385a099eb0454a2a4cf388ba050458f445d8d0a1a5422e46c18d0a1a54232449785d2125c17246358c6a1b02677c967059e0b2c79f42b3822615a41598728973700a45cd4ceb837e31b2673c41314513386342869704cd337e8a6927705de0c1a66ed27705de497a66dc24b04b21a725abc68923892a86341941e87cf12fc1f34a9b8cba196c5ab41c1838207a21f3c74f07ce00724c0c74f253110f621e849092cf3d047bc82cd1cb90976550857d1535093612e824c907f25dc4c0834112cd11c623893b0867b0cf471f8e410592390a259c4b3107e4d525ffcbff19b639b41668f5884ab052412a814a97ff336c16582c91ca920ee41d911502f643e46f14b099612501c5ff4cdb9ea239941678fa499a700b401580271c0132c61b183b8991f4ddc93b8c8e982f305c6584cd18c023882663c15f02ba38725cdc02d17352a6624f8a989987176c2e6811c982f024460b4cb1982e02540468d88995b0084011801f1af52fbe4698bef069d30ce001825f1866340c689896f19a532966fa8ca51d3132ae75d815f1fc932a69948e98818303049948eb1059e3a82652c1751e5531e638a8c7895834c942ee8cfc85c32b04170433b8e320cea650c57b0b1226ea64fc68b2a1132763b891c691d704b409388ea99334b7ca7082ee992f05946e24bcd9ba22f3c75943f781222f32170c2e107ee375c0ba8e8291d70cf44754c9382aa057c0b08ede99233a549948e46991f18743944c8d841e085c7a54319841e0b3418c46458d8a1912641d30d28fa4dda432c8651ded31ee63d8e9b059e3a9a19ec33d05960b3477a48eb91d639041648e3e98f70b2c1668e9c98df3c2c76781551d4525ce2fb897298a71f7c3f08a8a989f08441058f3a95eb1f7c62747cfa0761f3c3e6868315e92b061fb8ac102c6057c6e24c4f8fc2275261ec6ef1d4930ae6cd86ef1b2d305e60b808b0126365a60bcd83011e3c2a4c2c4a3093e26125eccbd91bdd2f8e3b5881a97b32f3c7924bd59c8e1bbc7254bcda4a6494470340c181d603040db4bcb9e161bbc7874bb59cc21bbc72f4baf8fb2290218cc0ed253a0c625d0c1992a4d28de32e8657146d2e6e0138dce971b08ec4b24007800e4d8a06bc09901ad2e260b2815d1c752036406806e96fb05740b18eb896eb1bd46da499b8dea39ea35cc6b90e8640a24c9c99b1325128624284a096bb27643ef89d296a71e9c3d485e2963f1a1434a8460961f09440334b07960e2c3c10a82071ee5) (ReplayFast.packedGroup 6 0x3ff43048f388f8b17ec3018f3689d71f142758be48bf33c6c2fc8f1889d716942754c838bf6180c78d4c6f9f9a182478e4c418c0238740ae8eb28ad717dc2b54ac196d2126c5c94305860a0ddc5604c35842a08341038f3c9863000c229844d188130966128ba90af62cf2612c5790b0a2d42360c00307a201943604c17a03a543c169417582de05d47454be795a615f455e4bd597aa057c0ae8e2097ab3ad40b18dd2979f08541098fb897970aac5694bb98b2e24724dec5b713792e860ff801c96fb12b4843430592fe0dd44b54107820e0c125a6cb4d07ae2f9a5bacc770d52317c4994b07a04a09a2560c379149926f62d489b69337262424d899492471b4c359821d257643ac865870322312196414834e8f932c8c1ba8a868f8f2c944e9837315111e162bc8bf08e8315f45d345eb937a2af2141d123050503561b380d4851f0a3c03f40d58a960354686941115e515ae2f98f2e851b0dcc80f428185020a3434e43038e320c0a0b8c1711bd90f86a9685a082ef0f141fd412d87c205dc3c28161192d0356210841d025a04f406a852309c217dc5e540d581aa051409640d5825a0524098813d182e03522a3c211042e2c1c1778f3e88cf2dd423340d59796140c3e489230a8e119c072809f01aa208480a454796ea039404f80d5094615aa259c865199a326c0b98cc087370a744fc429f923a2cd2096c4210a8e10744c6839b027204b42918740825b0e6c20e898d053e04b41b3899b09650e6e20e83670f8e17ac5e5812320c20e6a2f5c4e10bd626323e3c3670a961f1c1d48123073651940f74a9b89822fea51bc7d90fbe2dba3e4cbcb1246266c0ad852309c112ce3e49473096500060478000944f1c9c61849cd9c26386a319c5790c650f8607b83e0933f1e84a1d48b98b6e22e24c0c57f1399259e1b18c34925317a45dc48338b8220ca0c9c1932a51035e07180d6924b084c64648f186d24f4223ec5ab08f9223e3d4941a90cb21940ad8167194d21966a3815919651fde3ef8b2a8f93341c4cf857d13491d063a08bca853f152c14f439b8842107420c845f07351f1e20e8d168e8317ac270429f86ce0a7a34dc7d9200115ae5bb8518853f52ac5794071810e01c486d829e89db1d143c944eb8f8a2fe2270cfa111e23fea259c7df0fb2276224cc5e30bce10fc9b74497810a024470543f787ee3fdc6dc844f1fe1047654d811c890f367422884531f590fde1fb8daf089a36ca1fbc45108a63fba1ccd2df230e0c0a199c34706822b9218cce6f1cce0b2472b42dda11e4dba16dc02122250b5e35086a7069d0ace24b81ea83370c6473b411da63e2d6a060c719060d02961c883c0809b01343a640a3946e0d3a027cfc1089e36a2026c04d0182049c027804d018204ac02bc419083a117a027c04d0182049c052854f083a013406080a309e6138c0cd85dd0ba2104c02b804f17420b5c03c40578ba2177436f80a30f4e339c612849100ae1a6c08e812912521f1c15942d782520e620cdc0c1009a04ac0cd891d0ee20134060819b09c615ac84f84f30f4e1ca4089926a833701340cd868d0e360b743e6419b8ee2030427184f3009a1e9c394812903350ace3d387c90665066e06084e309e613c402687a7084217840cd818727521f34341869322920acc133921485670b6c64740a5809a0304093804d0182028c2a680a50332013c15985d11742223c03c42b3a0ea066416b40a581820134051854d01961d1c3b287a705661b7c2e8841d08261084673849127de0292159c0c1009a028c2a680cb0e8e1d9409587a70832104c67c804d05660b760cd85e085af1e9c3b280a31a3233d443282d68567030402680a30a9a032c09487650f9a104c34186910d1a1b841fb80c1009a028c06587470eca1e9c20c84a705660a9c21082dc87ef1d943e686930d061d1c13382df058d0f9e70b815d1d550cce39483331d1d042616f81ea8183042468480c0867733bc4b340c188420134084812f083a0e2c24c854f19420e2c0848499009a449c2a78121025a418c20e80c100964d4c855833b07ce174408a8419066a1f3437087df15ea2c241df8ac119562c3c3a043e787ee528a19dc121130209441df40c1893201340cd841d0a9e328424c854f099a01340cd90ab083a061c0a9810900964d4c096912720c604141f38419066a0cec3e6830b19d61f7c584848709664ca406080931d7512ce74085ff1cf5121e6548bd487cf26040ee83e68213126408484b3083a121a259c59b0a9d121e681810888cf1fdc75141098932153c9cf838b08ce04242e894a48213042424c842108ce107402693530bc2451c2b38af51582182c3018b7c82131264855842108ce153c8078109083a01349a98123024a106419a87cd20761a0c36f818522921f7c57a8c531612121c7f28e2d02ea3aea243ca27124a1bd41db83731f1d119e24c804d033610840c3854f201e1e9c23384e109d613b409883bf047e4da43b882a7190625c2233c499009a10840c3841d0bba054c2a784cd26a605441b184b31922121c2334109809a04540844b7d9fc22f3c714410982124842596c6ef0dea3e22560cca50dde2f62432c56920a90c667d983191ed11f0e85587c2821304240264499871601349a984988e8326144928b2d14aa0dcc377886516fa389224cd0ab18dd0e861b1815085bb))))) (q (q (q (q (ReplayFast.packedGroup 6 0x91a0ebc76303ad27de253832a93eb08743d1941293c31f5c11a435586aa42ea28dc4a70a35277e1c885d523ea227a455c8ab1ffd276e24d94de936710b4a888a3311ba181495e467b895e169433d480b93661f5440549b3977a2b6a4cdc4a1046a2c943f08b28932710842a349738faa2f72492c7d515a524563ea87d915a50fae3a1866b07d515563a1866b0aaa1ae21f6c66b07da1ae247ccbc116d2260460346d18c221b4464444078eea50d49ab8407174122ae1b88aca848b1a9c14e821b0489210e10e821f13c12056307904890232c24a0544018db61004334942a901b09cc900480b8fae2b5a403c8ab0cc11e4e3078b7485d733ac17544b18c2612c448d4785885a41f4a8844798e7211e23b9c65d23bd1d0639d802e8b770aac2dd43398e360ce2379c4ab11f11b060d2848103511a3e1ba8b071229190e1f792b28c0f09a481286068b271a3c7d4404f809e3f2a2c7c74705d215c638f87928a8f1c5c38e87928a8b163c2b8447f924a15147aa820d1ef905b6760816d1d2106ee23f81bb1e5105e61828ec302f23a0a12ac77104a913f638a872309fa000a2a2c2150a8d150600183d1163d05d60ba85870f090b5615982d503d5007e010801f1af90ce638a87250e460ce20bac741177d05ae0b58e211d6a05a476e416b82ea377c0b58dd28a27144c2a1853b1571144e555853f1561125e4c2899a86570cac24b44eb9f2e3ba47e48db31cf20a847da42718c1209c226fca2f044a4bda195c9730655125e4b98f370be63cb2150cc57100e0a82024c049264a07f400e447f8376264a1dccfe51ec63eec6d5896f1fb103063b580c10f290dee15682e882c7058c0ac851282c73b7c0b18de0837706ec6498e8d02ce3a1a195c6050bde3cc2182c16d02e63a4a138c6051d8907ce15f833d161e094400a81e283ab14fc29d8b3c837705640aa8eb6821f055c0aa8dca8187024c0488f92807f022c0498db0800f00fc00340a79712370a033c06717b6043c00183d10e2a1a143df880b03e6054c379814b029a07540538a392112030c27581bb00060f4422e84a50bbd029e0a987250e2a1c8c390871b06722cd492e8cc91ad232bc0538c67001203cc2ef804508d220320eac7250e2a1c8c390871b06721b040308cc91ad242240ea8009260203cc0db8097192a104441e8aed1ab107ce46c85e3037735c466585fd1ad9043e48e80668213388c75b815d1e51029e1c481aa8147106c3cc406f8ed64e52033c7c50a36019c05385df0902178c1958109014606940a580a100dd04261c691ff054d028e19580a70bc6041403740719bd2020c6c2406fa1b24e7ca5991ff192d019e28d80a70bbe11a42f1815306561024974877308fe1204182814b029a105c4fa81a10142409c1dc831b05ee107c065946f19a64eec252900d00ce042401e806f0376125c03880f3036e20344218e3509be37f2038c0711f3501be6698593021e01bc7838de71de23c147848f0f1dfe3afc3118273064a292a037ceef014607cc03788110ff215142a080cf143a0a7453641f39bda375c6f18de51bd60c9411c826d13b5043e08780711e1906ee2fe810f00e23e2c7a38f9d1c123dbc7688c4f037609cc0f940718c8601bc4088815112a215444889b304e201c41bd89df1eb62b0c7ba49df84720c9476649b39fb63f747f5934f1eed190e70f8e271c0637ec7198e19136608e432189de93eb177c24085e307120692051c0871bc637d46f582390145164e01280231df10c1605385928147028c18249b384e209b4701432b8f8a029c2f1832b063e12824c9cec902d63a5a3e3cdff1d3e057477d479181ca06da31ac9fd1405021604580851af1164e4d983be80e330d403844eb89d6164c4c9834313e9181e1ba904c88cb1afc5ab90a308ca08ac11390b88b272c042758343132515c6a72936e8ad3320c63744c9887210fc253447b83ce097a22dc4bb0dfd029e053851a860b033c5f6944521be53cc140c341162509664fb83471525093618287c683df1d1c93c419b9fe63fb40cd84d31ced029e0538439049a164c9b78bfb277e052c264825901960c840f74259829a116c21c94690f520f0c1de8281054d09360858ca5094a029a087c10f01220214704410f9e1a021c6f840a7894e10fc087814b0ae215cc05387170e3a107ca59879103dd043e253843f0f52043c0898607049a1f141df83bd0ad211fc20f841708f6096464b9129054e1d1ca599293045a18d4a6e4259877a0efc11391ff0d3a09640a880cb11e30c84250447b887e4f74973856908f509361268607070e23c24ebc9d729da2f1a478c10f192e0a9ca9847358e6a150c29d8a6c8e6b29a429f8a64879f1cdc39a873915590936253824d087e0c6c24688f103b615a41e792e6849b181c08784a7019609340a84ca9863e1e62126c7c5022610fc3d4856908fe0f3c12692e724d6089c0e3869d05e609641e146078c0e4e7c2504607882e181a1e7c41708220f3a652c5e70f891b063608b34994318246b4480b9a6634dc2fe8cbc8c031e8c40545f98bf2180264bc0cb225132362b9856f087e179a28dcc970a351f163e28c8c8c0f1d148c546019f9a3c743038fc68bf317e42fe86011f89323664685ef0bee3cd264dc4bb093215ba23dc47b079d325e2ff86030bf63cb2648c745235d1f162f487c4991b) (ReplayFast.packedGroup 6 0x10aa16cc00309d10b0600186468543000c3c3429f80061a72141c0030e5109be10f913c84b71b1c3668c1082f705f44e8400b884e002c24e88b1117611d20bccc1507ea2f8200bc0170036110c49c4171800645dc95340a7814e36f20b6c07f00060a0a0adc16d02b60584742416f8376096c0bc8c931d0d05960b3817882c705940b1817302ce05ec6eb416382ca058c764816f1be50596137816502e23b0a0b2c15b02ca376a137c1631e51098e18d837a84c31c6463f425d931e269c4e38c0113b1045e2bc811684b7056c18240078106001a127c4bd192108462f4856a83471c745134197849e0b620a2c54b2581050e3b58cde81cf00a4073411d8e7a287a08bc73b058102fe09088ea80c3083c05f400d841e1c02004c6d9091d000e0a18009032e000a004c41d00c1000e0a1891d10d60034004800307a2185c30e845d166a31e4064813502664cbc5ed8c3104de07a412e83330a81018608b80610e42050c19c800d160e24542fd8d6e822f050c48e872106720034004800307a2096a030c143032e00340a1891d0e420ce400183d1166a107c22e400d828621ac6b98143171a065c08b40098286000c1e8826116ea098420e8009001a0184618811c80c3187430d8143001200340a28c79018a0074064891d00061a1438a813f00c21efc5ed86350c06331465e844d066609720a2c1430c2e186413181450b0a15ec14f891d03450036004886b0c06333a004c261083a000c0a18261001231e44358d73099a0f4430b86850c3a186c38a8d63018a032400e803d082635641e2864b188a04fc00680610f7e34dc5ed8a2918ce07a4236876d0ac900260a18cc9001209845c6800307a2153c2818421082610746ac8d630bea302464a80e5042211741504211805a000c0a18d73004a126c227899d188a22943f68217042a08444f38d1f1a1e31a467242a1828604746b941a3974619645d241458286000c30b8619028a15e414f891d03450a7e5c68bb91849098e0a1829e84c3050c46f411d971a186430b811d16b2437c5af41a3969a19645a54145971a185c30c8b368287050c3428715028a1ee41b38145971a1a3438d87cb0941050e0a282e9028a098413182a1083a05040a1812b083e0ef4176930d1b3e313415281a322550bb6001861719c22bdc58786091ade310c4b78ce28543098c0a291bf15a22e343428715054231d43dc83bd0716202a0d1c1a31525098e0a283ab07622d9438d868d0f9a098a130c14504c20ba609b813d076e204c34287150f7246fc63a872505d20c3a130c6850e2a0a843dc82a1028a000c1e8872505da09841d28141025633cc206930d1b3e46c462682a50b4244ac244807f03460ef2244cb8d00060f442e584891532108a206c14505420bb41d2814104c22bdc5c6811726050e9613091bf15a231d45c6840d0f5d0bb60a28b8d0e361a341d58a0685430d9c0a28b8d0e361a341d38a0684c3108497e4145828a050c5b28145026e05145c6800307a21a540958261083a2a642778cf30b4251d4250426185420f0c0a282a110d635841308b8d022e18246b742618d2e1a14130800307a2185c46942a1828605160a286850e2a1ee41b38145828a0a8434b8685027609945c687250c2e18643368b0105da30cc58f87fb171a186430b866d022e227c92089ee854304f40a2c145077e0e2c131cb8d09410516150886b028a104c1d287230d0a2c245c6800307a21a5c30b8af504c62fbc08b8b2d1902344c6748d5d25f63124016823b14410e963468b8d0e360e9425042a189fa2e3438d868d0d0a1c543dc886b022e12846b78c811a2634fc3e68609199e049409d83ad196a31241508d2089fb21ac60d8145026204f41b384fd171a000c08b84a11ade32046248cb5199e174426989e8922b2e3430b8619163224522a0c541171a000c1e886170c32300c5c78d3f023a2d6248acb8d0c2e186458d41b5868a06d2187c915061d2c1e5838002971f000c66c86231a7d2e3618f90d496eb107422e47fb847208f4617472380060f4438d87230e42185c30e87150ff6323a596c0eb01e231c2469ccb711a630741a74af799c2000c30b8af6963f000c30b8c3919b22e3469f48df91be180c6504b0f8c1234ca2e8c71b0e461c9438a85a1094e1744a1b4b09801232e40468c2c960f133c26a8c7c9603000c1e886850c3a47ea57acaf5171e083466a45f59ae2358c2fa8cc895ef32dc65e8c2d12de333a57acb8f19fd2bb62a7806684074174180877504052b2e18d848c834306849f04ac38eee07bc293905c95571dc482e4a9b8902129a54cc4ef0a9d1f763ee8b2889f712fc27d45e58bca2a6c2f34a93890201fa503c7cd094109c61388a06951b512478847b7a85a1eda52ace8502ba37624c2c98506e6295206ac0d5009929de57a936a8157038400c80ab259129b65508b57092129963eb89d294a72cb47e586f11f010dd65708b6906ea295a3cac54b0f29247e48f84150f3116ce2d985a917010e6e1cd8a529497118420c832a94733d947c6823b1b59287651c8a1d151528e63eb87dd151d28ce5fb85a7172d28763ea8a8c92cb085c1088f4c838b0714a1e45119fae3d7c7df851112c9280e00e84c525fd26fe57b8e510592398a32dc65b0cba29da3cbca9923a518be31787968a0b1afc4df43318a0a0cc24fec1d30d5a)) (q (ReplayFast.packedGroup 6 0x150c0029447094e021455a827d165e53c446d85a516be41e40eb40859856033c0428b790b4a45f48288b82810b15e42a188290b4e126c6af836b20a22b145898bd105561d741aa4063800e0014a83836f29e20e44972950129ee080c5db945716e20d245c38b9c800f1ef41148007007f0d4c5f985a517bd001e8ff859f045206a42049507245a153c00287bd12060e2406781b906de1af411b87a5054611a4437819306ea00fc003806315360664138406381ca03340a981a5025604bc0428791107a208414b932b1b81001e0a98ec7025e06646c580071be100fe06680f7034a1b04182803f1e4e3c6c1928540807f018c01f824b01850dd61cb91c306ea1f5c5e04375a282236c83c8ea90fae2f7a0d4c48516d1064e0a98f371f9e3fa41ba819303523bb4066832515f22c1475491531615064e095812f1cfa36dc27a8007107a38c4410819326563af2151c4a70bbe3fd43eb8ac0845300148ff8229025e04143a880df0eee0e243de836f080614c42ec84e905460c2a201c7170eb10a8e3bb86bd0f4a0a0c3a482ef04ce479478190c708060a8a274c7190eb10a8e84f852c84530014a8387bd23fe102406f8389019e06e42cf836f0352168c1cb87d717822da42a1916d0df100161b790d90452541c35e80052a46080a002c22906de1af427482a30f7a00145858b4f20a229c43d18be9043e2c7442690f30d8622cc5bf44e98812033c11487bd072f1f5c5f9422986de13a480b80cf0a860e5c3808229131241443a689c10b4645b2114d017019e13a41b78229072e1c043a987310a8615e425686bd0b5603f490388db11c2432c628800507164144855876d05562a748b68ac48edb1e8490d91bd14fd1d4e2a1897f15c216ac8b6905116250e5e1b790d909d2405c06782292a0e0dbc1cb85418fae2c921cbca650a861f5c07e905111f108a611491e3019d08a611480f7247908a627485410a86541c1b790d920a208a41cb88f88a8308a42a0923c8c8b1024237823489d3541c20480cf09d2278457c44e9aa0e26848ff859f06921024067836f0d7a1f5c53e8bc111c20014865836b14ce13a4557434996760d243ef8b3e8693102459e87e11675080e3a98645175505c63a387ab234248fc1bf8349046605c4101475388122ea43f08ba68e531dc4a564725863e0dfc9cb834d07260a9c1dd472386821a3a13cc1ed04f11b3635586cc89a310fc268446386c6118a390c4c10f521da431b471d829a4a440a8471b86be2b2a38ac6570e8119ee2be867a8de72c8c569834114751ace39f943085bb0adc16e45dd8daa55222e4d1c906e622f4811904c88b7019c08f845a810311a404085c88a2718b414142e3843e0b8a1cac9090d662a5444f8ad7072a25dc2ee8ac721062ac48388ad90de6165c2cf8abf153e03f44c088290a2643cc55346f3913e2b5c48491448bbb227c5818ad6872b177455f86f307291c062cf91fe8de7227c56b85dd157e10a4a7b8a9e8bbb227c56b890921062ac42cb9477021645cc3db947915722b1c21c8aa715be2a7a1cac5dd2a360e5456c45dd913e2b5c4849083156215e425685a30ab6236c83c839515b2176c2ee8ab90a262a9c0eb94f115991b36256842922fd1ad68d4841727a91ace3598abf28e204548dc880a8d670d34359903515b11ace1a687c10d66202c48490d1213a2ac429b8a9e8d670d3484c897706f20e4c52340058f4e1b841c78005044a1ad4182913e8d3b2f646638bcc8d2f0d9ca4446959d5e055478f468d8a920132342d3e1014241a482f851d03dd19c6072925489bf097c5508b5709bd196e05093e105f20bc4625851d05050af615e810d22c515061b885408cb316448c2458b8b16479a325c8fd11b6231c57582cf18b90f3e35783cf0f65191e7558cfd1d5919163ef8ba68a7f14fc067463596724dc2312c0c90a9d187636f94032a8654aa30dc3411431158e07e85c1085a158a30cc7e114990d263a38add0692487a30bc2b522c517d602691e88bd306e465842e38ec60b8a2f2d3bf0b2a17922e8c21f06e6414c443913c8ad70e242b2c31f03720d8c1de41d58b2e1674242827d0a9e07543f08b6d167a2d441b384ab0b4a41445ad8857094e2b3c5988ff50c8a1784a788b60890b1024242454181ee18ca175c7530ee20e2c42694ad055a0c6c9f082ea84fb09f42048b450fc22d0a13ecb470fbe2d0a029d19d00a602020c0c5c1085a1b5c0359155043e0dcc07e8c611066222c4469021012221a441c84b704fa060410380e50c4913f610e82ab0682273a171c3f50c221e8c257842d12320b8c96188bd101a19c2277c6110ec61bcc49744e9855646f2158c5a5095e426c29d857923ee136a0edc2b103b512f659387d71655080e18d8202893b1b243f9448f891e437c53f865d1501123e53d865b14f106ee5e08b2508ea2b520b7c35f04c505960dd816502dd0b9ea4681a883b7076c17344898682248a13dc06b10d223048e086f504f511d607e873705560d0c3d989ab125619fca42405380a60a7a22ec6a50d6628f2221c21f237a1c2c644400380062b0a16ac00305a90ffe00183fe885f000c66d41ef800607ba215c003085d103600187ce874b000c95343398006278a199c003190d0c3e0018b10860b000c59042ed80062ba2124c0030491016600180588177000c05d42e98006) (ReplayFast.packedGroup 6 0x45c99041a9817a254c220802f03320274039842911ae188c0e6862100460aac11b873d0c3e183c3d084af042a211c2c183270a1e158449983c701fe040445b87e708aa1164402808f2641045e40288950fce0f1c235863f07f902f6220802f013a0664039873d00ef15fc1144073800a0aac39e860f0f422d0425688470eae411431186210392187c2a88b6f28720d0c23a87b3131e24c446384d700e619fc216832d166615648cb8b4116de50e45a485d900ee16847f8407385561e8425688470aa250e41a187b3126211d43ab88d70caa404c4d58331169201cc3f9863b017901ce5a480f70b4614e44c7821f00e6297205ecb63243a169c5994073a83a037c0d78073249102760178655017a087c04e81a914b9027613688d7017a0884111867f0cea1104155873d0c3e045c4a98951042a160c1a18327126624c487388730c520b4c16883d301da06f404e809b0ac106f63f49326817b110430f81bd095a0d2405e892b066d02f60de84ad06921aac214895112a612dc25a8441055600bc39e861f0c1e1e8482287f3042a160c1a18c630f660cb4498810110e6208c169821701da02f440b88510fc61ff431e827503f106f622082ab0e7a183c3d0826d037a211a136c1990882187c474892b04da480c19bc215064f160c1a183ce84db2d040e1800516dd070e1558343221d06f622082ab033200bc82281bd000a2dbc1a181c3064d06f63ab802f0c3e183c3d084290d561fcc31d81bd022e085627a8bc6837b1aac3d0860f08521fcc361844111ae0aac01786550e7a187c2c18343079e15842dc8933126203fc08090e710e6480c31482d305a2254c5dd83d301da02f4327881703da06f43f141c386e20aac39e8551168200145b786a9287211d41a187b3131e24c443982d10ef615945b641a9a5062d8c32b8b68833300bc220873d0c3e183c3d08199001e12b40d4894f129a281457386ad03a60aac1a0821d08064484a6d8247042a07a40e1805f017220141698c3b10aa21d443880ff21ce4114423862925760f543f387fd04da0cda201c3410556074c35684ad0caa1cf442f910b114621cc30089330c520b4c168875709aa0c343bd91db16da43045b741e9843a0d0415581d30d5a12b439e87f9100a07a412e824710be21cc30082d10ef60b6a19bc64103f109760e1805e83d308741a082ab03a61ab439e8c3b117e040402f41c38682010421984028353187c0cc800f08821cf4247825c8333110439e861f0aa206a411a834d0af6168412e81d3091e2f1c1a38f5d03d2070c950833701ee066423c448f83a6102e355811684bb15ec50b8229845217cc3da41a98882187c5a08a0503a608d45b783470b020d3411a85510b423d740f481c325420cdc07b8199145500be017848f088206a447491df140a001451b41a9805e2d04247844103522b9c1cb8b6f0b0213a49cb8a04835306a42168b33208a2d0425686a10e7a183c3d082ab108e09742048b6f0b0213a423a8a050ad6263a12ecb6d0eb61d745b18b492142102c90e8a5d237a1084963898e83532d0425686a10e7a183c3d081a916da097457382ab0706211c52e875b279a2d8a12ec3970fb62dba0d4cb4103522b9c12e840916dd097646b858109d24fc450280f70c2d06a65a086a10c3e183c3d0838314ba10245b7858109d20d0c23a8a0503520972017c48f08821cf421485310afe128c0174531891e187c27a87df178d123e2478bc089eb0e5c002800e891f123c5b444e9aa7e476a247c4ad08821cf4214857f1766036c2f6802e888712b42bf83d718ba03bc26b444195661104551861f132215fc8b685f30d9911062f78ab30f6a2a8a201c4ad043a0aac61d832d1116223487387f1203a13542b04397919619121c7c7310e661cbc55643758d5e17121b7c38f06d70d9c9e443558b2e18721a9c8f712410c9630c8a4f149a1f7c2048a50860b12ac3088763119d0b0e3889268854702c420342978456110414f40058d7a4864002427185e612320c9c0790259001600287d90325099e903855f08520d220c9c235032506662d589a7131e316c4e34193800a1f840cc819304ce1af4204952317ed099e0cc8193000a541c13384090fc22f12133d1ff0b3e15dc133819903260014a83836f081249345b684a300c708a403141a9837246420ccd1ff2a0e0dbc61580050d7a167c2cb819904060d243d084290352099c1ca82ab298a41443888bb1207629a4365821f21f6222c46e91bd2286268ca558b9e84cf1f8400241a98fc22bea0ccc0050fc2165c2cf836f185600141ca819916a207544a4894b15c6504487994ab20a22964598898b03662d6a0ccc73f0b2e15dc1b78c2b000a128c0d48b0d0852414458a8bc30332168c53741a98e7e165c2bb950706de30ac00287a3209e414438881a917d640ec53986cb043e22cc5c092e521e62c720d4c4a30d4a08a4138903b03521b2c1334271a28651045e990f31709099e10f88dd11c21b448658bfd088653c44e142298f6a17bc36641d78c1e0f5c1618844835310a453d802f10521b3432a848f14c2487439a41998cae00ba0c9c7d90009030e781942104cd02163058bfe80c7414460540078eee07ba002c007000a52ac002800729ee0dbc9728063010a54045a78bc916fe414456f8be8810b15441b780071856541c2a780cf00c6))) (q (q (ReplayFast.packedGroup 6 0x328c6918c59008a02c467681f70a164d42058c07b031231640c68d3902a60bdc68a80ed18e604dc0998d35186e0d7404bc41d1a5901ee019803100721854309861100f631640588097015202846518c73008a03b43f28d1510a60bdc0fb8cec816300e461186150c26184407092a320be140c28e8d2903de0fec456885903ee034203dc0391846184c308807b01c24a8c82f85030a3a34a40f783fb115a216405880d199da0bdc17d8d1500b203b4639407b8072185430986110026288c050807b04d631cc23480ed1a2a0bdc67681f510b622bc1fc80bd882634a2058c6150c2207da03ac9ed0ae61a4421f93cf0bcd01ce143916a80e31d14187911c80070c74001405da39e05c202dc373085a170407e8d1d0e121bf4381870b0cf9010e60591731841008e03a84090046010c9cb87f71649008e02180730046016c392807480b70e6c592402380b601c401186ad00e6010c02e80b1068e476c499910b2242086433f821b13560c9407b90b6816301d420480430e4a2caa04ec7a1104d016e2bc805c8047010c4fc8a3d00ea008c02d80b080eb010c4cd4073813a01c4021805d00464f1c5958581164a472c4fc84e90caa195c941897c80e3010c56a8a970fbe0e5c56d405b8d76167c1ad404380ba008c039807515aa53dc4f8821d0d420c8c256861f1322112430787a1181e2b6c2c087b3126624c4495910b10d2231c83c88d7208a0664554804312360aa402d8a4908fa25ec06882b11575016e10e86cb053a1f6c8aa8245072a25ec417827921dd010e30786a1043a187c4c885810f6624ac0cc8aa9095a24cc873910b022e072c0e79045128a251c38381b5148a02f41b8897b01ee03fc08081b9034a10c42ac80430fd621e44008891034e29243ed8245072a0c4c02d851900be0c7c78b948100e2120478a41a784d60df20d2c8d70f42156c1c185a327ca29220ccc7a1085a127208bc21d0d42189c378824280eb01cc02e84ad0c3e264430787a1055601d451e888512be1ab41a0821d022e307c2c087b309d226e40e189331262085c423910b10e61deca6d82db05a5045e0398075147a0d0430f888500ba008c2cf83670cc501d6039832300ba187c4c8802308920274607807501631f7c52140758af20aac256861f03a6087427e80b111ae41144669441065a03fc08b885f2216228c439893323be40743b982af10620b4c8a786550f62134c5cc8c210db650ac90e936d07e62f9403a8514822f02c482292bb043a074c35089fd1152536c12e8105901222441be40b1843a074c35082ab11d22174438910f190a477ca6d82d312c6197c05c81e8813b53dc011407380460194002805d0c1e1e8404e8073022e2b6c60f82ab0d42472c0dc8a8f043e1b2c2bc80b121ce21a462f8901173210940cc80f7020a069444687f1240e168c35f81a6834b001460f91cb151e06e43508adb0556019435f861f1322523c0d281a7894a292a0d2c579000a12b43d085a30bb215745f288db118e1acc90b8c19059e16641514199800a307c8e58a8f0d9606e41b180650c1e051c05a9069033217645f290d318420e241df831f034a0a6c180806904f1066603281b906c60e2417340b180ba00142bc81b906c6008c8e58adb0556019435f84ad0c3e264430787a11116232446e889728821d5c5cc80b10332051c05a9069242e137426d8be507a214e42ec83590a5e49fc0d34199816200141b180f7020a4c1c987855d17ca0dc42d1803701be280c00d80c30a69045e49b805d0b021aa4011809d00e6019430f89910c1e0aac1a187b3126624c449588c7208a02f407b87df23960d8c0dc8a89028e317c46880b520d22e4c1b8921703e22f7a05ed40f13550276002832300ba008c05e91cb013904462c08474817b017460f86a90b0206ea04ec0fd000a12b43ef8adb151e0aac8de888d0fe2242a039c00516b9017630f821500ba2bfc559861f001e008c039809d239629aa04ec34305560a32039cbc1134e187c02e800f06c61f6c1ce8bc480bb2acc9cb83971782017432e8725178901765e08bc7142e0d1c38693c714d5008e017802300ba2bfa017c0731052066404e82bd000a01cc2bf84ad005e1954220861f056a458c07b811124fa02f45cc84070f62307a04ec199000a01cc0118b2b013a232487388b729d62c9204ec073088212b42bf8199000a008c59580bd11fa0f5c39e861f09ba135c08b88b5116e228c499809d2405045e2bf83d70d5610a42f68454817b0f5c39e861f11ba236c3f890e7118e24d490184dd013b0b3c1e7407380462b9c02ed3970331010e21884330fc5008e0cc802f08821cf42a8809d0c4201cc4958023168200145b7943906861eca011c07312562314458802f013a188c22081d10c42008c1558199046e1cf430f8429064e08542bf91b318ba110c22a808f059e02f43fa88032642017402193fc817b00144b14073805e02743118441039a18840118199046e187c46b8073085202f44a98117042a160c1a1832708f2432449980ff020212d40d74117817a254c220802f0332027403990450c4607343108023055608dc39e861f0c1e1e840d48117108e12d425b85570aa6085421482ab06860c9c1968933044606be45b87e708aa1164402808f00b9045e4a9842911ae1c1410a8583064e158449980ff020222dc22a8459011e) (ReplayFast.packedGroup 6 0x184c30884131a524d840bb83f91a72140c234846d000e179c62c807f20ae153a015c893103e0004645802b24f631ca015c899004a00360008c8b005218543098133023e30dc6518041013e1f8a003c001191600a430a8613030e063c6518c59013e01143f14001800233b40038d25001a082c02c400d8c2a18440008ced03ee183c42d88ff000e34940068d31083634f43be8660800f00ac17a8d23000233b40068d310c2a184c308860f006631cc0508007040a082c66b8d3d252613341ee88a11132216445281fb04e6316420a8d2907f6141c2818d39033e0382019c00d1a6200ac17a8d23000233b401886150c22134c01a88a11126216440f81fb04d609cc62c835101a100ae0008ced001a34c430a86111a2a08240fb8853113600ac6398033006a3492019cd15000233b410486150c2207dc0068d3110b623fc02f402b801a34c468a86150c220004676820903ee216c47f804b1a7a00e4003c6150c22000467681f710a6226c428802b001a34c401886130c1e00943f683dd099e34d409b81411976022c61b4001801a34c461186130c22183c17b82fb05fe345400384cd007a0b6469283dd1142226447188a5009634f4000862d050612e427384151a6a34a41fd85071a720f942fe8cba8003003469882f71a2a001c266860f0c260bec17f8c23007a0b6469283dd1142238c0258d3d1136335c10780011976105420f8d291a5a00b45484001806204cc61b8001006500f600382f71a2a0bfc17d800d1a620dec02488fb007a349402fc04b00b3106c69e404b8c22183c3c182170cc100f600682f705f60bfc003837b0092229c6398021099a34546988c230c2a184c308860f07a20f7445088991126213c40f806119ae06fc1778c990e9e0a0c3cd84bb097e105401e8d29005a0fec1fc87e30a0e11a404d8d39194606542f0404998e6133468a8c230c26183c40c884b1136018466b81bf05de1d3c14184bf01d612e46398d3109ca34d41ec8ca326ca012c0a8400785ee34540068d310062184430780071a7a1e0c10b866111fe220c18b40358c26183c26983dc8067107c696400780b2037406f841f1a5a001c29484c31a5200d4044808f18b2012461b400780b2140c01982f71a2a0bfc17d8c230c2a184c308860f000e0a0c834862d18e6335c16681d9109222941fd805e80b300cc17b8d1505fe0bec61186150c1e016414181ef0c5a41a466b8c73059a0764425887b00d9016638b8059006a017e20a8d2880b30bfc611841f1a5a024c0448cbb18b206241d2403580660bdc68a80350073106c6924035801a34c401680310c2618443078025266a00ec43f88af11260fec1ee853d09a60c5463982bf20d100ce17b8d1505fe0bf417d8c2301d2083c1098717015a335c68081bf0c9200d420a803307320794315841f054e315413f843d05da0a7c2638446806b003469885271a72107c2f68d2c8067092484793ee801b00340198ced05ee02c2019c05f001b00cc30a8611001a33b40fb8851005600d465d8c73004200c420e8d2d01261fb2019c6150c22003467681f710b622bc03d86150c22003467681f710a62064015803518e6008430993651946026c3f28041186e04ec69a80e509aa00ca006c0a9006a31cc17b82fb1a2a0dec01c8cbb00b210649b28ca301e21c5c0068cd7037e10849bb40f18062308c308860f0a9e1de415083171a7a201c43f4059807232ec17b8d15006a31cc01080310c2a184c30885030a4a34a401684191a4a0fec45388ad1136220402c84d51a6a049409d8311194630dc05b80410fc900e617e8d23006a31cc01080f101e600e401680bc81e7054c0ac8501194500e601c8031216103c601a8c73004200c429185251a7234a40b3802d007242c2074cc230412085c1078ced1a7a335c17d82ff0a2502a60548cbb083a182c69640a9899a02a44498059006502a6266803518e6207c0728ca3006602a40c192a31a524d9428186130c221bec02c40e5806249c2068d271194501ee30986110a0614941fd8d2880bf082c03d40598c26183c1ee40359846185430986110c1e034402f8cbb026e34d401a906900b204cc26684f119da30dc69281f708a6214c44d83de806b034401a8d150062308c30a86130c22183c15f80e519da07dc4298851113621e418a877901d2133427880eb87ba3492074c68501be153a072c035091a034402f8cbb080a34e405081371a6a308c08f8ca305fa0bfc0df8d2303de4f740b980c9026614742658c37104a0f2c1e48c591a5211c469240d1806a02c668a821700f7108469e405f9846185430986110c1e017c83484cd09e2349402c8ced03ee214c44d83dc80b30bec17f805880bf00d468a803118460afc06483110d0a21f40a98841036e00e60498096806b308c32d82f505e20bdc17c80df00b24a1c3124031984618543088039006232ec07580f301e203946398d311a2a322c17882f705f20164676926d0c2a183c03d4031806a00e430a8611006234c407780e901ea31cc6458d15023e0bdc6518ced03ee214c401805e80f70afc16f80b080bf04dc0998d35186e010402f88f508a2349420b8d2c80671064692403180f6322c0718c73006600c430a8613023e04cc20c841d194630dc6928d2d013e01049ef93748163076466b407b806a00e430a861100f6054c0c1818b0312)) (q (ReplayFast.packedGroup 6 0x4e7c204839715f60d9c8288b150e7653dc571800100ee2c32000c3970812033c007800115de0d543ec8b2880030004007c409019e1f6420483670b2e4e6ca549051273e0e5c00287ad034e0284021800f135229020d3c40929ee2db4050c38b241d0006a7b840900022cc41aa848516d9000620480cf000a00045058355175d0006a9186890b2e0d9c3dd87170ae603dc9cd82ab0d3e102406787a320a20874aa38001065a1f6444590cb21ce442c0508681034e407422589fc834f2e141aa8c0a81430d9c2cb939b2952102406790510d961b9c37591df01260dbc53d40638f46414416b8409184a018c5988b8116e6282c5c28429043a2f0c8c081d70b46069c5bd86c32129018e2048c2520a20b5c36481b700c628944328a1480c71e8c828821d00c61b243d184091762080c307953901421fc43ec8b9f14fa2f14a5589a280c71b248288409102a2fac04e86110dfa2ff43ec94ef00c506de6128b51069228045ad85a7085a1f4c85d41af894628320d4d08f0ae9069e2d98a328053038c01441a59fee182c79c419f8256019a014c029004244c20cac2b727b1063e5f98023180d063655e89750b7a170455b90f31549062e14893b90525062611282650d0e137a0c3c70f1ea60b3c7d341619fa639fc1658fb6814f36f45c48dbb02c2029a0c1c97317bd05de542836516dd05ce0b98b7f0b4a2de20b9c5ad0b4e2f220b8d117083e42920b3c9110ded057e85f8837148905669f08501028d05561fa87630161045e2ee85c7127a249c83c81690a2d040618f836301a103fe09887c4810f03fc0438d9281ff38140468d7681eb1c642b840f389b2480a045c065011500be266802e81e315fc36640eb8b3e0752005c6c90015025e032809681d3122c215409187160242072c437256d03861c5872881a70e3c3aa40d18776006c1de40bd84be1442058c5a7136502b62628a2c8153152c48f40a18f421e1204bc59b08c902463d3840c811f152419c40898112180c2ff8f1881133c743058fc680db051c67b8150807730340118bf8807312f43ea87dc80370ed41db83af036200ec855801b206a08fc426874d0ee200e436f818d012229dc02580ab28ca01b43ef87e1164e2fd44198b9480db227c024cbf1164620cc5c84039875e00ec1db87c280370edc1d78045219e023c1db803b058e1d1483483af23ea0634036803921561d0c9e786df0d26168c82b80450eca0ed4024825519ba0a9c00d8019120e018405583f127124d0c5ff94650846125c4a0865506e626149e28a7914ae2ecc538406d876e0ebc01d90ab058e1d0c9e786df0d261d1482b80450eca47d42048779011e0ed4867825519ba0a9c0c690690156006c4b8890700c251942a583f102762cd43cb819a80730edc1d7803b21560b1c3a193cf0dbe1a4c3a29057008a1d948fa8409011e0ed401c90cf19ba0a9c0c680ab12e2241c030946502762cd43cb8fe080730ebc1db83b5011e01143b5925f219e4594834809f007100ee1d783b7011e025c204804503721de41da829b00f600ec3b5872524be433c8b2906900c2026404f803917fe09342ff85f3054a01b41438593268202840548c1f180e257c51e8885164a13a43c08e4f1bee259404482da81531f541bb8b22814318dc3438630813f4b7c2aa82ee8133249456a403b876e0114204808f076a0ebc14d87df0fb21dac39290cf16562b6c8b2906900c202641528555151e337401d40998fbe1f6456d876b0732290c5ff86ef0946034c51b83eb1819025e04783b50536024e2509051000a43649cf8097072a033c3ec899b09522db460580931789025e3f087d715aa301c4cd8a3d16d22f04049c21d0c35023e0478747076a0edc1d78aab06f64ac454184a0811f0edc1da8c4d03721d1c1d7905f01c20dec56594ad150606fc635808f0941024600282a6811f152ca00408b8d7e10eca65919280f701045ae406d854a017a030c41f083a1e6202fcc0f0faa1f6437940598fb21f7c60c404b98a646d2024d1b7058d011613087190e3e342a020c7d70faa1f64067840913a100f63ec87f680770dcc01cc9bf09ed00d63888302806719ac3cc4031850e01fa015c7690f2900962a591ea801b0a148709421003209c406540078d6e0fbc88b859b083e42d2000c0011a4a105c0008d25000e106469840078c0a34b2000c6130c1e001c0128d31006a0f6c6398031004a34c43078613000e0f742678d35006a31cc0008c8b0c2204ac651809f026e32ec0068033268e20ac0154033882234a2012c025012d0036000800d191500960128c73000e184c30783dd07b613542278d35186e04ec3058cba804b184c307800707b6009404b40319a5a0096227844d186e050469a400d82aa05740b08ca318b24ecc69c40078002322c4498025001a34c40038cbb0062226441088a50c26184420e8d2d006631642098d2926c20fe469c8469113a19c46514033801a34c444c88a5017a184c308846d07f100c60008c8b005200c40aa815d02be328c62c8d2312ae3404048803b0426081c68a82f319d900360038cbb1126207c0008c8b001a31cc04c84d3278500ae2868176801b22640038cbb001a328c0038cbb025617f469a400d90420004645803102aa4952003c899004a00ac0038d3109a600346394007883a34b401584cd1132229401280011916) (ReplayFast.packedGroup 6 0x215c4e9838901a206e41b190ed147a0a6c35891db126624c48858243110a1d0c249802b17da0e8c0c141b78afa1ce444f831f0fbe1f545c98995071652ac85580d116f22e2c1b18763141219ec8ed419f8afa0d0c44f831f0fbe1f542d38793036e274c603839d0e86124c0cf802b17bd06de1a1842d0f260c7c1c590ab01a2067c0db94ab00561d0c4e041b797ae0d8c50d86b123b627d4495419f86861b5c155873905c654443f88363126a476c51a41998afa44d20c7c59105d20ae416e4101913e063c1c58100831f1f7c3ea821f15aa318c2c4857d16d21ad45f9418d8c2220d20bfc6110d9e02720bcc1d30d5a1cf44458889221621cc89094db10620b4c076817e82e749ac174416785560ddc194415f895e1d7430888d513c9053e0e988a310e6305a079c3ff045a5272078c6c90332059a077c76b074902c62438da11f5d028632b84ee80031f7c3f0800101422c9ca5380ee8143028407787e100021b143658c152a062a2a050c0ef0fc2000405092e529560e445ca8be1009a42ac24f8c1502f206e40588bf50baa513c4fb40b18ec602c42fd847281431e8c07787e100022754078874d109a08fc2d186df0db22a2c5ca8c15043e02845fa85cd17c205e43328c6516d61ad451f40f186e608fc54540ef8fc2000457940eb8e7e45c206dc37701a703f42dd40b39fce239c157402f863600ba057c727056e02bc9eb40a18142222c46e85628143087c13d409b8d7e01941b1814d0036118c5ab94ca812703248ea82c509f1022612882a680ef001425040638252067a002c0010fae001202dd17900cd00be1c380d0800b00043f0806300b600bc11a800100ee492c592836720a22b540028a3d068208741558bc1031e301c4428597016623a4479904510c621dc19689fd029e0b4a03bc06300b600bc11a8001164a2b5400283670d2e167439982ab147a11746038885043a0d040448bf30a8a01dc07b80b51875022656a8a3d068222142bd835680ef1d2c25d854509fe03dc1e8832d295e18a2031c05b005e00041b080770112301c9cf8bc102de0c6c24685850a86018a044c05b00ee0d84017800125d252249e0857717822fcc0b787310a8610a405a8b7d007e16ac3a889d280c702d40e480f280b74e7c628802f00b60d9c8288005046a000404487e10af610a403185430126026ca2d916c80c72be45578a131342018c24a409b8aa2150c256809322da102c06d818d03a65112049cac5069e2c4c27e89c0811300bc02d836720a210240028449046a000497294ab072206e4253854f29fa44b42d187e1245a018c8b68ac505020d3a031caf9155e0d04509405b800a4e7c02d802f046a00041c5884d047e483c36186df04061f84585884316fe1e8c459405b80b600041b3859720a21f845f4405b87160daa017c02f29ee00041b390510fc22d62017c235005e53dc00087e115c1010e1c580d0805f53dc031805b16d20014031805b140a2d541b380010112263c0dc8043005e0d22021c65d000a28142ce900f15460aac021834101ee53a44aa402f83720d9c20484cd005e1d440758aec81131cbc07e85ab00862a8c807834902de12b42bc8543016a4c2a02dd4f7273e0d24000854300b64b94a5594f100ee09f45af8b4f23862cbc0b9938c80b753dc0028b1d21e6504403b89ff169e26245978a570d5a016a03bc7e10001018e050800129ee11da021c2ab0ee608741a094b0801f442c873860f043a0d0480e91df224227f4374844b29b1000620480cf000a0d9c8288093013607ac2048395001e00049cf94f700c6080c5a88a2517d608741a0804305362862031c40901360d9c828939f29ee1f6403180d309e9018e007840901360e540448341043a018c155807700024e7ca7b8c2506ce414497290f301de03ac214815e80c710240078001273e0d9c00294f7159e018a069c02f181502261b3905108124e7c04d80d3000253dc61280050112280204dc40906ce41449cf800529ee48640678683036e026c5008a15069e128c39d8bc301e2168c2d48a0f212a29020dbc409019e00043ec8c5117ed026e20480cf00020d9c828939f29ee026c5d680ee834f1cec11440ef9316268c4e18429094620a48c08bc3132e26bc87981e08137102406794f7013631443ec8b6c8137003c07e939f29ee10242d58001184a099c3f880cf01260d9c828842901362f0c628949518160dc429b409b88122ec4a618c510d8e2f12049c0770812003c9cf8367000a04dc049809b142a0d04131839481371024a7b800506ce4144000800f00ee04dc0dc809301360e5c0778395107e0d045008a250b56192a077c077026e05ba04dc34f068205bc1ca409380ee04dc0b78409019e0d9c00d807720a20014a7b809314a6108404d86050dea3e0a04dc40906ce4144067801b29ee00149cf80770126294c33681eb0fb204ec007800100c63e0448986db109a2902049c125026e04ec25384170822107420f81eb0136215c049409b8de23d847398ed91f823f0c7e88da9041a03bc04d802d09a6230a03bc001273e53dc2048c25001e0d9c8288397000a52a406780d300ee006c0dc81a71f0a1bd43788fc7083e3f520d3d547107e28045128a150c9a0d3a03bcc2520a201dcaa38a01144a022650a8229069d01de044841d0ad1010e0e983bf1e820dc43788ffe801f)))) (q (q (q (ReplayFast.packedGroup 6 0xeb40ea81e98bae01da0eac31f037207541d681b103d107ae09d939883d3000403b804b113e0ae4a3294a700910756a0881cf863e01da0bfcadd258903c667d93fa8087010c11e40d586760bb2059c4ab20090136021804d047902862c886ff191a04a422d404d8fb208d2021c24d046a000412a8043009a18e404ec765071602aa021c255008608d4376800104ba53bc11c86110e4a002411d8241043e0272021d4ef046a000405990f303d603c40e780a10d1a090412a825d0086075410d86a7047205fc06a40f1846a02cc87981eb093e095412e804303aa086c353860f29de08e432b80f101a902ce11a804d04ce010c0ea80010bea07a442b81eb0142073c05982390db242ac7c383710be208ea050c23500021d0ca004043846a000412a825d00861c6439587470e8a1d0c16881e90482073c11d860f0d42087c04e82670142215c0f540a185561e8c11a80a1049b53bc11c409d846a095412e86cb21e607ac04e80d5a8c60932021c235000243a411a800104c603543c7804284c708d4a00800084ab08d482b87e104a907ae13187df132900ce01981ea821f2b240878a5485e3489c83441a592520692177c59119350bb604c87df0fb207ba175c4ab0ec2171c07542e7855a1dac18f928721de06de0db830685c737b46688e1c85bf11a4135807f29150b763b1867a85b30c7c06842d78242048c55040ab863e098405590ce85a30e141a5422d86a641fa057c11309824f742b680af03fa08b4348872c83af1f7c0eb419180f616ac5f94135832204d409b81b9023e0b4416b87a723ea1d94068807506421e34271833285af0b4409981b9026e04d400d81910832034419087890f1a153419987a916a60b3e46c82ce85a3047c09b854f09e6138c03b81b9290e2c720c8c38b0321063e07e857b031d0b2644f81fa832306e408f813702660eb400d81910592236420c82cf883a108402b83f709c20b1e5b487d503c106461d68499058e0642164d35b0ade0b1e4c9854e858b1f543ef800316490a36146820d0faa2a22161c7d5041d056e0ad86951dad001600288f080b3001402c4183800a060a02fc00500bd00f6002803c8133001404c403b800a00ea025c005009500e6002803880db00140364049800a012203dc00500f50b060028434857b0014379425b800a096a0bdc00502f50ae60028a76856f00144ed42b1800a2872157c005102105d60028174855300143d842a3800a275a150c00507c10a6600287c8852700145e54291800a28da146c0050d3505de0028176850b00144c34283800a303a140c0052a6d09fe00294e284fb0014a04427b800a2cd213cc00512c509d6002895884e700146064271800a2582136c00514e9099e00289b084cb00145784263800a266212ec00512d9095600289d4849b00144dd4249800a2b4a122c005178d090600289a4847b00144ec423b800a260a11cc005139508d600289d0845300145474223800a2f9210cc0051655085e0028c18842b00145ee4213800a3012107c005172108360028a86841700145cc4207800a2dba102c005183d080e0028a4283f7001459141f9800a2fe20fbc00517e107d60028c1083e300144ad41ef800a2b6a0f4c00512f1079600285a083c300145b341d9800a296a0ebc00515c90756002896883a3001451d41cf800a27120e4c005162d07160028bbe8387001457e41bb800a0a6459541a981ba13042ba8509035106de17a93e106f506be1e693da833f00145388a5f14ce2a1c4b5837514ad061e0c3831883330014a00920b0e8600ea0c7cee718523b8a0aac155031e365411c8d8c831f090411e8f4282ab3d5c7bf823b1b45053e517847a828b074c39e88ee820338446fc82c91c29023e0d789fb093e27fa003c33f01a1000e3ef821f04d60c8c44f876b063e000c0a98373000e0e2c3a690ab01a2168c19f8199011e32a4874854b01560b0a047c84d0d060c7c1c580d1033e42ac3a687a70ed619543e1808f28021d0c01a841f18d62074055801b027251940e285ea811f1e2c160400987161e9c18f876b011d001e001837302a6227c18f87df0faa087c3d6800901321ce4155834324120a344448bf3028a060c0aa8bc105d21d1425d82b7031e234408085770b1228f40a793dd16d2301c00385e6831f40b4357864316d10556155889f0fbe1f542c3943318c6304c249902c828b1f7c3d68099113e1f549098bc10b0e318c0a2902c8013227c3b591e10842206a001c89f0fbe1f540c7800300122eb456a40098fbe1eb442689df10ae52ac361819f154a00245f38abd02aa2ada0cfc84d01c233ac38d400393a625d43d3838b0e9a000c175418f8fbe1f5410f826b057e1ce41558343033e06dc0e181c9031e06ec4e98857132906ee44f81bb039b1d0c87481cb884250020e4c89f0fbe1f540e489df17be152ca3f41c993a6518c4d641c3913e0c7c3ef87d5092606eca7789d28377227c18f87df0faa277c1c481bb180e40b406881b906c631dc8768a3d110a21820c7c7a9113e1f7c3ea879d0386277c5f681bd0216063c5e041c3863e1dac4e989c9071606f44d0808fa41613b404787c2837b16b450841bb8b0e16243ef87d513be2da4a8f8bc0836f227c18f87df0faa2fcc4db838b1a2203420cfc34305561ce415f889f063e1f7c3ea821f0f3a1eb42be819f036e) (ReplayFast.packedGroup 6 0x528c16c831f007606e4052402da3ea1754015876514c642ac16c831f006a027401683c0805700cc9c7831f0e3200aa019c2d9006a00cc09e910280670d8c0128035067e47d42ed87a700e2148c17894a728ca1d943e686df14c61de4881813907661e640198c3f083e028c13d819b092e25040478a39130a0dcc0cf40158072010c18f80d1006a0f0404a92272802482c9d08743002a06641b18123027a467c646902f00e5005618f80d1006a0f0404a8ca900b2497c20f94010e86482c0d8876b0e4a47d4855884d20ae215c63680ab0d061a4400a801928c6106c66182a1220a04e4020832504da063c0ec404184f601241b981d7094625f40e181c904ca109c38a403980820de41bb87c101de0ac49e3803881df01041bb80e98e4a039a071c771074902ce01a83c0811b09cc10181d303dd01ce139820303de081c10589a90489016638c83c104c200ac0144035867e0a6c00d83a7076201cc695805902a602341a680b301d200f407183730ed600d414682a50462459407780f1008a433a078c2ed0ed600f40a982fb01e20814122820309fa07e407f8273055222aa07fc7430e420e92078c2ab0f461f7c51e8c13010e087435881110b0e2fcc8ed89331262442c359912103061c8460340efa5621d1c01280ee807b00f459240e386c60a9c05980e300b2054c695807307620e9c00d8061103a152c20985e709a2178a071c05902a634ac03983b101e2038c074807681e334ac03b868706c601640a983b1074e315401ac76b006a0c0401583a481d31c4c0158b52811b023419740e78fb21f540fd40e381d205b206cc36303a102c61af8248811b1f5402c8d2b00e6168c1d8829b067e02c4059808d043a0ddca5b888b2196442c4a191210fb202f602b8493042502ce695807681631f541b187d903a102361af82ec80b334ac03b8059011a0ec41d380b10a96098484240b18fb234ac1b187d503a21e7c03985a307620e9c0c1876106be0bb41a681fb0e460aac106876b032a08c40fa80b10f3203d487484ed24be433c395808700c2104c62a828901b206f421e820e8163006c32a88ab0cd6084a02cc08d007734ac05880590fbe0d8c101835f1a560ec424982730ece006c14d833f05da074c1a68219043a22ac890865510be151c27688a3048a00ec90192d1040d02c602c83b1092634ac00d8205180e0d8c51e835f05da0d341628b25051a44ec455405986be01646958363147a08143ce8bed00e6006c1768739069a2c9410e82ab01622fcc2e785d302162f7c5c981bd010e16342c8854d0a3502c610287390d6215f48ed8933133e2e4c2ec82dd17bd0166695807307620a6c19f80b100b21f7c1b18203069a0d7c10c82ed0f46087415580b303f202f4015911d01ab1d0c01d40bd85561f7c101821d0f461b143088223095e04741398743017a0914321877f052102f625787630c2215e439f86b3031a211c42f8207118a090c35b8483232d02ce3ef85a30b9e174c085822304161ffc2129371048a1cfc0de40b18d461a9c1b18202811b34ac03d40738e9a02c404683b1074e006c039807b00ee14043b5816309660e9401a8031050e4cec62a80790db6095c14b407381620ec41d3801b00f601dc0b28301219e4ac40cb812905da01cc6e480a710760b342fb87c68163006c05880ff083a04c410881a48163006c1d381ab076234341438077008a43ba046c08d00360cac1d8841f0f3201da04ac0290a960ea40dc813d0272048c04a941125a61074a3290f30ede01fc29187cd187e02c414285ff193902c60b582b8812b00a4046c54b00ed01d64de8190805300a402580750246034203ac0290096034400d808d0a9e1064210802d005206e4025813d0272151c03a8c8d059d0236016854d00ed00b60168123009600a4068402d805a10640148135009603440dc813d066a03c2016c0290372012c2a791f5084203442a3813d024601d2014c38b0043013c01481b9009600b401088d9039e264ca8e402d826a013c0ea802906fe0ea41b881b90036012c2f185e705de10742098421083201ec2a3919f191a04ec0588a5300be1ae4536825f03ce00549b34021811a04d402781d506fe0ea400d804b1f5239a47bd802108261534210841d1f6213845e78fb505da017c0168087012a08dc05c907a811b04d402781d500520dfc1d483710372006c0258421083a10642a6854700f602346468595027602c45298bb505960bb2058c183010e12ac16382ed0b621cfc05885e708022fb43088763017a08145928343055602ca05ec5b10faa096c8b881ba816354742758ac109360b0a046c5e311b20554046813b03ca0fac282805f056602f2046c17502c20bb2043cbc10faa071202bcbed035a0812014c38708420614014804f871601da014c13502de0e2c9b2812502420dfc1d4801b009643a43a1841d028611fc209841900ae32b406a8b9b009e26340a48467176a023407180290a561fe45ff84d5100a4e14080404f84be0b1c02f80b1009e021c073864683ab012c1d484210b1d073e45c88668097107402541558bc62364270404b839e0ecc11f804a81e3528c3e6869126e1012e18f81d5026a10840dc801b075a153c000807700960ae420c884d294a1dc43d38857294e1a0c34880f109760b248a4937106e6048416b82d502aa023c1dc41d5863e)) (q (ReplayFast.packedGroup 6 0x712020c01300ee01041248013040a08542d78761002207b401d820d063e01140fd872304ee036c0e8829b046a0e242f44045a13248fc280806e80832eb410a84af0aa2004c1028761002207b401d820d046a01741bc81fb022e243480781748027004c58e801303ee4b94107842d042a0e2c2d2802d0a7e033c020816f201e02d40e281750e622df2020d4a703f6004c0fb92e5041e08541c587a1005a033c12482930e66057c140401387161dc400881ed042a4d2c10780130baa4a3c0fa822d289e0782009c03b041a0e2c3b8934b041e08d40358215005a14fca5381fb05be0dcc014854f083a164403f82e28023085400882050ee20e2c0708249005a033c29f873310ae21343a68281041e1a442d194a703f61e8c149815f060a07dc0e2945d26e2433415a81fb0e320e2c10a87712696083c2d6802d0a7e1e9c01d820d046a0b7c035837300521074071807f05c204246f6856718822f52008c2150b5e00441af82e708dd004600882150ec21e7c01d820d0492004c02081fb04d20aac347893d0d660af40e283ed08dd01060099099272e4684022868b04661c449f540138492004431c803b041a0854109801303f60dfc84c9397121e468411a81d1055e19b40e0837903a63d9a009c7610f3e09a4155893f127a181c359860101ee071425781f70b1a4dc4a1181e0802308543b0803b041a07d43ba8011071252b4124909903f609a4155868f127a181c15e80f700261c6402082130c0212bc25581f70c6a0712020c6670ca2103c9704013842a1d8401d820d002207d43ba8389295a42640fd82490556181c07b8269127a41e418590ef019a033c75481c50c6a42b40fb401183ea1dd400882ad063652b402081b6802307d43ba804503f600ec106823506f208543b087c104920aac069860703ee03dc17782490026003411a803b041a0de410a81f50eea01140fd80d303ee1d8434782bd067e0aac30380fb01f248e449e9079127e230436a879f04ea07c40e284ab0e7e03ac2df84b10c2a084c0088c47115e078482391c907f1004e11a81f50eea01140fd82150ec200ec10682ab0c0e03ec07c80f706f2034c0fb9239127a1b543e0879f04ea07c417781c509561cfc07584b10c2a33c43f5885924b6004c682801b197d01161bf82b5219a48fa01dc215070e00ec11a8045049208fc102806103f60ddc027806703ea4cf494181d10caa3ffc109939d00ed019e11a83770b8e09240d6893b204652dc0e880d9044a0a940c58188809f08fc102803b046a01840fd8377009e1ea410a85c7008a09241c381ed040207f40fa825b0c2206b412982eb1276083c0e290230dc610fc17794b703a20364152814f00c704841df4061a152013e10a803b046a08fc1028045049207dc06d93c703f5011618d838701a2010615f80b0807700ec1c3803d863e06e401c403b847e01da002c0052359009e24f876f0fa21b84106806b1c460dcca5381fa801b00343a3838b00ee072c5f1400d8712003200fc0e700790066162828c802748e449f88690daa0aac9238606801b013c00683ab074e006c02280411e2200ec009801905fa3c041048d87028e255c6f58083004e390c076801f0ef2419a022c019074e006c00981470a0200ea020c3a7001a0eac304860b00c2152c7e2403b80320e9c00d8013028e255c0a8800d00760e2c1d589cd0ace178c281911d00da112403080410c160f9a020ce431b0e37ac748938316ee035a009c019001a00ec1c583a7003601040228063021e056c0a6828b00f2178c00985910195018e00c83a70756006c095806700360e2c022842100c5019e3cc854d0e3901161d5911d0082003401d83a700360e1c0659291002601e40874019801a00ec1d3801b234e0064093810f008341a490993e0803300641c582ed001a00ec02291a7074e0eac00d833d00e2019c0208073059a36fc0ab8e3c80e737dc0ab8eca80e30cf45468e39059a31ec0ae8df680cf152c2804045870e0222020ce0f1da9006600d83ab074e0034030912c801b0dfc02082a500760e2c1d383ab00361dac1768045003215342a5842101ea151c03880730bce019c0d08413060e50d40064073a93e01e4209815900e6023a038c38b0082011400c854b08420eac2a382ed083a01c2039d291025901c6032825107160e9c1d5801b00e632340938085017d019e38e859500d90066022838b00820a941d383ab003650049058ca900321054054853320d2019c35a806c80cf19a4128824b04c21ea420a80a90a66172c17e80dd0dca071c847842e80330e2c02082a5280232a4905804505da00ec1d383ab0036019c2ca841f082a19a404a807304c21dac0ac897123ca03044da933b0032124406585e700e10256128862d012901ce0a0808503e501161c58041054a0e9c1d5801b00e60114a00920b19524e84334841508360274299852d20d20374a4181e505821afc0328460813b019c0f286bf00ca030c04ac159018101161c582ed00820a943b5803b074e0eac00d854d0a96178c20980450842025483480cb2522004c0c94095811e14040ac814b00ca0792047c30700e24cec0ff867700fd01ce1d5806080e3372416580a680830e2c02f8041064603a2021d185022a05f4496404187160dfc141403b871601ea01cc0b301a100ce2cd8170805b00ac3b287c1005a) (ReplayFast.packedGroup 6 0xdc043402f8062227a00bc007002e00bc019c391005a227a017c0070faa005c0179099164900be0038323002e06e444f82c5051a0e340204017800e00dc00b832300660d7c162802f051901261af90390e3e0c84162828d2a1603440ea91e08067004c01b80070b0e005c01d8ad500062a240198bf30f520aac1a1873700920dc40278a3d043a0c24498892b208a0cb407b805116d2467c95781a317be0804a198bec80a3005c10e800706860aac2c38737061224ac822832d01ee24c44998013006e00ec0018a8900662fcc4078c0700ee4e745f6861128662f7c8178e371725013e1b182a5044a01dc1df84df0ed60c7c099813b0316027c0c34049802600dc0038587002e00ec0018a8900662fcc155834312be257439b87ef036a22f451e91cb16d21abc2c5807d18c624cc49880f701f203ec33c8221116e01245ef902f17262b042da92cf206e115c9d183c527be1a62024c013006e001c00b800315120aaca19933d17d900ee01b807a802f00dc03d80370092001c2c3803b272e01740098ad5147a476c49588d7002e48fca258bf28093046403a4043801a0f0a01ec7690e861e5201dc01f006f001c018886c806703f40888343055619d4339832d106e4fc2018c38b0059009e1c8802c802f0d3402140138faa001a008d11700220fbc2cd80168023004481591170026078c1f780070842107c2cd845f0266049c09f92a1004e17e2008c0c520560774008402b870a00b2013c25906860d144f540138b36004a00ec89f000d004e88b83ef0026005e21084f8802740ac0ef80c7087605c2008c43b0065001e008802b000e00c43a7911708424562003c01303ee00740fd8027046a03f400b81c502ea001c9034031804e08d400981f7003a07ec0f08a7d000f001c1b8801303ee1fc40ce838b040900ae1098027046a00740fd801303ee004413a81f100560814018820d036600ea018c39f000d00ae0038371002607dc00e81fb004e08d407e8633038a1f04008921300ed009e1c48007800e0044a2b802b00ed001e00e81fb002208d4003837706e600dc1024007846a00ac008800700ee1dbc00885d7041e00740fd801303ee140c13a8a6303020832003c03d046a00ac00b8011000e00c403b85d7041e107402480271fc50126008802b00ee175c10785230a3e1a743058f22806300ac008803103d2083a018c049007a004c0fb801d03f608d407e802b019e005c0088469228e107414780510062448c76f8ca71db60a7c2098521056e108435b865304fa3b82024c007067e0efa003c03d0096001a01ec235003a07ec0098011007a08143b785d714c6083c10680490c120244a45403d88de00ae00e81fb002607dc008802b040a00f411a80fd06ee18cc90981c480830c7c01c401da94e007201bd41104190076102801303ee0d3484c8235006e06743f8801700220dfc90f923f02fe4b7402a80f7021a1c5c319866f003a07140f083e301ca166c2088c9e806f0de41c9820c802f004c0fb8017046a09fc2d3820525ca083a00bc01303ee00442e085c300760812009c037040a005c0098235002216d401d4037802e004c2db8234802f004405d8249002e00dc2b380f70b96083c0208013046a013c106915b00d604540fd85d100ee180c304854b1c5d013e13580110176092401b8041040a004c11a811503f60ddc155804f03a20af4a5b821d0fae432c0bc807712860c7c05e404f870e0d8c1528063031100de00b8013006e05ec8c140378022005c2e58041002617940f08041040a004400b85cb041e1b4c009823503f600dc10683770176092424481d1009e24fc460903700d208941c380d9054a4b8c14a83bf0d2207aa027c20506ee4cf402b40378022004c11a8041040a07ec1bb80170b96083c369879f098201ac10f8077063e467c0f09037120a230449f80bc802f00dc1078041040a004c11a804f041a005c0fd82bb02360dfc0404017802202ec12482ab002608d401b820f009e083403584c100a615d407b85c9002d014e3d486890d2210e42648053056e38aa027c0110026013c2608575088a1a443448777070e06a407980ac809f004405d82490082081401b820f002608d4260804f03a204540fd83770912005a027d397002608d4020820503f60ddc07b80110176092401b8387054a4cf40fa81ad1276408c0b3833f031204bc0574037808208140098235002240bc818803701ee07d4027820d00c207ec1bb81ad1276408c05d824902ce0cfc15e8387054a04bc0c44061aa260042027c011205e03dc00982350082081401b81f50ebe48e449d9023009e04540fd404f80820814009823506f2004413780bb0491010600890f3002600443b785cd2356083411a84c1041e01ac914949f094e0adca7f403ba1e6083a00bd22903c1004e008810b28a2042c00885cf002e08143eb80cf0ed206e41c4831f01be041a008c215002608143b0801103da00ec10685af008207dca4881fb053209a410f8277124e24f449d829b20f2408c02782490e4644f406c836d01ee081410a85af0ec208d4177816921360712027c013040a00ec10682150ec216bc02081f7292207ec134893d20f200440f6892700d21ea4807871b175a0714a1081bf046a411c518806b07e606bc10794350db6107c248404585d201da020c215008214e429d853f2416))) (q (q (ReplayFast.packedGroup 5 0xb600382168057001c1054029800e080a010c00703f1007600381ee802b152400a40198032416c38d401b800e12ec00d80a0800f001c001401b884200043a290e880330d7c17340158b2a1634127811302e5004e3a3874501a9003e00484a3000e08643528001002a23b400d801d063e007c00c803906be080c1c381ef001e08a400982730d961d0c4ee86f6803b00a4025803d0a920074122401b802a439c00080070012482c6549401048a19543a1906d04e500560008015067e00ac00d88e511ba00040038009094608640d881b9002229f40fc94a1041616d401085390a920a8c30640218012001c00d821911ba06e40088a7d03f2528410584270002128c18f8009223a00f43cc82a3048a09cc32a87408037005419f88c90002001c004822305b20c7c0e6801f04e60084804920b0489005600080070036091400a921324160c7c014801e802b001c10c801b048a403c0f7800111160d8c01a80148037222c00080070432006c1af8363006a07bc00ac20325760dc448b8014803700242c288c9000e009c13981a7201207e4111802d0036528410584a724761954529402d800200ae18f801e804f0734000401d916e439c139906d07021954154921d04150026001801d0012001c103401d8fb2000a00cc363003d005e0018725000100362bb918902ed00162cd806506c600141d08017018a00b40068096800b0d8c2cd8065003630f404d82270456001200bc3630e8a166c2a683e900b5004e101829d0451004602680098fbe000a003c38b005a0002002c745024a047c613802909f5000e01b8003000e002444f4003800e0074002857d0005001600b8087000e001400983450686004404c80c9009201da002c007000a02641a393970021001600b8005010d002601380088027004c5924011802628f2001c013002e2f04003802f0006054c00e855100ea004c00880171782001c5ef85e300321ecc803892b058e235c822859b08fa3f4c1a68b248033005c0098bc1000e1ce48078ad48023004c00386af0d520042001c003003200ea00fc04301a1006600b8007295600bc04340038032007c4bf80070faa274c44f800320ae25aa00fc019000e00ac44f4019803200cc0034019803a154401f8183213206e400b8087000e227c3a287d5003a15f400f8019071a47b40188039147a2b5402f830d0e720aac4dc90070023005c5e08b690022301a018c32106be46c438f80c905ca259c2a682b30c5e024a015c02b00f500be90993b6803b00bc00e800700624772017c007005e00dc02280410032001a022c037000e0e1c44f82d9063e0ba401a805880830ad40224037802e) (ReplayFast.packedGroup 4 0x740038029001200c4013802f09560474016821d007a187c01f82ab0f46001439e86a10c1e00ec0008779114621cc8ef82d31062195432f80b701720b6c941831729b600cc43c885d0d9620b482287f32982523c0238102800f1f7c3ec800500421ad400740058fbe1f6400e80270002008c0038029002e001400740078fbe1f640038017005d001e01387d900021f7c2a8800705560d0400588a310e6477c4188655061a15344f9400b8fbe1f64191800f08920d0410e82ab004e074c350885f111222a412394db25764694522810526e5002601387df0fb200040048021000e002c00b802f001a007401182ab000a166c2a484b9251200a401e9179016a0f440a2400d804a0002005c7df0fb2005c0074009804e1f7c3ec80150012003c9e3834d2132045432c892d2a2600cc0068011006a168c015806b07ae002a00ad2af01ee1f7c3ec822f005e009c350861f007600dc00087790176005400e86b5006a0aac014803d007e087461d832d0172222c444910b10e6090ca6d90dd1061009e3ef87d9004e00e200fc16f063604dc00f401386d20c840ed8c4d0115001e0038012801b001c006403f800e0232011c007004500f600382828077001c13c4039800e09ca01bc00704e100d600382448067001c1144031800e088a017c0070431)) (q (ReplayFast.packedGroup 2 0x1f643ef80270c3e0024002835f002e003c00c801f0025001600b87d90fbe001401080090002003c00380352a3e006a003c7df0fb200bc0038029043a00f4013861f007e003c0028021003a002401886a109560474016800b10be2224454824325764694019829b06e203dc36e888f0d164a92005c7d90fbe) (ReplayFast.packedGroup 0 0x30002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28431 : (runProg 6 (evenMask 217) (s28431,get4 s28431 0) p28431).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 30] [48] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h48 h64 h78 h91 h96 h100 h112 h120
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u67 := (R u100 (R u68 Z163 68) 100)
  have u66 := (R u100 (R u68 Z167 68) 100)
  have u72 := (R u100 (R u68 Z170 68) 100)
  have u76 := (R u100 (R u68 Z172 68) 100)
  have u84 := (R u100 (R u68 Z173 68) 100)
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s28431 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3372,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u91 Z961 91),Z5135,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u100 Z1797 100),Z5856,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u48 Z2469 48),Z6964,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨(R Z333 u67 67),Z3586,(R Z333 u67 67),(R Z333 u67 67)⟩,⟨Z1157,Z5304,Z1157,Z1157⟩,⟨Z2012,Z6162,Z2012,Z2012⟩,⟨(R u53 Z2736 53),Z7168,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z619,Z3800,Z619,Z619⟩,⟨(R u91 Z1388 91),Z5551,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2188,Z6453,Z2188,Z2188⟩,⟨(R u57 Z2918 57),Z7413,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z731,Z4976,Z731,Z731⟩,⟨(R u96 Z1581 96),Z5729,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2354,Z6775,Z2354,Z2354⟩,⟨(R u64 Z3071 64),Z7646,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3422,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1041 53),Z5166,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u100 (R u68 Z1864 68) 100),Z5872,(R u100 (R u68 Z1864 68) 100),(R u100 (R u68 Z1864 68) 100)⟩,⟨Z2573,Z7005,Z2573,Z2573⟩⟩,⟨⟨(R u65 Z415 65),Z3639,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1207 u32 32),Z5361,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u48 Z2039 48),Z6246,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u53 Z2754 53),Z7213,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u78 Z680 78),Z3854,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u96 Z1433 96),(R Z5581 u120 120),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2221,Z6526,Z2221,Z2221⟩,⟨(R u121 Z2939 121),Z7453,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z750,(R Z5017 u120 120),Z750,Z750⟩,⟨(R u91 Z1598 91),Z5760,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2395 u112 112),Z6835,(R Z2395 u112 112),(R Z2395 u112 112)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7685,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3471,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1093,Z5191,Z1093,Z1093⟩,⟨(R u117 Z1913 117),Z6006,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2622,Z7071,Z2622,Z2622⟩⟩,⟨⟨(R Z466 u14 14),Z3684,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1291,Z5396,Z1291,Z1291⟩,⟨(R u121 Z2121 121),Z6316,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2805 u120 120),Z7297,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u78 Z696 78),Z3885,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1505,Z5671,Z1505,Z1505⟩,⟨(R u48 Z2249 48),Z6570,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u121 Z2973 121),Z7502,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u65 Z843 65),(R Z5043 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5785 u120 120),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2416,Z6896,Z2416,Z2416⟩,⟨Z3211,Z7746,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u78 Z262 78),Z3531,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1124,Z5265,Z1124,Z1124⟩,⟨Z1973,Z6074,Z1973,Z1973⟩,⟨(R Z2690 u36 36),Z7116,(R Z2690 u36 36),(R Z2690 u36 36)⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),Z3741,(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1329,(R Z5528 u120 120),Z1329,Z1329⟩,⟨Z2163,Z6378,Z2163,Z2163⟩,⟨(R u117 Z2847 117),Z7368,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z712,Z4729,Z712,Z712⟩,⟨(R u96 Z1539 96),Z5699,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2320,Z6654,Z2320,Z2320⟩,⟨(R u57 Z3011 57),Z7529,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z908,(R Z5069 u120 120),Z908,Z908⟩,⟨(R Z1738 u36 36),Z5814,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R Z2449 u112 112),Z6929,(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨(R u64 (R u48 Z3281 48) 64),Z7783,(R u64 (R u48 Z3281 48) 64),(R u64 (R u48 Z3281 48) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3378,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z978 4),(R Z5144 u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1805,Z5860,Z1805,Z1805⟩,⟨(R u64 (R u48 Z2473 48) 64),Z6977,(R u64 (R u48 Z2473 48) 64),(R u64 (R u48 Z2473 48) 64)⟩⟩,⟨⟨(R u4 Z341 4),Z3593,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1162,(R Z5309 u120 120),Z1162,Z1162⟩,⟨Z2021,Z6186,Z2021,Z2021⟩,⟨(R u117 Z2740 117),Z7182,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u78 Z628 78),Z3806,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u91 Z1392 91),Z5561,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2195,Z6462,Z2195,Z2195⟩,⟨(R u57 Z2926 57),Z7426,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z736,(R Z4998 u120 120),Z736,Z736⟩,⟨(R u96 (R u91 Z1585 91) 96),Z5742,(R u96 (R u91 Z1585 91) 96),(R u96 (R u91 Z1585 91) 96)⟩,⟨(R u48 Z2362 48),Z6787,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3088,Z7650,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3428,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1058 117),Z5171,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1879 53),Z5962,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2585,Z7023,Z2585,Z2585⟩⟩,⟨⟨(R u65 Z424 65),Z3645,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1235,Z5372,Z1235,Z1235⟩,⟨Z2083,Z6262,Z2083,Z2083⟩,⟨(R u53 Z2758 53),Z7245,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u78 Z684 78),Z3868,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1470,Z5585,Z1470,Z1470⟩,⟨Z2230,Z6541,Z2230,Z2230⟩,⟨(R u121 Z2945 121),Z7458,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z754,Z5021,Z754,Z754⟩,⟨(R u96 Z1635 96),Z5765,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u48 Z2404 48),Z6846,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7694,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3488,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1103,Z5207,Z1103,Z1103⟩,⟨Z1924,Z6022,Z1924,Z1924⟩,⟨Z2646,Z7079,Z2646,Z2646⟩⟩,⟨⟨(R u78 Z485 78),Z3712,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1299,Z5407,Z1299,Z1299⟩,⟨(R u121 Z2128 121),Z6334,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u53 Z2809 53),Z7304,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u78 Z700 78),Z4501,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u96 Z1527 96),Z5679,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2271,Z6594,Z2271,Z2271⟩,⟨(R u121 Z2977 121),Z7509,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z864,(R Z5047 u120 120),Z864,Z864⟩,⟨(R u65 Z1694 65),(R Z5792 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2421,Z6906,Z2421,Z2421⟩,⟨Z3257,Z7756,Z3257,Z3257⟩⟩⟩,⟨⟨⟨Z281,Z3540,Z281,Z281⟩,⟨Z1128,Z5274,Z1128,Z1128⟩,⟨Z1977,Z6094,Z1977,Z1977⟩,⟨(R u100 Z2700 100),Z7125,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u4 Z555 4),Z3775,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1337,Z5536,Z1337,Z1337⟩,⟨Z2171,Z6394,Z2171,Z2171⟩,⟨Z2866,Z7385,Z2866,Z2866⟩⟩,⟨⟨Z716,Z4919,Z716,Z716⟩,⟨(R u78 Z1543 78),(R Z5704 u120 120),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2334,Z6674,Z2334,Z2334⟩,⟨(R u121 Z3028 121),Z7553,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R Z915 u66 66),Z5080,(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R u100 Z1749 100),(R Z5824 u120 120),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u64 (R u48 Z2457 48) 64),Z6935,(R u64 (R u48 Z2457 48) 64),(R u64 (R u48 Z2457 48) 64)⟩,⟨Z3323,Z7788,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3385,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z986 4),Z5151,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u100 (R u68 Z1851 68) 100),(R Z5864 u120 120),(R u100 (R u68 Z1851 68) 100),(R u100 (R u68 Z1851 68) 100)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6984,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u4 Z351 4),Z3611,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1176,Z5330,Z1176,Z1176⟩,⟨Z2026,Z6210,Z2026,Z2026⟩,⟨(R u117 Z2744 117),Z7192,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u78 Z633 78),Z3826,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5572,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2207,Z6482,Z2207,Z2207⟩,⟨(R u121 Z2930 121),Z7434,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z741,Z5003,Z741,Z741⟩,⟨(R u96 Z1589 96),(R Z5748 u120 120),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u78 Z2381 78),Z6803,(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨(R Z3099 u128 128),Z7667,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3446,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u117 Z1065 117),Z5181,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1888 53),Z5978,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2607,Z7028,Z2607,Z2607⟩⟩,⟨⟨(R u65 Z431 65),Z3671,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1270 121),Z5379,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2097 57),Z6282,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u53 Z2762 53),Z7255,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u78 Z688 78),Z3876,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1479,Z5660,Z1479,Z1479⟩,⟨Z2238,Z6549,Z2238,Z2238⟩,⟨(R u57 Z2949 57),Z7476,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z758,Z5027,Z758,Z758⟩,⟨(R u96 Z1643 96),Z5776,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2408 48),Z6869,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨(R u64 Z3171 64),Z7715,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3498,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1114,Z5233,Z1114,Z1114⟩,⟨Z1939,Z6046,Z1939,Z1939⟩,⟨Z2663,Z7086,Z2663,Z2663⟩⟩,⟨⟨Z506,Z3719,Z506,Z506⟩,⟨Z1310,(R Z5412 u120 120),Z1310,Z1310⟩,⟨Z2149,Z6350,Z2149,Z2149⟩,⟨(R u53 Z2819 53),Z7338,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u78 Z704 78),Z4585,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1531,Z5684,Z1531,Z1531⟩,⟨Z2295,Z6614,Z2295,Z2295⟩,⟨(R u121 Z2981 121),Z7516,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z879,(R Z5052 u120 120),Z879,Z879⟩,⟨Z1712,(R Z5803 u120 120),Z1712,Z1712⟩,⟨Z2441,Z6911,Z2441,Z2441⟩,⟨Z3263,Z7761,Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z306,Z3563,Z306,Z306⟩,⟨Z1137,(R Z5288 u120 120),Z1137,Z1137⟩,⟨Z1995,Z6126,Z1995,Z1995⟩,⟨(R u53 Z2723 53),Z7134,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u4 Z563 4),Z3782,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 Z1370 91),Z5540,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2177,Z6413,Z2177,Z2177⟩,⟨(R u64 Z2877 64),Z7399,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨Z720,Z4938,Z720,Z720⟩,⟨Z1553,(R Z5713 u120 120),Z1553,Z1553⟩,⟨Z2345,Z6690,Z2345,Z2345⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7576,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z930,Z5087,Z930,Z930⟩,⟨(R Z1763 u66 66),(R Z5833 u120 120),(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u48 Z2461 48),Z6941,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3337,Z7812,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3413,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,Z5159,Z1023,Z1023⟩,⟨(R u100 (R u68 Z1859 68) 100),Z5868,(R u100 (R u68 Z1859 68) 100),(R u100 (R u68 Z1859 68) 100)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6996,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u1 Z389 1),Z3632,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1181,Z5352,Z1181,Z1181⟩,⟨Z2030,Z6226,Z2030,Z2030⟩,⟨(R u117 Z2749 117),Z7200,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z641,Z3835,Z641,Z641⟩,⟨(R Z1420 u32 32),(R Z5577 u120 120),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2214,Z6502,Z2214,Z2214⟩,⟨(R u121 Z2934 121),Z7447,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z746,Z5010,Z746,Z746⟩,⟨Z1594,Z5752,Z1594,Z1594⟩,⟨Z2391,Z6826,Z2391,Z2391⟩,⟨(R Z3103 u128 128),Z7676,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3465,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1087,(R Z5187 u120 120),Z1087,Z1087⟩,⟨(R u117 Z1905 117),Z5990,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2613,Z7043,Z2613,Z2613⟩⟩,⟨⟨Z456,Z3677,Z456,Z456⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5387,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u121 Z2112 121),Z6302,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u117 Z2786 117),Z7263,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u78 Z692 78),Z3881,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1497,Z5667,Z1497,Z1497⟩,⟨Z2242,Z6557,Z2242,Z2242⟩,⟨(R u57 Z2953 57),Z7483,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u96 (R u78 Z787 78) 96),Z5033,(R u96 (R u78 Z787 78) 96),(R u96 (R u78 Z787 78) 96)⟩,⟨(R u96 Z1653 96),Z5780,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2412,Z6878,Z2412,Z2412⟩,⟨(R Z3206 u128 128),Z7730,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨Z225,Z3505,Z225,Z225⟩,⟨Z1118,Z5255,Z1118,Z1118⟩,⟨Z1949,Z6061,Z1949,Z1949⟩,⟨Z2668,Z7092,Z2668,Z2668⟩⟩,⟨⟨(R u91 Z531 91),Z3735,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1319,Z5416,Z1319,Z1319⟩,⟨Z2158,Z6362,Z2158,Z2158⟩,⟨(R u117 Z2843 117),Z7360,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z708,(R Z4713 u120 120),Z708,Z708⟩,⟨Z1535,(R Z5694 u120 120),Z1535,Z1535⟩,⟨Z2310,Z6638,Z2310,Z2310⟩,⟨(R u57 Z3000 57),Z7525,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z888,Z5056,Z888,Z888⟩,⟨(R Z1734 u36 36),Z5810,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2445,Z6922,Z2445,Z2445⟩,⟨(R u64 (R u48 Z3272 48) 64),Z7770,(R u64 (R u48 Z3272 48) 64),(R u64 (R u48 Z3272 48) 64)⟩⟩⟩,⟨⟨⟨(R (R Z328 u67 67) u72 72),Z3581,(R (R Z328 u67 67) u72 72),(R (R Z328 u67 67) u72 72)⟩,⟨Z1152,(R Z5299 u120 120),Z1152,Z1152⟩,⟨Z2003,Z6142,Z2003,Z2003⟩,⟨(R u53 Z2729 53),Z7160,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z611,Z3789,Z611,Z611⟩,⟨(R u91 Z1377 91),(R Z5547 u120 120),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2184,Z6434,Z2184,Z2184⟩,⟨(R u57 Z2914 57),Z7403,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z724,Z4950,Z724,Z724⟩,⟨Z1573,(R Z5721 u120 120),Z1573,Z1573⟩,⟨(R u48 Z2349 48),Z6726,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3052,Z7633,Z3052,Z3052⟩⟩,⟨⟨(R Z942 u27 27),Z5114,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z1788 u36 36),Z5837,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u48 Z2465 48),Z6951,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3353,Z7838,Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3373,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z966 u67 67) u84 84),Z5136,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u100 Z1799 100),(R Z5857 u120 120),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u64 (R u48 Z2470 48) 64),Z6966,(R u64 (R u48 Z2470 48) 64),(R u64 (R u48 Z2470 48) 64)⟩⟩,⟨⟨(R u4 Z335 4),Z3587,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1158,Z5306,Z1158,Z1158⟩,⟨Z2014,Z6170,Z2014,Z2014⟩,⟨(R u117 Z2737 117),Z7173,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z621 u14 14),Z3801,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u91 Z1389 91),Z5554,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2189,Z6454,Z2189,Z2189⟩,⟨(R u57 Z2920 57),Z7421,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z732,Z4977,Z732,Z732⟩,⟨(R u96 Z1582 96),(R Z5739 u120 120),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2356,Z6781,Z2356,Z2356⟩,⟨Z3072,Z7647,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3424,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1043 53),(R Z5168 u120 120),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u100 Z1865 100),Z5914,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2576,Z7006,Z2576,Z2576⟩⟩,⟨⟨(R u65 Z418 65),Z3641,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1208 u32 32),Z5362,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u48 Z2044 48),Z6253,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u53 Z2755 53),Z7232,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u78 Z681 78),Z3859,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1447,(R Z5582 u120 120),Z1447,Z1447⟩,⟨Z2222,Z6533,Z2222,Z2222⟩,⟨(R u121 Z2942 121),Z7454,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z751,Z5018,Z751,Z751⟩,⟨Z1599,Z5762,Z1599,Z1599⟩,⟨Z2401,Z6839,Z2401,Z2401⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7688,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3472,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1098,Z5192,Z1098,Z1098⟩,⟨(R u117 Z1914 117),Z6010,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2623,Z7072,Z2623,Z2623⟩⟩,⟨⟨(R u78 Z472 78),Z3686,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1293,Z5403,Z1293,Z1293⟩,⟨(R u121 Z2123 121),Z6318,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2806,Z7298,Z2806,Z2806⟩⟩,⟨⟨(R u78 Z697 78),Z3886,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1507,(R Z5676 u120 120),Z1507,Z1507⟩,⟨(R u48 Z2254 48),Z6578,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u121 Z2974 121),Z7503,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u65 Z845 65),Z5044,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5786,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2417,Z6898,Z2417,Z2417⟩,⟨(R u64 Z3221 64),Z7752,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u78 Z263 78),Z3534,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1125,Z5267,Z1125,Z1125⟩,⟨Z1974,Z6078,Z1974,Z1974⟩,⟨(R Z2691 u36 36),Z7119,(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨(R u4 Z548 4),Z3756,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1330,Z5529,Z1330,Z1330⟩,⟨Z2166,Z6382,Z2166,Z2166⟩,⟨(R u117 Z2848 117),Z7373,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z713,Z4731,Z713,Z713⟩,⟨(R u96 (R u78 Z1540 78) 96),Z5701,(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨Z2321,Z6658,Z2321,Z2321⟩,⟨(R u57 Z3013 57),Z7533,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z911 u66 66) u84 84),Z5072,(R (R Z911 u66 66) u84 84),(R (R Z911 u66 66) u84 84)⟩,⟨Z1743,Z5815,Z1743,Z1743⟩,⟨(R Z2450 u112 112),Z6932,(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3317,Z7784,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3380,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z980 4),Z5145,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1808,Z5861,Z1808,Z1808⟩,⟨(R u64 (R u48 Z2474 48) 64),Z6978,(R u64 (R u48 Z2474 48) 64),(R u64 (R u48 Z2474 48) 64)⟩⟩,⟨⟨(R u4 Z345 4),Z3594,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1163,Z5310,Z1163,Z1163⟩,⟨Z2023,Z6193,Z2023,Z2023⟩,⟨(R u117 Z2741 117),Z7184,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u78 Z629 78),Z3808,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u91 Z1393 91),(R Z5562 u120 120),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2196,Z6470,Z2196,Z2196⟩,⟨(R u57 Z2927 57),Z7428,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z737,Z4999,Z737,Z737⟩,⟨(R u96 (R u91 Z1586 91) 96),(R Z5743 u120 120),(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨Z2365,Z6788,Z2365,Z2365⟩,⟨Z3092,Z7655,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3430,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1059 117),Z5178,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1883 53),Z5966,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2599,Z7024,Z2599,Z2599⟩⟩,⟨⟨(R u65 Z427 65),Z3647,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1242 57),Z5373,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2086 57),Z6266,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u53 Z2759 53),Z7251,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u78 Z685 78),Z3873,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1471,Z5586,Z1471,Z1471⟩,⟨Z2233,Z6542,Z2233,Z2233⟩,⟨Z2946,Z7459,Z2946,Z2946⟩⟩,⟨⟨Z755,Z5023,Z755,Z755⟩,⟨(R u96 Z1637 96),Z5766,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u48 Z2405 48),Z6850,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7703,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3489,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1105,Z5229,Z1105,Z1105⟩,⟨Z1931,Z6030,Z1931,Z1931⟩,⟨Z2649,Z7080,Z2649,Z2649⟩⟩,⟨⟨(R (R Z490 u66 66) u76 76),Z3713,(R (R Z490 u66 66) u76 76),(R (R Z490 u66 66) u76 76)⟩,⟨Z1300,(R Z5408 u120 120),Z1300,Z1300⟩,⟨Z2131,Z6338,Z2131,Z2131⟩,⟨(R u53 Z2810 53),Z7310,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u78 Z701 78),Z4503,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u96 Z1528 96),Z5681,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u100 Z2276 100),Z6602,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u121 Z2978 121),Z7510,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z871,Z5049,Z871,Z871⟩,⟨(R u65 Z1700 65),Z5794,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2438,Z6907,Z2438,Z2438⟩,⟨(R Z3258 u128 128),Z7757,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨Z301,Z3542,Z301,Z301⟩,⟨Z1129,Z5276,Z1129,Z1129⟩,⟨Z1982,Z6102,Z1982,Z1982⟩,⟨(R u100 Z2706 100),Z7128,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u4 Z557 4),Z3776,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1338,Z5537,Z1338,Z1338⟩,⟨Z2173,Z6402,Z2173,Z2173⟩,⟨(R u64 Z2868 64),Z7386,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨Z717,(R Z4933 u120 120),Z717,Z717⟩,⟨Z1544,Z5705,Z1544,Z1544⟩,⟨Z2336,Z6677,Z2336,Z2336⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7567,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R (R Z916 u66 66) u84 84),(R Z5084 u120 120),(R (R Z916 u66 66) u84 84),(R (R Z916 u66 66) u84 84)⟩,⟨(R u100 Z1750 100),Z5825,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u48 Z2458 48),Z6936,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3325,Z7789,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3386,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z987 4),(R Z5153 u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u100 (R u68 Z1853 68) 100),(R Z5865 u120 120),(R u100 (R u68 Z1853 68) 100),(R u100 (R u68 Z1853 68) 100)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6989,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u4 Z352 4),Z3613,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1177,(R Z5336 u120 120),Z1177,Z1177⟩,⟨Z2027,Z6214,Z2027,Z2027⟩,⟨(R u117 Z2745 117),Z7193,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u78 Z634 78),Z3829,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R (R Z1416 u27 27) u32 32),(R Z5573 u120 120),(R (R Z1416 u27 27) u32 32),(R (R Z1416 u27 27) u32 32)⟩,⟨Z2210,Z6486,Z2210,Z2210⟩,⟨(R u121 Z2931 121),Z7435,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z742,Z5007,Z742,Z742⟩,⟨(R u91 Z1590 91),(R Z5749 u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2382,Z6819,Z2382,Z2382⟩,⟨(R Z3100 u128 128),Z7673,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3462,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u117 Z1067 117),Z5182,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1891 53),Z5982,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2608,Z7029,Z2608,Z2608⟩⟩,⟨⟨Z436,Z3672,Z436,Z436⟩,⟨(R u121 Z1271 121),Z5381,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2099 57),Z6284,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u53 Z2763 53),Z7259,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u78 Z689 78),Z3877,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1485,Z5662,Z1485,Z1485⟩,⟨Z2239,Z6550,Z2239,Z2239⟩,⟨(R u57 Z2950 57),Z7477,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u48 Z765 48),Z5028,(R u48 Z765 48),(R u48 Z765 48)⟩,⟨(R u96 Z1644 96),Z5777,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2409 48),Z6871,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3183,Z7719,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3500,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1115,Z5234,Z1115,Z1115⟩,⟨Z1942,Z6050,Z1942,Z1942⟩,⟨Z2665,Z7087,Z2665,Z2665⟩⟩,⟨⟨(R Z514 u27 27),Z3721,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1313,(R Z5413 u120 120),Z1313,Z1313⟩,⟨Z2151,Z6354,Z2151,Z2151⟩,⟨(R u53 Z2820 53),Z7341,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z705,Z4587,Z705,Z705⟩,⟨(R u78 Z1532 78),Z5685,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2296,Z6618,Z2296,Z2296⟩,⟨(R u121 Z2982 121),Z7518,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z882,(R Z5053 u120 120),Z882,Z882⟩,⟨Z1718,Z5804,Z1718,Z1718⟩,⟨Z2442,Z6913,Z2442,Z2442⟩,⟨(R u64 Z3265 64),Z7763,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨Z321,Z3566,Z321,Z321⟩,⟨Z1146,Z5289,Z1146,Z1146⟩,⟨Z1998,Z6129,Z1998,Z1998⟩,⟨(R u53 Z2724 53),Z7135,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z564 4),Z3783,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u91 Z1372 91),Z5541,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2178,Z6414,Z2178,Z2178⟩,⟨Z2878,Z7400,Z2878,Z2878⟩⟩,⟨⟨Z721,Z4946,Z721,Z721⟩,⟨Z1567,Z5714,Z1567,Z1567⟩,⟨Z2346,Z6694,Z2346,Z2346⟩,⟨(R u121 Z3039 121),Z7586,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z938 u27 27),Z5105,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1765,(R Z5834 u120 120),Z1765,Z1765⟩,⟨(R u64 (R u48 Z2462 48) 64),Z6943,(R u64 (R u48 Z2462 48) 64),(R u64 (R u48 Z2462 48) 64)⟩,⟨Z3341,Z7833,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3417,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1027 53),(R Z5161 u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u100 (R u68 Z1860 68) 100),(R Z5869 u120 120),(R u100 (R u68 Z1860 68) 100),(R u100 (R u68 Z1860 68) 100)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6998,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u1 Z392 1),Z3633,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1182,Z5355,Z1182,Z1182⟩,⟨(R u48 Z2032 48),Z6236,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u117 Z2751 117),Z7204,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z645,Z3837,Z645,Z645⟩,⟨(R u96 (R u91 Z1421 91) 96),Z5578,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2215,Z6510,Z2215,Z2215⟩,⟨(R u121 Z2936 121),Z7448,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z747,Z5011,Z747,Z747⟩,⟨Z1595,Z5753,Z1595,Z1595⟩,⟨(R u78 Z2392 78),Z6827,(R u78 Z2392 78),(R u78 Z2392 78)⟩,⟨(R Z3104 u128 128),Z7678,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R (R u4 Z158 4) u36 36),Z3467,(R (R u4 Z158 4) u36 36),(R (R u4 Z158 4) u36 36)⟩,⟨Z1088,(R Z5188 u120 120),Z1088,Z1088⟩,⟨(R u117 Z1907 117),Z5994,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2618,Z7050,Z2618,Z2618⟩⟩,⟨⟨(R Z461 u14 14),Z3680,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u121 Z1279 121),Z5389,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2115 121),Z6309,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u117 Z2787 117),Z7281,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u78 Z693 78),Z3882,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1498,(R Z5668 u120 120),Z1498,Z1498⟩,⟨(R u48 Z2243 48),Z6558,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u57 Z2954 57),Z7496,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u1 Z814 1),Z5034,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u96 Z1654 96) u128 128),Z5782,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2413,Z6884,Z2413,Z2413⟩,⟨(R Z3207 u128 128),Z7735,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨Z228,Z3506,Z228,Z228⟩,⟨Z1119,Z5256,Z1119,Z1119⟩,⟨Z1966,Z6062,Z1966,Z1966⟩,⟨Z2671,Z7107,Z2671,Z2671⟩⟩,⟨⟨Z532,Z3737,Z532,Z532⟩,⟨Z1322,Z5417,Z1322,Z1322⟩,⟨Z2159,Z6366,Z2159,Z2159⟩,⟨(R u117 Z2844 117),Z7364,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z709,(R Z4715 u120 120),Z709,Z709⟩,⟨(R u78 Z1536 78),Z5695,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2316,Z6642,Z2316,Z2316⟩,⟨(R u57 Z3001 57),Z7526,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z895,Z5059,Z895,Z895⟩,⟨(R Z1735 u36 36),(R Z5811 u120 120),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2446,Z6923,Z2446,Z2446⟩,⟨(R u64 Z3275 64),Z7771,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨(R (R Z329 u67 67) u72 72),Z3582,(R (R Z329 u67 67) u72 72),(R (R Z329 u67 67) u72 72)⟩,⟨Z1153,Z5300,Z1153,Z1153⟩,⟨Z2008,Z6146,Z2008,Z2008⟩,⟨(R u53 Z2731 53),Z7161,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z613,Z3794,Z613,Z613⟩,⟨(R u91 Z1381 91),Z5548,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2185,Z6438,Z2185,Z2185⟩,⟨(R u57 Z2915 57),Z7408,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z725,Z4951,Z725,Z725⟩,⟨(R (R Z1574 u27 27) u32 32),Z5722,(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨(R u48 Z2350 48),Z6734,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3061,Z7640,Z3061,Z3061⟩⟩,⟨⟨(R Z943 u27 27),Z5127,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R Z1789 u36 36),(R Z5853 u120 120),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u64 (R u48 Z2466 48) 64),Z6954,(R u64 (R u48 Z2466 48) 64),(R u64 (R u48 Z2466 48) 64)⟩,⟨Z3355,Z7840,Z3355,Z3355⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3375,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z973 4),Z5137,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1802,(R Z5858 u120 120),Z1802,Z1802⟩,⟨(R u64 (R u48 Z2471 48) 64),Z6972,(R u64 (R u48 Z2471 48) 64),(R u64 (R u48 Z2471 48) 64)⟩⟩,⟨⟨(R u4 Z339 4),Z3589,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1160,(R Z5307 u120 120),Z1160,Z1160⟩,⟨Z2016,Z6178,Z2016,Z2016⟩,⟨(R u117 Z2738 117),Z7178,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u78 Z626 78),Z3803,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u91 Z1390 91),(R Z5555 u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2190,Z6457,Z2190,Z2190⟩,⟨(R u57 Z2921 57),Z7424,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z733,Z4991,Z733,Z733⟩,⟨(R u96 Z1583 96),Z5740,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u48 Z2359 48),Z6782,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3076,Z7648,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3425,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1053 117),Z5169,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1871,Z5954,Z1871,Z1871⟩,⟨Z2581,Z7007,Z2581,Z2581⟩⟩,⟨⟨(R u65 Z421 65),Z3642,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1210 96),(R Z5369 u120 120),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u100 Z2057 100),Z6258,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u53 Z2756 53),Z7236,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u78 Z682 78),Z3861,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1450,(R Z5583 u120 120),Z1450,Z1450⟩,⟨Z2224,Z6537,Z2224,Z2224⟩,⟨(R u121 Z2943 121),Z7455,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z752,Z5019,Z752,Z752⟩,⟨(R u96 Z1633 96),Z5763,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u48 Z2402 48),Z6842,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7691,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3477,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1100,(R Z5204 u120 120),Z1100,Z1100⟩,⟨(R u117 Z1917 117),Z6014,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2634,Z7073,Z2634,Z2634⟩⟩,⟨⟨(R u78 Z473 78),Z3707,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1294,(R Z5404 u120 120),Z1294,Z1294⟩,⟨(R u121 Z2125 121),Z6326,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2807 53),Z7301,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u78 Z698 78),Z4309,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1509,Z5677,Z1509,Z1509⟩,⟨(R u48 Z2261 48),Z6590,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u121 Z2975 121),Z7506,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u65 Z849 65),Z5045,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1663 1),Z5787,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2418,Z6901,Z2418,Z2418⟩,⟨Z3237,Z7754,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u78 Z274 78),Z3538,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1126,Z5268,Z1126,Z1126⟩,⟨Z1975,Z6082,Z1975,Z1975⟩,⟨Z2694,Z7122,Z2694,Z2694⟩⟩,⟨⟨(R u4 Z551 4),Z3761,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1335,Z5530,Z1335,Z1335⟩,⟨Z2167,Z6386,Z2167,Z2167⟩,⟨(R Z2857 u120 120),Z7383,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z714,Z4915,Z714,Z714⟩,⟨(R u96 Z1541 96),(R Z5702 u120 120),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2322,Z6662,Z2322,Z2322⟩,⟨(R u121 Z3026 121),Z7535,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R (R Z913 u66 66) u84 84),Z5076,(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨Z1744,Z5816,Z1744,Z1744⟩,⟨(R Z2451 u112 112),Z6933,(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3319,Z7785,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3382,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z982 4),Z5147,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1817 u67 67),Z5862,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u48 Z2476 48),Z6980,(R u48 Z2476 48),(R u48 Z2476 48)⟩⟩,⟨⟨(R u4 Z346 4),Z3595,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1164,Z5311,Z1164,Z1164⟩,⟨Z2024,Z6202,Z2024,Z2024⟩,⟨(R u117 Z2742 117),Z7185,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u78 Z631 78),Z3809,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1394,Z5563,Z1394,Z1394⟩,⟨Z2198,Z6474,Z2198,Z2198⟩,⟨(R u57 Z2928 57),Z7429,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z738,Z5000,Z738,Z738⟩,⟨(R u96 Z1587 96),Z5746,(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨Z2379,Z6797,Z2379,Z2379⟩,⟨Z3094,Z7656,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3441,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1062 117),(R Z5179 u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1885 53),Z5970,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2601,Z7025,Z2601,Z2601⟩⟩,⟨⟨(R u65 Z428 65),Z3649,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5376,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u57 Z2089 57),Z6270,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u53 Z2760 53),Z7253,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u78 Z686 78),Z3874,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1472,Z5657,Z1472,Z1472⟩,⟨Z2236,Z6545,Z2236,Z2236⟩,⟨(R u57 Z2947 57),Z7474,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z756,(R Z5025 u120 120),Z756,Z756⟩,⟨(R u96 Z1638 96),Z5774,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u48 Z2406 48),Z6852,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3158,Z7706,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3493,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1108,(R Z5231 u120 120),Z1108,Z1108⟩,⟨Z1935,Z6034,Z1935,Z1935⟩,⟨Z2660,Z7083,Z2660,Z2660⟩⟩,⟨⟨Z493,Z3716,Z493,Z493⟩,⟨Z1302,Z5409,Z1302,Z1302⟩,⟨Z2136,Z6340,Z2136,Z2136⟩,⟨(R u53 Z2817 53),Z7315,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u78 Z702 78),Z4509,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u96 (R u78 Z1529 78) 96),Z5682,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨(R u100 Z2282 100),Z6606,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u121 Z2979 121),Z7512,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z873,Z5050,Z873,Z873⟩,⟨(R u65 Z1703 65),Z5795,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2439,Z6908,Z2439,Z2439⟩,⟨(R Z3259 u128 128),Z7759,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨Z302,Z3547,Z302,Z302⟩,⟨Z1134,Z5282,Z1134,Z1134⟩,⟨Z1984,Z6114,Z1984,Z1984⟩,⟨(R (R Z2714 u84 84) u120 120),Z7131,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u4 Z560 4),Z3778,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1339,(R Z5538 u120 120),Z1339,Z1339⟩,⟨Z2174,Z6409,Z2174,Z2174⟩,⟨(R u64 Z2874 64),Z7389,(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨Z718,Z4935,Z718,Z718⟩,⟨(R u78 Z1545 78),Z5706,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2342,Z6678,Z2342,Z2342⟩,⟨(R u121 Z3036 121),Z7572,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z917,Z5085,Z917,Z917⟩,⟨(R u100 Z1752 100),(R Z5828 u120 120),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u48 Z2459 48),Z6937,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3327,Z7804,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3388,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z989 4),Z5154,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u100 (R u68 Z1854 68) 100),Z5866,(R u100 (R u68 Z1854 68) 100),(R u100 (R u68 Z1854 68) 100)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6993,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u4 Z353 4),Z3620,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1179,Z5337,Z1179,Z1179⟩,⟨Z2028,Z6218,Z2028,Z2028⟩,⟨(R u117 Z2747 117),Z7196,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u78 Z635 78),Z3830,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1418 u27 27),Z5574,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2211,Z6493,Z2211,Z2211⟩,⟨(R u121 Z2932 121),Z7438,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z744,(R Z5008 u120 120),Z744,Z744⟩,⟨(R u91 Z1591 91),Z5750,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u78 Z2383 78),Z6820,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R Z3101 u128 128),Z7674,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3463,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1069 117),(R Z5183 u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1900 117),Z5986,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2610,Z7032,Z2610,Z2610⟩⟩,⟨⟨Z440,Z3674,Z440,Z440⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5382,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u57 Z2100 57),Z6286,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2784 117),Z7261,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u78 Z690 78),Z3878,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1495,Z5664,Z1495,Z1495⟩,⟨Z2240,Z6553,Z2240,Z2240⟩,⟨(R u57 Z2951 57),Z7479,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u48 Z767 48),Z5030,(R u48 Z767 48),(R u48 Z767 48)⟩,⟨(R u96 Z1646 96),Z5778,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2410 48),Z6872,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3201,Z7720,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z218 65),Z3501,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1116,Z5247,Z1116,Z1116⟩,⟨Z1945,Z6054,Z1945,Z1945⟩,⟨Z2666,Z7089,Z2666,Z2666⟩⟩,⟨⟨Z515,Z3722,Z515,Z515⟩,⟨Z1316,(R Z5414 u120 120),Z1316,Z1316⟩,⟨Z2154,Z6358,Z2154,Z2154⟩,⟨(R u53 Z2821 53),Z7343,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z706,(R Z4709 u120 120),Z706,Z706⟩,⟨Z1533,Z5686,Z1533,Z1533⟩,⟨Z2299,Z6622,Z2299,Z2299⟩,⟨Z2998,Z7520,Z2998,Z2998⟩⟩,⟨⟨Z885,Z5054,Z885,Z885⟩,⟨Z1720,Z5806,Z1720,Z1720⟩,⟨Z2443,Z6914,Z2443,Z2443⟩,⟨(R u64 (R u48 Z3267 48) 64),Z7764,(R u64 (R u48 Z3267 48) 64),(R u64 (R u48 Z3267 48) 64)⟩⟩⟩,⟨⟨⟨Z322,Z3568,Z322,Z322⟩,⟨Z1147,Z5290,Z1147,Z1147⟩,⟨Z2001,Z6130,Z2001,Z2001⟩,⟨(R u53 Z2725 53),Z7143,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z566 4),Z3786,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1373 91),Z5545,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2182,Z6418,Z2182,Z2182⟩,⟨(R u64 Z2879 64),Z7401,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨Z722,(R Z4948 u120 120),Z722,Z722⟩,⟨Z1568,Z5716,Z1568,Z1568⟩,⟨Z2347,Z6702,Z2347,Z2347⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7592,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z940,Z5109,Z940,Z940⟩,⟨Z1782,Z5835,Z1782,Z1782⟩,⟨(R u48 Z2463 48),Z6944,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3351,Z7834,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z3418,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R u53 Z1032 53),Z5162,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u100 (R u68 Z1862 68) 100),(R Z5870 u120 120),(R u100 (R u68 Z1862 68) 100),(R u100 (R u68 Z1862 68) 100)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7003,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u1 Z396 1),Z3635,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1186,(R Z5359 u120 120),Z1186,Z1186⟩,⟨Z2033,Z6238,Z2033,Z2033⟩,⟨(R u117 Z2752 117),Z7205,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z651,Z3839,Z651,Z651⟩,⟨(R u91 Z1424 91),Z5579,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2219,Z6514,Z2219,Z2219⟩,⟨(R u121 Z2937 121),Z7449,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z748,Z5012,Z748,Z748⟩,⟨(R u91 Z1596 91),(R Z5757 u120 120),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u78 Z2393 78),Z6831,(R u78 Z2393 78),(R u78 Z2393 78)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7680,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨Z175,Z3469,Z175,Z175⟩,⟨Z1090,(R Z5189 u120 120),Z1090,Z1090⟩,⟨(R u117 Z1909 117),Z5998,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2620,Z7058,Z2620,Z2620⟩⟩,⟨⟨(R Z462 u14 14),Z3682,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u121 Z1280 121),(R Z5393 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2117 121),Z6310,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u117 Z2788 117),Z7284,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u78 Z694 78),Z3883,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1499,Z5669,Z1499,Z1499⟩,⟨Z2245,Z6561,Z2245,Z2245⟩,⟨(R u57 Z2955 57),Z7499,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z833,Z5035,Z833,Z833⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z5783 u120 120),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2414,Z6886,Z2414,Z2414⟩,⟨(R Z3208 u128 128),Z7739,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R Z249 u14 14),Z3527,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1121,Z5257,Z1121,Z1121⟩,⟨Z1971,Z6066,Z1971,Z1971⟩,⟨Z2677,Z7108,Z2677,Z2677⟩⟩,⟨⟨(R u91 Z535 91),Z3738,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1325,Z5521,Z1325,Z1325⟩,⟨Z2161,Z6370,Z2161,Z2161⟩,⟨(R u117 Z2845 117),Z7366,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z710,(R Z4717 u120 120),Z710,Z710⟩,⟨(R u96 Z1537 96),Z5697,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2318,Z6646,Z2318,Z2318⟩,⟨(R u57 Z3002 57),Z7527,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z897,Z5067,Z897,Z897⟩,⟨(R Z1736 u36 36),(R Z5812 u120 120),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2447,Z6926,Z2447,Z2447⟩,⟨(R u64 (R u48 Z3276 48) 64),Z7777,(R u64 (R u48 Z3276 48) 64),(R u64 (R u48 Z3276 48) 64)⟩⟩⟩,⟨⟨⟨(R (R Z330 u67 67) u72 72),Z3583,(R (R Z330 u67 67) u72 72),(R (R Z330 u67 67) u72 72)⟩,⟨Z1155,Z5302,Z1155,Z1155⟩,⟨Z2010,Z6150,Z2010,Z2010⟩,⟨(R u53 Z2732 53),Z7164,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z615,Z3797,Z615,Z615⟩,⟨(R u91 Z1384 91),Z5549,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2186,Z6442,Z2186,Z2186⟩,⟨(R u57 Z2916 57),Z7409,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z729,Z4974,Z729,Z729⟩,⟨(R (R Z1578 u27 27) u32 32),Z5724,(R (R Z1578 u27 27) u32 32),(R (R Z1578 u27 27) u32 32)⟩,⟨(R u48 Z2351 48),Z6738,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u64 Z3069 64),Z7641,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u91 Z954 91),Z5130,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z1790 u36 36),Z5854,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u48 Z2467 48),Z6955,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3357,Z7843,Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3376,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z976 4),Z5142,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1803,(R Z5859 u120 120),Z1803,Z1803⟩,⟨(R u48 Z2472 48),Z6976,(R u48 Z2472 48),(R u48 Z2472 48)⟩⟩,⟨⟨(R u4 Z340 4),Z3591,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1161,(R Z5308 u120 120),Z1161,Z1161⟩,⟨Z2018,Z6182,Z2018,Z2018⟩,⟨(R u117 Z2739 117),Z7179,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u78 Z627 78),Z3805,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u91 Z1391 91),Z5558,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2194,Z6458,Z2194,Z2194⟩,⟨(R u57 Z2922 57),Z7425,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z735,Z4994,Z735,Z735⟩,⟨(R u96 (R u91 Z1584 91) 96),Z5741,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨(R u48 Z2360 48),Z6783,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3086,Z7649,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3427,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1056 117),Z5170,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1874 53),Z5958,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2582,Z7017,Z2582,Z2582⟩⟩,⟨⟨(R u65 Z422 65),Z3644,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1231 u72 72) u84 84) u120 120),Z5370,(R (R (R Z1231 u72 72) u84 84) u120 120),(R (R (R Z1231 u72 72) u84 84) u120 120)⟩,⟨(R (R (R Z2080 u72 72) u112 112) u120 120),Z6260,(R (R (R Z2080 u72 72) u112 112) u120 120),(R (R (R Z2080 u72 72) u112 112) u120 120)⟩,⟨(R u53 Z2757 53),Z7238,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u78 Z683 78),Z3866,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1469,Z5584,Z1469,Z1469⟩,⟨Z2228,Z6538,Z2228,Z2228⟩,⟨(R u121 Z2944 121),Z7456,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z753,Z5020,Z753,Z753⟩,⟨(R u96 Z1634 96),(R Z5764 u120 120),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u48 Z2403 48),Z6845,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7693,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z193 1),Z3483,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1101,Z5205,Z1101,Z1101⟩,⟨Z1919,Z6018,Z1919,Z1919⟩,⟨Z2639,Z7076,Z2639,Z2639⟩⟩,⟨⟨Z476,Z3710,Z476,Z476⟩,⟨Z1296,Z5405,Z1296,Z1296⟩,⟨(R u121 Z2126 121),Z6330,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2808 53),Z7302,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u78 Z699 78),Z4311,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1518,Z5678,Z1518,Z1518⟩,⟨(R u100 Z2270 100),Z6592,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u121 Z2976 121),Z7507,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z859,Z5046,Z859,Z859⟩,⟨Z1680,Z5788,Z1680,Z1680⟩,⟨Z2420,Z6902,Z2420,Z2420⟩,⟨Z3256,Z7755,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R (R Z277 u66 66) u72 72),Z3539,(R (R Z277 u66 66) u72 72),(R (R Z277 u66 66) u72 72)⟩,⟨Z1127,(R Z5273 u120 120),Z1127,Z1127⟩,⟨Z1976,Z6086,Z1976,Z1976⟩,⟨(R u100 Z2695 100),Z7124,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u4 Z554 4),Z3763,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1336,Z5531,Z1336,Z1336⟩,⟨Z2169,Z6390,Z2169,Z2169⟩,⟨(R u64 Z2864 64),Z7384,(R u64 Z2864 64),(R u64 Z2864 64)⟩⟩,⟨⟨Z715,Z4918,Z715,Z715⟩,⟨(R u96 (R u78 Z1542 78) 96),(R Z5703 u120 120),(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨Z2325,Z6666,Z2325,Z2325⟩,⟨(R u121 Z3027 121),Z7537,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R (R Z914 u66 66) u84 84),Z5078,(R (R Z914 u66 66) u84 84),(R (R Z914 u66 66) u84 84)⟩,⟨Z1746,Z5823,Z1746,Z1746⟩,⟨(R Z2452 u112 112),Z6934,(R Z2452 u112 112),(R Z2452 u112 112)⟩,⟨Z3321,Z7787,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3384,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z984 4),Z5148,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u100 (R u68 Z1848 68) 100),(R Z5863 u120 120),(R u100 (R u68 Z1848 68) 100),(R u100 (R u68 Z1848 68) 100)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6982,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u4 Z347 4),Z3596,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1165,Z5312,Z1165,Z1165⟩,⟨Z2025,Z6206,Z2025,Z2025⟩,⟨(R u117 Z2743 117),Z7191,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u78 Z632 78),Z3823,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1410,Z5565,Z1410,Z1410⟩,⟨Z2206,Z6478,Z2206,Z2206⟩,⟨(R u57 Z2929 57),Z7432,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z740,Z5001,Z740,Z740⟩,⟨(R u96 Z1588 96),(R Z5747 u120 120),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2380,Z6800,Z2380,Z2380⟩,⟨Z3098,Z7658,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3445,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u117 Z1064 117),Z5180,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1887 53),Z5974,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2602,Z7027,Z2602,Z2602⟩⟩,⟨⟨(R u65 Z430 65),Z3651,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1268 121),(R Z5378 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2095 57),Z6278,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2761 53),Z7254,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u78 Z687 78),Z3875,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1473,(R Z5659 u120 120),Z1473,Z1473⟩,⟨Z2237,Z6546,Z2237,Z2237⟩,⟨(R u57 Z2948 57),Z7475,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z757,Z5026,Z757,Z757⟩,⟨(R u96 Z1640 96),(R Z5775 u120 120),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u48 Z2407 48),Z6860,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R u64 Z3170 64),Z7708,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3495,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1113,Z5232,Z1113,Z1113⟩,⟨Z1937,Z6038,Z1937,Z1937⟩,⟨Z2661,Z7085,Z2661,Z2661⟩⟩,⟨⟨Z500,Z3718,Z500,Z500⟩,⟨Z1305,Z5410,Z1305,Z1305⟩,⟨Z2147,Z6342,Z2147,Z2147⟩,⟨(R u53 Z2818 53),Z7337,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u78 Z703 78),Z4511,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u96 Z1530 96),(R Z5683 u120 120),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R (R Z2291 u76 76) u112 112),Z6610,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨(R u121 Z2980 121),Z7513,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z877,(R Z5051 u120 120),Z877,Z877⟩,⟨Z1706,Z5802,Z1706,Z1706⟩,⟨Z2440,Z6910,Z2440,Z2440⟩,⟨(R Z3260 u128 128),Z7760,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨Z303,Z3550,Z303,Z303⟩,⟨Z1135,Z5284,Z1135,Z1135⟩,⟨Z1986,Z6118,Z1986,Z1986⟩,⟨(R u53 Z2722 53),Z7133,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z561 4),Z3780,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1340,Z5539,Z1340,Z1340⟩,⟨Z2175,Z6410,Z2175,Z2175⟩,⟨(R u64 Z2876 64),Z7398,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨Z719,Z4936,Z719,Z719⟩,⟨(R u78 Z1546 78),Z5707,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2344,Z6682,Z2344,Z2344⟩,⟨(R u121 Z3037 121),Z7573,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z924,Z5086,Z924,Z924⟩,⟨Z1755,(R Z5832 u120 120),Z1755,Z1755⟩,⟨(R u64 (R u48 Z2460 48) 64),Z6940,(R u64 (R u48 Z2460 48) 64),(R u64 (R u48 Z2460 48) 64)⟩,⟨Z3331,Z7805,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3412,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z990 4),Z5156,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u100 (R u68 Z1857 68) 100),Z5867,(R u100 (R u68 Z1857 68) 100),(R u100 (R u68 Z1857 68) 100)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6995,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z387,Z3621,Z387,Z387⟩,⟨Z1180,Z5339,Z1180,Z1180⟩,⟨Z2029,Z6222,Z2029,Z2029⟩,⟨(R u117 Z2748 117),Z7199,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z639,Z3833,Z639,Z639⟩,⟨(R (R Z1419 u27 27) u32 32),Z5575,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2212,Z6494,Z2212,Z2212⟩,⟨(R u121 Z2933 121),Z7441,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z745,Z5009,Z745,Z745⟩,⟨(R u91 Z1592 91),Z5751,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u78 Z2384 78),Z6823,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3102,Z7675,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3464,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1076,Z5184,Z1076,Z1076⟩,⟨(R u117 Z1903 117),Z5989,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2611,Z7038,Z2611,Z2611⟩⟩,⟨⟨Z450,Z3675,Z450,Z450⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5386 u120 120),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u57 Z2102 57),Z6294,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2785 117),Z7262,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u78 Z691 78),Z3880,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1496,Z5666,Z1496,Z1496⟩,⟨Z2241,Z6554,Z2241,Z2241⟩,⟨(R u57 Z2952 57),Z7480,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R Z5032 u120 120),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R u96 Z1649 96),(R Z5779 u120 120),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2411 48),Z6875,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨(R Z3205 u128 128),Z7727,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z219 65),Z3503,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1117,(R Z5254 u120 120),Z1117,Z1117⟩,⟨Z1948,Z6058,Z1948,Z1948⟩,⟨Z2667,Z7091,Z2667,Z2667⟩⟩,⟨⟨(R Z517 u27 27),Z3733,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1317,Z5415,Z1317,Z1317⟩,⟨Z2157,Z6361,Z2157,Z2157⟩,⟨(R u53 Z2822 53),Z7359,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z707,(R Z4711 u120 120),Z707,Z707⟩,⟨(R u78 Z1534 78),Z5693,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2308,Z6634,Z2308,Z2308⟩,⟨Z2999,Z7522,Z2999,Z2999⟩⟩,⟨⟨Z887,Z5055,Z887,Z887⟩,⟨Z1729,(R Z5807 u120 120),Z1729,Z1729⟩,⟨Z2444,Z6917,Z2444,Z2444⟩,⟨(R u64 (R u48 Z3270 48) 64),Z7766,(R u64 (R u48 Z3270 48) 64),(R u64 (R u48 Z3270 48) 64)⟩⟩⟩,⟨⟨⟨Z327,Z3570,Z327,Z327⟩,⟨Z1151,Z5298,Z1151,Z1151⟩,⟨Z2002,Z6138,Z2002,Z2002⟩,⟨(R u53 Z2728 53),Z7159,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z599,Z3787,Z599,Z599⟩,⟨(R u91 Z1375 91),Z5546,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2183,Z6426,Z2183,Z2183⟩,⟨Z2882,Z7402,Z2882,Z2882⟩⟩,⟨⟨Z723,Z4949,Z723,Z723⟩,⟨Z1569,Z5719,Z1569,Z1569⟩,⟨Z2348,Z6721,Z2348,Z2348⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7600,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z941 u27 27),(R Z5111 u120 120),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z1787 u36 36),Z5836,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u64 (R u48 Z2464 48) 64),Z6949,(R u64 (R u48 Z2464 48) 64),(R u64 (R u48 Z2464 48) 64)⟩,⟨Z3352,Z7837,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3420,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1038 53),Z5164,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u100 (R u68 Z1863 68) 100),(R Z5871 u120 120),(R u100 (R u68 Z1863 68) 100),(R u100 (R u68 Z1863 68) 100)⟩,⟨Z2560,Z7004,Z2560,Z2560⟩⟩,⟨⟨(R u1 Z398 1),Z3637,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1203 u32 32),Z5360,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u48 Z2038 48),Z6242,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2753,Z7212,Z2753,Z2753⟩⟩,⟨⟨(R u78 Z679 78),Z3840,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u96 (R u91 Z1427 91) 96),Z5580,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2220,Z6518,Z2220,Z2220⟩,⟨(R u121 Z2938 121),Z7450,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z749,Z5013,Z749,Z749⟩,⟨(R u91 Z1597 91),Z5758,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u78 Z2394 78),Z6833,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7683,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3470,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1091,Z5190,Z1091,Z1091⟩,⟨(R u117 Z1911 117),Z6002,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2621,Z7068,Z2621,Z2621⟩⟩,⟨⟨Z464,Z3683,Z464,Z464⟩,⟨Z1288,Z5394,Z1288,Z1288⟩,⟨(R u121 Z2119 121),Z6313,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u117 Z2789 117),Z7295,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u78 Z695 78),Z3884,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1500,Z5670,Z1500,Z1500⟩,⟨(R u48 Z2248 48),Z6562,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u57 Z2956 57),Z7501,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z840 65),Z5042,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5784 u120 120),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2415,Z6891,Z2415,Z2415⟩,⟨Z3209,Z7745,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R Z250 u14 14),Z3530,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1123,(R Z5264 u120 120),Z1123,Z1123⟩,⟨Z1972,Z6070,Z1972,Z1972⟩,⟨Z2679,Z7112,Z2679,Z2679⟩⟩,⟨⟨(R u91 Z538 91),Z3739,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1328,Z5527,Z1328,Z1328⟩,⟨Z2162,Z6374,Z2162,Z2162⟩,⟨(R u117 Z2846 117),Z7367,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z711,(R Z4719 u120 120),Z711,Z711⟩,⟨(R u96 (R u78 Z1538 78) 96),(R Z5698 u120 120),(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨Z2319,Z6653,Z2319,Z2319⟩,⟨(R u57 Z3010 57),Z7528,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z899,Z5068,Z899,Z899⟩,⟨Z1737,(R Z5813 u120 120),Z1737,Z1737⟩,⟨(R Z2448 u112 112),Z6928,(R Z2448 u112 112),(R Z2448 u112 112)⟩,⟨(R u64 (R u48 Z3278 48) 64),Z7782,(R u64 (R u48 Z3278 48) 64),(R u64 (R u48 Z3278 48) 64)⟩⟩⟩,⟨⟨⟨(R (R Z332 u67 67) u72 72),Z3585,(R (R Z332 u67 67) u72 72),(R (R Z332 u67 67) u72 72)⟩,⟨Z1156,(R Z5303 u120 120),Z1156,Z1156⟩,⟨Z2011,Z6158,Z2011,Z2011⟩,⟨(R u53 Z2735 53),Z7167,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z618,Z3799,Z618,Z618⟩,⟨(R u91 Z1387 91),Z5550,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2187,Z6450,Z2187,Z2187⟩,⟨(R u57 Z2917 57),Z7411,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z730,(R Z4975 u120 120),Z730,Z730⟩,⟨(R u96 (R u91 Z1580 91) 96),(R Z5728 u120 120),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨Z2353,Z6754,Z2353,Z2353⟩,⟨(R u64 Z3070 64),Z7643,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u91 Z958 91),(R Z5134 u120 120),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u100 Z1796 100),Z5855,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u64 (R u48 Z2468 48) 64),Z6956,(R u64 (R u48 Z2468 48) 64),(R u64 (R u48 Z2468 48) 64)⟩,Z3359⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28431 ok28431)
