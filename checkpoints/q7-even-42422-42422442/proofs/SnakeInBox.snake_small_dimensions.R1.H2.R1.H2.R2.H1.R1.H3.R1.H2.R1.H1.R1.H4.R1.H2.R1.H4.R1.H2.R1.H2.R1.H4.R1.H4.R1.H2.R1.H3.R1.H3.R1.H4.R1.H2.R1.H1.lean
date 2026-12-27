import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s17228 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 123151745089564) (lf 1106053) (lf 1106053)) (node (lf 1663171) (lf 9298113878533520130106) (lf 1663171) (lf 1663171)) (lf 70926084202605) (lf 11678277678)) (node (node (lf 6420178585566483398790) (lf 1144030862041055260) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 62127843418185) (lf 6493920523659648335884) (lf 62127843418185) (lf 62127843418185)) (lf 70927023726655) (lf 1135019269370642508)) (node (node (lf 2080612377) (lf 123151745187880) (lf 2080612377) (lf 2080612377)) (node (lf 1007709) (lf 8560081975002093977638) (lf 1007709) (lf 1007709)) (lf 3457353) (lf 7600842263873569800208)) (node (node (lf 133052920774802) (lf 900815587817979950) (lf 133052920774802) (lf 133052920774802)) (lf 15906709733) (lf 13086556184) (lf 16912449560))) (node (node (node (lf 10000343173) (lf 837765192095219740) (lf 10000343173) (lf 10000343173)) (node (lf 1646665) (lf 9298167931624653324364) (lf 1646665) (lf 1646665)) (lf 2007157) (lf 16913031292)) (node (node (lf 10134659219) (lf 131951999451166) (lf 10134659219) (lf 10134659219)) (node (lf 132505178579089) (lf 9002749779680795328532) (lf 132505178579089) (lf 132505178579089)) (lf 70927023841393) (lf 783705503086870544)) (node (node (lf 125355399856260) (lf 123156980039726) (lf 125355399856260) (lf 125355399856260)) (node (lf 9224371956932425629850) (lf 8781695105466144456742) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3490133) (lf 8855446040869469945872)) (node (node (lf 11437512784544503578662) (lf 8855337970971087274030) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 9076870068535266164902) (lf 123158389325848) (lf 123151745187864))) (node (node (node (lf 22541666230281) (lf 131948911951900) (lf 22541666230281) (lf 22541666230281)) (node (lf 59928551710733) (lf 9372081028500401651824) (lf 59928551710733) (lf 59928551710733)) (lf 2007273) (lf 123156241842228)) (node (node (lf 3691241495) (lf 9297996769550045495326) (lf 3691241495) (lf 3691241495)) (node (lf 8117540287063797563540) (lf 9002857866071852417044) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 141304224686305) (lf 918813493921284112)) (node (node (lf 57727112224777) (lf 16107044918) (lf 57727112224777) (lf 57727112224777)) (node (lf 16980353237) (lf 9445579740334361378866) (lf 16980353237) (lf 16980353237)) (lf 3514795) (lf 138546786828312)) (node (node (lf 68723570860061) (lf 9298167915131978907694) (lf 68723570860061) (lf 68723570860061)) (lf 15772246187) (lf 109964249595932) (lf 1135019264605519896))) (node (node (node (lf 79174300680324) (lf 927851479636181020) (lf 79174300680324) (lf 79174300680324)) (node (lf 131405532684431) (lf 8781397851398063046664) (lf 131405532684431) (lf 131405532684431)) (lf 2072701) (lf 954870335869190202)) (node (node (lf 33537051025421) (lf 9298239963929923944478) (lf 33537051025421) (lf 33537051025421)) (node (lf 2023575) (lf 6936768495413189017636) (lf 2023575) (lf 2023575)) (lf 3424565) (lf 95667175669776)) (node (node (lf 131403519221903) (lf 138552156323916) (lf 131403519221903) (lf 131403519221903)) (node (lf 1153045214564942040) (lf 9445795923012080205892) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3473791) (lf 3624206360)) (node (node (lf 17114325179) (lf 1080973869248479286) (lf 17114325179) (lf 17114325179)) (lf 140203907735787) (lf 878304192522305566) (lf 783713199668314140)))) (node (node (node (node (lf 1597573) (lf 442396) (lf 1597573) (lf 1597573)) (node (lf 125907840344261) (lf 9371864833728054919240) (lf 125907840344261) (lf 125907840344261)) (lf 111225898279995991998988336) (lf 12483584058)) (node (node (lf 7600842271574514024582) (lf 1144052852273938460) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 114912858317001) (lf 6936768482219049484300) (lf 114912858317001) (lf 114912858317001)) (lf 115457138711701987074490430) (lf 1135020368882270286)) (node (node (lf 6509813785) (lf 954873077803057192) (lf 6509813785) (lf 6509813785)) (node (lf 1007643) (lf 7010564480006927826982) (lf 1007643) (lf 1007643)) (lf 3440973) (lf 1008885487811067920)) (node (node (lf 64325524299827) (lf 1080959575597154350) (lf 64325524299827) (lf 64325524299827)) (lf 16443613413) (lf 107214061027352) (lf 837765192095219736))) (node (node (node (lf 13221601413) (lf 954858784151683100) (lf 13221601413) (lf 13221601413)) (node (lf 99135754527527676485861384) (lf 9298113889528636407886) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 139104664576213) (lf 900827139535339566)) (node (node (lf 46731190542357) (lf 837756396002246686) (lf 46731190542357) (lf 46731190542357)) (node (lf 132506252353681) (lf 7674593213570546450452) (lf 132506252353681) (lf 132506252353681)) (lf 17249067261) (lf 954842291477086224)) (node (node (lf 126455515504802) (lf 442420) (lf 126455515504802) (lf 126455515504802)) (node (lf 8389402717) (lf 7010564482205951082538) (lf 8389402717) (lf 8389402717)) (lf 3424599) (lf 2684583960)) (node (node (lf 33539064487979) (lf 7822338317239982850094) (lf 33539064487979) (lf 33539064487979)) (lf 15638257865) (lf 139651063988248) (lf 116553870131224))) (node (node (node (lf 110510650499205) (lf 112155286749212) (lf 110510650499205) (lf 110510650499205)) (node (lf 100344827939109294114947084) (lf 7231754255613330292744) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 2056315) (lf 109964249595958)) (node (node (lf 1677893641) (lf 9371846796239801221150) (lf 1677893641) (lf 1677893641)) (node (lf 680007) (lf 9002866873271107174420) (lf 680007) (lf 680007)) (lf 2105585) (lf 1134986279256293392)) (node (node (lf 1053937981793255562) (lf 131953878499386) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 778319) (lf 9445588747533616136242) (lf 778319) (lf 778319)) (lf 3449251) (lf 783713199668314136)) (node (node (lf 1564735) (lf 9372080992216517935150) (lf 1564735) (lf 1564735)) (lf 139104127590605) (lf 116561319460892) (lf 1135020364117164056))) (node (node (node (lf 112159850864772) (lf 927853678659469340) (lf 112159850864772) (lf 112159850864772)) (node (lf 8781650092016033906830) (lf 7010555456314998652936) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 114852675792889672658288700) (lf 1135014320964337722)) (node (node (lf 33537050976269) (lf 426024) (lf 33537050976269) (lf 33537050976269)) (node (lf 5973385289) (lf 9445534696641506197540) (lf 5973385289) (lf 5973385289)) (lf 3424567) (lf 109960827043856)) (node (node (lf 8781505959783715651726) (lf 138552290541646) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 1925349) (lf 89619861569552) (lf 131948911853592)) (node (node (lf 105015911243935) (lf 1008922871206674486) (lf 105015911243935) (lf 105015911243935)) (lf 140203773485263) (lf 1008913529518686238) (lf 900806791724777500)))) (node (node (node (node (lf 1597575) (lf 13825064988) (lf 1597575) (lf 1597575)) (node (lf 7822338331541218279556) (lf 9298167929425630068808) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 9445818464107210014896) (lf 13825761358)) (node (node (lf 3288473613) (lf 95668115193886) (lf 3288473613) (lf 3288473613)) (node (lf 132506252353743) (lf 9445795892225754628108) (lf 132506252353743) (lf 132506252353743)) (lf 140204578889967) (lf 1135030262339436640)) (node (node (lf 6509797393) (lf 1080987063388209192) (lf 6509797393) (lf 6509797393)) (node (lf 2056413) (lf 9002857875967457067046) (lf 2056413) (lf 2056413)) (lf 3359055) (lf 7822257235954015617040)) (node (node (lf 33538661720085) (lf 1135002771930923054) (lf 33538661720085) (lf 33538661720085)) (lf 16443547813) (lf 13086670872) (lf 954858784151683096))) (node (node (node (lf 7231862348606289805445) (lf 1144009971319816220) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 128107668906181) (lf 9372081009808703979598) (lf 128107668906181) (lf 128107668906181)) (lf 1135041812513980628) (lf 1008913530592428078)) (node (node (lf 116558232961156) (lf 1080950779504132126) (lf 116558232961156) (lf 116558232961156)) (node (lf 1728707) (lf 9002776801278559600660) (lf 1728707) (lf 1728707)) (lf 17249067233) (lf 711647907975233552)) (node (node (lf 26940786663461) (lf 14227767348) (lf 26940786663461) (lf 26940786663461)) (node (lf 6241820701) (lf 8560090987698906873904) (lf 6241820701) (lf 6241820701)) (lf 3391835) (lf 3624108056)) (node (node (lf 7010609527555859234970) (lf 8855364992568851546158) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 1080992019110461640) (lf 1335324) (lf 954865381221548056))) (node (node (node (lf 109960827576454) (lf 131948911968284) (lf 109960827576454) (lf 109960827576454)) (node (lf 8117504253868195217548) (lf 6125057697579801018376) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 17114833147) (lf 116561319460918)) (node (node (lf 3959660571) (lf 7822347315643144585246) (lf 3959660571) (lf 3959660571)) (node (lf 103367511432038938879508502) (lf 9445795896623801139220) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3408153) (lf 7379409277394614468624)) (node (node (lf 26941189349415) (lf 113263120072776) (lf 26941189349415) (lf 26941189349415)) (node (lf 1827023) (lf 9445777904215524180028) (lf 1827023) (lf 1827023)) (lf 3441021) (lf 954849988058529816)) (node (node (lf 34638576082975) (lf 1144026463994478644) (lf 34638576082975) (lf 34638576082975)) (lf 1135039063399416012) (lf 138551552344092) (lf 1135023662652096536))) (node (node (node (lf 43433863553039) (lf 1144026463994478620) (lf 43433863553039) (lf 43433863553039)) (node (lf 62127843434573) (lf 9445579717244617195528) (lf 62127843434573) (lf 62127843434573)) (lf 139105067245757) (lf 954873085252239432)) (node (node (lf 4228112399) (lf 13690830888) (lf 4228112399) (lf 4228112399)) (node (lf 5973286937) (lf 8781695104366632828964) (lf 5973286937) (lf 5973286937)) (lf 3391803) (lf 123154966773776)) (node (node (lf 11879702673) (lf 139652204838996) (lf 11879702673) (lf 11879702673)) (lf 1925351) (lf 918841536031588368) (lf 442392)) (node (node (lf 1564849) (lf 1080987063388209206) (lf 1564849) (lf 1564849)) (lf 140203773255855) (lf 1144021518340046878) (lf 1080950779503951900)))) (node (node (node (node (lf 1335443) (lf 16912449564) (lf 1335443) (lf 1335443)) (node (lf 13893181639) (lf 8265096220299510841420) (lf 13893181639) (lf 13893181639)) (lf 16443662515) (lf 15033983072)) (node (node (lf 114910844559503) (lf 109961766567966) (lf 114910844559503) (lf 114910844559503)) (node (lf 132505178579145) (lf 8707800029585975410702) (lf 132505178579145) (lf 132505178579145)) (lf 9445881521099197104318) (lf 1144046259834699888)) (node (node (lf 1400995) (lf 109962840309806) (lf 1400995) (lf 1400995)) (node (lf 1728667) (lf 8781505954281794551846) (lf 1728667) (lf 1728667)) (lf 3375445) (lf 9298086833846011674640)) (node (node (lf 11363464594523139899412) (lf 7822257252446690033710) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 15638257863) (lf 113262784528408) (lf 1144009971319816216))) (node (node (node (lf 13355835527) (lf 112155286732828) (lf 13355835527) (lf 13355835527)) (node (lf 13893214411) (lf 9298239993616737894484) (lf 13893214411) (lf 13893214411)) (lf 17114783987) (lf 1144021519413788718)) (node (node (lf 14228299908) (lf 1008893184392478750) (lf 14228299908) (lf 14228299908)) (node (lf 102762089264516544363790356) (lf 6936777493816350752788) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 17249067233) (lf 79168327090192)) (node (node (lf 57727649128487) (lf 17046683700) (lf 57727649128487) (lf 57727649128487)) (node (lf 15101305045) (lf 7010609522600271380530) (lf 15101305045) (lf 15101305045)) (lf 3375457) (lf 113254932381720)) (node (node (lf 9224227823600260169882) (lf 8855392014166615818286) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16846282987) (lf 13086654492) (lf 954873077803057176))) (node (node (node (lf 13624270987) (lf 1008908577555300380) (lf 13624270987) (lf 13624270987)) (node (lf 100949364644900102929465358) (lf 6272640657369000624136) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 17114816755) (lf 138551552344118)) (node (node (lf 12550660251) (lf 8855392005370522796062) (lf 12550660251) (lf 12550660251)) (node (lf 2023635) (lf 6936723459416915230756) (lf 2023635) (lf 2023635)) (lf 3522845) (lf 9297870661063897497616)) (node (node (lf 34637904994343) (lf 139651399532616) (lf 34637904994343) (lf 34637904994343)) (node (lf 8657838161) (lf 9445777905315035807806) (lf 8657838161) (lf 8657838161)) (lf 3359103) (lf 1144001175226662936)) (node (node (lf 69823216672799) (lf 1080980466318344244) (lf 69823216672799) (lf 69823216672799)) (lf 69826572574799) (lf 89620801290270) (lf 1144046255204073496))) (node (node (node (lf 96217938927759) (lf 1144027563506122780) (lf 96217938927759) (lf 96217938927759)) (node (lf 44535523123217) (lf 8781713103371979554824) (lf 44535523123217) (lf 44535523123217)) (lf 9445872513899808129212) (lf 927853686511222860)) (node (node (lf 999903581552459926) (lf 16912449576) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 15101272265) (lf 9445498668943998795814) (lf 15101272265) (lf 15101272265)) (lf 3547567) (lf 783705503623921680)) (node (node (lf 1466419) (lf 138554572243056) (lf 1466419) (lf 1466419)) (lf 1925315) (lf 1144021517400522768) (lf 13825064984)) (node (node (lf 2105521) (lf 7822338323837052616762) (lf 2105521) (lf 2105521)) (lf 9372026984762097385646) (lf 113262784528424) (lf 3489988636))))) (node (node (node (node (node (lf 1138821) (lf 138546786926620) (lf 1138821) (lf 1138821)) (node (lf 1613893) (lf 9371900854828492554298) (lf 1613893) (lf 1613893)) (lf 70926084186217) (lf 13087653934)) (node (node (lf 7600842263877932630150) (lf 1135030259721961500) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 62128917192781) (lf 9445399575458545303564) (lf 62128917192781) (lf 62128917192781)) (lf 115457138711704186634747998) (lf 1144026468625399884)) (node (node (lf 2080612369) (lf 131948911951912) (lf 2080612369) (lf 2080612369)) (node (lf 1007699) (lf 8781442903887011250214) (lf 1007699) (lf 1007699)) (lf 3490121) (lf 9297942718657935556624)) (node (node (lf 1089973376418857106) (lf 927837185984856110) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 16443580645) (lf 1335320) (lf 17046683672))) (node (node (node (lf 11074084997) (lf 900815587817930780) (lf 11074084997) (lf 11074084997)) (node (lf 99135754527527676485877828) (lf 9372026965513663807564) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 68727329169461) (lf 17046986878)) (node (node (lf 12013707411) (lf 138549069316126) (lf 12013707411) (lf 12013707411)) (node (lf 132506252353737) (lf 9445471637450629873684) (lf 132506252353737) (lf 132506252353737)) (lf 70927023841377) (lf 79168327057424)) (node (node (lf 125355399856260) (lf 131953073193006) (lf 125355399856260) (lf 125355399856260)) (node (lf 1810525) (lf 9445804913718660546598) (lf 1810525) (lf 1810525)) (lf 3539285) (lf 9298167898639304491024)) (node (node (lf 11437512784544503578646) (lf 9298059828740921819182) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1908841) (lf 131952334995480) (lf 138546787024920))) (node (node (node (lf 40133852274697) (lf 138546787024924) (lf 40133852274697) (lf 40133852274697)) (node (lf 59928551661581) (lf 1153051255569743955) (lf 59928551661581) (lf 59928551661581)) (lf 2007257) (lf 123158389325876)) (node (node (lf 10671546515) (lf 7822320294045380313118) (lf 10671546515) (lf 10671546515)) (node (lf 9003002018649834406036) (lf 9445579723841686962196) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 17249050865) (lf 927820693310242832)) (node (node (lf 57727649128457) (lf 16912449590) (lf 57727649128457) (lf 57727649128457)) (node (lf 16980353229) (lf 7674701316454277955634) (lf 16980353229) (lf 16980353229)) (lf 3375473) (lf 139646432673816)) (node (node (lf 68723570810909) (lf 9371954891426951331886) (lf 68723570810909) (lf 68723570810909)) (lf 68727060930637) (lf 112163272884252) (lf 1144026463994478616))) (node (node (node (lf 918813498284261508) (lf 1080973869248479260) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8781650092566125297862) (lf 6494019600652427411464) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 68727329366077) (lf 1008908582051905594)) (node (node (lf 1946329101) (lf 9372026940224896368670) (lf 1946329101) (lf 1946329101)) (node (lf 9076798002143725928598) (lf 8560081973902582349860) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3506485) (lf 9664102416)) (node (node (lf 131403384971407) (lf 139651667968076) (lf 131403384971407) (lf 131403384971407)) (node (lf 1153045214564942032) (lf 8781713142954398154832) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3506559) (lf 102258474024984)) (node (node (lf 12819226783) (lf 954875276826345526) (lf 12819226783) (lf 12819226783)) (lf 140203907735783) (lf 900827138461597726) (lf 86864908501020)))) (node (node (node (node (lf 1138823) (lf 12482723868) (lf 1138823) (lf 1138823)) (node (lf 112713432342661) (lf 9371873840927309676616) (lf 112713432342661) (lf 112713432342661)) (lf 132507192107241) (lf 13087752250)) (node (node (lf 1187857) (lf 10603528222) (lf 1187857) (lf 1187857)) (node (lf 123709085573325) (lf 8781505939988143390732) (lf 123709085573325) (lf 123709085573325)) (lf 115457101795695841518534718) (lf 1008922877850550356)) (node (node (lf 6509813777) (lf 954875276826345512) (lf 6509813777) (lf 6509813777)) (node (lf 104576584825608356753915930) (lf 8781451911086266007590) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3457357) (lf 954842291477331984)) (node (node (lf 29140480991253) (lf 837765192095285294) (lf 29140480991253) (lf 29140480991253)) (lf 15906676933) (lf 10939170840) (lf 900815587817930776))) (node (node (node (lf 11074183301) (lf 1008901980485435420) (lf 11074183301) (lf 11074183301)) (node (lf 128106595147973) (lf 9371900865823608832078) (lf 128106595147973) (lf 128106595147973)) (lf 16980549861) (lf 918841538044854318)) (node (node (lf 46732801155093) (lf 900806791724957726) (lf 46732801155093) (lf 46732801155093)) (node (lf 8855378520966094717072) (lf 9002758786880050085908) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 141304359002353) (lf 1080943082922508304)) (node (node (lf 1035923583015338118) (lf 12482723892) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6510321693) (lf 6936777509209513541680) (lf 6510321693) (lf 6510321693)) (lf 3473751) (lf 229400)) (node (node (lf 34638576115755) (lf 8855355985369596788782) (lf 34638576115755) (lf 34638576115755)) (lf 16175145189) (lf 89620801110044) (lf 123151745204248))) (node (node (node (lf 79174032212100) (lf 113254932594716) (lf 79174032212100) (lf 79174032212100)) (node (lf 100344827939109294114897932) (lf 9002641686692668473352) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 8523849851) (lf 112163272884278)) (node (node (lf 10330573011789929414664) (lf 7822338308443889827870) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 974931) (lf 8707745989688981749780) (lf 974931) (lf 974931)) (lf 2105569) (lf 86871082516496)) (node (node (lf 1053944578863022218) (lf 138550948364346) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1040479) (lf 9445777898717966041138) (lf 1040479) (lf 1040479)) (lf 3375485) (lf 86864908501016)) (node (node (lf 34638576148527) (lf 123151745204276) (lf 34638576148527) (lf 34638576148527)) (lf 9298240007368016167116) (lf 123156241842204) (lf 1144027563506122776))) (node (node (node (lf 1171471) (lf 954875276826345500) (lf 1171471) (lf 1171471)) (node (lf 1712209) (lf 8560081958509419560968) (lf 1712209) (lf 1712209)) (lf 114852675792889672121417788) (lf 1144021520219095098)) (node (node (lf 85837127663780156267462668) (lf 442408) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 5973385241) (lf 9002857874867945439268) (lf 5973385241) (lf 5973385241)) (lf 3506487) (lf 112159850332176)) (node (node (lf 8781505959783715618958) (lf 139651802185806) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1990885) (lf 107212047613968) (lf 138546786926616)) (node (node (lf 140200551866543) (lf 1080980466318344246) (lf 140200551866543) (lf 140200551866543)) (lf 140203773485231) (lf 1080971123556745246) (lf 918821190502694940)))) (node (node (node (node (lf 1204363) (lf 14227767324) (lf 1204363) (lf 1204363)) (node (lf 8412670170696942895236) (lf 9372026963314640552008) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 9445818464106941382832) (lf 14228414548)) (node (node (lf 114908697059469) (lf 10603626526) (lf 114908697059469) (lf 114908697059469)) (node (lf 123709085573265) (lf 7010429358823966933006) (lf 123709085573265) (lf 123709085573265)) (lf 140204578824383) (lf 1135030264486920288)) (node (node (lf 6509764625) (lf 11677368366) (lf 6509764625) (lf 6509764625)) (node (lf 1810587) (lf 9445579733737291612198) (lf 1810587) (lf 1810587)) (lf 3408207) (lf 8264979093723850162192)) (node (node (lf 64325524299813) (lf 1144009971319881774) (lf 64325524299813) (lf 64325524299813)) (lf 15369543845) (lf 107214866432024) (lf 1008901980485435416))) (node (node (node (lf 10134560903) (lf 3624304668) (lf 10134560903) (lf 10134560903)) (node (lf 8560262142083443769540) (lf 8855446078252865290324) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 8523800631) (lf 1080971124630487086)) (node (node (lf 14228299922) (lf 1134993975837884446) (lf 14228299922) (lf 14228299922)) (node (lf 1990867) (lf 6567833605142233874452) (lf 1990867) (lf 1990867)) (lf 2105599) (lf 79167521783824)) (node (node (lf 22542605918217) (lf 15033172020) (lf 22542605918217) (lf 22542605918217)) (node (lf 8389369933) (lf 8781451916583824146480) (lf 8389369933) (lf 8389369933)) (lf 3440987) (lf 102258473926680)) (node (node (lf 9224227824150620029098) (lf 9298086850338686091310) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 16040960235) (lf 1597468) (lf 1008908577555300376))) (node (node (node (lf 109960827576452) (lf 138546787041308) (lf 109960827576452) (lf 109960827576452)) (node (lf 1695823) (lf 6493992579054663139336) (lf 1695823) (lf 1695823)) (lf 16980599027) (lf 123156241842230)) (node (node (lf 3959676955) (lf 9298086841542593069086) (lf 3959676955) (lf 3959676955)) (node (lf 1777863) (lf 9445804903823055896596) (lf 1777863) (lf 1777863)) (lf 3522841) (lf 7526983229984559317008)) (node (node (lf 34637904994347) (lf 123158724870216) (lf 34637904994347) (lf 34637904994347)) (node (lf 2089183) (lf 8781532989073698357310) (lf 2089183) (lf 2089183)) (lf 3473789) (lf 1008893184392282136)) (node (node (lf 69823216705583) (lf 1080977167783411764) (lf 69823216705583) (lf 69823216705583)) (lf 1135037413930598604) (lf 139651063988252) (lf 1144030862041055256))) (node (node (node (lf 43433863667727) (lf 954876376337989660) (lf 43433863667727) (lf 43433863667727)) (node (lf 44535523155985) (lf 7231979435594699227144) (lf 44535523155985) (lf 44535523155985)) (lf 141304224719037) (lf 1080973874818842696)) (node (node (lf 86441664369572064459407374) (lf 14227767336) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 15101272277) (lf 6494019617145101828134) (lf 15101272277) (lf 15101272277)) (lf 3440955) (lf 131951059927056)) (node (node (lf 16174686383) (lf 131956428636256) (lf 16174686383) (lf 16174686383)) (lf 1990887) (lf 1008913528579162128) (lf 12482723864)) (node (node (lf 2105535) (lf 1135030259721961526) (lf 2105535) (lf 2105535)) (lf 9372026984762366017742) (lf 1335336) (lf 1134993975837704220)))) (node (node (node (node (lf 1597587) (lf 17046683676) (lf 1597587) (lf 1597587)) (node (lf 15503794375) (lf 8855392030659290234956) (lf 15503794375) (lf 15503794375)) (lf 16577880243) (lf 16107462768)) (node (node (lf 792713258540826760) (lf 112160789856286) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 114912724066449) (lf 8781587005880947834894) (lf 114912724066449) (lf 114912724066449)) (lf 9445881518900173848766) (lf 1144052856904466556)) (node (node (lf 1466531) (lf 112161863598126) (lf 1466531) (lf 1466531)) (node (lf 2056395) (lf 9002866883166711824422) (lf 2056395) (lf 2056395)) (lf 3391829) (lf 9371873810140984098832)) (node (node (lf 11363716799950764785684) (lf 8264979110216524578862) (lf 11363716799950764785684) (lf 11363716799950764785684)) (lf 16040911047) (lf 116559171977240) (lf 3624304664))) (node (node (node (lf 11208417415) (lf 113254932578332) (lf 11208417415) (lf 11208417415)) (node (lf 8634004080183119200394) (lf 9372026969911710318676) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 17114783975) (lf 107214866432052)) (node (node (lf 1237015) (lf 7822257243650597011486) (lf 1237015) (lf 1237015)) (node (lf 102762974726248130400632852) (lf 7010564470111323176980) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 17249050865) (lf 79168461307920)) (node (node (lf 57727112241161) (lf 13690830902) (lf 57727112241161) (lf 57727112241161)) (node (lf 15101305037) (lf 8560136024794692288562) (lf 15101305037) (lf 15101305037)) (lf 3440993) (lf 116553869918232)) (node (node (lf 1548349) (lf 9298113871936450363438) (lf 1548349) (lf 1548349)) (lf 16040943819) (lf 10939187228) (lf 1135017065582231576))) (node (node (node (lf 1155085) (lf 1080966172666970140) (lf 1155085) (lf 1155085)) (node (lf 100949364644900102929432590) (lf 6494001586253917896712) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 17114816747) (lf 139651063988278)) (node (node (lf 837756402512576650) (lf 9298113863140357341214) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1728663) (lf 7010510435711887654948) (lf 1728663) (lf 1728663)) (lf 3440927) (lf 9371657637358869921808)) (node (node (lf 61026184060943) (lf 113263388508236) (lf 61026184060943) (lf 61026184060943)) (node (lf 106390194929471084095537232) (lf 8781713133058793504830) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3383707) (lf 327704)) (node (node (lf 69823216607263) (lf 1135030259721961524) (lf 69823216607263) (lf 69823216607263)) (lf 69826572574767) (lf 107212987334686) (lf 1144052852273938456))) (node (node (node (lf 113810124972175) (lf 1008922871206674460) (lf 113810124972175) (lf 113810124972175)) (node (lf 62128917192783) (lf 9445795890026731372552) (lf 62128917192783) (lf 62128917192783)) (lf 9445872510601273245884) (lf 954875282128011340)) (node (node (lf 999903581552459918) (lf 17046683688) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1843417) (lf 6567833615037838524454) (lf 1843417) (lf 1843417)) (lf 3375433) (lf 6862972500923845558288)) (node (node (lf 32439284441139) (lf 139654083887216) (lf 32439284441139) (lf 32439284441139)) (lf 1990851) (lf 10938974232) (lf 14227767320)) (node (node (lf 140750240579760) (lf 7822347331036307374138) (lf 140750240579760) (lf 140750240579760)) (lf 9372022478413690945710) (lf 123156241842216) (lf 102258474024988))))) (node (node (node (node (node (lf 1204357) (lf 11677319196) (lf 1204357) (lf 1204357)) (node (lf 46734412161093) (lf 8855446063959214129210) (lf 46734412161093) (lf 46734412161093)) (lf 70926084186161) (lf 1335348)) (node (node (lf 7600842271574581174410) (lf 1135039055815114780) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 62127843418129) (lf 6936714439023520940044) (lf 62127843418129) (lf 62127843418129)) (lf 115457138711704186634616894) (lf 954876383787122766)) (node (node (lf 6509813789) (lf 123151745204264) (lf 6509813789) (lf 6509813789)) (node (lf 679963) (lf 9445525690541763067942) (lf 679963) (lf 679963)) (lf 3375437) (lf 9371729694952907980816)) (node (node (lf 33538661834789) (lf 954858784151732270) (lf 33538661834789) (lf 33538661834789)) (lf 15638241477) (lf 1597464) (lf 95661001654296))) (node (node (node (lf 13221568645) (lf 918829986595848220) (lf 13221568645) (lf 13221568645)) (node (lf 99135164195684672269221896) (lf 9372081008709192351820) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16980549875) (lf 107214061092910)) (node (node (lf 12013723795) (lf 139648580960286) (lf 12013723795) (lf 12013723795)) (node (lf 123709085524113) (lf 6567788569145960087572) (lf 123709085524113) (lf 123709085524113)) (lf 70927023743073) (lf 79168461275152)) (node (node (lf 30239724216359) (lf 138550143057966) (lf 30239724216359) (lf 30239724216359)) (node (lf 6510321749) (lf 6567833617236861780010) (lf 6510321749) (lf 6510321749)) (lf 3359063) (lf 9372080975723843518480)) (node (node (lf 11437512784544503480342) (lf 9371846805035894243374) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 62129453998121) (lf 131954482479128) (lf 139646432870424))) (node (node (node (lf 40134926016521) (lf 139646432870428) (lf 40134926016521) (lf 40134926016521)) (node (lf 100344827939109294114947140) (lf 5460866824533992112136) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1908953) (lf 131954482479156)) (node (node (lf 10671546503) (lf 8855337962174994251806) (lf 10671546503) (lf 10671546503)) (node (lf 729159) (lf 7231979442191768993812) (lf 729159) (lf 729159)) (lf 17249050849) (lf 954842291477118992)) (node (node (lf 837765199679471754) (lf 116560715481146) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1135030266232471756) (lf 8560145031993947045938) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3408241) (lf 86864103194648)) (node (node (lf 16980091067) (lf 9298239972726016966702) (lf 16980091067) (lf 16980091067)) (lf 132507057823949) (lf 113262784528412) (lf 954876376337989656))) (node (node (node (lf 112159850864778) (lf 1135017065582231580) (lf 112159850864778) (lf 112159850864778)) (node (lf 8191291231262545068174) (lf 7010528434717234380808) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 114852675792889672658419804) (lf 1008913531397734458)) (node (node (lf 4093878293) (lf 9372080983420424912926) (lf 4093878293) (lf 4093878293)) (node (lf 1777753) (lf 6936777502612443775012) (lf 1777753) (lf 1777753)) (lf 3522869) (lf 9664118800)) (node (node (lf 131403384938639) (lf 123159127523406) (lf 131403384938639) (lf 131403384938639)) (node (lf 1153045214564909264) (lf 9445804952201567518828) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3539327) (lf 116553870016536)) (node (node (lf 17114325167) (lf 1080976068271767606) (lf 17114325167) (lf 17114325167)) (lf 140203907735759) (lf 918841536971112478) (lf 86865042718748)))) (node (node (node (node (lf 1204359) (lf 13422362652) (lf 1204359) (lf 1204359)) (node (lf 125908377215173) (lf 8855392028460266979400) (lf 125908377215173) (lf 125908377215173)) (lf 141303419363565) (lf 13691543628)) (node (node (lf 1140973581) (lf 86865042800670) (lf 1140973581) (lf 1140973581)) (node (lf 123709085573321) (lf 9445615748240659480588) (lf 123709085573321) (lf 123709085573321)) (lf 141304358985967) (lf 1135023667417153620)) (node (node (lf 1946361873) (lf 1144026463994478632) (lf 1946361873) (lf 1946361873)) (node (lf 1810643) (lf 9445534697741017825318) (lf 1810643) (lf 1810643)) (lf 3490125) (lf 1008885487811084304)) (node (node (lf 64324987412517) (lf 954858784151748654) (lf 64324987412517) (lf 64324987412517)) (lf 15906676901) (lf 13086654488) (lf 918829986595848216))) (node (node (node (lf 13221666949) (lf 1080959575597105180) (lf 13221666949) (lf 13221666949)) (node (lf 114912455614601) (lf 9298167932724164952142) (lf 114912455614601) (lf 114912455614601)) (lf 16980549845) (lf 954870335063883822)) (node (node (lf 46732801187861) (lf 918821190502875166) (lf 46732801187861) (lf 46732801187861)) (node (lf 696403) (lf 6567806583544469602324) (lf 696403) (lf 696403)) (lf 17249067261) (lf 1134986279256260624)) (node (node (lf 126455045701766) (lf 13690830900) (lf 126455045701766) (lf 126455045701766)) (node (lf 6241820749) (lf 7010564485504485965872) (lf 6241820749) (lf 6241820749)) (lf 3490135) (lf 95660598853656)) (node (node (lf 94905178124558541550665754) (lf 9298077843139431333934) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 15638241481) (lf 107212987154460) (lf 131948911968280))) (node (node (node (lf 900799099506311300) (lf 116553870131228) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130306155323533) (lf 6493920521460625080328) (lf 130306155323533) (lf 130306155323533)) (lf 8389615675) (lf 113262784528438)) (node (node (lf 1269787) (lf 9298077834343338311710) (lf 1269787) (lf 1269787)) (node (lf 974919) (lf 9002893894868871446548) (lf 974919) (lf 974919)) (lf 17248952545) (lf 711647909451644944)) (node (node (lf 8633913991695749628042) (lf 139650460008506) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 778271) (lf 9445588753031174275132) (lf 778271) (lf 778271)) (lf 3391869) (lf 86865042718744)) (node (node (lf 34638576148511) (lf 1008908577555300404) (lf 34638576148511) (lf 34638576148511)) (lf 1135039063399416036) (lf 123158389325852) (lf 1008922871206674456))) (node (node (node (lf 25840603766799) (lf 1080976068271767580) (lf 25840603766799) (lf 25840603766799)) (node (lf 44535523156041) (lf 9002803816279254106120) (lf 44535523156041) (lf 44535523156041)) (lf 114852565098911132447113276) (lf 918844288233209928)) (node (node (lf 1302559) (lf 12482723880) (lf 1302559) (lf 1302559)) (node (lf 6510288969) (lf 9445579732637779984420) (lf 6510288969) (lf 6510288969)) (lf 3522871) (lf 113259361976336)) (node (node (lf 62125695688745) (lf 123159530176596) (lf 62125695688745) (lf 62125695688745)) (lf 1876163) (lf 878288798419763216) (lf 11677319192)) (node (node (lf 140200551866527) (lf 1135023662652096566) (lf 140200551866527) (lf 140200551866527)) (lf 140203773452495) (lf 1134996726899245086) (lf 927828389891653660)))) (node (node (node (node (lf 1335435) (lf 15033171996) (lf 1335435) (lf 1335435)) (node (lf 1630279) (lf 9372081006510169096264) (lf 1630279) (lf 1630279)) (lf 9445818463007429755056) (lf 14228676692)) (node (node (lf 97316511015049) (lf 10603642910) (lf 97316511015049) (lf 97316511015049)) (node (lf 132505178595473) (lf 7010510423617259749390) (lf 132505178595473) (lf 132505178595473)) (lf 9445881521099734106334) (lf 1144037463741677664)) (node (node (lf 1351843) (lf 11677384750) (lf 1351843) (lf 1351843)) (node (lf 1826971) (lf 8560145025396877279270) (lf 1826971) (lf 1826971)) (lf 3440975) (lf 7822320286348798918672)) (node (node (lf 64325524299797) (lf 7379535394676855488558) (lf 64325524299797) (lf 64325524299797)) (lf 16040927463) (lf 109964249595928) (lf 1080959575597105176))) (node (node (node (lf 13355786375) (lf 102258474123292) (lf 13355786375) (lf 13355786375)) (node (lf 8560262142083443769480) (lf 9298167936022699835476) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 2089207) (lf 1135002774548742190)) (node (node (lf 116558232961156) (lf 1144001175226843166) (lf 116558232961156) (lf 116558232961156)) (node (lf 1744981) (lf 6936768486617095995412) (lf 1744981) (lf 1744981)) (lf 141304358904033) (lf 9663905808)) (node (node (lf 57727112241189) (lf 16107044916) (lf 57727112241189) (lf 57727112241189)) (node (lf 6241755165) (lf 9445534703238575964208) (lf 6241755165) (lf 6241755165)) (lf 3490139) (lf 109955994845208)) (node (node (lf 9224227824150620029082) (lf 9371873826633658515502) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 16846266603) (lf 95668450738204) (lf 1080966172666970136))) (node (node (node (lf 9597722763) (lf 927843783054671900) (lf 9597722763) (lf 9597722763)) (node (lf 100949364644900102929465414) (lf 8560027915313891016712) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16980599019) (lf 123158389325878)) (node (node (lf 10671579283) (lf 9371873817837565493278) (lf 10671579283) (lf 10671579283)) (node (lf 2023641) (lf 9445831925420820168724) (lf 2023641) (lf 2023641)) (lf 3440925) (lf 7822131135164449013776)) (node (node (lf 26941189349391) (lf 131954818023496) (lf 26941189349391) (lf 26941189349391)) (node (lf 1826975) (lf 8707800055974254477374) (lf 1826975) (lf 1826975)) (lf 3506557) (lf 1080950779503951896)) (node (node (lf 34638307647519) (lf 1144027563506122804) (lf 34638307647519) (lf 34638307647519)) (lf 1135039063399366860) (lf 10940039198) (lf 1080987063388209176))) (node (node (node (lf 87420906365067) (lf 1080977167783411740) (lf 87420906365067) (lf 87420906365067)) (node (lf 53331750412361) (lf 9445588724443871952904) (lf 53331750412361) (lf 53331750412361)) (lf 9445872513900345131196) (lf 1135017070347386952)) (node (node (lf 105014031999119) (lf 15033172008) (lf 105014031999119) (lf 105014031999119)) (node (lf 14564368585) (lf 6567806593440074252326) (lf 14564368585) (lf 14564368585)) (lf 3506491) (lf 138548129792016)) (node (node (lf 16174686353) (lf 138553498501216) (lf 16174686353) (lf 16174686353)) (lf 1892547) (lf 1080971122617221136) (lf 13422362648)) (node (node (lf 1548465) (lf 1135039055815114806) (lf 1548465) (lf 1548465)) (lf 8855513644349823500462) (lf 13086654504) (lf 1144001175226662940)))) (node (node (node (node (lf 7158066364012550996100) (lf 95661001654300) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15503777927) (lf 9298113888429124780108) (lf 15503777927) (lf 15503777927)) (lf 16846315699) (lf 16107724912)) (node (node (lf 936845489248256136) (lf 116558836432926) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 132506252353741) (lf 6567779561946705330196) (lf 132506252353741) (lf 132506252353741)) (lf 9408965512754617893054) (lf 79166716444688)) (node (node (lf 11074289796) (lf 113261375242286) (lf 11074289796) (lf 11074289796)) (node (lf 1663131) (lf 9445588740936546369574) (lf 1663131) (lf 1663131)) (lf 3424597) (lf 8265096187314162008080)) (node (node (lf 11363716799950764670996) (lf 9297996778346138517550) (lf 11363716799950764670996) (lf 11363716799950764670996)) (lf 16040911015) (lf 116561319460888) (lf 102258474123288))) (node (node (node (lf 13356032135) (lf 116553870114844) (lf 13356032135) (lf 13356032135)) (node (lf 1679437) (lf 9372081013107238862932) (lf 1679437) (lf 1679437)) (lf 2023669) (lf 113262784528436)) (node (node (lf 2080579607) (lf 8264979101420431556638) (lf 2080579607) (lf 2080579607)) (node (lf 102762974726246480931749908) (lf 9002812830075578630164) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 17249050849) (lf 837748699420655632)) (node (node (lf 26940786647049) (lf 14227767350) (lf 26940786647049) (lf 26940786647049)) (node (lf 16980386013) (lf 8781496953679609561138) (lf 16980386013) (lf 16980386013)) (lf 3473761) (lf 123151744991256)) (node (node (lf 33539064504349) (lf 9371900848231422787630) (lf 33539064504349) (lf 33539064504349)) (lf 16040943787) (lf 13086670876) (lf 1144024264971190296))) (node (node (node (lf 42333143965709) (lf 1135009369000722460) (lf 42333143965709) (lf 42333143965709)) (node (lf 131405666967695) (lf 7010510420318724866056) (lf 131405666967695) (lf 131405666967695)) (lf 17114816699) (lf 900827140340645946)) (node (node (lf 1946378253) (lf 9371900839435329765406) (lf 1946378253) (lf 1946378253)) (node (lf 2023647) (lf 8560036937906308562980) (lf 2023647) (lf 2023647)) (lf 3473695) (lf 9664004112)) (node (node (lf 34637770743847) (lf 123158993305676) (lf 34637770743847) (lf 34637770743847)) (node (lf 9445746397716005191888) (lf 9445804926912800079934) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3408255) (lf 95660598951960)) (node (node (lf 12819325103) (lf 1144052852273938484) (lf 12819325103) (lf 12819325103)) (lf 62129856700463) (lf 89620801306654) (lf 86864103194652))) (node (node (node (lf 113811198713999) (lf 1080980466318344220) (lf 113811198713999) (lf 113811198713999)) (node (lf 62127843434513) (lf 6051198665889813790732) (lf 62127843434513) (lf 62127843434513)) (lf 2089087) (lf 954875284275494988)) (node (node (lf 999903581552427150) (lf 837765192095219752) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1777865) (lf 6936768496512700645414) (lf 1777865) (lf 1777865)) (lf 3408201) (lf 7379481334988652527632)) (node (node (lf 102266595197074) (lf 139654889193596) (lf 102266595197074) (lf 102266595197074)) (lf 1597603) (lf 13086457880) (lf 15033171992)) (node (node (lf 1614019) (lf 8265096210403906191418) (lf 1614019) (lf 1614019)) (lf 1974385) (lf 123158389325864) (lf 109955994943516))))) (node (node (node (node (node (lf 1335429) (lf 426012) (lf 1335429) (lf 1335429)) (node (lf 117111747322053) (lf 9298167921729048674362) (lf 117111747322053) (lf 117111747322053)) (lf 70926084153393) (lf 1335350)) (node (node (lf 7600842271574581174406) (lf 1144046255204073500) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 62128917192777) (lf 6936723446222775697420) (lf 62128917192777) (lf 62128917192777)) (lf 115457138711704186097745982) (lf 1008919579315667022)) (node (node (lf 2080579601) (lf 1008908577555300392) (lf 2080579601) (lf 2080579601)) (node (lf 1007691) (lf 6936777503711955402790) (lf 1007691) (lf 1007691)) (lf 3391821) (lf 954842291477315600)) (node (node (lf 33538661834773) (lf 1008901980485484590) (lf 33538661834773) (lf 33538661834773)) (lf 15638241445) (lf 95668450738200) (lf 95661135872024))) (node (node (node (lf 10000375941) (lf 927837185984806940) (lf 10000375941) (lf 10000375941)) (node (lf 99135754527527676485877768) (lf 8855392031758801862734) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16443662549) (lf 878304193596047406)) (node (node (lf 29139004497941) (lf 8264925058224903012382) (lf 29139004497941) (lf 29139004497941)) (node (lf 132505178546321) (lf 6936723450620822208532) (lf 132505178546321) (lf 132505178546321)) (lf 70926889525345) (lf 837748699420622864)) (node (node (lf 95668720124038) (lf 139649654702126) (lf 95668720124038) (lf 95668720124038)) (node (lf 6510321741) (lf 6936777505910978658346) (lf 6510321741) (lf 6510321741)) (lf 3408215) (lf 86863432089624)) (node (node (lf 1531963) (lf 7600977388355065577518) (lf 1531963) (lf 1531963)) (lf 16175145191) (lf 138551552344088) (lf 102258474139672))) (node (node (node (lf 40134926082057) (lf 102258474139676) (lf 40134926082057) (lf 40134926082057)) (node (lf 100344237589254090412032012) (lf 6936606350433440595976) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1153056760913527000) (lf 139651063988276)) (node (node (lf 86871553228934) (lf 9298059819944828796958) (lf 86871553228934) (lf 86871553228934)) (node (lf 974937) (lf 8781505944386189901844) (lf 974937) (lf 974937)) (lf 17248952545) (lf 1080943082922541072)) (node (node (lf 1053944579064422562) (lf 123157785346106) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 794719) (lf 8707718984583891894322) (lf 794719) (lf 794719)) (lf 3482023) (lf 10603446296)) (node (node (lf 16912982202) (lf 9372026949020989390894) (lf 16912982202) (lf 16912982202)) (lf 139104396091597) (lf 116559171977244) (lf 1008919572671741976))) (node (node (node (lf 112159649513604) (lf 1144024264971190300) (lf 112159649513604) (lf 112159649513604)) (node (lf 8781650092566125265038) (lf 6936768480020026228744) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 114852675792889672658419772) (lf 1080971125435793466)) (node (node (lf 4093878285) (lf 11677319208) (lf 4093878285) (lf 4093878285)) (node (lf 6510288981) (lf 9002812838871671652388) (lf 6510288981) (lf 6510288981)) (lf 3408183) (lf 102264245534736)) (node (node (lf 7010555477762724118670) (lf 131955220676686) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1892581) (lf 9445831973799331790956) (lf 1892581) (lf 1892581)) (lf 107212047581200) (lf 123151745089560)) (node (node (lf 17114325151) (lf 1080977167783411766) (lf 17114325151) (lf 17114325151)) (lf 140203907735727) (lf 954870333990141982) (lf 837756396002066460)))) (node (node (node (node (lf 1335431) (lf 13690830876) (lf 1335431) (lf 1335431)) (node (lf 8412670172896167502018) (lf 9298113886230101524552) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 132507191877809) (lf 13691805772)) (node (node (lf 1140957193) (lf 1008893184392364062) (lf 1140957193) (lf 1140957193)) (node (lf 114912858284177) (lf 8781713105571002810380) (lf 114912858284177) (lf 114912858284177)) (lf 141304358985919) (lf 1144030866671910996)) (node (node (lf 6509797401) (lf 1008922871206674472) (lf 6509797401) (lf 6509797401)) (node (lf 1810635) (lf 7010609516003201613862) (lf 1810635) (lf 1810635)) (lf 3539277) (lf 1080943082922754064)) (node (node (lf 64324987412501) (lf 1008901980485500974) (lf 64324987412501) (lf 64324987412501)) (lf 16443547845) (lf 10939187224) (lf 927837185984806936))) (node (node (node (lf 13221798021) (lf 1135002771930857500) (lf 13221798021) (lf 13221798021)) (node (lf 128107132035269) (lf 9372026966613175435342) (lf 128107132035269) (lf 128107132035269)) (lf 16443547861) (lf 1008901984982138926)) (node (node (lf 10000416900) (lf 1008893184392462366) (lf 10000416900) (lf 10000416900)) (node (lf 1745107) (lf 7674611227969055965204) (lf 1745107) (lf 1745107)) (lf 17249067249) (lf 1143993478645219344)) (node (node (lf 1035923583015338118) (lf 13825065012) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8389369941) (lf 7674647272159237783600) (lf 8389369941) (lf 8389369941)) (lf 3359067) (lf 3489890328)) (node (node (lf 94905178115550791936065562) (lf 9371864819434403758126) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 16175145161) (lf 13086556188) (lf 138546787041304))) (node (node (node (lf 109960357789828) (lf 123151745204252) (lf 109960357789828) (lf 109960357789828)) (node (lf 8707854109071898132676) (lf 6936642379230459625480) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 8523833403) (lf 116559171977270)) (node (node (lf 2080612379) (lf 9371864810638310735902) (lf 2080612379) (lf 2080612379)) (node (lf 974871) (lf 9445615752638705991700) (lf 974871) (lf 974871)) (lf 3547567) (lf 6862900443329807499280)) (node (node (lf 1433647) (lf 112163608428616) (lf 1433647) (lf 1433647)) (node (lf 1843423) (lf 9445615774628938547260) (lf 1843423) (lf 1843423)) (lf 3416479) (lf 837756396002066456)) (node (node (lf 69823216705591) (lf 1144024264971190324) (lf 69823216705591) (lf 69823216705591)) (lf 1080994218402152652) (lf 131954482479132) (lf 1080980466318344216))) (node (node (node (lf 43432789811215) (lf 1135019264605519900) (lf 43432789811215) (lf 43432789811215)) (node (lf 53331750412365) (lf 9002857859474782650376) (lf 53331750412365) (lf 53331750412365)) (lf 114852675792886373586534460) (lf 927851487487967304)) (node (node (lf 2080563215) (lf 13422362664) (lf 2080563215) (lf 2080563215)) (node (lf 6510288921) (lf 9445588739837034741796) (lf 6510288921) (lf 6510288921)) (lf 3359035) (lf 116557896908816)) (node (node (lf 62125695688721) (lf 138552693194836) (lf 62125695688721) (lf 62125695688721)) (lf 1876131) (lf 900827137522073616) (lf 426008)) (node (node (lf 1564861) (lf 1144030862041055286) (lf 1564861) (lf 1564861)) (lf 140203773452463) (lf 1135014319085289502) (lf 954849988058529820)))) (node (node (node (node (lf 1597579) (lf 16107044892) (lf 1597579) (lf 1597579)) (node (lf 5302198343) (lf 9371873843126332932172) (lf 5302198343) (lf 5302198343)) (lf 16846332147) (lf 15033720928)) (node (node (lf 114908697059465) (lf 102265185058846) (lf 114908697059465) (lf 114908697059465)) (node (lf 123709085556937) (lf 6936777490517815869454) (lf 123709085556937) (lf 123709085556937)) (lf 9445881521099733975230) (lf 1135039060579942512)) (node (node (lf 1368227) (lf 102266258800686) (lf 1368227) (lf 1368227)) (node (lf 2056403) (lf 8707718977986822127654) (lf 2056403) (lf 2056403)) (lf 3457359) (lf 9371864802941729341456)) (node (node (lf 64324987297813) (lf 7527109347266800336942) (lf 64324987297813) (lf 64324987297813)) (lf 16577798375) (lf 112163272884248) (lf 1135002771930857496))) (node (node (node (lf 11208351879) (lf 109955995041820) (lf 11208351879) (lf 11208351879)) (node (lf 5302231115) (lf 9371954912317672259668) (lf 5302231115) (lf 5302231115)) (lf 2023655) (lf 1135014320159031342)) (node (node (lf 116558232961156) (lf 954849988058726430) (lf 116558232961156) (lf 116558232961156)) (node (lf 102762974726248130400632900) (lf 7674638249566820237332) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 17249067249) (lf 783705503086903312)) (node (node (lf 26940786663433) (lf 16912449588) (lf 26940786663433) (lf 26940786663433)) (node (lf 8389369885) (lf 9445588746434104508464) (lf 8389369885) (lf 8389369885)) (lf 3539291) (lf 112155286536216)) (node (node (lf 9224227824150619963546) (lf 8265096203806836424750) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 15906726059) (lf 107214061027356) (lf 1135009369000722456))) (node (node (node (lf 11476787339) (lf 954865381221548060) (lf 11476787339) (lf 11476787339)) (node (lf 100948774286038799349235726) (lf 8781388844198808289288) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16980598971) (lf 131954482479158)) (node (node (lf 10671579275) (lf 8265096195010743402526) (lf 10671579275) (lf 10671579275)) (node (lf 1777815) (lf 6494001601647080685604) (lf 1777815) (lf 1777815)) (lf 3490077) (lf 8855148803294062952464)) (node (node (lf 61026184060971) (lf 138551887888456) (lf 61026184060971) (lf 61026184060971)) (node (lf 1843297) (lf 8781587032269226901566) (lf 1843297) (lf 1843297)) (lf 3539325) (lf 1134993975837704216)) (node (node (lf 69823216672815) (lf 1008922871206674484) (lf 69823216672815) (lf 69823216672815)) (lf 1957999) (lf 783715955963707422) (lf 1135030259721961496))) (node (node (node (lf 87420906365063) (lf 1135020364117164060) (lf 87420906365063) (lf 87420906365063)) (node (lf 62127843434569) (lf 8781695088973470040072) (lf 62127843434569) (lf 62127843434569)) (lf 9445872513900345000124) (lf 1144024269602144328)) (node (node (lf 999886538786652302) (lf 16107044904) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1777877) (lf 7010528451209908797478) (lf 1777877) (lf 1777877)) (lf 3522875) (lf 139647641436176)) (node (node (lf 131953275027600) (lf 139653010145376) (lf 131953275027600) (lf 131953275027600)) (lf 1990891) (lf 1135014318145765392) (lf 13690830872)) (node (node (lf 2105533) (lf 7822320309438543102010) (lf 2105533) (lf 2105533)) (lf 9372026984762365821102) (lf 107214866432040) (lf 327708)))) (node (node (node (node (lf 9463472261) (lf 95661135872028) (lf 9463472261) (lf 9463472261)) (node (lf 8486430125394151096454) (lf 9371900864724097204300) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 9224480056519836713138) (lf 16912769148)) (node (node (lf 936845489248239752) (lf 123155906297886) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 123709085556881) (lf 6936714443421567451156) (lf 123709085556881) (lf 123709085556881)) (lf 2105473) (lf 9663873040)) (node (node (lf 15302172834) (lf 116559910174766) (lf 15302172834) (lf 15302172834)) (node (lf 2056347) (lf 9445669805729839185958) (lf 2056347) (lf 2056347)) (lf 3473749) (lf 9371900831738748370960)) (node (node (lf 11437260579116744491030) (lf 7822320302841473335342) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 15503777959) (lf 123156241842200) (lf 116553870114840))) (node (node (node (lf 1122313) (lf 123151745187868) (lf 1122313) (lf 1122313)) (node (lf 42336231399437) (lf 9298240000213807661152) (lf 42336231399437) (lf 42336231399437)) (lf 2105589) (lf 116561319460916)) (node (node (lf 3691192343) (lf 8855274911780210950174) (lf 3691192343) (lf 3691192343)) (node (lf 9003002018649834406084) (lf 9445534687845413175316) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2105597) (lf 900799095143366672)) (node (node (lf 57727649128485) (lf 15033172022) (lf 57727649128485) (lf 57727649128485)) (node (lf 14832804045) (lf 9002857882564526833714) (lf 14832804045) (lf 14832804045)) (lf 3490145) (lf 131948911755288)) (node (node (lf 68723570860085) (lf 8855446057362144362542) (lf 68723570860085) (lf 68723570860085)) (lf 16846250155) (lf 107214866432028) (lf 954875276826345496))) (node (node (node (lf 112709673787525) (lf 918844280247222300) (lf 112709673787525) (lf 112709673787525)) (node (lf 131405532717199) (lf 8560036922513145774088) (lf 131405532717199) (lf 131405532717199)) (lf 16846250171) (lf 918841538850160698)) (node (node (lf 15944730714125) (lf 9298167906335885885470) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630359) (lf 8781397866791225835556) (lf 1630359) (lf 1630359)) (lf 3490079) (lf 954842291477217296)) (node (node (lf 97318524510351) (lf 131955086458956) (lf 97318524510351) (lf 97318524510351)) (node (lf 1013431976714764496) (lf 8781713136357328388164) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3441023) (lf 3489988632)) (node (node (lf 12819325087) (lf 1008908577555300406) (lf 12819325087) (lf 12819325087)) (lf 69826438094895) (lf 107212987351070) (lf 10603446300))) (node (node (node (lf 113811198828687) (lf 1135023662652096540) (lf 113811198828687) (lf 113811198828687)) (node (lf 53331750395977) (lf 6124985642184786214924) (lf 53331750395977) (lf 53331750395977)) (lf 70927023792239) (lf 1080976073842098252)) (node (node (lf 8191210140077751713934) (lf 900815587817930792) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 761931) (lf 7010555472807673069606) (lf 761931) (lf 761931)) (lf 3424585) (lf 7527055287578597376016)) (node (node (lf 133053390676130) (lf 95661135921198) (lf 133053390676130) (lf 133053390676130)) (lf 8929278100447367282850) (lf 107212987154456) (lf 16107044888)) (node (node (lf 1630403) (lf 8855392020763685584954) (lf 1630403) (lf 1630403)) (lf 62129856946281) (lf 138551552344104) (lf 113254932480028))))))
set_option maxRecDepth 524288 in
private def p17228 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x156c1a5855909092dfe227834b039e10cc24244f196fe13c25c6c44f039e06c2473c34f11cd2e1e28884fa96fb0ab415c4b7b869e0d8230ac217044d01a603484748c271854309824094c315042904a5794ee295c09a8a608a23156c2884b6f808201143ba4a6983ae29a252cc04714b110de223841f07550afe15782be874f10dc1d3844695b72c2458d818d15b52d9e1a984a9086a125a25dc4bb09a529a609281a494c706fc2344035806a013a474c353095a23a247dc34f099a239a47cc1a311ef06b447ac4e711e7153c27848f1855a081415b48ef88962e22292c55b0a4a0b42476c34f05460be41ae48eb8ac2145e2a3851691d3114424b48e785520d8a3fbcb2903ea054459641b182f606c215ec35503da2dba0edc34b03b60af23adc2ed050e0d6a11cc07b0471099e14a82668a7f071429f46dd86aa1b7216ec2dd05c21b760ef8b6e8be70abc53144d786760a7c1af423f8fee1d6c11f84cb09ad13a60d184d58a9213a211fc4d50eb623a411f810f021a17cc47a86dd11f20d3c17d8b9306c20d94479833b0552108c478836911ee0f0c5b344d589aa23ec47388f9094623d417d834f094223dc3ad8b9106c9239e3ad85f3821e2e7229fc45708ed13b61a981e7092e0c7c07c44d588e61d6c25984350fee135429f88ed11d623a40bd83530be6079c24b849b09da0c7c22881cb01f6071c473816103f5222e22d845906fd13b61a9849709da11640bf453f8202222a276c353092e2ce422881c6883f0acc22c841e89ab11cc47681bd11d112761a9845d03da1272161c2af05850afe10382be88e30abc15f40a38a8214fa034c3430766102c0344053814605f2028c0510002014a1d5c3ab14d1105e1f583ef06fd0906257843506a61094215845109a908fe12088fb086a0d4c210841711ea0bec5bd84b111f20d8418883230672125c47987f7039211cc0f38b8711da222c47580d3089a07041a6823f0a8213d40d6817b11d1105e20b8b9f1115105e20b81c9048223ec21a835308e212cc2398497093607ec476831f01f623ac0b081cb11cd105e5cf888b048223ec21a835308e217cc259847303ce23b424b841708a223e447588e902fe06fc0bd8b3889ab125418ac3e107c60dfa15ec3db090d09063fb875b048223cc5c284d684831fdc18a88ed09da23e40e084d50eb603442278421055a0bac05482bb057a1484445854106aa1554234849f0946090447a44ed8fee13543ad831511da0344210842d097e23cc47482ad015a0bac15d81bd057a222c1aa824109af043c47a44d586620cdc479842d11f10af63fb842116fa0d3c26a423f855a135c290853501d60aec15e830b047e0b9c17488f111ea23bc14bc4cb052d10fe27c84ec862b1fdc21f888b062a23cc2108b8d11ea0d3c5bd84d511f2070c4744b8d887e2e325c5c55b0ab1134e1a183c708f1117e06c835516de06d40618180887f0d5422f8b8b11ea0bec21f836088bf0c440ef80d906aa11c42f98b6f036a1064269431588be1fdc06c888b062a2e4c5be445f884e11c42f98ba111160d540ef80fb16de030c0c081b502ca117c0af843f03f52e865c288f5173f04143fb4b89869610cc0ec8484970b0d3c5c94471970a11c447987f717262e2447a4b9385ee0ce45c94b4983962d225cec8f517370d3c5bd454d8a9e15325ccc55117060aea5cbc51d08d215242a84b9582f6066a5c9c4cb06c111c615681bb08421fdc198847111f62e145c588f505f6132c5c38b7b06ca23e4225875b05d60aec29085410aaa11a425088f717230aa408686dc89ab1fdc5c384cb05f60cc415680cf04820aec17488ef06ca0a9408186dc84830bec1a585190a4214742ad85410a9214bc2aa84d501d62dec1b088f90676112c478830b048211b2114c2290a37146c5c7c54f09f92e36082888a97171fdc5c4c10f0eb52e1e054875a970b1fdc1aa834f16fa222a5c1c5490a392e062a68b7f8a9e15725bcc51b0a9e1342238c47108e7117421a83530966078424b4471886a0d4c3fb8b7911f211cc238849703ce222c5bd8b7d820a23d25bdc2fb09792de623081c694d310d41a983a706fe116c1f0849494cb0abc21783b906fd137e2a084de897b0cf425e8360873f112c234439b8736106400d837e807b045c1cf803c899f10dc267406987020f3a032c065000601a2531c3390585057e02b815e8737046c1cd415f82be052252ec109107d134e0528180807b00f409644cf873e0b8a091c115024511ee26784d288eb11d4188847a823f045408f44db801a02da1e8c11507a10f5608a8391023d0e6e20c818084c307fc01c82610736087a1c9c1fd005e0e4c109411d822a0472090c115005e0e4c09043d182fa05fc002836b02450da61e8836907a9021e16884db0a9214a2042c0850016021a52cca5d14b2298c0ac8a6494bb29a452e815314b529a60ae815114d12dde3b689130156247a280c5470a0129561a782f9054a0d7a24cc13902622952118c351093108ae118822b05c52dd61df81488777035c00e43b987760ee41904b738a9e146a5b8c237048d08e61a8821904720a2413244998432099a1fcc45d09310a5e1a7829706760d721fbc3bd029906ce1fc837107ed06c606881bd035905960d9831f036104be0b2812e96df036407c4b6d82f6068a5b5c0bf0156032a5b4c0a30301) (q (ReplayFast.packedGroup 6 0x30ce5968151161130c640f810f0f0d30be30b8583021e16c2616c805021e1db21c6c38d023d04be1ce812e98570ce41798b7a9853043c2de4c2782221cba612c1130d71308e19383469843079c03b402f864e0a0c1a3402b805600bc15743c786ea0de41fa429985320f1c20a450d846e0f64124850d090510762388c210585106e0bf841d0836125a610c02d015d00a60eb8b74804f009c01482ae96eb0f7c10b823716ea122a03bc0c300ee0eee06180fd01f603141dd4c1f84f6156260ec1c51837077c0fd4c1980f201d41b1410b81b203ea06ac10b0d39030e06a80c301f1305e05d81a2982b1ebc0bd87b69827117416e849689e32e342788b7e982308dc12c4c0f821a043c3864b6b821e1ea229ac281046e085c29a43ff850208dc1ff8b6a981b01e407d4bff86762ffa15cc2810571301e25c8c0691d311444744c0b87ba26f2604c1e300f203f2603cbaf16f60b5616a82d709d92ebe189831103ce2ebc602c1e7092d1c6e1a583490e35300e08088da97bf0cec5ef4c0185f20a941b245018a020b42474c47703de23a25ffc29f06bd2ff622683c308d52fee17c82a306c92fe603f80fa97ef085c3ad43cf86ee0f3a5fac17b039a06fc59c44dd80e6137407944d787b2135a125c32d040a092a296c52d0aa9138e15d84e303352fce2718b9497e30b5c5bd44db8002136a5f7c02b0722048a5f6c32d046e2da42018b6a97d70cb415d4be987320e5c1714be7864a0aea2acc559068d10fe21f852297cb08145be4b9d973a0e7a5f1c7d10212236a1fcc1b507f205925f0c55108d929860fb8b7a8acb10fc2b244e394c2138a5efc29d06bd2e560df8b9497bb2e2c5bf44e996fe073c05f817b086613a42af48f5817e068e0bd81cf08662e3447a81a297230f9c24d45598ab214e205cc343078e093a059c0b9000a02ca1d7c041172108ce17e83af0465082610483c5049d2f6e1748b6a97b3079c21c4bd78896147226ec4dd04b52f56100832097a7185c1204bd192aa0f944a8426387ca098a5e7c42314c50fc60f283f1093503fe17080fe8a37074c28d4bcd83ca125a531c44d14c50fb61f6877b05de25b21f6c2eb05ce1df21f4c3ed07d20dfa5e5c21f05c52f260568ac284970adc28f824a978f0cb45b8851f056d1436286856291df03044778bc58866149c2af4bc3871e083a2abc1ad09ee155a5e0c30704912efe0148210977b085c2a0412f806e04ba254c4a908a22eee21a8494977310cc534453d8a2e14f25dbcb8b0a22112c1ec8483059a096a5dac3b3079d08a6102832d04522df25d9c0bf0195135e1a580bf0866135c2b18482976309544758482975f0b8407c4bad865e02ac21182ba975707b45d4c45d092d2e9e15a8205004a2d825d2c05d1521137628b84dc8a370f6c2434455860e120a160c2f305810ee606c80fe84bf146c15b423b8772097c11d43a7874e115423b4025804a08425d1c38907992e8617d8b9f898e0d925c9c2fb069d2dd6475825496d708145be82450a3f142c28f4b69865a08145c98b7c94d3112c1a64a65878610223adc5250a310ffe1ff82548ab70cdc22681c108d1153e1de814a8a930f942a3c4510929150611b82548a6f0f6c0eb84888a6b0f6412a41db8896076a299c385041d086610c82328a63013c010c021004a0aba160c339058113e613883c3048a095428885048933109c5324485886629a21d5c4af07550e6e08d839a86a30bac5b5426786a2099a1adc137093104be08b812e84af0d2412b42bb855a0aea15bc2ad056d0d1e1a3835a869b0d2c24240f3869a03ca243c34b090d120e1a5848289170d2c245425b8692096a12ac34904a909661a4825889ef13e427b44e589f21392296c5410a59135e2a084d68a071504281450b8a8e142a293c5490a4d13862a484e08a53153c29445078a9e141a295c55b0a5513be2ad84ee861714dc185452f8a660c2a296c535061514ae297830a8a5314c418542d18a560b42293c52905a1135e29682d08983149c16842f5868e1d6a0c0c419014a060215fc2f5067e0afa244c34b09110d3e1a784d6867b130419e40538236014a25ec34f0979057e08c815e87f304645ba43f786a60fe21b1c11907ed083e0fe820e842707f4109412d822e04b20a2c11902890d7e1a7836286bb0d3c1af42c1869e0d72095c117025504a608b8128824f045c09342af855e0b0211dc201047508460fe821084cb0d441324365869e0d9210fc1ff043d053608c814c828f04640a3414b8232052a0a4c1190291098e1a8826284d30d44134449586a612520c1c11b0305060608d818082fb046c0be417f823605fa5b3c11b16d103f61aa80fc81ef0d5407b40f986aa03e224bc353092d126e1a9849a852f0be414b443988a22d9a20fc439083d0d861a782f906c12e661a782fb06c103fe1aa80fe91cf01e406c81e901f70d5407d452186a20864171451d88462e62284c34f05fa131c47342b985d20ab419b83c3040a2e7c15c85210a3a15042a485550a1211ac073824a973f0cdc07280e308d6092c2aa850d8a8214325ccc2ad066e070c5cc4b9d94c215525c7c21716e208945c78506973311a40568b989727146c11148e785460d9203bc07500ee007222ac45508a60dfa27fc54909fd0666098819889b313e426c433d867a239a5c8c0470dd12576136895c8ab3) (ReplayFast.packedGroup 6 0xa4c1324ad784e22f32551cad715de2a8c0c38ae895df06440c28abe95af2bb4561818b16812a6600680130105177e2ef810504bd29d60f78b06877f173c08285ea80af015c0a64139804607d45a641378aaa028c56b4023966e2c7409c813702622d6453a802315dd0ef602b81448007000c04140ff80b203fa1dbc0d908ba12741de81b6876b31bc2f542598a222e2c12c434d897230aa187c3b7076a06da144cc6b0861051e1df814684330a2410c430595321f0a12cc25b04b20b3422a426580f62e5c187831304ca0b7c07b4087810e0d342af85630a4e137c18280f2810f0c24181808701e531e60eb81251631125622e849497db0aa45d04be785f612c45bd43c1878205221d6c805180e2244080876c87530eb41d4888a8977071425d4ba785ce2f9a5b4c2e916d12e4613b8bec971f08845d3438f894a0e3a5bac26d16e900a6219802891df0d2c477445f84da2e3a0b2c16508bd0ffe13883fe921310d42598b908dbf1b7c021890897ab112c23544bb88ae12ea5e0c2b117a91c6603987188a2b085c06984dc89ff0c9c63c44d38a2a13fc11244ab88a212ac269405b80b62f0263ec007003202ba113c03f044d2f0604d809f00d609ac12b45f3884217ca0b2c11b023205925dec311092d089610b826d0449295e1978a56851f0cbc1474703936601bc38144658786250209ec245027a11921aec26d17790a2e145835c95eb13840cd44b5855212d41b2419d827e0672476c21715e917ce17985f2840712d4476413d8406108409e428f8156295a118c28f046114ae138807317810b2611b85110a560b242a04a638aae298a5c8c1e517211d963b280450d5131ee11b82170a4e14ba267c127025200ec26743cf86d60f3a5aac03f02692a663e982050f7903c654c80f116a931e611b826f07be31de162848898eb09bc6114c138ee2042444a4c1182e607ea5fec1e117512fc6225855897d7079421c4bc187ba30422a2c5430a8a2e2c283834d06022f025f2c1ff05620b8a0cec19d17d5172622883e7095612522e3c55d11e606b22ddc2ad065a14a200ec5c70b92007212fc5bd0b760072111c25f04452f361ec848911d630422efc5dd0bbe00722f6c5ed0bde00725dbc0fb01fa0c4c5f84bad878622825cbc29306ba0b4c16b8265063a03da5b4c32d17c90d8e08b83628eb312943ac48e986662ff2256c4ad11d12c862508bb684530ba41144af585d22da229bc4330a6d2b7e0f68c1283b712840ed4ad7864a2f32237c2eb17590c86179846e847709d410b825480b30c8402c823a89f308dc19984f894ef03641aa845706860c8252fc23715e9188617782eb0d15183e307862094af108c5cb82ba8c1f183c1e1861c8a1b09c4286435b8aba15341cf413d85e60ce4238413b89960bec5bd831106ca00241bc837506da00445358a5f18020a4c09e8ad707e60d6c1ec8b21009e0ec4096812314ee295c09d814115bd31ce26582fb06762dea56bc375086a12cc56b4c71889e112c3344b15874a2c5256bcad709292c862c081010b5d2bc61ef863295bb0f741ec863894ef29dc590813315e129ae535857d020e15aa535c1010206159a52fc5a50202173a1adc5d3020216a209ec5c50202166209ac13514d60d6c56e813d14bd31be5cd8c5f98be31b608481050af902e615080b898cf168462ec10d0b9919e61358233017219be33c826f04fe19ba33cc67904ea19b205cc1fd040202e2580c29504c708040ff826295c70024008804f054e012a535c13514d62b8c0998b00846707f40ff823286ff3174633837e98d70bdc1574c67894e319c2e8810f0b4d319e633843903ce31ac2d681090af931ae21c81e7020a31a6087857e98cf1294632c5d318c7043c2d44c618156029c2e445e98bd2317e2d081010b99317630c837e98b707740fd4c5995662a740988aa48cef1a0c33b82050d1d315e2578bba87670ecc1e583b509290ffe10b833505e208140548b7d16d2146428883fe979b0b9c1a34a65850a2992237c339055d07ae0f58ba888cf119c180846e877b015c1de8bcc98ab1d1c623cc470e55314e44f8c518efa040440a4c4f91461e04626c10912e9312e62387471893043c44f4c47820a3116080877c8c6b18d431b837e81ab041408480d480470e1c0118122988704143eb4c4187b226ca619c39d025100de01b812686c704ac008837e859f015c1b141a18fbe1cac0848814833f0684167819e981b0bf4027415f876e057a5e6c16302912c960f18c0c890f0f7c2434af5842e09d412b467d87ba09ec12c467b8cfa19ec00e4ad786f20f1c5e683f294b72064087878087670ecc1e54a5385ee0d04216847084970ba4125438987020e242234a5185da09d41a347f585da0ca41a3451b889e146a3acc27b07b20b1424182c7059a0d1c29e8254858b15842b18517014609541628346871f0bb4143855887171fd4087875882b3046408b811b18662ca457a81591649050e1c5838f08e904d609a813f0272050c528413594a6050409a8a5a94a72b5c52943c986860f2423c4c3f901224fc0878770962b072c0928b14917f22fc08087b4987b043c3b94c3b82ea07ea570c13502722b82303c6050c0e05ec304419d8a4613940ce4c3990a2043c3d64c37877a051a367c10502221b3a56bc13b15ad30d60878806986730cc0a9815d15f5))) (q (q (ReplayFast.packedGroup 6 0x18143068611016a02ac1378aa9156e05445574067886a0bf4223842b023e1094254823f00ce17241f083e3054e103c1b1813515c6090400780070095019e21a82fd088e10ac08f842d173612a4228843906a608fc5ec8beb03de07c421d8135045a004c1a18479049a00ce059813080272ed423c830d01660b8c01980c7002600140338131826206820cec02d0421027604e8b9b013a0a5417d823f093e1344115805109ce12843708c2b16f609ac05983230676019422f83af033a2034404880f102608541788bb316f22da20cec3af12622914073810d149e1bac37786e90dc607d4174822908460674526445f8e561dfc3bb87750ef61a7c148805d05d208145b7845f0ef1139e3c18267103508ae17d849f069e1b845f68c2b052608ac4ac878312c625ec4b8896b07fe206a115c49f0dc20a4c135839706262fb417d834f089612844af846512aa13ac4b38b25005208aa268c23f12ae20643c08943126e011c17880bf014e032c2688b7308160d3c615896116d225ba14ac49f013a139c14a44eb902e1dfc08088a089cf127c5fd8b9b1802102c25088170efe104e08686f2881720643c08359821a1bd214ac81b0f063004133c10d0ded027604e8c5512ca0274118c10f02121f7a10ac91d100d02764b2823f093e2d344f584a3013a1e043b687710ede2cfc0af81250ee605ec0cf84e711e62e34395409d822630fc251823f093e02fc10a84eb013a089e08786b4842b10cc2428913124a057c48b81cf16d902760878503093e128c252840b02ea02fc21982ef047e2064402815f03ae121440584d5089e157c385848b10220f5c14a807b082608c4133809d0746203410a8359044d102e49a897902be102a5a6cb5913d6127c25184a516e22df45cb83a7186a2d3405f8433089e102c087817b0d6a2c942ab80cd037623e25cbc7710d3e1dbc3b98c09182e1caa5bec11302221caa5b8c0d902be2c944f8878096b3127c4f584a3167e2d640af88e713e12d661d381cf169b043c40443a7821e202a0a1ca53085a0d040a183a6967f1e043b8815f039e1dca4b2c93f12ee1df4628889f12ca075c0e783ad128e036459b496598a2227c499849f12ca25d41e6815f88ae077c06c81c5036e06d436e810b03f606040af496592ee314444f877d161203644b28b37964a2cda4b2c44b127e1df405f8433047e0eb424284d50abe122c1ef896503be1df4085807b166f1bc4086881496130f3449948f7818605f45844173838a05ca069c0d30a8f23dc0cf443b825230cc21d854681fb03f407d82e1063e3012577c129006e049c1ba800107752bae0bd8ae783962c220b9c17318b5036e00b801b01b62f02572c77101821d1a54fcbd90202312254ec10d0ddd2a2608686ea8453011c0548228950f040c37749e193c21dc21c6c38d07aa11d2542c10f12ed24c60538930950304044064a7f820e1ad253ec1030d3d299605d8c0894c7071c0fd49f596f2032a498c0a9126127c608986f4879b1df449f894712ee02fc1e649eb8f06279e087881a93cb228c084878093c3040444a495d8202228a493c0ab12432fcc237491d8156029c4094613885a184a30cc61917a5246e48d827512b9246e4a9826f129d102e4a488f5102d0f360d1881487030e0420583cc90a3108417b82c28f5b246c5b4471f821a1e8202dc217046e016c5b8425b842e09e412d4437886a10da22ac435095e064c223423b94a20f7c29c85111716115411d470f81522df2232c09b18722e6c4f8409b8f5a214438f83970676279442887ad013627ac05489f5066e1c3c2658c010dc22784135829313ce08dc2328bda92371464288835c8ecb10d45d4409b970a1d92013c07900ee009c010809a8ecb21443d6871f821e27c2387c8510f5a0434387471d85f6132c1b24715870a111a388c3f5063b0d9c1ca8431088d08be193826f045d082e18e83130536082c02f82508e17074c1ef844f0915097612e81b28e0f10d45de8be6867f0cfc103824e8dc30bec1b246df801e005404141b9823604640dc46d587b60f7c4b343ad924208ae639822a872f132c5cc422b8456131c115891b0eda30ac5fd891f12320bac196820517da2e84370829100862474402805d08bd08ae491891b0eda2e6c49283ad124e112c25084cb170a247c402810d05721b84600891884270e5c5f4822b05ee084a0afc15f03f211d22a1c1e1087109f61ec827d089629942a186c58a222e2c2a086a9859a120a145c33b0515171e5c088e889bb085c26e455783c630422a6c4cd17bd0636354818d0e161aa438387110d8a043c47a871d180e1c7a29ac17b0b8e2dfa24dc44d038203440d6448783de07dc0fa8b36845f0f7c11b82c5090d064e1d5845918ad0646226855708d1063e226817b037e298a0c6c6d502021b120c5c435093506260c486df008e010438a41898eca1ee20c3c22f041d00f616b803b807a04b401d82e28263061c0c480e301ca2a1c0988a88830f061c53e80e7153d061e0c380e7156a04c45534187950204c453f4185830e062c0c68193030a2af20c4c0e301ca2a120c3c189030e2bac0c78ae4830f061c0ca8ae683132a7454f8189154106360c58ab9031a2b020c5c1970322062c59f42cb83c62fe2070c3c3046e0cdc1ec844b0696085c29a8bb10a260b2c283854d0a520924070846a84cb) (ReplayFast.packedGroup 6 0x301c40d82f9097a206414b800507fa0f0c1b4871d09960a9414686b500ca204413e8091152106860d087df0e56132c6008a7e834306843a3818514f9068608681010d9606162658c0082fb1dd4406818502f9065e38e839706760aaa0c9c291173d06162658a8111322e6c4ab826512a2301c4ac800517fe253c17d8b7b06ca0c4c1548b2512aa0da40d983d907862d9202dc2530daa0f744bd403f844a00fc02d417d821a1ba20aec43303ae2dd20a3c78112f225bc4ab83ff12d104c6174820504da085c111411d82061baa06dc2a504cd032e05f8484818f075c0e7891680d301a40848c4680d31d1c62487de806b004400d80c717c9004e2118926800b01a404e8435093e001400981e5092e0c7c01a89750f0231344518b2513e100d604e849f086a00140f28497063e062c1f581eb0836242406580690026036c01a84a70efa24fc0bd8b37113e2fd40e681f5165a10142038b4707022d1206dc9730efe034e0878816819701a404e8435093e00140f58013128e252c2538909129101a604e849f000a0794383403386222f9a002c49f013a001417d809506ae0eb4009823f08e6301c0e3803300d2202440580db100d01a64f0812500d21dbc080889280d3014c3b98101112d00ce3c0895d10310016009809d047e127c002803305aa01a40658c4e80d301a449940cb85aa11cc06587730ee21d1c22681cb02f606fc09280d2819711cc17b80cb127e251c4b68125039605ec237843f033d032e17b82d5045a108c17e82e50212032c023889880670bdc17e82e50026027411f849f075a24943b68919123e011c4898423019500160028013013a10d411f849f012a00cc30183ad0c022494491891508e61db448b8913023a04c46028109112104c61f189130eda1804301843506a60c4418f84590756111c2108499123e2ddc490411d837e05ec2398bbb0316064c22a845903de07c41ea817f00a62b8459d409586a630cc2678317177500ce04e8435093e2ff40198013013a08fc0f781e7012a24fc4ba89471266036e0928052812b304c11f8125012a1dcc0848896812b004c4f2805300d308a43b7405382f606fc583817f00a60f4420c8aa715b2065c5884033800a004c04e823f093e062c3b28c370eca106c0198933127e02544a340338eca106c21a849708b20c7c188818b06a600cc305860912921dcc49583e307560c5421b82ef09320e442108113128a1b9c065817516a900ce3b2841b006601a406d8067125206fc5838b3902ba2c9a06dc0a50ee225040898c3b0dc9029609281cb15ee06a458740698eca071a033c12515cd00ce4a18095126d0016009809d06a608fc239803302da00d4002831708b2051c0bf80670886133c06d806903ea08442538943129602560928aea80d3004c019809d000a11641fe8473028e0d4c18b80670886133c06d844102fe0c7c21a823f093e01a40bb80a509da03ec16f8099012a08d408e84a714b5047649f8947162a254a052c013006a027423980a5127e25d44a38bf5113d036e0f781f100d1019e009809d08e6001422c817f028e0c5c01a803306a6127c033818b03de07c403484cf024e0bdc00084db023a0612033c01300ce0274239800508b205fc22d8311006a00cc21a823f093e30cc24980db088e0e541bf8387070a11c409884a71286252c09281cb15b504c649f896d12ea251c092842303962c6a06dc013013a11cc0bf8035047e05b424f82d5014a24fc1088975128e227c0fa8bf4814b004c25389e480cf185c253861e800b004c01983fd013a11cc21a823f093e2eec24b8c33186e07bc0f8806906d60dcc1598377023e0fd4033839b02fa003400280a501b63034222813481b7111c29083b080cf004c034836b023e00d411f816d013a11cc20f84210882109c09a83ed007e036c49f8067128d036e009809d093e129c3c080cb12dd01a60098035047e05b404e847302fe084425389431296019e092801e806b24cc253893680670eb42538924803f2bcc57e81a915f5004e04e8439095210d424f8013088207bc03484ac802708c404e843500260d0c25681a1084a127c228843903de0f240338131047e12a40f28c33071a04d401f8bd908e62e6c1eb81c906a6036c1f482150efa1dfc3ba876d0ef22b943b98747050e1452009c231093e02740338131047e10e425481e5186607bc1c6813517b211cc5cd8451086a0d4c00984ad08ea0d041e780b302fe0614115876e80270e3411f842b088610b40198013003e00d2118c09d087207bc255849f086a15241fe8bd908e607940338b9b09520f5c0e482310efa1dd43b687790e562b943b987470482034426e4231813a2f645cd8231153e2052120c91b17a209fc4ad413183e210e2033c09d095210e40f28c3303e208fc04e8435093e0bf4223842b023e04d401f8067084a2e6c2548131034208543be877f0b0a1dbc3b683e902da1de4239827b02fe1dcc3b8817b165d0856216809d173608544b68bd9045b042444e4215893e02745cd8215045724cc5ec82298212224a10acb9b085a0fb42128421047e032c4b983ad02da0846239817f128e24fc0bd812515f5032e055843502122e9c291847b06a2032c05d84ed1129068604e8b9b0c2e160c0848bd90ba904c621a82fd088e10b430c85490c2608cc14c8241000e006408c86010b06)) (q (ReplayFast.packedGroup 6 0x29404e81df03c6079c0e480c300b6127c2508bff136a031c09383ff135d016e06b8127177215745b984cb027211bc02d4139899630044c04127830a269206bc0bf05e2035c0548127136a0ffc2658bff135d049e156834b08662ee42ae855f16e6149c5b482171726269a06bc0c7170a2664069c8f51309031e5c289bc818720c441084a1042a2072052c09d00ea078c0f380a51386272413284bd067a13144da82f905e6271c5ff89a5137a26bc1ff8830814b027403a81df03c602944c78053133500fe1368217055a0cb410284c10a4a0b4428384fb0a2e00fa052c0a5093e0d2c04e81e304ca30ac6008bff173626444d989bb134626b405f8433055a0bac1968217040a13045b9870f105d029603a81df03c602944cd8b9b1339029604e807503c607240528265170a132c5f68b9b137620bc6008bff136627144d183ff135902964c78215130d027603a81e30f2602745cd8796813b079c0f1879903be1e2403a87930f0e0724052809d0f0902962508bed0f290276105872c80eb077c0f181e7039201d404e80a50e5a079c0f181df00ea072404e80a51062079c0f181df00ea072404e80a5103a01d404e84a30392079c0f181df0186029608787890f321e14251820a813b01d40ef81e303ce072404e87890f321e5c3c2817b018a2e340de820b09e6127c25284e109aa1e540f781750f0a161c2c480a501661e443ae819f015a066455a40c583c61cb404ec1e3021e20740f381e3021e20c40f181df00ea027408781c90187085441040a585ee050a04ec1e7013901d60f18c3080b730ac600899e80a7261c01dc8f51055007e00f803b006f078c01b403b803e00dc1aa807911ce2c94604817100a60c6406b82d705c200ec1b8839d029605a2029c07911ce2c940b8816702d6035c2a74037985a0eb200fc01f047e053c092803715de031c093805303f22bfc0b6805b180e12dc069897280b704940fc8aff02da07dc061814f00b6031403a80fb152a035c0aa814515ed01d6092814f00f60ef457b80a502ae019c58c818306e6093202dc1f915fe07dc587814f000a036436e810b045601d41fc81790302067c58d84d508c6157c58b8bb9061e25ec0a4840d15ee055c58c4053824e12cc09381f903ae072c063823f006e007c0a78aef024a2534085807b00b61334029405b92d6053c4bd805b036605b45814127818e08fc01b801f029e2bbc0928005163a072c0eb8127129a042c03d896b0272306c0ba805b03662c8a09cc005047e07d440d8b05021e05b44bb8bed12f5049e6038adf074e251a063c23f006e007c0a78aef024a00140638b1d0396075c3b98adf0f05031e01b80c70396075c3b9878305ba042c0fb83b6818f007c01b823f029e2bbc09281f915fe05b4264877e806f08fc0e481e703be00dc062c0050ee6253405f848509aa157c29b8bb9018e2522029c9e712ed00de0f381390f0606dc0ef823f024a053c01b81ef00a624e201bc037024e031407b881b06260e5c5424139839208fc092800508662dfc2af84d5033e06940bd80bf0edd045e09281cb161a2be458e81a903de2c4a00fc23f002a046c13f801f02e21804092823101b2077c0fa83f8803f08fc13f8119022e007c170813904620494300807903c6059a09cc117047e00144738bab03be306c30086230376075c09c427f899630ba00fc119022e046c00286dd1812182430081cb024a08c4264861b02da121c00f4231822e046c0028607161908ae0a384bf02be051a063c14702ea130c60e81b7004e031c0db80270116088c5cb810f1611031e1118005018e08ac1e6820b187908ae11180050462251c1d6877d04562dfa118c10f0edd082e068844f037a14d20dbc027044625dc0878782804f206c1188223028e20540138809039e075c40588e71009009e2d885b3000a06dc03c81e311ce2c94604817110120eec405831305ae10cc5bf872b089e009c2b182ef1026028c0178325101e0e3c10541b7800a201413f880b08ae036436e81df038a042c40482db036e01ac03d807508660f044088ad714ee203a13fc8090e56001428d822b8abe135405f822a84fb0bbc2ac424187b21b12118c231028e090440b424d86ee0fea105c20b1019090640d800510121cac40384bb09d2202a118c223102a203c403881b0e560bbc118881100f6202412081c9039e042c4054241901201ec0028215101608d60ef810a842b10cc10a8b7e8463001463a853917162024002843316fe202c4738805045b075c27f422b890a08fa114c4bd05ae1b72111cb9b028d08562b28210828f296c0a34211817e2db20a3c9750816206406e8bed05f60d3c4b0822109962e141b28293028d07ce1ec81a18d8a152a0bec52d11d103760be80db8a12084406d877f0e3a0a9420940db842214240d08c0705f212f41ab821501b625f43c080dd180229541528265062625a4592827107b2250c1d681b303ae07cc5ab40dd85f212f41ac40db842a0f0c10882f9097a0a5c28483690342301c11180dd01b61c72111c0050e3a132c1528065174a1a7a06ec0dd030a0434376828d0e3903761e182f9097a0a5c1b48c0704a608dc13883d901ba2954152831316c62c940d940dd88960d2c19a800500ca132c5488a4301ce0374296846a842b084414b87770e3a0a9454442118a120a5c40788170342) (ReplayFast.packedGroup 6 0xd2411b817c819b2ffc615867680c307f40048201002e0cec14e806104a1024604880cd18ce0334091812d822215f2091c113019b024406681230b521a5408785d28247048c09685b8806b002400d80af006904b6091858d0122048c0878642824702440a2809d034e00241bd801b030602bc01a812d18c2188409186550d1617340bd81bd09c62ae40f7842308721a4a096c01b034e0dec0c18009015e00d4259837906fa005c1ba836d002216442ce857d02f602b455f837f0b4a24240ba814d025616245598aad02a22a92091c01b001202bc01a8091028a3184087801b034e0dec0c184b300120de41be801706ea0db4008825f02f62afc1bf812d0b5e048c0998c58806b10d4259835303fa0bdc1578311180a00d209cc27504f6170406285ce819b03340b38c29029503360a5816702aa052409c81cf086602fc177844f012201541bc837b06fa0dd41b6809d02d205e4264810f0b5a16dc5928557019a06ec47c817b0b7105e608785ce82d30dfc60f4167829602442e6865511ea190a0a5c1490ace16240a58c09017615f42c881a30b1905560488c5e829311f402a837906ea053c1fd814907be053c0d3837b00360dd400881830b2204ac0b381551615059e092858082ab05ec2c6414b8122317c2bf414980aa02440a480bf185219520a4c0090036005c00881490caa043c12f414983a610cc385855f09aa084424285f4828b15cc0a1c5670273043c2b541378966062a099c1750c3903d60fe80090036005c00885e714a617b204fc1050b9d027604e85cd066e0cc404f40b58012006c00b80110bbd0276194809c81230bec02a80090036005c00881330996024405a81370272179c00e871d180e12f413580f50d1e0e5c3288313021a1bbc6008b250ce200a43164139816a0cb41568055026604dc11b84cb05f60d24004801b002e004425e86e1027216b42f680d1015211342978b83021a2da42b682a50bc504e602a813309961b8413582fb097a02d409b80090122006c05881fd002e004460380f50272097c2e981cf02862fb4063856b009a17041028043005200dc53941438ba6174411e805506f20dd41b683f30796173c09dc3c309420f645b2413985f612f460380f5065a0ab411b823d09960d241bc836d01a202a42dd830b0a5e157426c8b8316d204e41e5813b0d2e1a6c32c83d9039e10cc245413b81520cb4175870f01a2070423780eb04862b4432384a10c8904e65f680c7021a15ba09bc23701220bec1a4859d0afa15fc156832d01a2301c25e80f50b52164418581cf09ee06c42c640b5816a31cc2cb40b580aa04cc04880b518e6170c0868570816b132c17d83490012006c00b8011097a0d3c5f68c010d02179433d867f0cda301c15682eb042e192c34184a1016904ce03a8a6a824f0f6402240f797da1bba07ac44f089a1a6a074c26b04f608cc2d2409d86560c9404e40c9840a0bac3d6835d0192134a06bc05504ea09ac33c82330ce9034e0bd8ab8818f0a8c11940c5854e08ca05ac0bf178a2dfa04fc1fd0d26294c345409d83fa002400d80170022007452985d08137010c061409183fa002400d80af0641020e22b805b86aa03645e040558c9a18f402d868500120dec00d837506da00442cc80b501560bac02a86890862108c237852308f617e4096812317662aac0998aa080ab16645cd80550d0d01d65f6813a80b72e14343859900ab043c2e2404980be012404f405385f612c42234045842e081427c403b865204dc5e7403982261bba000c00103be078c47e878900a6077c0f180010df600ec2668bfb132a0114615899917be265c4c580bf0072014617489f516d100e60548820800300ec000800b85221c72000c03b00020c4c1cb4001807613345fd805303c607bc6158bdf03ce000407b82d7017612f4059805b00a2002c3c387990e5a068c3c2400b81360bac04e8075001606fc0558a4e801720740868784800300ec000800384d61c72000c0f500d600ec2668bfb00a6078c0f781f118562f7c0f3835500b6000400182e5018e0274062810d0f19000e2668bfb17be30ac028800300b6015400584bd0122098410f839908220d9c1b883d2800301ac04180390001031e615800300b601ac02882d305ca0274062805d018e000404140c780aa291c0728a4480072a6426d800301610006615800100a2136c031805b01220b9404e80c5021a1e2c3c6879101861e3a062c823104a20a4061882681232dec18682e3087a024202dc05b03121a84175809c8123031406980c714de29b4074809081a7293c52680e70121031e0638a6701c6024604886b6818f03a40ca881c818b292c5238a45032a039440e40c3842e081411b8225170e095a052c2170a02089204ec6f90e0a1adc35086ef0dfa1bfc38d8701017e113c21980d1055a0cc463d409b931a031c069882880b7016c3ae804311fd01d6417810d0f2d016e02080450f1500ee01d80c500a6078c08781110d4100ee0f1879303be078c4cd898f130e079c01d89c280a7077c0f181e700ea027402d898f1336014c4e1405b814a118404e81e303ce099402d809b017e2fb44e389b1069610cc5c284cb137220b46008bff055a0bac05489a113562fdc5b4409b97da026a02dc0a5013a077c0f181e700b6262c4c9844f09422e144c6881f12fe0bac28e405b84ca)))) (q (q (q (ReplayFast.packedGroup 6 0xf6463985eb08e617c4265837906da2e6c2f783cb028600fa00eca6b00ea000600085e90007000c02a837906ea0db401482fb003a301c26584bd072e0fcc19d83cb007a15c42bc8577027615d201ec01d007a173c08685a4807b0074603803d0ba604342d4403d80aa0f6417d84bd06da0de41cb833b0796002400b806306ea301c1f980110096183c547808f14f10076063854d01220154004801b002e004438e8b8504d600f42b585bf0b86170400e823505d201ac04d857c807b2e14004854d018e03b404880550036004401e865f0cba19841748593009a02c4030403d872e0c8c38e826b170a0bec25e84c7018e153402a837b06da0b742188447074600f42cb85950b4e16742c68423026100f601e80a7015218fa01ec10d0ae215bc47686ee8053000c00085a118ba15ca001c001012201541bc83750022000c33280d903be11cc59286950caa18c41fd812b07be31e42fe400385f60d3c001802917360db41bc82fb069e2fb41e5809100aa07f41ba8c07099619ac1f986990d36300406688e715ba0f0c5af4029980e1a0a001c2fb069e2e6c5f6809100aa0de41ba847d07e6000c33f86810cbe192c0ef84cb07b212844738b5d03ae18aa001cb9b06da0de417d834f17da0f2c00188e70cce19a41ec804e80072fb40018b9b06da0de417d834f079600f402d80290cce013c334405b8c6618dc027c4cb078600fe2508b6480532e6c1b6837905f60d3c5f683cb030a00a432b86590b7a192425080e0805307f40eb803f00521124225805b0672077c346820516a500fe339867503be0f0c5ad403d87b22bc2000c089025a027c0418001007a036402a823706ae0de41bd837d06ea0db401f804f0d320dfc0ef8b2501f616a431c806b05de19f429e802e809f239c0a4403f828a319201ec09100120044335859303ce12cc0c580fd183201e409785f70c4e0f1c06281750cba013c52c4001811204b404f8083016a0154048803f08fa09bc0fe800906f2006c1ba8001029631c452984bf0cc218ec05d865d018a16fc05b83f3017100061aa82b106ea0f5c1ec83df0cce189c000817500f230240b582e1007900fe1ab834903fa0de41bd837d06ea0db41bf84a30cce19a4062817514a61974330863b05da02ec1ef847f0c4e299401f40bb8f5a02b42df40b588fa0224096809f0106015405a849f0176035c0af814c8177128c24f80d907be2c9405d40d789460de41ba849f08fa004447383fb025602ec0ef815f18f217fa05dc15f0c6d02d61378327046e03a4077843318ee10cc07480b504de0c9c1a483d901760bbc05f83470ab214e41818525042e239c06b40bb81d202d407a82ed042e09bc1938349068e156429c853b0606144452f852700d602ec1dc81e90b1103d62d280c50b2903be05a88e70c4903a60e480b504de0c9c473810b0b1201ac17783470a72144412c8a5f07b2035e0748628816b09bc1ef80b509fe07240eb810b00d6096429c8c7505de164205ac26f064e0b1c16683470a7a1502041c09100aa197c05a88e70c960524315868307be075c21980d7010612242b180a3068e0bbc2cb40d7893e128c0af8680816b015413d866f018a19fa041c35706460c0419480830265027e04480b501ae027c08285c2813f022405a80d7012205a404480b508e6035c04f80d701de04142e940ef80aa04e463781050ba1035e1ab809100aa07f4004837906f6006c1be837506da17942f085eb06fe11cc1f985f102720f642f780f514a612fc2bf85ad016202a456940b581ae01540488089025a03143378173020a16fc08281670ba6031408285c10b860bb410b8105069231bc0aa81790a72144452f80ef016a2e2c2198b89060614920bcc2ed18461fd43404173818a024402a83d702f231b42f285e3064e0d74288853914a2127c1bc837508e60fec2f88173094617ba0bcc5e102d304142df4167886a12bc24a414b864e08dc16286c5090614e41638346828717941e185ee825b04b40a14139864e08dc2258758811304b40448142825b044c0964089812202242df80910112043c2c940e9818a18ca04ec3a50c290226239808906ae0154004801b002e004404e80e902ce04e42e9825f03b210cc0b4844b029505a663785d082cf0414074c0e901af31a42d640b9815a2b4a044c49f011202e421a81ea81730dec1be836d06ae0de41ba837f01d20efc05c815518c6128c08285ee811303a4239837b06fa0db41ab837906ea0dfc1fd80890d3217c405c810502a902261bd837d06da0d5c1bc837506fe128c04480b90769022600b8011011201541bc837b06ea0db42f786350d2e01cc1ef82a101ae2a6a074c05504020de4158837514ee239c0a483fb01d2055408785a7094616a20aac5d10946174a0a6c6590946196a074c8e704020ac453b814d01d2043c2c840e984020ac453b88e7029a318c074810f0b1103a62198357013a075c1ef823b021e16540ef80e905362d5a0a6c357013a002400d80170022174409c85d304be16dc219844b03ae052e13e857c829310d40a283c70939051621a84af1755023608886ee80c3133461580610012005c03181fd003600440a285c1003a15ac102826d0086292404680c2828b133461581fd021a15b42b7818d180e081406480a90af22b3c1ef848100022b12099c6930d0208bc34d4123889a) (ReplayFast.packedGroup 6 0xf400781bf0066001c2bd873d0e6205ec21a84b3002a1cfc2538b410032124c050872d07e21ce4006827b00761cea00cc1ef026d0056003800f00661cf401e873102f6117422c817f037e116c484872d002a04dc0f3872701aa05d405b4015800e1cc400789090e5a05ec22e845902fe124c1f1801d0e51003e3978007809600f422c845d009e001c09481bf02fe003c249845b08ba0c440f881ef17ce20ac427817b00d9003e22e845902fe012c0278007025212cc188818b17ce20ac427817b1866019c4004007809e12cc01e845d063e001c410811302121af43f3884703ce048407d818b10b604bc03d84a710aa1fec13d812502da2c7c04c8b04800f001c025803d037e013c259845908b6117418f817f001e079c0c5801502f6044c07d812f00ae006441681210d6d00660e58b390fee23da00ac4650242044c35d400f801e004c08487e4801f02bc0df84b308b20c5c1a98063006a0bdc08487f10fc21f9421b817b085e0c5426787dd026e049453a4007809e12cc025803d094e0424051800f0236005400380190b6a16ac12f81e70141028e02584b3009e00f42538449037e0bbc147810901d20bdc01a83fd0652116422e802d02fe108421784690aaa028c17a8347005e09ec08b87e90fda1fac1d482070431045e259845908b6117418f81e701f6062c097805707d2209c42581170ffd03a622c845d10521fbc0f3817f109a02860bd8b48805b12cc21a831706220d4c01a82f7058611c4223841d005a0ea402680a104260ec2027c31f01d22c94095804f022615a2027c12b063e03a4592845d009e044c35e404f896610d41f881e503160034095831f01d22c946038909009600f422481bf00720bbc14784a7009d04ae0748c07102903a6259843507e207940c5831101d204ac096800d17ce21ea096c0e906222f9c2e5412b809600f4237852309ca02ac21180e902520c445f38b95109d04a622e831117ce2162074c45d01d204243f340e9921203a408487f081d3012c01e81bf05de12cc21a83f103ca062c22484a7051e018c00680af821216aa006c2f707de000421a8459063e0c441a9841709320034161406382121fba025c033107e12cc01e80630fc6079c0c580e90252210425380af103a30cc0258b1c8253018c3f18033107e3094090c45d0966079c228812881d3117441a80af103a072c41940af8066018c3f1831f164a016a031c03314b900f60748451007a1d0422e80af08b205fc228845d10ba214c0bd88030966062c228885308ba217418f831117ce220c03181090fe602ec592812f00ce20ba07ec7f3020e1b22074c451007a1d040f387f3021200cc44140b783de01b659e8b2b02ae056c074404d870a0e0c238403d809a043c01e804d08a200cc08088de807b00f4036404d807a1144026875700db079c09b404d88a200cc621403d815e1144026845d0f6e00f43eb831f08921ebc3b581050eae01b40e58797164a0444356406d8f6e1ebc60a81050eae06c427984d5033e044409286ad164a1e5a01ec311089211441eb848d009a301c3ab810306be30ac1b086ad04d60a7c14987d10f761f0401e87c8809b114422e810f009a281c603810111810136087848d092602bc22c845108ba0c7c036803300c6040446f8b25017627040bf89f3009a04bc0bd81cb165223dc5a1815101322cb2006c367062e0c4420e8471001a02841068bca810b043408086d880db0214129800100da09ac05781bd021e029c248848d08b6114418d831106be28fc348827704e2284451080b7146a0cc417583a905fa27cc223817b0842138a05bc33f17460afa042c10f091a11440428a2d08a2018c08088df00f602ea042c26b06220d7a036c26b021e02bc053848d0926114418883e707ca02dc51689b3180e23ec16088d3010a01b405981d1152502de135810f091a0c4407e827904da0d7c05b848d08b2114418d83110d221c8c510831502ea0f1420a8385049d03f6135810f091a124c228845d024203f41398723025305d45314121980e040409040fd816e1164228831b06221a4451080fd14210486228831111be080c47d88c704f21b6207ec209062902be2288843015e22cc60387a3021e276a057c451108604043d1401b8f3a043c4e64009803600240fe80af18d503d608787b081df04841c8828881d32a5c02b8b2681bf0f0c40740d781662f22066c385030d0206404881b03b21f7a00bc84101522762008c011002e0202063c2e911e101b6381806d0e3103161078bc30e29027e10b809e80930a6c02440bb83ce03f2029c43500a502e62588706816f098c00040b596020002058c3490591027e1748b90813708f45c74091865a2f6a044c48311d6096a041c7a501522112031c0630226043444140758dde1cec08887cc809f044c02740638e46043c3644061844e1bc202dc0610e12016c351406180c21c7c41f4061984e016e089810f0d710156088869e809f1c8408786c6809b058c167404b8ff20494419403f83be01ec085402985ce147200ec14f0252019a001c49d05c20af2000c1fd00120dec00d836d0006000400e85ad0052153406385e50bc62e6c2f78b850bce08142ed80b70862108c0568acc807b0d742898507066a08dc1a482050f5a16ec06f82468053007400180010122178423985f100aa0de41ba85eb07e6)) (q (ReplayFast.packedGroup 6 0x2d42026c33d0097015c00e403d928e06f440a403b8156014201ac32d018d00ce08088d6805b0d04229842908ed00ae39d87ef021221ea014c0210047235c08087cc8043043c0828750803b01a4629401b871604140848742803302b405387d2802b038c5454013886a001c24b401196fe07042e3400f85f60a2a006c2d901fd001e00381e5063e02d407d800703ca12cc09b845d08a205845314009806a1d42003c009000e00342c5804d0b16301c025400d801231f408c836f02360044003803d001a070422c8451001e004c15a8423015a10c400a81ef0075004e0e08013093e00642cf834d0b35006608d80a70032006c3278c2b0ca5006e0bd81cb00ce2ae200cc62f0202301c2eb40138236034419b83110026029c00d817b00322afc25c862e8037045408d864f0ca612e41798a61154500660bd81cb157e123c55d40138b0e163c2cf859b039617cc0c7400f81a20cdc2248311021e004c2d185870b1e166c25381cb10a2063a004c011001a001c01e845908ba11240118009001e04140bf810f00261d445b587cf0f22079c25384b30141004e0878423015a00a45d384a70a321e5423284ef009d003e0048023001a001c01e8311001e04040098be70f99004e1888013072e1eaa009c0ad0846112400d400f801202cc01180990022001c01e800d001e00cc00c88d7002622e200cc0a708ba11640bf81c101a2116c228831f0892079c00c817b13d20bac1478c0f093e03ec16a8435026e01ec388401995762acc00c89e9131e11bc0a9851909de06ba00cc1cb002626da007c45d08b205fc01987530f261eac3e681e702f6072c0568aba8013002400c801d001e0d343a9400f803a0064008800f069a1f52007c45d08b205fc00e8019004602640088007007a00340e080d1066e00840bd81cd0182126c27a84ef069a137c2a585a10f2603cc01680730f8e108421a845908920c440c8849f08da003c202840107d22cca010c34d0f55007600c800900460044003803d001a07040688337005a1084082874d0eaa1d240bd84a70396064200cc007021e001c0118009002200f40068449062200b42108be7014e0704068801902f6006c0364019820222e2004c02301320044003803d001a0704068845908a21174224831103ce301c015817f021e007409b8009005a0bdc2108441003230cc02d8905021a04d4010870c80b7029c0e0833702f6066c27085510ab611b42028403166100764df846502f60074488402b8966301c0118007007a00340e080d100561e4c6038449015e1eaa015c0230022001c01e800d03820344224802b094e1e54232817b003a1da2015c45d08b20034008802302fe0264228831100561e1c0bd8b35005a110400c875d169604fc574402b83ce0044003800d08b2114422e831f06220d4c0bf80a10b2204dc01682f70932110400c8111073a1d8435281350043008461040238132001c00680a303ce301c01584b3026e30cc02d810f0f0a1e6c011875e80b7261c4e589010047072c011402b8146301c02d849f0146301c0f38099002200f422c845b08a20c7c18880f901f60b54170807b012a04dc00083f500ee0e5418e8021005604d448184a71201026604c80b5800e00cc6254099980e00440bb8057803e30fa027c1cb036100460088c0703ce001c01e800d0382242409b83e500ae02d4068831f089203ec36f8175009e043c04c404f8ca618bc02785fa816b015c00881e7026e0f94000845d08b205fc21a84b708a20c4418a800f0166071c16a84370722001455140578022301c090805a809b043c3204011800e0c440268909000e00f400681c101a2112400880b50e9a1d24027874480230c4402b8909000e00f400681c101a21124080801102f62f9c087806d914e0074447401185ee0c4421a84b7001e0c6c484801108ba11640bf84510bba0eac18a888b086e04dc0f8888d003202541d0813504360874298405780da117422c817f000e00f400681c1062202cc05180b7014e2ae40bd810100ad02de0e080b70ea21d3405680d2816f070405ac90901a21124188810517ce1eac3c980af809e1d9a051c00706220136026874b020a2f9c3d0404d800e0404188804c8133161c2c7817b02b101b6228845d038d019e0f78aba80c70bec5304057821e2f9c45c404f82f60072026c10f17ce22ba025c1010bb100ee5648ab103562af201ac1050f9900760e581250a8d006e0e080d102f607340d68af509e500665f780ee802b02cc2188ac0801b0034003845d002a0064502810f0f690066006845d002a001c60388be802b0c445f38015000e11743d98101117a048400c400f85ee003a00cc10d0e2500460ff8001016a00441f28268802b001c22e8111020a043c00a81210d4d005622e874e801b001c22e800d002a22a4603801a802b0c445f3800708ba003408289cc801b0c445f3800d000e0414006800708ba04043d9400d807a001c0e1843507fa116422d845108ba0c7c188800d17ce198c33288bd096602ec0f382d5026e1ecc4ef812f021a1c4c6108b2500f6266c1fa890706ce0e54092844708620084015813503ea0014589400f809a10bc223400d807a001c0e1803d094e001c22e8111021e1d3c259845d03ce02ec09b86a70f4e01e409787890ec605b40928b1303ea2c12003c45d000e1ccc22e845902fe) (ReplayFast.packedGroup 6 0xdc01486ef00ba000c0048023045203646038335050a00bc3e8800d0fa61ea41e1844b086614343e282cb0f2205bc1ed81d70a8a1022017ca9d005301d4011c00317360024001801500521d445438751004600bc3c8400d8fa211cc006402f8f9e00dc3e884730fa6076c2b085170a561f14149871c80471f44239800d08e61f4c0ee87d10ea21f3c01b8369004606143dc402387860a0401187c5052601f4078402b851a0d92014ca9d0052000c0808185118500a600480290202236c46c84a108e62372014c0030996000c0048015006e11cc08088db11b2237401188d105261b82011c27101c100460f1807f176d00260048b9b000500363e984a10f9d00260028003002200245f6800d00062fb454e8094801b2a743d84009800600240088c07001a1f4a008c0030012301c00a803700461ec43e887d30f9e00443d44023800600246038015006e132c1cb83130046280451c89ed147a2dfc2b08517153a301c51e826518022c9402b8a2906ba283a011c39706261c74135803700462a74225839706261c7413584cb180e09946008b25005600a44fd80e113ed00ae2328a27141a05744dc4029838200444748b8100d1008e60383351476280c06881c1089a019c474810d1456152c37780b1164a302a004c00300121ec43e8875100461f3c5f68072804711340e08015006e23a42a584ef0f5207340d8879e8013000c0068c03153a000c17d84cb0012005401b83350dc20a4c08088bb11b222dc46881c10786004409188dd1486008621a8389076500365f68a9c8013033c06888ba8007008c001887b0e7600342a188810072000c011800d0a86220439d887b00520022006c00310f6008c43f800d09460122006c003002a0d1439d887b00460084004800d110200a6426843303be036400a80370226042c3778b2500f620a411688728043000c43f873b10f60bbc00a8037004621f401785391716002406c884d08e6220409c853710e60b2c41440098056000e00280030046069c010806d0f9a005401b800900f21ea2004c0090043008c0018021097e057a010c0210065000e00a803700460d14014804d0f9a1f443d4800301321f3a001c08d03be03641aa8037021603e401f82db0f8a04e43e9845d00b2000a04cc00d0fa601e621980790f2208b43e28111007e1bba03cc0d9164a0232026c10f009901d600f893c801b12dc006404d80461f3451a89e9009a26dc2398a3703ae10cc05b8a68809b008c01487cd01b22c9454e4023804621ec39d807500f221fc0268bd9110200e6252803910f901e603a802310f6215c39d84a710fa02bc01540758046215c03a887f009a2f644408079107901d6011887b0e760bbc42b8015006e013442680af10fa00bc02f853917ba2202026c02b0047008c07a802300ea026404e802117b20134050409d8146017c01040998046008402f809880eb043c011c7cd13fa01d4063802280eb27f43e689e900ea127c08088d713ae23d404e8a3680eb27a451a87cd016a28cc08088d700ea132404e40b5802a00dc00880b5146d031e5ec89e9146e23d44eb40bb821a1f3a00acc73002902de2af84d50196243a00ac23d002a25b2039c0730ddd02d62598101013a235a03ac07513ad01e639d84e9109901d63e68a3709d227a2039c10702061cea034c9ef0a36263200ac01500e60d5c015806900bf079c02f40698e762204034887d094a01e442640698e7601d443f8069015f132404e884d1102128c03cc4e9107901d601c873a809b013403a4073802a01cc05a80af096601e205ac099015f02bc08787cf094e1f445ec8020815f043c050c7d3094a1f3a04cc099014101ce00a80730119028e3e884a30fa5028608787d280e71324039807980f2026608780958f5213c43cf407380e6132403cc10f004202743e94073809a128c039405f8966004a00ac0150226006c377404988e6220200dc35700950056059803700361cec3d887a9002a11cc3e940158f6201243e7847d0b3a166c010811101b2077c3778077164a00fc02f87910366075c1ed8015158d0126219832b0b3a166c010811101b2077c3778077164a05d401f879100921f1411d87b880d30d5c015401b803601a403c8099012902760f380128133127c56f87d3021e220203cc4a310fe01ce08787d080d30d0c00d849f17b201cc0348a0280e71294039801b093e0d0c01c89ff00d3115c29f81c503be10940b2401b80d201e400d409581ea215a03cc47310ae22ec08087b080db1f4c2a187b080d312942518be300da01a2039c7cf09761ec2034c06909761b3c42b406d809a01a646c810510f900de01b87be8073013401c403790d600dc0878a18806f132c01b400d88ba003201bc71d00d2232c3df8073135200dc5db807900d901ce0398a1b1736287403488cb180e287c25087bf013208d404a89f8813301cc50d80691196301c50f83db029e2e6c50e84a104ba02644fc81df13c6075c5ae409980d2232c0398a1b173628746038a1f09421efc04ac51b0abe13544f180cb121501b603686ee80e701cc07b406980d21efa039c7bf00db04344354069820221aa006c0d906aa07b45d5800d07ed019e08681010dde099446e405b87b2112c19983c3046e1b14282854b0279011e17880470139015e1ed8c4080a3047c1c383d5088d013e5388aed0282))) (q (q (ReplayFast.packedGroup 6 0xe40478bc6805300440068734802f2e6c3a0400d83ee30ac00186e104d6004400081bb002e00340148107006100b64318837094200b2018c7f10fd21f8c250808280532e6c045800100ad0036045800c802f041c0fb806300020044615800305d6002c00b8b9b0fe61fa43f680750086089427e8b7308de010200bc08b008d00461ab81bb0022005c0188037005207dc2848c010d5500de0fb8b9b002e004460086ac8063005c00881f718021a7200bc3570376005c0188029002e0044081850900021d52018c017020600045cd80110ead005e00881f70376088c22580170dc200ac135803100d212842a582410e7100c6284873e802f088c284800100c607dc0dd87eb10da30ac2508003006e1b84015826b10d201bc590854b073e108c41c401186ae06ec0088031002e00a62508018802f00a400b403183ee2e6c0088c0100020212014c10d0021005e000850903ee300436b81010023004428481f7180206ec3708b9b005609ac00b86c30d921b1c1ec844b00fd005e0fb86e104d600ac5cd8011180200040dd80fd0896005c25080690a96090404640178002142402c401180c600040fb8c010022043408086d2802307dc600800d8002018c023400185f607dc25e8c2b072e000c1898001001a004400b8c0104ca2fb459287db0f7a1f2c3ec807d0f31005e0188011001a00040fb8c2b00061c7413582fb01b600a40c980170d5e1ef43d287d900ba108c1e1824a8053036c0188011001a00040fb8c2b00061c741358063002e1abc3de83050f961e9402e82e908462f1a00bc2fb001a00040144011801a000403187c2801b00041cb831303ee30ac0018357037600340088051180209945f68b25002e219c43c888700e60112028c0310002099a018c00110350046615800305f612f4444810d00d900360fb8c2b00060bac000839706261c7413582fb097a018c4388a2501520044600826517da2c945048a17144626bc10b83dd13a2108c043800d12190046000806310e2043438b400185f612f40e381f7185602cc0088265000207dc600839706260c44615871d05f6018c11a82dd03be024c04b80c5037201dc02880308023004401fc1bb06ae005e0028018802307dc615800305f612f40dd801101b600fc00b86b90d921b1c01d86be802f00fc06d801103ee30ac00182fb097a06ec00b8741009f1cfc39787350077128403c401783ee30ac05980db0022000c17d84bd007600fc06d801103ee30ac00182fb097a018c0e3836900ce203416e8205018a2d8456584a10156005a01dc86510a6210c02180bf007500fe06d834b03ee30ac00182ad05f612f40c9803f0d721b2436186bb0d7e1a742378217086602fc174875a80830bac1a582ad106e20cc41d8205017e010c21980a4807f07dc61582fb0326036c00884bd0376071c11a806b000a000c111803f0e5e01e439a403f805a010441b8039107500461a58397064607dc615800305f612f403181bb10de212441c8423086600fc42f80a30326004443688250942013a051c1f71856000c17480631072212417d84bd10de0ab443482170e6e11bc05f875a807f0bec25e806310de112c41c81f71856000c0dd850910da128401f873680ff128403f4069894201a203cc333014501060208078814708141748423173a0ada050c1070fbd0276284810311910266184846c810f13ec27e851116e6021c12a40638676018a04ac8c709422322046c1070fd9021e17f82ba806f0cbc01b40358f860ccc18287d3048a147c01a4083878602ac1998b6901222e0c183855108d501fe0d08068809310cc024407b80f61ae203ec3dd008900d6211846f006a1ef203dc46f0ddd01a61e18068806f0ccc01b40798d661ca402187fc80570be401540758fd61fa410287ee80e7221c41883dd10f101a61998bd480cf205c06f822280b3041c3f840578d921fcc0838740808f1cdc3f581070d8100ce11b83d904e20d2c29485130aba1aa412a402d889600fa014c4bd0fb5006601481010efa2e6c00c8033028d00663d2802909960bec3ed81030d5e2e141a78c01000602cc00c830508462b545e18ace805300a45cd893300522e6c44f806700522e6c053804708ae07140ef80d9036a12fc02b8ac3005a2d9a014c0670052227c08686f1003e24fa014c2fb099601a402c88b3116a112c08686cd170a2fb4600834f000600a4458405980d2132c17d8059021a1b645c28bed18020d3c38e800311c2231c466829307fe234a02cc069114a112c01f805880d32e1400180b30152043403484cb072e0c4c49c86e304ca2fb459281b315a601cc4c483d9130501ce1ed83df13a501a6034814680db1c941328bed180228c452083ff142901a62658b85000602a408682eb072e0c8c6398bd714ae11bc21183090a462e0c56a84d90aa203ac23386f718022f0c567824312c5016e138805a80cf019c5cd877c808f25dc4a380d1008d019e3be81470f0600ce3b78b8501ba00cc0014059970a000a02bc0d70005013e0eb835b1771011e49f8933008e251a026c331066a00da023c44f008d01261a58086808f073c29a403f85d60a3a01cc2e904da030a019c2e917ad00be0568082805322b415c88aa804708fc002804e802b02b404f400d84ee011a004c0c109b9000e409877b153a00245f68002801300a437780bb002a) (ReplayFast.packedGroup 5 0x1c740018c01101e0da40338293040a2d844088bc3019a0044029881a801f00b440b802b0016001440d800f004d00b6005802d00950046111801107b20114001402d97da002a015c00b04f60a0c1438811101e08e4406400f86522fc2005c02b0016003c407806509960bec11184610d6a00140c980dd18560da403380031522026c016400b8056002c402802f01ba08840cb8001099a155a017c02b0016201440886b5005e079405c402f81ba085c3ef806f103603743ef8005170a000c404808105d20304024400b801600ae35a802b1029002e395800b10361ad460380a08017204435a872b07be01c4002800b0226205406e808908662022005c44b0446002a016c08f14f500ae089872a805312cc5d7401b83c212e40fd40178386006200ac6e30386051a009c0e501ce2a0a006c01b06ae0032008c4a100b5003600680550e55003608980608017044c40a4001800207dc0f780128003018c0fb8357037600045cd800b00221b84615826b000601340068019002e00a4080802b17da0a4c00a802d13aa28bc056842307862da40488b83060e2f82016c02f013e1f6200ac9dd14820054518402b8022002c01580298002002c4524017919e04043e1400d83ee30ac370826b0022002c5cd800100c60d5c0dd8019002e022c6008bed052600345048a151426273c50583c3046e040401a401780c600440fb8c2b009a000c370800b173600040dd8017005200ae08181010d5d00a613586db11ca232445a805d013a00ac056842311c623541e182370492143c28584d90aa602640754017919e040c38b40119036002e01f800a801b1b4404a8bed1189002e008800100c607dc0dd800d00161b846158b9b000600dc014802d0082005a016c26b0d7e219443182930896128403481f310c100a60fb806300020044006800b006e30ac00182ad0dc209ac1a581bb05d600b401c8031017a00ec149804300f202ac23784a10a3221d410b80290f59010e4208127107500ee363803b0d7100e601681f700c60004008800d001600dc61580030dc22e6c3648885052621dc1ec87ad0156210a016c1f70022002c6158003173606ec0168864806f30ac00182ad0dc22e6c42f87eb10da21bc36082e909420a4c434821711de2122005c00d17da1a74006800117da1ac403186c100221afc1a581f703760bc405e8c2b1736002c00186c90d860ab410b86b900f601e428c80c9005311fc292400d802207dc0dd8c2b000600340148037009e00e2020c72f00761cfa01cc00d002d00de00680630e6d00a600681f71856000c370826b0002018c0058737002e1c9c014820505d21ce4397806f0846)) (q (ReplayFast.packedGroup 4 0x10d40038c05188a227a001c0031266006401e84bf02be000400e4003828e00040058005002e24ca000cb850446118400584cb000a000c15680dd072e31cc38e82e90012003c5f6829306d2004c000889b12be256c014821712c61ddc49d844b09ad000606e8223000200141028011169e2d8404981c1175a0f0c11a89488027002c06e822118e6132c0008005072600942998bbf0025003e00580dd044231cc00184cb00020014032800f040a00441c980250a66004e0ce80130045003e0058c7300120e5c00180dd05d2088c002889b0052258c5eb892c8013002c06e822118e6000c17d84cb000200140078435018a00541ab800b001e02e40f283ad03920e5c18884cb17760f5c06e822105f631cc21a80c508e6033c38e826b0006088c2308001000a12d41498021001208145a78b6103820f0c4a4400992b6002449d401580ca0044102811c80232d3c0738a8c801f002c067871d18e6000c1568223066e11841ab80050032005c49c892d001e040c00a400f8446112c0028bed052624d4019892e8017002c00787df003e2022007c00f001603b4404808103aa0734402880b02e20074000801a801f003c00888150e56042402f87de801f004440a8809103610cc39582ef0212003c3ef4011805a205c0058005170a132c06e8b9b18e6) (ReplayFast.packedGroup 0 0x1001a001c00280030015001e000800b0966)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17228 : (runProg 6 (evenMask 217) (s17228,get4 s17228 0) p17228).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h78 h84 h86 h92 h96 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u124 (R u96 (R u92 Z1446 92) 96) 124)
  have u90 := (R u124 (R u96 (R u92 Z1452 92) 96) 124)
  have u76 := (R u124 (R u96 (R u92 Z1458 92) 96) 124)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u113 := Z2489
  have good : Claims4 f s17228 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5083 u78 78) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5741,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2842,(R (R Z4314 u22 22) u86 86)⟩,⟨⟨Z347,(R Z5182 u78 78),Z347,Z347⟩,⟨Z2061,Z6905,Z2061,Z2061⟩,Z3220,Z4644⟩,⟨⟨(R u16 Z778 16),(R (R Z5347 u84 84) u90 90),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u45 Z2300 45),Z7507,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3656,Z4819⟩,⟨⟨(R (R Z1304 u90 90) u91 91),(R Z5512 u90 90),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,(R u113 Z2549 113),(R (R Z4060 u76 76) u84 84),(R (R (R Z4964 u22 22) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5104 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1837,Z5830,Z1837,Z1837⟩,Z2946,(R (R Z4364 u22 22) u86 86)⟩,⟨⟨(R u65 Z434 65),(R (R Z5218 u22 22) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z2091,Z7200,Z2091,Z2091⟩,Z3266,(R Z4737 u76 76)⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R (R Z5426 u22 22) u86 86),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨(R u109 Z2328 109),Z7558,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3713,Z4894⟩,⟨⟨(R Z1382 u28 28),Z5555,(R Z1382 u28 28),(R Z1382 u28 28)⟩,Z2626,(R Z4104 u76 76),(R (R Z4986 u76 76) u90 90)⟩⟩,⟨⟨⟨Z158,(R (R Z5123 u78 78) u90 90),Z158,Z158⟩,⟨Z1953,Z5871,Z1953,Z1953⟩,(R u124 (R u92 Z3093 92) 124),(R Z4450 u90 90)⟩,⟨⟨(R u43 Z531 43),Z5266,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z2203,Z7263,Z2203,Z2203⟩,Z3304,(R Z4760 u78 78)⟩,⟨⟨Z1005,(R (R (R Z5450 u22 22) u86 86) u91 91),Z1005,Z1005⟩,⟨(R u109 Z2361 109),Z7704,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3763,(R (R Z4919 u76 76) u78 78)⟩,⟨⟨Z1529,Z5579,Z1529,Z1529⟩,(R u113 Z2726 113),(R Z4156 u78 78),(R Z5034 u76 76)⟩⟩,⟨⟨⟨(R (R Z294 u78 78) u86 86),(R Z5158 u78 78),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z2041,Z6803,Z2041,Z2041⟩,Z3158,Z4532⟩,⟨⟨Z679,Z5308,Z679,Z679⟩,⟨(R u107 Z2240 107),Z7425,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3566,(R (R Z4799 u22 22) u86 86)⟩,⟨⟨Z1184,(R (R Z5486 u22 22) u86 86),Z1184,Z1184⟩,⟨(R Z2484 u80 80),Z7829,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3884,(R (R (R Z4940 u76 76) u84 84) u91 91)⟩,⟨⟨(R u96 Z1602 96),(R Z5676 u91 91),(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2815,Z4212,(R Z5059 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z5090 u22 22) u78 78) u86 86) u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1769,Z5795,Z1769,Z1769⟩,Z2864,(R (R Z4326 u22 22) u86 86)⟩,⟨⟨Z352,(R Z5192 u78 78),Z352,Z352⟩,⟨Z2076,Z6973,Z2076,Z2076⟩,Z3236,Z4668⟩,⟨⟨(R u16 Z784 16),(R Z5384 u84 84),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u45 Z2311 45),Z7514,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3674,(R Z4833 u90 90)⟩,⟨⟨Z1314,(R Z5517 u90 90),Z1314,Z1314⟩,(R u113 Z2553 113),(R Z4068 u76 76),(R Z4968 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5109 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1863,Z5841,Z1863,Z1863⟩,Z2978,Z4388⟩,⟨⟨Z472,(R Z5236 u90 90),Z472,Z472⟩,⟨Z2095,Z7209,Z2095,Z2095⟩,(R u124 Z3291 124),(R Z4745 u76 76)⟩,⟨⟨(R (R Z984 u84 84) u91 91),(R (R (R (R Z5431 u22 22) u86 86) u90 90) u91 91),(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨(R u45 Z2332 45),Z7580,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3719,(R (R (R Z4905 u76 76) u78 78) u84 84)⟩,⟨⟨Z1471,Z5560,Z1471,Z1471⟩,(R u124 Z2662 124),(R Z4120 u76 76),(R (R Z4996 u76 76) u91 91)⟩⟩,⟨⟨⟨Z180,(R (R Z5130 u78 78) u91 91),Z180,Z180⟩,⟨Z1967,Z6724,Z1967,Z1967⟩,Z3105,(R Z4480 u91 91)⟩,⟨⟨(R u16 Z576 16),Z5284,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u43 Z2216 43),Z7270,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u124 (R u96 Z3308 96) 124),(R Z4766 u78 78)⟩,⟨⟨(R Z1091 u86 86),(R (R Z5460 u22 22) u86 86),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7711,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3861,(R Z4923 u76 76)⟩,⟨⟨Z1572,Z5586,Z1572,Z1572⟩,Z2777,(R Z4168 u78 78),(R Z5040 u76 76)⟩⟩,⟨⟨⟨(R (R Z299 u78 78) u86 86),(R Z5165 u78 78),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨Z2048,Z6821,Z2048,Z2048⟩,Z3181,Z4548⟩,⟨⟨Z688,(R (R (R (R Z5314 u22 22) u84 84) u86 86) u90 90),Z688,Z688⟩,⟨(R u43 Z2244 43),Z7443,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3575,(R (R Z4804 u22 22) u86 86)⟩,⟨⟨Z1198,(R (R Z5492 u22 22) u86 86),Z1198,Z1198⟩,(R u113 Z2507 113),(R Z3978 u78 78),(R (R Z4948 u76 76) u84 84)⟩,⟨⟨Z1612,(R Z5693 u91 91),Z1612,Z1612⟩,Z2827,Z4236,(R Z5064 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5095 u22 22) u78 78) u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1779,Z5809,Z1779,Z1779⟩,Z2888,(R (R Z4342 u22 22) u86 86)⟩,⟨⟨(R u16 Z367 16),(R (R Z5208 u22 22) u86 86),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z2083,Z7033,Z2083,Z2083⟩,Z3248,Z4702⟩,⟨⟨(R u16 Z792 16),(R Z5408 u84 84),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u109 Z2316 109),Z7537,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3680,Z4853⟩,⟨⟨Z1324,(R Z5530 u91 91),Z1324,Z1324⟩,(R u113 Z2557 113),(R (R Z4076 u76 76) u91 91),(R Z4973 u76 76)⟩⟩,⟨⟨⟨Z87,(R Z5114 u78 78),Z87,Z87⟩,⟨Z1877,Z5852,Z1877,Z1877⟩,(R Z2997 u90 90),Z4404⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z5243 u90 90),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7225,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u124 Z3296 124),(R Z4751 u78 78)⟩,⟨⟨Z990,(R (R (R Z5437 u22 22) u86 86) u90 90),Z990,Z990⟩,⟨(R u45 Z2336 45),Z7638,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3735,(R (R (R Z4909 u76 76) u78 78) u91 91)⟩,⟨⟨Z1513,Z5568,Z1513,Z1513⟩,(R Z2677 u84 84),(R (R (R Z4130 u22 22) u78 78) u86 86),(R Z5006 u76 76)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z5134 u78 78) u91 91),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1991,Z6779,Z1991,Z1991⟩,(R u109 Z3134 109),(R Z4492 u91 91)⟩,⟨⟨(R u45 Z628 45),Z5292,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u43 Z2225 43),Z7289,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3433,Z4775⟩,⟨⟨Z1149,(R (R Z5474 u22 22) u86 86),Z1149,Z1149⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7790,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3876,(R Z4931 u76 76)⟩,⟨⟨Z1586,(R Z5631 u90 90),Z1586,Z1586⟩,(R Z2784 u86 86),(R Z4184 u78 78),(R Z5045 u76 76)⟩⟩,⟨⟨⟨Z310,(R Z5171 u78 78),Z310,Z310⟩,⟨Z2052,Z6855,Z2052,Z2052⟩,Z3191,Z4600⟩,⟨⟨(R u16 Z732 16),(R (R (R Z5319 u22 22) u84 84) u86 86),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u43 Z2251 43),Z7480,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3591,(R (R Z4808 u22 22) u86 86)⟩,⟨⟨(R u96 Z1235 96),(R (R Z5498 u22 22) u86 86),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u113 Z2511 113),Z4020,(R (R (R (R Z4954 u22 22) u76 76) u86 86) u91 91)⟩,⟨⟨(R u96 (R u92 Z1656 92) 96),(R Z5698 u91 91),(R u96 (R u92 Z1656 92) 96),(R u96 (R u92 Z1656 92) 96)⟩,Z2833,Z4252,(R Z5069 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z5100 u22 22) u78 78) u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u107 Z1815 107),Z5823,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2928 113),(R (R Z4352 u22 22) u86 86)⟩,⟨⟨Z389,(R (R Z5213 u22 22) u86 86),Z389,Z389⟩,⟨Z2087,Z7159,Z2087,Z2087⟩,Z3261,Z4720⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5422 u22 22) u86 86),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 Z2324 109),Z7543,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3707,Z4887⟩,⟨⟨(R Z1328 u28 28),Z5536,(R Z1328 u28 28),(R Z1328 u28 28)⟩,(R u113 Z2604 113),(R Z4096 u76 76),(R Z4978 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5119 u78 78) u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u109 Z1918 109),Z5858,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u107 Z3037 107),Z4420⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),(R Z5253 u91 91),(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨Z2177,Z7239,Z2177,Z2177⟩,(R u96 Z3300 96),(R (R Z4755 u78 78) u90 90)⟩,⟨⟨Z996,(R (R (R Z5442 u22 22) u86 86) u90 90),Z996,Z996⟩,⟨(R u109 Z2356 109),Z7697,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3758,(R (R Z4914 u76 76) u78 78)⟩,⟨⟨Z1518,Z5573,Z1518,Z1518⟩,(R u113 Z2718 113),(R (R Z4140 u78 78) u90 90),(R Z5023 u76 76)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5143 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z2020,Z6793,Z2020,Z2020⟩,(R u109 Z3143 109),(R Z4508 u91 91)⟩,⟨⟨(R u109 Z660 109),Z5299,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u107 Z2233 107),Z7402,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3458,Z4782⟩,⟨⟨Z1153,(R (R Z5480 u22 22) u86 86),Z1153,Z1153⟩,⟨(R u16 Z2455 16),Z7811,(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3880,(R Z4936 u76 76)⟩,⟨⟨Z1591,(R Z5639 u90 90),Z1591,Z1591⟩,Z2795,(R Z4202 u90 90),(R Z5053 u76 76)⟩⟩,⟨⟨⟨Z334,(R Z5177 u78 78),Z334,Z334⟩,⟨Z2056,Z6878,Z2056,Z2056⟩,Z3208,Z4624⟩,⟨⟨(R Z773 u80 80),(R (R (R Z5325 u22 22) u84 84) u86 86),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u107 Z2273 107),Z7500,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3620,(R Z4814 u91 91)⟩,⟨⟨Z1254,(R (R Z5504 u22 22) u86 86),Z1254,Z1254⟩,(R u113 Z2516 113),Z4048,(R (R (R Z4959 u22 22) u76 76) u86 86)⟩,⟨⟨(R u96 (R u92 Z1669 92) 96),Z5726,(R u96 (R u92 Z1669 92) 96),(R u96 (R u92 Z1669 92) 96)⟩,Z2838,(R Z4288 u84 84),(R (R (R Z5075 u78 78) u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5086 u78 78) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1731,Z5742,Z1731,Z1731⟩,Z2851,(R (R Z4316 u22 22) u86 86)⟩,⟨⟨Z349,(R Z5185 u78 78),Z349,Z349⟩,⟨Z2063,Z6916,Z2063,Z2063⟩,Z3232,Z4648⟩,⟨⟨(R u16 Z779 16),(R (R Z5348 u84 84) u90 90),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u45 Z2307 45),Z7509,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3658,Z4824⟩,⟨⟨(R Z1306 u91 91),(R Z5514 u90 90),(R Z1306 u91 91),(R Z1306 u91 91)⟩,(R u113 Z2550 113),(R (R (R Z4062 u22 22) u76 76) u86 86),(R (R (R Z4965 u22 22) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5106 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1858,Z5834,Z1858,Z1858⟩,Z2965,(R (R Z4366 u22 22) u86 86)⟩,⟨⟨(R u65 Z440 65),(R (R Z5220 u22 22) u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z2092,Z7201,Z2092,Z2092⟩,Z3267,(R (R Z4738 u76 76) u90 90)⟩,⟨⟨(R (R Z934 u86 86) u90 90),(R (R Z5427 u22 22) u86 86),(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨Z2329,Z7565,Z2329,Z2329⟩,Z3715,Z4896⟩,⟨⟨(R Z1383 u28 28),Z5557,(R Z1383 u28 28),(R Z1383 u28 28)⟩,Z2628,(R Z4106 u76 76),(R (R Z4989 u76 76) u90 90)⟩⟩,⟨⟨⟨Z159,(R (R Z5125 u78 78) u90 90),Z159,Z159⟩,⟨Z1962,Z6697,Z1962,Z1962⟩,(R u124 (R u92 Z3094 92) 124),(R Z4452 u90 90)⟩,⟨⟨(R u107 Z551 107),Z5279,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z2204,Z7264,Z2204,Z2204⟩,(R u96 Z3305 96),(R Z4761 u78 78)⟩,⟨⟨Z1008,(R (R (R Z5452 u22 22) u86 86) u91 91),Z1008,Z1008⟩,⟨(R u109 Z2363 109),Z7706,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3826,(R (R Z4920 u76 76) u78 78)⟩,⟨⟨Z1538,Z5580,Z1538,Z1538⟩,Z2748,(R Z4160 u78 78),(R Z5035 u76 76)⟩⟩,⟨⟨⟨(R Z295 u78 78),(R Z5161 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z2043,Z6806,Z2043,Z2043⟩,Z3176,Z4534⟩,⟨⟨(R u16 Z682 16),Z5309,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u107 Z2241 107),Z7429,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3569,(R (R (R Z4800 u22 22) u86 86) u90 90)⟩,⟨⟨Z1190,(R (R Z5487 u22 22) u86 86),Z1190,Z1190⟩,⟨(R Z2485 u80 80),Z7837,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3885,(R (R Z4941 u76 76) u84 84)⟩,⟨⟨(R u96 Z1606 96),(R Z5681 u91 91),(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z2818,Z4220,(R (R Z5060 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5091 u22 22) u78 78) u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1770,Z5801,Z1770,Z1770⟩,Z2867,(R (R Z4328 u22 22) u86 86)⟩,⟨⟨Z353,(R (R (R Z5193 u22 22) u84 84) u86 86),Z353,Z353⟩,⟨Z2077,Z7013,Z2077,Z2077⟩,Z3237,Z4676⟩,⟨⟨(R u16 Z786 16),(R Z5391 u84 84),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u45 Z2312 45),Z7519,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3675,(R Z4843 u91 91)⟩,⟨⟨Z1315,(R Z5521 u91 91),Z1315,Z1315⟩,(R u113 Z2554 113),(R (R Z4070 u76 76) u90 90),(R Z4970 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5110 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1866,Z5842,Z1866,Z1866⟩,(R u124 Z2983 124),Z4392⟩,⟨⟨Z475,(R Z5238 u90 90),Z475,Z475⟩,⟨Z2098,Z7213,Z2098,Z2098⟩,Z3292,(R Z4747 u76 76)⟩,⟨⟨(R Z985 u84 84),(R (R (R Z5432 u22 22) u86 86) u90 90),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u45 Z2333 45),Z7634,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3721,(R (R (R (R Z4906 u22 22) u76 76) u78 78) u86 86)⟩,⟨⟨Z1477,Z5562,Z1477,Z1477⟩,(R u124 Z2665 124),(R Z4122 u78 78),(R (R Z4997 u76 76) u91 91)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z5131 u78 78) u91 91),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1969,Z6729,Z1969,Z1969⟩,(R u45 Z3108 45),(R Z4484 u91 91)⟩,⟨⟨(R Z589 u28 28),Z5286,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u43 Z2217 43),Z7274,(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u124 (R u96 Z3309 96) 124),(R (R Z4769 u22 22) u86 86)⟩,⟨⟨(R Z1093 u86 86),(R (R Z5462 u22 22) u86 86),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7726,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3873,(R (R Z4924 u76 76) u90 90)⟩,⟨⟨Z1583,(R (R Z5593 u90 90) u91 91),Z1583,Z1583⟩,Z2781,(R Z4170 u78 78),(R Z5041 u76 76)⟩⟩,⟨⟨⟨Z300,(R Z5166 u78 78),Z300,Z300⟩,⟨Z2049,Z6824,Z2049,Z2049⟩,Z3182,Z4552⟩,⟨⟨Z696,(R (R (R (R Z5315 u22 22) u84 84) u86 86) u91 91),Z696,Z696⟩,⟨(R u43 Z2246 43),Z7459,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3578,(R (R Z4805 u22 22) u86 86)⟩,⟨⟨Z1199,(R (R Z5493 u22 22) u86 86),Z1199,Z1199⟩,(R u113 Z2508 113),(R Z3980 u78 78),(R (R Z4950 u76 76) u84 84)⟩,⟨⟨Z1613,(R Z5694 u91 91),Z1613,Z1613⟩,Z2828,Z4240,(R Z5065 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5096 u22 22) u78 78) u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1781,Z5813,Z1781,Z1781⟩,Z2891,(R (R Z4346 u22 22) u86 86)⟩,⟨⟨Z383,(R (R (R Z5209 u22 22) u86 86) u90 90),Z383,Z383⟩,⟨Z2084,Z7045,Z2084,Z2084⟩,Z3252,Z4704⟩,⟨⟨(R u16 Z795 16),(R (R (R Z5418 u22 22) u86 86) u90 90),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u109 Z2317 109),Z7538,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3682,Z4854⟩,⟨⟨Z1325,(R Z5531 u91 91),Z1325,Z1325⟩,(R u113 Z2558 113),(R Z4080 u76 76),(R Z4974 u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z5115 u78 78) u90 90) u91 91),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1884,Z5853,Z1884,Z1884⟩,(R u43 Z3018 43),Z4408⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),(R Z5245 u90 90),(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7227,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u124 (R u96 Z3297 96) 124),(R (R Z4752 u78 78) u84 84)⟩,⟨⟨Z992,(R (R (R Z5438 u22 22) u86 86) u90 90),Z992,Z992⟩,⟨(R u45 Z2337 45),Z7640,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3737,(R (R Z4910 u76 76) u78 78)⟩,⟨⟨Z1514,Z5570,Z1514,Z1514⟩,(R u113 Z2708 113),(R (R (R Z4132 u22 22) u78 78) u86 86),(R Z5007 u76 76)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z5136 u78 78) u91 91),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1996,Z6781,Z1996,Z1996⟩,(R u109 Z3137 109),(R Z4494 u91 91)⟩,⟨⟨(R u45 Z634 45),Z5296,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u107 Z2228 107),Z7291,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3439,Z4776⟩,⟨⟨Z1150,(R (R Z5476 u22 22) u86 86),Z1150,Z1150⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7800,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3877,(R Z4932 u76 76)⟩,⟨⟨Z1587,(R Z5634 u90 90),Z1587,Z1587⟩,(R Z2785 u86 86),(R Z4188 u78 78),(R Z5046 u76 76)⟩⟩,⟨⟨⟨Z320,(R Z5172 u78 78),Z320,Z320⟩,⟨Z2053,Z6856,Z2053,Z2053⟩,Z3197,Z4608⟩,⟨⟨Z750,(R (R (R Z5321 u22 22) u84 84) u86 86),Z750,Z750⟩,⟨(R u107 Z2269 107),Z7489,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3593,(R (R Z4809 u22 22) u86 86)⟩,⟨⟨(R u96 Z1236 96),(R (R Z5499 u22 22) u86 86),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u113 Z2512 113),Z4032,(R (R (R Z4955 u22 22) u76 76) u86 86)⟩,⟨⟨(R u96 (R u92 Z1658 92) 96),(R Z5700 u91 91),(R u96 (R u92 Z1658 92) 96),(R u96 (R u92 Z1658 92) 96)⟩,Z2834,(R (R (R Z4254 u22 22) u84 84) u86 86),(R Z5071 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z5101 u22 22) u78 78) u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u107 Z1818 107),Z5824,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2934 113),(R (R Z4354 u22 22) u86 86)⟩,⟨⟨(R Z400 u80 80),(R (R Z5214 u22 22) u86 86),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z2088,Z7160,Z2088,Z2088⟩,Z3262,Z4732⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5423 u22 22) u86 86),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 Z2325 109),Z7544,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3708,Z4888⟩,⟨⟨(R Z1330 u28 28),Z5537,(R Z1330 u28 28),(R Z1330 u28 28)⟩,(R u113 Z2613 113),(R Z4098 u76 76),(R (R (R Z4979 u76 76) u90 90) u91 91)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5120 u78 78) u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1939,Z5859,Z1939,Z1939⟩,(R u107 Z3042 107),(R Z4428 u90 90)⟩,⟨⟨Z512,Z5262,Z512,Z512⟩,⟨Z2178,Z7240,Z2178,Z2178⟩,(R u124 Z3301 124),(R (R Z4756 u78 78) u91 91)⟩,⟨⟨Z999,(R (R (R Z5446 u22 22) u86 86) u91 91),Z999,Z999⟩,⟨(R u109 Z2357 109),Z7700,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3760,(R (R Z4915 u76 76) u78 78)⟩,⟨⟨Z1519,Z5575,Z1519,Z1519⟩,(R u113 Z2719 113),(R (R Z4142 u78 78) u91 91),(R Z5027 u76 76)⟩⟩,⟨⟨⟨Z247,(R Z5144 u78 78),Z247,Z247⟩,⟨Z2021,Z6794,Z2021,Z2021⟩,(R u109 Z3145 109),(R Z4512 u91 91)⟩,⟨⟨(R Z665 u78 78),Z5301,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u107 Z2234 107),Z7403,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3463,Z4783⟩,⟨⟨Z1158,(R (R Z5481 u22 22) u86 86),Z1158,Z1158⟩,⟨Z2456,Z7812,Z2456,Z2456⟩,Z3881,(R (R (R (R Z4937 u22 22) u76 76) u84 84) u86 86)⟩,⟨⟨Z1592,(R Z5645 u90 90),Z1592,Z1592⟩,Z2796,(R Z4204 u90 90),(R Z5056 u76 76)⟩⟩,⟨⟨⟨Z335,(R Z5178 u78 78),Z335,Z335⟩,⟨Z2057,Z6880,Z2057,Z2057⟩,Z3210,Z4626⟩,⟨⟨(R Z774 u80 80),(R (R (R Z5326 u22 22) u84 84) u86 86),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u124 (R u107 Z2274 107) 124),Z7501,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,Z3652,Z4815⟩,⟨⟨Z1255,(R (R Z5505 u22 22) u86 86),Z1255,Z1255⟩,(R u113 Z2518 113),(R (R Z4050 u76 76) u78 78),(R (R (R Z4960 u22 22) u76 76) u86 86)⟩,⟨⟨(R u96 (R Z1675 u80 80) 96),Z5732,(R u96 (R Z1675 u80 80) 96),(R u96 (R Z1675 u80 80) 96)⟩,Z2839,(R Z4294 u84 84),(R (R Z5077 u78 78) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5088 u22 22) u78 78) u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1742,Z5743,Z1742,Z1742⟩,Z2855,(R (R (R Z4318 u22 22) u86 86) u90 90)⟩,⟨⟨Z350,(R Z5188 u78 78),Z350,Z350⟩,⟨Z2065,Z6937,Z2065,Z2065⟩,Z3234,Z4652⟩,⟨⟨(R u16 Z781 16),(R (R Z5358 u84 84) u91 91),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u45 Z2308 45),Z7511,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3671,Z4825⟩,⟨⟨Z1312,(R Z5515 u90 90),Z1312,Z1312⟩,(R u113 Z2551 113),(R (R (R Z4064 u22 22) u76 76) u86 86),(R (R Z4966 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5107 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1859,Z5837,Z1859,Z1859⟩,(R u124 Z2973 124),(R Z4376 u91 91)⟩,⟨⟨(R u65 Z446 65),(R (R Z5221 u22 22) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z2093,Z7204,Z2093,Z2093⟩,Z3272,(R (R Z4739 u76 76) u91 91)⟩,⟨⟨Z941,(R (R Z5429 u22 22) u86 86),Z941,Z941⟩,⟨(R u45 Z2330 45),Z7567,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3716,Z4903⟩,⟨⟨(R Z1385 u28 28),Z5558,(R Z1385 u28 28),(R Z1385 u28 28)⟩,Z2647,(R Z4108 u76 76),(R (R Z4990 u76 76) u90 90)⟩⟩,⟨⟨⟨Z160,(R (R Z5126 u78 78) u90 90),Z160,Z160⟩,⟨Z1964,Z6714,Z1964,Z1964⟩,(R u124 (R u92 Z3098 92) 124),(R Z4456 u90 90)⟩,⟨⟨(R u107 Z556 107),Z5281,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u43 Z2212 43),Z7265,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u96 Z3306 96),(R Z4762 u78 78)⟩,⟨⟨(R Z1089 u86 86),(R (R Z5458 u22 22) u86 86),(R Z1089 u86 86),(R Z1089 u86 86)⟩,⟨(R Z2381 u78 78),Z7707,(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3827,(R (R Z4921 u76 76) u84 84)⟩,⟨⟨(R u96 Z1549 96),Z5582,(R u96 Z1549 96),(R u96 Z1549 96)⟩,Z2772,(R Z4164 u78 78),(R Z5036 u76 76)⟩⟩,⟨⟨⟨(R (R Z297 u78 78) u86 86),(R Z5163 u78 78),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z2044,Z6810,Z2044,Z2044⟩,Z3179,Z4536⟩,⟨⟨(R u16 Z683 16),Z5312,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z2242,Z7435,Z2242,Z2242⟩,Z3570,(R (R (R Z4801 u22 22) u86 86) u91 91)⟩,⟨⟨Z1193,(R (R Z5489 u22 22) u86 86),Z1193,Z1193⟩,⟨(R Z2486 u80 80),Z7850,(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3886,(R (R Z4946 u76 76) u84 84)⟩,⟨⟨(R u96 Z1607 96),(R Z5683 u91 91),(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z2821,Z4224,(R (R Z5061 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5093 u22 22) u78 78) u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1771,Z5803,Z1771,Z1771⟩,Z2868,(R (R Z4338 u22 22) u86 86)⟩,⟨⟨(R u16 Z355 16),(R (R Z5196 u84 84) u91 91),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z2080,Z7021,Z2080,Z2080⟩,Z3239,Z4688⟩,⟨⟨(R u16 Z788 16),(R Z5396 u84 84),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u109 Z2314 109),Z7521,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3677,(R Z4844 u91 91)⟩,⟨⟨Z1316,(R Z5526 u91 91),Z1316,Z1316⟩,(R u113 Z2555 113),(R (R Z4072 u76 76) u90 90),(R Z4971 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5111 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1870,Z5845,Z1870,Z1870⟩,(R u124 Z2984 124),Z4400⟩,⟨⟨Z478,(R Z5239 u90 90),Z478,Z478⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7216,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u96 Z3294 96),(R Z4749 u76 76)⟩,⟨⟨(R (R Z986 u84 84) u91 91),(R (R (R Z5435 u22 22) u86 86) u90 90),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨(R u45 Z2334 45),Z7635,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3722,(R (R Z4907 u76 76) u78 78)⟩,⟨⟨Z1489,Z5564,Z1489,Z1489⟩,(R u124 Z2668 124),(R Z4124 u78 78),(R (R Z4998 u76 76) u91 91)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z5132 u78 78) u91 91),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1985,Z6752,Z1985,Z1985⟩,(R u45 Z3115 45),(R Z4488 u91 91)⟩,⟨⟨Z618,Z5290,Z618,Z618⟩,⟨(R u43 Z2222 43),Z7276,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u96 Z3310 96),(R Z4771 u90 90)⟩,⟨⟨Z1094,(R (R Z5463 u22 22) u86 86),Z1094,Z1094⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7775,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3874,(R (R Z4925 u76 76) u91 91)⟩,⟨⟨Z1584,(R Z5603 u90 90),Z1584,Z1584⟩,(R Z2782 u86 86),(R Z4172 u78 78),(R Z5042 u76 76)⟩⟩,⟨⟨⟨Z308,(R Z5168 u78 78),Z308,Z308⟩,⟨Z2050,Z6827,Z2050,Z2050⟩,Z3183,Z4592⟩,⟨⟨Z724,(R (R (R Z5316 u22 22) u84 84) u86 86),Z724,Z724⟩,⟨(R u43 Z2247 43),Z7460,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3579,(R (R Z4806 u22 22) u86 86)⟩,⟨⟨Z1208,(R (R Z5494 u22 22) u86 86),Z1208,Z1208⟩,(R u113 Z2509 113),Z3984,(R (R (R Z4952 u22 22) u76 76) u86 86)⟩,⟨⟨Z1614,(R Z5696 u91 91),Z1614,Z1614⟩,Z2830,Z4246,(R Z5066 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5097 u22 22) u78 78) u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1784,Z5816,Z1784,Z1784⟩,Z2892,(R (R Z4348 u22 22) u86 86)⟩,⟨⟨Z385,(R (R (R Z5210 u22 22) u86 86) u91 91),Z385,Z385⟩,⟨Z2085,Z7087,Z2085,Z2085⟩,Z3258,Z4708⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5419 u22 22) u86 86) u91 91),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u109 Z2321 109),Z7541,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3683,Z4870⟩,⟨⟨Z1326,Z5533,Z1326,Z1326⟩,(R u113 Z2602 113),(R Z4088 u76 76),(R Z4975 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5116 u78 78) u90 90),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1888,Z5855,Z1888,Z1888⟩,(R u124 (R u107 Z3031 107) 124),Z4414⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z5246 u90 90),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z2155,Z7229,Z2155,Z2155⟩,Z3298,(R (R (R Z4753 u22 22) u78 78) u86 86)⟩,⟨⟨Z993,(R (R (R Z5439 u22 22) u86 86) u90 90),Z993,Z993⟩,⟨(R u45 Z2338 45),Z7642,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3739,(R (R Z4912 u76 76) u78 78)⟩,⟨⟨Z1515,Z5571,Z1515,Z1515⟩,(R u113 Z2712 113),(R Z4134 u78 78),(R Z5008 u76 76)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5141 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z2017,Z6788,Z2017,Z2017⟩,(R u109 Z3139 109),(R Z4496 u91 91)⟩,⟨⟨(R u109 Z657 109),Z5297,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u107 Z2229 107),Z7292,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3454,Z4778⟩,⟨⟨Z1151,(R (R Z5477 u22 22) u86 86),Z1151,Z1151⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7804,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3878,(R Z4933 u76 76)⟩,⟨⟨Z1589,(R Z5637 u90 90),Z1589,Z1589⟩,(R Z2786 u86 86),(R (R Z4194 u22 22) u86 86),(R Z5047 u76 76)⟩⟩,⟨⟨⟨Z328,(R Z5174 u78 78),Z328,Z328⟩,⟨Z2054,Z6862,Z2054,Z2054⟩,Z3206,Z4616⟩,⟨⟨Z767,(R (R (R Z5322 u22 22) u84 84) u86 86),Z767,Z767⟩,⟨(R u107 Z2270 107),Z7490,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3595,(R (R Z4811 u22 22) u86 86)⟩,⟨⟨(R u96 Z1247 96),(R (R Z5501 u22 22) u86 86),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u113 Z2513 113),Z4036,(R (R (R Z4957 u22 22) u76 76) u86 86)⟩,⟨⟨(R u96 (R u92 Z1662 92) 96),(R Z5703 u91 91),(R u96 (R u92 Z1662 92) 96),(R u96 (R u92 Z1662 92) 96)⟩,Z2836,(R (R Z4264 u84 84) u90 90),(R Z5072 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5102 u78 78) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u107 Z1830 107),Z5826,(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u113 Z2937 113),(R (R Z4356 u22 22) u86 86)⟩,⟨⟨(R Z404 u80 80),(R (R Z5216 u22 22) u86 86),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z2089,Z7191,Z2089,Z2089⟩,Z3263,(R (R Z4733 u76 76) u78 78)⟩,⟨⟨(R (R (R Z930 u84 84) u86 86) u90 90),(R (R Z5424 u22 22) u86 86),(R (R (R Z930 u84 84) u86 86) u90 90),(R (R (R Z930 u84 84) u86 86) u90 90)⟩,⟨(R u109 Z2326 109),Z7545,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3710,Z4889⟩,⟨⟨(R Z1333 u28 28),Z5540,(R Z1333 u28 28),(R Z1333 u28 28)⟩,(R u113 Z2614 113),(R Z4100 u76 76),(R (R Z4980 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5121 u78 78) u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1943,Z5862,Z1943,Z1943⟩,(R u124 (R u92 Z3082 92) 124),(R Z4444 u90 90)⟩,⟨⟨(R u43 Z519 43),Z5263,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z2180,Z7246,Z2180,Z2180⟩,(R u124 Z3302 124),(R Z4757 u78 78)⟩,⟨⟨Z1001,(R (R (R Z5448 u22 22) u86 86) u91 91),Z1001,Z1001⟩,⟨(R u109 Z2358 109),Z7702,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3761,(R (R Z4916 u76 76) u78 78)⟩,⟨⟨Z1525,Z5576,Z1525,Z1525⟩,(R u113 Z2720 113),(R (R Z4144 u78 78) u91 91),(R Z5028 u76 76)⟩⟩,⟨⟨⟨Z262,(R Z5146 u78 78),Z262,Z262⟩,⟨Z2032,Z6798,Z2032,Z2032⟩,(R u109 Z3147 109),Z4520⟩,⟨⟨(R u16 Z673 16),Z5302,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R u107 Z2236 107),Z7406,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3464,(R (R (R Z4784 u22 22) u84 84) u86 86)⟩,⟨⟨Z1159,(R (R Z5483 u22 22) u86 86),Z1159,Z1159⟩,⟨Z2482,Z7816,Z2482,Z2482⟩,Z3882,(R (R Z4938 u76 76) u84 84)⟩,⟨⟨(R u96 Z1600 96),(R Z5652 u90 90),(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2797,(R Z4206 u91 91),(R (R Z5057 u78 78) u84 84)⟩⟩,⟨⟨⟨Z336,(R Z5179 u78 78),Z336,Z336⟩,⟨Z2059,Z6902,Z2059,Z2059⟩,Z3211,Z4628⟩,⟨⟨(R Z775 u80 80),(R Z5329 u84 84),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z7503,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,Z3653,Z4817⟩,⟨⟨(R (R Z1301 u90 90) u91 91),(R (R Z5508 u22 22) u86 86),(R (R Z1301 u90 90) u91 91),(R (R Z1301 u90 90) u91 91)⟩,(R u113 Z2520 113),(R (R Z4052 u76 76) u78 78),(R (R (R Z4961 u22 22) u76 76) u86 86)⟩,⟨⟨(R u113 (R u65 Z1714 65) 113),Z5738,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2840,(R Z4296 u84 84),(R (R Z5079 u78 78) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z5089 u22 22) u78 78) u86 86) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1768,Z5745,Z1768,Z1768⟩,Z2858,(R (R (R Z4322 u22 22) u86 86) u91 91)⟩,⟨⟨Z351,(R Z5189 u78 78),Z351,Z351⟩,⟨Z2066,Z6950,Z2066,Z2066⟩,Z3235,Z4656⟩,⟨⟨(R u16 Z782 16),(R Z5368 u84 84),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u45 Z2309 45),Z7513,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3672,(R Z4832 u90 90)⟩,⟨⟨Z1313,(R Z5516 u90 90),Z1313,Z1313⟩,(R u113 Z2552 113),(R Z4066 u76 76),(R (R Z4967 u76 76) u91 91)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5108 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1862,Z5839,Z1862,Z1862⟩,(R u124 Z2975 124),Z4380⟩,⟨⟨Z471,Z5230,Z471,Z471⟩,⟨Z2094,Z7206,Z2094,Z2094⟩,Z3278,(R Z4740 u76 76)⟩,⟨⟨(R (R Z983 u84 84) u91 91),(R (R Z5430 u22 22) u86 86),(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨(R u45 Z2331 45),Z7579,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3718,(R (R Z4904 u76 76) u78 78)⟩,⟨⟨Z1466,Z5559,Z1466,Z1466⟩,(R u124 Z2659 124),(R Z4116 u76 76),(R (R Z4991 u76 76) u91 91)⟩⟩,⟨⟨⟨Z161,(R (R Z5127 u78 78) u91 91),Z161,Z161⟩,⟨Z1965,Z6722,Z1965,Z1965⟩,(R u124 Z3099 124),(R Z4468 u90 90)⟩,⟨⟨(R (R Z559 u76 76) u91 91),Z5283,(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨(R u43 Z2213 43),Z7269,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u124 Z3307 124),(R Z4764 u78 78)⟩,⟨⟨(R Z1090 u86 86),(R (R Z5459 u22 22) u86 86),(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7708,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3830,(R (R (R Z4922 u22 22) u76 76) u86 86)⟩,⟨⟨(R (R (R Z1570 u78 78) u86 86) u90 90),Z5583,(R (R (R Z1570 u78 78) u86 86) u90 90),(R (R (R Z1570 u78 78) u86 86) u90 90)⟩,Z2774,(R Z4166 u78 78),(R Z5037 u76 76)⟩⟩,⟨⟨⟨(R (R Z298 u78 78) u86 86),(R Z5164 u78 78),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z2047,Z6820,Z2047,Z2047⟩,Z3180,Z4540⟩,⟨⟨(R u16 Z685 16),(R (R (R Z5313 u22 22) u84 84) u86 86),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u43 Z2243 43),Z7442,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3574,(R (R Z4802 u22 22) u86 86)⟩,⟨⟨Z1195,(R (R Z5490 u22 22) u86 86),Z1195,Z1195⟩,⟨(R u113 Z2506 113),Z7851,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3976 u76 76),(R (R Z4947 u76 76) u84 84)⟩,⟨⟨(R u96 Z1608 96),(R Z5689 u91 91),(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z2822,Z4232,(R Z5062 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5094 u22 22) u78 78) u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1778,Z5805,Z1778,Z1778⟩,Z2876,(R (R Z4340 u22 22) u86 86)⟩,⟨⟨(R u16 Z364 16),(R Z5203 u84 84),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z2082,Z7031,Z2082,Z2082⟩,Z3241,Z4692⟩,⟨⟨(R u16 Z790 16),(R Z5403 u84 84),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u109 Z2315 109),Z7531,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3679,(R Z4845 u91 91)⟩,⟨⟨Z1317,(R Z5527 u91 91),Z1317,Z1317⟩,(R u113 Z2556 113),(R (R Z4074 u76 76) u91 91),(R Z4972 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5113 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1875,Z5849,Z1875,Z1875⟩,(R u124 Z2986 124),Z4402⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R Z5242 u90 90),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7221,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u124 Z3295 124),(R Z4750 u76 76)⟩,⟨⟨(R Z988 u91 91),(R (R (R Z5436 u22 22) u86 86) u90 90),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R u45 Z2335 45),Z7637,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3733,(R (R (R Z4908 u76 76) u78 78) u90 90)⟩,⟨⟨Z1491,Z5565,Z1491,Z1491⟩,(R u124 Z2671 124),(R (R Z4128 u78 78) u84 84),(R (R Z5000 u76 76) u91 91)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z5133 u78 78) u91 91),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1990,Z6755,Z1990,Z1990⟩,(R u45 Z3121 45),(R Z4490 u91 91)⟩,⟨⟨(R u45 Z622 45),Z5291,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u43 Z2224 43),Z7277,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3339,Z4773⟩,⟨⟨Z1148,(R (R Z5473 u22 22) u86 86),Z1148,Z1148⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7781,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3875,(R Z4926 u76 76)⟩,⟨⟨Z1585,(R Z5624 u90 90),Z1585,Z1585⟩,(R Z2783 u86 86),(R Z4176 u78 78),(R Z5043 u76 76)⟩⟩,⟨⟨⟨Z309,(R Z5170 u78 78),Z309,Z309⟩,⟨Z2051,Z6854,Z2051,Z2051⟩,Z3184,Z4596⟩,⟨⟨(R u16 Z729 16),(R (R (R Z5318 u22 22) u84 84) u86 86),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u43 Z2249 43),Z7467,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3589,(R (R Z4807 u22 22) u86 86)⟩,⟨⟨Z1211,(R (R Z5497 u22 22) u86 86),Z1211,Z1211⟩,(R u113 Z2510 113),Z4016,(R (R (R (R Z4953 u22 22) u76 76) u86 86) u90 90)⟩,⟨⟨(R u96 (R u92 Z1652 92) 96),(R Z5697 u91 91),(R u96 (R u92 Z1652 92) 96),(R u96 (R u92 Z1652 92) 96)⟩,Z2831,Z4248,(R Z5067 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z5098 u22 22) u78 78) u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u43 Z1789 43),Z5822,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2924 113),(R (R Z4350 u22 22) u86 86)⟩,⟨⟨Z386,(R (R Z5211 u22 22) u86 86),Z386,Z386⟩,⟨Z2086,Z7119,Z2086,Z2086⟩,Z3260,Z4716⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5420 u22 22) u86 86),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 Z2323 109),Z7542,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3684,Z4882⟩,⟨⟨Z1327,Z5534,Z1327,Z1327⟩,(R u113 Z2603 113),(R Z4092 u76 76),(R Z4977 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5118 u78 78) u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u45 Z1892 45),Z5856,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u124 (R u107 Z3033 107) 124),Z4416⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z5252 u91 91),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z2176,Z7232,Z2176,Z2176⟩,(R u96 Z3299 96),(R Z4754 u78 78)⟩,⟨⟨Z995,(R (R (R Z5441 u22 22) u86 86) u90 90),Z995,Z995⟩,⟨(R u45 Z2339 45),Z7666,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3741,(R (R Z4913 u76 76) u78 78)⟩,⟨⟨Z1516,Z5572,Z1516,Z1516⟩,(R u113 Z2714 113),(R Z4136 u78 78),(R Z5010 u76 76)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5142 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z2018,Z6790,Z2018,Z2018⟩,(R u109 Z3141 109),(R Z4500 u91 91)⟩,⟨⟨(R u109 Z659 109),Z5298,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u107 Z2230 107),Z7399,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3456,Z4780⟩,⟨⟨Z1152,(R (R Z5479 u22 22) u86 86),Z1152,Z1152⟩,⟨Z2435,Z7805,Z2435,Z2435⟩,Z3879,(R Z4935 u76 76)⟩,⟨⟨Z1590,(R Z5638 u90 90),Z1590,Z1590⟩,Z2787,Z4198,(R Z5049 u76 76)⟩⟩,⟨⟨⟨Z331,(R Z5176 u78 78),Z331,Z331⟩,⟨Z2055,Z6875,Z2055,Z2055⟩,Z3207,Z4620⟩,⟨⟨(R Z772 u80 80),(R (R (R Z5323 u22 22) u84 84) u86 86),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u124 (R u107 Z2271 107) 124),Z7493,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,Z3596,(R (R Z4812 u22 22) u86 86)⟩,⟨⟨(R (R Z1250 u84 84) u86 86),(R (R Z5502 u22 22) u86 86),(R (R Z1250 u84 84) u86 86),(R (R Z1250 u84 84) u86 86)⟩,(R u113 Z2515 113),Z4044,(R (R (R Z4958 u22 22) u76 76) u86 86)⟩,⟨⟨(R u96 (R u92 Z1664 92) 96),Z5719,(R u96 (R u92 Z1664 92) 96),(R u96 (R u92 Z1664 92) 96)⟩,Z2837,(R Z4272 u84 84),(R (R (R (R Z5073 u22 22) u78 78) u84 84) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z5103 u78 78) u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1833,Z5827,Z1833,Z1833⟩,Z2942,(R (R Z4362 u22 22) u86 86)⟩,⟨⟨(R Z405 u80 80),(R (R Z5217 u22 22) u86 86),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z2090,Z7193,Z2090,Z2090⟩,Z3264,(R (R (R Z4736 u22 22) u76 76) u86 86)⟩,⟨⟨(R (R (R Z931 u84 84) u86 86) u90 90),(R (R Z5425 u22 22) u86 86),(R (R (R Z931 u84 84) u86 86) u90 90),(R (R (R Z931 u84 84) u86 86) u90 90)⟩,⟨(R u109 Z2327 109),Z7556,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3712,Z4893⟩,⟨⟨(R Z1381 u28 28),Z5553,(R Z1381 u28 28),(R Z1381 u28 28)⟩,(R u113 Z2617 113),(R Z4102 u76 76),(R (R Z4985 u76 76) u90 90)⟩⟩,⟨⟨⟨Z141,(R (R Z5122 u78 78) u90 90),Z141,Z141⟩,⟨Z1950,Z5864,Z1950,Z1950⟩,(R u124 (R u92 Z3091 92) 124),(R Z4448 u90 90)⟩,⟨⟨(R u43 Z522 43),Z5264,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z2202,Z7247,Z2202,Z2202⟩,(R u124 (R u96 Z3303 96) 124),(R Z4759 u78 78)⟩,⟨⟨Z1002,(R (R (R Z5449 u22 22) u86 86) u91 91),Z1002,Z1002⟩,⟨(R u109 Z2360 109),Z7703,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3762,(R (R Z4917 u76 76) u78 78)⟩,⟨⟨Z1526,Z5577,Z1526,Z1526⟩,(R u113 Z2725 113),(R Z4148 u78 78),(R Z5030 u76 76)⟩⟩,⟨⟨⟨Z286,(R Z5157 u78 78),Z286,Z286⟩,⟨Z2038,Z6801,Z2038,Z2038⟩,(R u109 Z3151 109),Z4524⟩,⟨⟨Z676,Z5305,Z676,Z676⟩,⟨(R u107 Z2239 107),Z7408,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3465,(R Z4793 u84 84)⟩,⟨⟨Z1177,(R (R Z5484 u22 22) u86 86),Z1177,Z1177⟩,⟨(R Z2483 u80 80),Z7827,(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3883,(R (R (R Z4939 u76 76) u84 84) u90 90)⟩,⟨⟨(R u96 Z1601 96),(R Z5658 u91 91),(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2807,(R Z4208 u91 91),(R (R (R Z5058 u22 22) u78 78) u86 86)⟩⟩,⟨⟨⟨Z346,(R Z5181 u78 78),Z346,Z346⟩,⟨Z2060,Z6903,Z2060,Z2060⟩,Z3216,Z4636⟩,⟨⟨Z776,(R Z5331 u84 84),Z776,Z776⟩,⟨(R u45 Z2299 45),Z7504,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3654,Z4818⟩,⟨⟨(R (R Z1302 u90 90) u91 91),(R (R Z5509 u90 90) u91 91),(R (R Z1302 u90 90) u91 91),(R (R Z1302 u90 90) u91 91)⟩,(R u113 Z2521 113),(R Z4056 u76 76),(R (R (R Z4962 u22 22) u76 76) u86 86)⟩,⟨⟨(R u113 (R u65 Z1720 65) 113),Z5739,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2841,(R Z4308 u84 84),(R (R Z5081 u78 78) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17228 ok17228)
