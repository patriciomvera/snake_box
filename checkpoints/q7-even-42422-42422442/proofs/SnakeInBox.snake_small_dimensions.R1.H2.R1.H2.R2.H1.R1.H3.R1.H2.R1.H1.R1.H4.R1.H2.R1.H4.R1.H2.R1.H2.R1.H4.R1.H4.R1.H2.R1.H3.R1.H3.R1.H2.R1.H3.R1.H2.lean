import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s35979 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 878301992559493136) (lf 8707601874500905631764) (lf 90119)) (node (lf 97318121808009) (lf 7084333429808762830864) (lf 97318121808009) (lf 97318121808009)) (node (lf 5302198343) (lf 1135012667535654940) (lf 5302198343) (lf 5302198343)) (node (lf 16040714415) (lf 1116991671688069172) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624254603) (lf 878301993499017246) (lf 792726996664057898) (lf 13624254603)) (node (lf 26941189365777) (lf 774702701744455704) (lf 26941189365777) (lf 26941189365777)) (node (lf 44535523155985) (lf 7379517371482252951582) (lf 44535523155985) (lf 44535523155985)) (node (lf 16712130743) (lf 1135012667535753280) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403094675) (lf 1116992774085738550) (lf 10403094675) (lf 10403094675)) (node (lf 134702322573461) (lf 7822230218754297856024) (lf 134702322573461) (lf 134702322573461)) (node (lf 16711884953) (lf 7822284270745919422504) (lf 16711884953) (lf 16711884953)) (node (lf 140204511772862) (lf 129756533096556) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 104464276209814) (lf 5829855753602429288464) (lf 104464276209814) (lf 104464276209814)) (node (lf 1564735) (lf 819747494782369820) (lf 1564735) (lf 1564735)) (node (lf 16443547845) (lf 9371900847131911159852) (lf 16443547845) (lf 16443547845)) (node (lf 3391821) (lf 6494019602851450667020) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1089541) (lf 83567380234264) (lf 882786895388934164) (lf 1089541)) (node (lf 8633913990596238000266) (lf 9297969740255699828752) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99135754527527676485861384) (lf 1144027563506122780) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 129757943038128) (lf 864791189114060854) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 94567664820362) (lf 1134993975838007326) (lf 9003056039848619868208) (lf 94567664820362)) (node (lf 97318524493969) (lf 6715326495137909162008) (lf 97318524493969) (lf 97318524493969)) (node (lf 1990867) (lf 864777994974527518) (lf 1990867) (lf 1990867)) (node (lf 113643749955258445950943288) (lf 9150512912042392404040) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 954862087250813074) (lf 1144021520219095098) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1107989974220161174) (lf 7822257240352062128152) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 2056395) (lf 7822203208151649861676) (lf 2056395) (lf 2056395)) (node (lf 3391773) (lf 6125057697579801018376) (lf 3391773) (lf 3391773))) (node (node (lf 352291) (lf 774698303697944592) (lf 352291) (lf 352291)) (node (lf 69823216705567) (lf 927836086473162780) (lf 69823216705567) (lf 69823216705567)) (node (lf 13282196222757368004648) (lf 9371765740242601426990) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3359063) (lf 1098955282677432332) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11208351879) (lf 927848735823216664) (lf 8560036937906308562980) (lf 11208351879)) (node (lf 11879686285) (lf 9150422809263519252496) (lf 11879686285) (lf 11879686285)) (node (lf 1053955576127045770) (lf 6641602572536254922782) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 68727329169461) (lf 9372062982216054931510) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 96217938911371) (lf 810743601377476654) (lf 936856483223175236) (lf 96217938911371)) (node (lf 32439284441139) (lf 9150341748868272947224) (lf 32439284441139) (lf 32439284441139)) (node (lf 729111) (lf 1144001175227039774) (lf 729111) (lf 729111)) (node (lf 17114833147) (lf 1135043453861691468) (lf 17114833147) (lf 17114833147))) (node (node (lf 12282159239) (lf 1144021520621748288) (lf 12282159239) (lf 12282159239)) (node (lf 31339638497305) (lf 9371846792941266337816) (lf 31339638497305) (lf 31339638497305)) (node (lf 778271) (lf 9297978762848117375020) (lf 778271) (lf 778271)) (node (lf 3162411) (lf 1098953084459974664) (lf 3162411) (lf 3162411))) (node (node (lf 1368103) (lf 6641539514444890226704) (lf 1368103) (lf 1368103)) (node (lf 105015911309471) (lf 819754091852234780) (lf 105015911309471) (lf 105015911309471)) (node (lf 7449960491) (lf 9150485876150976970798) (lf 7449960491) (lf 7449960491)) (node (lf 3211625) (lf 1098955283483230220) (lf 3211625) (lf 3211625)))) (node (node (node (lf 110511187370117) (lf 109964249595932) (lf 1044925280483213348) (lf 110511187370117)) (node (lf 61026049777679) (lf 927820693310636048) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028197556239) (lf 7822203200455068467230) (lf 61028197556239) (lf 61028197556239)) (node (lf 134705544077493) (lf 9150512904345811009594) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 3288473615) (lf 1135002774548742190) (lf 3288473615) (lf 3288473615)) (node (lf 31339638579237) (lf 6715398552731947221016) (lf 31339638579237) (lf 31339638579237)) (node (lf 1108004269683425430) (lf 7379472340983537303592) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 14020102025498824900700) (lf 1062926485121916940) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 3959660571) (lf 1117005968225271886) (lf 3959660571) (lf 3959660571)) (node (lf 9224227823600260169882) (lf 756691601501437980) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990891) (lf 7600959372857044434988) (lf 1990891) (lf 1990891)) (node (lf 3522871) (lf 7231790286609372577804) (lf 3522871) (lf 3522871))) (node (node (lf 57727649128487) (lf 9297915697060171284496) (lf 57727649128487) (lf 57727649128487)) (node (lf 4362592313) (lf 1116992771199516700) (lf 4362592313) (lf 4362592313)) (node (lf 16980484331) (lf 9372080992216517935150) (lf 16980484331) (lf 16980484331)) (node (lf 3416479) (lf 1062927584633225230) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1335429) (lf 900827137522073616) (lf 6494019607249497178132) (lf 1335429)) (node (lf 8560081976655523119240) (lf 7822203192758487072784) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 15503843527) (lf 954873077803057180) (lf 15503843527) (lf 15503843527)) (node (lf 16040960177) (lf 9150512901047276126260) (lf 16040960177) (lf 16040960177))) (node (node (lf 11476885643) (lf 900809546275553310) (lf 792727001495896106) (lf 11476885643)) (node (lf 35737416605737) (lf 837753097467166744) (lf 35737416605737) (lf 35737416605737)) (node (lf 14027448521) (lf 9150404802561591132190) (lf 14027448521) (lf 14027448521)) (node (lf 17114783927) (lf 9298086860234290741312) (lf 17114783927) (lf 17114783927))) (node (node (lf 1220629) (lf 1144014371850010678) (lf 1220629) (lf 1220629)) (node (lf 134702322458773) (lf 7084369463003828371480) (lf 134702322458773) (lf 134702322458773)) (node (lf 680011) (lf 954855485617045544) (lf 680011) (lf 680011)) (node (lf 70927023841401) (lf 630578718380752904) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 2080612377) (lf 6715299469142098378768) (lf 2080612377) (lf 2080612377)) (node (lf 69823350956091) (lf 927833887449874460) (lf 69823350956091) (lf 69823350956091)) (node (lf 7047274535) (lf 6715425586424339398702) (lf 7047274535) (lf 7047274535)) (node (lf 3539277) (lf 8707628891700623392780) (lf 3539277) (lf 3539277)))) (node (node (node (lf 10000343173) (lf 878297595049787416) (lf 7231979442191768993812) (lf 10000343173)) (node (lf 59926672416811) (lf 7379517363785671557136) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912455598217) (lf 1135043453861691420) (lf 114912455598217) (lf 114912455598217)) (node (lf 9224480056519836713138) (lf 9298023804341949300790) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 25840603766799) (lf 1144001175226966046) (lf 1062947375842525234) (lf 25840603766799)) (node (lf 11879702673) (lf 711652309108768792) (lf 11879702673) (lf 11879702673)) (node (lf 102762974726248130400632900) (lf 9298023791147809767454) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 113643749955257345633878072) (lf 9298113886230101524552) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1237015) (lf 107215269232704) (lf 1237015) (lf 1237015)) (node (lf 35737953558581) (lf 7379562404179991855128) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810525) (lf 6715425585324827770924) (lf 1810525) (lf 1810525)) (node (lf 3522845) (lf 738665114269679624) (lf 3522845) (lf 3522845))) (node (node (lf 1466531) (lf 837748699420655632) (lf 1466531) (lf 1466531)) (node (lf 69823216607263) (lf 1144008871808172060) (lf 69823216607263) (lf 69823216607263)) (node (lf 16712016101) (lf 7600896323561772761134) (lf 16712016101) (lf 16712016101)) (node (lf 3490135) (lf 855760903604781068) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1122313) (lf 1135014318682636312) (lf 765702100364902436) (lf 1122313)) (node (lf 8707655931444491223180) (lf 864770298393133072) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59928551710733) (lf 7379472335485979164702) (lf 59928551710733) (lf 59928551710733)) (node (lf 136905641320629) (lf 9150449853951027707962) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 113811198828687) (lf 878304193596047406) (lf 113811198828687) (lf 113811198828687)) (node (lf 102816619602099) (lf 6641602569237720039448) (lf 102816619602099) (lf 102816619602099)) (node (lf 974919) (lf 9371873817837565493278) (lf 974919) (lf 974919)) (node (lf 17114816755) (lf 9298113889528636407886) (lf 17114816755) (lf 17114816755))) (node (node (lf 1677893641) (lf 1135017068199903304) (lf 1677893641) (lf 1677893641)) (node (lf 66524816023577) (lf 1134990677303197720) (lf 66524816023577) (lf 66524816023577)) (node (lf 1802448) (lf 837764093791649836) (lf 1802448) (lf 1802448)) (node (lf 3211569) (lf 639588116658765836) (lf 3211569) (lf 3211569))) (node (node (lf 96218610196615) (lf 7379409277394614468624) (lf 96218610196615) (lf 96218610196615)) (node (lf 140200551866527) (lf 98961147199516) (lf 140200551866527) (lf 140200551866527)) (node (lf 16846282987) (lf 1116988373153185838) (lf 16846282987) (lf 16846282987)) (node (lf 3359091) (lf 6494001589552452780046) (lf 3359091) (lf 3359091)))) (node (node (node (lf 110512261243017) (lf 116559171977244) (lf 9003056033251550101540) (lf 110512261243017)) (node (lf 105015105904807) (lf 1143993478645645328) (lf 105015105904807) (lf 105015105904807)) (node (lf 100949364644900102929432590) (lf 6715425577628246376478) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9150688575524852891828) (lf 9371900854828492554298) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 5435957257) (lf 878301994975412276) (lf 5435957257) (lf 5435957257)) (node (lf 64324987412517) (lf 783709903146827800) (lf 64324987412517) (lf 64324987412517)) (node (lf 5973385241) (lf 9150359772062875484200) (lf 5973385241) (lf 5973385241)) (node (lf 1139548161054703836) (lf 792711605313208334) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 12550660251) (lf 1144027568137027662) (lf 12550660251) (lf 12550660251)) (node (lf 12550840493) (lf 819741997224149020) (lf 12550840493) (lf 12550840493)) (node (lf 1990819) (lf 9371846803936382615596) (lf 1990819) (lf 1990819)) (node (lf 3473723) (lf 666609719254876172) (lf 3473723) (lf 3473723))) (node (node (lf 26940786647049) (lf 6862963493724590800912) (lf 26940786647049) (lf 26940786647049)) (node (lf 12953575601) (lf 900822184887795740) (lf 12953575601) (lf 12953575601)) (node (lf 16980484269) (lf 9297978767246163886132) (lf 16980484269) (lf 16980484269)) (node (lf 3359103) (lf 9002866869972572291086) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1335431) (lf 954852740864573456) (lf 765693309103718420) (lf 1335431)) (node (lf 32438747504683) (lf 6715425569931664982032) (lf 32438747504683) (lf 32438747504683)) (node (lf 57729259987013) (lf 113254932774940) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906709713) (lf 9298276004821570879540) (lf 15906709713) (lf 15906709713))) (node (node (lf 24740957921293) (lf 927831144039825438) (lf 8560145027595900534826) (lf 24740957921293)) (node (lf 11215841098488869093392) (lf 927825091356753944) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1712329) (lf 7379535385880762466334) (lf 1712329) (lf 1712329)) (node (lf 70926621139049) (lf 9371900858127027437632) (lf 70926621139049) (lf 70926621139049))) (node (node (lf 46732801187861) (lf 900827140340645946) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123407855654) (lf 7822239225953552613400) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1007643) (lf 9150539916047970631720) (lf 1007643) (lf 1007643)) (node (lf 1729453183866961984) (lf 639585917635510280) (lf 1729453183866961984) (lf 1729453183866961984))) (node (node (lf 4362330137) (lf 684626313297985552) (lf 4362330137) (lf 4362330137)) (node (lf 35738356146207) (lf 1144006672784883740) (lf 35738356146207) (lf 35738356146207)) (node (lf 15638257831) (lf 9150395804158429397038) (lf 15638257831) (lf 15638257831)) (node (lf 3457359) (lf 7674638245168773726220) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13221601413) (lf 878304192119652376) (lf 9002893894868871446548) (lf 13221601413)) (node (lf 26941055082509) (lf 9150404794865009737744) (lf 26941055082509) (lf 26941055082509)) (node (lf 8560262142083443769540) (lf 6420223629252828135454) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66528306159669) (lf 1116992771199696950) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 87420906365067) (lf 783718705078321192) (lf 882803392089980978) (lf 87420906365067)) (node (lf 106114751766673) (lf 9297870665461944008728) (lf 106114751766673) (lf 106114751766673)) (node (lf 102762974726246480931749908) (lf 7822320294045380313118) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1121531563521933528) (lf 9372081006510169096264) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10268893331) (lf 954868685058244672) (lf 10268893331) (lf 10268893331)) (node (lf 35737953558569) (lf 9150449835259330035736) (lf 35737953558569) (lf 35737953558569)) (node (lf 8389369933) (lf 9150395803058917769260) (lf 8389369933) (lf 8389369933)) (node (lf 3473695) (lf 792708304966385672) (lf 3473695) (lf 3473695))) (node (node (lf 88255274378863047984037892) (lf 927820693310242832) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140200686117051) (lf 864786790262095900) (lf 140200686117051) (lf 140200686117051)) (node (lf 16712016073) (lf 9371783754641110941742) (lf 16712016073) (lf 16712016073)) (node (lf 3440987) (lf 8707800028486463782924) (lf 3440987) (lf 3440987)))) (node (node (node (lf 40134926082057) (lf 95668450738204) (lf 8560081973902582349860) (lf 40134926082057)) (node (lf 26941189349391) (lf 9298023783451228373008) (lf 26941189349391) (lf 26941189349391)) (node (lf 59928551661581) (lf 9150359766565317345310) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104933028053) (lf 9150485882748046737466) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7600842271574581174410) (lf 95668450983982) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 102816619585683) (lf 7379472332187444281368) (lf 102816619585683) (lf 102816619585683)) (node (lf 1777875) (lf 9298275992726942973982) (lf 1777875) (lf 1777875)) (node (lf 16846250171) (lf 9298276022413756923988) (lf 16846250171) (lf 16846250171))) (node (node (lf 84122707067016) (lf 116561319460940) (lf 84122707067016) (lf 84122707067016)) (node (lf 11585104751532957909034) (lf 9298086838244058185752) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1925349) (lf 7379562415175108132908) (lf 1925349) (lf 1925349)) (node (lf 3391797) (lf 8559928838321111941132) (lf 3391797) (lf 3391797))) (node (node (lf 8486285992611741450374) (lf 9150296708473952649232) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 140200551768223) (lf 1135006070465789980) (lf 140200551768223) (lf 140200551768223)) (node (lf 15772246187) (lf 9150512897748741242926) (lf 15772246187) (lf 15772246187)) (node (lf 3408249) (lf 7231916388498450808846) (lf 3408249) (lf 3408249)))) (node (node (node (lf 7379454317793297612932) (lf 139651063988252) (lf 7010555472807673069606) (lf 7379454317793297612932)) (node (lf 131404458746023) (lf 9371873810140984098832) (lf 131404458746023) (lf 131404458746023)) (node (lf 131405532684431) (lf 810734799445983262) (lf 131405532684431) (lf 131405532684431)) (node (lf 8121147507) (lf 900825483691229248) (lf 8121147507) (lf 8121147507))) (node (node (lf 97316511015049) (lf 954870335466537012) (lf 97316511015049) (lf 97316511015049)) (node (lf 64325255864341) (lf 9297942723055982067736) (lf 64325255864341) (lf 64325255864341)) (node (lf 1777877) (lf 7379481348182792060968) (lf 1777877) (lf 1777877)) (node (lf 70927023726655) (lf 116009483632676) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 15944730714125) (lf 1144030864524427348) (lf 15944730714125) (lf 15944730714125)) (node (lf 16980123829) (lf 86866519113756) (lf 16980123829) (lf 16980123829)) (node (lf 7852630117) (lf 1135001672419475500) (lf 7852630117) (lf 7852630117)) (node (lf 3440961) (lf 738667308461096972) (lf 3440961) (lf 3440961))) (node (node (lf 57727112224777) (lf 7600833256674315042832) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663171) (lf 1116994970222805020) (lf 1663171) (lf 1663171)) (node (lf 69826438291535) (lf 864790089602433076) (lf 69826438291535) (lf 69826438291535)) (node (lf 3473791) (lf 882783600880680974) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1597579) (lf 1134996725959720976) (lf 801722101290909716) (lf 1597579)) (node (lf 102816082649227) (lf 810727102864588816) (lf 102816082649227) (lf 102816082649227)) (node (lf 57729259970569) (lf 139646433067036) (lf 57729259970569) (lf 57729259970569)) (node (lf 130857723297968) (lf 837769591349788726) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 95117487743115) (lf 1116982328389730334) (lf 1098975073886732336) (lf 95117487743115)) (node (lf 106114751783085) (lf 1143997876691763224) (lf 106114751783085) (lf 106114751783085)) (node (lf 696403) (lf 9150422816960100646942) (lf 696403) (lf 696403)) (node (lf 66528306077753) (lf 954873077803089992) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 117110136316053) (lf 1116994973108994106) (lf 117110136316053) (lf 117110136316053)) (node (lf 93696104730988573316399126) (lf 7084387477402337886232) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 2056413) (lf 7084333445201925619756) (lf 2056413) (lf 2056413)) (node (lf 3375385) (lf 7231790284410349322248) (lf 3375385) (lf 3375385))) (node (node (lf 4362313745) (lf 9297843639466133225488) (lf 4362313745) (lf 4362313745)) (node (lf 34638576148511) (lf 837764092583575580) (lf 34638576148511) (lf 34638576148511)) (node (lf 16577781927) (lf 819750794793762862) (lf 16577781927) (lf 16577781927)) (node (lf 3424597) (lf 8707664920497642422284) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2617368583) (lf 900827138058944536) (lf 1062930884510711828) (lf 2617368583)) (node (lf 11068532859376786292748) (lf 7379535378184181071888) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 8560262142083443753096) (lf 9150341752166807830558) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 68727597867061) (lf 9150539923744552026166) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 113809185431687) (lf 878307491996762156) (lf 134149009473592) (lf 113809185431687)) (node (lf 12953460905) (lf 6641584554839210524696) (lf 12953460905) (lf 12953460905)) (node (lf 9002984002601856041108) (lf 927828389892030494) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523849851) (lf 1144027563506122828) (lf 8523849851) (lf 8523849851))) (node (node (lf 10671546515) (lf 1116999922857476160) (lf 10671546515) (lf 10671546515)) (node (lf 66524279136297) (lf 7600959361861928157208) (lf 66524279136297) (lf 66524279136297)) (node (lf 2072797) (lf 819749695282135084) (lf 2072797) (lf 2072797)) (node (lf 3195173) (lf 74775381082120) (lf 3195173) (lf 3195173))) (node (node (lf 8412526040113757855906) (lf 1143993478645252112) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115691307167) (lf 954858784151683100) (lf 106115691307167) (lf 106115691307167)) (node (lf 9150634525732254580904) (lf 9150449847353957941294) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3514795) (lf 1044912087954685964) (lf 3514795) (lf 3514795)))) (node (node (node (lf 110511187370119) (lf 107214597963804) (lf 801730897383931940) (lf 110511187370119)) (node (lf 34637904994319) (lf 7822320286348798918672) (lf 34637904994319) (lf 34637904994319)) (node (lf 100344827939109294114947084) (lf 6862972508620426952734) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136905641074869) (lf 1116994970222952506) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 9346855575561) (lf 954858789453594670) (lf 9346855575561) (lf 9346855575561)) (node (lf 8929043885775664726162) (lf 9150359763266782461976) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 2023635) (lf 6641602578033813061672) (lf 2023635) (lf 2023635)) (node (lf 14020102025499227619436) (lf 116007604584456) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 118757524684936) (lf 138551552344140) (lf 118757524684936) (lf 118757524684936)) (node (lf 12819325107) (lf 9371900836136794882072) (lf 12819325107) (lf 12819325107)) (node (lf 1925351) (lf 9150449846254446313516) (lf 1925351) (lf 1925351)) (node (lf 3359031) (lf 6272559594774731063308) (lf 3359031) (lf 3359031))) (node (node (lf 31338833174565) (lf 7084306408210998558736) (lf 31338833174565) (lf 31338833174565)) (node (lf 9371810785588751483038) (lf 900819985864507420) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 68726792429645) (lf 9298113871936450363438) (lf 68726792429645) (lf 68726792429645)) (node (lf 3187075) (lf 855761998687174670) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2885804043) (lf 878297595452440606) (lf 801731996895559718) (lf 2885804043)) (node (lf 8781442908838841073806) (lf 9298275985030361579536) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1071971074416623758) (lf 9297969747952281223198) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8523800631) (lf 9371846814931498893376) (lf 8523800631) (lf 8523800631))) (node (node (lf 936845489248256140) (lf 878304194132918326) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 11363716797751741415444) (lf 7084360455804573614104) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 2040025) (lf 7822239234749645635624) (lf 2040025) (lf 2040025)) (node (lf 115457138711701987074490430) (lf 114354779979832) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 4228112411) (lf 1144050655733727352) (lf 4228112411) (lf 4228112411)) (node (lf 138551351525556) (lf 1134993975837704220) (lf 138551351525556) (lf 138551351525556)) (node (lf 15638241445) (lf 9298086849239174463532) (lf 15638241445) (lf 15638241445)) (node (lf 3408201) (lf 6494001588452941152268) (lf 3408201) (lf 3408201))) (node (node (lf 128104447402149) (lf 9371720687753653223440) (lf 128104447402149) (lf 128104447402149)) (node (lf 954873085387358340) (lf 105558217064476) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 17114718439) (lf 9371810779537410097204) (lf 17114718439) (lf 17114718439)) (node (lf 878285499884830736) (lf 6272631656766815633428) (lf 878285499884830736) (lf 878285499884830736)))))) (node (node (node (node (node (lf 1106053) (lf 878304191582781456) (lf 9002749779680795328532) (lf 1106053)) (node (lf 128104447385737) (lf 7379481334988652527632) (lf 128104447385737) (lf 128104447385737)) (node (lf 13893181639) (lf 1144019866924613660) (lf 13893181639) (lf 13893181639)) (node (lf 9372022478413690945710) (lf 1135006070465986612) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10403045515) (lf 878304192522305566) (lf 8560081977201117233194) (lf 10403045515)) (node (lf 35737416622121) (lf 783709901133414424) (lf 35737416622121) (lf 35737416622121)) (node (lf 44535523123217) (lf 819741998700740638) (lf 44535523123217) (lf 44535523123217)) (node (lf 17114783987) (lf 1144019866924712000) (lf 17114783987) (lf 17114783987))) (node (node (lf 12013707411) (lf 1116999922186387510) (lf 12013707411) (lf 12013707411)) (node (lf 12148056213) (lf 9150395792063801491480) (lf 12148056213) (lf 12148056213)) (node (lf 778333) (lf 9150449844055423057960) (lf 778333) (lf 778333)) (node (lf 140204511707326) (lf 5239505895649074839560) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 104464276209806) (lf 6346364587667236257808) (lf 104464276209806) (lf 104464276209806)) (node (lf 35738356244535) (lf 864783491727163420) (lf 35738356244535) (lf 35738356244535)) (node (lf 16443547813) (lf 9298276000423524368428) (lf 16443547813) (lf 16443547813)) (node (lf 3440973) (lf 765688906225369100) (lf 3440973) (lf 3440973)))) (node (node (node (lf 2483101701) (lf 107212584484888) (lf 1062930883168108564) (lf 2483101701)) (node (lf 1417261) (lf 9371756716550672252944) (lf 1417261) (lf 1417261)) (node (lf 128107132035271) (lf 1117009263874179100) (lf 128107132035271) (lf 128107132035271)) (node (lf 111830139851395719213236274) (lf 7600923349557583544374) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 94567463469188) (lf 1135014319085289502) (lf 8781713125362212110384) (lf 94567463469188)) (node (lf 11879702697) (lf 6862900447727854010392) (lf 11879702697) (lf 11879702697)) (node (lf 1728659) (lf 7600923336363444011038) (lf 1728659) (lf 1728659)) (node (lf 113643749955258445950812216) (lf 9298086864632337252424) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 7822230218758660702340) (lf 900825489529700416) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1107986125593821334) (lf 9150422813661565763608) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1663131) (lf 9150368781461153497132) (lf 1663131) (lf 1663131)) (node (lf 3440925) (lf 6493992579054663139336) (lf 3440925) (lf 3440925))) (node (node (lf 1351843) (lf 783705503086903312) (lf 1351843) (lf 1351843)) (node (lf 34638307647519) (lf 954857684640038940) (lf 34638307647519) (lf 34638307647519)) (node (lf 16712016103) (lf 7084387489496965791790) (lf 16712016103) (lf 16712016103)) (node (lf 3408215) (lf 76974404337676) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13355835527) (lf 954852741401444376) (lf 8707610890496253411364) (lf 13355835527)) (node (lf 11611185293) (lf 9297996761853464100880) (lf 11611185293) (lf 11611185293)) (node (lf 44535388921869) (lf 6715389548831227346974) (lf 44535388921869) (lf 44535388921869)) (node (lf 112434528969722038816768052) (lf 9372080996614564446262) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 113810124955787) (lf 878300895061114926) (lf 1098986069808808004) (lf 113810124955787)) (node (lf 63225610018867) (lf 9297915701458217795608) (lf 63225610018867) (lf 63225610018867)) (node (lf 680007) (lf 7822347315643144585246) (lf 680007) (lf 680007)) (node (lf 16980599027) (lf 1144050653250650188) (lf 16980599027) (lf 16980599027))) (node (node (lf 1253401) (lf 954873085252239432) (lf 1253401) (lf 1253401)) (node (lf 66524279119913) (lf 927825091357147160) (lf 66524279119913) (lf 66524279119913)) (node (lf 14765719760) (lf 9371765739143089799212) (lf 14765719760) (lf 14765719760)) (node (lf 3195179) (lf 6051171644292049518604) (lf 3195179) (lf 3195179))) (node (node (lf 30239724216359) (lf 6715326490739862650896) (lf 30239724216359) (lf 30239724216359)) (node (lf 140200551866551) (lf 837768490630152220) (lf 140200551866551) (lf 140200551866551)) (node (lf 8255266859) (lf 9298059828740921819182) (lf 8255266859) (lf 8255266859)) (node (lf 3178861) (lf 9002677718788222386190) (lf 3178861) (lf 3178861)))) (node (node (node (lf 92919001391241) (lf 10939367452) (lf 1062939679261130788) (lf 92919001391241)) (node (lf 105015240155303) (lf 954842291477512208) (lf 105015240155303) (lf 105015240155303)) (node (lf 100949364644900102929465414) (lf 9150368773764572102686) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9298276040563618513108) (lf 9298086856935755857978) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1140957193) (lf 1135014320159031342) (lf 1140957193) (lf 1140957193)) (node (lf 31339638579221) (lf 6862972505321892069400) (lf 31339638579221) (lf 31339638579221)) (node (lf 1777753) (lf 774711499985092648) (lf 1777753) (lf 1777753)) (node (lf 16980599021) (lf 76974404558860) (lf 16980599021) (lf 16980599021))) (node (node (lf 3959676955) (lf 1117005970372755534) (lf 3959676955) (lf 3959676955)) (node (lf 12953542837) (lf 774706000279355420) (lf 12953542837) (lf 12953542837)) (node (lf 1925315) (lf 7822320301741961707564) (lf 1925315) (lf 1925315)) (node (lf 3359035) (lf 8707529812508821061644) (lf 3359035) (lf 3359035))) (node (node (lf 57728185999399) (lf 6420241635954756255760) (lf 57728185999399) (lf 57728185999399)) (node (lf 4362592305) (lf 1135007169977434140) (lf 4362592305) (lf 4362592305)) (node (lf 15906726061) (lf 6863008549512073887796) (lf 15906726061) (lf 15906726061)) (node (lf 3441021) (lf 1071934784022183950) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1597573) (lf 89619861962768) (lf 765693304271880212) (lf 1597573)) (node (lf 1044931881915957384) (lf 9150368766067990708240) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 13893165191) (lf 1117002666804314140) (lf 13893165191) (lf 13893165191)) (node (lf 16040927441) (lf 9298086853637220974644) (lf 16040927441) (lf 16040927441))) (node (node (lf 13624500363) (lf 900827138461597726) (lf 855777391849963562) (lf 13624500363)) (node (lf 26941055115281) (lf 864774695634042904) (lf 26941055115281) (lf 26941055115281)) (node (lf 1712335) (lf 9297978755151535980574) (lf 1712335) (lf 1712335)) (node (lf 16577781943) (lf 9371873836529263165504) (lf 16577781943) (lf 16577781943))) (node (node (lf 29139004497941) (lf 1144021519950659638) (lf 29139004497941) (lf 29139004497941)) (node (lf 1098977826827436180) (lf 7379517368183718068248) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 679963) (lf 1116985074618302504) (lf 679963) (lf 679963)) (node (lf 70927023841345) (lf 7231754255613330292744) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 2080612369) (lf 6862873421732043227152) (lf 2080612369) (lf 2080612369)) (node (lf 35738356211759) (lf 954855485616750620) (lf 35738356211759) (lf 35738356211759)) (node (lf 7449927719) (lf 6862999539014284247086) (lf 7449927719) (lf 7449927719)) (node (lf 3359055) (lf 765688911057207308) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11074084997) (lf 810737553325326360) (lf 9002866873271107174420) (lf 11074084997)) (node (lf 24741897609229) (lf 819734302119346192) (lf 24741897609229) (lf 24741897609229)) (node (lf 128106595131529) (lf 1144050653250650140) (lf 128106595131529) (lf 128106595131529)) (node (lf 2007157) (lf 9371810780636921724982) (lf 2007157) (lf 2007157))) (node (node (lf 43432789811215) (lf 1144021518340046878) (lf 1098976173398360114) (lf 43432789811215)) (node (lf 106114751766697) (lf 7600770210677578252312) (lf 106114751766697) (lf 106114751766697)) (node (lf 102762089264516544363790356) (lf 9371810767442782191646) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1121531563521933528) (lf 9371900862525073948744) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 2080579607) (lf 927847087293972544) (lf 2080579607) (lf 2080579607)) (node (lf 31339772813353) (lf 864774696439644184) (lf 31339772813353) (lf 31339772813353)) (node (lf 6241820749) (lf 6862999537914772619308) (lf 6241820749) (lf 6241820749)) (node (lf 3359007) (lf 6494001586253917896712) (lf 3359007) (lf 3359007))) (node (node (lf 1351717) (lf 864770297587531792) (lf 1351717) (lf 1351717)) (node (lf 106115691405495) (lf 810743593928343580) (lf 106115691405495) (lf 106115691405495)) (node (lf 15638241481) (lf 7822257252446690033710) (lf 15638241481) (lf 15638241481)) (node (lf 3539287) (lf 7674728317161321299980) (lf 3539287) (lf 3539287)))) (node (node (node (lf 22541666230281) (lf 1144021517937393688) (lf 8707628904894762926116) (lf 22541666230281)) (node (lf 1433647) (lf 7600923328666862616592) (lf 1433647) (lf 1433647)) (node (lf 59928820162629) (lf 774706002426953758) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104664576181) (lf 9298023806540972556346) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 6420178585566483398790) (lf 878307492130979886) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 100617462112403) (lf 6715389545532692463640) (lf 100617462112403) (lf 100617462112403)) (node (lf 581655) (lf 9150539910550412492830) (lf 581655) (lf 581655)) (node (lf 17114816747) (lf 9371900865823608832078) (lf 17114816747) (lf 17114816747))) (node (node (lf 3825410069) (lf 1135017070347386952) (lf 3825410069) (lf 3825410069)) (node (lf 66524279021593) (lf 1143997876692156440) (lf 66524279021593) (lf 66524279021593)) (node (lf 1769680) (lf 7822257251347178405932) (lf 1769680) (lf 1769680)) (node (lf 3326257) (lf 7010402336126691033100) (lf 3326257) (lf 3326257))) (node (node (lf 100617059360903) (lf 711647911062257680) (lf 100617059360903) (lf 100617059360903)) (node (lf 105015642808479) (lf 927840484519739420) (lf 105015642808479) (lf 105015642808479)) (node (lf 16040943819) (lf 1135002771931103278) (lf 16040943819) (lf 16040943819)) (node (lf 3178869) (lf 8781397854696597929998) (lf 3178869) (lf 3178869)))) (node (node (node (lf 6198790635083801870468) (lf 116561319460892) (lf 1071946879858491428) (lf 6198790635083801870468)) (node (lf 96218744414351) (lf 7822347307946563190800) (lf 96218744414351) (lf 96218744414351)) (node (lf 100949364644899552838074382) (lf 6862999530218191224862) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9298262528114529304756) (lf 9298276008120105762874) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 82209907429028706310520840) (lf 900827139937992756) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 64324987412501) (lf 7600842268271616311320) (lf 64324987412501) (lf 64324987412501)) (node (lf 8120901705) (lf 9297933724652820332584) (lf 8120901705) (lf 8120901705)) (node (lf 2089087) (lf 1098956382189281294) (lf 2089087) (lf 2089087))) (node (node (lf 12550627475) (lf 1117009268907638868) (lf 12550627475) (lf 12550627475)) (node (lf 16980074677) (lf 837756396002066460) (lf 16980074677) (lf 16980074677)) (node (lf 8929278100447367282850) (lf 927836086473424940) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3506491) (lf 6125057699778824273932) (lf 3506491) (lf 3506491))) (node (node (lf 57727649128485) (lf 7084324422609508073488) (lf 57727649128485) (lf 57727649128485)) (node (lf 12953567408) (lf 102259682131996) (lf 12953567408) (lf 12953567408)) (node (lf 1135037413930598572) (lf 9371765743541136310324) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3383707) (lf 855762003116408846) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597575) (lf 954870333050617872) (lf 8707655917696434176020) (lf 1597575)) (node (lf 58827831894059) (lf 6862999522521609830416) (lf 58827831894059) (lf 58827831894059)) (node (lf 40136939708425) (lf 116553870311452) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906513073) (lf 9372062981116543303732) (lf 15906513073) (lf 15906513073))) (node (node (lf 42333143965709) (lf 927848736225869854) (lf 801737494453698608) (lf 42333143965709)) (node (lf 11215908654132681342992) (lf 954846689523630104) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14027399313) (lf 837756397210255390) (lf 14027399313) (lf 14027399313)) (node (lf 70926621139001) (lf 9298276011418640646208) (lf 70926621139001) (lf 70926621139001))) (node (node (lf 99516071190675) (lf 107214866579514) (lf 99516071190675) (lf 99516071190675)) (node (lf 93696104730989123407855638) (lf 9150404799263056248856) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608356753915930) (lf 9371900844932887904296) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3350935) (lf 7674485120582419595272) (lf 3350935) (lf 3350935))) (node (node (lf 4362330129) (lf 7600743184681767469072) (lf 4362330129) (lf 4362330129)) (node (lf 69823350956079) (lf 783720896249823260) (lf 69823350956079) (lf 69823350956079)) (node (lf 16577847527) (lf 9297969756748374245422) (lf 16577847527) (lf 16577847527)) (node (lf 3539279) (lf 8707655913298387664908) (lf 3539279) (lf 3539279)))) (node (node (node (lf 11074183301) (lf 864780748853870616) (lf 882786899415564308) (lf 11074183301)) (node (lf 59926672416805) (lf 9297978747454954586128) (lf 59926672416805) (lf 59926672416805)) (node (lf 7969930299079227113608) (lf 6715371534432717832222) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 68727329415253) (lf 1135007169977614390) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 96216999387275) (lf 878307491728326696) (lf 104462195081272) (lf 96216999387275)) (node (lf 12953460909) (lf 9371657641756916432920) (lf 12953460909) (lf 12953460909)) (node (lf 9003002018649834406084) (lf 9150485867354883948574) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905708339416) (lf 954876376337989708) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 10671562903) (lf 954868679756505152) (lf 10671562903) (lf 10671562903)) (node (lf 35737953558553) (lf 9298023787849274884120) (lf 35737953558553) (lf 35737953558553)) (node (lf 6241755165) (lf 9297969755648862617644) (lf 6241755165) (lf 6241755165)) (node (lf 3490079) (lf 792708309798223880) (lf 3490079) (lf 3490079))) (node (node (lf 99517413531813) (lf 954842291477118992) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115691372719) (lf 900815587817930780) (lf 106115691372719) (lf 106115691372719)) (node (lf 16712016041) (lf 864786791067549742) (lf 16712016041) (lf 16712016041)) (node (lf 3473755) (lf 9002947933666353479692) (lf 3473755) (lf 3473755)))) (node (node (node (lf 84122371432583) (lf 107214061027356) (lf 8707655926492527198244) (lf 84122371432583)) (node (lf 61026184060971) (lf 9371810759746200797200) (lf 61026184060971) (lf 61026184060971)) (node (lf 100344827939109294114947140) (lf 9297933719155262193694) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104933028021) (lf 9298059835337991585850) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 7600842271574581174406) (lf 107214061273134) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 133603213631667) (lf 774702703892070424) (lf 133603213631667) (lf 133603213631667)) (node (lf 1777863) (lf 9372062969021915398174) (lf 1777863) (lf 1777863)) (node (lf 2072701) (lf 9372062998708729348180) (lf 2072701) (lf 2072701))) (node (node (lf 972861642219094152) (lf 136350381572172) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 11585104751532957909018) (lf 9371873814539030609944) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1990885) (lf 864785691555921964) (lf 1990885) (lf 1990885)) (node (lf 3424565) (lf 8707502790911056789516) (lf 3424565) (lf 3424565))) (node (node (lf 8486322021408760414342) (lf 9297870661063897497616) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7084410014100092207262) (lf 1144013269854748700) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 9224444023324234301610) (lf 9298086850338686091310) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3424633) (lf 8707655914397899292686) (lf 3424633) (lf 3424633)))) (node (node (node (lf 7379454317793767399558) (lf 878294296917508126) (lf 8560081975002093977638) (lf 7379454317793767399558)) (node (lf 131403384938639) (lf 9150539902853831098384) (lf 131403384938639) (lf 131403384938639)) (node (lf 1071971074416656582) (lf 7600869293167915466782) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 8523817079) (lf 7822320312737077985344) (lf 8523817079) (lf 8523817079))) (node (node (lf 114908697059465) (lf 1116991674574110772) (lf 114908697059465) (lf 114908697059465)) (node (lf 64324987297813) (lf 9371729699350954491928) (lf 64324987297813) (lf 64324987297813)) (node (lf 16711885013) (lf 7084360464600666636328) (lf 16711885013) (lf 16711885013)) (node (lf 115457138711704186634747998) (lf 792724799452741670) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 1946329101) (lf 1144030866671910996) (lf 1946329101) (lf 1946329101)) (node (lf 16980123821) (lf 927828389891653660) (lf 16980123821) (lf 16980123821)) (node (lf 7315693605) (lf 1144008871808434220) (lf 7315693605) (lf 7315693605)) (node (lf 3522881) (lf 8707601870102859120652) (lf 3522881) (lf 3522881))) (node (node (lf 31339370061833) (lf 7822194185559232315408) (lf 31339370061833) (lf 31339370061833)) (node (lf 1613893) (lf 1135009369000722460) (lf 1613893) (lf 1613893)) (node (lf 69826438094895) (lf 7822284277342989189172) (lf 69826438094895) (lf 69826438094895)) (node (lf 3506559) (lf 9002947934765865107470) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1335443) (lf 1135014318145765392) (lf 9002812830075578630164) (lf 1335443)) (node (lf 6862972516324592599178) (lf 7600869285471334072336) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 99135754527527676485877828) (lf 954876376337989660) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1071986469257216176) (lf 7822257256844736544822) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 95117487743109) (lf 1116999920575774750) (lf 96765613637680) (lf 95117487743109)) (node (lf 97318524526737) (lf 6346391613663047041048) (lf 97318524526737) (lf 97318524526737)) (node (lf 942163) (lf 9297996769550045495326) (lf 942163) (lf 942163)) (node (lf 70926621024313) (lf 1117002666804346952) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 117110136283269) (lf 1116999922454822970) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015642742935) (lf 7379535382582227583000) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810587) (lf 7379481350381815316524) (lf 1810587) (lf 1810587)) (node (lf 3408153) (lf 8707529810309797806088) (lf 3408153) (lf 3408153))) (node (node (lf 4362280977) (lf 9371630615761105649680) (lf 4362280977) (lf 4362280977)) (node (lf 69823216705591) (lf 864785690750451740) (lf 69823216705591) (lf 69823216705591)) (node (lf 15503777959) (lf 7822239238048180518958) (lf 15503777959) (lf 15503777959)) (node (lf 3473749) (lf 882782497342423052) (lf 3473749) (lf 3473749)))) (node (node (node (lf 9597689991) (lf 89620398833688) (lf 1098959681529741332) (lf 9597689991)) (node (lf 11879686315) (lf 837748700628860944) (lf 11879686315) (lf 11879686315)) (node (lf 1663051) (lf 9297915704756752678942) (lf 1663051) (lf 1663051)) (node (lf 66528306045013) (lf 9298113876334496874550) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 96217938927759) (lf 927848737165393964) (lf 7674728344649111994430) (lf 96217938927759)) (node (lf 11879653521) (lf 6715371531134182948888) (lf 11879653521) (lf 11879653521)) (node (lf 729171) (lf 954849988058906654) (lf 729171) (lf 729171)) (node (lf 8389615675) (lf 1117009263874179148) (lf 8389615675) (lf 8389615675))) (node (node (lf 12282159251) (lf 1135012670153392192) (lf 12282159251) (lf 12282159251)) (node (lf 66524279136281) (lf 7822320290746845429784) (lf 66524279136281) (lf 66524279136281)) (node (lf 16980353237) (lf 7600878308063751618604) (lf 16980353237) (lf 16980353237)) (node (lf 3227941) (lf 7231979435594699227144) (lf 3227941) (lf 3227941))) (node (node (lf 8412490009117514285188) (lf 6198817656675055681552) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 140200686117039) (lf 1116988373152940060) (lf 140200686117039) (lf 140200686117039)) (node (lf 1925227) (lf 9298023799943902789678) (lf 1925227) (lf 1925227)) (node (lf 3162467) (lf 8781713105571002810380) (lf 3162467) (lf 3162467)))) (node (node (node (lf 84122371432581) (lf 107214866432028) (lf 8707664933691781955620) (lf 84122371432581)) (node (lf 25841409253391) (lf 9150485859658302554128) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827939107644646129676) (lf 7084333437505344225310) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104664461525) (lf 1135009369000869946) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1140973581) (lf 954870335063883822) (lf 1140973581) (lf 1140973581)) (node (lf 8929061900174174208146) (lf 9297933715856727310360) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 2023623) (lf 6715389554328785485864) (lf 2023623) (lf 2023623)) (node (lf 14020102025499227619420) (lf 666609716234977292) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 118757524668552) (lf 139648916504652) (lf 118757524668552) (lf 118757524668552)) (node (lf 12819325099) (lf 9298275989428408090648) (lf 12819325099) (lf 12819325099)) (node (lf 1990887) (lf 9298023798844391161900) (lf 1990887) (lf 1990887)) (node (lf 3408183) (lf 6493920523659648335884) (lf 3408183) (lf 3408183))) (node (node (lf 22542605918217) (lf 756683907336044560) (lf 22542605918217) (lf 22542605918217)) (node (lf 9371810785588483047582) (lf 100060658843676) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 68726792233005) (lf 9371900848231422787630) (lf 68726792233005) (lf 68726792233005)) (node (lf 3219847) (lf 882783596854050830) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9597722763) (lf 810737553727979550) (lf 855775192826708006) (lf 9597722763)) (node (lf 1450033) (lf 9372062961325334003728) (lf 1450033) (lf 1450033)) (node (lf 1071970524325265550) (lf 9371756724247253647390) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16712130803) (lf 927847081589702720) (lf 16712130803) (lf 16712130803))) (node (node (lf 936845489248256136) (lf 878307492667850806) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 12148170917) (lf 7379508360984463310872) (lf 12148170917) (lf 12148170917)) (node (lf 1777817) (lf 9297996775047603634216) (lf 1777817) (lf 1777817)) (node (lf 115457101795695841518534718) (lf 14161018936) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 86441664369572064459407374) (lf 1144050657881211000) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 138551351525548) (lf 1144001175226662940) (lf 138551351525548) (lf 138551351525548)) (node (lf 16443613413) (lf 9371873825534146887724) (lf 16443613413) (lf 16443613413)) (node (lf 3424585) (lf 7231871351402665394188) (lf 3424585) (lf 3424585))) (node (node (lf 97318121824393) (lf 6641611572038928285712) (lf 97318121824393) (lf 97318121824393)) (node (lf 1026930679425286276) (lf 927847081589604380) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911055) (lf 9150485879449511854132) (lf 16040911055) (lf 16040911055)) (node (lf 89619861569552) (lf 6493992585651732906004) (lf 89619861569552) (lf 89619861569552)))))) (node (node (node (node (node (lf 1138821) (lf 864780748316999696) (lf 738671711339446292) (lf 1138821)) (node (lf 792726454291169416) (lf 783705505100316688) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 15503794375) (lf 109956263641116) (lf 15503794375) (lf 15503794375)) (node (lf 16040960233) (lf 1144013269854945332) (lf 16040960233) (lf 16040960233))) (node (node (lf 11476787339) (lf 864780749256523806) (lf 8707655929791062081578) (lf 11476787339)) (node (lf 26941189333009) (lf 810731499300290584) (lf 26941189333009) (lf 26941189333009)) (node (lf 44535388905489) (lf 7600878300367170224158) (lf 44535388905489) (lf 44535388905489)) (node (lf 16577880247) (lf 7822347334334842257472) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013756563) (lf 1135007172595253302) (lf 12013756563) (lf 12013756563)) (node (lf 16443154597) (lf 9297969744653746339864) (lf 16443154597) (lf 16443154597)) (node (lf 761931) (lf 7822320299542938452008) (lf 761931) (lf 761931)) (node (lf 140204243271870) (lf 5460866824533992112136) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 104464276177038) (lf 6420151563962208682000) (lf 104464276177038) (lf 104464276177038)) (node (lf 35738356244527) (lf 900812289282998300) (lf 35738356244527) (lf 35738356244527)) (node (lf 15369543845) (lf 9372062976718496792620) (lf 15369543845) (lf 15369543845)) (node (lf 3457357) (lf 7010528436916257636364) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2483134469) (lf 734173610880778264) (lf 1098959680723943444) (lf 2483134469)) (node (lf 26941055131685) (lf 6863008529720864587792) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912455614601) (lf 1135023662652096540) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443662515) (lf 7822284278442500816950) (lf 16443662515) (lf 16443662515))) (node (node (lf 94567664820356) (lf 1144001175226703902) (lf 9003074054247129382960) (lf 94567664820356)) (node (lf 106114751783057) (lf 7084261376612771282968) (lf 106114751783057) (lf 106114751783057)) (node (lf 1744981) (lf 7822284265248361283614) (lf 1744981) (lf 1744981)) (node (lf 113643491687329514818043960) (lf 9371873840927309676616) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 954862087049461892) (lf 900827140743299136) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1107989974220062870) (lf 9297996766251510611992) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2056347) (lf 9297942734051098345516) (lf 2056347) (lf 2056347)) (node (lf 3473693) (lf 738665109437841416) (lf 3473693) (lf 3473693))) (node (node (lf 1368227) (lf 810727101253779472) (lf 1368227) (lf 1368227)) (node (lf 69823216672815) (lf 1116987273641295900) (lf 69823216672815) (lf 69823216672815)) (node (lf 15638257865) (lf 7379535394676855488558) (lf 15638257865) (lf 15638257865)) (node (lf 3424599) (lf 7231979437793722482700) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11208417415) (lf 954870333587488792) (lf 747687706687225892) (lf 11208417415)) (node (lf 15906218149) (lf 9371783738148436525072) (lf 15906218149) (lf 15906218149)) (node (lf 59928551710789) (lf 6862963501421172195358) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104933028083) (lf 864793388137316410) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 96217938911367) (lf 819750800632234030) (lf 1098992666878574672) (lf 96217938911367)) (node (lf 63225878470707) (lf 9371702677753190219800) (lf 63225878470707) (lf 63225878470707)) (node (lf 974931) (lf 9150512888952648220702) (lf 974931) (lf 974931)) (node (lf 16980599019) (lf 1144052852273938508) (lf 16980599019) (lf 16980599019))) (node (node (lf 31337759301653) (lf 1117002669690388552) (lf 31337759301653) (lf 31337759301653)) (node (lf 66524279119897) (lf 954846689524023320) (lf 66524279119897) (lf 66524279119897)) (node (lf 14765719760) (lf 7084387488397454164012) (lf 14765719760) (lf 14765719760)) (node (lf 3326251) (lf 6272532573176966791180) (lf 3326251) (lf 3326251))) (node (node (lf 88859811084653856798556166) (lf 6862900443329807499280) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 105015911243935) (lf 864790088797028380) (lf 105015911243935) (lf 105015911243935)) (node (lf 7181262891) (lf 9371846805035894243374) (lf 7181262891) (lf 7181262891)) (node (lf 3244397) (lf 6493992582353198022670) (lf 3244397) (lf 3244397)))) (node (node (node (lf 110511187435657) (lf 13086851100) (lf 1098968476816965668) (lf 110511187435657)) (node (lf 97318524477583) (lf 1116971880478769168) (lf 97318524477583) (lf 97318524477583)) (node (lf 100948774286038799349235726) (lf 9297942726354516951070) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9298276040563618513076) (lf 9150539925943575281722) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 3288473613) (lf 1144009973803499566) (lf 3288473613) (lf 3288473613)) (node (lf 64325255864371) (lf 7084333434206809341976) (lf 64325255864371) (lf 64325255864371)) (node (lf 5973385289) (lf 7600833269868454576168) (lf 5973385289) (lf 5973385289)) (node (lf 16980549869) (lf 116007873019916) (lf 16980549869) (lf 16980549869))) (node (node (lf 10671579283) (lf 1135020366734786638) (lf 10671579283) (lf 10671579283)) (node (lf 12953542829) (lf 783713199668314140) (lf 12953542829) (lf 12953542829)) (node (lf 1925283) (lf 9150485875051465343020) (lf 1925283) (lf 1925283)) (node (lf 3391803) (lf 8781316788803793485836) (lf 3391803) (lf 3391803))) (node (node (lf 57727112241161) (lf 6641602564839673528336) (lf 57727112241161) (lf 57727112241161)) (node (lf 8657575999) (lf 1144014369366392860) (lf 8657575999) (lf 8657575999)) (node (lf 16980484325) (lf 7084369478396991160372) (lf 16980484325) (lf 16980484325)) (node (lf 3506557) (lf 78073915965454) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1138823) (lf 107212048007184) (lf 7010528441314304147476) (lf 1138823)) (node (lf 1044931881915941000) (lf 9297942718657935556624) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 8486430125394151096454) (lf 1135017065582231580) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040927409) (lf 9298113875234985246772) (lf 16040927409) (lf 16040927409))) (node (node (lf 7453250302387237781643) (lf 89620801486878) (lf 1044928579018096682) (lf 7453250302387237781643)) (node (lf 35737416605713) (lf 900803493189877784) (lf 35737416605713) (lf 35737416605713)) (node (lf 14027448465) (lf 9371765731446508404766) (lf 14027448465) (lf 14027448465)) (node (lf 9372063017957968363702) (lf 9150539929242110165056) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 46731190542357) (lf 864793393975787578) (lf 46731190542357) (lf 46731190542357)) (node (lf 1499191) (lf 819738700165857304) (lf 1499191) (lf 1499191)) (node (lf 1007691) (lf 1144006672785178664) (lf 1007691) (lf 1007691)) (node (lf 70927023808577) (lf 7674476113383164837896) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 4362330141) (lf 7084234350616960499728) (lf 4362330141) (lf 4362330141)) (node (lf 35738356211743) (lf 1116985074618007580) (lf 35738356211743) (lf 35738356211743)) (node (lf 16040927463) (lf 810743595539005486) (lf 16040927463) (lf 16040927463)) (node (lf 3408207) (lf 792710503989641228) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13221568645) (lf 878300893584719896) (lf 855765301651292180) (lf 13221568645)) (node (lf 59926403964965) (lf 7600878292670588829712) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107668971721) (lf 1144052852273938460) (lf 128107668971721) (lf 128107668971721)) (node (lf 68727597867123) (lf 9150485880549023481910) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 43433863553039) (lf 774711505823563816) (lf 97865125265458) (lf 43433863553039)) (node (lf 97318390276241) (lf 7822131139562495524888) (lf 97318390276241) (lf 97318390276241)) (node (lf 102762974726248130400632852) (lf 900806791993557022) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905708437736) (lf 9298276015816687157320) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 3691192343) (lf 927848738507571264) (lf 3691192343) (lf 3691192343)) (node (lf 31339772813337) (lf 7600923333064909127704) (lf 31339772813337) (lf 31339772813337)) (node (lf 8389369941) (lf 810742496027377708) (lf 8389369941) (lf 8389369941)) (node (lf 3408159) (lf 747672308692598792) (lf 3408159) (lf 3408159))) (node (node (lf 29140078370853) (lf 900799095143366672) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115691405487) (lf 819750793317302300) (lf 106115691405487) (lf 106115691405487)) (node (lf 15638241449) (lf 9150422825756193669166) (lf 15638241449) (lf 15638241449)) (node (lf 3359067) (lf 9002893890470824935436) (lf 3359067) (lf 3359067)))) (node (node (node (lf 40133852274697) (lf 89620801110044) (lf 792723698129174564) (lf 40133852274697)) (node (lf 26941189349415) (lf 7822284257551779889168) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535388872717) (lf 7600833264370896437278) (lf 44535388872717) (lf 44535388872717)) (node (lf 134706483601589) (lf 9371810782835944980538) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 7600770206283894702214) (lf 900815593925050414) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 133602945179827) (lf 6862963498122637312024) (lf 133602945179827) (lf 133602945179827)) (node (lf 974871) (lf 9298113863140357341214) (lf 974871) (lf 974871)) (node (lf 17114816699) (lf 9298276019115222040654) (lf 17114816699) (lf 17114816699))) (node (node (lf 3825410057) (lf 113262784528460) (lf 3825410057) (lf 3825410057)) (node (lf 1531963) (lf 7822347312344609701912) (lf 1531963) (lf 1531963)) (node (lf 106994141370981130044981282) (lf 9150422824656682041388) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326259) (lf 7231763265011608305676) (lf 3326259) (lf 3326259))) (node (node (lf 6715398561535624495238) (lf 7600770206279531741200) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 140200551833775) (lf 954862082686615580) (lf 140200551833775) (lf 140200551833775)) (node (lf 16040943787) (lf 1144009971320061998) (lf 16040943787) (lf 16040943787)) (node (lf 3252619) (lf 8560054940210190172174) (lf 3252619) (lf 3252619)))) (node (node (node (lf 7379382255801213173892) (lf 136352529055772) (lf 1098968477622763556) (lf 7379382255801213173892)) (node (lf 105015105904783) (lf 9150512881256066826256) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912858267791) (lf 7084360459103108497438) (lf 114912858267791) (lf 114912858267791)) (node (lf 9298276040562678857908) (lf 9372062984415078187066) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 79724190736521) (lf 107214463926324) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339638464533) (lf 7822203197156533583896) (lf 31339638464533) (lf 31339638464533)) (node (lf 5973286937) (lf 9371720700947792756776) (lf 5973286937) (lf 5973286937)) (node (lf 70927023825007) (lf 78073916186638) (lf 70927023825007) (lf 70927023825007))) (node (node (lf 12550627467) (lf 1135023665269669972) (lf 12550627467) (lf 12550627467)) (node (lf 16980074669) (lf 864777994168942620) (lf 16980074669) (lf 16980074669)) (node (lf 7852597349) (lf 954857684640301100) (lf 7852597349) (lf 7852597349)) (node (lf 3522875) (lf 6272631652368769122316) (lf 3522875) (lf 3522875))) (node (node (lf 31338833158153) (lf 7379472327789397770256) (lf 31338833158153) (lf 31338833158153)) (node (lf 1614019) (lf 927843783054671900) (lf 1614019) (lf 1614019)) (node (lf 1957999) (lf 9297996781644673400884) (lf 1957999) (lf 1957999)) (node (lf 3408255) (lf 8560172033800502018062) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1204363) (lf 1116982327450206224) (lf 9002803822876323872788) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 7084360451406527102992) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729259986953) (lf 136347495530524) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638077617) (lf 9372080995515052818484) (lf 15638077617) (lf 15638077617))) (node (node (lf 42334217707533) (lf 954852741804097566) (lf 1044931877552980016) (lf 42334217707533)) (node (lf 11215908654132547092496) (lf 1116976278524887064) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 14027399313) (lf 7600896314765679738910) (lf 14027399313) (lf 14027399313)) (node (lf 70926621122665) (lf 9372062987713613070400) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 99516071190661) (lf 927848738104918074) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104703966975552176150) (lf 9297978751853001097240) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1810643) (lf 6715398563727063498796) (lf 1810643) (lf 1810643)) (node (lf 3547567) (lf 6051198663690790535176) (lf 3547567) (lf 3547567))) (node (node (lf 1946361873) (lf 7822104113566684741648) (lf 1946361873) (lf 1946361873)) (node (lf 69823350956063) (lf 810742494416699420) (lf 69823350956063) (lf 69823350956063)) (node (lf 16040911047) (lf 6863008546213539004462) (lf 16040911047) (lf 16040911047)) (node (lf 3375445) (lf 8781442889593360089100) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13221666949) (lf 878307490654584856) (lf 9002947938064399990804) (lf 13221666949)) (node (lf 59926672416781) (lf 9371765723749927010320) (lf 59926672416781) (lf 59926672416781)) (node (lf 8560226109437932765320) (lf 7084306415907579953182) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 68727597867109) (lf 1144014369366573110) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 87420906365063) (lf 954855490918711336) (lf 107760730013752) (lf 87420906365063)) (node (lf 11879686289) (lf 6346436649659320827928) (lf 11879686289) (lf 11879686289)) (node (lf 8117540287063797563540) (lf 9298059819944828796958) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 136905574121688) (lf 1117005965339246668) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 10268893319) (lf 954870336271843392) (lf 10268893319) (lf 10268893319)) (node (lf 66524816023607) (lf 9371810764144247308312) (lf 66524816023607) (lf 66524816023607)) (node (lf 8389369885) (lf 7084369473998944649260) (lf 8389369885) (lf 8389369885)) (node (lf 3522847) (lf 1044909887320424456) (lf 3522847) (lf 3522847))) (node (node (lf 125905692598437) (lf 1116971880478375952) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115691372703) (lf 95662612267036) (lf 106115691372703) (lf 106115691372703)) (node (lf 15638012073) (lf 7600923345159537033262) (lf 15638012073) (lf 15638012073)) (node (lf 3490139) (lf 936825696897597452) (lf 3490139) (lf 3490139)))) (node (node (node (lf 92918464454791) (lf 107214463729692) (lf 8781442902787499622436) (lf 92918464454791)) (node (lf 26941189316623) (lf 900799095412162576) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344237589254090412032012) (lf 9371720695450234617886) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136905641205973) (lf 9371846811632964010042) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 7600842271574514024582) (lf 927837191689322542) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 6863008549520194945170) (lf 7600833261072361553944) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 2023641) (lf 9372080983420424912926) (lf 2023641) (lf 2023641)) (node (lf 70926889558125) (lf 9372081013107238862932) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 118757524684948) (lf 136352529055820) (lf 118757524684948) (lf 118757524684948)) (node (lf 11585104751532957843482) (lf 9150539907251877609496) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1876163) (lf 7600923344060025405484) (lf 1876163) (lf 1876163)) (node (lf 3506485) (lf 9002650696090946486284) (lf 3506485) (lf 3506485))) (node (node (lf 8486322024707295297670) (lf 9371657637358869921808) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9371810785588751548590) (lf 837769590141796380) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 1941613) (lf 9371873826633658515502) (lf 1941613) (lf 1941613)) (node (lf 3449251) (lf 792711608333107214) (lf 3449251) (lf 3449251)))) (node (node (node (lf 7379454317793767399556) (lf 774708756708950046) (lf 8707655927592038826022) (lf 7379454317793767399556)) (node (lf 131404458745999) (lf 9298113855443775946768) (lf 131404458745999) (lf 131404458745999)) (node (lf 936862535504150670) (lf 7822230222052832739358) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 8121147495) (lf 9150485886046581620800) (lf 8121147495) (lf 8121147495))) (node (node (lf 114910844559503) (lf 1116999922052169780) (lf 114910844559503) (lf 114910844559503)) (node (lf 11363716797751741530148) (lf 6715425574329711493144) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14564368537) (lf 7822230227550390878248) (lf 14564368537) (lf 14564368537)) (node (lf 115457138711704186634616894) (lf 801737496265637936) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10478164980977407000588) (lf 1135043456478969976) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 16980025517) (lf 954849988058529820) (lf 16980025517) (lf 16980025517)) (node (lf 16443580645) (lf 7822347323339725979692) (lf 16443580645) (lf 16443580645)) (node (lf 3547567) (lf 8781388846397831544844) (lf 3547567) (lf 3547567))) (node (node (lf 57728186064937) (lf 9150359758868735950864) (lf 57728186064937) (lf 57728186064937)) (node (lf 46734412161093) (lf 1144016568389681180) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114718443) (lf 9150449850652492824628) (lf 17114718443) (lf 17114718443)) (node (lf 3539327) (lf 9003056021156922195982) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1597587) (lf 1144021517400522768) (lf 801722106122747924) (lf 1597587)) (node (lf 8633913991695816810658) (lf 7822230214356251344912) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 99135164195684672269221896) (lf 1117005965339246620) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 130857723101360) (lf 9371783759039157452854) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 79174300680324) (lf 1134993975837745182) (lf 8560172052492199690288) (lf 79174300680324)) (node (lf 11879702701) (lf 6420178589958019465240) (lf 11879702701) (lf 11879702701)) (node (lf 1745107) (lf 9371783745845017919518) (lf 1745107) (lf 1745107)) (node (lf 70926620893241) (lf 1135017065582264392) (lf 70926620893241) (lf 70926620893241))) (node (node (lf 810731505810817156) (lf 1135014320964337722) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 855784546461073558) (lf 837753098675372056) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 2056403) (lf 783720898263105580) (lf 2056403) (lf 2056403)) (node (lf 3522841) (lf 9002677715489687502856) (lf 3522841) (lf 3522841))) (node (node (lf 303139) (lf 711647907975233552) (lf 303139) (lf 303139)) (node (lf 34638576082975) (lf 900814488306286620) (lf 34638576082975) (lf 34638576082975)) (node (lf 1908841) (lf 9150404811357684154414) (lf 1908841) (lf 1908841)) (node (lf 3490133) (lf 1044912086343680012) (lf 3490133) (lf 3490133)))) (node (node (node (lf 11208302727) (lf 107212584878104) (lf 6494001601647080685604) (lf 11208302727)) (node (lf 11611234445) (lf 7600896307069098344464) (lf 11611234445) (lf 11611234445)) (node (lf 5302231115) (lf 9371702681051725103134) (lf 5302231115) (lf 5302231115)) (node (lf 66528305913909) (lf 9371900852629469298742) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 113810124972175) (lf 1116987276527599660) (lf 882809989159747646) (lf 113810124972175)) (node (lf 12953460881) (lf 7084306412609045069848) (lf 12953460881) (lf 12953460881)) (node (lf 778329) (lf 1116979577060163614) (lf 778329) (lf 778329)) (node (lf 8523833451) (lf 1135023662652096588) (lf 8523833451) (lf 8523833451))) (node (node (lf 10671546503) (lf 1135014321366990912) (lf 10671546503) (lf 10671546503)) (node (lf 35737953542169) (lf 9150485864056349065240) (lf 35737953542169) (lf 35737953542169)) (node (lf 778319) (lf 7822239236948668891180) (lf 778319) (lf 778319)) (node (lf 3326245) (lf 7674728314962298044424) (lf 3326245) (lf 3326245))) (node (node (lf 8412526037914533249156) (lf 6346391609265000529936) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 140200686117023) (lf 1135002771930857500) (lf 140200686117023) (lf 140200686117023)) (node (lf 7449976939) (lf 9371810776238875213870) (lf 7449976939) (lf 7449976939)) (node (lf 3195235) (lf 9003074034455920082956) (lf 3195235) (lf 3195235)))) (node (node (node (lf 92918464454789) (lf 105564055535644) (lf 9002812838871671652388) (lf 92918464454789)) (node (lf 61026049810471) (lf 9298059812248247402512) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344827939109294114897932) (lf 7379481342685233922078) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104664461493) (lf 1144016568389828666) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1140973577) (lf 1116988376039227438) (lf 1140973577) (lf 1140973577)) (node (lf 8929061901273685835922) (lf 9371720692151699734552) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1630359) (lf 6862963506918730334248) (lf 1630359) (lf 1630359)) (node (lf 14020102025499227553884) (lf 792710505801580556) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1269787) (lf 139651063988300) (lf 1269787) (lf 1269787)) (node (lf 12550758555) (lf 9372062965723380514840) (lf 12550758555) (lf 12550758555)) (node (lf 1892547) (lf 9371810775139363586092) (lf 1892547) (lf 1892547)) (node (lf 3424567) (lf 666609714423037964) (lf 3424567) (lf 3424567))) (node (node (lf 57727112241189) (lf 7822176171160722800656) (lf 57727112241189) (lf 57727112241189)) (node (lf 9371806279240076607646) (lf 927841584031383580) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 13429788191944845590572) (lf 9298276001523035996206) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3375485) (lf 936826793187803150) (lf 3375485) (lf 3375485)))) (node (node (node (lf 10403029131) (lf 878300893987373086) (lf 1044926379994841126) (lf 10403029131)) (node (lf 26941189365801) (lf 9372080975723843518480) (lf 26941189365801) (lf 26941189365801)) (node (lf 1712209) (lf 6863008537417445982238) (lf 1712209) (lf 1712209)) (node (lf 17114800375) (lf 954868679756578880) (lf 17114800375) (lf 17114800375))) (node (node (lf 936845489248239752) (lf 927848737836482614) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12148170901) (lf 810731500911099928) (lf 12148170901) (lf 12148170901)) (node (lf 16711885001) (lf 7379562412976084877352) (lf 16711885001) (lf 16711885001)) (node (lf 140204578824383) (lf 116011631116356) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 105014031999119) (lf 1144052856904466556) (lf 105014031999119) (lf 105014031999119)) (node (lf 138550948823212) (lf 774711497837576220) (lf 138550948823212) (lf 138550948823212)) (node (lf 15906676933) (lf 9150539918246993887276) (lf 15906676933) (lf 15906676933)) (node (lf 3457353) (lf 8707610877302113878028) (lf 3457353) (lf 3457353))) (node (node (lf 128104984289447) (lf 6715398548333900709904) (lf 128104984289447) (lf 128104984289447)) (node (lf 1026937276495052932) (lf 954868679756480540) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 17114718415) (lf 9298059832039456702516) (lf 17114718415) (lf 17114718415)) (node (lf 107212047613968) (lf 6567779561946705330196) (lf 107212047613968) (lf 107212047613968)))))) (node (node (node (node (node (lf 1204357) (lf 878307490117713936) (lf 7231871355800711905300) (lf 1204357)) (node (lf 1044931881915957412) (lf 7600842263873569800208) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 13490512007) (lf 927851479636181020) (lf 13490512007) (lf 13490512007)) (node (lf 16040960209) (lf 7822347327737772490804) (lf 16040960209) (lf 16040960209))) (node (node (lf 13624270987) (lf 878307491057238046) (lf 9002803834970951778346) (lf 13624270987)) (node (lf 35737416622097) (lf 819738698689249304) (lf 35737416622097) (lf 35737416622097)) (node (lf 14027448521) (lf 7822239229252087496734) (lf 14027448521) (lf 14027448521)) (node (lf 17114783975) (lf 9150512907644345892928) (lf 17114783975) (lf 17114783975))) (node (node (lf 7748434236364146507923) (lf 1135014320695902262) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16443154581) (lf 9371756720948718764056) (lf 16443154581) (lf 16443154581)) (node (lf 1007709) (lf 9150485872852442087464) (lf 1007709) (lf 1007709)) (node (lf 1148555360443678910) (lf 6493884492663606050824) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 855771350710796430) (lf 6641512492847125954576) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 35738356244511) (lf 92364077334556) (lf 35738356244511) (lf 35738356244511)) (node (lf 7449944167) (lf 9372080991117006307372) (lf 7449944167) (lf 7449944167)) (node (lf 3490125) (lf 8560054939110678544396) (lf 3490125) (lf 3490125)))) (node (node (node (lf 9463472261) (lf 878288798956634136) (lf 81372450848788) (lf 9463472261)) (node (lf 26941055131661) (lf 7084369458605781860368) (lf 26941055131661) (lf 26941055131661)) (node (lf 128107132035269) (lf 1144030862041055260) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577880243) (lf 9150449851752004452406) (lf 16577880243) (lf 16577880243))) (node (node (lf 1171471) (lf 1144003926154002462) (lf 1098975074692530224) (lf 1171471)) (node (lf 12953460911) (lf 7379409281792660979736) (lf 12953460911) (lf 12953460911)) (node (lf 64327135043605) (lf 9150449838557864919070) (lf 64327135043605) (lf 64327135043605)) (node (lf 113643749955258445145505848) (lf 9150539933640156676168) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 954862087250813060) (lf 105564055633984) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 9076653868811560468630) (lf 9371783742546483036184) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1126020867216195738) (lf 9371729710346070769708) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 3490077) (lf 8560027915313891016712) (lf 3490077) (lf 3490077))) (node (node (lf 1400995) (lf 819734300642738192) (lf 1400995) (lf 1400995)) (node (lf 69823216672799) (lf 1135001672419213340) (lf 69823216672799) (lf 69823216672799)) (node (lf 15638257833) (lf 837765193303277614) (lf 15638257833) (lf 15638257833)) (node (lf 3473751) (lf 8707718963693170966540) (lf 3473751) (lf 3473751)))) (node (node (node (lf 13356032135) (lf 1116999920173121560) (lf 6494019616045590200356) (lf 13356032135)) (node (lf 15906218125) (lf 7379562399781945344016) (lf 15906218125) (lf 15906218125)) (node (lf 42336231399437) (lf 7084324430306089467934) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905641320661) (lf 7822284280641524072506) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 113810124955783) (lf 837765199141748782) (lf 113810124955783) (lf 113810124955783)) (node (lf 92487031319405306755432466) (lf 6420241640352802766872) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 679959) (lf 9298086841542593069086) (lf 679959) (lf 679959)) (node (lf 16980598971) (lf 9150539936938691559502) (lf 16980598971) (lf 16980598971))) (node (node (lf 1677910025) (lf 1117002671837872200) (lf 1677910025) (lf 1677910025)) (node (lf 66524816023593) (lf 1116976278525280280) (lf 66524816023593) (lf 66524816023593)) (node (lf 1802456) (lf 7379535393577343860780) (lf 1802456) (lf 1802456)) (node (lf 3522861) (lf 6493893502061884063756) (lf 3522861) (lf 3522861))) (node (node (lf 100617059377319) (lf 7084261372214724771856) (lf 100617059377319) (lf 100617059377319)) (node (lf 140200551866543) (lf 900818886352863260) (lf 140200551866543) (lf 140200551866543)) (node (lf 15906726059) (lf 954858784151928878) (lf 15906726059) (lf 15906726059)) (node (lf 3482023) (lf 8707601871202370748430) (lf 3482023) (lf 3482023)))) (node (node (node (lf 110512261177481) (lf 113262784528412) (lf 90168543871012) (lf 110512261177481)) (node (lf 105015240155279) (lf 1134986279256686608) (lf 105015240155279) (lf 105015240155279)) (node (lf 100949364644900102929465358) (lf 9371729702649489375262) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9298276040563618382004) (lf 9298113878533520130106) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 3288473609) (lf 1144021519413788718) (lf 3288473609) (lf 3288473609)) (node (lf 29140480991253) (lf 7379481339386699038744) (lf 29140480991253) (lf 29140480991253)) (node (lf 8120901717) (lf 7822194198753371848744) (lf 8120901717) (lf 8120901717)) (node (lf 16980484317) (lf 76974404657164) (lf 16980484317) (lf 16980484317))) (node (node (lf 10671579275) (lf 1135020368882270286) (lf 10671579275) (lf 10671579275)) (node (lf 16980123835) (lf 810734797835190300) (lf 16980123835) (lf 16980123835)) (node (lf 1990851) (lf 9298059827641410191404) (lf 1990851) (lf 1990851)) (node (lf 3440955) (lf 9002677717688710758412) (lf 3440955) (lf 3440955))) (node (node (lf 31339370061861) (lf 6715389541134645952528) (lf 31339370061861) (lf 31339370061861)) (node (lf 11806492703664705568816) (lf 864793387331960860) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 15906676909) (lf 9150404814656219037748) (lf 15906676909) (lf 15906676909)) (node (lf 3539325) (lf 8560145012202737745934) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1204359) (lf 927848735286345744) (lf 8707628896098669903892) (lf 1204359)) (node (lf 1400875) (lf 9371729694952907980816) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 1144024264971190300) (lf 1646665) (lf 1646665)) (node (lf 16040730801) (lf 9371900851529957670964) (lf 16040730801) (lf 16040730801))) (node (node (lf 1155085) (lf 107212987531294) (lf 1062942977796014122) (lf 1155085)) (node (lf 35737416572945) (lf 83567984214040) (lf 35737416572945) (lf 35737416572945)) (node (lf 14027448465) (lf 7084387480700872769566) (lf 14027448465) (lf 14027448465)) (node (lf 2039929) (lf 9298113881832055013440) (lf 2039929) (lf 2039929))) (node (node (lf 46732801155093) (lf 878307492936286266) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339772796967) (lf 7600878297068635340824) (lf 31339772796967) (lf 31339772796967)) (node (lf 614427) (lf 9150512894450206359592) (lf 614427) (lf 614427)) (node (lf 70926889590849) (lf 630578723212591112) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 2080579601) (lf 7379382255796850196496) (lf 2080579601) (lf 2080579601)) (node (lf 69823350956087) (lf 1134999473395925020) (lf 69823350956087) (lf 69823350956087)) (node (lf 16577798375) (lf 7822230230848925761582) (lf 16577798375) (lf 16577798375)) (node (lf 3440975) (lf 7231916387398939181068) (lf 3440975) (lf 3440975)))) (node (node (node (lf 10000375941) (lf 878301993096364056) (lf 7674728321559367811092) (lf 10000375941)) (node (lf 59926403964941) (lf 7822239221555506102288) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107132035209) (lf 6346436652957855711262) (lf 128107132035209) (lf 128107132035209)) (node (lf 66528306159701) (lf 954863182198439990) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 43433863667727) (lf 878296496611885096) (lf 7674728338052042227762) (lf 43433863667727)) (node (lf 11879686313) (lf 9150296712871999160344) (lf 11879686313) (lf 11879686313)) (node (lf 102762974708232082422267924) (lf 7600959365160463040542) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 136905708437720) (lf 9372062992111659581512) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 3691241495) (lf 954868679756480547) (lf 3691241495) (lf 3691241495)) (node (lf 66524279136309) (lf 7822284261949826400280) (lf 66524279136309) (lf 66524279136309)) (node (lf 6241820701) (lf 7822230229749414133804) (lf 6241820701) (lf 6241820701)) (node (lf 3440927) (lf 8560036922513145774088) (lf 3440927) (lf 3440927))) (node (node (lf 88255274414894044227608610) (lf 79169937702928) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 106115691405471) (lf 837765192095219740) (lf 106115691405471) (lf 106115691405471)) (node (lf 136904835899593) (lf 9297996778346138517550) (lf 136904835899593) (lf 136904835899593)) (node (lf 3391835) (lf 882782501369053196) (lf 3391835) (lf 3391835)))) (node (node (node (lf 40134926016521) (lf 107212987154460) (lf 7010555471708161441828) (lf 40134926016521)) (node (lf 34637904994347) (lf 9150449830861283524624) (lf 34637904994347) (lf 34637904994347)) (node (lf 59928820162573) (lf 7822194193255813709854) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104933028069) (lf 7822320309438543102010) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 7600842263877932630150) (lf 900827139535339566) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 102816485367955) (lf 7084324427007554584600) (lf 102816485367955) (lf 102816485367955)) (node (lf 103367511432038938879508502) (lf 9371900839435329765406) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16846315707) (lf 9372062995410194464846) (lf 16846315707) (lf 16846315707))) (node (node (lf 84628054252196339615170568) (lf 116559171977292) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 11584834533905444192282) (lf 9150512885654113337368) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1892581) (lf 9371783753541599313964) (lf 1892581) (lf 1892581)) (node (lf 3375413) (lf 7674485122781442850828) (lf 3375413) (lf 3375413))) (node (node (lf 8486322024707362447522) (lf 7822131135164449013776) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 140200551833759) (lf 1116991671687872540) (lf 140200551833759) (lf 140200551833759)) (node (lf 16846250155) (lf 7822347324439237607470) (lf 16846250155) (lf 16846250155)) (node (lf 3375481) (lf 792711603501269006) (lf 3375481) (lf 3375481)))) (node (node (node (lf 7379454313395251101828) (lf 138551552344092) (lf 792724797640802342) (lf 7379454313395251101828)) (node (lf 131403384971407) (lf 9298086833846011674640) (lf 131403384971407) (lf 131403384971407)) (node (lf 131405532717199) (lf 7379508364282998194206) (lf 131405532717199) (lf 131405532717199)) (node (lf 2023543) (lf 9372080998813587701818) (lf 2023543) (lf 2023543))) (node (node (lf 114908697059469) (lf 927848737702264884) (lf 114908697059469) (lf 114908697059469)) (node (lf 64325255864357) (lf 9150368770466037219352) (lf 64325255864357) (lf 64325255864357)) (node (lf 8120901657) (lf 6862972514117985091624) (lf 8120901657) (lf 8120901657)) (node (lf 70927023792239) (lf 1098959680724262932) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 837756402512576650) (lf 1135023667417153620) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12953493677) (lf 900806791724777500) (lf 12953493677) (lf 12953493677)) (node (lf 7047258149) (lf 1116987273641558060) (lf 7047258149) (lf 7047258149)) (node (lf 3375425) (lf 6493992581253686394892) (lf 3375425) (lf 3375425))) (node (node (lf 57728185999397) (lf 774698305845559312) (lf 57728185999397) (lf 57728185999397)) (node (lf 1630403) (lf 954865381221548060) (lf 1630403) (lf 1630403)) (node (lf 69826438324303) (lf 9371783757939645825076) (lf 69826438324303) (lf 69826438324303)) (node (lf 3441023) (lf 9002893891570336563214) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1335435) (lf 1116999919636250640) (lf 792714906867990548) (lf 1335435)) (node (lf 102816082665643) (lf 7379508356586416799760) (lf 102816082665643) (lf 102816082665643)) (node (lf 57729796874309) (lf 138546787221532) (lf 57729796874309) (lf 57729796874309)) (node (lf 130857723298000) (lf 7084387493895012302902) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 42334217805837) (lf 954870333990141982) (lf 1062946276330897456) (lf 42334217805837)) (node (lf 97318524526761) (lf 1134990677302804504) (lf 97318524526761) (lf 97318524526761)) (node (lf 1712273) (lf 7822257243650597011486) (lf 1712273) (lf 1712273)) (node (lf 70926621122617) (lf 9372081002112122585152) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 117108257235077) (lf 954870335869190202) (lf 117108257235077) (lf 117108257235077)) (node (lf 93696104730989123407757334) (lf 9371765728147973521432) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810635) (lf 6862972516317008347180) (lf 1810635) (lf 1810635)) (node (lf 3440913) (lf 666607515399782408) (lf 3440913) (lf 3440913))) (node (node (lf 4362313753) (lf 9150269686876188377104) (lf 4362313753) (lf 4362313753)) (node (lf 34638576148527) (lf 819749693805658140) (lf 34638576148527) (lf 34638576148527)) (node (lf 16040911015) (lf 7084369475098456277038) (lf 16040911015) (lf 16040911015)) (node (lf 3391829) (lf 792710508821479436) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13221798021) (lf 900809545872900120) (lf 9003056024455457079316) (lf 13221798021)) (node (lf 59926403915789) (lf 7084387473004291375120) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560262142083443769480) (lf 7822176178857304195102) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 68727597867093) (lf 7822347328837284118582) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 96216999387271) (lf 1134999476013858856) (lf 114357799878712) (lf 96216999387271)) (node (lf 106114751733905) (lf 6420223625954293252120) (lf 106114751733905) (lf 106114751733905)) (node (lf 9003002018649834406036) (lf 9371846796239801221150) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056315) (lf 1135020364117164108) (lf 2056315) (lf 2056315))) (node (node (lf 12282175639) (lf 1116998271643877440) (lf 12282175639) (lf 12282175639)) (node (lf 31339772715033) (lf 900803493458673688) (lf 31339772715033) (lf 31339772715033)) (node (lf 1810645) (lf 7379517379178834346028) (lf 1810645) (lf 1810645)) (node (lf 3178789) (lf 1062924286098341896) (lf 3178789) (lf 3178789))) (node (node (lf 6641602578041397330052) (lf 1134986279256293392) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 140200686117047) (lf 927837185984806940) (lf 140200686117047) (lf 140200686117047)) (node (lf 136904835670185) (lf 7822284274044454305838) (lf 136904835670185) (lf 136904835670185)) (node (lf 3539291) (lf 9003056020057410568204) (lf 3539291) (lf 3539291)))) (node (node (node (lf 92919001325703) (lf 100066497314844) (lf 792723702961012772) (lf 92919001325703)) (node (lf 61026184060967) (lf 7600959357463881646096) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344827885064449117683724) (lf 6715398556030482104350) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 136905641205941) (lf 954865381221695546) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1187857) (lf 927848737299611694) (lf 1187857) (lf 1187857)) (node (lf 8929061901273753084066) (lf 7822194189957278826520) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1777815) (lf 6420241649148895789096) (lf 1777815) (lf 1777815)) (node (lf 114852675792889672658419804) (lf 9372081032898448162936) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 972861642219094152) (lf 138549404860492) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 11585104749883086422042) (lf 9298113859841822457880) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1876131) (lf 7822284272944942678060) (lf 1876131) (lf 1876131)) (node (lf 3522869) (lf 639588121490604044) (lf 3522869) (lf 3522869))) (node (node (lf 26940786663461) (lf 6346436645261274316816) (lf 26940786663461) (lf 26940786663461)) (node (lf 9371810785588751548574) (lf 864791188308672540) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 68726792478797) (lf 9150539919346505515054) (lf 68726792478797) (lf 68726792478797)) (node (lf 3539321) (lf 8781451897892126474254) (lf 3539321) (lf 3539321)))) (node (node (node (lf 2885787659) (lf 878296495940796446) (lf 792724802472640550) (lf 2885787659)) (node (lf 8781505959783715651750) (lf 9371900831738748370960) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1071971074416656526) (lf 9150395795362336374814) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 8121147447) (lf 9298059838636526469184) (lf 8121147447) (lf 8121147447))) (node (node (lf 792713258540826760) (lf 837769597188259894) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 11363716797751741530132) (lf 6862999526919656341528) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1777865) (lf 9150395800859894513704) (lf 1777865) (lf 1777865)) (node (lf 115457138711704186097745982) (lf 97862105366578) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1302559) (lf 1135043458626453624) (lf 1302559) (lf 1302559)) (node (lf 105565599989932) (lf 1116979577059786780) (lf 105565599989932) (lf 105565599989932)) (node (lf 15638241477) (lf 9150512896649229615148) (lf 15638241477) (lf 15638241477)) (node (lf 3375433) (lf 738667313292935180) (lf 3375433) (lf 3375433))) (node (node (lf 57727649128457) (lf 9297933711458680799248) (lf 57727649128457) (lf 57727649128457)) (node (lf 1026937276696404162) (lf 900825483422728220) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16040943823) (lf 9298023803242437673012) (lf 16040943823) (lf 16040943823)) (node (lf 3244417) (lf 1098956382994857998) (lf 3244417) (lf 3244417))))) (node (node (node (node (lf 7158066364012550996100) (lf 83565232750616) (lf 855765297222058004) (lf 7158066364012550996100)) (node (lf 8633859947400709554314) (lf 9150395787665754980368) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99135754527527676485877768) (lf 1135020364117164060) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 130857454665904) (lf 7379562420672666271798) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 774698310208405636) (lf 1134996726899245086) (lf 9002947953457562779696) (lf 774698310208405636)) (node (lf 106114751783081) (lf 6641539518842936737816) (lf 106114751783081) (lf 106114751783081)) (node (lf 1728707) (lf 7379562407478526738462) (lf 1728707) (lf 1728707)) (node (lf 113643749955258445950943320) (lf 1144024264971223112) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 954846693886673028) (lf 1144016570873266234) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1107989974220161190) (lf 7600896311467144855576) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1728667) (lf 7600842279266732589100) (lf 1728667) (lf 1728667)) (node (lf 3375389) (lf 666607520231620616) (lf 3375389) (lf 3375389))) (node (node (lf 319523) (lf 756683904920027152) (lf 319523) (lf 319523)) (node (lf 69823216705583) (lf 94563100622876) (lf 69823216705583) (lf 69823216705583)) (node (lf 66527500509225) (lf 9297978763947629002798) (lf 66527500509225) (lf 66527500509225)) (node (lf 3539285) (lf 1062926485121597452) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13355786375) (lf 927831143637172248) (lf 747687701855387684) (lf 13355786375)) (node (lf 15906218155) (lf 7822257235954015617040) (lf 15906218155) (lf 15906218155)) (node (lf 15772278987) (lf 6420241643651337650206) (lf 15772278987) (lf 15772278987)) (node (lf 68727329300565) (lf 9298276005921082507318) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 113811198713999) (lf 1116999921515298860) (lf 9002947964452679057476) (lf 113811198713999)) (node (lf 1466419) (lf 7822176175558769311768) (lf 1466419) (lf 1466419)) (node (lf 974937) (lf 1134993975838081054) (lf 974937) (lf 974937)) (node (lf 8523833403) (lf 1144030862041055308) (lf 8523833403) (lf 8523833403))) (node (node (lf 12282224791) (lf 1144019869408149568) (lf 12282224791) (lf 12282224791)) (node (lf 66524816023605) (lf 9298059816646293913624) (lf 66524816023605) (lf 66524816023605)) (node (lf 1040479) (lf 9150404810258172526636) (lf 1040479) (lf 1040479)) (node (lf 3326247) (lf 8560172030501967134728) (lf 3326247) (lf 3326247))) (node (node (lf 8412526040113556504708) (lf 6420178585559972954128) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 105015911309487) (lf 1144009971319816220) (lf 105015911309487) (lf 105015911309487)) (node (lf 7315742763) (lf 7822320302841473335342) (lf 7315742763) (lf 7315742763)) (node (lf 3342691) (lf 1062926486464200716) (lf 3342691) (lf 3342691)))) (node (node (node (lf 92919001325701) (lf 107215269134364) (lf 801730902215770148) (lf 92919001325701)) (node (lf 61026049810447) (lf 9371846788543219826704) (lf 61026049810447) (lf 61026049810447)) (node (lf 61028197556295) (lf 783713201681711134) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104664330421) (lf 7822347331036307374138) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 26939175854089) (lf 1116999921649516590) (lf 26939175854089) (lf 26939175854089)) (node (lf 1482805) (lf 6641611576436974796824) (lf 1482805) (lf 1482805)) (node (lf 2023575) (lf 7084324435803647606824) (lf 2023575) (lf 2023575)) (node (lf 14020088513050675347548) (lf 1062926485121818636) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 2080612379) (lf 954876383787122766) (lf 2080612379) (lf 2080612379)) (node (lf 16845856939) (lf 9372080980121890029592) (lf 16845856939) (lf 16845856939)) (node (lf 1892515) (lf 900814488574951468) (lf 1892515) (lf 1892515)) (node (lf 3506487) (lf 7010429357724455305228) (lf 3506487) (lf 3506487))) (node (node (lf 31339370061863) (lf 9150341744470226436112) (lf 31339370061863) (lf 31339370061863)) (node (lf 1581121) (lf 954863182198259740) (lf 1581121) (lf 1581121)) (node (lf 13429720636300764741676) (lf 9372062977818008420398) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3391869) (lf 1044913185855307790) (lf 3391869) (lf 3391869)))) (node (node (node (lf 11476770955) (lf 819744752982736926) (lf 1098969577134391334) (lf 11476770955)) (node (lf 35737416622125) (lf 711652306021744664) (lf 35737416622125) (lf 35737416622125)) (node (lf 44535523156041) (lf 7084369466302363254814) (lf 44535523156041) (lf 44535523156041)) (node (lf 16712130791) (lf 1116998268757835840) (lf 16712130791) (lf 16712130791))) (node (node (lf 3422740499) (lf 954870335600754742) (lf 3422740499) (lf 3422740499)) (node (lf 16443154611) (lf 7600869289869380583448) (lf 16443154611) (lf 16443154611)) (node (lf 14564270233) (lf 864783492532666408) (lf 14564270233) (lf 14564270233)) (node (lf 140204511772910) (lf 114357799903312) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 87421510402190) (lf 684626310076760080) (lf 87421510402190) (lf 87421510402190)) (node (lf 138551351476396) (lf 783718697226534940) (lf 138551351476396) (lf 138551351476396)) (node (lf 15906676901) (lf 9298113870836938735660) (lf 15906676901) (lf 15906676901)) (node (lf 3375437) (lf 8781397853597086302220) (lf 3375437) (lf 3375437))) (node (node (lf 128104447402121) (lf 6862972500923845558288) (lf 128104447402121) (lf 128104447402121)) (node (lf 1630279) (lf 1116998268757737500) (lf 1630279) (lf 1630279)) (node (lf 17114718383) (lf 954862082686812212) (lf 17114718383) (lf 17114718383)) (node (lf 878288798419763216) (lf 738671706507608084) (lf 878288798419763216) (lf 878288798419763216)))))))
set_option maxRecDepth 524288 in
private def p35979 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b6a66bcb7d19b6335c27184d709aa0b1c66f919319ba13dc27d84f119c22ad46738195093204344eb91a3230e33b28d1cce319d20cec09686770a7e1afc1cd91a30dea1fa43f787eb0faa1f3c38c87a50d4e053c20a84cea347338c674870919d645fe29c8311892e1522163c19709f62ad207fc311062e03fc1634cd796fa336c8d38cd719da0ef42a385190a361c0466cc4df0301335e6718ce90cee14fc8958ceb0d7214d43848cd713ae065455a8133232633741cd86f50fd21fb43f587e10fba1d9436d91a90c5618dc8d18cd899af338c674912b19d61c2429a86b90a7e19dc66b8cdd07361bd43f487eb0fba1b6c31b8ce719cb125c87c4cd799c633a48958ceb0e121ae429f867702d2464c1d7813303062ad405380bb017a335c67283a50be61bd43f487f10fd61f1c3e787910a0645fc31b853719cd46a616090d6a34f2df466f8199232e275a8d2c3c921a5468e673849d0a6e12de08c84b6a2ff1514877847d22fe338223cc48f08f1468634086aea33f16a42b586c58bc21b143744ce399c62ad45be819513ae467627c9196a33715e40dc5121a2421fa28ccc3b5233200ec0c25199876a45bc88c8165003d338e6718c2f0a0245845be5197892e152a671cce30a021abc26f815502b200a467186af09be1ab42a3854b0b62146c24b817f007601ba8cac4df23270ebc86950af87ea42ba87ec49d21f9464600f918f82ce05fa39ac7750e6946361e090d2a31713e42a381330a96146c0bf80f302b11d763ea875ca25344a43f451898bfa11ca8c3c3bd0e0214940c051858d961b242b55183802a028a8c0c4a10d9218a2259c49d096d0b5624e84b28207040c16a517f880211a28bec3d100eb17fc382407380e6000c03a51318b5244c28bdc51308ca1ebc3f0878c8c9f192432b856a8c8b19f4322864f0d8245da8bcc6bb0db545de37f91758bea17e42b551738a0205528b8c32d062545be1da916d827e06028b5c501225d45a60b380b102fd1d863ba8760a2cf13f42d886b2a2cb44fc3cb51638b8e087a8b0c54b0316125c4eb515f8fd61fa28aec681027e456e1648320a2b314fc33c838f0de9455e29f8679074e1bd2671cce319ce455627985370a8d454e33c838f228544e63f087dea26b1f8c8a284ac8f331e6436d87d50fc5338e3158b7d226a33b489c84f919c630bc89b85470a96146c8a98ab5092e06544eb5153826605540c08307075e0df2671cb7d22a613e4297849902be338c25684e519c2152c249818b13ad338e29f87950f3a1e643f587b90faa1eb43f2872302ea44dc67586b919c6144c22486dea2a713e429784990212043455a815502a2152c26f804908fa338c359859d085e338427283f509524546210914f8f2e45363f08778a2970b041a951498a0244ca8a2c7d50f3144e666f913519da2df48a28cdb071e44e28a2cb7d19be06346179145228f0f0409f90d2a28b0dec3298376a27314bc31586792272450e29f86b90e16449437a91418fbe44fe3f087eca27b1e5c3f0871aa26b2df433e91350d9a44ec66f870107920634617513b8d9a19f41d88700a26b44d489ccceb226f13e4895513596fa19f4369837b06fa192432b9135156a062461783bd09f21c0428c8546a26b19f445688af0a0244c4359513382660552898c67d0b4615ac36585f50dfd44be09b8154a25b1914327856a8e671ee439947218fc21c82895c5390a8d44a63f5876ea24f04dc3448320a24b1c2c891c6b90db544863f5871ea23f04cc869511d8cfa446e32c84f30d5d44660b381808b33166c2cc84e0a22f1b3488ac6890e011ad60d2859b0d6904162b08565020a0b6a889c5650ab200f40e84d19842e0dfa11ec1a700fe08f411046e3848e1b8a39ccd190e710296372857b0bd502860508005014944462808156a21f137c0ab430183520c020fec2650b2207f4881510d83162a2a885cb8d032a277a180c10306021f32884c07904b60852371c02f01461b8c1bf5107880e007a882c5e30ad51ad602381d28d5b1ab426a86b48e3b05b40b5801e8dcf1fac3e746e38dce1b8c86347158e2a1c721fec3ed07f9440e02081d09a331f6c3a447bf801e0492389c54d0e261efa2cac3ef008611c42ca840c8e871f6c3a142a39a320a8c1538cde9a33346415c8cd6a2030fb401b858507f543fe1f680370b0a0ff23a0c7d90e8143f629b84b68f871f0c2ef47cd8c4a0b6a3e2c7c50e771f3439d50fb8ba2022c11050f98a6e13c42a2472b8fd61caa87bc58107ed034e2be86e881a3034400680d2a1eb0d1c19a8349157543ce50f8a730c8229e2878c7d30faa1dc23bec7c70ef943be27b84930a8943b624e84f109c11b4627c85468d9f1b44367856a8873059c00f4405880a101c0ea44358872134c21a50eb849602a487445c98b96172429350e9953a02b455550e789fe0562872c7e10f2d438e3cc87d50e45438621e8454a1bf1b3438150dd8a6e14e466650db8a02056286cc7330f721fca86bc16106a5056e2e8852682a3056c26b8150a1ab0d74044822084e709cc0ea50d382d20602868c3290706433e1608312a19b04b4087814ea1970b0417b50c991ea23cc2b5450389de0cec351433d893212f428184ac86670cf41998e27065a37d219ecb3116260ca45814333867a0ccc6f350c780fa020429342d982060b620d8c19d0361) (ReplayFast.packedGroup 6 0x852257c499095d06be0ce81ae88cb14f423244ad893212b2254c499095112c624c84b08deb14fc37a417b8a8205ea37bc53f0ded1bce29f86f28df714fc37d446b8a7a11aa234c53d08d1118e29e846288cf14f423347478eea1d1a3b6c7750ed91d5e3ba87568f5f1ee43d747a98f721ea2393c7b90e4d1ed63ed87b48f0b1f1c3c247a58faa1e923dbc7d50fa51d4e3ea87528f4f1f843d347818fc21e023a8c7e10ea1188e3f586228f5b1fac3d647638fd61d8a2a6c7d90a99188e3e486228a9b1eec2a647b58f7a1532289c7b70a251ece3d985128f631ec428947af8f6a144a3d6c7ad0a251e9e3d78512899f1e9c26747ab8f56133a3d2c7a5099d1ea63d484ce8f471e8c26751fb8266060237cc53f0df1140e33b8502a39714048fd510389fe480a081c1a9020543560d291028f9b06a43e64405834a10120dfc1a3037d06f60d181bc87ef0fb41fb4629894218a2251c1a721a9041e25181068373068c0dc41bb834606ea0dbc1a3036d074e0d281d283ab06940ea421b834e086a0e8c1a503a1073e0d281ce839b06940e644b5893a12d225cc49d097111061f8844087f30fb41fc43fb87da0fea206c3ef081908760d3821c8443069c110421f834e087a16dc1a905b50b760d482dc85af06a416b42d983520b6286dc13721b533b61db8ceca3031a0c8c041fd834a07f287dc1a721f5467e35786ad239619ec8cf5227817605a41e28182a44b46c43515223879e30ba910c6c123cd17862f091aca43f137c0aa521da36a1cb238dc71b22aa484289ac6412269484638d92192421486e28b8544a43313f48e8521780ca04cc87352118e3613e490852158fca1e1e3dc8786a26b126429a9134a4271e743f25211858e35448f98d5b1aae14d4272854b08fa125c2458d5313d635541fa804f0126453620090e1083a45343c051f1826e055a89ac6db022244d23efc67d0d5e1acc32491308f2f453c20d471ba3e6356c1638d590fbe2b3c3cb871b09e2355a38dc71b09ee354238dc34b00a2167c38d4797a3a247cc6ad82c71ab21f7c567834b1aa201442cf871b1aae14dc2a1849723e11c6e277810d117235143cb84cd0fc21c6c0a751d18922152a6a2c4ef0c6e22e466fcab50d4922e6277853519bd1f7e27d8d5923e6356c29a82c70a8e14dc6ab8d5309321f7c6a281610d76152c24b848b092227ac6aa8d510a7a10f48e885130eee1fac3d647df8fbe152c24b89eb0316472462347df9ab2357433991f31ab61c243ef8acf058e0d2c8e088b91aad483e18f86da9173065487c849713d51f7e6ac8d5d0ce647cc6ad87090d720b1c45c84e309ea13fc6ab8d510c6e167c3ef869e917347cc6ad8d5911723572906c6730e121ae429a863923861b6a87bc7d10d3d22e638488b899bb19cc38486b909ce18dc35187df8fa21f843ef8cdc917322e42a3854b0a6e125c2488d571aa602844f58d510c6e0fd40498faf21ee3f02675c11919d543c687883e6a337068c8cd520b8ee60f9a894d12907cd1e2e275859f0d4d1b9e373878a8ef71f543bd52058bca48128f9d1f32413482489547298eea1ca2904c4fb22fe481e0cc8197130548162f0856aa40704cc0328152a40314e48d551ff8bda167430f51fd8d820f448e747e98d4e1f3c3f5853f0fd21bd289fc6bf0a7e0e6c33c86f48ecb44fc3b251fb8d021aca8fcc6bf073646a28fbc6530d5947d609982a9017610e607d817f00a6016c0b28438a3e7476429c831123e32b3c8f7c19513d547b62fe86ff0e06136c34483d3017e11e28f5c33923d319dc35351e7879e44528f2c5fd017a1bfc26d8478a3c7476c3bb44ab893212aa8f0c401083d449e33e86ae87870f0c89351df80ca125407d51dd89fe019407e80fb00f6028c018802f086613740a9479d8f721e72021c043019d476e3f5878aa2c7069c8b151c5874a47128ecc53923af13ec2a351d58d56460489851d38932139c088863d0a5e12b28e8c59f09d6013c2008483083d473e2ff8702a39b135c26f86aea39719fc2d186aaa24f0b2489351c98792447a8e3c13302fe05640aa80b10226275a8e2c1c3062d12de24e84b6a3871a8c18fc31f0fbd470627785350932043431b84ad237f2ad43514cdf8932043466f41cb826e0c7419084d513ae072c0ab8115003d445e1d59116863f1f843e8431d863a137c18f51918e4e1ee43f2518d8d7645b631c86da99db1a247844ceb826e33a627a815499cf126466fc6370959335e1e19116985f146c8b64b7d80ca439a55ad0e50fa1275e02d8053003d22be31e86a2858f2df41638c2e915b13ec8cb42c796fa335c45688af058e337c55a819513ae335c671d16f0a360c4266fc13f231a13ec895815902aa0df408a9198858f2df466b813f231a22b44578cdf06ee0b1c0cc819713ae2ad4671854502b20554029805b01e6044c8c84ce399ae04fc6718ce90a3614a429b853922de06046738ceb19be0e041e7863719da46f63399142a3770c4c8dcc353236f1d6c8dac7e10ec946ce24c83f50951455e35c91568eb31fac3ac51b1a2be1f3a8d7c4010f431fac3d084cea35b1a0c343856aa357124427b85428ee71dd43b951a78fe21e463e387909e131b043804ce1812601347844cd796fa335c617cce1185d468e31c86a2a2c319dc19790ce99c3062455a84fb22c1337629a8cdb8c6e)) (q (ReplayFast.packedGroup 6 0x12342a45329825e10041d19308a64f139c2758b3aa64b062c4c7532383162642990c6770ce62f9298fc3b90176061298ed3170a8e4c6e26a84d7230d4c6627b8493086d4c5e28d8519077a33641de8700a62b14fc29e8a70a62717b437f5311832a28826a2c6771a894c3e27b84930a9517de29e84010bed4c363be84ce99bf139c66f84aca3a313dc8e85161825e4582985c76d0f553bd60708ef4a61302bc95fd2bf02f540ae320902aa56714ac1fa92b2a2c30e648b053078f5e1f92982c67725cd1d56256875505ed4b662ed86dca1971d5486544358b6a125421a50898cee19cc721508789ae151a841c63925b1355684390890d2a420a3b0c0330e33160c0df46a58d4a0ea41cf8c7c8d4b315c1d08d94882b10541cd83a718b110561d18397074a327219ec499067a1e543cf90e50f421c543e8814f082a1a92257c0bf01f510663b087aa88271be48d886a6867b126419e84af0826053c38c87150f421f5c6aa4413882610643d087cf0d4910b629584ac884710b421184e0a60719cc33b8a34a603429c0708ff6a5ff18f42959274a5fb0fd425552fba426448a97cc52d0a623aea97bc63d1441489635c92250de94bd633986771c794bce3398677162d4bc6274926d0bb64bbe8a287e30dbd4bb61fa92b0a5d7122c2a452e98ec21fd2973c4e70c6e14b493a47558f3a1d52972cb3f07ea2d22971c63d0c722d5a970c50325bf46c489f52dd9bce18dc6f452db8fba457c89f52d9a386463296bcb270e122c8a8dbc12d0e930b041cd867923f246dc18947438e861d22244c403091210da908d21108614b5635c83a1238a450437a52d3874602a47f551678d02459a968c7270ed5049e1a290248243049c0038120a59f111c25552cd8676310a965c6370d454b2627e85b108614b1e2c881d485a70b4c164866a9f731a647dc52c589f24682923c4e5248d4b0e89c86daa5831ae489a52bfa4be11a293bc6bf073e1bd2908c02d07f9426e1f885269ab718e493b4d598762355e2ff90de9aab10443524d538c8245e22c6c681224e0edc35987010e0a195c2c691849aa3137c0c34b9b838e081a0e4c1c9040916de2db86b293d70edc8c2870083d307a484d4081810213ec2a3912b0a9614dc6ad847d1736355c9088d53092e124424589eb1aa2355404984e507ea4ac43158637018a356295ec4b305aa1ba408b857d07f5059e00f80c382ce030c0bf52bb814e05fa95cc7eb02a14ade27d8154a56b02ac38d52b38952491422e52b18a56438492284a8a55f44e43d152ad8f5a1dfa955c6bb0f594aa60979157254f19e4952c7a50fdd4a8e2c083f6a54316d42488436a53f0d4c94ec76d0fcd4a6e0498fc0a5330cbc3515297880611ca94ac13702b1143628684588bc317942f05293887a1eb2887c4d5221d4a4601883f8a51f140490f928ca24b1004892528d8a024a2e2d986b2818b16cc35640c18182031400f4215808208528f5c59f23d54a2626f86b28f8715343e152878cfa1aca942c06302a14a0e36092818cfa1bfa93fc06302b149f633c9236a4f7137c0ac5279826605628f7c03d040d2b3e1e7818081032e6c567808123dd49de1a286a2a2a30fd42959151095549d68df84aca4e7052c3515271825a0cb40a7526f8a7e04b433c87a90fe61bca929d2530fe1118e23191a70de5166e206859b0645027e03d809ea4db14b4087864109590a8e151926b8baa1862934c689079e1c1a933c3c924c54996036800f0239498e3668700a4c31fbc09687a4a4bf1e44398525d899a1a8a92dc4db0d6518a634282cd0c5117de267877d083d10fe2b5843f0bee11ca92cc50f08b5495e3f691392389495627783452419494e3c88466a4a31ae433986f2a46b439425451e9802a04728a7c2ff063910862108c47a29e12a23e0c13b24691726013809f001a01b2237c5c908de11023dac33b23d11c6e20084648b4316843da87c08ccf00b41fc40819aa6199c23e871b159e0aec5cd92511aa211fc6aa8189188e02f407d80f900ba028c8b4808109ba11d2928c2bb00ce16d407e80fb086a00c4927c07b0145493627c8542a4971ae436b4667892e199a924d1a708c5491e1fa84ab08a649163c2879a9e6f052479b524388d2469c37b47978a560fd43cb84aaa4831ebc3f9523f89e244aa91ec10102fd48ee09c801ea47319cc91bc6b90de934d60bf816907a9199e56786670e72356419d8d3517360624623914722fe0dea91ac2cb020d48ce2c083faa3cb0fd48174667959e1ce46ac8667159e43e46ab810d1735357655a84a88ccf199c6ad866d8a721522333d0f91aae13a431b852d095a1e548ed85490a32146c5cd8cdd03123574623854b09aa135c27b91e50dfe05fc6a88d550bda029c20084688aa719b42a986668e7313e42a5429583621ce414a5231887a1192917c139020d48b68a7841ca4571e843ca5229814e1192901c6bf0de947b62bb83faa38b14d48bc44c989921a7a2c2c0370b0a06fa264c4c90835466636086fea24b10f4231510d85920c72884c03507f543362bb83f68e371c6c5cd47eb805200b425a47e182821f6e01f84e08fb3114c23187d5a3b61dfa3e9c5010fbd1f268f291ec8f8f04fc8cc47bd8cf247123ddc18f22191ee619490ca8eeb13a486642738a6a44920cfc19f221108560d28272838b067c0e241a18342) (ReplayFast.packedGroup 6 0x19dc94c4445a272439429884e70c6e12a49e984450dad4f8e1dd9018a7c308441aa53df8fd6054a286c31f0d4110de1c683871c390a4614884371939122627b84888a0f1b74283850ca30b0efc88645a78b4e16b48c253dd8cee19cc7155365a6ca18e431b8df2a6cb37dc31e8e8ea1f70fbc24f84e08137026404d801e9abb139c6ae42cf859e041a216d0fb0859041e0988106a43f135490f44af8552123c25741b9a6ca06e42c186e8a7b719cc23751b98352069419144a7a172409c25390b4886f0e1c8dc43fd886e10cc2bb83fca7b31b042ff86fe915f139c45753d78fda46d41a953d5892215129e9c4990a561e9a623c86910d6007a42bc85910ae007a354cc4708351a8635084bf0d514f4633985310c72450a9e7c6f9234e119a6aecd5d0d514aae0b192aa910304dc93f487f90fe220400f53cd913e228c00f4059826a01640a9446f89d614ac1fa863d08dd4f1e1c493c6a10f0f1486941838306061428d9086a79719cc1ca9142a7930e549e3c6730a5618dc8a153c58c72470a9e1c53127830fd48df52ff89de043c97f53bf830a060c26b93bd8a3615129ddc38907062f929dcc13f079606129dbc5310c6e0fd48bc921309514ed64c1819315354d56246854509a6135c23a852302fd4bf629592fca3730e0c1c48c8c8b8308dc2e048f78d1223da8a8c67326a91d6e160875aa0b7058c8dc479789ca4542352c4e50f2d188e1d4905a882b1a9437584148937126c31147bb83261eea3bac32d0ee94ebe38693ae8dc31ae437041b7805606da993c4ef264d4ece27c9126959f04fc567526d89d249b29b5c13323251d86278936a86130c243b053b18a7249329d7c6bf07124eaa9d6c137256d4eae33986f4a7531a1c341918522ea1c0a8dfc63708df46fc25440878a4e021c23751c38ce6470c89147d9887a1f629d3c16902fd4e96099815922d2275a9d1c49f07de140433e84e08f3319043cc84aca7431fb489c9122a73f13c429b82d4a73b062c406539b9036062c43753998cfa3caa9cbc3bb07d512d61f685670aaa13d425a82d5023219929cad2130db14e4e0c58816a723062c436538f8d7e1ae448e538d9ffa40941709002a71714e42a491d7092e4e269c38823031e1ff29c3c18903161fe29c2c49526f14e0e9c0908f046642029c0c225045a425a9bfc72902e94df624f83ef26df1a249b7537b8d8e149a9bcc3ed07de019427f8432a6ef123c9b953759f1a3e7c1148f82a6e70fc41f79188a5930fb41f792c8a6e3140424f83ef0d024dbe09b84e0a6db04fc1924f278a02449a0f2c92907ea24d20edc1e503b64db483081f31e4d4db60ed9050a6d714dc25a52df8122024c62546e18e1645621a8c3c724c50d3e1a88511069d1b6636c85070dc117362e68d1f015227c22e6c0af0156278a137c0850b9a09ba3dac4ef25be1ed29b4ca45073228d299ace950be63a1a051c009014501fe03f821a837715e4101802b037546de0ff91b6a60f2f7c5f7839b184d4ace65283f5193d48e60c58a52a36f164401e81d2a153165c0e747c182261f0283dc041039936d66da80ab1401416e1ca83a71b2d40ae014806e8b8b00f40e845c38b2207422c5c5c30b8a4c1c36f4291872a0e3c1c48c7c807300e4130858b038901e603c82909e6b26344e3818913553cbe35986af0b46193a795c5010d651d0e088902a8bbf008c0d845c18ae600943e285de804b00940d842918b82094c1488743034109be137821e9e470cb48db4f2187724cd20bec5f30ded03b60be83ea806f009c07680368bf717ec17682e320b517ee83182e7215110262fd840908e510ae38492388203139495940838202020c00f43fb805a15dc21583fa9577070c1d2907a83ef0d0c19783451575076e0ed81d903da3cba0edcf3503b641f20f2c1e503d607840fb8f2083cb07940f881dd1e5507960f28f2291ef23dc47c91aca6cf006400580a2a68f05bc2934fa981263ea28b0c63d22c1196e04b8091145508f62e6823c81a714ec32d80d305a945868e9811121f71e7c3ab82f8894743ec2e684a30a4d41762e6821c83cb079481e4201979e2fc41608be0836f08040db505998ee4d1c644475b82c645841cc875aa0333c2426a912a9ffb406482c905d05e23ff282cc2ef05da406a80cd0ab20320bcc82c53658afe06e23adc75b236a0d3a9b1c533012e05d210ac59704294d8629b84f10a8d4d7e2ea859d0c41480e339920280f714243d2403780f60272019c033006e12d2259c557001215a408e866509654d7639887910e5e150405584010f4a1424232535b8af619929acc2d5096600d408e5357892a16d421b53558e121ae435191b10de54d4e1d29248806300bc01884b4a49317cc200843d24921bea9a8c791099d4d3e8d68704816702cc05b801e80bb017402a801ea69b0e8c7f4440b80f6033a05cc40b017211d221ac06708694d2e89f8ccea69348741a9413982ca04e40c05347858232629a2c49501f948be0b2922ea687058c35d91b88ebf0e64097916102c61d7c399817aa6830ebc0c1533f8d460c7c370533da3a60444865533ba3f21d9489f4467887a119a950c4f725414ce624585fd08e61484381523b825a04ac634413d827a48ea99bc18919954cd605d8182a667062466853318316262a997c3f5265b024c95851b985820e648dc9160a657))) (q (q (ReplayFast.packedGroup 6 0x18e436b4179855a05e40c48c0082f3062424b90f9055a2ff40bc84ef23a22f5c5fc8bf70676355a0bcc2ad0312125c87c8bfd0c6e13bc09585410f92335c60186b90ce649cc21586f302f20ea4a0386a3068a0d2c0a593c927e236caa03c5ed0a5a12643e787d10f421eb422283ff0876117c2398e7aa4e714b427792728f930ab40c4849721f22ff429684ef17ce1aec3e48c030ce60e8437a92738fda1fbc87287b724e51f2624b90f90d1215248e88bfd17f214645fb94070f921bfc3c68bfb284f17b489254198e021bfc2ff83d2a7932e0c5cd8bc4a78719dc9e0c12f0f414ede097817aa60b0edc9f952c380c64b0a8b2c42b22ca5152961c2bb01f943f6296879899cf17543104b818baa4dd4117823521011e2e2969418880f4b0c3f642ad8326063408382ad136d0f0e55a86a6855b041c0c8818d053722b454b4107832206340c993c30786509c3f787b7020e25fc27d89af279226cc29b8ceb023243f49ea89a70c5626b42759412820f0f0ca1387ef0eba1edc3f6913921ca1ae41ca8673032206349e18ce519ce13ec0838109022a044ca2a8c13286a2e8c3c58bdf066a04bc18b81c105362e2c03181b3055a081214dcbdf23d61ef46048bb90536101a3c5c13711022df45c5878b1811041e27d94270fde1edc3399285225e2e0408392cb89ce4b2a083cb8109f6509c3f7875d0f6e1fb489c86b9072a19cc5ef886910d6304c5c5812f06261ef4a1a91eb057e2ee45d18c0921de124c02c851b020e5112673d45d15250f0e0c681930786339c4d38335135e4d848e8944c880f13ec249806507fa03f48ee84070132215c9828c4699cf22b46734b81868e0cd45c051eb89d647aa673c3c30322063454383350cee06440c6819312fe2a3c298919726c24c3c2718a9327822a321e1c18d03264f0c9db8ceb09f644bc08488ad137226cc1e1852d0c6e339ca3089a8a76f06440c6819312fe06440c68a990322063466b8a89232e4d849878a8f09c6511c9db8a8c85fb0bf418e546b825604bc58a5469984a30341fa8c168e0f394c3838e5a859f29d452e83f514cd05ae0b582cea58f018c1568159041a081409a92c6a8cf017c08a8150a8cb374c0558a0ca8c718dc8bc5461a42645e21c8c3911b2902de05b809aa8bf1ebc3b5478b868e1e2aa2ec52d0c6e4f2aa2dcc0908fe306aa26d44d136550361fa940d22495166018809ca8af4bac2fe87258916145c28c847309b61bfa283c7250e521e143f38506a24b11fc89254558a5a339aa29c19115094f0e9e1818d1792514c0c693c3182d514e31c833f0d1e4d842a990b8a8a302bc7f4544f8a5a45e2a25c49321f10f362ff83cc843308641b0525d898249729e1d361278551265bf828f1345508e2609422a7874f0c9e2c3df06f14f0e9e18193031a06444d988ad15254f0e8e884e70a5651240c68191150a2a3454b833f278a4f0c54c867719ae2a1aa24d1d103260634a24944b115a2692a25d3c9031a064c19f84fb2896465ca26c4e7135a355c4d3544b89f60cfc31b8cd7181e26e46ae8881172151264db8c0d17a20cfc31e84fb08de357433b8b8f11022f8aa23c19115255116032829b013603f2a06d40d2881510e1fa944189ce14ac254543f862e1a840f083e6a87b15f41fb44c989d61322a1dc43d080211fc0578464a8731b049ec83d30e014cfe33b933ea86f0ad488054358a624b62a19c53122f150c632e864b0ad51806300848b08ed50be24590f8a85b100435244c989521e6c872877d0fa21322a15c5d1088150a624090e0a84f0e5421554258ef6106aa11c7b724b950862408464a56b121421e92b4a2f74d845974eed88023bb48bd4d578cee4f0a1e3c3c71aad484627890fca20f0fbc8834e0f8c72383a8c2c345067637925cdc1c723091226278803108b9100e243840309ee4844244470787ea399a1e6c689079a1c1a03ac689079a01d214bc2971735507e34486fea83b1e9c39640b9891a02e2a0dc62b273d50660878798a82f1ae435d8e4ca82b0e7494e54138cee0cd43515411887a4f4a9f2c53127c94a7635d85312539503e35f9241275d50363c8879aa53f4a7c8bc540b8aaa159c33254098aba159c34690fa9c1f18dc707527589ce49d2a03c54102c61aec2225405877601d29a2c325063a1a1416d510180ca4d12016c3f907ee440401685770419500e30386fea8030fd45905233a7a61fb28f6c43d08023cde3d287b08a0b0d1419d8de8839b07340e780450b31117627890fd24661d820e4c1d1008a0c8202ac0550391115e22b850508b93c6e78d8f36884f109c8f64ce789ce339a9ffc0ab08c94da69b483a1074e28929fecb5907ea2d0288ac3b722294fee2a885610cc53c6e0a5814d1e3504ee18e832502760b6a9fcc6890e093cde79b9022a557150495552ffa5fe455a2e3c5c704394fde1a29082a7eb45143d853f3857a0faa9f8c53109de4fbe31b92fb19cd4fb62ed86d8a5ff11143f64feb87463faa969c0d125a502fe30080bf08ed09de1a292fe842f085c13b4d5d8b3e14ac1fa8d5c8b031604218526b8b3a49aa9f5c3b121bd47be8f7820ca7d3154c81253e7a5c62c1294ed3e504224a729f2c6bb25b147be8f7806ca53b4a741aa52738c6e49cc67352038742480a5cdc1b31735492e31b85db2495498e1d89262a533176c04a84588daf) (ReplayFast.packedGroup 6 0x1de13a8a7707121afc29f84f90e1601dc340813f0c861fb437b86f50bda131435986af0b1a298c4d985b30b4618ac3ee853102c24a7c3d682bf087610f4190832314d60f2c24590d508ed190e13a8a770e1601dc34091390b1b13e4357862b0b19011e02381d08b1b09d453b870b09f2448c29485468ab71b0433e94030c8a1ba213ac67d09f21b4428a85190a364a044d98197132a04cc0bf84e123a21652083d1310d924a0203cca2f00ee29cc19a83830d760d3436983df14ee49f43f687ef0fe21fcc3fa8107236a44e43db87910ee6273c1f381a1132a13ec09989b302c214d41aa8ac10baa08a413d8a770a7e28bc53180790a8a146c0c0817f07aa09d4064861b14d6167421e87e909761eba03cc47d091612445358a59080210f48f5912500f2119203bc07708e326540d0c197136501de517838308e229dc93e87ed227246d439089b314ee13e43478a2f07061aec1a683df1026204413981610a6a46a40c6835506a62b044e785bf058a15c4099864322e61f2c084874102ea08bc03b81a104960f54a508d3488e313e433e89b30ab61e340c689cf032e1b442a589950a2a146428d847d02661384940817f07fe11c42f680a708d229aa2adc9b32272471431593b2808b1404409881127323c9c2ba8045145e33b42c689eb0ab619aa022d1d9061a4e647938575227628fc2808813102219f43e9948f2262521c2d18a1d09422774022862520f2282294fc6bb253d187e35d82c1253d099e13382750c3d442e8d691989a23273c687c18913651ad629b87eb08b9074e27d854a808b1ad40e9804509c1342e0c989b71a0e26d22fbc4990bed341e3878106838b0034002806e80031cfc3a281c50002068261cc525030d2b06385947e93bf277c560910b13be2b0461c8d03032e2e3261cc9df15822e340c48c3926aa343c9b0930f1a22342c683810d0a5e10f423f8401248e1a9424b82bd26bd52ce3ca92fca9630ef480c49dfa3ae22b45c6851b13be062c61c8133296205fa968d2d102e952c627d815902aa00ec8e8902aa95f04cc0ac93a5295b03cc0b2817ea95713ec8e354a982fe00ec8155355891a4d529dac135016a05fa80ed3b505db066c0c889bc85c30b8417682e721590b8681382e1203900560078015019d4dfe9bf879e8b8311442e054a782c61aeca4d843d283908160d181a5040952963b68792841b0834103803d03a9528e33986771bd552860418180a30f04cc33e91868af31404041c15902aa00ec0148082837b00ac2bc81bca93f021410d53df8ace002c16d8125243e0c8208bc4f5022e4f7aa4ec62505ad10e60998438a937058c097839902f5526601d806d1aa300140674087810e354220fc4c10996107a25bc4f5096d41e619581c3058241e2a4bc5fd2505525628086ae804b07ac0124fffa09a41840f0903e85d73ffc1759064a92719e418b45cf8b9e08729fed3fd169541b681d90b905da41b2250c49d094219aa69ac1331a6a345aa48c67d0da21ce428c860f0dfd4d5605e93550a2e146c23a948b89ba05fa285c50b02f5349e37c91a708d5345e0998184987f1b3437f4ab5956a278c0ca8b92956b347424b90f91a4245fc6928637187e349c8cb854923a2134c26a85170a32346c55a86ff1a3e34562f6940c987f45fc69290f91a42345c04082bd0a962e4c27d8cdd158e0cec0c483eb1a2a0ed461f4d179a4a1c2431b84e7020e4f1c61f8d17228e522c68a51c7a38e05949d2548f8cfa4a323ccc6410f32523625f91428ba3174410f548ba82646c43705489823248420e4c31d0ab61a140e44437826e1a048dc4291886e0a428e7c3bb239d4bf627292fc80b313fc02c433d89da0cf22c5c5bf0b1512ce00d84b2a57b14ec95e535d89064d72924c47f24914d4e33c9352a55314fc954442189ca10824f5c68913d5453623f914ca90f19f4a0254858c4a19aa92dc4d324b5520e05580a91ba152063208a1a8b07160c335547f8d721b72a3ec3370f7901561508054a30b461457c832f161116962d585a49c2f0e7470b547b875210aa2d2c5a50ad5426e24f909a8cd315542b386688fc31f8403754798c7a1b5a8d1c33f234551de2da8430a8eb02bc53751898d120edc3824ab5891e4622350c63d23a62ad435040f7854202cc07b5447a88e1fb2a39c59f06861a9a86cd0d902f551c60a8815909ba0ff61fe8035086551be0b186bf27a546068c09174a8db1e3c3bd9272826304c40898152a8c30424255544d821a12b2a03c08f280d4ea69d48700a88f46d41aa4cf399e62af41a18af899e70d141a58cf2872313ec440438d871a0e4293dc4d524f551061c3839517e91fa633987e8a803500458e4ab9867e0d1c1a48ab882f345fc0bc416b822605aaa03c0f701fa029c23e8464886f0e5421b4d578cbe4842156cbd3021e309a0bccd57055a05e44568b32a7e304249424d5782f20ab46ab88ad16554f260d992c6a5ff1ca49b14d57915a355a95cc343241949ce200847f0839355e6728179055a2cbc31b82ad02f22a2c0af84971aae2c249398b35232e47442a484d51652146437f85ed0bfa503459652738a821ae497f4d578c6e0ab40bc8d5728820fd489ad30f1651355e2738637151614c48a287e3238a2c6466b8b350d72492c89a808106d22be22bec53709e2046495c845c8af715f42bd82d48f93)) (q (ReplayFast.packedGroup 6 0x13ec8958d250a6e348431b84e7172634740e991d108fa122c24b8d1b1a3e4cbc4f147e1a1b604dc8b980290d0213ec8ce86d1251a486428a87e08b9f335c2e7905d0dfd27ce31b91c5242651524eec09125a103c60998159274a03c491e49cf876240624d9c48507ea10824cac401090602ac95f48138a0219f409991d70a2a146428d84e1250216540bf48118c16041a3e5c133274d19162f980ad24a61bca0d0c5390341061e340832080ef061c50e82d914e601dc5268045053e29dc1d8901914ea18e42a9926309b6335c51786cd239e4ce498e8a0914d603444e780af26990a7e0c38a1d05b229cc0228077149a19141b38a750aa626cc35c863924aa14d436d89950fba4dac8af89cf085651ec1c08a0921720fac1a1829f13b91d0609b83208c8b0b64539804500ee2934384836714e9174e8b590db00520492195c681075604dc19085012342472c2ba82d285b3061c50e8077149a26cc0228a6305b2273c1d79147223e28bc4ca8121065a042c19589f30142025c7ae432b808a01dc1b28a4c85b301dc52689b302be13e42a38a63030e287489b8a75008a44ec53b86b90a52152c29f836513e6028432280970bb63e7c76f832b0dbe18ac17882e5258a1abc7b18f990cf60b620c3c077149a0d8c022c077149a01141b781868b1f1004984418780ee2934022818706e229d20c3c9b300ee29340c3858f14e61c2453b931d139e174c27d81891329174e03b8a4d030e163c539870914ee4c744e78a3f14c6151c2a591d10a3211f42458a59222a473c53584eb145e2824200843d073219dc09780af00f211922c7c9b30a6a28fc0b084f913e61aec40988110a8e152c28b851908fa298c05085db012e19147708f9f1dbe0cac36f862b27664b1435786ad14ee28bc2c7867b07363e9c90c848b0c1618542d985a914b229ac7c989dd0ad64d4c0ef85d3141209a47be432b936614d419587dc8c8b27cc4d984f914c6025c2ed854b08fa14d4245861114d61ab421e862b08b215e690a86de830f27cc0228a3f00ee29340c38a7309f226cc0b0837114ea1aec29a854b14c602849f280970fba3b9c771832b8f5a10f43224187830e29d403b8a4d06e201120c3c187139e298c51f816313e64f942ed80a113661f743f2809722be1c9c0c4920326c6265453b810909f6487c2a585471f7e1464a01418793e628fc03b8a4d1026204498e8a77136605840c38a6301424f9404b87dd0fca457c393913f26c628bc09f8fa304ea052c4ca41c9873e156c3b29276830f01dc5268381077210ac50487ed236a156a082c5790309011603b8a4d008a27ac022832b0d0201dc5268a1d147e28243e589cf027e0ed44d983210e822654090810b039229d4a58837314ee27cc1cf8211201a0874a4f8105030d072636981c88f970cac0228681226e343c4ca8137292a3cac94685a30b5219ac312832303a200f486d47418d0204dca4a8f2b251a0c9419085a303a2003c3e641c98d024b1427c86b30b6616a4335862503910cae0228a1d147e01dc5268a730656273c3a087cb14ea154c31c870914ee0edc9fc80750bfa282453580d1073a51423e5ca730656273c8ec87ca93d70ecc15383ea8e8329cc19589cf008a28fc5398a1d0e821f2e68789948e8301dc526874114ee1e4e88a87498a32475a3a0d1d914ea18e433992d513650cae0228a3f00ee29344098811027e0ed41958275136628744ca8121068a042c813432b943a01dc52689b302c20ed498e818314ee30bc053870923ae46ac2a48a75132a296423e92eb0216298c535843d080211943c6872126c60dcc4f94045943a28fc03b8a4d145e1e4c02289cf136605841958a7323b24c7453a8a770d760e6c384874086571e4c02289cf026601dc526850122e60564014812502ca04e40bf83b9002a0c6624581d2808b26cc5178a3f073204bc3c98a1d058201dc52691d914ea1aec9a1850b14e61d9c3b591b5008a1d7439987ed14ee526c33c8749014e0c6437d832b038217b413089dd14120a7c2d9827906fa08fc30c4793932a34445178995143a28fc4d98077149a3c8c98e8a768e830b049eb913e8c8b122c535464382c24f82304c5e10c1246622adc6bb27c1142e35d90d688e3479c2928ace88db1e9c3c884c308d501de03b89cf031a26ca0d0c55b276101e62a0878f0f261e9439a850a80ef01dc53a91d908e101de03b8a7308da28bc3878a63034229dc03c838f0dc21ae451f93d10fda287489c943506d227ca0d0c1a1132a298c09989b30a6a01dc539870f08da28bc33b83352392475c0e991d1147e146c23e848b14b205841c186bb030205fc535840107a2029c29e843d141211943c6878f0f2646d43d3875d0ee60d542638317049a0f9a236c47109f611b48958a7488db11c409f8813102211b450483cb04e911b64d9853500ee29cc3878471228e28fc35d816109f6092c1c2804314ee19cc9d791430fda1fd431c8721236a44e43b98a1d06aa2b04897820f0422175408489f302ea023c236827b07ce0d1c15789dc88db0c0c124427589f6528468b404389f604fc34483cf159e488c68b91190a3e1514270846d008501de03b8a3f04ea451c517458d8d02456a13ac27514ee44dc53a86b900ee28fc27c8a631366065c4ca8133210e152c8e88a0908fa122c52c935314d501de03b913714e9) (q (ReplayFast.packedGroup 6 0x536aa5fc011002e033413c539989161ce221fc4db0cf610fa354c4e507ea11fc20086a8a39b06640404fa587ea3e926bdd1cd0c5652fc9b0873927322ea46b98d8108fa1244245919d1ad235ec4fc83f509ca4cb2a65c18b13dd4e6639c939923ae14643059280a97f13e439c85470a3252fc33e92810c161acaa5fcba915ba4674a65445d803a002c08e845ca39b03149d984f90d5a16745d491cd058e00d46c094bf256e1ce40ac810908fa01242178d730f2e35a2a5fcd8115ba1ce423e8d73297e35a424994ca806b43e4908939f006a109aa74c13318a91d963b286fa82b7056c1b054e7875a0faa8bec52d22f9539609b832307560c024f5c13702b227ac2e245a38cfe168c35954e387661712a3ec2b9251a03142d9867f06120832798c3b307d53cb6096947c9e4b3cc479681d71e49538615394df87720faa868c75921a1537616d8320a4cb00a493246518a7613cc328919ea67b18f4197933ca1270fd45cf475b87d22d8c5cb8b99172a0b04197875f0eb6094484954db83122b62a12c78f0d2a5092865c641021e49b419690caa9b341f40f5906ea9af0754105517d89ca12b266cc3b106f9041e33e81071e551c0e2ff83d122fa336438154d5854e4e5aa69c5190da131165668189188953469a48ba6a1530fd48a6451da152073428e9280a99f00d41fc54cd95ba2ea4a65c19513f1497692e8b94a9930ef48e7917d19b3149466c416f803200740b7909aa98f2b2c0978a9aa98b062462854c3832a01daa60c19513dd52fe028810d0f2d52f624b94bb831601daa5cc9f5296f065456c54b5831627d2a55c18f13cd52860c78076a90f2e943878ba6936714ac4d9535f82164d7aa42c189173951460c789a0a89b062c4c1543f9af61c246bc513da27a053aa11c5192229501e4fc870913ed4fe60ca8ba4a7c3063c628495b92b62b6a9ebcd790e1e35da6c3cd870e161c346c153c983122e926c3cd850e1e361a4cacba513ea35946bb815f13294d7e0868d2ea69b122c6bc53498312314a99cc19b13414cbe2f991bca613065c5d352f7a5d617f494bc51925014976087810b1745486e2458d6a9a1b066c4fa495b83122e9a318c6310122025c4c846a38d46024404a8c148d47299404b89b48c6325fc04a8a8e8937306424d818d1981126e6868c190d46486a161c6770c620b0c24d46a38d463b1429c84fb0a8a25744ad94ae8d473064351819716951a8e29a870f0da6497470286a31cba46343f2879d23a64a5a92ec6d31a0e33044ae895b033252ac53446a39d8a18e419f86a31a0e38d48a38cc09a1b2d2c0cb8c188d470c3492e86a31a1949763698d0719821c3c92e92f71cb9497633b870f238a0e0c3ee87e30fce1d643db877324ba50fa97bc6770266447c84383811b9a0a0c0e183e70ede1dc43ac87b724ba0c5a351c4fb1c6a19dc3698d07198204cc38786a31cba447c84383811b9a4bdc74f84eb28261f443eb90e50ee60f9c0cc827f14d235cc24b93c921f238148e98ebea5ef13ec3698d07198204cc29a870f00d2054c0849275252f4a5c75f46a38cee1b4c6838cc102661c3c8e287e30f6e1a8c69084eb1d3d4bb60c58cc0a52f43e424b921b833229a22dbc4f7090e486c94b44fd89fa1a042db41fd83fa1ab28ded1bd25f949a6567852524d14b6605d93b8a53f100421e940721c1115e04a85db08ad29d60978679074e29d294cc401090611a2921c5f32485494e21e9298a3ab19f48ea52258c6e19cc91246c389f644ca1e2c3c5223d18a63618628a47b14d496c521d821a12aa8dec79523b644928ddc4010f45464690a86dca2bb14bca26515b801a0272898c533012650a288cc67d24cd43ce28091c6a1cf054490f842f1e55347635694950b3a347286dd19102e9435e275863725d942e615283eaa0f304cc8b494ad13ad411e35d84990c6e1ebc3f2944e9f4f1004053878d08c9172e21e92ad21c111062e584409f3f48742ad4f99887a4aac3ca4f278aee1aaa773c6bf073e1bea770c39f0be61afc37d4edf826609d20d4c1a9034a0c726d1c70d0ce61be2209c3930be61c3433984129b2f18f493a4d258a5a18dc8de446b8da6341a03dc7310f221cbc2a08401015e01ec2354d238d0214048e586af0aea5212690c06921cd347e9d189409a3b487c93d810900921e5a68dd1ad27b134463398b6315364d84627852f021a343c1b88c409a1f18f41a2927480fb01f404e4c598022005c067438d94b20e325c9cc6f07ea31d2563c3992936058c9a44ab5826605fa53bc39909d602ac0b18a75a6ba05ea539c67706a646eca11876694d7190430f4a6394b231da1c6c38d18f1296652c8cd10c82332a52cc6390c7a3332526c53125310e1e1c38a4d18fa0e1462b4a4d87060e2c62c47db81ba036c783438d8c6e31d209ac1350fb50e1e1c3838c947f08bc82349e3a1e6278c03b4425a6ca3a4c74686411be900fe212803f081909e60d281a704f128be6d18c5b0732365a504c13702660f4a4f1c63725ed0f061e0915c8f0734743c18ac726c247446908d1b09d214ac1fa8a091a46467439c89e30916013468f8b93143b024c8a64a098f062ad456347839412348c8ce89e31412348c89b8d251a3a14c439c921909164d8468d8d1f172634841fa809309ca50a48a68783009e451416392fd02124a3a504c4fb0a8e) (ReplayFast.packedGroup 6 0x14fc5408b99226e4d841958ba3172e126427285cd8cf204bc3d245c998a22e94127c693296908563758d7b042a093c040869d0b92310c5d2849703a61a4487c8d7d021a173c2f6945727ae4c3c6b291bd0b99310e10a824f01021a742e4849703a61a4438793088d3b085412780810d3a1c3c0cc8ba68d3b1bac6bd8ba5049e47322e7c5cf0a92093c04084970b92173c8eb819b0d23093c04082150dd635ec56c870f15b5173e3758d7b042a093c04085190dfe13542a584970b920664a4345cd849e020410a86eb1af635bc3878d708b93093c04082150dd635ec4fa870f13ed093e2e49457049d17262e4931d23a227b46249197173a062427d8ad0849f1a742e485cf263a08541278c53137a0c448cb93611896146426a8c4f0dfe18dc68a424f881e1724127931d0d2213ec8eb9361232e146403b89ef0672473c1fa80d10b9a3f6a348c69d0a8210042e784eb0b9208549b08c4313ee260c03b89ef0256126429586370d52510c348922a98874d842e784eb081e085415e8311232e4fcc9cb851909aa0e041d883b70f061bfc2f68c4303122e5c5cf86771fcd310e56d8ad320fa2b5a34ec5c9263a27c48cb8ba109f653b22e4c5cf049e4c7406b869d23a2515c69b84eb188617fc3c180d10b92352406b869d28ae310c2ff931d049e474469b85cf09d61e0c06885c90b9a17b42418fdd031e181c9b08ad71fbe3f822e4c5ed01ae313454d8401090602b402684691fba3c443c786070b921dec6258fe11e9211449394c438d3a515c69b85cf263a08548c48f1318a631346218a9b0a7a100433b812d09d64d846278c4b093218dc7c3c7a10f2a510a789d18927d6173c34e94571a6e13ac98e8d490156063c5658acd298e19dc6b5d35d293535260c78ad49a6f4c7434e91d11892063c568469d8b9e093c98e821523ae4d840e991d10a3211f42458339239e1a74624872f83162e7234ec69d18a631346278c4b16c61c9604990d68d3b035c06885cd1fb6062c849872e8b9f4c743758d7b18a21a742e789f48d3b4c743758d7b18a21a4e8cb94db1749173e0c58ba48673533c3338150849f093c10a82b9058e4d848e885cf0d361a5c19c869323121c946a08d3d1a6e34e48468d3a8d27093c15c82c70b9e0ce498e86eb1af6183c2fe81d30a92508c6b545cfa3a20a9c3c182b9058e0af498e86eb1af631444fa8d651ade013c05484850b9e183c2fe81d301a201cc78945cf8dd635ec9b08d7d09324c746288541042a360c97c8d6f27d646243928d4d1a7e529c6bb424f849e173c98e86eb1af631449f58d4d02c608546c186bb0a82462469f93610e4a4e5c6be8d6f25f235dc3c18499087a02bc7f645cf8b9e1a5c34d824f23124fac98e869309f6475c9b0919723a21c9428c85290dfe487c93d81090d3a34dc69e8d390d5234ea34ec0490496074c23e869d0d2e1a6c39784ad0f2a1e6c395877d1a9247843cb921a9a9331246a385cd29351cbe03b8ba30316313a349c69d0d2646249f5931d0dd635ec8e892cd0a821c946b58d49025e0cec0578ad1159a526c200872f0f4a126412c4d6ba3a21a5c34d8acb1a6e34ec9e4831126c234e429486a91a791c9639292ea9a9334ec19d8ad4849f17b412785fd0bfe1e0c7c3869d0d2e1a4c34d931d042a4d841f591d107020ec41db8d491ac235ac6ba8d3b07ea0cec19c8ad5058e074c016860b213935267e68d5f189634e46a480af025e01eca4d4fcd9f9a3f9c6298c4f1892423629886a89fcf10f429e80af025e3f9c6b38d631a8e14c424c86bb1feb058c7f6d41d29353f9e200807922493f3669b940d1a793e1e98e86eb1af631446bb80af07d647441c083b1076e35946b78d4d1a7e100423f8163132b04bc95f45cfa72e1e0a127d2090bda4c743758d7b0bfa17d42ff80d10f06093c9b081d307d6474430580a107020ec41db821d132a1a6c2e785cd04a22d8c4de92df1f0d173e34d85cf1ea24a8c0728fed13da01dc1fa89ee932b314469f812f1329093e98e92090bfa17b410a86eb1af6474412783eb076e423496645cf8d361a5c7fa424f849e09669b08ad6849f4c743758d7b049e4f844fa424f8bfe1e0c98e85fd01a21bac6bd869b06764f243449115076e173c28c85490c16093c12882592121093e7f3824f1f994f26a5592cca41317b498e82150dd635ec9b0930f07d60edc8cb85fd09f64b348468d7d15ae0cec69e508da7922b6c56c8ad115a62b5483ec63728193f7e10a86eb1af62b6c56c8ad115a62b5436a940c8eb712340e942158a720c44a798539241202042a493e30f0633b44e793d90eb644ac26a919920ba423410a860f21290856126825120fa08547ef475ba41202048ec931d0dd635ec3ad94c5974a531456c475ba9e614e4904808123b215249f18783263a1b0489591ab09aa46643ad94030dd11d6e80c83e906e24f8c67689cf293a1d6ca77859f058e17e41068719000600aca6b545183125142a7ac0330e3153ce29c8549225613543059198a9e326840c48982a7b31bac6bd920901024c748ec8ced259a4f24a268a80a7934f2419d8189172d4b3662892cd15354826904917f1e1347644d0819b150128268ec92068a8714e427d85430d82466478493d9280650e42fa85f914121ba48dc9430a9df31240c48ad0a9db2b540c48c4ca9d7063462854db89f6))))) (q (q (q (ReplayFast.packedGroup 6 0x15f456d8ba7032e06540408ce313ed256e2be895a989315f456d8c4929a1174e97485d29a8f43fc1044c498afa2b6c6248d830676351c4fb8195174d351e10a80df26aa35e424b8d711a6711fc85b45d3825a0b048b844b9823212e2168c5d305a2061a2becd471a6613ec6b88215081e037c2be854b1afe0ce424b8ba701420fd44fb80931f5d351e6248d8301be0b7c45689f71ae24d846bf8553174e028431e929a9a7318f419e4d37892e47d2686c4f9251531268ce89f7174e31240c58c52989327dc27c81950332085456d8081081e1b4428d88748aef4a8c1fb85770d592e7e3bf845895ab10bc3564ad1a89613ec249806528e108568e882148907124487c4215890602045ce821509f6465c0cc89ec90ef18aca444483973a120c6b2821501be47646b38d5f03a6475c23e84970916146c4f68d61031610f4624931d026606046b483b90ce61ae432287828907120c04086d10a3608545ce84fb233a21d44f6818b1891120e5ce8199233a27b210ad1d115a208540408197173911a62738637267d10760cb9338805f00bc8c1811e842b474410a42a3831e2a0210acad1173a085469c42758916152a10acb9d290a312410a8d6726c2358c086919701be135c27c91931aca27cc6a34215a63a35a429f93551ac2037c89b912b1aca135c278867323264c7c6b18d5f1a8e1e0c24c852f087a058435f924124ed037e06f91d1173a037c10a91d923a22b4429c83111a71085606f821504ea47446b4427584ea037c38491d11acd037e06f841d054614e423442a3a3ae0a8c2a44469883a037c13a8215287e0c6413a821515ba1c2456d441d883a14e42348275042a037ca1f8195280e4d549a487091a6d11a613a821517521c245d3441d81be152424b92eb174206544f842a389162b5206fc40104ea13ac10a8d0d01be0a8c241804d083a1ddc3bc91db0f02063c43b8081173e53843c180ad08d211942f9843d1ae52e7e5b19131189521de151819b01bd0a8e10a82a31752037c0cb827509d6343410a82a3175227e424b90f91b0214bc06f921d0f361e143be879523b6020415e887708fe27be9398049253d0a8e06f8d0d04ea1c2438689ef174e4d8443b8d7f08fe0a8a4f7c2750e1a037c29c854908fa343424b89ef13420a8c9b0829e854714cc21e8401021a1a4c8de86a5248e01442f685f30b3a0a8a06fc275042a037c5cf8add13061c248bf8ada973f09d45cf870923b2074c24b89f6973f08543edc8ad13f1037e5cf8d0d04ea13ac10a8d490212037c27d87db175214cc0499131229a1dfc02491db02ae4ad4a7447db9a1a09d4275870923ae47642948151174e012450e40df81ae2e7c050843d1a1a100413a84eb042a2b74540870d0a66024c8988081229a1dfc024804f23b60b1ca1082b901be1f6a6a4d36109062e7c686840104ea13ac10a8d6d1aee2ea46a48d809aef09d438491d723b214a45d38d7f095649148984d6d89062e7c686840104ea13ac56b8a811a931a94049869525612e7e5cf8ad29a1b4d846a48d0d21262e8a6a4c275042a13ec5cf83f51b021c248958d7e973f13ec13a821522562e7a686cd0d15ae0fd45694d0d84ea08546868d810e1235fc69fc5390622530a686c3f51a1934de0c48c549a1b065443bc87704ea08545cfcd730e1235c243bd17f13dd1a4e29784ed245a48722e4cf0d0cce3eaa13ac5c90d2622fc45e82151b0a2e7c8ec813303a609d48eb8d831b0e11f428d86b9010245bc6b783b91a7e4744245878310ee35925cfc5c90d26085456c8b9f1b0e14e41888d0c973f02042e4869315b24d846be82151b0a4744a708d651ade1e0c5cf89f526aa2e946bb810d265d2e7e2e4869327f121de9a98d768d2713e46bd9219226e467443b87390a8e11f4245851b0d261c2c35c808129c245bc3c1887515a62b4456a9353159521d68b794e1026605fc8b98159007651f481546938e7211f49b092191ae22e9c6b389f71afe1a4c56d8d1d012621d243bd13709f248646bd88770102151c39c94e10a3611f4245878322de34dc5cf8b9d174e2e845cb86b926a534dea60848b243234dc69cc19513d934de6bd819513ee279c4f88d158d72313633c83a52491310e03994990b664a240bf48778e164c2243ac62b07ea194627292b08b9f4d7c92e45c98b924d842e78b63243231246258c4f07ea1394328919d137a1ce4242809309163474626872f8c564ac2328c5cf2432312462784e518960fd43288c5316c614c454d921d0e7246743cd848b137a1e148988c4c8ca3173c27c92191892312c43b8875276214e48cf865108fa125c245862b189e26f4626852b07ea139421e840109524ac43ca879b23b61df4a1080d924e5173e2e792191abe35ec5cf815f0e5e46749b089ef0e721f846b6921b1a72139453ac0ab14e91cbe5cf818915a5173e2e792191af614fc9b0872f188646748eb91d9053e26844f687390fc214a44fb849902be139424589e70d7227c433c812f23d9310e8ce89828e5f4d8490c8d7b0a7e13e439c9137233a151c24589f7053e26844f6852913e21ae424c810d02be1a7621e87ad296500d601a86ac8b9f063c90c85ce8d23062c54045cf8e5e173c34846938e7244dc9a6469183161ce42458ba08b9f35ec29f8401087a4ad43c6878f032602040c593610b9e51bc5d145cf9af6) (ReplayFast.packedGroup 6 0x18ac46181cd10a2076c2ce86150b06174c1b783050f0602844628f2505160cdc783865b1759174e33d85d3136606545d945d39b36174c5dc8f231b1d19ee6e68d99176a3c8c6c6458395ce2ba44d98aec83b70ee48e880530da2146c27c87390916310c4618515076a07342fb93610d6619ec46383e903b60c142c148c7956e23160ca8b7e918713e42d186d10a360ed41dc8d0d0b660ae410584df03aa01040bf45f78da20ee48e884f90e72122c23e852926c20ed406286ad0d5e167433785f710a3214455b804d19e117de2fb8a8315ce2ba45768aeb07ea139450e45f7832a2eb45d98bb9176e04b427685f691832ef40ca8af090a3012c0278ae6888b1c24215863724ad103608c8ce880b70dc45de405380a60ed41dc83bd26aa016c206812d057a467424b91d11bbe37449b0854b1b82372429f86791bae138c2b0440da33a367202dd35500b6014c1d783b507720ef41c08851081a36546d086bf02c214fc38493ab0fda4d846cc84451b351036277812d0cee4d8498782bd092e10343848dd51bb637146e688b18a7a1582206d3610cee0cec29a91c1081a36ac6e78ddb1b8e1afc0b0913f0a7a10f423f87ed10a73bfc3d3485180a613bc02d83b507720ef41c08bad06764d843bbcbbf14122ee22e9cddf22aa376a02dc3b9077a016c8bf8de08ac311fc20084990a560fd43d187a1099e1e043bb879113dd016e29f8053076a0ee49aa9361261e45fc6cf8dd31bb2370c6e5812d0cf21264274852b08020fd43d190e5243a2ef2029c0530772016c8bf8af080b70ef41dc805315e60ebc57183b515c2016c89f87ed22724674577936115062bb431b91c480b71c248ce8aee80a7016c0298133076a0ef427d94091599016e029813316fa0ebc1da83b9077a239446288c7119a23742e9913f0fde1edc27d91eb24fe22c2029c3b902662df402d88cd00a612949aa885111a9016e09991730212016c5be8053075e0ee41de90f3119e214c9aa91d91192235a02dc053094a04cc46088c30a0245cc0ac805b0ac2007409248c380a60ebc1da83b9077a230c6ca8db11b5a362c273832f175e48348ec8dae9187014c1da83b9077a0e044618da11b3a36245d6811122ca47646cf48c39182230c1dc88df1599230e46083b911a2230c5664a098e124892468c05307720ef499e8bbf00a64cf427383b911a21c248ec8bbc9183014c1d783b507720ef447288c5118e23045cc88dd09ce28225ccc01b0012014c2528adb826604948b94a098ba6234689f91b128f1014e0998b7d00a510369b0930f1b7d014e1de83b9076a04cc27d88d126aa05640298acd0abe15a446c840d21da455434648d191b64554a0448518772214446d88d91599214629e8133075e0ee41de849910a214bc8ec92b70212232456688e5118e234435f8a08959b04cc27d815920f2074a464c52f093214f446488e711a64e3c504c1610d39214609983af076a0ee41de8381177e214c42891d909f64adc5de94af238e04248b28739040228240998b7d075e0ed41dc885310a213ec95b8339176a52bc08190ae941311f40e945fb82c247e421e945e8ba71c248bf88e08b9f17ec8114561a95e1ce22a1c5610c0510461cd86790ba644fa12cc57d22fe0962151c7f10f22449212cc259054615f42a184110b9e27a689584d723251a461e49018882344dc208869123e51ea6089801f0182463a348d1d929720cbc19d86908823085489b85cf263a4764895829f26c2138ca5c8411032a037c5668add227e1fb48da91f90d230dc4564441181be27a44fc898300ee0e6c29f86bf227e04b424c852f0fd21fb43f987a921ca104490e45cf941202022a1c57d0546096489b853901be47647848081263a44ac14f821526c2135c271919325d62a045d18ba117522e6409684990a7a1004952913e853f19e433b8d8484b309642be91d922fe0a7a151c57d22fe15f48ec82a316c62a6c0ca89bc854753c40c582a2853f279c5cb8195159509662be8259053e33b4360808123ce150c8bf901c8a8714e436091e719ae05bc3448ced0a860dda14fc53906224764a6642598afa09648ec8691053e44dc5d28197031206540408adb25b227d214fc29f0b9e1a448ec80df174e02040c48d10974f173c0cb8690853f173c34891d925b22e9c624867301be44ac1b884f113ca314c14f4ba78d2206542e7c69123b22e9c96c89a101be066c040837126c22e542e78121068a409a5d3c69116c6063c0c889a1174e0202629c10b0a5e343a348d1d915021a440408c5313064b640c68a9a98a7476454091cd0d23476454080df07662e9c4c18691153604fc8a38371225604e489b93611592048426a8ad915ae044431e903b0f9a0c825d3c3b321711a468ec869083b3076484a495b87ea3eba314c64b0c510bb61e58ede84b315f429c91d70afa0bb44ad917f0f062a045d38acd04b22b241b88c49a40e020212cc67301be49dc3f690e51502474c12c4ba793062a0406f92070102451c1d58a9b15a602841d48fa892b715f417691d9226e2b62176c57d174e45fc4ad82ec974f15f44ad8081226e45fc0a1945115b7037c6888c5092b7050c3c180df12b6020489583b5228e4d8427c83710b9e0484816839f1732352c6a68d2b0a5e19cc68749f78d0234324add17f083906fe00281be8afb31246a0895b18a6)) (q (ReplayFast.packedGroup 6 0x2322468c64122a5230e9b888c30266002c00e8019002644dc468887110de215c42086d10e721b8443288610a3611f43f8843d080205fc3c8922891a3230c89b88cd26e214f40b088d10332235421e919d26c2200440d82d924661b8246ad19d101923468ce81991039233635f86bb12f923268ce8823118f06643fc48c5a33a1ffc0cc884e918704cc9d148c187ea13a48de9125029251b2449c19710cf066c3fe484189224b22261c53d0f4e130c9ff480f825a4a9c89f478b809a0a2a363c197033646743fe45bd832e21aa093c3ed001600743b0939f0cb2047202dc05b125a049c2de88408cd31a0440745bd832e219a224c4e90f15049e433812710ce13ec09990fb089223f4340896326c2257c27384990b7a25a402d892d228e24549d787ed21ca1c8435f853f0a5e05843d3912f021212ac0ba84471299112646185bd12d2016c496838f09f604cc1869409226e259c38590fb0cde48dc3f691390e421ae429f84990a5a219c0aa8109158219a448a81610f4e05d4224894c8cd313ec09985bd061a502400c8013210e4e9c8ce80ce8b7b13ec02d892d093e0fbc9b788fd0b7a04cc8d2912b274643ec48a896712c6103433783350e1e257c2eed2cb0c6e1f4489c944e8b7b219c093c05b125a063444941238cb212e202dc05b0246259c3638127108216f484d886702d223122dec1230a72259a093c05b024623044b3412390ce1b4c0918963001600742ee88410b7a19a4477940b023a18e409348c58312224a334c36300b5177602d836300b6048c369840d0ace155433184b511fa258c4af863700160074477812502220cbc81244b5801600749d683630249103629b84b480b7219c02d889303122104433805b112613ec8cb85dc80b723244b3812312c6016c38488c480b7219c46489670246258c33488ef122a231c4208133081a016c4af48c79192259c433812312c6231c47e86770cd223bc1f6833b2382257c3b08307273d2326334837111dd12e627a84b8918f19a447789150246258c24f83ef118e47649d684fb10ce33ac4b3810926de257c4f9870912d1231e420866911de2454433936112be231c1b88966918f16f4091896313e606243848893118b4c744b446698cd2230e9b0895e8cd300742b382df05b624540918963094a18f433488c311fa0cbc16090aa9187129400e856705be0b6c005812502460b7c252866912c618f417381ab10ce048c4b19161068a4eb442042e79ffa4e3417182e720c9203e27c90fa824744dc09141bd840606f2091c12311fa455440785550ace19ac9624123901e23bc8aa895f0016159c00e855511862104091810f065a44dc4b3866b0c824092461c80f22aa002c00e88c327162b6c44948c3901e45542b38555117719ac005801d292a049490f480f9176467440748bb9176224c0c588669177219c8ce880f11860d8c48a886722aa467440788c506e2259c47e816112be14bc8c3914912d204241cd836f117602440ba871f0ec6156ca7088d6918b4674407886726e2230e0ca884091834dac9c588928f8b19649cf45df8d0204fc87d45dd8316203a2dec3ed021204343b0895e8ae716f42b985dd0f8a177a43acf490d363d4216ac53b05a9214604b809114d11a5642886950d2e425483082311f39214642888750d3641941188fa090eb41a41188fb690a3428434d90988bcf179c882477789f21aaa34cc53d087a1eb45cf41db8c56347202dc9f302124ada029c053075e0ed41dc83bd23a24d840ed89ff1b2a36c46d28da71b560fd434c82b9005a2144571812d009a21d427c8dad06761ddc85a810f021a1c2402d8d8a90eb369c9b08dab0a5647446d283f509ca152c5d7848b012645346d448519b4e4d846d5852b23a236941fa84e50266074c27d8baf091605640498da90092453234cc1db23a2014c1d783b919de1a64571813323ae13ec28d81592952055234cc053075e0ee40ed89ff23a2369402793611b56369c1da8d95025a0cdc34c877789ca44f497e4699821a2eba33dcbb3176a0fd45dc45f7824a000c6a845d38076071406741dba6c2474402983b9077a0e040ed813303a6475c95b91d909f60ce423e848b0a3614a4084815902fe012401480370076029c00a902b019e049415c808506de0c1c181878310ea17dc33d85d31f1a3dc41128f828cf7025c04a89a28bef37346e48dc722ca372a2e9c5d30bee376c5dc8dd902c205d4890842a8bef17dc5d98dc3088a37122fbc3f50f2e1a647d645d39b82375c6e885cb89ca0a2e20083f5087a49cc8f1846483b74d848e88053076a0ee41de81db226e44ac29c92eb09c6152423e828b0ba62bcc5418ae715d22bb4575853f0d7e0584295809307ea12642e545d3832a2eec5df8bad17662ed45dc9321176e14fc096804d07ea126422fc401261a49ca145c9fd141e268c4c280771406281498a8a07025a1afc33c8161093214bc8f641dba6c2474402983b507720ef41c081db13fa283c4d1898500ee280c5028a0d025a14fc35f867902c21264297844509d2043450592fd0e721e5424591db0f421eb4503845f2249076e9b083b507720ef41c081db0515160e384833b24490a2e460828b15e62bbc541844515d90a2e460819517762eb4277833b0eed076e9b091d100a60ed41dc83bd0d1e1b4427c87390a2a146c2458c430bee) (q (ReplayFast.packedGroup 6 0x99e038806b00b614f421982671046209c41e88390ff20584299931d087a212c9b086bf108a12641fa882884cf10cc005801300da01c4035834d00b600742779361023e235c101d3610016006404e83ed003a004c0228861188e1ff41fa847f009a3c2c06d828a808b4d841f681950ffe2024022931d07ea2304086881d206617cc3788053205101c60358071057a4e22038d38905b601ac8e89361264e002c00e811f02ee049c1a6805b0ace00642aa8013092e45fc07c80fd0cc6035403883eb0766099c16e820306160b9c18788e885b7002c00e806b26c2047c093834d0ace00642aa9367013a45fc331824306de0b6c1738855031220b2187c53d0cee04bc187934312b225bc2b0894a861f14f447888ed0ac223aa03ec94d28c501ae465830f00fa049c2dc84f707da002c00e83ef0032004c253806b10ae1244900840d0cee10c44378c470b3a14b446244a78b72065c48a849103a6129a462c4e70d761c3c398c6371189129e25285670aaa48043318731032e0fb4005801d21ea212408f870f094d245647e8483108923f624881d28b7323f4035443387da002c1f7801309ee1cc424885b880d70fb400583ef002613dc39884910866465c03548fd893e0fbc27f936f11fa21c4900886f122a219247ed38511f9257e0d98208929b0c7c96548ef833201da465c12700fa0c3c465884710da4e1447748cb80fa049c0cb886c8ec30fb4005801d0ec24e7c32f811c918f065c425441782665022187c07d024e016c46588c7082e0c3c8ec886790ce208a187c86510da0fb4437870f061e24b6437886d07da159c2aa886b0cc60fd431b90c2882f0fb42b38555092e074c87c886d104621ac1a4917f10de198c3878637218a430ca2784170a1924569d787ed22721c341f6800b003a006400993c70a62448ca0d8c46918f2454463492987123492492c0bb156924568bf849703a624540cb883c922b43e40e981610a7a10f42998915032e21244928844922b065c42348c791de245446393610a6610f40b0853d03320d34022881b124b1c3c82348c7a3b2065c46348fd8332065c3fc84fb2256103447e49158332203247ec81d103601dc1c4844491df066440b48cb80fa218446581991011232e24b81d3032e20e2459c3890fd116e6035843288bb232c403407d80fa201c465807d100e049c49c805b0016159c00c855509f644ac42f8929013a24f42068481012624d4331845d0c6e12447d941e5900e062c42f407d80fa049c459893907da002c2ae8555002622b49879361106a24942dc807103ca167c0288f3e91ab22b441a407d80fa201c093805b07da10d449288d51251239608689f291ab125c49c83ed0ace155423f917f127a43e449a81e50cc618dc85f48cd8ce64922184c76106124e7a465c835032a217a462c6db227243da03ec05b00fa250442f81610d7e1cc4492885f26c224a4299843d0a7a24d40f2849910534ab4898473187da0fbc398407d824e0d3402d83ed07de01f422e873189ee1244a3b445d90be24a40498481127a24e41f6892521ae24d4187c40d0ec24e7c183845c80fb24a4900892507e21b0424f85390a4e035c02d800b0032004c42f816f00fa024c8ec91fd106a01b446580cf009a02b478142eb879e479c09f8c3885d3035c02d8563003215740098053077202b42f98603019e075418742e785ce3ff417282e905d5133626686fa861f3f5c7f1830f1f951b1e00c801302665384067818489871404340916b13d653948d041278d8e016c09388290986467440344c38a7a130c443813310be347c89b81610d7e24f429a8929087a024c368851b0a6e05fc49a80a709324f4c289878d0e5250840ba84010212249487381d28987130c89b893c89874dc447d80ab29361cc43c8872d02c61aec494843d090214c42614829824e13e48eb81d30a36124c414888f10ca46749ce4829a33a016c09384f903a6475c28d84931052126421e847d0a5247649b8853d0016007400c8013013a231442793cd0ffe058435d80930a261ecc394878502ea44c408483f521ce222a462d39b02c6126421e853d0016007400c80130d764aac9e987950e5a210446280ab0316526c42b48c587da1ff440483f50daa4bf40b98fae90534d84005801d0032004c6238897233a062c16c44938032004c8fd813324f20ee40bf80f3019d049e27c86c700b6002c00e80190026231446a812711ca20a42498897188e1ce498e912b0bbe11f446689730da223fc28d819500ee4c3c790894326a6236a249c8e50a56126402d88c50d8e2354414843d09f214f4005801d0032004c895873911de213c9e68161021a1aec3d89145032a4bf43ff8493111523be02d86c7118a235439c847d09f244ac4728829001600741f6801900264c742ef88cd11de215c438839b233a21043fe806d10c20fd4026935300a63cea477c4f922564c74466852b093210f429e8161021a1ec48a292fd233a21040ca8808905310f409384f90a7a2114411882702c24c7489585df119a212c41793d30cf21fb477094e11051239641e919d11af21940ca880c91ab20d442f919d032a201a462d19d2711230e0c987fc8d8f230c46286c711aa063441148d5918623140c9818d03a6125c3fe48c98a6e475a36ac53109320fd427292ab0efe1e5422986d50951230e363805b1186) (ReplayFast.packedGroup 6 0x1d8408f885b106245fc0228912861f080c03582dd1062065c42d407185ba01ac036807104060c3c490885b10621a3c0058567003a155448e870926c2245c331811f0c6e043481d430f90b620c498e8197121d0b7603891470aba135c8cb8071040605a416e801900261174187934085bb01b410180710b06157426b816905ba152c9b084970ac60f7c2b085bd1126212466e88228b7b16f4422458380e2157426f92668abb01c48d2855c8ac70d2419a882e8abb01c40b482dd040601b4347940909c613c42ae919321a620d449e88fb126a25041c085828abb01b43478071281213c427b84e302d20b74101805b210e434c1c0855d0e1e158c47f882f12160d24912456387020f7c2b083350e1e002c00e8019002648944228197188d157629e884912de241c4719089129625f424c812d0be610043d287ef1b45080e038806d0d1e04cc101855d09f61a722aec0712392080e038813300da1a3c03585630ace155427d90fb0cde1b644878203225623dc42d891d081a0cd429a870f122e198c973846909ce18dc08491bf221e475c28d817f122600dc2288fc0840701ac03686d9121e04cc27d90fb0d1e016c2b3855d12421a34895891d081a244c48b86f90a8a11f424b84911006244410190d68df330bc1c08d248db313ec34784930d8f146c8eb46a58cee04b43d0469da28e5022332c5f307261be22dcc7a1025206022b0c941118e21c224fc6370db1035693384df234901c606a88a3109e14e40388887032e475c41340d580e2221c036868f0da60354206884f032e209a06ac06d00e2221c03588830016127c00e83ef0032004c44b884f032e209c27d80d5066a0d1c19f887f10e621f49b78b9b115621e40f2c3931a4903560388887112e01b4387806b1106213c0cb882709f618dc27386d30ace1a3c2aa86630016007400c855d00260474455937d10fe504c3eb8773078e035443c81d51fee0e2c83f825507cd047631b870f0ce62534139407180e2225c08e88a323b21d8208ec071112e0fb49cf806b110601b434785670aaa1b4c1b1866480e3213c035888300da016c447807103ca0472174c6371f790796a0691bd0c6e043445191d9104d01c62f693eb115601c408ed1d1111501c623f84010bda10f429785f310f20a9c038811106c621f2038d24724d61a92036c06b07da002c2b3801d0aaa01c4036811d110607944278841111e222c89b88a322aa225c1fa836310fa04943358641022240c20b8d1250f1a1e04299843d0a7a0fd48de93d302e211520f2c06d023a01c48ce884f0ffe0664443411d83ca1584038811d0a6e14e417493890ace15541b188ba823b01c48ce811c83cb1b44038411d823a0792174c07100d6216c0c5919d10050b761f8849f0a724dea16cc52d11a10476038818d233a230a036c06d0ac20472101c85b0126244a08ec20300d604740cc885a823b080c08e819910cd080e0358803023a1fe40cb87fc80db1584038806d10be201c035890f023a065441a406d908201ac02d800b003a0064009873922aa11f403687fd10b621944308c4704ce4dac27280a70f16208a036d155263a002c27c88410bbe05dc035805b0ace007400982d91226200c49088f905ba244448b82e909ca20c4036811f04050b6636885290e7211f48aa84f92256210402d85670aaa4dac8ca83630cd61aac2ce82d9107a20e44248845105a190435442d985b2042c08688f085b306544068809285a0b622b0d19d00e1129e33e8c3e882f234c1fa88ce85d34dc417486c686a30a9ca7341278cfa0d42038c127115a01c2093c05b00e221b44aa849723a24d844a3847f108e0fb4005801d12d6047c08691e480e3205c0938071108d099e0b49340824f205c09393911135049e035891b023b006400987cb078a033a038c19510d901ae133938b04ce01c4093889b23b201c4093806b04ce52c44bd86bf00b614f400585630ace00742ae8555108e21b40b08371023a43240858373117e4d9c4aa843d0a664d8c04b871f1db61eb2133c12700e221b41338417108e129c1888195102d129e423886d07da002c00e853712d6047c4aa810d20660fd48e88946882f01ac093807110da475c27d851b03a6124c24b93931135099e9b0812700e225dc436806b00b625ac24c853502c21aec29e8267108e04348e889550d3a251a133d1d709f6099c8e881d312aa226c4a3847d087a1b52187d4e1019d099e28d9317082d01c6035812700e213ec0e9936123ae474424b851b04ce0c3c43580770316225c249d31d082f45bc20b430f80d6475c28d81d308fa4d848ec84fb024e016c24993ad094e0c3c98e8416894f016c21e8567024e155433183ed0ac2062c404881b07ea18dc36a90c28927016c21e847d00d6049c0848493061e129c2b0c86110de1b5449644a7887a062c404881b0daa27ca187c84f0ffe222c39288a284cf01ac406886523ae146c0e984fb0926062c447407180d6049c02d800b0ace00742aa807104ce4c3c188849722fe4d8428d85290a96198c08f84d705b60c3c432888f12a22564086931d13e61c244ae430f861e225c4a1896f263a4c7c8b781810d7625cc46d92f508670e04924430f887a14f424c830b1296218435d88b902c24fd2185c3ed08fe0fd485f902f0c6e043443742db87da20f441c8849108a11fc31b83f5217d)))) (q (q (ReplayFast.packedGroup 6 0x4c4338c6918ea2a7c63b833b0c6e043481240138d9a1b2416b86c10aa6004c17381ab027606240a08639268620bc588811122c227cc0fb869b0b4e40da0a0cb1316aa0b040888641203504ee2a98a5902762abc556933d154104ee085901b204a0d1482c401383460b9c009400790920edc0d48006802720ac0c4887a800f1a2442483b70d921b34003814100ea46242fc801310920edc36086cd0555004e0e8813a800f148403a801310da1464188800690db14648d54867862220b60c481b58316261a003c849076e1a2436486cd29ba1a2442483b70d921b3409d918922ea17e403a87490d82003c00381d1105a0ae48f781b506f921860ca89c090bf06544e8450d8a1a4712171d06705c6417a42dc11102162cba002c00523d121660ca8a2690ab3cd40ca858383162a9223dc18b149d0c9e2cc832687df1b341f786c106f10fbe1ce83ef03121b3428c931d062206544e243ef8d9a14643a4885506224cc2009c3ef0016160c00985fd08f5215698e8aa2905b01d42d381d0873b215428c91d7073a1b4454a439d90aa1b34416851923ae2a24542931d14fe0eec360868f0c724d0c54383b700ea0c44a2b8a8312fe0344875839d1fd24d842a9482d905a21543a48a8a85570fac155837c90ab534c42a882d178a146498e8b670622063c4d2485590924c7442a40018e26000242ac6c126c2154c0a1812110aa21642ba8b7490b3146418885752941215628c8b77031e0c444da48498d821b341bc4841821e2ff235bc2b307d515d61a2810f0c7a4092246c57523410eee35b86c107761d2454b86cd105a300498e884916f2063c4db43bb8d821adc3a48a970d9a2fcc4168c01108214641db83bb077a2f8c5de8b7929a630a43af818f015e15244db848d183d1ade3a486b68dfb062c52846b790b21bf48c488550d6e210436085190da24d84090855310b60d141968e3e90b7042c0c48a592049216642a86b7105a1b0442bc1891951215636086cd263a0de235bc6fd108220b43608b330d6e4c7455846b78d821b3459286b70a32462458a905b0da22d6a37ec6fd105a1b0428c885523ae2cca42ac5190d6e1b042f686fd23ae4c74558818b0a924d848d5899908fa12345ab8b3f169205c45a846fd90aa1bf436086cd10920de242ac6c10d9a14642a3837926360654425c18913a5210641686c11bee210498e8c7890831b045e88749108121261f582b106f9211e0c58a209083062458245758aea1aca083c43726e2041a41ec9d702a520e629a816121b64712418c197156120b636686c1278920a61df858c87ef14048d0422187f208841fb426d84da527a413c6bb02c2517c1aa44298852199a411c369010109c62cb827103a9207632086391af9206e69886371a5d203630a86b290131454268854690072e049ba8227211d20065c09096846320041188235044e412a400c8011ee608947c44801845208cc7b647f983163332065c7f91d0500661a383351865004e009801901951ffe27291b28ffb042497e47f989363b0a3c5ca790e1629ea3bbc70f25cd1d8673b83f51d1d1a7ea3280a928e915561fb92a31e4d105e04b8fae880718dca2143f180160fbc1f8848b08e617b4a2b88e70aaa1ce42e890f911be238c46d86730e121a7427386370a5a1fb43f790e50f6e12a434f859d0806105a2b0c387145d1576384856084ab14b42ae40e981d20952130c53104c11aa629586a88e4b13a490e46b589e21ad2012c23100491be633e87768db313a48ae469d8e1249422e8c53925d5022e045942a8b7b022c2e84591a6e6002a2c1d3770015159e9bc94448ac7220496345618a62492a2aec4e7237d13d627a92bc89ff13aca3944b989de356a25ac70f23451226387916c88bb14ac92343ed8a5a354a185c06726ad0b7655c8cf285b714dc24441f58de607be8d3929883c716440ff94e3236d077e33f85911e550766583810d17a5075e0ec81d71ffe077c0f1905083b30764a6c81e703de41ca0ecd03f207a07d482041d783ae07740ec42218aa2001411042618902494a12bc4ff00c301840a9425581ce038c7c84203840608cc11b8f791f2a09847a34203840641d485182611fa5080e1188f7d04ae3eea08fc11f04aa080c06f904504ae41aa12ad03d20aa09847e24203846a3dac12b8f74823f414c82182551f8d01b609f934480d703cc4db405b994a18dc65340458a0249e2005c0450016016c0c6818b03122354403405b840601b434785670aaa016c33185370622159c101855500da1a3c02d8663081a01149c3800a80b7002c101806b008a01b402d853d07da4e7c0c5818923a2047c16d84972712202403b880d096a100427584990c6e510c40093c30f290b6e1f6939f03a60b6a08fc81b115a2122005c20300d60114036805b05ba219418591d110c2208c347800b0ace007400c855500264e2424b90f90cc6047c623430b90ca21bc347800b003a0064009840d0616311c25a88590cee04bc18791d110c10c3e27384990a7a10047c3430b87da18ac31c863710aa12e443542dd90be080c022806d1a0e21ba101d38b008901c626a919880d701b4347806b00b6002c2b3801d0aaa4744488807126c245fc24b89171226198c0e982db023f047c1854071808a01ac401818b10b50116035805b04060b74038830f121e14e48d5800b003a) (ReplayFast.packedGroup 6 0x530a42dc18b199d21066139203184520be5ba8aad199e333492a8cca903b063c0c58a92824b4d2c64340c1827203040c2400f824a003c0e8481b8cf2200a406c39b07063a423ffc76323510c068e585b30a02168c18047c78d7e1aec76a46cd870a0e7c74845c5872e190a2c6cb1126762c02261c00725010c06261830083970efc0b582c90395049628085a3251a04922acc38f0726366a092c1d10b8a000c092815685a304dc2c682d08aa33a3c7468db71d0a3a44284c5f30d390f26064800a864b325c0c48b2083fb06246524187827e0ed43408325030e45bc0b2818506e20fac3e681fc83eb489ca6140878d9a021a0f9c3c91976206c75e81f50a12475c0e9851b23a2125c2458e9900ee3acc0f98e7d0e161c3c75f88131d7507ce1e48cbb026605fc05381f31c5e4c749b5839d1d7e395c2f9867903de3b82284c1f5079232ec40d8ebd168a142473e931d1d7e1c2475d919d0ffd137e0c084df101a0faa284c1f510363af43878ebb233a156403b41f5879232ec0fa807726aa0c44987919d092e3acc28d8e991d76074c2a58c13080213ac5a284d7030205fc1c080a70176371c28481971cf914261e48cbb10363af498e916f1d7e4bd471786b90be649bc2848d2683eb1f1c40d8ebd079232ec2a88e7d263a3afc35c91d11d3207cc0e9869b1c5e122c02986791d6617cc05681f487930f2440e807687930f244568b44903b062c609481ba3b245fc3ffc0770f8f2d142acc19518250f260c48c12810f05a41e49267010e437a285c17900ed07ce4a78951087239f427d8edf079e3afc0f9912b1d7910e627d82e5a52a1f1c01493ac83e70b940f98dc685cb1ffc96c843883e707cc65d846b05ca3aea0f9c1f30ffd10e665d818d18250b968ce87fe83e70b942f685f303e63aca172c951129e304c0cb8b4509f60b9413d850b1b8e02eca5784388a1713ec1418d090653018c93c42e59826065c5a2870b0d72156437b87f524161c2c35c85590dee1fb489c91b509f625444a7881b05ca304c72b8199228e01dc71791c7065237fa172c4fb12a2253c2a28529182645e40cc850b00ee0b948e38dfe903713ec4a8894f295e1ffe2a880768ab30e041c4911f1cad15460cc8c128a4f098490a94348a4706540c4807726aa333a1afc189199d0d766168cd503122d7a045c35f06ba022c29343b789f60eda24ac81d103511e642d8841151511de07d802701f109be896919e83cf037c0f382c683e702f4247847708f2148ca4541e9a302442a046c5170a3602320f3c1e720ce415c0f98f2883cf07a479c81e71e6507a60f681e880ff0dc403f8b94847b1874137823d01f111d629587fe85e3500458d40a3802e028a173c53d28210b8e1718ffa84371b941154203891e11d20f5c49523b9078e08891d303ab438c9b14013a2fe004a0dfc2f1105d047e0f18322802701fc2a8801306e207aa03fc01306e2080a006d3e3203233b413682e70b8e417403f821b037e156400681d5023d080e5b391d9150a063c439411f8406047a180c501234204dc8b58301030d21e6088852f26fe474a436c72102e920be417904c80db071c03641eba3b207aa2a8c1950312004c1b8917f1381004e2a883712962476489b801300a60ee44368879225613c429c91ab25d645fc0ca8a1b00ee288c50b8a190be6230243cc3710aa252c48ec913700260ee4436805304220fa41da836706e62f3c5e0833b2256135c0449081050221ce8bf89a48027004c1f5486d950a2c1c56f8b030d7e0e7c3218673236a1fb477085d115fd004e8ec855106ce0dcc1b894e1296214e489584f103061524090949f01ea21b45428987160e2b7c0488211073e3e14975801290db21cc4368bd310e30654511486d84220e7c438886c90e72eac0ca89fa90e3052c845422b846208aa437c1611005022610d949f011205fa401c6bf04220e7ca2392768aa30d9c1b88bc30a72476457b81950622284a29dc39b074e31aa16ac53b0b0a53d416a422f8222042c5ac421d843a089c1179012843b3d6c1148f62837f087410d8551037d20064018800845708ac4378237147d21be7b7822d1f010bce1798d8b07363622179c39f074a378a178d383209208a483142e3905608a480042e185c20b8c80242efa0da0bcc17782f120090bce81382f320cd21b6108839f201907e60fc919a90cf08b4809482fa7024202415d00f201208cc7fc47c3887a11723b6c39b088901c6038912a8e9314d49d046cb8d724e849d5469b8d8e47ea313c67d000e1c022fbc0ad248515c62b887c2820b04cc08291fa8b7b0cbc906408398b2020a2d3c55b0ac31db43cf45218bb61b7a22cc47308ea17b405390d90df50b5e16b949d0c4e525200ac0150bed0fbe27d9278877b1ae41ddc6e1228250d21dbc13302a50e7602991fa845708c4829908504563e4a1c3c52d0d721c2c1a486730c6e483c965421f87d240620b6c21f0b7a08740b6852685cf4f8c4e7821c85570e1c2b082ab072e0e8c64742ab9c2e31fa043c4d9010d0a5614183e683e34e7c8849210810b021406741b18ade07c40d841f78a1e14448c8845883d720b454f414189e24d62003c8490d821b3400383bd07d60acc1be409f8d921b2c8ba934e8027027c001840a800f4d840038749073a0eec1f7812129a6004a09dc1eb0529004e36085190aa6)) (q (ReplayFast.packedGroup 6 0x7cc21e80770142313c526877f23b61eb438d80e11db9148ea5e81d2891f0c940e9849700ee122c23e84fb0a8e14648e881f3222a53543fc86bb0a46062c6588cc3190e10f405683970e361e348da85c52352037c1b78c74817f123c05f412591760c940f9858f23a2074c23e8497091601dc2b182a71e62062c0f9807701261afc375853f0a66330c21e8c87024a4cec3f68c750f4e0dbc0508ee28b1f22ec19281f3098a01dc27d91d10a8e074c28c847d0916158c8e7885a8ac701dc06887f90a661aec291818b1962330c29e843d015a3bb2291c18b18c11316456832488b306cc2b143ada282480a192c1f3064a0eb48e88c0908b227a41339193184a029c26b854b08fa125c2458077183610f438d878d06ca1e041308ba288b30c941d691d118124c7461381f317de1afc22c8bb9073e131461291370ba2148a262c1f3064a0eb48e88c09263a309c5f786bf08b22ee41cf858f00ee12145498531098a306c24592eb2732146c611916f0e122f7c19d90b6898b07cc19283ad23a2302498e8c2717de1afc22c8bb9073e163c03b84850a7e10f40568c4d24921c6c5ef84c50f1a45bc0ae87a68b1f46749aa85239846233460d4459a9c20eb61928b75075a45fc43d43ad864a2dd461283ad17de116443d44b9a56a122c60d4459864a2a4c15e919d0a46308c61386730e12539c5dc947b0fde1edc25c836317990eb61928b7510f60c945ba8163184a2a4c09581f30622125c8ce91d10a96145c28c8c231812134c26a83ad184e515c8e787010dfe306ca2d8bb9070217b42c743ad82c61aec2988541074219cc215870908b21fb460d945b087a214a192c1f3064a20bc1d68169075e27a4133818123a22d5c05384d71676152c23e8497091601dc5a6843d0e361e343c0836504c22b5a1d6c82f064a07cc556887b02be45fc18882bd092e46749878b570a2e148c2a58b5516762d6426986730d720fac1c083ab075a2c44576812f189a11645a6482f864a20bc0b483af0302135c2a58497298520be69f94c3064a0af48ce852303120d8c41747a3999a333c6588cc318c2345464346459bb2376c3848dd68b1b000c8ad40ed875e434c26b82670a9603d40764487890e152a291c3b107d50c96192917f00ee21f40f983250b1a14e497591ab226e4c742918b3b16b22d545a686bf0ce653844618aec8b1b0c948bf80771106148e69f832583e60c9498e852316ae399c3e394c30622146c8b78e3b263a3b549aa930f1e423b247548c4d1bb1148e192931d0b1a148c5908e690e1223147324523a3a24c740f986bb0a462d6459d870916aa13e439c86d12732146c5a6916f1622313402984de8a4707cc29188c50e121aec0f994c323a23a9c9aa83111d8e146c8b78f211c7231346eb4523918a474498e8eab0a463b2c23f843d0a7a100435d81610a663b4ca6191d1263a3aac2768311092e146c8b792f51c7a04b41afc33b0f450c96443858d064a19141af487d832a2c821afc70910fd0c9645d81f3064a0d7c322d19d00ee2314322481d856618621afc87d0622125c98785190a9613541af8aad16b22ceca2b9405222a1c0437f8b4d15da2c441c085ed080211fc057899486bf0d7c24b854b09c60c4428c930f28ae445445f86bb0a6614f421e81891996321c658812d067619dc200847f0f473be479b464583162ab22c6c1f3103a4c748e8858d16ae399c76a8ea90f8e530c8ce935506223b44764851b0ce610f4200847f1e42118c2f98dd88b1b20743d1858d0da2146c8b79399233a1ae48e881f329862cec5a68b11189a234a2c6c1f311961634a618b208b1b01dc35c81f329862d543228b110b1a224c46346458ce6474459d8485076a30bc9758b4d087a1914469d4e115d9232e35c91d126aa0c4424b851b0a9645bc26b84e302fe0604053838100a6232c70d8e4f11a3313472f48cb8d7214cc0b0929d08da38dc7638d750b7a0dbc703446d8a7e10f42f9817d0fda11b43f847a3903a474498e81f30a662d647348eab02c21aec2918ecb0a7a10f4200847f2986467476991d1263a3aac2768311092e146c77f916f0f4e38f497a812d0f45230e1cf9248903b230c556881d233a21ea40ec8c3155a15045ab8b210d7622ec0f9853316aa232c588812f0cee0e6440e91d100ee2cec18884970a2e14642a584d309aa23445ac920308b21fcc5a6843d08fe3bfc3d748d1a8ae473c37f8b4d15da17b4467c47f0b1d232e5ab81f3103a01dc1888519222a2d64339920325aa1fb4971913916024f94463c36f15ad22ae1b788aa9187230c462d19d2985230e0f98533032a062443f8077192e333435d88c3199e23140928c870fda1ed489c859d0dba0af424b8ce6918b21fc0c488c3199e19cc4178ccd192e065403b88bb057a0dbc1f58c4f0766072463048c38312333464b86bb10fe13bc0ca8077117607cc299930f1962230c643812d0cee125ca2b8cc30a7a10f423f84011dfe3cda461c195260a01da45fc189198522ee0af8161192d22ae003911491271aec9f287dd0ec6457c2e2913f15da53245ac455b8a6a05844ee855a911f014c0c1488b82c61afc1d0845883df3b842f980ad03dd027e04f93a8905f20bc63a487d90fa01da443cccd03122d5a21cc3b5035210e2441c81d155921fe99b8b5490fb20740ca8aac90f7207403b4873a5b2) (q (ReplayFast.packedGroup 6 0x1ee43aa874f098212fc86841c98a3605fa0e0cab10316266209ec199027906be0cb819f8332266209ec18d1301049632993b2818f0f4434d40c38186031c00f4099813204f40d7832481f31b4c1b68258813304f4092819f027a02640d780f901aa2d6207cc0f90382451c58841c18ce614d45768393228618e4580870d246e1fd43b986b9061a0cd41f3819904f60a0c13f807703e62afc56b935503662d349248b3b0b6a019e03392a1080a08220cfc13d024a04f404c8045033e06bc59080f902c214d438786bb28ae2d3429e819923a201dc0f98b3b092e0c448cb843d08fe146c26b8eff02fe1ecc05387910e3506be0cb813c833f065c0cf80f981f22d5a0cfc19716422d6435f816115da0e4c9d787ed236a0d543f9870d0ce614d45908aed16b205844018ad70d7e0e4c29f819900ee125c9aa82b5169a07cc236843d2492029c128825b0f5e2cec9df8ef3033e0c6c1ea413d808a2cbc0fe813d008a2cbc69f80d5008a391c0b0813d165e3a3c29a94c3008a391c74786bb28ae3a1429e8e8d165e13bc24b8311261e488c73981f31c4a100421e847f025a19dc1af413d813201147468b2f027a34fc02294c31d223a3474792551be61ae438484ef1b6e4d548a38e850aa238943f687ef074a04b419d91390eba1ef43f494931a0216740e082bb03e6313491e8e73042a019c4af413d808a2cbc69f8e911c8e1afc6db86cd02c219cc74785350e12072492a842b0fda1fbc8da91390eba0d548bc862d0c6a04f409f94c326aa3a140cf8e73249207ca0cfd0ef0a3607cc0bf80a708d904f66db8e47042637cc04086cd1d2224cc49783d51c4a04b419d8f2d0f6a524c6808589049a0abc0d98713209e1cf40d74105812601da04cc099020a1c0c1954099813204141928197020902660828125020a026407cd17f11dd026608284c5020a026496c88ee8133065c421884516b22d5c5908b110a7e1c341c785350d721b840b083350fda1fbc3f987f5033246d489c875d0ee601dc1aa8ac107ce125c9aa80bb055208a45a680fb08ee03e456b809903e604f421e817f0f5e059426384bb00ba524c3f481e1157d04160cf87030209067e022819f1d1a3a443848e8f1a7e2cba0cfc0451d1a2cbc2c781050c3a38940fa833b025a011474886730a7e391c89f880d25c21afc3da87ed0fde1d741898317058a34fc2c49139236a15b40228e4702c224cc497824b1d1e14d436e83550b7e1c4c3a58745032a01dc9aa80bb05523a143638571033e0a4c21e8ee90f4d1b1e91e81f28c3b01144398b2e8b1f1c0c0fe451f89f60f3c6178acf24d2345c877851f0b2a4dba267c0ad253101560d9928500c60154a338113013603da262d22711dd041602281048733530c5974105820a3292195c197064b06345564125832e2d52082c189165d01161958045024a2dd4192936b17de21ac4348105076a461c6138bdf0cf21afc262432b808a0c941cc804518460c940928b7526d62fbc35d832b17be19dc262c325008a04945ba936b03e64c748e88c27260e1a6c0e98c0900a6122c9248c1a87334764612432b808a0c940928b7510d610e2092c32523b2011419281f3184a04941cc913b0656309c5ef86b923a24e641a88c090973306c6268bb887330e6409284c500ee0114612854102ee308c3848c2723a20d8ca2b91171ab2498c25c8c09179a154c60d80d117be19bc3c884eb0c7202ac2008eeb025e133a1ccc04507322f7c612858f184e455c3f887910973131403b8045064a07cc8e881d3097230222c7c04507322f7c09284c500ee05dc1d88d5927d62ee42fe92d28733049419283630c3904962628077008a07cc5f7812507322f7c8e893991812306c05592b524be526a1ccc04517de04941808324824b131403b8045184a308c2c78bdf025e19dc0928709184e4744a2b8c0914ee306a092c045184a308c2c78bdf26862f341cc816303e6049442087ed22724f941b78ba2824b01140f994d506de04922c7c04518463094192858f0e121e4c613458f808a308c0f98c250a62163c42087ed22724f948c68ba306de2f322c7c163008a30940f9807511562ee4a0a8ba2824b2ee494e8ba2808b0c948ec8325008a4dac0f991d103a6122c24b80770b1e1874363835102491b1e02283b127d6191630783ea8c3b074c24b91d109f60eac9d683eb252a0ae401487bf00dd163e1b18044824b062c3d1404583e60c940928045122e476498e91d103a610e434d8e671cd2393c2458e1b00a61ae44684045864a4764022448f8bce1872022c325024a04cc2479149008a00a4a7091d103a61b4424b93990a3605fc00a803b00de0c1c062448f864a0494099931d091e475c28d817f03a6122c8e884fb03e6148c32288ad00ee024c95b81590052005401b803b06de021403780df0572158e10882811f01123e0f98325024a4c7424785230f8e04cc4568077012613ec0e992b723ae056434d848b0a36014c0bf8015006e00ec1b780851f16084469e8d75042a31346c0452384961b1c1ce448f864a04941da8c2f23ad049619291d9064a04942918c96824b0c940e9849700ee1fe445d8125091e1f1c0f9832503a6125c03b8093091611f48e885330a46333c6588cc30a7e1c2421e8ccb0fc21e8c64382a70ac60dbc63a82d723f20b043b4876b0f221ebc77a871a8ac7) (ReplayFast.packedGroup 6 0x290453282ed0d72058451886e10fda1e9c173843b14da032430046cd89f6249424b93bc8777003c0c68199032e08644cb8aaf16464d540b086bf07122d3c3668aef077605f2366c00f0332065c4cb8219031a2abc9aa8b4f16461afc0b08b5b25b22c4c37083bb8fda0b9c5a341698332065c007816923b20c2e8bf899682d306340cc800f0dba05a41858a7882d3003c10c86cd04f213ec0c681990d7205a44e88497197a0aec2a28515077650d41b48c5087771ae43ee915f22b248dc644866f059204dc2b6416982d605a48a387cb06d2086435c8199001e004437c8a6514620eec4fa46f989f64d5419493b513be41ec00f855f0aca240446e8953117a028c4b086038c06070c04b85f31efd09e61c0911f04f11b76366818d0332065c10c800f132e2abc5778b5b26aa0e4c35c8b4f02fa1fb489c86dd06d22b6236ed435168d1b360c68199032e086400786c709f60f1444d889913a2334435c8cbd092e151428c851b0396322437087ed227250d41b494ea8d8f265c9138aae88b3003c22c4653864a334230ac219001e1ae4224832507262bba2ccd15f246d12be1c983891b59116663b8cd104f20c92185c16b19a225d43e580b5816a007a102d28502260aa40319467040a12bc07d800b01650aee22c80630576519c961924f01f5007e099916926aa002c00f4219801e00441ef8197033206345ae8a7b19a608649aa8ecf09f61294709849722fe3b5c2a98641061511de1e887dc8617032c0998155242e11da12dc06305760c2c21a85b504b511de2528eaf299e0fd423f90be843313ec4bc897b238d072e16483bf0432072a1e8c53d2525007e4eb801f022a0eda13cc393072a318a0abc389072a326201fc15f02c23262007c011007e16641e88157031a1404895800e83cf118437d400f894a079c007827883cf46740cc847713a5003e4fb8d230a02168c09b868106420c8c1df800e82af0f442cc803f00220f7c0ab81e7031a09e20f3c5010b46194c1ba81e723ed09e68ce87e107be0f5c148827904de1c2c85983310332270a13cc52f04de09e468680c50cde18ac8a141578b320f4401f818d02ad09be0cc89d282af14041378681086e04dc25382c926e227dc1fb8f2f0646444c183815684df48648ce836b0a5e066439c89c313a627244e5847d03b6454a0f3d3b10a72122c30886150d8a002c0f3826e87a3004401f919d03320f42250c3bf064612840234599807e065c8ce813c833f0e4c2cc403f833e476401f462d8c5a38741c28da08c6b3e2c7bb822d1f7d18b61c583831b61188e1c9838f13f903c60e1828302660554078906e807f067c008803e8ba704cc8eb851b02fe074c24591d1233a172e00a83b70b8f4a3c2e9403f8266475c28d817f014e47ec1c0851503a6122c23e91d1233a14048a485a324f2012401f803b09c240ac33780c50c56066429785c72286299c52e85cb14dd171e5348a5f0b9629c2255c5e70491108e5068a3314de19e4332419f89f244ac0cf432b89ca0fd408890e1248a12aa0cfc011033e065c2119219233a0cac0cc87390da230bc9cc89991322263c4c9847d07961ae40b885f313090cae2e38199273226244cc84c513261b8435c81610655108e8ce8422833f451c0cf45bf89ca4b020cfc197033e16fa30ec199130d067e90c919d0b8e067c29f919d09321ae40cc93991312263c4c986e10cf2139462684010fde26143d28129210d18361b480a08b8f06644c845bf832e467400884228b5b0e2419240bd817a1f2a2ccc3df071e188c62b458f8d021d022b8c1cd157515b602383228ad30424897455799220fd46494551972631c22a7c19716bd131e0c689c4898b065c4c5441f8ef6107a253c137105111de4e182d91381011e2708599008d108e0cc899a880b06640cb899a87a306344ea41d9822207621e7c6bf02c244fc99d87ed1c060b9c705435f82fa0cae17387ec864b1c2c2978641291a4b0218dc393071e2b8218bd2fb09590a4e34081371a460c82104c3690af900460088209033206348ec88ad05262742189c40108fe476c91842c582c229aa149d1c90266290453c81610d76515c0e991d723a229b4532847d0a36296c21e82e71f4e05fa128c3f5196508fe2a785ad041908a625286d30c824fa2104c011032e08240088229020f2d6c8bf81068453004406a8b230d760044a2b8b4f033247444cb8b47167a0c448cb847f02e2146426a93128413063455741078332265a066c689079e4db2037c23f0b8d00461ef84a50cfa08a4a4788ad041203344249281020e155c2b484372832004437c866b2762183c12840118012005c0d381a30022212494085b1042601ba083c2290cfa041c7954027804e071404e4279833226ea083d2f70016204439c40cda5ee002c456948f0cfa1f4c90c8f2b0022005c00481a3034e084c066806f094e4a04083851904f21854926406f8c1a01ba128c6e506da079e0d381a323e6028c115406f813a01bc115824903cd08a61ef822904a107862978987131207844c5425b880a351a128c849049b4a0427c92870c161ce2114c19725ee002c27c921927664a1c3ef862b0b3a20fc41d86a9106d084e3088605252e49320f0c11103c1041e33e8705020e0f4a104c5010cfa04cc40981d323ae1454270842324b507f600a83b683eb012488841e18582)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31ea185c70f13362bcc58b92f305060cd412a8ac507e610d49fe40f1833a003c387863703320c3418584fb228e04dc4ea80f109360c9e1a38d5d16fa32da185d14703910afe15f82df066a504c3eb877307ce0e041c5911f18cd0b7e51a8c8d1bd624243e5816b01690afe5798b17066a0e2c139d0f12825073633b81cc83c3003c0cb92f3162e2c9c0e6c33500f907260cb8ab2833b4d841fd8590817305ac00f4025831a02e401240f1987a220464640b98332003c19f82df26c20fec1ef870d0ce6193403b8099092e45fc27d81f30a8a14cc28c851b01720e346669153241a4f441398c8709d60e041c983890fc604dc6588c61192e1d4c032832702a60afc18540b989f6151428d81f30ce61c340999355124a47ec0bf8381014e4f447648dd9087a17cc1518d271d520ffc881806507f9009601291d903c1009601280b8817b07248eb40b987be0b7c1bc4025801e4d840cc81e1017a140427391d321ca1f4401288ad13a61c3c3e48cd71385009600783fb26c206640f0850123a645143f1879f0e520cfc8b0819d022214bc1ad82df0aa633544ea88a9092e1c3c97380b90912126c35086750ce2176c2ec85d70a2231542a68175056a1cdc2278025213d02f6007819903c20cfc8e49147017a04444568a7d26061dda05ec7cb014e0f148a391c909f60664007833f26c20fec03b8ed51c7a02f424b849b0e1e3b2c2a2851501e2096c75584eb064a1b9c3e440f19bb638f44b881332812344c0e680f086b70b7c45689e283c3066433f835b032e07848bf813483c314e4007936107f6026431e833f05be0f949108549092e07821f2d17f13350d6e33f86d3001e4d841fd809909ce14bc088863d067e1d5415f916103560b7c090902506da1b9412c82e10b9e0f94116901f06b6402a33fc00f26c20fec04c81110c7a0cfc16f866182424fa2326c52f0222365a018d2650d69001627885370062027400282da80fb14b403e451f871a298a021c51f0085061e8a38186891b1a04246411d823a003a0d8c52d0c9901fe1b9807e8047008c0d846558a5e1c92012c56f004917f60228bfc87f71a3c1fd456b8bf217d42fe800b0ad5194e94185f50bf2525c005912c803b00749ef45078a62141a03ec70f00f911a62968468887f19fc21f449f89de1a9205cc49f017105c623f81708c9b1c3ca3146478676351230ac47f21ad0e36347838c896f043c687415b866a0d2455041198a6e12dc3268661023213c424e8137059206a48f8910d02b61fac01e871c8c1b431ca2c4609948a0a1c6d8436187260e2457143279a320d820adc15b0d160c9a300c5352246471464e4585831a2a8a184c5850611178e9b088ad013116b65918b0326762d722d4cc63015a3312151c5f3054619922cdc1170181003e00783fb26c2164604c81990a0322b403b44f3892e2742267c13707960302257c5f3099d00ce018803304910c9621e832488b304cc8b4883c8897182430985908813178c8d6940287f7003c0cc919d07c74d8403b43538cfa0d4c32c864722ea130a1ecc5d508a50eee1418c3682b71b3c0ad856a82fb1aec8d441238a02196408c812302a2487c0be435389e619542d486aa864b11fc38d430b82120bda17ec76323f109e63068fa282fb0fec35841578be60a8c0be41078d02446a008cdef238a3852007c0b9001e00440cb819902ae1c2c08391d90433074c24b8a78820f02e4008800f032e06640ab870b020d055e53d88ad16b904f624b80bb0622146c2a584d702fd04d60cb813c8173003c10c8199031a02e416f813504f213ec0ab84af064a44ac22c8ddd1cd63b0453c935502c21afc1af8ecc82af09e427d81350172066410c800f2256055c3668a790b5a29020abc1350172063410c800f02ae194a13cc135017206640cb8219001e265c5918389064a45fc5ad41358172066410c800f026a13ec17e8279064a0c2c8958a78861702e410c800f026a0bf413c832502220b7c0c6830b22fe1162185d35522fe3b046ee8ecd0be646f490b8eac85fb04d427d80b902220b7c0c681990432003c29784a507be0f144e88cbd22fe125c154855314b233442a286b921fa0c9436d851509ca0f8c3f28cb3202a427c3ce91010dc612c422590a4826b02e40c68199032e003c363830b0c2a2d6a05cc18d0332065c10c800f0172287c47a88f318ee2c0c69b935509f604d4704416982c21afc1af41359b2217cc700813302aa04248de92171bf502e60b480b923b202e40cc8197001e0c2a05cc18d03320864007801107be0eec27d8135095e0d4c4e8803f19a2318c64c83d9092e1ae465e82bb0a8a0d7c94e89df0a2e33146288283081202e415a81d120e2070c64482fd225d0d4e0078219026a12bc1dd84fb0332004429783df02660d4c40a881714f2282c5208a650d7205842cd912f022a044c1af8a6d0916030c0e485448b3713ec5328a0b07aa34d48fd80a70a3611b42a2848b14d90d4e27d813326aa125c00585450a3647ec0bf83d5014e4a5490b91c7009225144a989610517139423f828a826b0eec27d800f031a066410c853f0a5e126430089d102ae00fc6688c99092e1ae465e85450a2a145c05f8cc5087a0b9c3d787ed0ed644fc91b8353191219bc15f8137252a138409a8b7d0b3518061dd8199043214fc007852f09321b3440a881714f2) (ReplayFast.packedGroup 6 0x4c405b40438022003c04d804326c223ba04dd3610135028e27393ee813704744774067832e009430e4059801e00449b083fb00b2026200fc0250136019c27d80b5003e31944708d9307e2471a00fc067016a13ec04d800f002219cc386802526c2125c2a2801f199a31e465f84e7057630ec1a380a3026e44bc5be8109196a02e62cf83c325f9028e04d8067016a13ec24b8545003e009463c82bb1876003c1a3851500221bac1ef83db0ae2322a00fc51b00220e4c27d800f0e1a00949b0813326aa47ec9da817f0016029c00f914701464a5490b91c7009225244ab8965051625b2051ce0d1bda382c0b48e02803f029c9aa84fb00221bac0129361001e0f7c1ea80b9065205ac83d8369003e15f42af856512ae259448288b70146180a05cc3930ce61c346f48e0d1c16380c19a84e70be6104c21e82a30b3a349c6fe83ff00ca4c6205ac09b0172019c04d80b504de13ec008853f26c2003c8a3819900ee299c52184e70a5e44bc0b086bf275e04243f6872121ca4f4c9678174816b019c04d826f09f6003c00886730e1a1bac012936107f60f7c0998d352812029c0cc8a21103228cc5338335016a122c2a280f10a36030c8fd816b07a903c65198133022a519c1db825720f6278401b8667059e070c7bd8173200d02d6519839314de108c2f9843d05461fbc6938a5d0eba132c69087bd13c1019e04d8067032e2bc2033c0b50136019c008839326c20fec04c800f0e1a065c558914726aa2c945a881610d7e0d7c5a4406780220e4c05a800f26c20fec04c84e7013619cc3868025032e2c145588b1526aa0cd45a884130cca16743fa877302b60f9c561827b04fe09640d98067167e0a8c5a440b98332283205ac1af0137004405a80f109f614d4007870d004a4d841fd84970a8a146c04d839101724d548fd800b0702349421587f50ee606740ad88d9238e363a0ced3b5072233d445a87c1003d056e1a382948173003c05c811d1a4a0d1c1c98c3081731c346308c3707260d1c14191290855026e24b84fb0a8a146c38686eb07be026c1ea91fb052234942158c61190e31d43fa833505761dcc05c409b813634941c0911f033d026e24b84fb0d721c342ac842b0fda1fd489c87731582175404d8c61190e31d419a82bb01730eec1f3409b892e13ec2a2851b0a2a4d543e593b50136236405c8d8e81371c342ac81c907ce09ec375813328120a0c0ad825b03d6440445a8cf502d6026a0adc1c902661564375815b033907261a38335065233e20cec70d07ce09ec141861b0b3a1fa427583291a09056e2ca84e10b26150c34640f1a6c2003c1fd8099032e34941c983610636451c54e40b580224d8400780b5033201dc6928393071227fa05ac0b526c2003c8a3819900ee07944df40b5a6c2003c0cc80770c46349202cc11d00870f846924011831a010c0088199033a14bc00784e726c222b453e89d328ae04cc53791d703a6299c8e8851b08fa10f452e82cf02fe029c38d828b0f1a01248729461076d010e0c680b500b2010c0088831261e4d54008800f033a139c18891970a32146c26a84d70dfe05fc2f680a7032e2d4459f8b4908020c94a0683f508fe509205ac043002202d40cb8471156102d602c8011001e20c40cb8b15066a4d545a88497261e2d246998b3e80b300440d740438a9e00460c6819d0332010c008805900ea22b400780c7138619dc19a807d078e271202cc011008606740cb800f03324d8403a8059016a2a840ad867700fa0f1c55140b5a44e0c2a02cc3c7057d0046021800f0e1e067431b81990a5e009405a805901e204dc1ad83910022126c1938c3c80b3072402c86cd191a073464e40598392126c3878637244e0b7c63d88a70cee0cd4234816b04aa49d42ed83f50212315465b849700b2159a0e4c9d5146a4c0c1e2833500fa291205ac043033a065c0cc899b0392489c96c81e080870ff4456819d033202d413c83e507fa010c27d800f0e1e0c344e243fd833a066405a827907ca065c007852f093211c455181610d7606c43ee945715560f4455443e587ca22b41f2800f07fa131c0e689c287fb04cc2978499001e515c8eb91d10a3605fc05383fd144a28b451581610d7611dc0d843fd8e1e18dc2738677066a504c03e87cf147628f41898a3887cb065c00782bf07ca1614550815b0cee01f21f2c00f032e4d84185d3550c6e465c987831109aa146437f85ed06161c3c33b833504aa01f4178430b961e2c34a068b0a857f26240e6898a84f302d40ce819919ae065c0078025057e22b40078025032e0afc8e4870f0c6e14bc4e189c10cee0cd493a817304f10afe387863709ce035454f8a9d15420e2c139827f06d22a6a05ac00f0e1e06640ce82bf016a0c2c27d835b00220c3464e4011801e13ec0ce802526aa002c00887e50f3a15a4a2a4011801e1c3c31b944f0022247c8e3435b89f62914186c56913e50c2e15f819d032e003c0cc852f0932266c0e48b2726aa058435d81b116a61f741e8849a816b003c38786370a5e139c01283df03c218b41ea84fb016a19dc19a827324ea01f43048109193a247c490813908b102d651a8c8d1bd6242469a8139016909ce19a8272857f06740cc80f1001e009427386370e1e065c15f852f26c20c2c16f8677066a11a4a0992750fa20424872849b0806176c10a86c306d2)) (q (ReplayFast.packedGroup 6 0x162c2b781dd0b1200020cfc6410c7a3b5a08ed4df023906765928b1526762c120ccc08306f1065e320816a830b003c72581851bed0636724933b1c4d061699d8e2882d714d4891416989f604cca04800f1bf23a5c49f8e2b1c9a3a54a0b8161058202dc197863914e614dc1c0859a8107020c1b283c5001e31b463f8ca9195605a48aa8ca52582139490c8c9e82d3003c1e28ca9195619e427d8ca70b7a02d42758ca5193e14dc9ea408386ca020a07bc0b50089020e0078b3315f22cd40419155165e4b0427292191651020e0078b33166a2c2433c8af9166216f405a84eb165e120c594406780ce020c07b816b06f24eb400e8301021231ac63c816918ed05ae1bc93ad02120074180816b030a33446328c9b0ce61afc1cf86f50fda43948e990dd23ad0616180818518c632641cf815502c9061629a93ad0212028c0b2416b99aa3274669816993e605964648044803b04dc1da84390cd2103400e4155a5820fb425f85990fb903ee0078e9700321f743f28e8323b61e748e98e9121f21244672848b1cf2294c74580ad064903de041800f01ee2be454f8adf15ee2c1c582916f073e146c0b286d1160603ec0cb80b881ef020c1bc815515622acc54e8aa30d720e7c07b8161155e13e4962862b0c021f743b1915f06aa1bdc12f825304ba0acc4fb85a320ee43547ea4155a2de04fc1da851b02ba0614368816b02d22c945788b5b0d7e0e7c9d587ed21ca05520b4c0a70da214d435c816916462bbc1cf818c832f18ac0a08044831b1b449758b4708da2d3a0b4c5350c7205a4891416ba2de146c3688b5f164e2d7400c81698fca1e740aad1d3026b4d840224083801e020c8a3813506ca31b209ac365228e003c62d8cab026a1f846534135801e451c65485350c72448c3ee87e522be1e7428491d3194650bc652408386ca020a07bc5350c72448c3ee87e522be1e7428491d3155650bc0224083801e451c552406780ce020c07b813507ba1ada09ac13309f622b48eb827526c2146c0bf8131802a4ada07bc06701ee020a08ecaa115662a7c99d8aa281ff18e405c40f781ee0acc8e89361008a03fc08e8af5162a16fc585411d8cf216b49cc811d15be2bdc1798b0515fa2bec57f86bb2491047699d8b250b7e2c6a07fc04525e64c9c1f5838101f64b0405a8b1481f72bdc2228b0481ef2d7c5798b17164e2c1c29a8161072e187c31c86410b5a03c68aa80448107003c03d808318fe323c655933b18d9020e1ea8d1723f602cc27d851b0a8a04cca0484970916020a03dc00f16322be4584933b1669019e1b2800f00f631fc62d8ca9195631b40338ca70cf214d41d292370fda44e4891864122aa329203dc07b01ee03c2032c00f19ca467403240f7a23e0e0400780b326c2019674a8e271d260044212806481e301ec0078b3316622be45728b09166a14d433c83a5246e1fb489c91230c824554597407b80f6447c1c09361001e4f749b280b701723a3c6fb80b51c5102e629a86ca816f003c9ee8df91c563a4405ac32f0c9902ce9b085d280cf003c63f8c5b195232ac0338c6c8137003c5288a1514a614d431c806480f7003c5998af915ca2c2459a80678a6a18e41d28065a74249f2031c4eb00f5015608982cb245d010ea0694252249006629a918c801f063400740118a5e14cc0f9400f803200448ec800e80730f2c0d48038801f00448bf936107f602642978499001e14fc29c80430332065c97589911326015421e898b02c2503a02cd0c125223ed202ac36b0021010e008917f00cd009633394cf076d006600c917f0021007ea1892050dd100660088019003e47640cc8025032e00448fe8980804b010c0cc936107f60264297800f09ce0044012819728ae480436085390da626144c3898f13260dd44c8825907ea11fc318827f0422438495887890c561d1c37485d50471010e0cc84c48073345c1e48ede803f10148ec8010803300448ec81970332004409a8691133500460c6800f002219cc38693610032010c27d8059199a139c00f8c8b026e01941c88cbf225e2df461d8109196a0d1c05c401f803201649b08ccd003e004429f800f00ca32fc01c8c9b02c21afc9d787ed27a60b9c21d80bf198d00e60218065003201640129361199a007c007801118f205ac451889f007209ec02a8c3b00c6519c059849701f50156144836904b100e663c816b069a0e3c19a84e71146227c450889d0ce61c3413983e70c5e18ec3b787710eb2457c3db91591b461a9c35e85870e261cfc3a680ff013630ec01c805500c60a84a338fcf249e03da04dc33507ce1dc43db91eb196a125c154836923b9019600c826f00b3066400793610022006400f8043078a1b34477813309f6290c53381610d7e4ebc3f682e714de03240bf851b09161512021c0191062006400f8043244e065c9aa936107f60264007801116a22c940b086bf275e1fb41738b48808706bc00cc01f001e004438693610a6a016427d80430d9a006409b839100ca0d1c0aa8c370212028a032c019072204dc27d86b9001e1c340129361023a225444b8c75186e125c2a28b7d0a32146c65881cb09d6167c4598c96803314d4007870d00ca047405193f10031019627d86b9001e1c340129361190e225444b8c7503e6125c15486e1040a1fb43f78c3722721edca1a91eb189e32c4032943723be) (q (ReplayFast.packedGroup 6 0x5e437e41dd86f21ae429a800f0102057c2a0818b03ba10940b587dd0fca1c9c3ce81eb093204448e984b10f5a05d42238e7e83d7142c74641dd801e3394527867301fe18e41c083a902d628043ee87e3053a457c3db869d0bda085c0e389d909fe120c52341cb8396006204dd19d131901960ee8065001e48640c5820503d6026a102d19d144d07ae8ab87ed26c246748728077148e29240f0c64108e9077605b81cb801e467491c40b7801e3a549b080b68393044497e4065801e00640e48e27074e062c0328a4e8393003c0bc807b01fe0e9c0d7c18b144d01ee00786fc8033003c74a81792471000600c800100a31b4c1b9825880670cec634400180320004019917f001e01ea019c01900660002025c04b13b20144523404b809a012c67e4033801e0204007803319564d84652818d226e329a019c033035e4d8489b814302420d141a0813f0a72042c0078d03127224dc0ca814d0a92293c02ecf1f22d252b402e41af8216050c0d4d3610242409a0a0c00f032a271a081c143068a0cca019d17f06da00cc00780f108222162078c00f032a28da019c10b001e38ac726832d058203c200cc00100660062078d027020642b2019c033028203c40c2c195233a2702078c033028203c40ca919d13a503c60198141030a1ae422480f0830b31548aa804508920d9435d8c9c82831b448aa851b008a45bc0ca8141030a15f470a8a211bd20d949aa83cf1bd90616368851b22de06140ccd19d0d7245540228a11143227941b28a1302c244fc3f6939905ce286a0c2d19d144505060ca86d10a3645bc0a0857d06ca05548ce816482ab467453e4141a2aa0114086819509d24b0487e86bb233a27e41b28a44806700cc0a08c7718f231ec29a8155008a0434051415599ca21820a0c0330282334466a818d008a33940ca89d28283042c01981430a6a050402281210aa6147c27483170aea334a0a0c03319ca217c036d255032a2752019c06d006605041da8c2f032a0c4451041419c22050c2828141008a04840869026828333949884033a3a214d4036814302aa0ed48a38c2f032a00cc02284e9021a050418b831113c5050670989f31bdd00ce1da8139185e451c6728141143e27945118a130c5602e4019839f13f505560368155030a34a4698829f0676470409a41858a6a06549b0804509d204340518dfb1bce287c096867926aa0ac470488b11c0105567098deb29460cec8e0804519ca21c2036c06d0afa06540aa83b5185e06149b08045031a0c4453c418d8ce6314a0c2c31114f905560a1818526c2011409085530aea0d940aa41859dae390c53e9089016a06120b2ca332676290a0aace3f267639aa07bc6b902a901b60ca806d042a13b40c680f7228e05920c6d255258227d40c2cce5008903de6c289f91a86339414f80f680db01b48a3818502cb050c9b0816480db01b40c2c6b9089204d2036c53502860d940368ce502cb01140908553089215d40aac6bb1cd901b653d9303148a13bc9fb401980020064007806d032a04768ce8a1480db003c8aa811d00da1ae422488c4823b065404dd19d14a101b60078195233a294a00cc0010032003c6368ca91956495465340198032019e8a383788033050c0078019013204842128553021a1b64812914506661f8c05b816b0a090066007801900ce06140368ce500f501b600792550319019e007806d244e01ec0368019244e003c0338195149d019e007925500cd01b600c800f19ca01b403dc195142901b6007806d1c4e4954714406d80f60e94036407b801e36e492a8dba80db0654007809b149d019e0ca8a508033003c0ca90f9092e294a000c019000100762f98481015a4f3a00cd1370da609648ec83730032003c5988af9166a2a94339836d00f60f2c9b08b2f0c9a0b7409c806c80330dcc0078ae516622be459a867306da2c6493b87ed21ca0472000c0190afa003c0408067049600040aa936123ae146c10a839d02c900062be8199042a000446481648003003c04083c5003a00020ccc00f01022b6456e8a9b15920ee410a813909d64ae42de82c71596451c0604067803215f43c1806702aa4d8410a80b302cb310462a85bf189d0556007808115ba045e5649155042a16fc02240678afa0df4007808100ce4dac10a8c511882315427592c10269019e56c8add15362b2407f9147074a2b2a00cc01900cd03061dc806c81070f2c0998c2f022e133a00cc01901060de414c8f3080674ee4064800b076604e4617801d027e0a6427884b3028203043e68321268a1a14135935b006504768e9917a810700640418365077e003c8a38aa522aa0b42041c01906ca0efc007914718da32a46558ca70d7219cc31c816b0fba1f943f1915f0f3a1edc37991d30bda329414e8217038e30d427f8483193d0066125808303320a6408e84fb000245541f58011008a0e04029801902aa31a46358c7918e2058435d913f0fda0b9c13a8c7282ab0594645815518f9059699d8c9b0d721904203927c8033327466a8c8d058a31ea000c0010a4600646348c6b18ee31e429d844502c900660d48c8b191231f400c87e50f3a474c0b241a98cf24cec64c80b502c900061258523193a335464688a5115231ec66981610d760b0400c8535065e19dc31c87dd0fc6420c28687590ec60b0c3a984bd098212ec1ab82f5062a) (ReplayFast.packedGroup 6 0xdfc89b811d04460ddc8a38143001e065c04c818d0281065e111923f06fd05060c48ca6823b088c1bb800f228e040e0c48caa816f000400c822306fe44dc0858143020606a2041c189028101960d6834305f1006600c800100ca020c0ce80128107020c05b84fb023a45540c5811f032e22b45108a1914221ae48ab8199a28248f20cbd155008a1b4429488ad0316057c11180a12732474419c819714ce0b3c20b419789321ae4960819709ca1f7452a83d114ad047608e88c9115a011442384fb23a209d40c58a171436287c50c80970c29047646488ad008a044411180a10022154c0c589e31f82025c35180a314cd02de05b811d233a20b208ec0b7233a455402281210222066205bc0b7105a339408e40b7a6c201140908553016d020e0418013010606768ec853926c20114090811106220666111863101423da2041c19911920674111808303ba31c48ce91d1012e2e4c050819f86723eba041c2230106154c111851f033e31c20eec223010506764648045044606740ee81eb197e46748e88097014232d40fbc33912b507ae34d83b90ba5077611185530106147c65f819f915a025c0508fc0833b232402281110a5e1ae49608197014612fc27287dd0fca457c3c386f50702067434d919d23a24e644e48cad04c232ba0cec69b23a232ca0ccd361008a048408e8223233a02843188f6906fa04445828a9f15fa1ae4133923d23a24e6405387dd15f60c4c57f411d8aa6048402291d1016e2c145818afd15f6157407fd213080502de088903b016b19049718b5a80cb000403280b522fe14e48eb800f01fd01960008065226e02d2032c0190002019427d912b016902ce00780b2816b088c1bf40b38122025c52440658446003c5528b3115f219cc9b08b2f016a2c248a38376803300040328019016602dc0c5821723b204720b4c5db1f7d047639c847d22aa01148ce921914fa21445348a5f0c8203ee2ed8100816f07ac8ec88c90aa6062c8ec8045033e0812059c0b3016e44dc5af40b7803202dc583815f0a6a0474022822f0c8205d439487e727da2d2a05bc097169502ce5838019016e4d840228367016502de5ae8b0716be18e408e8553045e048481d4019803244dc05b8019001e37e40af8e970a6a455474881110c8205d439487e727da3a0a05bc00f012e3a0a032c0010446003c0328b071bf231ec8ec8083a6d60df2032c0010446019404180b722aa011408880fb23b20df207dc4f902d244ac5af40b7810601949b0804501664764111837c81672d74593816103c62d2a041c0650166020c29a80b722aa0114088816926d61ce4660847d01f505a629a873908fa2d2c07dc0970bb6141c0fb9362816f0194059808326c2011408880b726d6334c27390fd0a22078c66040b795662d748a392f3016a2c5a059d1d913d22aca041ccd526d62d7a032c00f19562cd40328083226e0de2041c00f195613ec895800f1d2a01947268161128224fc07d8e831b7a078c0b480831d2101961e280b3228e02da000c0010312019208bc345065a3902032c00100ca1b4c12c8373022d059624e860c822f44dc8ec800f166205e407fc18b13190196000806503ba03fc27d81170e72455408f847d008a05942be821509ca4b046968d291a3a455c315874882cb455402284fb023e0d940c5819902ca28846f48ded0eb60f3a0ccc36522aa0114368852903321ae424c815f0a8204449608641097e05ac96a87dd0fca457c3d687270f3a455c0ba84b1088e386208bc0011192011429781170afa085424a84e502d64b0418b87dd0212457c9d691571a51045e0228117275a04240c58365048608640ce86730c9a474c1a1879522be480c521839119f5090e29780a3048622b450f4243a582190425f84e525aa39445688a40822f062c08b836502ca06764568a2082cb22b40b241178316011408b8365115a278c50f93690171045e29781112582190405184e502d61f748af915714622b4471640ff80ca03fc0ce81170af9067627c9155008a04841258b0502220d940ce91a1091a19ac31282e10486091487f8b491ed240e422890328497062c1258045258219041b284bf09ca4b5458d930f1315092e8ce898681ff019407f8b0516062b24339824b008a18dc96a836515ed092e672882c81ff019407f857d15b214d435c86390db61f943ce91d3008a3394a2640ff831603fc022824b16b6474c3ca836522be480c592424b822214bc9608641014612fc96a8365164503fe6728997133203fc1d083651315077600081dd03d62c1a10bc8ad144507ae456818b14450776000806503ba13e40f593610316047c10b87da823f04dc34092950526348c08f91ca842f4d84022836505ae085c7218a7d1d8a39bc1608ad106723ac41fa90b0842f4d8402291d70a52057c32088ad146a29149b4861e83d701945af818b133633949878045024208bc9fe864120764a8c81941dd800201940ee81eb119201140cf8553040b47444568a5f067229a41fa90c283d7062c00041dd80ca2d745af8add0316266c6728045045e27cc0e5c365164d0476672818b1335019600780650396062c08e41cb801e37d40bc818b1429019603281dd0fc2072c0af8541001e2ccc29a86b926c22cbc23c84990c8205ac3ee87e50f5a1c9c3ce8b2b02ea111c25841dd801e01940e581dd1d26)))) (q (q (ReplayFast.packedGroup 6 0x14fc40744c5960a0cbc58a44b5896a30a2260d185066512fe5ae83cf169512f650a8345149d12ee5b3832f16d112d65e78a95017630aa259cbd3065e2f9224acc2b17e20e845bb448d83163342244ca4f00ee18f450a4487964a0e84558443988722aba23bd369139111b6090857488d31094330445997a215d454b4229979e30a454a810f0451113e1d083a717a9040e0818b34819303245964385870a294a224d3951171111e0bc8b6c8877063c5b6443996ba0e84591443583162922211cca707de2cc220bc00f08d62dc21adc00f06b626d2209c9b5174a30541308c1c8823003c1ca838f16d110360c98b7a880f101c4d243f1801e30645478b71179207cc1ca82d90a5a0fc45ed810923e1086610c8b70880f49b403b4405801e0f7c0bc8204875719dc09690ce84a70eac18b810d04a62db21ffc3fd01b60a2a1e1c0ff2245061e0bc8187193e329465086b907850ff629590a887f7122c60e43f18d721e6215dc6b90ce60aec25a43ed801e08921f2c19b13710f760078a9307ba34948a3838f150d0f860cd83dd801e2a4c4948a8887b7003c53f838716e90f560cd89b6879f2c9c5a08add16b20f2607f93e4878703fc1af43bf8a6207ca18bc4e70c6e14b418b43bb88d62da216bc00f05ad0ede5fc840317ed0ece1c18a508757215c60043a594a20e9403b43a9966a2ccc59783a58d7210ac8a0835e8723062c653434386862ffa1c5c18b19510e160ca8b3487072ccc0ca8c0086c302642fe435f8a5a336a1aec4ef17f62f5c11385f3067645421adc19316ed0d5e00789b503362a521a6c00f137226dc4bf838700ed0d0e0ca8b3083cb003c0f28bb286832eec61585f318390ca699a8db883cb003c6078c0b181a079460443278a5a18dc27391c2863f17848cc431b9402003c4d1431588f22be2185c04101090c0660a8c190e12305a17cc2f90e1e1c2c61542f998521c3461642d185a21e2c387870d14f90bce54c804d181d0a165fb8bff17f217f4a068bfa85070a14a2482870506267a171c9ab136e1c2c4dc42df936e1c244dc42dd97fe30045fd8bf717f217f4113940c850b2ec45c1828513550b5e235899c85a726e438689aa85a3294c5288709149d081e103859704190b2e5b2825d13450b1e6008bff0e12300a162c4f90d650b0e5da8c11015e2dc215fc9a3136217cc4dc42bb863e122215bc4e511610aa62ed846885432ec45fc8bf702ae2fea14fc29f27762fd41c78bd4853f2f9c601839b17ad0a6614f8299175e0e0c5d6429f97ce2ec41cb8bd6845f08bc14f838507262fd214fcbaf07122efa14cc38507162f5214ac19b17f10a460cd89ae851313dc243427b97622a0c0cd89a2817b04cc05e425397fe094c5454279930a02bc4c9426fa1d22602054c26f1b6a02a40578a4a84df271c65180ad18b509ae3ee93e484cf3064607847f1841097e12e89b1015e268a12ec0a901562eda12dca05015e298212bcb7116de0fd45ba4253831e05e44d54251997a0944665424b8aae325a122c3f517d1090e60c83f5181d08d6a208be70742300a117cbb117ce0e7c601422797fe18dc2fe4225936e064c600421997f2064c4d74217996a0fd466641f9819607e46498389194108161028b6d133a066c53f42058f7607ee4d5819112fd07e61ca83a11c8907ae4db8b79031e2a5a0eeca8f16e2063c4d741af969206a60c48cbe833b024404b8a66832f19cc35c8730831b003c29985351d01061e749817919510616171882b044a219a0a6d2b319410506215927d194e451c713411d8a5e51543cf91450e521f8c0ba851119b5045e00781af18fd03d60078c8f031628da077c00f1952323c63f92db02d502de0078ca9191e3294653876d18fd02c60078583131901b600789c70126328202ec18b1955006605d8076800300640008223001e0174036801306ee02c40a1800f26c204846f9810d226e37946fa833b204d02c68a3818918d901b602e801900024d84111837f008a043429784e906fa01b48a380b1258a18ac0c48116816301140868143028101b6111837f008a04340a1812106fa02dc0368189030901b61338739032a047491380b101ea03bc80b806d1ed1047611180a11432025c7b440b7808a04340a181210aa6409c81d92dd066e0cec67b811d008a043429784e9075e0fac0ca82b7016d045e63c831718f502de4f18a23062e288202ec019028602dc02e811706ce4d840908019021606240ca902706820d140a68f1f030e44dc279866c830f0ed409f818702720fac9a281fb13bd05060908140822f000402e80b70032088c1be810b0286451c9b08121022e05062a9903b023b062428f4117875613e434092c50d66123416982e103f20c7202ec0b70032017400040bb8d721122036c223046a089c81c9163202101760a1805d226e01b4022812109d2042c0ca919d044602847b4809710a24b04533406da2aa0176085814300ba01b4090902703120d141968c8880db13c4895805d19ca01b40c4819513a649544e8406d99ca01b453d818b19a501b60a1818900da0d7202ec10b0286088c9b08121017644ac3368195204e135c1a08345065a05344ef89011206017451840bb808a13a40a1812102160df42a983af04ce15d408b92c11c7e06541968a79203e02ec1d28ddc822f045c1148ed6816f006400080b70446) (ReplayFast.packedGroup 6 0x1c240788e8f1cee1d8404984e7090a4ac418c8e8880d300045fc8c010bfa14ac97d83b680b7474401680c906d201a402d80ef8e120e2c0e980bd07de122c05380490639016e06b802d06d2020403480b3019202848e8811901de062c02d40ef82ee1a6c01283811f5e03bc3b041199d0207cc35c81990a9904167228e8103e61afc222819903f102965fc8be718020b1c2fe852b0d7e089c89181990fba2db48af920280b70204654805b00bd01a606b80a101022fe460082c7012a089c02fc5db1f823efc02bd3fb014900b69b0802c8073003c5b78b6709d60aea016c0c909f60d0c01c912b0936003c6078485184e14ac12182f9185a18dc20184c90f3645142cf87850fc62e4422b943317522fd41b482af0aa600b48614039819213ec89580c9020a01a401c8545044208ba01cc0c900d20de4386800f09f6035c8eb869b02660fbc28d838100723094434886b00be2f7c3e082ed225e045402b40398e1a003c06b8d2500722fca034c0c9020a0d0c0f28069001e04646124069820a0c642958167090201a4117c193096901a6273870d001e349415d8395082201a42a741e583a61a6c1e291470702079424586730e1a003c00e86b91a4a12e4117401d977a007460f434391fa0322110c52b001e18dc9e393cb16d5059e00784c528ba2dca082c00f09f6305c0f982c90c6e0d549e5810922662dc2064c16701920d0a078c0cb0e123a02064c167020a03c45958b3515162c6435f853302c203243848b330a724804594936125d60d84596849907ea07c61e8877f226103260b380f11516041458c81611656024c29980d7000202c49b08361019214e41ba91ab0102028459483f51f5e43fc110943d0c69032624c9361166a1afc59983a906be0e041cf87dd03062b941e880c881e3059c27780f10a7207c40ca93610a920db41b0848b009a0ffc5fd436da4022fda19ac16107a107c60b3819517f1046e87c8d570cbe046c9cf8fc11f46109c7dc416b809a0fd478786671f5d03c60b3810506f20dec0788195058d03c606b838326c20d84078816a82cf059c06b835682cf003c082819b151e2a6454493af0fda1fbc3c0877b02ce14e49b091ab0a922a4c9938a8d08fa122c29583f515224384071927282cf003c54c80d702ce2a5a082c1f106864d840f880d706c20cd41d982c906da2a2c0588b350e120414545436d832a300c16381b183620d5219ad36106c2035c29c836d06d646ac04080a102420cd45958af90c622ca423c863d07ea3d9c9518f60866b04840ca8bf9178a02541a284791eb907c606b800f03362a5400781f10e1a2a620f8d361001e08145478a991526451c33983dd150e2a5c19a853906d646ac542846f1519034e06981f08a5b003c60b8c15151e30641c381f287b72db41ed8b7a8a070264611449f8802127a270c70f058d1376614800f1d25131660f800f1d1112d6654800f16f110c617c8c0087db144436f42c58cfa0b121f3ce771d621c3475643e186ca037a1dfcc7906aa31ea1c9c553160a4f9c262811120490e3e38480b886ab1c2405141ef8ce607ba1a5d36106c10d1e1638a8b02d62ffa0b3d36102cd0cc625a8c22863b3a3c73b8e8905163a02164c52d077d06c60a58326828b10040a292ae81ff03fc0d842978d7e0d52147c30503761ac213fce651ca239641458e60844b274c6668cb5197e331c273809507f908260078349070e2f7c5dc855917461b8413f9128838f19cc0079147244e4d546728be3177a307c6128335071e19943f787f50f6e1dcc45783e717a209fc104415b83362a1a08cc46b0a7501a61649147001e0e041ca8393063a213c5b281c702322d8429d8347064d00e60078c29185a4ebc3fa87730fda43941c4822517c60fb45bc80390d86305c5de810902b64bf45c780691819089600789b7032e08945c78b7900d2305c36187fd1819059e1f0834c80af003c339842b1a4a1fd4435886903e62ee43b993a502b601dc5c5801d00ae059c60d422f801e2f946928bde80bf0cd4099800f085634943fa886900ee1dcc1f38197050e2e2c5dc805f00ae1ea43614197851e0cc41f3416b97ce13bc60186b9044e17f4970852d064e065c1af8bd7069616743ee8b8322be0a5c117842a820b1a3c29a836109ce18dc0828317032e02e40b5810d0b3a0e043f2879d09522cac1f983f51652124427b843109ba434a082c637166a22e487291470fa2140c71540ef8d7203ba02ac4fb000214d4a0b81991d2224c4723893503e619cc0b0810500aa44bc17693a5021236dc03b9277012621b43f641058002505c0cc8e4702c207cc49a89311d2213ec29a8e25227e1fb439086c30212044c0ba93a502090666270835e8283043424c86b90a6a0f4438f87950fba05d432a845128fd03be0cc8140816f02dc43b80ee889318dc22440f191ca03c22b2ce21066e33fa2afc1891661157628683c50635155e0c98b788a9f2f1c5e58b6717a610041e2911f0d722eac1c085f68a9b062c65044e18fca1e7427094548a8b064c29d4543924e003c431453b994a003c5ba4523946e003c4d4450d938e003c4ce450b993e003c5b74505948e003c4d644c58a0a1312284c32702960c5a283cbd308da2a62280cadd11ca353a27fc189196913ce0ca8b5e89c3042436144cf832a2d6a265c18b19a912f625e898c898f)) (q (ReplayFast.packedGroup 6 0xb601280d7005a13ec022854b0146032402f80010e1205740db80930916060c30a818b199106de27d816783d6152a0aec4fb0a96035c245818b198204c634d80bd02660ee4098405f819200940168045014618dc27d854b08fa0dbc02f870901be02440ae85db0202059c0c1d1d1031632da0b3c36f01be035c050818282bb0324012836f00be037c051870901ae00b4050818325d9017e06b802d004a0dbc050836301920114051863723b20574049805f042a103c0fb415d8c6e13ec0828d731cba024441c8109031644cc66041058c6e475c294838f06aa0e04084869b07d64eb41538414819300940168045014613ec2a591d70a520324082815d0e1247442458c0f1842100c30a879523b6036c192415d804a00b48ec80c90aa60114051863702ba00940168045014603248ec85530272475c29481050c6e035c050805f175104e631b91d70a5213ec1938355224604243ee93ad226605448af84bb08560e9c1c0844f17820fac1b281b705dd04168ec8c1906022f241938355065e04249d68bda8193028c012802d008a475c29491d906c604e4064870902090326012802d23ae14a402280a306c604e406b836f014218dc8ec805f01920f0c10a41398c6e476460c830117d60d5489181090fba4eb48af913f17b5028e0518167004a00b4022813909f6152c8ec80d703ca07ae34d80bd02660ee495b848b00290796049847d09ce4744245818b0397147c10b92b1198d059e012802d0146059c0e5836f04b2035c05091d90306132a0e5c025005a028c0b38045027247441b7825901ae02841b18045093213ec2a591d70a524764245818b0306326c10b8cc70d7e06b60b081f083070dbc1b184fb0a961a6c05e86c307d209b418383030456184434a416786de096406b80a106c6011409c809323ae146c8ec818b02ce335434d839d07d20a047cb416784b2475c28d91d90ce6474419c8faf042e1c1c437839c827313ec2a584e723ae146c8ec8ec502ce380c8e991d109161e5474e8eb723b612bc09c416789f6152c8eb851b23b20d8c72d816123a2122c74e8eb703de0e746e58cbf054e3cc453a8e3282730e740c58cbe8147009401684fb0a9611f402284e723ae14a48ec8c170146154c5e8863d027247442458c0d28d2307ca21843d25621aa4a06879b012a16742f6878501be0acc1ec8618827304e40aec2b3214e4c0407380e51e8200dc7e0413981ae028412c80951f81028e8ec8c1709f6152c23e804509ce035c1b780a104b2025405191d1091651a419c8c1f01d33e6c34b92b0814747648e89469033d00b601280d7005a028c369836706e20dcc29c912b0cda04840508259008a46ac271847d00260254295863d014a03a48e988790f36143c0b0878505e21152074ca8d07ea4ac42e88a90814b004c1a2810f1eb9028e016802501ae028c00880990126029407487090c6e065409c8b070aa604840ec88791ece05840e580a08273065431b8709004a0d8c1b780df0bb64b5c35d86df0fca1e7420191d1168103a601680a30126009407481950233048404c8b05072621e40ae815f22de2ac2074c0a309e600941b780d7014602841b18099093200b4049801102322c9435f816123a22cfc24283f503e22d4424585c9009e03a415c8ac28233065405140a5805a028c04c802501ae00041b1836f01420294279863700be1402052c0d701460094000836f014200b404c8011014a19cc012800106de0d8c12c8195164a21bc578818b29c22ac2051c025008a009401680a3020a154c28341058a560d8c1b78c2d17ea2ea431b86bb0bb61b7c3f2879d0806474460740f582422a64156903a8193009406b836f185a02845d4863700bd028e012804501461c240168025019203be2a9812108b10326273870901ae0dbc54b80a101be02548e88c0d28d2013424283fd0b92122c60f40a3804a028c02240c182ee07aa051c02d0a5619cc01280a3016e1ae4193863706aa1b6c3f2879d0806052c8e88a8c816f2f4413b8a96814714ac06b836f0142028c052c6b90c6e1b6c3f2879d0806085402fc09500bd028e06b80a1152e096404a91d102d63032016c02503e600b4051836706e20dcc00080df002602440ca887902c22c72051c02d014606545a540a3805a062c016801103e60094051870900b5028e00080a3032a2aa2051c0d706de02841b1867300b618dc051838f021a0e0458e8ad303060fac437839b0c622ba45868fc104ca453a02dc195169100b60f9802501ae00b4369836706e20dcc29c807f0cda09645f58121235618f45478c19180a0d14087853f0ce6013419e812d02562f6c5b883b522de04e4292848b182207bc5da80c1170e06e403981ad1e2900b660c81f3151e0c042848c16804b0324012802d26c22ffc73f8e8d07222ffc0e980bd014e12442458e751d0e0fd419287d5226100b6064802526c2035c1ad800f017a029c0e98c23182a12442458c0b183a0a2c02483ee804b032427d802d004a44ac02d93611d21016e74b8c031d06024c0e98491091639e430a8e8a80ab3a0c0e980bd07de124424580a7009239e41458e8a804b032427d912b26c200b406491d10232016c05280ef019200b48e8811900b6029427d80d7020a009402a818b01ea14ec18680b6804b024c3b0838b017a00941f780371f5d04662128069058e) (q (ReplayFast.packedGroup 6 0x4d549879361008a03b403582c901b501ae05b8c1680d326e44d289b7027202ec4bf4039804a01a4035917f004a017c034806b02264d8407082c9088e00e40bc8b7a80734c3c0bc803880d726744d582d7032226dc8ec897e80d3017c012806b261e4d848bf8379016a451c070932100d2032c5e98c27096611bc6074069a61e4d848bf80b501c20324072822700d103969b088ad01c903260f98bc917f20b645ed40b597a230046068c2d182e10c4612833f27b501ae4d789b9135626940358379136e14c49e882bb070213bc88f897e80d726944dc867305a626bc8ec897f04ee0f8a02fc02500d602d41b1836f00be26d460a8bf1174a4c3c67285310bb6302c61183f501922ddc24a8163028a22b424b8311152a152c28b812b09a6057460e8203017e029c5dd8f9f02f5057621e847f0da905166728c23093214c407b8ba517e24f9494e87dd17760c441e88517017e3072064d355183a11fc20087d9027a0d0205ac06b004a2ffc4da80b516ee06444568a94816b01ac60a8025136a4c3c9aa8c0b26c23074611813d115a0d044608a9480d7009403580b507be0dc41b1836f019205149878ce5059217f431b815d06021c2406f85db17ea303c35d92ef080505761ef85fd029230645fa8ba90792303a0a4c3df0bfa18dc27382c90d72448c3ee87e522be1e749d584a90702095c1f5947b054a19ea0a2c9af133a26e44d089a90e120eb49f240c9936e2de46168c1717e60a6c6728c25261e3034339812b092e0c4415e854b0a2e0adc269888b183d02d69b080c900d6009405a88ad133a26e44d5945d00ed02d606480e100d60f6c0bc80b4819301ac01280c909f644ac089c9b7096a10c40bc40c980d602d48bf84b50862101460040b580d600940fd899c80d74d84012806b059202d41ef83630bfa03240e980bd07de1b0c079810906aa26e2064c6370da60094064930f26aa036c1808709181e3084a0686a9092e0af48ff40db8c6e036c0898bf5181e45e49099442822718dc35c91230fba457c9d580ff87024fca06dc63709ce126460c8a8f180a304429f867306aa0c9c0a29122819326e44bf8709036102d60358025016a074c34d80bd07de0e0407989b900ee34944d540b580d603843698025016a032498780db06f60d1c0728bf5184e03fc60740e5a6aa4c3c33983dd070e302460d82a3027a2ee206dc02500d61b4c0649355016a03841b49227228e036a070c6d309c1036e06d8c0315322ea46138be506920aa206dc0db15160d745d840db84120f72064c34d135502d62968bf880d7009403580b506e20d8c61689b7182e2fcc987867326aa1afc6068c1f027a230c5de406ba3b2074c05e806b07dd02d601280b50192036c8bf8539137201dc4d5852312fe139c9d787ed0fde43943bd91ab0ba226b44d883f525fa052493940db886202d40648025185a26dc6008bf3261e4d541c486bf181a13140ab813d17790326012836b180230b44db8431038d02d60128c17005b14e418889ae804b4d8401240299502063c5b14025a3a20324016802501ca0d9407b80db01c202d427d804509320b24014818b007e094413a81f1198900a60128029016a13ec06b816681cb036c014800101c2024c01280b509f6152c23e804501921b4c016837d01be4dac2ed91d10316039463b402981b603840498025016a011406b836f0142474419c802901be256c10a4029804a02d48e880d701b60dbc05080c9005a0d8c07b80e1012613ec02282c9005200fc13a84990316331412881f081870f44750402986de0d8c8eb851b09f602f4099849307de1b0c0ae80a7009200a40898919018609fa070c025016a475c28d84fb01b60114064802d1d86038470086410222474413a8e9b1d6a45f40c58795197a476c257839c81c3035c1b1836f1cb202846b786a302ba062c65e40b5804a036c02280c905921b4c01681b701c2024c0f58365032a2c8c58180b502c204440ba872323a245148be8b3c83d7038404986d30aa6048402280d70142065458180b502223d9a0dbc02501b6011406482c9005a0d8c1b780f701c24744a5b85db01ae02840498499032a2c8c59e8161090a0fd40f88b4f09163eaca1e8fb081c306545a340db81920b24016802501c213ec0228c2b182a152c24c847d036e2f3c32080db23a2302c1fa84e5256207aa06dcc1501c6036c8e88c0b051607ae13a8c1c836f1ae427d854b182a035c1b1836f17e202845d286a302ba2ddc0b1848b183a104c1e8877e81cb32cc52c810081c3032416486d3005a00940228c2b182a2a5435c81b7179e04842a98641021e49b48a287e30dbe176c5d282b3202a039407380e11ece3c7401b8fc2836f009402284e9005a305406b836f01422e9435191d11816013424283f507fa0fec2e4416b81ae2e9435180a1182a01148e8816b1815032601680250146004402280c923b213ec76b89751d8225dc04981b71c2204440c58cd126d60b947358e3f02c24b448fc41b7a3b23b0404980d706c60dbc73580a104b212340aed1d70a361a6c05e839d07d209b42b140c9804a00b40518045099e0d9c1b9853904b246ac0098111032a2c8c5a38b3d02c2075497e40a38146476461440a3982a017c06b8c2906e614e4336807f01422e940228a95024246ac351810f181601341fa8f0508523d8202fc3711851) (ReplayFast.packedGroup 6 0xe40708ce5008a03bc98780e500b203d400880ff080645143f183f50c6e043408280df06de0ac42a9812120624a44333849701f904162ed83ed00d103fe672804509324c3c5a08497117206242a58795196e135c9aa91931d4a395435d833481eb339402284991d3e2d2c45c818906221e54660851b26aa45bc75c8e350a7a127a077c0e5007202dc0708ce5008a4c3c02c8ec51d622d7c077855308da3852077c36306de39bc076c0df01d3058403440e581c222b402c8709016e00e40708ce5008a4c3c07280e90aa604840768b0527ce046459f8111011e125c15e83f501fa199c81840ed8072016405b80e101ca3394022810d261e1c2407480ef25fa1e548af91db024219cc273849706220af42a585170a36134c26b80ed01ea03fc08280bf08e617b40c48c9b1dce3192082c189198d03fe97e879b0efa0fd415b814724e503d6672855326aa05fc0538575064a382a076c0b7007203846728045021a4bf43cd878507ea04842a984e7002201641b280ed01be025c034850f02be116c1c683bf202a0d14119842c81df33940908553008a15d46fe40e98e1219cc672804509320044987836306de037c04b80e9164a2cfc0b086bf092e0c441fa854b0a2e146c26980ef090e03c45a880bf08e62bc42f687650c8503c623f83d10efe4382077c4970a96135c9aa813d03022d442198af081d3025c08680e907ea01a497e850f02be05843cd8c9b0f0a4d5422a847f1cc503a608684991ca6058435f818926c632d438f935507a23a8a072c7091692039472d80ed03510396188851b261e3a74339853f19ca01142738499031232fc9aa813d22de3adc6e58e330802498477040e1804a0f8c01c802501c229f429a8a6900b202dc31b91d114be100c1fa879b0f0a039427d81d304ea11f4538843d0c2a1aa4a068453012e16742f685d5103a037a072ca7d14d2297c201879f0e5212944cd810d01ca154c2368a2281cb0d8c1b78a4501ca037a070c02507c600e401280590e12299c299853f016e126425291d114ba032c2a989e32886451407084fb04ea04c453789d3087a50340af86ed0f61038651084a508da2662065c4a523a20b3c52e84e714ce0d8c1b78a4301be02840b0809700d2266427d81d304ea0ce423e80e914dd02de02c8039001e009407882d1092e22b487c8361016e3a5c59a88b903121e5465591db26aa4c3c1888e8b1cf2152c28d832509ae4aea05bc039001e016401282d1115a125c87c8361031a03c43848b33021a4c3c1f3876125fa1e540658081016e392c1b48df701b704842a98574816f126400781610d7e06241e880b71951032e08692fd0f361e14007809700d2143c0af8455195211fc05bd3551d11016601c800100b200948bf83750da609641b5853906e2003c5248523014202cc0b092010a0a046c03b806923ae2632034c3f50171016601c800100d2016405b836306de4c3c67280450196036c45683cf0a02176c22440db99ca01149878e5d11ca22b425f40cb99ca011498782591d623b1473783f502c202e44568b5e817304340ea8654816f016403480390002003c0658e9726c23a4405b88ad166902de007844911ca176c4118e4c80b301a401c80b719ca011402c863701fe02e202cc03900d202dc000836f06c622b412c8ce5008a4c3c33984970622145c28d80db012e03840778b3f164a0fd4437805915e211fc05f8b5081df043427f92fd03121e7c64d872901cb05849b140e1812e152c26b8ce5261e4d540c0805310de398c729870708fe016206dc1af1cb604f44378dca816f01a401c80b70bc61ae40c6800f094a0c5c66d810d0fca1e7406d8199261e061a06dc00f1656100c89a40b78072003c05b93611d1d02de01c8069001e3a0400788ad166604341299355261e04f42628e77265e36ea034c03900020094034836306de02dc53e8a4513f229a49f287e50f3a4d848e880450806297a05bc02507c600e4012800100d20d8c05b853301b61ae418b863719b6042408680b90fca1e7423a80e109f64eb489991d108ed03868e8898e81b700e4000806906de09640ce84a50142009406d91d1059e067a06dc025007219cc000806906de09641b18a4310de28344cc94e1109502de53383e314760414472899080d300e40078025031a294c52483e3001e294435c8807100a1264252831719b618dc1d2810d0fba1f941c0898d22be1e7476f869d08ea14342f68a4702be16dc02fc3d1149500e6012805f007201a203fca65132e287c53c89e300ee14ac35c92f080d326d48bf8bcf182a30a403482f9058e4c3c6728c0b1846154c4568497057a0fd43208a950242043c05a406b87ea139432092fb095101a64569361066100e601c805f004a01a48ec9361024245fc03f9361008a18f4336847d2256138c29c91ab0da60dcc12c91d9135e02844bf89ad014a043c1a2842d25d608dc3e189b080d3009403482df19ca00e4012806905be4c3c02f80450aa601ac61682431c1e22b424b82bd02422a6415680b5a0624a4433380fc80d700e4022802500d20b7c02f8709115a03ba034d361016a00e402f8025008a154c034806b185a383c45680f480d74c3c0228673029222b403540b58072017c0129361008a154c034930f26aa02d461682671c1e125c86240b5804a017c01c9361008a154c0348673115a))))) (q (q (q (ReplayFast.packedGroup 6 0x155c0e9869b09220e043f0808917c60de433c83c500390326298857908a501963bf8260803300641718025004213e40328379006a066c2fe8c03093213a429f921917ee01341fa80c317ae19e4096845f27322fea061c6810d661abc2ce862b136500d632c803480cb00640128021033610ec6008531018601945e28c0124da1e7c38a914723a22f5c5fb804d0ee9030e1b480a101be025490c8bf7090a13b402680c317f6122c87c85c907ea17f2061c3fd229a17f41f987c48177025414680bb0c263e5a05dc09502d1006600c83e51805011e1e09167008e0dea032d3610bf9006600c8025004226ac9b091d1273217f45fb8bfb09d201341ff401980ca066c9b089a5003226da05cd219004101960a18205004a0084032837b0336148c9b0807709d212640a191d12732141402389b1134e1004263404789f21a042ef813f020e27dc2aa80730d5e1acc2d191b90c92193c17f83050bce16ec19083230796170c023858d1de23bec7808ee51dfa3b640f685c0816f1ae435f8bf280cb0da41e0819b083a26dc1de89a6804b008489b802500b34d840f94025804a019460b4025804a305c05b8059094a008427c8bf9183230141bc8bc9151e1ae406484e521fa348c8e5914702120b840de83f0816f009460b84a500b2008427c8c1906f22a3c0648d2309fa472c1fb8681026e0a4c2d784a080b3009460b8c1901762f22012c059004226bc5fc8025151e022405ac19316e1022605e86c307de00ec18380c5205501965fc870b18310166010802517f226bc547819316e200e60e986c307de0c1c56a402585222fe2010c03900b20194010930f19ca01140088499004a022429c837106ce0dcc336932b0002037c23e8013012e044405a83f525fa1e6c3cf87850e5243840779362816b3abc7508e510a7e10f40b086bf25fe144a059c09701f502260128065007200846728045261e01644568497057a02cc2a9812101122d6c59e8b0307ea044432080b4811300e40328021115a339405981210aa6022424b854b09ae0af40128045093200449878059021a02dc1fa80e525fa1e543cd879f0f0a1ca405c80bf01be0d9407780f7018614fc77786411c2503be0b0803f26aa3982061c01102ea1eb4047844301fa199c81740bf812e176c92c936281733b349aa9332816f339402284991d5a3abc6fd86b924da06243ca8cb326aa464c75083351ca102ce04480650042125c2a584d30622145c456802500723394022849900224c3c02c836306de037c04b80b316ba2d6c5918b3d0d7205841fa80f1169e4d5405f847304062abc21c8aef0bda029c321876b236a1ccc3f684cd02f502ce04b810d01660fd403492fd0a1e05843cd8e6b0f0a176c22d40b3821a12647568eaf1ca21ae40b0818926c632cc38f93550185022603280210622145c456802500723394022849900224c3c02c800106c60dbc0448b5d16b62c8c59e8ad90d7205841fa809701e22d3c9aa80bf08724a7457740898622146c4568ce5008a043404492fd0f2a457c059857d1a9a53149aa916f1b0a058489f81411a7502ce08692fd228a1f8c034851102c248f473540899d5a359472893e5012e058486d4025804245fc02c8ec300ca00e40108ce5008a3b0435c8025115a125c1888b470a96146c26b80891c0249b40c48795197a457c9aa931f22de464c75a8dc91c62396433c8ee081133394022930f1d36139429f849906c60dbc72c80df031232f49aa931f22de3ad46e48e31080219e4096807fa6161712012c0591d860194010803900020d8c1b78e591ade0584456849706222d1c2a5851b0312135c65e931f22de372440d8e30804300941f18059004a29940328039004214e41b8836706e647648d580011482037c4cb80e914b5008602c802514f629e435c84990a7e00e4532853300ca02248e88a5b09ca00844cb91d709f6146c13a8a6d087a10040b886ef0be6282c1ce82a713a23cc40af8a31025e3cda010ca6514b60fd453c86b9094a14cc0078143021a19548a287e30166154c4f1807f02421b7c06f90310bb20acc87f90cd07f240548019037004204ea059c36306de290406f80a582c202e2044c059004a12945328065007200041b789f501421a8c2ed8fbf23a2296ca1e895a80cb016401c800f004a293c0328ce51d19019601c800f00b2009452788ad166200e402c800f1cfe0094527810d0312329c9aa930f1d0e39d48de813d0651016605b8539062200e405b80b323b20dc49b08121008a01641b980df00260d9c01280a100ca025c0f180a502c2262a032c0b701660dcc01c80a100b2037c0099361008a044431e91d30f3e1d5c03291d906e2048489584d706ce00944c889db03120d144e5916129c215d415c81ab0112086a059c0b722fe02ca076c4a5001e043418a40e588fe0fd425291bd205e17b4866943d0c2d03860078b290312142a059c0b700b200e4007802514a60f8c339853923ae003c52492010a0a0fd425284eb0a661b4c4c6810d0caa1e6c3be80e1097a122450a8cdf085a167c05985d1149502ce1fa847f087a46f493992b108ba02cc2b940e186d60dd40768522816f038445680e5007202dc0708ce500220114987805901de18dc07a80ff08060fd48a287e3020a125c15e81130aa6076409080b482270d8c1b792d701be1aec2904105816e) (ReplayFast.packedGroup 6 0x14c1408f8f032a4b92027c1610f59009e05c80270a7e005401086d10a3645bc9b08045093213e489582750262013c4d289b71362269c4d6897f24da100433c812d09ca48aa027c015004e00849b084f904ea04c405c804f0a7e1b4428d916f008a126489580f506ca02dc07d80ff150a2a445438a8d0c821004626867909ca11d402985b90f2903fe27480f7021e49b43cd879f0efa1c5407f83f5009a49cc9388bdc81ff2fa48658bd881ef13a429f8499178e2f045e583f501ed03ee29f8499152e51a46068be3183e13a407bc12d009a19e422f40f5802a009c01080f389f21b4428d912b0e720df41d784de818b029c056888e809f009c29f801500421b4428d916f09f22f6c33c80b9180a09d400a802126c201142728bc90da2146c8b78bdb09f244ac60b8499182204c42008a8f24da04b49154027804200549b080b90aee009c1b780a109f244ac1b180b70da2146c022873904ea0224a7084df07020fa4029805507ea013c02e897f13620afc460405d812a0a047c74055981a26b45f48b9d180e176c04a82810422098411c87470f11013e06f81571741009e05c802109f200541b186d10a3645bc6028bdb17d619e40448027025a2a3a013d361008a139429f849904ea53846088bb5004b10049528ee0802b008489b8015001e00840128e83004e013c65580550316017202ac00f0206013e0078df9009e074c05e91d7014e14dc748811111fa39e497e879523b60c942458e8a809f46740078384804f00540078025004e013c02a805d915a294a02ac00f00b9013e0078102804f005400780250042467401a8e9100aa0e12012c027002a0094010919d009d01ee866943d0c4101ce0c48b2a809f012c027805fa6c203d2027d219031a003c24c804f0d7201cc2868a150a0a057c08892fd0f2a4e6402f4073a732024c252800f00ce19040c587391946142c0a6847d0ca1019e007818b18d9013e03d84b4804f00941bc8021233a009c0e980bd23ae0f14248848b0a6e172a013c02500ce00848ce8015001e02e4013804f26c20e62027c53f001e12640769399007213941fa92fd0f3643943c2804f131a289c5258679025a46ea027c00f032a44c45964039801e14140ca8b28804f003c52481951655009600a8021004a009c01c81230a7e0634007919d243203d424c804b009e057c03d86b90316045c9cc85050cf204bc52584e523d9013e8ce9219024603d4025800f0a1605344e3806d09ca12149cc8d1d0e5e328a025c00f007b153452440398042074c05e83ef007203cc0444027804a00540c6800f004213e48ce80350172009c5948833106a2cbc4c68b2b07ea13940498485007a16cc062862b0cae1acc9588b2d091610fa01ecb29165626342428b2f09ca0fd40398abd009e4534596848b1e1a4a4479e4027806a467429f94c3006a003c27c810d01ee155401e83071a1a01cc0258026807b043400784f9018a1aac025803c81ef13a424c800f0cde03dc31586d90f2a06549cc8505144e292c09691ae81ef043400780c500961ab401ec59d032a1ce4524850508fa1e5a013cf171e3215941fa8e1f066e33f2012c02109f21a0435986af0c920bfc1828307004a22b409b843726e247c42c7832303fe00f40ef81d1094e09a4131837b22ce179c0138248804b008400a8025233a003c42a40f580ee062c29d402580421a0427c86af05fe0092061c19514910096340813f06420f2c27c89f7101215b200ec50b08ea14ea00ac021233a008489b801480331e5423a4015802a0b8c00c8025003a300c54c8c2d081a011e29881d308fa122c610843d008d007600a82e30032009401084f9003a1c2c35c8a8b01ea05dc07b837917ce08d401a85fd24322fdc242815d07ea030c5fd83d7091615dc85d40f7a7321c2c35c80f517f603dc5e2921917ee4ad43c690e526c207842fe40f786d2486406f8bf704c21f5495a40f596da47449cc87e101122fdc5fd8bd706f231341e28bb0803b00541718019004a00846008a97003a155a061c3f7026e030c18381f4803b074c05e91d70922122c05385370112303460f8c2506f20a2c1e2804903f9005600c8025004200544bf89b9003a4e644d8401d936e1ae439c84910a0a007428683e30802126427292a9134e472c1fb859d01df18ac354401d8a0a05dc34d808907020de40ab855c802b00640128021002a2a2c6019399180214c45fd873909222fdc00e8b6d256a1e343c891390fe2448c8ab862b07ee2f5a00ecc010d721a6c044838106f20f14150401580424e64012801d0a62006400a8a991842120421e840d008f00840e980bd23ae12440538537181e022438d8c2717a61e3412184e50c8248d200ac025003a006401080152432011c077819316de2d9c035936116e901ae298806a81df008401a8369032629fc5b5825707121f8419c83d72179011e35c8193008d02ee2428481180d011e5b9852716c5005600e8019004213e439c849126c2011c1bc9147017602f409983c5002a171c0a940bb950a2a4c16c8a86808f4d8401080250032007439c80bb092211f435c85310d1e0da4044804715120a7c410881f15222a345498a87227e10f420084e507ea19e48a987ef0fea118c31f86330ef61dcc2f885ef0836065c2d040bb89220dfc050808901762a0200ec019004a00846168a972732)) (q (ReplayFast.packedGroup 6 0x14fc0118021002a46744d689af133a01ac4bf93610fc2011439c9399134e1264272847d136219e40978d1d08021e84315801880d7008400a805d004646744ce89af017226b429f84ed02564d8436891372732011429489b7136212642008089134a101c035879511821bbc3d04089887a12641b1836f135226840ae92ab04d50176044801500424d84022873908fa02e40119399014a02dc35c80c501920fd402e80ab0fc2347431584750f2a1e6c3b191db0f0a4ad422b8bdd17962e841d3836517da058c8a540ab87ea13945488a850156190414580e3256101760108015004602e439c847d26c2011404480a501920fd4368852900ba3474315830702a2487c0248f2b0b3a108202ec0d7004200541b780a126c202e42bb80230e7211f40228089014a03241fa80b7018a4e64548805d150202ac1f486310516039c7c740c98042005401180b901121ce423e9361008a029405b80c50d724e6424c86d10a5214fc5468c070fc210f40558bd91fea2fa402d8351020a17cc5d940c58d724e649b080450e7211f453f8b6f16e6095c3f0843d1a3a2da43158c4d08ea1aa40648b650f2a16742ea82a723b6509c30c40b7a732126489b853f181a2a5c5bc8c1f09ca1f8420092b517c617343c740a5a7322a3c6028b7118221f8427280ab08022f6c33c812f074e29d403c850f0e3502260c78021002a008c05c9361008a13a49cc80890da214a489b80d716f22dbc5b98257009a49cc8a6828b0ef2025405682cb21ca2d8c1538f3124da0dbc07b40898286035c0ee405d80420054547802314fe02e4546836306de00d454480a1150201142bb83a10c623e9202dcbe906ca2e72029d0f9008a048408780e4808f1b7c22884b0804f0584027871f02e9009687383070d5a1abc217927a804700848ce802109f209d405c8047004e008c012801500424d84022873908fa016c029813113362d049fe8b53160e024c27286412561014e05c80270046009401080150da2146c9b0873909f20dbc04484df0aee028456e899b27fa0fa402e805280b7008427c80b9002a011c011802526c244ac5af8a7d016e04c2027c6bb009d011e0138023004a008427c912b185a2a648c58046804f008c012801500421b4428d916f26c2011427c912b18323b145a58e3526d61a6c8a4839d231639741c0810914d21aec2ad8d7306de04c470282890c8246a474f856122f9008e010919d002a00849b08045014a0434012802700b613a4368851b22de1ce423e83df09f21a3c13a91d1018a00040ca8711146a297c5388a230fee0fd4200942d0c820cb439d86930166008c21640c5802a47440528027004a4d84022836306de065452f8a4501d227e2052c021002a0094013814309f226e49b0804504ea47446108c0f05e60314145405b89f244ac616819502a9009e010919d004a30640ca8a68804b00848ce802109f209d407a8015004213e48959361008a1b4428d916f004e02e402d8025014a03cc07d86b90a7e12642948131132626244c585fb130d03d600a802109f244ac9b080450da2146c8b780270172016c01280a501e603ec000873926d604844c3811101e903ee5198a2114ba266408892fd26d61e5417e8a4281e70294012805b002a4d8401084f902ce2642052c0f30d72008427c801522564d8402286d10a3645bc05c805b004a009c00080a502860484274810d0a7e1264294873904ea03d407d92fd0f2a03fc33c812d0f42100450d8f23147903fe5168335144903ee50b8a291e4628e207ac365075e028406f80970bb63d7c7b186f10c0e3d92079c021002a4d84012814302420114013810d0002016c05c86d10a3645bc27c912b146628841678f2314860d948ca80a101be15540ce8f60814b13a429f849914ce295450c8a2b24da19e409687950f4209d42008a60804b008400a84f922561ce423e9361008a02e402d802706c60dbc01280a501e61ae4368851b22de09d404494e1131e264c4c48c4d130903ce52e89991a3a0c1c8a440a58042005401380b900b60d8c1b7802501122642012c6d10a3645bc9b08045093213e4895810d09d20294012853f0da2146c8b79361008a1264294873909f209d426f838100a603cc1fa92fd0f2a1e6c3cf915f0f0a1ca405f80df24fa279a079c9ed147203fc52b4025947629545158679025a14fc13a94e114c2009450240a594ce0b3c52180a504b1016e01380f50172005401086d10a3645bc9b08045093214a439c847d09f244ac13a813100b61ae407d8093032a03cc1b2810709ca0fd408981110c824bf49588795161e0bf458f411395fe06b457b41078a7e2ce457d8b1b0bf62c2a079c021002a03d4079410584c21f5423340fb804213e400a912b0e7211f49b080450da214a428d916f004e02e407a82750262016c29f849901f62bf45a18b37161a0444320840109ca19e425687950ec61e848fc812923262c7207dc195004d016e02d8093032a2d4459f832b160903d607a8021002a0dbc0509361017215dc1b180270a7e1b4428d8045093214a439c84f904ea022426f838107d2014c07d8093032a040c1fa8faf00ba037a081cb39042a2c6c07fc43d0422209a07dc6b9032a2d0c59b8b1d15a612bca52864281eb02e401380b7802a0dbc12c8091004202849b085770da2146c02284f922561ce404484df07d2) (q (ReplayFast.packedGroup 6 0x9e096870f069219dc0138c1b28b6302429e843d0802119477f935080832f7c5ee88c117b100ee6128c1f1182303200cc001263a03541bd847123a2515c9b08021006a00645ff8c0115162f5c2fe822717f62fdc01bc12d0cee0c3a01ac00128ae002c06381d3017a475c1f78c590076146401b8085019e07140d982af047e10241244019800211c406a936100322a545448a9715260734543401980024c7406a847126c20f541ab819b0e1e0d2403b85230032269a00fc6c10a72151c26a9199287217e42fa8629003d00b6278865f01a5009e387825500fa0912012c00128ae002c06691e724d20bac03a81a50b2e010418590d50d92102c0d982af09550086000886310ca0084011c4f90fbd0086010802d23b22a3c1b88294804330540008c1700422dc42358bf906c62fac011930f180a22b4188919728ae2a3c28c84d5182204ac88a91cf0dfe2f6c5da82c30bda19dc031949a8047305c000802116e211ac5fc836317d64d840f984e7135e07743c98bdb0cee04bca6a945723a230441618d6b180900869b081f3263a03542388bf917d607345ed40198cee177200ac30504550006010919d004a008400a802300ba006401a8027008e4d84022806b0312000439c847d09f202ac0c58a2313360444320811f25fa02cc51a879501be1d8c1b28a4526d205f2055c18b14f901ae01080150046017400c8025006a009c0239361008a1264008873908fa13e466a8c7b0222190497e80b30f2a31541b28c9d0d7605841e882751991011e660818b233a29a2013c021233a00541b78021006a4d84022873908fa009400c805d0046009c023818900d629f44fc80ab133501ae010802300ba0064012873908fa00549b08045006a0dbc013818b008f275466a8c55032a02cc0ed8ab2806b00848ce80250032008c01a818b0172297a01ac18313a9009e0128019004633040c58a68804b00640108025233a26e2012c01500424d84022801900ba30b40128bd30c82306405c8c0f08ea1e548ed802316f613e495a8026804b00540109361008a1264011801916f6017461684f906c60dbc5fa86bb02c600946078243233a30b460c8ba90a6226e404a80f1004f09d461040258042008c00c8b7b0e7213e498780251372063c54c40198042467400c803500020314035801500424d8402280b7008e1ce423e802700ba13e413a86b90312057c06b80df06ca03744c98a1b147a047c08883a1145a032497e40dd82be1264299815d07a2284c3ca81c881af0fd424c8533012e02cc0789480818b0064035801500424d8402280b7008e06240af80350002009c02e84f9233a0312064c7ff0f2903164cc8a21023e044451992fd0f2a1e7c3b1872923f24d8c1f08a42808f006405b815f002a00849b08045006a01ac01380b900ba467424c8533142e297408886410d724e6452b83d10e3e1e543ee804702e902de010919d0042008c02e80b9004e006401a80c5002a4d8402284990e7211f403585330a7e27044e981110c824bf405993990f2a26f44e68365087a013c4e24035803201ac00a8021006a0114064805d0172009c1b1836f0932035c0c483f509ca057c8ce939901ba02dc04b898313e2037c3f084012552279a05bc05d0032009c035801506c60dbc0108035008a1264064815f0172035c1fa919d2732037435c81890e7211f429980b701e2264a06ec53314de290c2be819d0d7e03c206bc15f0e7211f42998215012e46749cc8a5d14ae1ae42ed8698819300848ce80210046017400c802700d600541b78035008a1ce405c80c5019211f44e989bd1302025c05b40c987ea043432a879b0f3e1e14394919d0a66274c05f89bc818b46744e4406b804e006405c853f00ba008c0108015233a29544e58a6700d628649b09399008a298424c84e502221904200818922fa26443ca87e1145619e49e0406b80ba009c00a8021233a299c35c80190a6a008c4e5815f0172295429f8363006a28ec02281890742126427289910fc24e645158a610cf204bc20087ab0f4a3cdc39a87ef03ce526a013c019031600640358027002a00849b08045032a4e64242809301ae017401180a5198e2aac3f080b71a3a32140008c730c5611d4059879501be1d8c1b291f9192902de00a802126c201141fa801901720dbc2bb80a11f5e037c055c1db016502961fa84e501260ff489880dd00cb0c4c3bf40278032062c00a802126c2011424c9399003201ac0498533017214fc02e8023196a32bc21e806518de044405280271921029600a80210172008c0359399195e017465a873908fa0d941a8821518ba02b42f9810480cb10f402e80b9004632d400a9361008a126400c85330a7e0d8c1b78c91042a013c032406b803201740118021002a01ac9b08045032a02940c59399155232fc6388cb90fc219040888c8322fa1e543b191db23f212bc649835118bd029600c818b01ae008400a836f014213e41b1801900d64d84022819509ca1264008873908fa4e6429f805d00462aa465f8cb91926312c96f87e10d7210040b08c830cf20e6c05287a51e6e1d9c39187170fde0a5c0ba86fb041e04242308151243e01241478f2b0c2208c407540a580424d84008873908fa13e409492b702b20424183804902ea1ab4391859d083d01ae00c80b90046062c656405da26e008200cc05d0172) (ReplayFast.packedGroup 6 0x14e42f486e925024ec4329860f002e00240d181a7013a092200ec027002a00041bc8cd701aa00744da8127063626744d389ab0cfa13e4a2b80d104be06444bf928d133e147414181c329223f2200ec027000200541bc80d528ae0f1c0688219003a097c102819326c2474427d8bff0bfa2fdc33e9491251a0fd42aa82831fa100760009457001600541bc83c701aa001c4268b7716e62d9427c86272502120405683590bda4754233862b06a61e3487291d10039009e00180150002001c013931d222a0144015802f136e26a44d2899d2686269a017c0150002009c98e8007222a00ac017837d28ae473c068805500c20134021825f0ebd010e160832f0566001c8e79457263a1a3c5bc8b7316ca14c431c86bb087a12041cb80ad00862dbc38d878d0ea246d4872913905ee0bd41a784750dbe04240d5820f008a175416d8248809b00540138001263a00ac0039115005e515c8e7805500c219dc068868f00062dac5f98bed175e097c097863909020e8c021804d00b501865b38bd117862f2c2a0825f0a621aec21e8ff5093204d202ac007239e4c74a2b80d1222a1a3c5f18b6917822f545ee863904be10f4240804317b24d842a980450daa3fda017cbc9182e2fac5b8934317b500ae00a8001000e009c88a931d00060d941d88b9701be2d8ca2b83c704be03447f58782804f009c000801500560ddc1bc8539000e17a4374802f28ae26c49008505080213ac29e89ab134a0cfc4d491d9244247f44bf89a7293a0a64096867705820182013c001002a00ac1bc83770a72001c2f486e900aa00bc315920128ae476491091fd293a0a640138bc517ae2f9c5fd8bf71516461433b82c10a7a13ac200812d00c30eac77b8418804f4764013819b1521009e910829923b202ec0ad827b050e01840cd936100e22a4c54685ed004d01861399361264d01565fc91d903362a3a015c003000203e401589b7135611ac06a850c80771a3c5e2918508f211a2015c0150002335c3479457078e00a401580d1007609740c98bc517ae30045fd8bb10cee04bc31c84810746010c5fb804d89d6100403c92b48087124424185531fe500ee5b68b7909762d945b9870f015a3f92015c0d5000100a65fc8c1701aa105a001c223002a0004001802906ee0df4369853900764d8436880a28053000c000945700520f1c015913b139e4fac4da8c1d177630a42f68481015a0412015c0010006515c0058223002a0dfc29c8087005600ec0c98bff10ba068201dd45700161fec0d089b48057515c005884d03422dda001c22301420054000800700760ddc1be9115239e14e4336821f203201c4305860700c21ba40dc8719000600ac138820a8077000401d926309aa4fac1d886450a9500ee00083c719ae00eca2b8029044600541bf89ab17f62f5c5d88539240202ec21e8677015a021c5fb871b16da13ac200812f074601e201dc001044600541ef837f06ee14e4043802fa3b20812014c86510c6088c00a8001005230540d0862719b20dfa014c00128ae26bc00a8bc9000e00a45fc931d222a473c5b88bdb176a0b0c068832f07461d7c5f583b11fb100a6000801504460f7c1bf83770a72021c05a402787ea1394200804280432ac44e98cb519a201341124015800200540bb802106e20dac00d4021804e4c3c9b080210002515c24b801f115a465c2a484d50a321bfc2f685ff0bea17e4020802906c60dbc15e8045222a417401d80550c4200bc5d2821520fa2e82017c5db00d600bc78d81bb037e052c0c2406b81fa06ec11540558bda18142f5857f041a073c0eb8b8d170a41f45c4402980424d8400f800128ae009c456930f232e135424b85490a321bfc2f68041002a064416e4027a6c200540bb80210002515c8e8801f004e17f4295806b00de0dbc050802929aa0ce412f80d100aa0fd47a68ff101be025403a89b68053008400a800128ae474400f802726c217f4035806f06de030403e8029152a2fc460e8c0b02ba05aa014c02123a20004a2b801526c2009c2fe801f00d601bc060807d01760dbc0bb80290c6e176c04a8101031e2a3203ec52b135a01d604489b080df14ac24c8c0117fe2fec5f38f99076d01ae1b18369180226ac5ff8bf717f6020404a8614804f007c6858014803f009c000401b8a721b040b794570a8e007c26884d5002e006c8cc8441268d0186303905d045500a601489a080ab01545d9405da356146c28c8515092213dc000945700161a2409b941f26de1f048dc85f500ba441c030806b011a091c120862080d708ec037862080c346e42da85a5059a15b202ec137022a0182023d1ab0a32124400094570016473c1e685ff06f6506414e86870d0652fc247401989023d3a00ac0190a72152424b8019225613441b580010d820dd429c8071094613542a480a10da60dd412c80010d8214e4a01860f002a1ba200cc0010032009e33e86d1058a1ce428c860b0dfd00669b080210002515c8e8801916ea2de45bb8b7316de095c29584e70c6e10f423f84030c2a1aa4a0687950f3616742f691db0efa1e14192927308a603642ea899d092e185a00cd1d10002515c9b08021263a03542388019062222b48cb84970a32146c26a84d709c61bfc0bf85ed014e010401d8027044e0a12020ca95152e2a4c548907d1519009e01d8041004e308c60e88c11815)))) (q (q (ReplayFast.packedGroup 6 0x6600a822306fe44dc0018001002a088c1bf8377001e00b400c803b115a157a00cc00300020054111837706fe335c1e38539010e006404b802d02be48040039457001e0624017887922f613ec45680a1297602a4068849d09ea0b543728f431ea608b40458f44805f003c0338af9115a2852016ccd70a72021c9009457001e31b46518ca7193e31fc29e802d23b22a92016c677065e050c085812d26c234e404c4019a402515c005800f1be2150c73d8e211b6639c465081a1025e02bc1d1815f1cfe05ec33b84eb0e5a4d748728a4923a6125c87c81f2802b007c001803f02be00bc016801926c2011424c837106c6005404b85330002515c8e8803d09f622b42a5847d0082176c021818b14d9010e0af853303161a6435d8a408083062c53c403d96462d3c5ad803d167900fe00f802d0032000c9b0804509320dc41b18001263a005404b853328ae326401f8cd123a23314659803d8d76176c23f8698805f000c0c4801926c20114000931d002a515c01784f9058a005c893859d0b6222240778890805f00b400c800326c201141b18001263a005401f91d100d232ca016c01900064d84022849906e20d8c00a809704460004a2b91d1003a00b401784fb115a152ca6a80a108fa00f42ed8637020201040c58a568083057c299818b0d321aec51c403d8002515c98e80d106e2000c34f8f570316032a017c15f0a82126498e80970446515c0178311092e14642a59115239e135438086ff070217b401e80410c2a100c58f85a715d50106299810315cd00f659f8b5128d6233c578402f812e070431b802f13262ce424280b2805f1854992402d808a007424c931d012e14cca2b802109f622b43c9854b29aa11f401685db0c6e04046578c911902317429e843d04220e5c413402d998e32d405289d280432aac5588615154d00760c4931d0a66515c086801d0622125c28c854b09aa1bfc2f680210bb618dc45c879f228a1ca43f183ed26c5008666391bd1969007625281430d1e025c0108195139a18544e440198006005404b82230002515c0078019003a0dec3609201024a00b473a8e491d1a3a1c27283fd02c201240348423005e22b401d401d8032000c00a809704460004a2b800f06d60f1c00e802f115a472405080d10152006c01185db1ea600ec10982c48077003c23d402f8006003c4198017166100760008019000603540c4801b8006003c4428017194d006611180010006003c347801906f61b04900802d003647641b0401b8446000c00c837b0002007400a802f02ee006a017c0970a66003c8ec920128ae2a945968b2922fe47f41fa898d15ca50a40568064803300740018015012e088c0009457001e0dac1e38019005e05dc01185db22f622b405080d101523d5c7a994bb21f2184443a402f802a00741b5801900020354014d3610a75006600083c70d1e000c04b822328ae003c252801902ee008c2ed8637005222b405080d101523d4c02b8f548053003c596818b0c2a44d44c64023801e2ccc0c588ad14a100661e3822328ae008c06a8ca3154a1854456850b0142143406880a909220062011c4b523922cca00ec68f002a088c001800f0002050c00e837b0d824804016917f06c2065451b80e9148d00760a1868f002a000c007800106d64d841b081890a66003c252810d003a22e43cd879f23a203543c28729029a02fa00ec0d5096900560018001003a4c7400a8023031200a4015919d1016005a015cb47115a2992014c01d002a0004001931d0316008e0009457001632f44468022802b00740019361008a12641b180150002515c273802900561504017803b0d7600f418888ad261e14645a18b37222a473c2008b0d15d219dc097807e807b1504a2b899114c21e4c8e894d5145629545028677025e100403f403b963a22b451d402f8006005400e836326c20114014818b005700741b18001263a088ca2b80031552324c65c88ad0f26535405089cb1906317c06892df015a0a041cb8f4707d23d2a014c001263a000c29a82230c6e22e408681890f3e451464987290fc606540b086bb02ea272c36f808f092e0af42ea823d00d6188200ec0150da6088c001800f00020dec014801d165500a600788ad239200f200ec00f0312035465040178002515c0058022802b00541b88001263a32fc001801703122d2200bd31d197e22b40c58a66802b0004001800f0a863a0400a865d0c9615ac03840158006003c1b58e450002515c0058543034239fc360853904461ba436285e50896178418f86051a3607a48bb905d1b660bec3148211040e355413e8cfe8007000c8bf8003002e0054000919d115a0072013c677025e0c3a00ed31d000e44549878ce5008a0074090855328ae125c8cb84d50dfe17b40138041151d009e2ba8c151816014c60e401d979e2f245e08bd1150a2f1c91d86370cee0c3ca2b8bca802f000c8bf8003002a00041bc80d5092e22b487c919d0242335c00b83330452308a00bc55319ae048401d8029002e19dc00e802708d61164612402796f214ec53f85310e1e12da00ed45316cd005e1dd8be2800700540008007004e000c12689b4800700040018027002e00740288015000e445498e9457239e09346148b7717e22f8410086bb29062b1a00ec36522762e9200bc027003a005c89b8bfe802f476489b83568013) (ReplayFast.packedGroup 6 0x5ea2b800f194e328c26185ed237a008200ac00d0012002c456804b0005004e0068009001622b4001805f001a00240058001115a050ca2b8003001e1294297804b005e474c3ca879b23b61e14009818b23a247645258a4706f20c941e380a88027003c651806d0a1a50a48e8814c801700048e491d906f100260018009002a003c0058013154a062c04d4013a33a020a005c00f0abe329a004c0150016000c007800501020004006800723ce002459880130982140c2788537090633940b28e75149e00c467040098006003c0028081000200340039119233a00241bc40158006003c347834b0d1e002c001800f000a0204006800128ae12940768121002600540c48b2d0162474424b80e501c100560008003001a003c002808100161a3c00984a5024203b4a2b8c6d19462a940418497002a4804072850a802b1a3c0164013894a04840768007001e479c26084690a7248042f4917f0dd24a8c81083f50071002e006800128ae002c001800f0a862cac0098e7f0cfa06841bc818924ce3282009c003001e2cac02c800d0006003c6f8868f0002001c00281891942479c710802d267a03e4722400d803e0014006836f00024c7400191d10026093c6284013801a04d4002800d06de037c12c836300024c7400184a50c6e004c00a88ad042a0ce405083f521863ebc18381732065005612c863701be085420191450fc647146224013a63a312c0c48ad3115a532a006c0050002515c001800f01020dd41b4800d058a447400b859d0b62150c49d8923121a24ac498840107ea11fc27281610d760b9c3bc841a801b000c007800501020dd40c683690002515c0068e7f09ba3a1c724853d087a004c00d803b092e22b487c8b31002a0262009c003001e003473f800128ae3a1c21e853d000a02041b48e4906ea13740c68013166200549b08502802b003c24c810d009e1e5497e91d11ce90036001800f000a02041ba83690002003400a88ad003a4d84a5d401d8002000c006800f000a02041ba8369002a050c00e8023115a0634a2b80250052062c52540298932003c21e818b146e291c9558795080500960008003001a003c002808106ea0da400a8143004618dc25288ad09f605dca2b84912356011c28c80a901a20174a0c82ab07a6136c3418fe90cc616ac2c0401d915a000c0078434802b0634a2b800f26c2026424c801503122ccc5968b19087a4aac00e4015801e01ca006c003001e001404083750002515c0068015115a004c25a8ca300da00a430a8021a3a2142a00ac003001e0d2c0068003001e00140408375031a0da40009457093200545998b2d163214f421e804f003b1e5420191d11651005624c800d0006003c002808106ea06341b4800128ae005425a8ca3191e22e429e843d0033013c3ca401580060434273800f000a02041ba800128ae005424b831108e2465c15a930f0a32135437f85ed003222e43cf8715003a0cec0968647029e16740248621048e03f200ece23237a387a00cc00f098a46f473b40158006003c002808106ea0004a2b8025032a0ecc8e88a4b144e18dc01b8038801b000c0078005010232840068b2b002722b40e98025092200d2006c003001e001404083751d02000400681f319ca030a006c00f28ae39ec29e849911721e548e884711ce2127c71040058002088c00a8019000a13e489d912b06f9001600c801504460004001800d012e004c1be93eb000a008400e9361115a154c0e980a10082181c2ed8fbd0316278a00ec3b1000e473c88a801d008a154c090818916b62bbc5818b1307461d0a010c15f27d6025c98e822300424d8445680450aa6074c05088790c0e00ac2ed82e8805701140f28a208043057c04b9457003a011443c818902322bfc30a818b15f64c3c4c3401da7d617d493184d9000e473c111803e800b006400080150446000c006809700260df49f585ed263a515c0028c77198a4d8402291d1022246f465940138002000c00a80070032473c111836723b219b48bf8013043e4d84038860701420114090905d022208747ac40058006003404b800100324c7400a822328ae0df493183b127d6135426c801d000a4d8445680450aa6147c8e881d30142139c23e86070396176c7de40058bea025c00391cf263a088ca2b800b104a027c010804521f214dc6728309090600142bd860f007900868e88020803b17d400391cf0446050c0218143012e4c7411184a5003a04342a9851f02424c3c0508f66801b000c006804d0312062c015404d8002000c00a80070032473c88a9457009a4764336917f24024d84038847d008a17b402a8189168501360008003002a001c00c91cf222a088ca2b837d24c64fac33785ed031201349b088ad008a47440e9847d00aa062c530405582be015443c80578316286202ac15f0122196c502932914a901360af8007239e4454a2b8b4315fa2ba458680af074604bc0bd872d00c6439459b818b23a64c3c24180768087011401fd0f90a6e33941848483000a183c303803d82da08aa006c001002a001c00c91cf222a4c741118cbd18e2320c62f832f007a0d9c336917f043e01c430380a1001a200201ec00100324c7400a8c71197a000c00391cf18be515c65c8223197e18e401e8aa926c222b42a980a11396034496f80ad1ea900f600c8015026a00b60a184a501b5)) (q (ReplayFast.packedGroup 4 0x4c7445691d103a611f4273800500a20e34009801523a61e6c3c281110022007c04981e510f20474287816101be11541b2824a802b270463985512659004e004800326c20114000800d000e445498e8005189631c46418365267a324a005d3610016007c0008003001a002498e9457008a04840098497261e00540c48b4716062d3c59e811101c900569878497197a31dc6628aaf00a632ca009c003001a048400480450016007c0008007239e0014028931d28ae003c0c4818b132d003e63b811101a2154c4e8851f0b523f0a005c00100060034004800500a2002c9b0868f000e473c88a931d28ae011409085530026125c15e930f00f6465c26a86ff0bda003c0af8189072618dc00a811110f240d42269030802b2bfca068afa801f1a3c2a98121071a003c555940d154d004e3478553024203440098189072618dc0da8111031609e47e1401381a21a3c2a98121071a003c1378a9f02223f0a007c68f021a00b401990248017000c000800d000e002488a800500a24c740078ce5232e011426a800b24c6062458e8afd16924d0c586400f8002000c0068009000a014498e813500160624991400b8d1e31c40168aa88013000c000800d001222b40058013002a017c0a1802f115a515c0078111002e00ec26185ed0316474452591bd148d) (q (ReplayFast.packedGroup 3 0x11d400c8a40802f062c50f401583162992007c0d10aa6274428f800f04a216a4a678fee8027002c00481d323a2000c9b08045000222b400f800d000e473c88a800500a24c74a2b8013002a005c0c5801b13e228b41b2933d1479006e8e990e50fa21e548ed818b0c7a139c00d812f0cee4cf436b830f01be0d9451c401b93fa50ec5144017808a00ac31b818b143628440138a16802b057c02b91d30f2a062c3958a051456096c1d193b680270024001800b26c2011427381d308fa474400088ad001a001c88a800500a24c74a2b838d0026005400b89bd13860d9499e89c4802f0024001800b26c201140009457001a) (ReplayFast.packedGroup 1 0x1800128ae0014006800700124c7402891cf003e002c9b088ad002201148e884990026003c2a080150082005c320818b13ea29b452d8365087a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35979 : (runProg 6 (evenMask 217) (s35979,get4 s35979 0) p35979).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [40] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [40] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [46] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [40] 0 0 (by decide))
  have Z6161 := (m.poolC false [6, 57] [40] 0 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [40] 0 0 (by decide))
  have Z6227 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6353 := (m.poolC false [18, 23] [40] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 24] [40] 0 0 (by decide))
  have Z6493 := (m.poolC false [24, 27] [40] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  intro h16 h78 h92 h94 h102 h112 h120 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u30 := (R u94 Z1519 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s35979 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4004,Z7198,(R u1 Z8 1)⟩,⟨Z1027,Z4816,Z1027,Z1027⟩,⟨(R u43 Z1789 43),(R Z5155 u78 78),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u120 Z2823 120),(R Z5629 u102 102),(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨(R u65 Z227 65),Z4208,(R Z7568 u92 92),(R u65 Z227 65)⟩,⟨Z1204,(R Z4906 u78 78),Z1204,Z1204⟩,⟨Z2053,Z5249,Z2053,Z2053⟩,⟨(R u107 Z3035 107),(R Z5766 u102 102),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u65 Z437 65),Z4502,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1343,Z4985,Z1343,Z1343⟩,⟨(R u107 Z2278 107),Z5376,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R (R Z3260 u111 111) u128 128),(R Z6698 u128 128),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z4734,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1572,(R Z5076 u78 78),Z1572,Z1572⟩,⟨(R u113 Z2556 113),Z5498,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3672,Z6959,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z35,(R Z4051 u78 78),(R Z7250 u92 92),Z35⟩,⟨Z1093,Z4836,Z1093,Z1093⟩,⟨Z1863,(R Z5177 u78 78),Z1863,Z1863⟩,⟨(R (R u120 Z2892 120) u128 128),(R Z5664 u102 102),(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4247,Z7680,(R (R Z297 u78 78) u102 102)⟩,⟨Z1233,Z4925,Z1233,Z1233⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5269 u102 102),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3074,Z5799,Z3074,Z3074⟩⟩,⟨⟨(R Z508 u78 78),Z4552,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1409 u92 92),Z5006,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2325 109),Z5425,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3452,Z6779,Z3452,Z3452⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4753 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1588,(R Z5095 u78 78),Z1588,Z1588⟩,⟨(R Z2650 u56 56),Z5531,(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3716,(R Z6999 u92 92),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4096,Z7406,(R u65 Z126 65)⟩,⟨(R u94 Z1135 94),Z4856,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R Z1939 u102 102),Z5209,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2965,Z5706,Z2965,Z2965⟩⟩,⟨⟨Z340,Z4370,(R Z7822 u128 128),Z340⟩,⟨Z1255,Z4949,Z1255,Z1255⟩,⟨(R u43 Z2214 43),(R Z5291 u102 102),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u109 Z3134 109),(R Z5835 u102 102),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u107 Z558 107),Z4588,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1427,Z5028,Z1427,Z1427⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5452,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3517,(R Z6883 u128 128),Z3517,Z3517⟩⟩,⟨⟨Z936,Z4771,Z936,Z936⟩,⟨Z1610,(R Z5115 u78 78),Z1610,Z1610⟩,⟨(R u49 Z2694 49),Z5556,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3794,(R Z7036 u128 128),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z182,(R Z4156 u78 78),(R Z7448 u92 92),Z182⟩,⟨Z1167,(R Z4876 u102 102),Z1167,Z1167⟩,⟨Z2012,Z5229,Z2012,Z2012⟩,⟨Z2992,Z5735,Z2992,Z2992⟩⟩,⟨⟨(R u16 Z361 16),Z4414,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1309,Z4967,Z1309,Z1309⟩,⟨(R (R u107 Z2241 107) u111 111),Z5318,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R Z3184 u30 30),Z6087,(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩,⟨⟨(R u45 Z628 45),Z4662,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1518,(R Z5057 u78 78),Z1518,Z1518⟩,⟨(R u113 Z2515 113),Z5474,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3579,Z6910,Z3579,Z3579⟩⟩,⟨⟨Z996,Z4797,Z996,Z996⟩,⟨(R u16 Z1631 16),(R Z5135 u78 78),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u120 Z2762 120),Z5586,(R u120 Z2762 120),(R u120 Z2762 120)⟩,⟨Z3875,(R Z7133 u92 92),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4016,Z7215,(R u65 Z22 65)⟩,⟨Z1038,Z4820,Z1038,Z1038⟩,⟨(R u107 Z1827 107),(R Z5159 u78 78),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u120 Z2870 120),Z5635,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R u65 Z237 65),Z4218,(R Z7577 u128 128),(R u65 Z237 65)⟩,⟨Z1212,(R Z4910 u78 78),Z1212,Z1212⟩,⟨(R u120 Z2081 120),Z5255,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u107 Z3044 107),Z5772,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z459,Z4510,Z459,Z459⟩,⟨Z1353,Z4992,Z1353,Z1353⟩,⟨(R u45 Z2306 45),(R Z5391 u102 102),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3265,(R Z6721 u92 92),Z3265,Z3265⟩⟩,⟨⟨(R u16 Z778 16),Z4739,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1576,(R Z5081 u78 78),Z1576,Z1576⟩,⟨(R u49 Z2579 49),Z5509,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3679,Z6967,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4068,Z7265,(R u65 Z63 65)⟩,⟨Z1099,Z4840,Z1099,Z1099⟩,⟨Z1876,(R Z5190 u78 78),Z1876,Z1876⟩,⟨Z2942,Z5670,Z2942,Z2942⟩⟩,⟨⟨Z308,Z4251,(R Z7693 u92 92),Z308⟩,⟨(R u120 Z1237 120),(R Z4929 u102 102),(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨Z2176,Z5275,Z2176,Z2176⟩,⟨Z3078,Z5805,Z3078,Z3078⟩⟩,⟨⟨Z512,(R Z4560 u102 102),Z512,Z512⟩,⟨Z1414,Z5012,Z1414,Z1414⟩,⟨Z2329,Z5431,Z2329,Z2329⟩,⟨Z3458,(R Z6792 u128 128),Z3458,Z3458⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4757 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1592,(R Z5101 u78 78),Z1592,Z1592⟩,⟨(R u120 Z2665 120),Z5535,(R u120 Z2665 120),(R u120 Z2665 120)⟩,⟨Z3722,(R Z7015 u128 128),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z141,Z4116,(R Z7413 u92 92),Z141⟩,⟨Z1144,(R Z4860 u102 102),Z1144,Z1144⟩,⟨Z1953,Z5213,Z1953,Z1953⟩,⟨Z2976,Z5714,Z2976,Z2976⟩⟩,⟨⟨Z346,Z4380,Z346,Z346⟩,⟨Z1281,Z4953,Z1281,Z1281⟩,⟨(R u43 Z2222 43),Z5297,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u109 Z3143 109),Z5841,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u16 Z576 16),Z4614,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1432,(R Z5034 u102 102),Z1432,Z1432⟩,⟨(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128),(R Z5456 u102 102),(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128),(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128)⟩,⟨Z3546,(R Z6891 u92 92),Z3546,Z3546⟩⟩,⟨⟨Z968,Z4775,Z968,Z968⟩,⟨Z1614,(R (R Z5119 u78 78) u102 102),Z1614,Z1614⟩,⟨(R u113 Z2718 113),(R Z5563 u102 102),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3833,Z7083,Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z187,(R Z4166 u78 78),Z7481,Z187⟩,⟨Z1185,(R Z4882 u102 102),Z1185,Z1185⟩,⟨Z2021,Z5235,Z2021,Z2021⟩,⟨Z2996,Z5742,Z2996,Z2996⟩⟩,⟨⟨(R u16 Z371 16),Z4424,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1316,(R Z4971 u102 102),Z1316,Z1316⟩,⟨(R u43 Z2246 43),Z5324,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z3205 u128 128),Z6121,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u109 Z660 109),Z4672,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u94 Z1550 94),(R Z5061 u78 78),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u113 Z2519 113),Z5480,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3594,(R Z6916 u128 128),Z3594,Z3594⟩⟩,⟨⟨Z1001,Z4802,Z1001,Z1001⟩,⟨(R u94 Z1653 94),(R Z5139 u78 78),(R u94 Z1653 94),(R u94 Z1653 94)⟩,⟨(R u120 Z2775 120),Z5596,(R u120 Z2775 120),(R u120 Z2775 120)⟩,⟨Z3880,Z7150,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4026,(R Z7226 u128 128),(R u65 Z26 65)⟩,⟨Z1044,Z4826,Z1044,Z1044⟩,⟨Z1840,(R (R Z5165 u78 78) u102 102),Z1840,Z1840⟩,⟨(R u120 Z2878 120),Z5650,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z261,Z4226,Z7607,Z261⟩,⟨(R Z1224 u56 56),(R Z4914 u78 78),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R u120 (R u112 Z2092 112) 120),Z5259,(R u120 (R u112 Z2092 112) 120),(R u120 (R u112 Z2092 112) 120)⟩,⟨Z3057,Z5778,Z3057,Z3057⟩⟩,⟨⟨Z478,Z4520,Z478,Z478⟩,⟨Z1382,Z4996,Z1382,Z1382⟩,⟨(R u45 Z2311 45),Z5405,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R (R Z3289 u48 48) u56 56),(R Z6738 u92 92),(R (R Z3289 u48 48) u56 56),(R (R Z3289 u48 48) u56 56)⟩⟩,⟨⟨(R u16 Z783 16),(R Z4743 u102 102),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1580,(R Z5087 u78 78),Z1580,Z1580⟩,⟨(R u113 Z2605 113),Z5518,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3684,Z6976,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4080,Z7276,(R u65 Z68 65)⟩,⟨Z1107,Z4846,Z1107,Z1107⟩,⟨Z1884,Z5194,Z1884,Z1884⟩,⟨Z2950,(R Z5684 u102 102),Z2950,Z2950⟩⟩,⟨⟨Z328,Z4258,(R Z7717 u128 128),Z328⟩,⟨Z1241,Z4935,Z1241,Z1241⟩,⟨Z2180,Z5279,Z2180,Z2180⟩,⟨(R Z3102 u92 92),Z5816,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u107 Z542 107),Z4566,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1418,Z5018,Z1418,Z1418⟩,⟨(R u45 Z2337 45),Z5440,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3464,(R Z6819 u92 92),Z3464,Z3464⟩⟩,⟨⟨Z906,(R Z4761 u78 78),Z906,Z906⟩,⟨Z1602,(R Z5105 u78 78),Z1602,Z1602⟩,⟨(R u120 Z2671 120),Z5541,(R u120 Z2671 120),(R u120 Z2671 120)⟩,⟨Z3737,Z7023,Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z161,(R Z4134 u78 78),Z7429,Z161⟩,⟨Z1151,Z4866,Z1151,Z1151⟩,⟨Z1962,Z5219,Z1962,Z1962⟩,⟨Z2984,Z5722,Z2984,Z2984⟩⟩,⟨⟨Z350,(R Z4390 u102 102),Z350,Z350⟩,⟨Z1292,Z4957,Z1292,Z1292⟩,⟨(R u107 Z2226 107),Z5310,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u109 Z3151 109),Z5860,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z4628 u102 102),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R Z1488 u30 30),Z5040,(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u113 Z2507 113),Z5464,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3564,Z6896,Z3564,Z3564⟩⟩,⟨⟨Z985,Z4781,Z985,Z985⟩,⟨Z1618,(R Z5125 u78 78),Z1618,Z1618⟩,⟨(R u113 Z2726 113),Z5569,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3859,Z7111,Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z191,(R Z4188 u78 78),Z7504,Z191⟩,⟨Z1192,Z4888,Z1192,Z1192⟩,⟨Z2041,(R Z5239 u102 102),Z2041,Z2041⟩,⟨(R u43 Z3002 43),(R Z5753 u102 102),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z385,Z4448,Z385,Z385⟩,⟨Z1323,Z4977,Z1323,Z1323⟩,⟨(R u112 (R u107 Z2269 107) 112),Z5331,(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩,⟨Z3220,(R Z6346 u128 128),Z3220,Z3220⟩⟩,⟨⟨Z676,Z4690,Z676,Z676⟩,⟨(R u94 Z1558 94),(R (R Z5065 u78 78) u102 102),(R u94 Z1558 94),(R u94 Z1558 94)⟩,⟨(R u49 Z2527 49),(R Z5486 u102 102),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3616,(R Z6936 u92 92),Z3616,Z3616⟩⟩,⟨⟨Z1005,Z4806,Z1005,Z1005⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5145 u78 78),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2804,(R Z5609 u102 102),Z2804,Z2804⟩,⟨Z3884,(R Z7157 u128 128),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4042,(R Z7238 u92 92),(R u65 Z30 65)⟩,⟨Z1082,(R Z4830 u102 102),Z1082,Z1082⟩,⟨Z1853,(R (R Z5171 u78 78) u102 102),Z1853,Z1853⟩,⟨(R (R u120 Z2888 120) u128 128),(R Z5655 u102 102),(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨Z276,Z4242,(R Z7650 u92 92),Z276⟩,⟨Z1229,(R Z4920 u78 78),Z1229,Z1229⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5265,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3067,(R Z5790 u102 102),Z3067,Z3067⟩⟩,⟨⟨Z501,Z4542,Z501,Z501⟩,⟨Z1386,Z5002,Z1386,Z1386⟩,⟨(R u109 Z2316 109),Z5421,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3432,Z6757,Z3432,Z3432⟩⟩,⟨⟨(R u16 Z791 16),Z4749,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1584,(R Z5091 u78 78),Z1584,Z1584⟩,⟨(R u113 Z2616 113),(R Z5524 u102 102),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3710,Z6988,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4088,(R Z7289 u128 128),(R u1 Z100 1)⟩,⟨(R Z1119 u30 30),Z4850,(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z1889,Z5205,Z1889,Z1889⟩,⟨Z2959,Z5695,Z2959,Z2959⟩⟩,⟨⟨Z333,Z4332,(R (R Z7768 u92 92) u128 128),Z333⟩,⟨(R u120 Z1245 120),Z4939,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z2205,(R Z5285 u102 102),Z2205,Z2205⟩,⟨(R u45 Z3108 45),(R Z5822 u102 102),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u107 Z551 107),Z4580,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1422,Z5022,Z1422,Z1422⟩,⟨(R u112 (R u109 Z2358 109) 112),(R Z5446 u102 102),(R u112 (R u109 Z2358 109) 112),(R u112 (R u109 Z2358 109) 112)⟩,⟨Z3489,(R (R Z6847 u92 92) u128 128),Z3489,Z3489⟩⟩,⟨⟨Z931,(R Z4767 u78 78),Z931,Z931⟩,⟨Z1606,(R Z5109 u78 78),Z1606,Z1606⟩,⟨Z2678,Z5548,Z2678,Z2678⟩,⟨Z3763,(R Z7030 u128 128),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z176,(R Z4144 u78 78),(R Z7434 u92 92),Z176⟩,⟨Z1156,Z4870,Z1156,Z1156⟩,⟨Z1967,Z5224,Z1967,Z1967⟩,⟨Z2988,(R Z5729 u102 102),Z2988,Z2988⟩⟩,⟨⟨Z354,Z4398,Z354,Z354⟩,⟨Z1304,Z4963,Z1304,Z1304⟩,⟨(R u107 Z2233 107),Z5314,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3180 u30 30),(R Z6026 u128 128),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R Z4644 u102 102),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u94 Z1493 94),Z5046,(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨(R u113 Z2511 113),Z5470,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3572,Z6904,Z3572,Z3572⟩⟩,⟨⟨Z991,Z4789,Z991,Z991⟩,⟨Z1622,(R Z5129 u78 78),Z1622,Z1622⟩,⟨Z2751,Z5575,Z2751,Z2751⟩,⟨Z3866,(R Z7129 u92 92),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4200,(R Z7512 u92 92),(R u1 Z206 1)⟩,⟨Z1197,Z4901,Z1197,Z1197⟩,⟨(R Z2047 u111 111),Z5245,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u43 Z3018 43),Z5760,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z403 u80 80),Z4472,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R Z1333 u30 30),Z4981,(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u112 (R u107 Z2274 107) 112),Z5357,(R u112 (R u107 Z2274 107) 112),(R u112 (R u107 Z2274 107) 112)⟩,⟨Z3236,(R Z6545 u92 92),Z3236,Z3236⟩⟩,⟨⟨(R u16 Z727 16),Z4726,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨(R u94 (R Z1568 u78 78) 94),(R Z5071 u78 78),(R u94 (R Z1568 u78 78) 94),(R u94 (R Z1568 u78 78) 94)⟩,⟨(R u113 Z2552 113),Z5492,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3653,Z6947,Z3653,Z3653⟩⟩,⟨⟨Z1019,Z4812,Z1019,Z1019⟩,⟨(R Z1779 u102 102),(R (R Z5149 u78 78) u102 102),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u120 Z2818 120),Z5616,(R u120 Z2818 120),(R u120 Z2818 120)⟩,⟨Z3976,Z7189,Z3976,Z3976⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4008,Z7200,(R u65 Z19 65)⟩,⟨Z1031,Z4817,Z1031,Z1031⟩,⟨(R u107 Z1815 107),(R Z5156 u78 78),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2839,(R Z5630 u102 102),Z2839,Z2839⟩⟩,⟨⟨(R u65 Z231 65),Z4212,Z7573,(R u65 Z231 65)⟩,⟨Z1206,(R Z4907 u78 78),Z1206,Z1206⟩,⟨Z2056,(R Z5250 u102 102),Z2056,Z2056⟩,⟨(R u107 Z3037 107),(R Z5767 u102 102),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u65 Z440 65),Z4504,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u94 Z1350 94),Z4988,(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u45 Z2297 45),Z5379,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3261 u111 111) u128 128),Z6713,(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z4736,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1573,(R Z5078 u78 78),Z1573,Z1573⟩,⟨(R u113 Z2557 113),Z5506,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3674,(R Z6961 u92 92),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4052 u78 78),(R Z7253 u92 92),(R u1 Z38 1)⟩,⟨Z1095,Z4837,Z1095,Z1095⟩,⟨Z1869,(R Z5180 u78 78),Z1869,Z1869⟩,⟨Z2916,Z5665,Z2916,Z2916⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4248,Z7682,(R (R Z298 u78 78) u102 102)⟩,⟨(R u120 Z1234 120),Z4926,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5270,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3075,Z5800,Z3075,Z3075⟩⟩,⟨⟨Z509,Z4554,Z509,Z509⟩,⟨(R Z1410 u92 92),Z5009,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2326 109),Z5428,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3454,Z6781,Z3454,Z3454⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4754 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1589,(R Z5096 u78 78),Z1589,Z1589⟩,⟨(R u120 Z2659 120),Z5532,(R u120 Z2659 120),(R u120 Z2659 120)⟩,⟨Z3718,(R (R Z7000 u92 92) u128 128),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4098,Z7407,(R u65 Z127 65)⟩,⟨(R u94 Z1138 94),Z4857,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z1947,Z5210,Z1947,Z1947⟩,⟨Z2970,Z5707,Z2970,Z2970⟩⟩,⟨⟨Z341,Z4372,(R Z7832 u128 128),Z341⟩,⟨Z1258,Z4950,Z1258,Z1258⟩,⟨(R u43 Z2216 43),Z5292,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u109 Z3137 109),(R Z5836 u102 102),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z565,Z4600,Z565,Z565⟩,⟨Z1428,(R Z5029 u102 102),Z1428,Z1428⟩,⟨(R (R u112 (R Z2482 u111 111) 112) u128 128),Z5453,(R (R u112 (R Z2482 u111 111) 112) u128 128),(R (R u112 (R Z2482 u111 111) 112) u128 128)⟩,⟨Z3519,Z6886,Z3519,Z3519⟩⟩,⟨⟨Z941,Z4772,Z941,Z941⟩,⟨Z1611,(R Z5116 u78 78),Z1611,Z1611⟩,⟨(R u49 Z2699 49),Z5557,(R u49 Z2699 49),(R u49 Z2699 49)⟩,⟨Z3810,Z7051,Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z184,(R (R Z4158 u78 78) u102 102),(R Z7449 u92 92),Z184⟩,⟨Z1179,(R Z4877 u102 102),Z1179,Z1179⟩,⟨Z2017,Z5232,Z2017,Z2017⟩,⟨Z2993,Z5736,Z2993,Z2993⟩⟩,⟨⟨(R u16 Z364 16),Z4416,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1310,Z4968,Z1310,Z1310⟩,⟨Z2242,(R Z5319 u102 102),Z2242,Z2242⟩,⟨(R u94 Z3193 94),(R Z6097 u128 128),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨(R u45 Z634 45),Z4664,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u94 Z1546 94),(R Z5058 u78 78),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u113 Z2516 113),Z5475,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3589,Z6913,Z3589,Z3589⟩⟩,⟨⟨Z998,Z4799,Z998,Z998⟩,⟨(R u16 Z1633 16),(R Z5136 u78 78),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u120 Z2764 120),Z5587,(R u120 Z2764 120),(R u120 Z2764 120)⟩,⟨Z3876,(R Z7134 u92 92),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4018 u102 102),(R Z7217 u92 92),(R u65 Z23 65)⟩,⟨(R Z1040 u92 92),Z4823,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u107 Z1828 107),(R Z5162 u78 78),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u120 Z2872 120),Z5636,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u65 Z239 65),Z4220,(R Z7589 u92 92),(R u65 Z239 65)⟩,⟨Z1213,(R Z4911 u78 78),Z1213,Z1213⟩,⟨(R u120 (R u112 Z2083 112) 120),Z5256,(R u120 (R u112 Z2083 112) 120),(R u120 (R u112 Z2083 112) 120)⟩,⟨(R u107 Z3045 107),Z5773,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z471,Z4512,Z471,Z471⟩,⟨(R Z1357 u92 92),Z4993,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 Z2308 45),(R Z5394 u102 102),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3268,Z6724,Z3268,Z3268⟩⟩,⟨⟨(R u16 Z779 16),Z4740,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1577,(R Z5082 u78 78),Z1577,Z1577⟩,⟨(R u49 Z2588 49),Z5510,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3680,(R Z6970 u128 128),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4070,Z7270,(R u65 Z64 65)⟩,⟨Z1101,(R Z4841 u102 102),Z1101,Z1101⟩,⟨Z1879,(R Z5191 u78 78),Z1879,Z1879⟩,⟨Z2946,Z5671,Z2946,Z2946⟩⟩,⟨⟨Z309,Z4252,(R Z7695 u92 92),Z309⟩,⟨Z1238,Z4930,Z1238,Z1238⟩,⟨Z2177,Z5276,Z2177,Z2177⟩,⟨(R Z3099 u128 128),Z5806,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u43 Z519 43),Z4562,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1415,(R Z5013 u102 102),Z1415,Z1415⟩,⟨(R u45 Z2334 45),Z5432,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3460,Z6794,Z3460,Z3460⟩⟩,⟨⟨Z883,(R Z4758 u78 78),Z883,Z883⟩,⟨Z1599,(R Z5102 u78 78),Z1599,Z1599⟩,⟨(R u120 Z2666 120),Z5536,(R u120 Z2666 120),(R u120 Z2666 120)⟩,⟨Z3724,Z7016,Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z158,Z4120,Z7419,Z158⟩,⟨Z1148,Z4861,Z1148,Z1148⟩,⟨Z1955,(R Z5214 u102 102),Z1955,Z1955⟩,⟨Z2979,Z5715,Z2979,Z2979⟩⟩,⟨⟨Z347,Z4384,Z347,Z347⟩,⟨Z1283,Z4954,Z1283,Z1283⟩,⟨(R u43 Z2223 43),Z5300,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u109 Z3145 109),Z5842,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u16 Z577 16),Z4616,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1433,(R Z5035 u102 102),Z1433,Z1433⟩,⟨(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128),Z5458,(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128),(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128)⟩,⟨Z3551,Z6893,Z3551,Z3551⟩⟩,⟨⟨Z979,(R Z4776 u102 102),Z979,Z979⟩,⟨Z1615,(R Z5120 u78 78),Z1615,Z1615⟩,⟨(R u113 Z2719 113),(R Z5564 u102 102),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3842,Z7092,Z3842,Z3842⟩⟩⟩,⟨⟨⟨Z188,(R Z4168 u78 78),(R Z7487 u128 128),Z188⟩,⟨Z1186,Z4883,Z1186,Z1186⟩,⟨Z2022,Z5236,Z2022,Z2022⟩,⟨Z2997,Z5750,Z2997,Z2997⟩⟩,⟨⟨Z376,Z4436,Z376,Z376⟩,⟨Z1317,Z4972,Z1317,Z1317⟩,⟨(R u43 Z2250 43),Z5325,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3211,Z6161,Z3211,Z3211⟩⟩,⟨⟨(R u109 Z663 109),Z4684,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u94 Z1552 94),(R Z5062 u78 78),(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R u113 Z2521 113),(R Z5481 u102 102),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3595,Z6932,Z3595,Z3595⟩⟩,⟨⟨Z1002,Z4803,Z1002,Z1002⟩,⟨(R (R (R Z1676 u80 80) u92 92) u128 128),(R (R Z5140 u78 78) u102 102),(R (R (R Z1676 u80 80) u92 92) u128 128),(R (R (R Z1676 u80 80) u92 92) u128 128)⟩,⟨(R Z2785 u102 102),Z5597,(R Z2785 u102 102),(R Z2785 u102 102)⟩,⟨Z3881,(R Z7151 u128 128),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4028,Z7234,(R u65 Z27 65)⟩,⟨Z1057,Z4827,Z1057,Z1057⟩,⟨Z1841,(R (R Z5166 u78 78) u102 102),Z1841,Z1841⟩,⟨(R u120 Z2882 120),Z5651,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨Z262,Z4228,(R Z7633 u92 92),Z262⟩,⟨(R Z1225 u56 56),(R Z4915 u78 78),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨(R u112 Z2093 112),(R Z5260 u102 102),(R u112 Z2093 112),(R u112 Z2093 112)⟩,⟨Z3059,Z5786,Z3059,Z3059⟩⟩,⟨⟨Z488,(R Z4524 u102 102),Z488,Z488⟩,⟨Z1383,Z4999,Z1383,Z1383⟩,⟨(R u45 Z2312 45),Z5407,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3328,Z6742,Z3328,Z3328⟩⟩,⟨⟨(R u16 Z785 16),Z4744,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1581,(R Z5088 u78 78),Z1581,Z1581⟩,⟨(R u113 Z2612 113),Z5519,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3688,Z6978,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4082,(R Z7277 u128 128),(R u65 Z69 65)⟩,⟨Z1108,Z4847,Z1108,Z1108⟩,⟨Z1885,Z5196,Z1885,Z1885⟩,⟨Z2952,(R Z5685 u102 102),Z2952,Z2952⟩⟩,⟨⟨Z329,Z4276,(R (R Z7747 u92 92) u128 128),Z329⟩,⟨(R u120 Z1242 120),Z4936,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2202,Z5282,Z2202,Z2202⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z5817 u102 102),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R u107 Z545 107),Z4567,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1419,Z5019,Z1419,Z1419⟩,⟨(R u45 Z2338 45),Z5441,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3465,(R Z6828 u128 128),Z3465,Z3465⟩⟩,⟨⟨Z920,(R Z4762 u78 78),Z920,Z920⟩,⟨Z1603,(R Z5106 u78 78),Z1603,Z1603⟩,⟨(R u120 Z2672 120),(R Z5543 u102 102),(R u120 Z2672 120),(R u120 Z2672 120)⟩,⟨Z3738,Z7025,Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z172,(R Z4136 u78 78),Z7430,Z172⟩,⟨Z1152,Z4867,Z1152,Z1152⟩,⟨Z1964,Z5220,Z1964,Z1964⟩,⟨Z2985,Z5723,Z2985,Z2985⟩⟩,⟨⟨Z351,(R Z4392 u102 102),Z351,Z351⟩,⟨Z1293,(R Z4958 u102 102),Z1293,Z1293⟩,⟨(R u107 Z2228 107),Z5311,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3158,Z5861,Z3158,Z3158⟩⟩,⟨⟨(R Z613 u80 80),(R Z4638 u102 102),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1489 u30 30),Z5041,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u113 Z2508 113),(R Z5465 u102 102),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3566,Z6897,Z3566,Z3566⟩⟩,⟨⟨Z986,Z4782,Z986,Z986⟩,⟨Z1619,(R Z5126 u78 78),Z1619,Z1619⟩,⟨Z2731,Z5570,Z2731,Z2731⟩,⟨Z3860,Z7114,Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z192,Z4192,Z7507,Z192⟩,⟨Z1193,Z4891,Z1193,Z1193⟩,⟨(R Z2043 u111 111),Z5240,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u43 Z3005 43),Z5755,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z386,Z4458,Z386,Z386⟩,⟨Z1327,Z4978,Z1327,Z1327⟩,⟨(R u107 Z2271 107),Z5342,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3232,Z6353,Z3232,Z3232⟩⟩,⟨⟨(R u16 Z682 16),Z4692,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u94 Z1560 94),(R Z5066 u78 78),(R u94 Z1560 94),(R u94 Z1560 94)⟩,⟨(R u49 Z2529 49),(R Z5487 u102 102),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3619,Z6942,Z3619,Z3619⟩⟩,⟨⟨Z1006,Z4807,Z1006,Z1006⟩,⟨Z1731,(R Z5146 u78 78),Z1731,Z1731⟩,⟨Z2807,Z5611,Z2807,Z2807⟩,⟨Z3885,Z7161,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4044,Z7246,(R u65 Z31 65)⟩,⟨Z1089,Z4831,Z1089,Z1089⟩,⟨Z1858,(R Z5172 u78 78),Z1858,Z1858⟩,⟨(R u120 Z2889 120),Z5657,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z285,Z4244,(R (R Z7651 u92 92) u128 128),Z285⟩,⟨Z1230,Z4922,Z1230,Z1230⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5266,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z3070,(R Z5793 u102 102),Z3070,Z3070⟩⟩,⟨⟨Z505,Z4544,Z505,Z505⟩,⟨Z1403,Z5003,Z1403,Z1403⟩,⟨(R u109 Z2317 109),Z5422,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3433,Z6760,Z3433,Z3433⟩⟩,⟨⟨(R u16 Z794 16),Z4750,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1585,(R Z5092 u78 78),Z1585,Z1585⟩,⟨(R u113 Z2617 113),Z5526,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3712,(R Z6994 u92 92),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4090 u102 102),(R Z7292 u128 128),(R u65 Z115 65)⟩,⟨(R u94 Z1123 94),(R Z4851 u102 102),(R u94 Z1123 94),(R u94 Z1123 94)⟩,⟨Z1890,Z5206,Z1890,Z1890⟩,⟨Z2960,Z5696,Z2960,Z2960⟩⟩,⟨⟨Z334,Z4344,Z7797,Z334⟩,⟨(R u120 Z1246 120),Z4940,(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨(R u43 Z2210 43),(R Z5286 u102 102),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u45 Z3115 45),(R Z5825 u102 102),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u107 Z554 107),Z4582,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1423,Z5023,Z1423,Z1423⟩,⟨(R u109 Z2361 109),Z5447,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3491,Z6856,Z3491,Z3491⟩⟩,⟨⟨Z932,Z4768,Z932,Z932⟩,⟨Z1607,(R Z5112 u78 78),Z1607,Z1607⟩,⟨Z2681,Z5549,Z2681,Z2681⟩,⟨Z3765,Z7031,Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z178,(R Z4148 u78 78),Z7440,Z178⟩,⟨Z1160,Z4873,Z1160,Z1160⟩,⟨Z1968,Z5225,Z1968,Z1968⟩,⟨Z2989,(R Z5730 u102 102),Z2989,Z2989⟩⟩,⟨⟨(R u16 Z355 16),Z4400,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1305,Z4964,Z1305,Z1305⟩,⟨(R u107 Z2238 107),Z5315,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3181 u30 30),Z6033,(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R Z4646 u102 102),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u94 Z1494 94),Z5054,(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨(R u113 Z2512 113),Z5471,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3574,Z6905,Z3574,Z3574⟩⟩,⟨⟨Z992,(R Z4791 u102 102),Z992,Z992⟩,⟨Z1623,(R (R Z5130 u78 78) u102 102),Z1623,Z1623⟩,⟨Z2754,Z5576,Z2754,Z2754⟩,⟨Z3868,(R Z7130 u92 92),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4202,(R Z7523 u92 92),(R u65 Z221 65)⟩,⟨Z1201,Z4902,Z1201,Z1201⟩,⟨(R Z2048 u111 111),Z5246,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u107 Z3028 107),(R Z5761 u102 102),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z404 u80 80),Z4476,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u94 Z1338 94),Z4982,(R u94 Z1338 94),(R u94 Z1338 94)⟩,⟨(R u112 (R u107 Z2275 107) 112),Z5371,(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩,⟨Z3237,(R (R Z6566 u92 92) u128 128),Z3237,Z3237⟩⟩,⟨⟨Z750,Z4728,Z750,Z750⟩,⟨(R u94 (R Z1569 u78 78) 94),(R Z5072 u78 78),(R u94 (R Z1569 u78 78) 94),(R u94 (R Z1569 u78 78) 94)⟩,⟨(R u113 Z2553 113),Z5493,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3654,Z6952,Z3654,Z3654⟩⟩,⟨⟨Z1021,Z4813,Z1021,Z1021⟩,⟨(R Z1780 u102 102),(R Z5150 u78 78),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u120 Z2819 120),Z5622,(R u120 Z2819 120),(R u120 Z2819 120)⟩,⟨(R Z3978 u78 78),Z7190,(R Z3978 u78 78),(R Z3978 u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4010,(R Z7201 u128 128),(R u65 Z20 65)⟩,⟨(R Z1036 u92 92),(R Z4818 u102 102),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u107 Z1818 107),(R (R Z5157 u78 78) u102 102),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u120 Z2867 120),(R Z5631 u102 102),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u65 Z232 65),Z4214,Z7574,(R u65 Z232 65)⟩,⟨Z1207,(R Z4908 u78 78),Z1207,Z1207⟩,⟨Z2062,Z5251,Z2062,Z2062⟩,⟨(R u107 Z3041 107),Z5768,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u65 Z449 65),Z4506,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u94 Z1351 94),Z4989,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u45 Z2299 45),Z5384,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3262 u111 111) u128 128),Z6714,(R (R Z3262 u111 111) u128 128),(R (R Z3262 u111 111) u128 128)⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z4737,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1574,(R Z5079 u78 78),Z1574,Z1574⟩,⟨(R u113 Z2558 113),Z5507,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3675,Z6963,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4054,(R Z7255 u92 92),(R u1 Z41 1)⟩,⟨Z1096,Z4838,Z1096,Z1096⟩,⟨Z1870,(R Z5181 u78 78),Z1870,Z1870⟩,⟨(R u113 Z2928 113),Z5666,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z4249,Z7683,(R (R Z299 u78 78) u102 102)⟩,⟨Z1235,Z4927,Z1235,Z1235⟩,⟨Z2155,Z5271,Z2155,Z2155⟩,⟨Z3076,Z5801,Z3076,Z3076⟩⟩,⟨⟨(R Z510 u78 78),Z4556,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1411 u92 92),Z5010,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2327 109),Z5429,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3455,(R Z6783 u92 92),Z3455,Z3455⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4755 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1590,(R Z5099 u78 78),Z1590,Z1590⟩,⟨(R u120 Z2660 120),Z5533,(R u120 Z2660 120),(R u120 Z2660 120)⟩,⟨Z3719,Z7009,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4100,(R Z7410 u128 128),(R u65 Z128 65)⟩,⟨(R u94 Z1139 94),Z4858,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z1949,Z5211,Z1949,Z1949⟩,⟨Z2973,(R Z5709 u102 102),Z2973,Z2973⟩⟩,⟨⟨Z343,Z4374,(R Z7842 u128 128),Z343⟩,⟨Z1267,Z4951,Z1267,Z1267⟩,⟨(R u43 Z2217 43),Z5295,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u109 Z3139 109),(R Z5837 u102 102),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z568,Z4610,Z568,Z568⟩,⟨Z1429,(R Z5030 u102 102),Z1429,Z1429⟩,⟨(R u112 (R (R Z2483 u80 80) u111 111) 112),Z5454,(R u112 (R (R Z2483 u80 80) u111 111) 112),(R u112 (R (R Z2483 u80 80) u111 111) 112)⟩,⟨Z3525,Z6888,Z3525,Z3525⟩⟩,⟨⟨Z959,Z4773,Z959,Z959⟩,⟨Z1612,(R Z5117 u78 78),Z1612,Z1612⟩,⟨(R u49 Z2700 49),Z5558,(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3813,Z7070,Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z185,(R (R Z4160 u78 78) u102 102),(R Z7451 u92 92),Z185⟩,⟨Z1180,(R Z4880 u102 102),Z1180,Z1180⟩,⟨Z2018,Z5233,Z2018,Z2018⟩,⟨Z2994,Z5740,Z2994,Z2994⟩⟩,⟨⟨(R u16 Z367 16),Z4418,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1311,Z4969,Z1311,Z1311⟩,⟨(R u43 Z2244 43),Z5320,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u94 Z3202 94),(R Z6098 u128 128),(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨(R u109 Z657 109),Z4666,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u94 Z1547 94),(R Z5059 u78 78),(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u113 Z2517 113),Z5478,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3591,Z6914,Z3591,Z3591⟩⟩,⟨⟨Z999,Z4800,Z999,Z999⟩,⟨(R u16 Z1635 16),(R Z5137 u78 78),(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨(R u120 Z2771 120),Z5588,(R u120 Z2771 120),(R u120 Z2771 120)⟩,⟨Z3878,(R (R Z7136 u92 92) u128 128),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4020 u102 102),Z7219,(R u65 Z24 65)⟩,⟨(R Z1041 u92 92),Z4824,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1833,(R Z5163 u78 78),Z1833,Z1833⟩,⟨(R u120 Z2873 120),Z5641,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨Z244,(R Z4222 u102 102),(R Z7592 u92 92),Z244⟩,⟨Z1215,(R Z4912 u78 78),Z1215,Z1215⟩,⟨(R u112 Z2084 112),Z5257,(R u112 Z2084 112),(R u112 Z2084 112)⟩,⟨Z3047,Z5776,Z3047,Z3047⟩⟩,⟨⟨Z472,Z4514,Z472,Z472⟩,⟨Z1360,(R Z4994 u102 102),Z1360,Z1360⟩,⟨(R u45 Z2309 45),(R Z5396 u102 102),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3271,Z6725,Z3271,Z3271⟩⟩,⟨⟨(R u16 Z780 16),Z4741,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1578,(R Z5085 u78 78),Z1578,Z1578⟩,⟨(R u113 Z2602 113),(R Z5513 u102 102),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3682,(R Z6972 u92 92),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4072,(R Z7271 u128 128),(R u65 Z65 65)⟩,⟨Z1102,Z4842,Z1102,Z1102⟩,⟨Z1880,(R Z5192 u78 78),Z1880,Z1880⟩,⟨Z2947,Z5677,Z2947,Z2947⟩⟩,⟨⟨Z310,Z4254,(R (R Z7696 u92 92) u128 128),Z310⟩,⟨Z1239,Z4931,Z1239,Z1239⟩,⟨Z2178,(R Z5277 u102 102),Z2178,Z2178⟩,⟨(R (R Z3100 u92 92) u128 128),Z5814,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R u43 Z522 43),Z4564,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1416,Z5014,Z1416,Z1416⟩,⟨(R u45 Z2335 45),(R Z5435 u102 102),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3462,(R Z6796 u92 92),Z3462,Z3462⟩⟩,⟨⟨Z894,(R Z4759 u78 78),Z894,Z894⟩,⟨Z1600,(R Z5103 u78 78),Z1600,Z1600⟩,⟨(R u120 Z2667 120),Z5539,(R u120 Z2667 120),(R u120 Z2667 120)⟩,⟨Z3733,Z7020,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z159,(R Z4122 u78 78),(R Z7424 u92 92),Z159⟩,⟨Z1149,Z4862,Z1149,Z1149⟩,⟨Z1956,Z5215,Z1956,Z1956⟩,⟨Z2982,Z5716,Z2982,Z2982⟩⟩,⟨⟨Z348,Z4386,Z348,Z348⟩,⟨Z1284,Z4955,Z1284,Z1284⟩,⟨(R u43 Z2224 43),Z5301,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u109 Z3147 109),Z5850,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4624 u102 102),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1466,Z5036,Z1466,Z1466⟩,⟨(R u49 Z2505 49),Z5461,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3561,Z6894,Z3561,Z3561⟩⟩,⟨⟨Z983,Z4777,Z983,Z983⟩,⟨Z1616,(R Z5121 u78 78),Z1616,Z1616⟩,⟨(R u113 Z2720 113),(R Z5565 u102 102),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3854,Z7102,Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z189,(R Z4180 u78 78),(R Z7488 u128 128),Z189⟩,⟨Z1188,Z4886,Z1188,Z1188⟩,⟨Z2029,Z5237,Z2029,Z2029⟩,⟨Z2998,Z5751,Z2998,Z2998⟩⟩,⟨⟨Z380,(R Z4440 u102 102),Z380,Z380⟩,⟨Z1321,Z4973,Z1321,Z1321⟩,⟨(R u43 Z2251 43),Z5326,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3213,(R Z6165 u128 128),Z3213,Z3213⟩⟩,⟨⟨(R u109 Z664 109),Z4686,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u94 Z1554 94),(R Z5063 u78 78),(R u94 Z1554 94),(R u94 Z1554 94)⟩,⟨(R u49 Z2524 49),(R Z5482 u102 102),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3596,Z6933,Z3596,Z3596⟩⟩,⟨⟨Z1003,Z4804,Z1003,Z1003⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5141 u78 78),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2787,Z5606,Z2787,Z2787⟩,⟨Z3882,Z7153,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4038,Z7236,(R u65 Z28 65)⟩,⟨Z1065,Z4828,Z1065,Z1065⟩,⟨Z1847,(R (R Z5169 u78 78) u102 102),Z1847,Z1847⟩,⟨(R u120 Z2885 120),Z5652,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨Z263,Z4230,(R Z7647 u92 92),Z263⟩,⟨(R Z1227 u56 56),(R Z4918 u78 78),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u120 Z2094 120),Z5261,(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨Z3063,Z5787,Z3063,Z3063⟩⟩,⟨⟨Z499,Z4528,Z499,Z499⟩,⟨Z1384,Z5000,Z1384,Z1384⟩,⟨(R u109 Z2314 109),Z5419,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3339,Z6749,Z3339,Z3339⟩⟩,⟨⟨(R u16 Z788 16),Z4745,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1582,(R Z5089 u78 78),Z1582,Z1582⟩,⟨(R u113 Z2613 113),Z5521,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3707,Z6979,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4084,Z7281,(R u65 Z70 65)⟩,⟨Z1111,Z4848,Z1111,Z1111⟩,⟨Z1886,Z5198,Z1886,Z1886⟩,⟨Z2957,(R Z5686 u102 102),Z2957,Z2957⟩⟩,⟨⟨Z331,Z4290,(R (R Z7753 u92 92) u128 128),Z331⟩,⟨(R u120 Z1243 120),Z4937,(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨Z2203,Z5283,Z2203,Z2203⟩,⟨(R (R Z3104 u92 92) u128 128),(R Z5820 u102 102),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R u107 Z547 107),Z4568,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1420,Z5020,Z1420,Z1420⟩,⟨(R u45 Z2339 45),Z5444,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3467,(R Z6843 u92 92),Z3467,Z3467⟩⟩,⟨⟨Z922,(R Z4765 u78 78),Z922,Z922⟩,⟨Z1604,(R (R Z5107 u78 78) u102 102),Z1604,Z1604⟩,⟨(R u120 Z2673 120),Z5544,(R u120 Z2673 120),(R u120 Z2673 120)⟩,⟨Z3739,(R Z7026 u128 128),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z173,(R Z4140 u78 78),Z7431,Z173⟩,⟨Z1154,(R Z4868 u102 102),Z1154,Z1154⟩,⟨Z1965,Z5221,Z1965,Z1965⟩,⟨Z2986,Z5724,Z2986,Z2986⟩⟩,⟨⟨Z352,Z4394,Z352,Z352⟩,⟨Z1301,Z4959,Z1301,Z1301⟩,⟨(R u107 Z2229 107),Z5312,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3169,Z5862,Z3169,Z3169⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R Z4640 u102 102),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R Z1490 u30 30),Z5044,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u113 Z2509 113),Z5466,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3569,Z6899,Z3569,Z3569⟩⟩,⟨⟨Z988,Z4783,Z988,Z988⟩,⟨Z1620,(R Z5127 u78 78),Z1620,Z1620⟩,⟨Z2734,Z5571,Z2734,Z2734⟩,⟨Z3861,(R Z7117 u128 128),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z193,Z4194,Z7508,Z193⟩,⟨Z1194,Z4892,Z1194,Z1194⟩,⟨(R Z2044 u111 111),Z5241,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u43 Z3007 43),Z5758,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z389,Z4460,Z389,Z389⟩,⟨(R Z1329 u30 30),Z4979,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u107 Z2272 107),Z5346,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3234,Z6449,Z3234,Z3234⟩⟩,⟨⟨(R Z696 u30 30),Z4722,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u94 Z1563 94),(R Z5067 u78 78),(R u94 Z1563 94),(R u94 Z1563 94)⟩,⟨(R u113 Z2550 113),Z5488,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3620,Z6943,Z3620,Z3620⟩⟩,⟨⟨Z1007,Z4810,Z1007,Z1007⟩,⟨Z1742,(R Z5147 u78 78),Z1742,Z1742⟩,⟨(R u120 Z2815 120),Z5614,(R u120 Z2815 120),(R u120 Z2815 120)⟩,⟨Z3886,Z7165,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4048,(R Z7247 u128 128),(R u65 Z32 65)⟩,⟨Z1090,Z4832,Z1090,Z1090⟩,⟨Z1859,(R Z5175 u78 78),Z1859,Z1859⟩,⟨(R (R u120 Z2890 120) u128 128),Z5662,(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4245,Z7668,(R (R Z295 u78 78) u102 102)⟩,⟨(R u120 Z1231 120),Z4923,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5267,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3071,(R Z5794 u102 102),Z3071,Z3071⟩⟩,⟨⟨(R Z506 u78 78),Z4548,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1407 u92 92),(R Z5004 u102 102),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2323 109),(R Z5423 u102 102),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3439,Z6762,Z3439,Z3439⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4751 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1586,(R Z5093 u78 78),Z1586,Z1586⟩,⟨Z2628,Z5529,Z2628,Z2628⟩,⟨Z3713,(R Z6996 u92 92),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4092 u102 102),Z7399,(R u65 Z117 65)⟩,⟨(R u94 Z1129 94),Z4852,(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨(R u45 Z1892 45),Z5207,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2962,Z5697,Z2962,Z2962⟩⟩,⟨⟨Z335,Z4358,(R Z7802 u128 128),Z335⟩,⟨(R u120 Z1247 120),Z4942,(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨(R u43 Z2211 43),(R Z5289 u102 102),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u45 Z3119 45),(R Z5826 u102 102),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u107 Z556 107),Z4584,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1425,Z5026,Z1425,Z1425⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5448,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3496,Z6863,Z3496,Z3496⟩⟩,⟨⟨Z933,Z4769,Z933,Z933⟩,⟨Z1608,(R Z5113 u78 78),Z1608,Z1608⟩,⟨(R u49 Z2682 49),Z5550,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3767,Z7032,Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z179,(R Z4150 u78 78),Z7442,Z179⟩,⟨Z1161,Z4874,Z1161,Z1161⟩,⟨Z1969,Z5226,Z1969,Z1969⟩,⟨Z2990,(R Z5731 u102 102),Z2990,Z2990⟩⟩,⟨⟨(R u16 Z358 16),Z4410,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1306,Z4965,Z1306,Z1306⟩,⟨(R u107 Z2239 107),Z5316,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3182 u30 30),Z6053,(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩,⟨⟨Z618,(R Z4648 u102 102),Z618,Z618⟩,⟨(R u94 Z1500 94),Z5055,(R u94 Z1500 94),(R u94 Z1500 94)⟩,⟨(R u113 Z2513 113),Z5472,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3575,(R Z6907 u92 92),Z3575,Z3575⟩⟩,⟨⟨Z993,Z4793,Z993,Z993⟩,⟨Z1624,(R Z5131 u78 78),Z1624,Z1624⟩,⟨(R Z2756 u56 56),Z5584,(R Z2756 u56 56),(R Z2756 u56 56)⟩,⟨Z3873,(R Z7131 u92 92),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4204,(R Z7526 u92 92),(R u65 Z225 65)⟩,⟨Z1202,Z4903,Z1202,Z1202⟩,⟨Z2049,Z5247,Z2049,Z2049⟩,⟨(R u107 Z3031 107),(R Z5762 u102 102),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z405 u80 80),Z4488,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u94 Z1339 94),(R Z4983 u102 102),(R u94 Z1339 94),(R u94 Z1339 94)⟩,⟨(R u107 Z2276 107),Z5373,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3252,(R Z6650 u128 128),Z3252,Z3252⟩⟩,⟨⟨Z767,Z4732,Z767,Z767⟩,⟨(R u94 (R Z1570 u78 78) 94),(R Z5073 u78 78),(R u94 (R Z1570 u78 78) 94),(R u94 (R Z1570 u78 78) 94)⟩,⟨(R u113 Z2554 113),Z5496,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3656,Z6955,Z3656,Z3656⟩⟩,⟨⟨Z1022,Z4814,Z1022,Z1022⟩,⟨(R Z1782 u102 102),(R Z5151 u78 78),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u120 Z2821 120),Z5623,(R u120 Z2821 120),(R u120 Z2821 120)⟩,⟨(R Z3980 u78 78),Z7191,(R Z3980 u78 78),(R Z3980 u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4012,Z7208,(R u65 Z21 65)⟩,⟨(R Z1037 u92 92),Z4819,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u107 Z1819 107),(R Z5158 u78 78),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u120 Z2869 120),Z5632,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u65 Z233 65),Z4216,Z7576,(R u65 Z233 65)⟩,⟨Z1209,(R Z4909 u78 78),Z1209,Z1209⟩,⟨(R u112 Z2080 112),Z5252,(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨(R u107 Z3042 107),Z5771,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z455,Z4508,Z455,Z455⟩,⟨(R u94 Z1352 94),Z4990,(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R u45 Z2300 45),Z5387,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3263 u111 111),Z6719,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R Z776 u111 111),Z4738,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1575,(R (R Z5080 u78 78) u102 102),Z1575,Z1575⟩,⟨(R u49 Z2576 49),Z5508,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3677,Z6966,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4056,(R (R Z7256 u92 92) u128 128),(R u65 Z62 65)⟩,⟨Z1098,Z4839,Z1098,Z1098⟩,⟨Z1875,(R Z5182 u78 78),Z1875,Z1875⟩,⟨(R u113 Z2934 113),Z5669,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z300,Z4250,(R Z7687 u128 128),Z300⟩,⟨(R u120 Z1236 120),Z4928,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2175,Z5274,Z2175,Z2175⟩,⟨Z3077,Z5804,Z3077,Z3077⟩⟩,⟨⟨(R Z511 u78 78),(R Z4558 u102 102),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1412,Z5011,Z1412,Z1412⟩,⟨(R (R u109 Z2328 109) u111 111),Z5430,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨Z3456,Z6788,Z3456,Z3456⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4756 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1591,(R Z5100 u78 78),Z1591,Z1591⟩,⟨(R u120 Z2661 120),(R Z5534 u102 102),(R u120 Z2661 120),(R u120 Z2661 120)⟩,⟨Z3721,Z7012,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4112,Z7411,(R u65 Z130 65)⟩,⟨(R u94 Z1141 94),Z4859,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z1950,Z5212,Z1950,Z1950⟩,⟨Z2975,Z5711,Z2975,Z2975⟩⟩,⟨⟨Z344,Z4378,Z344,Z344⟩,⟨Z1279,Z4952,Z1279,Z1279⟩,⟨(R u43 Z2218 43),Z5296,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u109 Z3141 109),Z5840,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u16 Z570 16),Z4612,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1431,(R Z5033 u102 102),Z1431,Z1431⟩,⟨(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128),Z5455,(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128),(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128)⟩,⟨Z3534,Z6889,Z3534,Z3534⟩⟩,⟨⟨Z967,Z4774,Z967,Z967⟩,⟨Z1613,(R Z5118 u78 78),Z1613,Z1613⟩,⟨(R u113 Z2714 113),(R Z5560 u102 102),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3830,Z7078,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z186,(R Z4164 u78 78),(R (R Z7452 u92 92) u128 128),Z186⟩,⟨Z1182,(R Z4881 u102 102),Z1182,Z1182⟩,⟨Z2020,Z5234,Z2020,Z2020⟩,⟨Z2995,Z5741,Z2995,Z2995⟩⟩,⟨⟨(R u16 Z370 16),Z4420,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1315,Z4970,Z1315,Z1315⟩,⟨(R u43 Z2245 43),Z5321,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u94 Z3204 94),(R Z6099 u128 128),(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨(R u109 Z659 109),Z4668,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u94 Z1549 94),(R Z5060 u78 78),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u113 Z2518 113),Z5479,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3593,Z6915,Z3593,Z3593⟩⟩,⟨⟨Z1000,Z4801,Z1000,Z1000⟩,⟨(R Z1647 u30 30),(R Z5138 u78 78),(R Z1647 u30 30),(R Z1647 u30 30)⟩,⟨(R u120 Z2773 120),Z5595,(R u120 Z2773 120),(R u120 Z2773 120)⟩,⟨Z3879,Z7147,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4024,Z7223,(R u65 Z25 65)⟩,⟨Z1042,Z4825,Z1042,Z1042⟩,⟨Z1837,(R Z5164 u78 78),Z1837,Z1837⟩,⟨(R u120 Z2876 120),Z5642,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z247,(R Z4224 u102 102),(R Z7593 u92 92),Z247⟩,⟨Z1218,(R (R Z4913 u78 78) u102 102),Z1218,Z1218⟩,⟨(R u120 Z2085 120),Z5258,(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨Z3052,Z5777,Z3052,Z3052⟩⟩,⟨⟨Z475,Z4516,Z475,Z475⟩,⟨Z1362,Z4995,Z1362,Z1362⟩,⟨(R u45 Z2310 45),Z5400,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3277,(R Z6730 u128 128),Z3277,Z3277⟩⟩,⟨⟨(R u16 Z782 16),Z4742,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1579,(R Z5086 u78 78),Z1579,Z1579⟩,⟨(R u113 Z2603 113),Z5515,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3683,Z6975,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4076,Z7272,(R u65 Z66 65)⟩,⟨Z1105,Z4843,Z1105,Z1105⟩,⟨Z1882,Z5193,Z1882,Z1882⟩,⟨Z2949,(R Z5681 u102 102),Z2949,Z2949⟩⟩,⟨⟨Z320,Z4256,Z7712,Z320⟩,⟨(R u120 Z1240 120),Z4934,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z2179,Z5278,Z2179,Z2179⟩,⟨(R (R Z3101 u92 92) u128 128),Z5815,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R u43 Z531 43),Z4565,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1417,Z5015,Z1417,Z1417⟩,⟨(R u45 Z2336 45),Z5437,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3463,Z6801,Z3463,Z3463⟩⟩,⟨⟨Z905,(R (R Z4760 u78 78) u102 102),Z905,Z905⟩,⟨Z1601,(R Z5104 u78 78),Z1601,Z1601⟩,⟨Z2668,Z5540,Z2668,Z2668⟩,⟨Z3735,(R Z7021 u128 128),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z160,(R Z4124 u78 78),Z7426,Z160⟩,⟨Z1150,Z4865,Z1150,Z1150⟩,⟨Z1959,Z5216,Z1959,Z1959⟩,⟨Z2983,Z5719,Z2983,Z2983⟩⟩,⟨⟨Z349,Z4388,Z349,Z349⟩,⟨Z1286,Z4956,Z1286,Z1286⟩,⟨(R u43 Z2225 43),Z5302,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u109 Z3150 109),Z5851,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z589,(R Z4626 u102 102),Z589,Z589⟩,⟨(R Z1487 u30 30),Z5039,(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u113 Z2506 113),Z5463,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3563,Z6895,Z3563,Z3563⟩⟩,⟨⟨Z984,Z4778,Z984,Z984⟩,⟨Z1617,(R Z5124 u78 78),Z1617,Z1617⟩,⟨(R u113 Z2725 113),Z5566,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3858,(R Z7108 u92 92),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z190,(R Z4184 u78 78),(R Z7502 u92 92),Z190⟩,⟨Z1190,Z4887,Z1190,Z1190⟩,⟨Z2038,Z5238,Z2038,Z2038⟩,⟨Z2999,Z5752,Z2999,Z2999⟩⟩,⟨⟨Z383,Z4444,Z383,Z383⟩,⟨Z1322,Z4976,Z1322,Z1322⟩,⟨(R u43 Z2252 43),Z5329,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3216,Z6227,Z3216,Z3216⟩⟩,⟨⟨(R Z665 u78 78),Z4688,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u94 Z1556 94),(R Z5064 u78 78),(R u94 Z1556 94),(R u94 Z1556 94)⟩,⟨(R u49 Z2526 49),(R Z5485 u102 102),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3614,Z6934,Z3614,Z3614⟩⟩,⟨⟨Z1004,(R Z4805 u102 102),Z1004,Z1004⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5142 u78 78),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2801,Z5607,Z2801,Z2801⟩,⟨Z3883,Z7156,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4040,(R Z7237 u128 128),(R u65 Z29 65)⟩,⟨Z1070,Z4829,Z1070,Z1070⟩,⟨Z1849,(R (R Z5170 u78 78) u102 102),Z1849,Z1849⟩,⟨(R (R u120 Z2887 120) u128 128),Z5653,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨Z267,Z4232,(R Z7648 u92 92),Z267⟩,⟨Z1228,(R Z4919 u78 78),Z1228,Z1228⟩,⟨(R u120 (R u112 Z2095 112) 120),Z5262,(R u120 (R u112 Z2095 112) 120),(R u120 (R u112 Z2095 112) 120)⟩,⟨Z3065,Z5788,Z3065,Z3065⟩⟩,⟨⟨Z500,Z4532,Z500,Z500⟩,⟨Z1385,Z5001,Z1385,Z1385⟩,⟨(R u109 Z2315 109),Z5420,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3394,(R Z6754 u92 92),Z3394,Z3394⟩⟩,⟨⟨(R u16 Z789 16),Z4748,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1583,(R Z5090 u78 78),Z1583,Z1583⟩,⟨(R u113 Z2614 113),Z5522,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3708,(R Z6981 u128 128),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4086,Z7285,(R u65 Z71 65)⟩,⟨Z1114,Z4849,Z1114,Z1114⟩,⟨Z1888,Z5202,Z1888,Z1888⟩,⟨Z2958,Z5687,Z2958,Z2958⟩⟩,⟨⟨Z332,Z4306,(R (R Z7758 u92 92) u128 128),Z332⟩,⟨Z1244,Z4938,Z1244,Z1244⟩,⟨Z2204,Z5284,Z2204,Z2204⟩,⟨Z3105,(R Z5821 u102 102),Z3105,Z3105⟩⟩,⟨⟨(R u107 Z548 107),Z4578,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1421,(R Z5021 u102 102),Z1421,Z1421⟩,⟨(R u112 (R u109 Z2356 109) 112),Z5445,(R u112 (R u109 Z2356 109) 112),(R u112 (R u109 Z2356 109) 112)⟩,⟨Z3488,(R Z6844 u92 92),Z3488,Z3488⟩⟩,⟨⟨Z930,(R Z4766 u78 78),Z930,Z930⟩,⟨Z1605,(R Z5108 u78 78),Z1605,Z1605⟩,⟨Z2674,Z5545,Z2674,Z2674⟩,⟨Z3741,Z7029,Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z175,(R Z4142 u78 78),(R Z7433 u128 128),Z175⟩,⟨Z1155,Z4869,Z1155,Z1155⟩,⟨Z1966,Z5223,Z1966,Z1966⟩,⟨Z2987,(R Z5726 u102 102),Z2987,Z2987⟩⟩,⟨⟨Z353,Z4396,Z353,Z353⟩,⟨Z1302,Z4960,Z1302,Z1302⟩,⟨(R u107 Z2230 107),Z5313,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3179,Z5872,Z3179,Z3179⟩⟩,⟨⟨(R Z615 u92 92),(R Z4642 u102 102),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1491 u30 30),Z5045,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u113 Z2510 113),Z5467,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3570,(R Z6900 u128 128),Z3570,Z3570⟩⟩,⟨⟨Z990,Z4784,Z990,Z990⟩,⟨Z1621,(R Z5128 u78 78),Z1621,Z1621⟩,⟨Z2742,Z5574,Z2742,Z2742⟩,⟨Z3864,Z7125,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4196,(R Z7511 u128 128),(R u1 Z200 1)⟩,⟨Z1196,Z4893,Z1196,Z1196⟩,⟨(R Z2046 u111 111),Z5244,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u43 Z3009 43),Z5759,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z400 u80 80),Z4470,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1330 u30 30),Z4980,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u112 (R u107 Z2273 107) 112),Z5349,(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩,⟨Z3235,(R Z6493 u92 92),Z3235,Z3235⟩⟩,⟨⟨Z724,Z4724,Z724,Z724⟩,⟨(R u94 (R Z1566 u78 78) 94),(R Z5070 u78 78),(R u94 (R Z1566 u78 78) 94),(R u94 (R Z1566 u78 78) 94)⟩,⟨(R u113 Z2551 113),Z5491,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3652,(R Z6945 u128 128),Z3652,Z3652⟩⟩,⟨⟨Z1008,Z4811,Z1008,Z1008⟩,⟨(R Z1778 u102 102),(R Z5148 u78 78),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u120 Z2816 120),Z5615,(R u120 Z2816 120),(R u120 Z2816 120)⟩,⟨Z3889,(R Z7172 u128 128),Z3889,Z3889⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4049 u78 78),(R Z7249 u92 92),(R u65 Z34 65)⟩,⟨Z1091,Z4835,Z1091,Z1091⟩,⟨Z1862,(R Z5176 u78 78),Z1862,Z1862⟩,⟨(R (R u120 Z2891 120) u128 128),Z5663,(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨(R Z296 u102 102),Z4246,Z7676,(R Z296 u102 102)⟩,⟨Z1232,Z4924,Z1232,Z1232⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5268,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3073,(R Z5795 u102 102),Z3073,Z3073⟩⟩,⟨⟨(R Z507 u78 78),Z4550,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1408 u92 92),Z5005,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2324 109),Z5424,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3451,(R Z6763 u128 128),Z3451,Z3451⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4752 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1587,(R (R Z5094 u78 78) u102 102),Z1587,Z1587⟩,⟨Z2648,Z5530,Z2648,Z2648⟩,⟨Z3715,(R Z6997 u92 92),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4094,(R Z7401 u92 92),(R u65 Z118 65)⟩,⟨(R u94 Z1130 94),Z4853,(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨(R u109 Z1930 109),Z5208,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2963,Z5705,Z2963,Z2963⟩⟩,⟨⟨Z336,Z4360,Z7821,Z336⟩,⟨Z1254,Z4946,Z1254,Z1254⟩,⟨(R u43 Z2213 43),(R Z5290 u102 102),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u45 Z3121 45),(R Z5827 u102 102),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u107 Z557 107),Z4586,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1426,Z5027,Z1426,Z1426⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5451,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3506,Z6864,Z3506,Z3506⟩⟩,⟨⟨Z934,Z4770,Z934,Z934⟩,⟨Z1609,(R Z5114 u78 78),Z1609,Z1609⟩,⟨(R u49 Z2688 49),Z5553,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3774,(R Z7033 u128 128),Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z181,(R Z4152 u78 78),(R Z7443 u128 128),Z181⟩,⟨Z1164,Z4875,Z1164,Z1164⟩,⟨Z2008,(R Z5227 u102 102),Z2008,Z2008⟩,⟨Z2991,Z5732,Z2991,Z2991⟩⟩,⟨⟨Z359,Z4412,Z359,Z359⟩,⟨Z1307,Z4966,Z1307,Z1307⟩,⟨(R u107 Z2240 107),Z5317,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3183 u30 30),Z6085,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u45 Z622 45),Z4652,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u94 Z1501 94),Z5056,(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨(R u113 Z2514 113),(R Z5473 u102 102),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3578,Z6909,Z3578,Z3578⟩⟩,⟨⟨Z994,Z4796,Z994,Z994⟩,⟨Z1625,(R Z5132 u78 78),Z1625,Z1625⟩,⟨(R Z2757 u56 56),Z5585,(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3874,(R Z7132 u92 92),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4206,(R Z7566 u128 128),(R u65 Z226 65)⟩,⟨Z1203,(R Z4904 u78 78),Z1203,Z1203⟩,⟨Z2050,Z5248,Z2050,Z2050⟩,⟨(R u107 Z3033 107),(R Z5765 u102 102),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u1 Z420 1),Z4492,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u94 Z1340 94),Z4984,(R u94 Z1340 94),(R u94 Z1340 94)⟩,⟨(R u107 Z2277 107),(R Z5374 u102 102),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R (R Z3258 u111 111) u128 128),(R Z6669 u128 128),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R Z4733 u78 78),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u94 (R Z1571 u78 78) 94),(R Z5074 u78 78),(R u94 (R Z1571 u78 78) 94),(R u94 (R Z1571 u78 78) 94)⟩,⟨(R u113 Z2555 113),Z5497,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3671,Z6956,Z3671,Z3671⟩⟩,⟨⟨Z1025,Z4815,Z1025,Z1025⟩,⟨Z1784,(R Z5154 u78 78),Z1784,Z1784⟩,⟨(R u120 Z2822 120),(R Z5626 u102 102),(R u120 Z2822 120),(R u120 Z2822 120)⟩,⟨Z3984,(R Z7192 u92 92),Z3984,Z3984⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35979 ok35979)
