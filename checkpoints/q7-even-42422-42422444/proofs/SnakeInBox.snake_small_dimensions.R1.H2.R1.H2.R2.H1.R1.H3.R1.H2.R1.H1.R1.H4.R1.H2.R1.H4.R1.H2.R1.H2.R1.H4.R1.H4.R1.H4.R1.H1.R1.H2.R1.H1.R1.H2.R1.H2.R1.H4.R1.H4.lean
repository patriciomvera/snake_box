import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit123555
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
def fstPort (b : Bool) : Nat := if b then 0 else 61
def sndPort (b : Bool) : Nat := if b then 6 else 56
def common (b : Bool) : List Nat := if b then [2,4] else [57,60]
def exclL (b : Bool) : List Nat := if b then [1,8,16,32] else [29,45,53,63]
def exclR (b : Bool) : List Nat := if b then [7,14,22,38] else [24,40,48,58]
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
    (degree : ∀ p ∈ [0,61,6,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit123555
namespace Q7.Orbit123555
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

end Q7.Orbit123555
namespace Cert123555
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
end Cert123555
namespace Cert123555
open Q7.Orbit123555
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,61,6,56]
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
  if b then [11,13,19,21,25,26,28,31,35,37,41,42,44,47,49,50,52,55,59,62]
  else [3,5,9,10,12,15,17,18,20,23,27,30,33,34,36,39,43,46,51,54]
def which (s t x : Nat) := if x = 2 ∨ x = 57 then s else t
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
end Cert123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 61 6 56 = [1,2,3,5,5,5] := by decide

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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,61,6,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit123555
open Q7.Orbit123555 Cert123555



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
private def s14429 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 954875279644983372) (lf 286725) (lf 286725)) (lf 62126769446957) (lf 61029942616103) (lf 7822176177757792567324)) (node (node (lf 1187979) (lf 125352782119012) (lf 1187979) (lf 1187979)) (lf 12953567392) (lf 131957436268718) (lf 8855247895680004816936)) (node (node (lf 10404098780955983101962) (lf 7674737322161552801800) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 114912724082885) (lf 3162439) (lf 864790091347263540)) (node (node (lf 1026919682631024772) (lf 8560262115688654241824) (lf 1026919682631024772) (lf 1026919682631024772)) (lf 66526963769431) (lf 810740300963545128) (lf 102263038083130))) (node (node (node (lf 1335443) (lf 1080976068808933452) (lf 1335443) (lf 1335443)) (lf 3959857203) (lf 57731273269289) (lf 810733703289798684)) (node (node (lf 2214731789) (lf 5903588682303826657288) (lf 2214731789) (lf 2214731789)) (lf 125908377182403) (lf 811091) (lf 1080956277062434856)) (node (node (lf 2214846487) (lf 6124985642184786214924) (lf 2214846487) (lf 2214846487)) (lf 14027448519) (lf 3375461) (lf 918833286875807796)) (node (node (lf 3288670217) (lf 7969930296323065118788) (lf 3288670217) (lf 3288670217)) (lf 1835225) (lf 1053941275965161479) (lf 954868680964603968))) (node (node (node (lf 73735) (lf 1053958868151615572) (lf 73735) (lf 73735)) (lf 8120705065) (lf 131957033566376) (lf 8855355975473992138780)) (node (node (lf 10134659219) (lf 7453160220494521352200) (lf 10134659219) (lf 10134659219)) (lf 44535120453701) (lf 3162383) (lf 1080956277599633448)) (node (node (lf 14966841503) (lf 7305676342096147333132) (lf 14966841503) (lf 14966841503)) (lf 101553310987325458780586000) (lf 3162479) (lf 8634085131775761973300)) (node (lf 8633913990596238000266) (lf 69825364418639) (lf 1080969472745799744) (lf 105561572966464))) (node (node (node (lf 352267) (lf 128650914381910) (lf 352267) (lf 352267)) (lf 12953575611) (lf 1974477) (lf 8634103132980131954716)) (node (node (lf 954862087049461892) (lf 7453232278088559411208) (lf 954862087049461892) (lf 954862087049461892)) (lf 48933703852041) (lf 3391789) (lf 1008900880974135340)) (node (node (lf 1368227) (lf 7305631311597431685142) (lf 1368227) (lf 1368227)) (lf 119311307415701) (lf 3449251) (lf 1080962874669400116)) (node (lf 4228243495) (lf 123709957996704) (lf 123151745466379) (lf 1080989262411497544)))) (node (node (node (node (lf 548899) (lf 8634085144969901506636) (lf 548899) (lf 548899)) (lf 91882494649641645491159056) (lf 13208364209916567371814) (lf 6862999529118679597084)) (node (node (lf 1695889) (lf 1080989262948466788) (lf 1695889) (lf 1695889)) (lf 5033730115) (lf 62129856913489) (lf 864783492264230952)) (node (node (lf 12550643867) (lf 7674755336560062316552) (lf 12550643867) (lf 12550643867)) (lf 13758931085) (lf 3195211) (lf 864790092957876276)) (node (node (lf 88859811084653856798556166) (lf 7969885243834116915238) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 8120901719) (lf 92368037265448) (lf 105559961960512))) (node (node (node (lf 1089541) (lf 1026937269984608340) (lf 1089541) (lf 1089541)) (lf 12819161239) (lf 66527500738633) (lf 864776896133988380)) (node (node (lf 3288604689) (lf 5534689829625983565832) (lf 3288604689) (lf 3288604689)) (lf 1026932878448541828) (lf 210015244632158) (lf 954855486825070632)) (node (node (lf 4228112411) (lf 7231790286609372577804) (lf 4228112411) (lf 4228112411)) (lf 14966972619) (lf 3506533) (lf 8265096207105371308084)) (node (node (lf 11342766217) (lf 7969930297422576746566) (lf 11342766217) (lf 11342766217)) (lf 1818778) (lf 98965107179572) (lf 105561170034752))) (node (node (node (lf 1122439) (lf 8855491114249139077204) (lf 1122439) (lf 1122439)) (lf 1531963) (lf 1925227) (lf 954848889755303964)) (node (node (lf 3557007381) (lf 8781325793804024987656) (lf 3557007381) (lf 3557007381)) (lf 48933703852103) (lf 3293455) (lf 810742498980167724)) (node (node (lf 4362346513) (lf 8781695091172493295628) (lf 4362346513) (lf 4362346513)) (lf 132506252353743) (lf 3342703) (lf 1026919677932896308)) (node (lf 164929965760554) (lf 15101321375) (lf 9060401224) (lf 1053954470104891464))) (node (node (node (lf 1400971) (lf 1080987063388258400) (lf 1400971) (lf 1400971)) (lf 12953575583) (lf 1679533) (lf 1053928081826037788)) (node (node (lf 86871553228934) (lf 8781397851398063046664) (lf 86871553228934) (lf 86871553228934)) (lf 12175202411205714526218) (lf 3260721) (lf 1053936877919060012)) (node (node (lf 12148088995) (lf 7969741119849947774998) (lf 12148088995) (lf 12148088995)) (lf 118761551593620) (lf 3219847) (lf 864793391090106426)) (node (lf 12819243183) (lf 6778806339) (lf 1080987064931844192) (lf 8053899336)))) (node (node (node (node (lf 1204357) (lf 8855464088253328293964) (lf 1204357) (lf 1204357)) (lf 106114751733905) (lf 66527500755045) (lf 7822230220953321111580)) (node (node (lf 1433735) (lf 128650914381926) (lf 1433735) (lf 1433735)) (lf 13624729795) (lf 1657386792662138960) (lf 8412580081105698816040)) (node (node (lf 1286173) (lf 8560226073697495678984) (lf 1286173) (lf 1286173)) (lf 5436465223) (lf 3293521) (lf 1053941275965325364)) (node (node (lf 783718705347707014) (lf 8781695105466144456742) (lf 783718705347707014) (lf 783718705347707014)) (lf 5973385289) (lf 92368037412904) (lf 918839882871832640))) (node (node (node (lf 1122437) (lf 116556688965716) (lf 1122437) (lf 1122437)) (lf 12752044182) (lf 66528037642281) (lf 864776898818342940)) (node (node (lf 11879456909) (lf 7969660047360073564168) (lf 11879456909) (lf 11879456909)) (lf 56630687899719) (lf 3187075) (lf 92367030501416)) (node (node (lf 10805829783) (lf 7969660049559096819724) (lf 10805829783) (lf 10805829783)) (lf 16040845519) (lf 3424615) (lf 8855392017465150701620)) (node (node (lf 15637749897) (lf 8781695123058330501190) (lf 15637749897) (lf 15637749897)) (lf 794701) (lf 105562176553024) (lf 8634103152771341254720))) (node (node (node (lf 79791760605864921497911300) (lf 1080980467258097748) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12752216234) (lf 1630361895557480490) (lf 954848891365916700)) (node (node (lf 117108525670547) (lf 7010483398720960593928) (lf 117108525670547) (lf 117108525670547)) (lf 48933166964745) (lf 3211553) (lf 7822284272944942678060)) (node (node (lf 106113677893777) (lf 8560036929110215540756) (lf 106113677893777) (lf 106113677893777)) (lf 1008921229322190992) (lf 3457393) (lf 1026919679543509044)) (node (lf 1417357) (lf 6510338081) (lf 131950724382792) (lf 1008922871206674504))) (node (node (node (lf 7526974222789667537028) (lf 1053965466160939104) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 1581121) (lf 69826572574827) (lf 1080949680932519964)) (node (node (lf 729111) (lf 8560054936911655288840) (lf 729111) (lf 729111)) (lf 15772262603) (lf 3424565) (lf 837768491569725492)) (node (node (lf 12148088965) (lf 7674728322658879438870) (lf 12148088965) (lf 12148088965)) (lf 12617996333166656897094) (lf 3408255) (lf 954865383637680186)) (node (lf 16040452267) (lf 1603338648727339076) (lf 1080989263955099748) (lf 128651317035080)))) (node (node (node (node (lf 1335431) (lf 1080976068271980620) (lf 1335431) (lf 1335431)) (lf 8855234388183685070992) (lf 62129454243913) (lf 810733701679185948)) (node (node (lf 1695919) (lf 128651317149802) (lf 1695919) (lf 1695919)) (lf 55530505183301) (lf 16175194345) (lf 864783495888109608)) (node (node (lf 88521223348365) (lf 8781695088973470040072) (lf 88521223348365) (lf 88521223348365)) (lf 6375989319) (lf 3178845) (lf 7822338320538517733428)) (node (node (lf 57727649128487) (lf 8781695110963702595632) (lf 57727649128487) (lf 57727649128487)) (lf 8120967257) (lf 98965106786356) (lf 918839885153534016))) (node (node (node (lf 13221601413) (lf 8634103163766457532500) (lf 13221601413) (lf 13221601413)) (lf 434217) (lf 108807751488355205353373736) (lf 85769960620060)) (node (node (lf 11879587985) (lf 6272568599774962565128) (lf 11879587985) (lf 11879587985)) (lf 113263053914246) (lf 3383707) (lf 1026913082071089192)) (node (node (lf 12819095707) (lf 7305586270103599759372) (lf 12819095707) (lf 12819095707)) (lf 62127843418185) (lf 3359083) (lf 1053941275965440052)) (node (node (lf 90068884532267569981440010) (lf 8560289168072744091736) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 630813) (lf 1008911878707740736) (lf 1053947873035337792))) (node (node (node (lf 92368171745412) (lf 1080989262411497558) (lf 92368171745412) (lf 92368171745412)) (lf 1564735) (lf 1925349) (lf 8412724189696705167388)) (node (node (lf 117110136283269) (lf 7969714090555602108424) (lf 117110136283269) (lf 117110136283269)) (lf 44535120437257) (lf 3309863) (lf 8412634126500250615852)) (node (node (lf 1008894837821505680) (lf 8560226080294565445652) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 5839167571) (lf 3252619) (lf 98964503052340)) (node (lf 4228259887) (lf 123710025113761) (lf 9329164360) (lf 128649974693960))) (node (node (node (lf 647185) (lf 123153759010912) (lf 647185) (lf 647185)) (lf 1441187619047604256) (lf 110620845065368920025317422) (lf 7084360464600666636328)) (node (node (lf 270345) (lf 7305793433487435923464) (lf 270345) (lf 270345)) (lf 8634004080183119200394) (lf 3244351) (lf 864790089333997620)) (node (node (lf 15369412741) (lf 8191246163922941165590) (lf 15369412741) (lf 15369412741)) (lf 48934106603593) (lf 1026906486007955484) (lf 1026922977675739194)) (node (lf 1450033) (lf 1908965) (lf 128651921129578) (lf 954875278034370636))))) (node (node (node (node (node (lf 548869) (lf 1080976068271849548) (lf 548869) (lf 548869)) (lf 62126769446953) (lf 57731273252903) (lf 756690507358601244)) (node (node (lf 1187975) (lf 8855491123045232099428) (lf 1187975) (lf 1187975)) (lf 12953452704) (lf 131957436039342) (lf 810740299956912168)) (node (node (lf 10404224882845061103626) (lf 7969885227341442498568) (lf 10404224882845061103626) (lf 10404224882845061103626)) (lf 14027432139) (lf 3227975) (lf 8633941016587685855284)) (node (node (lf 1026919682631073924) (lf 8781695102167609573408) (lf 1026919682631073924) (lf 1026919682631073924)) (lf 6510288983) (lf 864783496492089384) (lf 918839882200711232))) (node (node (node (lf 1597587) (lf 1080976069211586636) (lf 1597587) (lf 1597587)) (lf 1482805) (lf 66528037642341) (lf 837755300651417628)) (node (node (lf 3288473613) (lf 7305541231908302716936) (lf 3288473613) (lf 3288473613)) (lf 125908377247941) (lf 203416228479026) (lf 92367030386728)) (node (node (lf 4228128799) (lf 6272559594774731063308) (lf 4228128799) (lf 4228128799)) (lf 14966989007) (lf 3391845) (lf 8633995059783214399540)) (node (node (lf 7046832169) (lf 8560226106682844512324) (lf 7046832169) (lf 7046832169)) (lf 15034163412) (lf 1053941277911760948) (lf 8634031095177303195712))) (node (node (node (lf 188423) (lf 1080980466318491732) (lf 188423) (lf 188423)) (lf 991297) (lf 15638233256) (lf 918820093944234012)) (node (node (lf 10403094675) (lf 7674521149379438624776) (lf 10403094675) (lf 10403094675)) (lf 48933166964805) (lf 3211535) (lf 92367433433128)) (node (node (lf 1318945) (lf 7674638245168773726220) (lf 1318945) (lf 1318945)) (lf 101553901283135817486237712) (lf 3260783) (lf 8855446060660679245876)) (node (lf 8633913991695749628042) (lf 12913153249393488019486) (lf 105562176946240) (lf 954875276826345544))) (node (node (node (lf 614411) (lf 131949449314390) (lf 614411) (lf 614411)) (lf 106115691405487) (lf 1974445) (lf 8855464061865049227292)) (node (node (lf 954862087519248516) (lf 7969741112153366380552) (lf 954862087519248516) (lf 954862087519248516)) (lf 57729796874249) (lf 3522861) (lf 94566053756972)) (node (node (lf 1400995) (lf 7674566193072293806102) (lf 1400995) (lf 1400995)) (lf 14497259716) (lf 3473785) (lf 98964503199796)) (node (lf 7449468967) (lf 123709555343520) (lf 9060679766) (lf 125352379449416)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008918474770874444) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 106114751783081) (lf 13208364209916567142438) (lf 7084360458003596869660)) (node (node (lf 1433739) (lf 1080989263351119972) (lf 1433739) (lf 1433739)) (lf 5033746499) (lf 62129856913457) (lf 7527136365566029725736)) (node (node (lf 12550660251) (lf 7969903241739952013320) (lf 12550660251) (lf 12550660251)) (lf 936861435992506508) (lf 3260747) (lf 1008905279020531764)) (node (node (lf 10847144907794660253702) (lf 8560199068592405823526) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 53332287332425) (lf 1080956277062172679) (lf 105561169920064))) (node (node (node (lf 872488965) (lf 116555078352980) (lf 872488965) (lf 872488965)) (lf 1564839) (lf 66527500738601) (lf 8412580074508629049372)) (node (node (lf 5436088337) (lf 5682263782215928414216) (lf 5436088337) (lf 5436088337)) (lf 1026937276495052932) (lf 210015244632126) (lf 8634031081983163662376)) (node (node (lf 6375596059) (lf 7305577262904345001996) (lf 6375596059) (lf 6375596059)) (lf 16040714443) (lf 3539301) (lf 8412670159695316156468)) (node (node (lf 15637749927) (lf 8560226107782356140102) (lf 15637749927) (lf 15637749927)) (lf 14899822746) (lf 98965107228724) (lf 105561572687936))) (node (node (node (lf 1237127) (lf 1053958869091172436) (lf 1237127) (lf 1237127)) (lf 34638576050203) (lf 61030076604459) (lf 8634031075386093895708)) (node (node (lf 5704491029) (lf 7969687068957837836296) (lf 5704491029) (lf 5704491029)) (lf 57729796874311) (lf 3195163) (lf 810742499382820908)) (node (node (lf 87046201075363972919820304) (lf 5903633724897170210836) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 123709085556881) (lf 3375473) (lf 8634103146174271488052)) (node (lf 11879686315) (lf 123160269275294) (lf 9328836680) (lf 1080976068271767624))) (node (node (node (lf 1663115) (lf 123153356210272) (lf 1663115) (lf 1663115)) (lf 12819325103) (lf 1080992568731861164) (lf 85769960865820)) (node (node (lf 188437) (lf 7305676339897124077576) (lf 188437) (lf 188437)) (lf 12175328513094792527882) (lf 3309873) (lf 94566053888044)) (node (node (lf 15369314467) (lf 7969759134248457289750) (lf 15369314467) (lf 15369314467)) (lf 52232775720983) (lf 3416479) (lf 8412634134196832010298)) (node (lf 16040468655) (lf 6778806307) (lf 123154362990688) (lf 8456552520)))) (node (node (node (node (lf 1335429) (lf 1026932873280389196) (lf 1335429) (lf 1335429)) (lf 132504104607913) (lf 57731273498697) (lf 810733700605444124)) (node (node (lf 1695879) (lf 131949449314406) (lf 1695879) (lf 1695879)) (lf 111063963566275) (lf 1657386792662138928) (lf 864783494277496872)) (node (node (lf 18143888236557) (lf 8781587002582412951560) (lf 18143888236557) (lf 18143888236557)) (lf 7449747535) (lf 3342673) (lf 1080962874132201524)) (node (node (lf 1384489) (lf 7969786166841337839658) (lf 1384489) (lf 1384489)) (lf 8120901717) (lf 92368037462056) (lf 8412634137495366893632))) (node (node (node (lf 13221568645) (lf 8412724220483030745172) (lf 13221568645) (lf 13221568645)) (lf 4362510377) (lf 62129453998121) (lf 918820090991411228)) (node (node (lf 10805715081) (lf 8559955857719852957704) (lf 10805715081) (lf 10805715081)) (lf 98531217785703672605851654) (lf 3195139) (lf 1008898683561574440)) (node (node (lf 12819112095) (lf 8191020978444014092300) (lf 12819112095) (lf 12819112095)) (lf 1712209) (lf 3457383) (lf 954862085102796852)) (node (node (lf 1044931881915957384) (lf 8560262142076933308496) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 794653) (lf 918839886160166976) (lf 8855464081656258527296))) (node (node (node (lf 756683911430455428) (lf 116556689244244) (lf 756683911430455428) (lf 756683911430455428)) (lf 12752216218) (lf 131407411765419) (lf 1026906483659030556)) (node (node (lf 117110136283283) (lf 7231844327605877866504) (lf 117110136283283) (lf 117110136283283)) (lf 57729259986953) (lf 3162407) (lf 8412580083304722071596)) (node (node (lf 123708011454621) (lf 8560054943508725055508) (lf 123708011454621) (lf 123708011454621)) (lf 1080978823360118928) (lf 3482023) (lf 1053941275965571124)) (node (lf 1433647) (lf 53332689952801) (lf 9060679752) (lf 116556286296136))) (node (node (node (lf 7527046280383705464964) (lf 1053965466563592288) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 4362592305) (lf 69826572574823) (lf 85770363666460)) (node (node (lf 270357) (lf 7305703361494888349704) (lf 270357) (lf 270357)) (lf 13893198019) (lf 3178809) (lf 7822257255745224917044)) (node (node (lf 15369412777) (lf 7969876227838769135638) (lf 15369412777) (lf 15369412777)) (lf 12617969311018801217558) (lf 3441023) (lf 102261427191866)) (node (lf 12819226791) (lf 195720049893474) (lf 125353386246244) (lf 131949449314376)))) (node (node (node (node (lf 1597575) (lf 112158239932492) (lf 1597575) (lf 1597575)) (lf 8855301943827497320592) (lf 62129454243881) (lf 8633886960198017777692)) (node (node (lf 7600842271574581133446) (lf 131949852033136) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 55531042054213) (lf 16175145169) (lf 1026913080728682536)) (node (node (lf 87971467575436) (lf 5534689831825006821388) (lf 87971467575436) (lf 87971467575436)) (lf 7449731143) (lf 3277151) (lf 918833285802065972)) (node (node (lf 2751782921) (lf 7674737355146901635140) (lf 2751782921) (lf 2751782921)) (lf 8120901705) (lf 98965106901044) (lf 918839885556187200))) (node (node (node (lf 1220741) (lf 8855464092651374805076) (lf 1220741) (lf 1220741)) (lf 8120606761) (lf 132506789388457) (lf 8412634117704157593628)) (node (node (lf 14027071633) (lf 7010438362724686807048) (lf 14027071633) (lf 14027071633)) (lf 13356253318) (lf 3178761) (lf 1080956277062680616)) (node (node (lf 14966579355) (lf 7969669056758351577100) (lf 14966579355) (lf 14966579355)) (lf 62128917192781) (lf 3391851) (lf 98964100268084)) (node (node (lf 6862972516324592599178) (lf 8781695132953935151192) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 1567305452520833052) (lf 1026926277217255488) (lf 105561170165824))) (node (node (node (lf 92368641532038) (lf 125352379449430) (lf 92368641532038) (lf 92368641532038)) (lf 69823350956091) (lf 1925325) (lf 8634085118581622439964)) (node (node (lf 810733704834072708) (lf 8560009900915381501960) (lf 810733704834072708) (lf 810733704834072708)) (lf 48933166948361) (lf 3326247) (lf 918828890037256236)) (node (node (lf 1008911880453079184) (lf 5903651740395191353366) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 1744981) (lf 3375481) (lf 8855491096656953032756)) (node (lf 7449485359) (lf 123709622460577) (lf 116557293224020) (lf 8053768264))) (node (node (node (lf 647199) (lf 1053967664244637796) (lf 647199) (lf 647199)) (lf 106115691323553) (lf 110621361578709332299202606) (lf 7822230227550390878248)) (node (node (lf 729121) (lf 7674728314962298044424) (lf 729121) (lf 729121)) (lf 1679437) (lf 3350935) (lf 7527136372163099492404)) (node (node (lf 810742502202294404) (lf 8560262110191096102934) (lf 810742502202294404) (lf 810742502202294404)) (lf 66526426882133) (lf 85770967498780) (lf 1026922978078392378)) (node (lf 62125695688749) (lf 15638241477) (lf 131950456012912) (lf 8634031101774372962380))))) (node (node (node (node (node (lf 286731) (lf 112158239801420) (lf 286731) (lf 286731)) (lf 91880723694654925561987088) (lf 61029808136231) (lf 6641602571436743295004)) (node (node (lf 1302673) (lf 1053967665184194660) (lf 1302673) (lf 1302673)) (lf 1597507) (lf 131407344681134) (lf 810740300359565352)) (node (node (lf 10671595675) (lf 8191246156226359771144) (lf 10671595675) (lf 10671595675)) (lf 13758980293) (lf 3293511) (lf 8855301945472603127860)) (node (node (lf 1368103) (lf 8560054953404329705510) (lf 1368103) (lf 1368103)) (lf 66526426882121) (lf 92368037019688) (lf 954868679756546112))) (node (node (node (lf 1597603) (lf 112158642733132) (lf 1597603) (lf 1597603)) (lf 169328347856916) (lf 62129454227529) (lf 864776895194464284)) (node (node (lf 3288473609) (lf 7969624018563054534664) (lf 3288473609) (lf 3288473609)) (lf 1026937276964839618) (lf 206716307046488) (lf 92367433039912)) (node (node (lf 6375612447) (lf 6493920523659648335884) (lf 6375612447) (lf 6375612447)) (lf 16040730831) (lf 3424613) (lf 918833288083767348)) (node (node (lf 7046766601) (lf 8560262135479863541828) (lf 7046766601) (lf 7046766601)) (lf 14966939803) (lf 1053941275965161483) (lf 8855392024062220468288))) (node (node (node (lf 319495) (lf 116556286443604) (lf 319495) (lf 319495)) (lf 991273) (lf 16108036264) (lf 918820094346887196)) (node (node (lf 10403111059) (lf 7969669054559328321544) (lf 10403111059) (lf 10403111059)) (lf 57729259987013) (lf 3244303) (lf 7527082324569524437036)) (node (node (lf 4362346525) (lf 7969885229540465754124) (lf 4362346525) (lf 4362346525)) (lf 101553901350691461298454544) (lf 3285391) (lf 1008905280631341108)) (node (lf 1417261) (lf 12913288357932668928030) (lf 105562176995392) (lf 1008918473160097864))) (node (node (node (lf 1155211) (lf 1026943868396666976) (lf 1155211) (lf 1155211)) (lf 106115691405471) (lf 1876173) (lf 1026906485001322524)) (node (node (lf 5838659603) (lf 8191102041038283653128) (lf 5838659603) (lf 5838659603)) (lf 57730333745161) (lf 3178801) (lf 1026915281094344748)) (node (node (lf 11476983971) (lf 7969714098252183502870) (lf 11476983971) (lf 11476983971)) (lf 14497259668) (lf 3539321) (lf 7822284280641524072506)) (node (lf 11879702699) (lf 6913040483) (lf 1026943869403299936) (lf 128649974825032)))) (node (node (node (node (lf 1106053) (lf 1026932872072429644) (lf 1106053) (lf 1106053)) (lf 106114751766697) (lf 1908841) (lf 810733699665920028)) (node (node (lf 1695883) (lf 125352782266468) (lf 1695883) (lf 1695883)) (lf 13356277955) (lf 62129856716849) (lf 7822284270745919422504)) (node (node (lf 12550627475) (lf 8560199052099731406856) (lf 12550627475) (lf 12550627475)) (lf 1695823) (lf 3342667) (lf 1026919677798449204)) (node (node (lf 10847144907794593103878) (lf 7969930279830390702118) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 66526963769429) (lf 1080956278606266408) (lf 105561572573248))) (node (node (node (lf 4630618117) (lf 1080980466318360660) (lf 4630618117) (lf 4630618117)) (lf 1564823) (lf 57731139051561) (lf 864776897207730204)) (node (node (lf 5436219409) (lf 5903624711100845686792) (lf 5436219409) (lf 5436219409)) (lf 1026937276964839556) (lf 210015244501054) (lf 8855392010868080934952)) (node (node (lf 6375858207) (lf 7453151215494289850380) (lf 6375858207) (lf 6375858207)) (lf 14966972615) (lf 3359079) (lf 954862083894837300)) (node (node (lf 11879653513) (lf 8560262136579375169606) (lf 11879653513) (lf 11879653513)) (lf 1654938) (lf 864793392096739386) (lf 1008911877701107776))) (node (node (node (lf 1368199) (lf 1053958869493825620) (lf 1368199) (lf 1368199)) (lf 1414162721943142426) (lf 1630363545429098570) (lf 8855392004271011168284)) (node (node (lf 5704687637) (lf 6272613635771236352008) (lf 5704687637) (lf 5704687637)) (lf 44535120453641) (lf 3277083) (lf 8412553061706957799468)) (node (node (lf 106113677910173) (lf 7969669061156398088212) (lf 106113677910173) (lf 106113677910173)) (lf 132506252353681) (lf 3408241) (lf 8855464075059188760628)) (node (lf 11879686285) (lf 1843297) (lf 123154362794056) (lf 112158239719496))) (node (node (node (lf 42334217805837) (lf 123153758863456) (lf 42334217805837) (lf 42334217805837)) (lf 12819325087) (lf 1957999) (lf 1053928082765594652)) (node (node (lf 270359) (lf 7674611221371986198536) (lf 270359) (lf 270359)) (lf 13893214411) (lf 3326257) (lf 1080958476622889004)) (node (node (lf 15369412771) (lf 7969786155846221561878) (lf 15369412771) (lf 15369412771)) (lf 48934106488855) (lf 3359103) (lf 918836586618650682)) (node (lf 11745452199) (lf 7181492323) (lf 123154363039840) (lf 1080992560946430024)))) (node (node (node (node (lf 1597573) (lf 1026932873683042380) (lf 1597573) (lf 1597573)) (lf 7084346957107568115856) (lf 57731273498665) (lf 8264952078723155656732)) (node (node (lf 1433759) (lf 8456700006) (lf 1433759) (lf 1433759)) (lf 1613893) (lf 1657386792661942320) (lf 8633941009990616088616)) (node (node (lf 2214830093) (lf 8560262102494514708488) (lf 2214830093) (lf 2214830093)) (lf 5302214727) (lf 3490133) (lf 98964100153396)) (node (node (lf 3288670247) (lf 7969876238833885413418) (lf 3288670247) (lf 3288670247)) (lf 66526963769417) (lf 864785695515344940) (lf 918839883945574464))) (node (node (node (lf 10000375941) (lf 1008922872817385556) (lf 10000375941) (lf 10000375941)) (lf 532533) (lf 66527500509225) (lf 954848888547246108)) (node (node (lf 11879456905) (lf 5682272789415183171592) (lf 11879456905) (lf 11879456905)) (lf 98531217821735768226848774) (lf 3318163) (lf 1026913080863129640)) (node (node (lf 14966595743) (lf 8559955859918876213260) (lf 14966595743) (lf 14966595743)) (lf 62127843434569) (lf 3228009) (lf 954862085505450036)) (node (node (lf 1400875) (lf 8781623070961850581072) (lf 1400875) (lf 1400875)) (lf 696397) (lf 954868683179196480) (lf 1026926276210622528))) (node (node (node (lf 79174032212100) (lf 1026943867054456918) (lf 79174032212100) (lf 79174032212100)) (lf 12550750362) (lf 130857655943338) (lf 1080949679992782876)) (node (node (lf 99516339626117) (lf 7305631303900850290696) (lf 99516339626117) (lf 99516339626117)) (lf 48933703852101) (lf 3211559) (lf 864785694508711980)) (node (node (lf 123708011454609) (lf 8560081965106489327636) (lf 123708011454609) (lf 123708011454609)) (lf 1080987069898670224) (lf 3359091) (lf 1080962874132447284)) (node (lf 3288719403) (lf 123710025179345) (lf 9329115208) (lf 123151745466440))) (node (node (node (lf 7527046286980775231620) (lf 1080987063925211232) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 35738356162593) (lf 69826438324327) (lf 7822194198753371848744)) (node (node (lf 172041) (lf 7969786148149640167432) (lf 172041) (lf 172041)) (lf 15772278987) (lf 3227961) (lf 837768494790950964)) (node (node (lf 15369314437) (lf 7674737329858134196246) (lf 15369314437) (lf 15369314437)) (lf 1777753) (lf 3473791) (lf 1008908579166224442)) (node (lf 16040452263) (lf 195719848542276) (lf 131950455947366) (lf 131949851967560)))) (node (node (node (node (lf 1204363) (lf 8855491109851092566092) (lf 1204363) (lf 1204363)) (lf 8855301943827497287824) (lf 66527500755017) (lf 8855247889082935050268)) (node (node (lf 1187857) (lf 5460866824533992112136) (lf 1187857) (lf 1187857)) (lf 55531042086981) (lf 16174948529) (lf 92365822427176)) (node (node (lf 87971467526284) (lf 5682263784414951669772) (lf 87971467526284) (lf 87971467526284)) (lf 7449862223) (lf 3318163) (lf 8265060178308352278580)) (node (node (lf 7046766631) (lf 7969885260326791331908) (lf 7046766631) (lf 7046766631)) (lf 15034163412) (lf 1008905281637974068) (lf 954868679890862144))) (node (node (node (lf 13221666949) (lf 1026937271326900308) (lf 13221666949) (lf 13221666949)) (lf 991285) (lf 16108036324) (lf 918820092736274460)) (node (node (lf 14027202705) (lf 7231799291609604079624) (lf 14027202705) (lf 14027202705)) (lf 13826056326) (lf 3227913) (lf 92367030632488)) (node (node (lf 12819095703) (lf 8559964867118130970636) (lf 12819095703) (lf 12819095703)) (lf 62128917192777) (lf 3441003) (lf 8412724202890844700724)) (node (lf 8633859947400709554314) (lf 1826911) (lf 105562176798784) (lf 1053947873974894656))) (node (node (node (lf 106507) (lf 8053899350) (lf 106507) (lf 106507)) (lf 11732417495893935505438) (lf 1925293) (lf 1008892086491807772)) (node (node (lf 954848892909928580) (lf 6272640657369000624136) (lf 954848892909928580) (lf 954848892909928580)) (lf 57729259970569) (lf 3195179) (lf 954857684774584364)) (node (node (lf 1335331) (lf 7010483406417541988374) (lf 1335331) (lf 1335331)) (lf 5704818709) (lf 3408249) (lf 1053941276905127988)) (node (lf 3154468903) (lf 123709958062288) (lf 123151745466375) (lf 123153356161096))) (node (node (node (lf 647215) (lf 1080989262411513956) (lf 647215) (lf 647215)) (lf 106115624206496) (lf 110621361574202983892762670) (lf 8264952085320225423400)) (node (node (lf 729097) (lf 7969876220142187741192) (lf 729097) (lf 729097)) (lf 44535388921925) (lf 3522881) (lf 8265006135112823734324)) (node (node (lf 1026919682631073954) (lf 8781623039076013375510) (lf 1026919682631073954) (lf 1026919682631073954)) (lf 5973401685) (lf 1080949681536499740) (lf 102262635282490)) (node (lf 35737416605737) (lf 1876165) (lf 9060728952) (lf 8855392030659290234956))))) (node (node (node (node (node (lf 548875) (lf 8412724216084984234060) (lf 548875) (lf 548875)) (lf 91882494582086001678942224) (lf 13208364209916567371846) (lf 774704905868115996)) (node (node (lf 1433745) (lf 1053967665586847844) (lf 1433745) (lf 1433745)) (lf 4765294659) (lf 1974385) (lf 7084387486198430908456)) (node (node (lf 10537361555) (lf 8560181037701221892104) (lf 10537361555) (lf 10537361555)) (lf 14027432133) (lf 3162443) (lf 864790092555223092)) (node (node (lf 10846892702916925472774) (lf 8560081975002093977638) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 5973401673) (lf 1008898684568207400) (lf 1026926274868215872))) (node (node (node (lf 7158066364012550996100) (lf 1008922871206690900) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 1482900) (lf 62129454227497) (lf 7822284264148849655836)) (node (node (lf 5435957257) (lf 8559919828922833928200) (lf 5435957257) (lf 5435957257)) (lf 954875284410613892) (lf 69826438225983) (lf 918826691014000680)) (node (node (lf 2080595991) (lf 7010429357724455305228) (lf 2080595991) (lf 2080595991)) (lf 13893198023) (lf 3457381) (lf 918833288486420532)) (node (node (lf 11879653543) (lf 8781695121958818873412) (lf 11879653543) (lf 11879653543)) (lf 1818826) (lf 1053941278180196404) (lf 954868682172563520))) (node (node (node (lf 581639) (lf 116556689096788) (lf 581639) (lf 581639)) (lf 1405189058732654632) (lf 131957033566376) (lf 8412670146501176623132)) (node (node (lf 1220629) (lf 8559964864919107715080) (lf 1220629) (lf 1220629)) (lf 40136939708425) (lf 3260687) (lf 7822230229749414133804)) (node (node (lf 53328528777233) (lf 8781587004781436207116) (lf 53328528777233) (lf 53328528777233)) (lf 123709085573325) (lf 3309935) (lf 1008905281033994292)) (node (lf 26941055131661) (lf 15101321423) (lf 116557292929096) (lf 1026932871938015304))) (node (node (node (lf 1269899) (lf 1053965465221382240) (lf 1269899) (lf 1269899)) (lf 12953575599) (lf 1876141) (lf 1026906485403975708)) (node (node (lf 5838725143) (lf 8560036922513145774088) (lf 5838725143) (lf 5838725143)) (lf 1663051) (lf 3244337) (lf 1026915281496997932)) (node (node (lf 11611218083) (lf 8560009908611962896406) (lf 11611218083) (lf 11611218083)) (lf 14295793812) (lf 3187075) (lf 8412580091001303466042)) (node (lf 11879702695) (lf 7181475939) (lf 123154362843232) (lf 131948912361544)))) (node (node (node (node (lf 1138821) (lf 8634103159368411021388) (lf 1138821) (lf 1138821)) (lf 106114751766673) (lf 62129454243941) (lf 7527082315773431414812)) (node (node (lf 1302663) (lf 1080992560946430054) (lf 1302663) (lf 1302663)) (lf 13624713411) (lf 62129454063665) (lf 864783493203755048)) (node (node (lf 6862900449933387776138) (lf 7969930263337716285448) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 5436465227) (lf 3244369) (lf 98962892193844)) (node (node (lf 11745435815) (lf 8781587019075087368230) (lf 11745435815) (lf 11745435815)) (lf 66526426865737) (lf 1080956277062172683) (lf 7822338327135587500096))) (node (node (node (lf 10000343173) (lf 116556286312532) (lf 10000343173) (lf 10000343173)) (lf 1368215) (lf 66528037642313) (lf 864776898415689756)) (node (node (lf 10805715085) (lf 7231790284410349322248) (lf 10805715085) (lf 10805715085)) (lf 1630279) (lf 1720444884026638398) (lf 954855488033030184)) (node (node (lf 10805829787) (lf 7674512144379207122956) (lf 10805829787) (lf 10805829787)) (lf 16040714439) (lf 3408231) (lf 8634031088580233429044)) (node (node (lf 15637815465) (lf 8781650087062056714310) (lf 15637815465) (lf 15637815465)) (lf 794709) (lf 1008908580172857402) (lf 1026926275002662976))) (node (node (node (lf 1630343) (lf 1080980466855444564) (lf 1630343) (lf 1630343)) (lf 105015911211163) (lf 1630363545429098538) (lf 954848890963263516)) (node (node (lf 99516339626131) (lf 6493974564656153624584) (lf 99516339626131) (lf 99516339626131)) (lf 57730333745223) (lf 3326235) (lf 837764096744439852)) (node (node (lf 123708011454623) (lf 8559964871516177481748) (lf 123708011454623) (lf 123708011454623)) (lf 1080987069898670284) (lf 3441009) (lf 1026919679140855860)) (node (lf 1450157) (lf 6510338129) (lf 128652189450312) (lf 116554004594760))) (node (node (node (lf 6346382602072256233604) (lf 8855491120846208843872) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 864796144299262110) (lf 62129856929895) (lf 1080949680529866780)) (node (node (lf 188425) (lf 7969759126551875895304) (lf 188425) (lf 188425)) (lf 13758980291) (lf 3375413) (lf 94566456688684)) (node (node (lf 12148121769) (lf 7305793441184017317910) (lf 12148121769) (lf 12148121769)) (lf 52232641470487) (lf 3383707) (lf 8412670162993851039802)) (node (lf 12819226795) (lf 1876069) (lf 125353386098788) (lf 128650914381896)))) (node (node (node (node (lf 1204359) (lf 1053954470105104460) (lf 1204359) (lf 1204359)) (lf 8855301943827497320616) (lf 66528037642343) (lf 8412526031313100505116)) (node (node (lf 1695903) (lf 1080992561483350122) (lf 1695903) (lf 1695903)) (lf 46734412161093) (lf 1657386792259289136) (lf 864783495485456424)) (node (node (lf 88521223397525) (lf 8781623031379431981064) (lf 88521223397525) (lf 88521223397525)) (lf 7449731147) (lf 3359063) (lf 98964502806580)) (node (node (lf 26940786663433) (lf 8781541985277836836906) (lf 26940786663433) (lf 26940786663433)) (lf 6510288969) (lf 864790093561856052) (lf 8633995066380284166208))) (node (node (node (lf 1155205) (lf 1026937270118940756) (lf 1155205) (lf 1155205)) (lf 8120705077) (lf 108807456308923179341512744) (lf 1053928081825792028)) (node (node (lf 14026940553) (lf 5903633718300100444168) (lf 14026940553) (lf 14026940553)) (lf 113263053914246) (lf 3482023) (lf 8855464068462118993960)) (node (node (lf 10671579287) (lf 8781316788803793485836) (lf 10671579287) (lf 10671579287)) (lf 53331750395977) (lf 3342697) (lf 1026919677798563892)) (node (node (lf 58827831877675) (lf 8781695128555888640080) (lf 58827831877675) (lf 58827831877675)) (lf 696349) (lf 105562176667712) (lf 1026926276613275712))) (node (node (node (lf 756683911430455428) (lf 123153356161110) (lf 756683911430455428) (lf 756683911430455428)) (lf 104466155389082) (lf 1974507) (lf 85769960734748)) (node (node (lf 117110136348821) (lf 7674566185375712411656) (lf 117110136348821) (lf 117110136348821)) (lf 57729796874309) (lf 3227943) (lf 864785694911365164)) (node (node (lf 864779649745649808) (lf 8560181044298291658772) (lf 864779649745649808) (lf 864779649745649808)) (lf 1080987069898653840) (lf 3391859) (lf 98964100399156)) (node (lf 3288719399) (lf 123710025179297) (lf 9060728904) (lf 125351037157448))) (node (node (node (lf 253969) (lf 1080987064327864416) (lf 253969) (lf 253969)) (lf 4362477601) (lf 69826438324303) (lf 774711502937882664)) (node (node (lf 729109) (lf 8560081958509419560968) (lf 729109) (lf 729109)) (lf 15772246211) (lf 3473723) (lf 837768495193604148)) (node (node (lf 15369412781) (lf 7969885235038023893014) (lf 15369412781) (lf 15369412781)) (lf 53332287348821) (lf 864776899422322716) (lf 1026922976467779642)) (node (lf 16040583343) (lf 195720049893444) (lf 9060679782) (lf 8412670172889455689804)))) (node (node (node (node (lf 1335435) (lf 1053954471044661324) (lf 1335435) (lf 1335435)) (lf 8855301943827363070096) (lf 66527500754985) (lf 810733702887145500)) (node (node (lf 1140957193) (lf 5534653800828964536328) (lf 1140957193) (lf 1140957193)) (lf 117111747289283) (lf 1085498367650955440) (lf 1053934678895558696)) (node (node (lf 2214846491) (lf 5903624713299868942348) (lf 2214846491) (lf 2214846491)) (lf 14027448523) (lf 3514795) (lf 8412634130898297126964)) (node (node (lf 57727112241161) (lf 8560181070686570725444) (lf 57727112241161) (lf 57727112241161)) (lf 1777876) (lf 98965107032116) (lf 8412670166292385923136))) (node (node (node (lf 1613957) (lf 1026937271729553492) (lf 1613957) (lf 1613957)) (lf 532521) (lf 131957033566376) (lf 8633995046589074866204)) (node (node (lf 1204243) (lf 7305586267904576503816) (lf 1204243) (lf 1204243)) (lf 113263053914246) (lf 3326217) (lf 1053934679835361320)) (node (node (lf 14966579351) (lf 7305631306099873546252) (lf 14966579351) (lf 14966579351)) (lf 62127843385361) (lf 3457387) (lf 1008905279423381556)) (node (lf 8633913991695816810634) (lf 69825498701911) (lf 1053947874981527616) (lf 1080969471739166784))) (node (node (node (lf 221195) (lf 8456552534) (lf 221195) (lf 221195)) (lf 11732696719070832476190) (lf 1974501) (lf 1026906483793362972)) (node (node (lf 954862087519248530) (lf 6494001586253917896712) (lf 954862087519248530) (lf 954862087519248530)) (lf 57730333810761) (lf 3375405) (lf 954857687056285740)) (node (node (lf 2886000675) (lf 7231844335302459260950) (lf 2886000675) (lf 2886000675)) (lf 12544182333624451366932) (lf 3424633) (lf 1053941277307781172)) (node (lf 7449468971) (lf 123709958062240) (lf 123154362794070) (lf 125351171489864))) (node (node (node (lf 81605370723245044590002182) (lf 125352379465828) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 12953567408) (lf 131957436268750) (lf 8412526037910170271784)) (node (node (lf 1269787) (lf 8560172030501967134728) (lf 1269787) (lf 1269787)) (lf 44535388872717) (lf 3547567) (lf 8412580087702768582708)) (node (node (lf 1026915284316078212) (lf 8781695096670051434518) (lf 1026915284316078212) (lf 1026915284316078212)) (lf 53332287348809) (lf 85770967646236) (lf 1080966173204283450)) (node (lf 62125695672361) (lf 61029942616135) (lf 7084306414808068325404) (lf 954875279242330188))))))
set_option maxRecDepth 524288 in
private def p14429 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xc261a083090a1d06360ee818c94cf00f41544a65847e08d43414a6382aa0d2c1f04a6185360f9c1f843d987b20f6c1d4811706c9297e1f385210a6e113252ec46f07da113201cc03900e9296e292854e92b70ce424848b592b603e445a4a5981de23ea52bc9c30955046e22a8457090501960328067023529561f383f28237054c08d44f780d6019c1d6424d836e0934227853909ed294e02b8282930f0234040835491ef079c0b081a7032102e605c81330135239e19782bc837707940e58163037506860d088f70336261a0d0c1a3032a06844734a518852108c3f347e1882e107420887e0897312e42ad4a4f87ce0fd2526c8c90136019c12a4a4b8926292625b8562815f02ec057892e919301a40f7809a9183232422588c0948f0c6c1ff82b2948b026404481910026014a521c48d0411290612789ce947f113c10fc259036a094210bc21f010e085a51ec26104a128ee14189d507c528e61f283f2946f1024296c52d0a4128d629183f281c7030c08740df81c6004406f4a3388e212aa156c5250a790a96152801505590bc617883ac9463054c1404a2f85e20e9a516c109075128ae1098282945307bc1374a2782c606f2512c55f0a792886106827e94330c8c1a6809a8a0b0f9c22844c5808a141428189f9098a00140c444c180c60c5c260417b802205ea4a1c0a7013e02944a144bb856612ec0284a07826e0314087412f89120ffc23c4117818604bc08b810e93eb086404c8352878701fc28c83c293cf0cbc12e49e5865a09724ecc1eb0429275e0c9805284cb099404d49d583d2050450f456b828215aa15cc2b901d115be0c480090565155619885548ad707dc4ea4567865a0af22b0c025055115660eb8401091627640c4455583ee120a184c4bd00a107461fd82aa80e700dc0e8830900e5154e26581008a9300c402a44d9808a13620c5c0450315151e0eb89d68963011c258425f808a097a259c1d90965151603189f48a83018c50c453f808e281a167c40d059d14d60278a2085bf0b8416f405180820142080c05f0201040e02f81028567011c15942b5808e0ad20c4c04503110ba603182e8837301840dc42eb80c60baa298c5610a6114962b0852489c315ac270451f8ab214d227ac55909e913062b384c08a0f159c2a044ff8ace141a27ec4ff09f9138e27f84e28a2b147c28a45398aa614fa299c5530a65149e2a98526894715bc25145378ade14e2296c56f0a5913ee27d85488a3b13ec29b451389f6144a28dc51d0a8d14662a2851a8947155425143bb8a320eea2b4c0450ad1274e03489e4939f01a44f349c9809e272203ac06500e901ce032807285f301ac17c4191809a06420e1c069038506ee03481ba837b01a40de41bf80d206fa0e0c0690381016e024805a80e30194038406f80ca01ba074c04b01d1043e033810e8577013c15d42bd809e0af215bc291056d13e605b89ce89af00c44e942b9802e008c15c42bf826a0f5c0ac425d809e0afa0c3c1e1008a04a412e84d7030d097e0f081290496061c12f84d789ae156427c450d89f6143202bc03100ad288e0b0817e93c707c4242418d808a06324e5c41913c5131e01889ca80ff131c03f4a21817a0c8404d4a1f817a2876191809a8a0312341a144bb8a0212ea4ebc04113ad286e20384c30a5d286614589f48317062c03f456983ba061a284c5690a11285e03481e50135285602681e70135284e05c83e2942311bc3f849d7832e08244eb818693eb112c17544c1898201fa2abc07f0982159c2728277041113664fa8188898715ac2ab84a284bb092c12e44b384ea08220c5c4d90315002e005807f098612ca507c04b027e03a24f8c0850429073603280b1039a27c2506ca0d0e5e032c30d4a0d81920334325455f8ac2157a264c4c900fd282e1418119815e046202cc03100b12826017805893b700c44ed4a0782be10140c64a058ab2135a25ec5590979056e05d83db02b5280e4f982068adb148425cc4b90ada12b24ffc9c30a4127c601b806e89bb15a426e44d993fe135a269c153050512d60228a028963134c26c84b1096a12ec28289f0898b131403f49f193e20142281c5590a05280e0af8188940300bc4e949cf8062273a4ffc559098913ae25a84ea93e3000c159411980ca04644f844cd8a8a13324fec56709a5014e0248052899715a426545018ace1402261c569098527ee13d826e830701a40c149f9896a13624fbc15307c114ee2b5853a93eb136403f84b50991060e0f781be82fb05f40098182830f057c0c349f380fe13942b384c093e300d403749e193c212aa02cc04900b127be02681f302c206422a8c575092612de25b855093db12ac4e2c9c5094927ae20e84a493d3054c1f145178ade145a278c56109e1279e0f781ba93cb07b40de49e38952278624883578ada15bc2a5434f869e02241ab42a78022008c15349df84a609544eec06902c607bc0de49db809206c402c42cf859e243c1658902859f0b7c48882cf1201276610389d789a6159c27243278112025c0ac42df85be0b2448342b7809e0c9c15b49d58662026a4e9c0b300ab012402a49d18182037202bc049016a06b402b49cf809206c402b49cd83d6120a4e5c049016e01524e4c321056d271e2ae85238ad6148a4e2c55b138715bc2b649c18402125a4dfc201039126f619c833d1015) (q (ReplayFast.packedGroup 6 0x2932547c5490365292e2098892869711c452584a4853b0a741a547ed88de1fb252bc2350e6521de1cf83de90d30ef44fb434b85361f321a3c34b068e026a39ec23d0e79165e12185968e3b00fc154802502fd1a1612286848a970f94208871d157913be0b48171004d128e52b854a86bb109c1018a8f14a908961f38359094614842778a4f06ba0892413c869104e21da4ffc3af109909e64ff8a54843f080413c821f137d14e629c8a8d87ce113a545c089079529de08489de90db0804249482788de21b2405c827101529260848070904f0ebc1d887fe901720d41da880a8fab0ca417c463f8c7e2924554478b8f860ec43e8438f83fe07221bdc6f90e2a08d43c5437986520f2a1bbc37906ee0e64546882e86f30e3c1bd8378871f2a2c413437b86f60e3c3ea43798fba0de442b4a3f809201340d94a2d87da11bc22749c1885e10643ab4809885e1c3a3e3c75b085e1c42380c3a106c5196e1c4839b0fa9196619e89c08caf0a3c17c464b87da11d451f84aa8c7f11cc20b84908c1b0504129455f8c1a157a30ac261050106d651681b508c2185430d83b90e45185630a823d0cd9185623083b9047a207a306c3b3076218fa2afc8090772196a292c2430e010e2e12a825303de06f20dac1b50716117c51686650ce60b9c31c86570abe19aa1c5c1b508c218341c544f189e21494112865907e91836230845f05ce0ee440987cd100a206c2afc3e708ea113415884130a7a14c4203438b877220920dac1b508c2117c516823d14ee0f9c32e837507160ee430684290c950e2e0da8a2d08c208f430a845f0e4e1c84173844d0a7a157c3e3828f05f20c7c1c583dc8f8f0d8c1c5c375071627ac3e3462f846a18ba533c3e7146b129438eca350ab91bfe12186fe8cbb0d8c1b2828f14cd196614a80c706cd190e32c86430762197232cc3b90766202a31dc65907620ecc31d4659900e0ee432c44098a7a14c4204461595761c741dc861495770ec41d9860e94ef1c7c1dc86168f1f00fc01d83668e3311d429c844c87171134208838a8c970a6455d460184861c0a282c2430e1108ee23a84a8836b18042308a2d0c961c645168601036a193c53b8271047506d60da8601077211843ff41b58e321804230845f07722b143c782e7147a06d43fc8505082214f456ac52514711c662308a2d0c021c641dc8610957f0edc30d4627876a190a300c461145a18041db83b50c7d18061da8a2d076e0b9c22f84610c760f9c31e8abf0a7a14941f984110c8508ee327862704762b443004ad387da11d43f64ad184c22b3e109827e959b0ecc3944acb812a055a564c3af0cb92b1e1d78614958b0ee43fb4ac387721c62560c3b50c751e3e11b878e957f191431e844d87da11d4226407184c2094a01bc03700e11fee32783b90ffd192e3fd83b90c952af620884a495770fc44e3c9c709492ae611b8794956f0c7c17c4ab5846e1e4a512ca250b712ace21a841d0d692ac618f83dc955f08d43de4aad827209ba555c2350f812aa620b84a4954f10bc2524aa588e6105c4f64aa381760d52550c42309252a7e23984a8909321242398840953b11c423a87e690d311c423a8868908711c423a884288a311c423a875485bf0f9c2288a60859f0b3c16f4a9b942e09fa228c2ad08a1211e23788468fdb0ac420347e58fca1fb254cc47113d914e629c857509552a0623984aa944b08dc2f5438d880612021c5ca2509490dde1c5838d06ee1f6a53bc2370c4d0c260538308929b103c4a64a43815a290a097c31b025d15660cc85588a8f02942a34a1186662842532c2d314ed0b9654082e494a304ac08145418486299229fc41114a102e60f480b8896702a42594315862a15020efc1df0a7d2a5e09880e8952b103c51c48a9807e0aa2258c2f9051e0d9a000c405000212c20c6c15f031903de07b88a894ff109420c842f10fd2846166899e8fd71f9450887ea8fcb11cc23887e48837106c20b84310d39106e351841b0fd10b3e53c82ce839709540e589de8df3090c11e86f885bf29e448882df122929e653f8a789527205c14c87e49523103c21284230fd11f863f187e10fbd2a3e52d8492946f058c0bf49d38276038a240c9c5095105960b289d2831707840c5447f88fe0264240494d87ca28e42398a36916322c4077894c951b0df41c18a8b871220d2544c03300a90d062028340950f012c54382c7059a25c2537c093003600341828a6f0551267e4cf82d905ba26aa4cfc99b05c6267a46bc8d311ae0b0446a4a878096012445e88c38582230a53bc2cb14ed2a16049808309360d4c2328446950711cc20342e595062674172899e95070b6c16e89ac95030b1c16982d1134929fe16882cd05a626ca53ec15f09b112d60ee84b494f7024c041830712f20d4a53cca7905c20b8c4d64a7993520b944d54a77858a23ea53ac1211235074600d800d03a125e600d800d08c2117c15444bb84b612b2000c009000212ea456c04b009222b22e3c3af0b8d2416027804b00922414077897894e703c445b48ad929622b40798a7181da22a2456c04b1296012445b80eb1159252e07c80f501de252a537c45905f129b6049808306aa11841a84a698106024c5344a6b801a006423284690301258e025804912c6230c07688d692c703e4077896294d3126c1aa44b1896206221a0c1e30311) (ReplayFast.packedGroup 6 0x2324059891f024208b448d4005891610040cc81d70066018402f8005124624742ac8189049e07bc0e284db037e13ec22484788067075c02284d90992280c0ae815f0a36071449184791482273c224838a801303bc48d400383460ffc165848d015a0c4400182b30a060022001c48d015a0b2c18880030013143c3fc4003850e24a40048003091a076c056812f040e07141ff82cb097a281428f8051031210dc44e892107de00cc0d48a22825f0ffc16581db091a02b418884e709ca13b428185070a26291c15a812f08f6130c1a2828505160efc22482fb125a1f5449947f989860ec41a24535841209dc48f448989ee1224245892f124a07a429a47ab8f5623f416689a08f570b04163890e8df70e6c3d54537844e00ec06e451d8a3a08f411a87988a3b1bec121872489bf137c46c80ef12c9137e07e8a72897f03e4077895e8687005412e42fd85fa0d0a24ec03300a5042e085825284ab095409c825088730334065862085a70b3416088fe83930edc1dc87f8823707240db853709bd00ae0158439093a147425f408d881a0b4c4cf408b918222e2034c08d011601ac034811a91bb237422588e885570d84155406780ce01a412a495981da23524abc02311cb0eb4371c6e3074d193e564864e85db0bb41e383a68b5710942d548ab875e1cca307c60f076a184242ec3b310691fb60eb82088dbb054c1ef45ed815a17b213cc27914651ade1b28561875a274c1d340758026158201ac03500e918361518362827704ec30646b588321fb2023c0410086011c45f45e9807a0d8a2a9c0c307510df642e837d10891346201800680030c6c000449d813e0142218c32105790fc614c83f08287050c218849d0d6e105c35a449d8822108c35d4431883e10ac218887c8287050c35186b9084a1b020a1c1430fe610b444441438866106a07dc0ed01f203ec46240a1828602841b083e307be0c8c24e40a181e602820a5c959059a255a050c5e9022a23940a183e104e20f3407c86dd014204dc50788ab017e047c0a5855309a123962f489a301fe23924d1c3a907aa0d92102c1c703aa081224ec283060e127405e83528caf0c7c32b494b85ce0e9a482c10f0bd700442f548e581f21b7409b88aa8dc704ec08746dd8286252c53845ed83b627cc52145eb80460aa22f4c143151202d414145e7816e016a09bc0c5026d17960be8a23098b00ec1134007898a0acc003800909b1177e14787d488fb0c7423e45cd878e2ac41d3426384c62a6c1284343861e0d0a01fc03f030116e606b82268b5f1b7437145ab86720a642488a5b07e1166e2cd8a328b3f11cc54a8a5b15411676134827c8aeb14cc2ba459b84b22bb22c3c2f7074d149e5708a808a0300fc57544c3815a140221dc13313f50e3605b8049028228721c0c23d0b2d0db61c0823d06d90e061b5859b0126023c1e585ab077e24141b5859b0b560efc049808f07960db41c0804d009601241c688e5087612e412c8230871b0e342cf443b85a616621c6c40507190dbe16389a286db024c04783cb06d617f42f185d306da0ac42fb436d877e24121b5c5df0bce0db4026804b0462096457985eb06de17941f2841107e6148429385ed1386158c256836b15790dbe577858702e628942ce436d809a012c118825900920dbc577858703662bcc2f58093011e084c2f683cb06da17a21b7c5eb009a012c118843b0b3a08dc1b785b904c216ba21dc40d0bd62bbc2c381730bca0f941f985270ac617341c28abc86df0134025823104b2103457985eb15de161c049808f044217b41e5836d0bd210ec2e685e5070a0f9455e84b90aba0dbc261436d81260244027848708e62a94241836b06da26ba579caf306ea17ac5778587047a16740b985e50a96179a579c5eb0126023c026804b00920e2445888c5048603e42dc8965046209841e58af1822e0ea2577c2450bd52bb60fc827e95c315c42918a949487076c5214a9781822a5a46fc38909491f1605e8282897312e4252467b847a091433d42e585ca23f457089148a4b08f4292478b82a628aa2e5c3890736172a137c14104dd19e63c583af076a1f120a8c1510505150646f85410cf107260db81c895d701ac57549f186460f2a083c1070751085604c8214826f04dc07449d9812a27c23e8c7d113b10856044821482c7058c0e048b1916203d407588c482f700840bd4aeb851e009a342c23d0d092ba60f781c295cf035c1b345db8bb60ebc2f54679847a091433c437986f20eb2572c1f709091e063c086ee95c703a41184ae1858a240a56fc7d50759041608283a895bb096c3b64aab95561e9a29bc537089d2aae1d787ac8cb70e6432d4781913206dc3c04aa9819e009a3e8c087011212121a8c32306a11eae1c983990fa11e163c287aa8e13009c0688364846708cc3d345058e12141455447098f8208f43844505846e141246fcaab0a8208e434b42338d5e08cc39941a1834206940d1819d11bd2b6e35783b50d4d2b6620d86a10fce107c3f9426584b62a02131c26304c91eae56c87a68f0b0e4c3c2478d8f1a0e143d5497192e20e441be87da95b30df43d44ad787361c4236ec39307121b723c2c785070a1e724b8c82f070e1f4a371c6df06fa1b8a4b7c971117a0b344b74abb846a1eea557caaf0eb92aae2a0870695532aac3b14a4d851a0aea1a6c349069a))) (q (ReplayFast.packedGroup 6 0x294197825d051a0a44494892d05ae0bf2001c04113b624d4001840107fe24844958161010e014c5228342800710dc002892b13b6000c49a4005800a022400ec04100b500164ed8935000a068c00289db126a13dc25e80b5142a06fc490400589ee12f40028921003a249405a8a14803b001449084d7123e00744998031124e048c13a8043125e0c4c01940438082179a019c9db126a122c0fc846d008224bc24f858f0b1617b2018c9db126a122c0fc846d008213dc26b891f03e60e34497849f065a010c1898030803b276c49a848b03f213dc0ed846d0082135c48f8049097a0c74092801d124e07cc04d80b7008624bc24f80318b1e09dc2f6401d863a129c259847b0a0e1392002c9db126a13dc0ed84d7123e00c44998125000a249c0198925014a122c00e84b2806700c44998005124e129c26b891f024a0c7427b81db009212f405a8a17124612d403084db014e13ec497847d0896081c4964005863a276c49a84f709ae247c25e8005124a07a4144403193b624d427b81db09ae247c25e803100f6048c08f8927123a1224019403193b624d427b81db00c62494052848b00fa007602284f70092007427384e5140a13040c4892d02ba0a44018802680c713dc0ed8049097a02d450b8289124607a449384b509aa142405a804100fe02b412f8062815b12d426a84dd02be135c48f825b037211dc0a4806080ff01040c38063923a0e94496831702821512020c1ad086e01040d489208083007425e8063008101f605284d70a6901e60eb83110596100c056850f0a0628142b7406383ae02940c989db126a135c48f812100c624ac18882cb09a1018e26b891f0242075c02289db126a123c052819300c6155c187847880c7018c23c4077816a016a02fc4d7123e00741e98a0f1265015e14689e680132274004801d097a03a2020c0e91235007600e891b0082227426b84c28083002400ec057008224dc0f5892503ea24840ca81f1124615a402b8041126e031448e81f7124e07c4491824b003a02fc02f84d4808301dc26a8057008224940f3892103ca248c03f81df125501de062891d00ae010449281e9124e0794491824b003a02fc02fc4cb0205010602b8099004601e405f80c5123a015c03b892103e6249c0f6892304960074052805f00fa02bc44e804106360642057c0c5123a015c03b892103e6249c0f689230496095c043801113ae249c26b891f04ea07e40d4827d0d0d01de02b8087002201dc0c9819708a501fe02b8099097a0ae203bc02303860114052801d00ae031448e805f00fa008c26489f900ee249c00e80c5123a017c02b8099004609744958405031501de04c81ef1246057c1a08078803b015c04c8087018a247403e8023002e007403b812b023e04a4499891f124e15ac26b80b903e624dc44e89251242065c12e892b000202cc1638287125e24a41a883010759015e02b822d124d01e612e892a80af01e42668057018a247412c8021015e01fc49140af825202fc1a240ab897a06640cf89250512227203fc2b3015501e602b8079018a2474094822f1242011402f807d00fe02bc188830f091902be0118057018a2474094805f00fa08bc490804500f201fc00e8017097a0c3404d8101126613a449780af143e02dc48f8925113a09d40cb8209090e120a080c31913ce24aa03cc017003a12f404e80a701360c944974057818a24740948259045e248403e80bf002e007401084bd126e015c04e80a7013624bc1908323063e24ac499892d080a129c03c85430a1611f418a84490156248a03cc0a7125e0c8c4998079099a146408083c502220f340a38327123d015e49b80c5123a017c03e8129045e2484022849d0992146c4fc802300ae24cc0978405057624aa097c4a704b208bc49080c500fa008423e8449015606344914057845e2484062891d00be04a424e802313ca24ac202818b025e066c02b89248323064403f41c386260c6c49789c91255064626681028157094c0e1407d80fa074c010819111ee24940ec89270452246c07784c680fb24840f081d703ba249c492892300fa093c0e5892103ba248c0f0892700fa093c0f182b3126d01f649081d7124a12f400e81d300fa07844938017013607744918021139e083c514407d9242075c49281e1124e074c03e843b123e08b4055407d83c624dc195892d065e24ac14583311266077449181d7124a0784493807d017e0924127891d14a2133c28682eb0892072a021c043008a071448d42b5865e12f40f584f70511076e25e81d303b60a2449241bf833206fa055c0ed1235029e05380ab0569015e02b889c897b12f444e80850a91131e0d4889c8153025c0428354814b02a405282b4898703b448f41a38346249225ec0f9123e04c4004449d86360c5c246c92b08f30adc496445380a622720d6c1ad124910de263892e868b092c081432d8242246c0918229124d0ad648f84d711390ace22983ac8513012405a809a850f0b34168892f07aa24c2103c29113910716114892082c305840d481908007000c0dfc057124902b6056848f06890506144849d125101860308a7c825f06640cb8935113a04bc27c892e825f000c49a80b313b62272059c0ad03c6065c166800080a30c0432b40058152049400240338066248c25a84db09f611e422583a5125900ce19681410092) (q (ReplayFast.packedGroup 6 0x71c0488115038f104421185f4812300f410981730be1006e00d803d00960124048828307b6071c0e58008838f006c048803d05060f6c0e1ca7b06c50246048801b14d228fa048c01b14da024400d8591150a00f402780490b0a0a0c1ed8a7b07360b920dfc9c707ed04662be8579152a15ea00dc091009a01240df81190386006c2c841c3809201340e1801b844e06cc1b3801b001a0fec53582a88387089c0e84119807a024408c85850b220e6c13f82590b261624552858d08be070a08cc1d3007a071c269801704fe0a0c047811907ae07520dcc04f00960124543896f037225d20e9c1d303af0e6c1c485c883a7071c01e81d313ee09fc01e808f002e0756130810f0751074e0e3803d009e01340248017001a0ef426981b301b61034141817304fe0f5c12c84b90bae00cc4bc843c83a308f42c041c7838e089c1b641c7837e00f4047808306da035c0ac8282837f013c02481c703960dac1ce81bf0b8d072e01e8017001a134c06e41c780960716024839f001106fe01981d1059d02460c9804d009202440d083f90386111a048c19300330244041800d003206fa0e1c00d0032118c0bf41bf839e086422f817e83730b6445f41ad88de21b20abc0d706d1045620b85ee807b06b408a803d011e020c027804b0092089c12185d30bc617dc158839f01ae055c2bf814511aa03bc4b041ad807a090c08cc04f009601242e985e30bee0e1c158890301de25da08ac1150b2e16a208ac235007b00f41c085c2807b06b401e8445037100f62d881ad0122023c041804d009601240b9816f0b76086c0d98227007a01040ab80d70b6a07441c8829b12e603bc47e403d844e05cc0df81ad010602440b7821b0b2a16ec2d880490036003401e8119036a0a6c2da80d70aee01bc08a81c301de233c45081c7119a116c51341c3809e012c02488b7058e258208ac04b009203e40768115113d06d60258049097e22f40adc0ed11a5046600d8173044e00f40df81ad0b8216c42dd842502de1654047808302b6055c08c80d7061616d4173845b0b7e29dc0da82de837f16ec2d881ad0b82024c041804f0096012400d800d0b660d4c1548299067229644b741b9835a0244041804d0092160c10e81a0836b06dc2d641ad8b7a16dc2d885c3083a013402583850462171412c89ed08ea115c2df41a9835206b443f842d0fd106b621084150fc506a635186b908261af2080c10112220dbc4d541a3930a066c4784101942204044834199856226c20cbc1a900b106460fe82030dd90636360867704021a5a0c5c243047a1c120c4c7bf046a1d820c3c3a10cb901ce039811c813f209c4374001813e00020b0c1b5074d057e1dc83b50c6905763fd83b70c4d054637286ed0dde149c375413d85ee1152098c13d02620a044ec4149817a0d5205cc65b07061f7205bc0b9016d051e32d87db072e215a0a0c41307ca0fc209ac4390ca2032439a412f848608d437a412b846a1d12094cab50e3d0496092861f0486182a092c23d0c5d048e12d84b88243090c3d7411f8bd6239208dc103020b08f437f41038f6a08d43a740b3881e02ca080c2cb05a503ee177895681ef028c10240e783d210ea065c0af12e101462148ab2808b036c2f480de806700cc3d582d105920b0c47d40338066011416d82d5120101164cd82e111f100ce022899c8017002c3a08739019600cc3ad875f0eba002c3a08739077e1f1c02840e584220542066c47313c1032e1bf871080bf04d402f400b8eba2b5c01987c70ebe002c1de803300a21d6a062ca3b1461014624084730ea5002e3ae875f00661d6c005805106ea18fc3a940bf89560d5c24a4051818a1c0c36e861b076e0f74397802980a20d8a005c33307c21d7405f875d0c0200cc3ad80cb0e5e0ccc1ee871106721c8c53183e1029e168c2d3875d06ea10bc39c82ed0136074c1d382b7075204dc252855b0a2e1574291833f066a16842d2830506ce28042a9846501b61d2c01483f3066612841f483eb00160dcc160896e8017039c072800a81972afc19983e102a61c0c062c2430eb902fe0a9860080a301441d3403380661d7201fc075007d00ce39c845f0e961184391871105320e140194045808a26a205cc0b9112611d444b40b988e211cc44840b7912a226c2378898816b0e4c41840b387ca2a7c2ba8a82815f0e6c1c483930f9d00f601e82aa80af015c1b140ad807a0d8415380e0815704241c540a78aa212ba052c3310aaa115c57240138026008406e409d810e2b2a03fc471151901f60db8a2c80f3278c5728250800f001c53f80790852107443e407994fe01e4444407b8792041203cc3ef14fe292a019c0330852271a008c021002205fa031c023002a036a030c0610196033430e40618c9a0324398405f864e0f2a02ec2b10815014e22683ed081101163d582d91205010e02e81d5038e280a020c0fb09bd00ce21483f68063193c1db885c803b11bc1f6811a801322c407880fd01ed001e3f0853f15221fca002c1850461000e00480051256276c49a84f709ae247c0018921080600740438089013a02d405b80ab124a24bc03c81d706220b2c02f8a75000d000e001893703ea0582002c9db126a000c49b82b5124a007405b892f091e021c0b0892103ae0664002851109d601f2002c9db126a000c49b82b5124a007405b892f091e) (ReplayFast.packedGroup 6 0x3cc23541798d5e0edc301400983460e7c06582df061e05cc0bc8059001206e406e802308ca0a9c15d82e508361fca187c30f063b135c529430f85be032c1cf81a3000e06e20d1c1a3034b05cc21e41a3888e0676232815c8203068c187819d0201068e0d2819b03462644225898a8637066c4c8431987ae2bc218bca5f14a90c5635086a504f21a6a189c8ef122e112c48542eb8fd60baa080c8dd11c102360468100858f03bc163896e82b7056c4b742c785b20b1c4ba42c986260b2445188f301ee23aa189c9131212112c476430f921a23c42258918860b0e1c3584303817a27d2180c2cd136d028646d80a1114d0bf61cb838710ad0b061a7898706c60d9414f82c085eb10cc20c86bc85d72a743fa42e9836e1b7a170c337104105260a48aa305050b7e113803b13a10b2e3f287f083bb0b2c0ee82df077218a4569862c85bf1e6c3c8878315a61e5216dc621076e1cd2108c211051e0eb216ac3bb09fe0ba212bc44d04ae08ea139c27309250b4e31583b70f3d0b463c883b50f39084656f83a883531b443d287a100fa1d92051c33d100d014602881a88087028c021405388ea014a08ac0670229081e108837c812f158417c809701c6081a101c09704050b2e31883b90f350b0e1cf83e28583034c04142bf93fe21ca15cc25b1531087e238854d0ae2166c2494145828a087a15ac8550766194a159c8150772199a155c2430f710a4641183b90ce1083e1c483931059072614881c9041d07c630783b71585070e0e181f0853b20441dc8662849b0fb412642758ede0ed43b5420584ea0a720efc1df040a201a14ecac50c8d0a460e48648827304e40718226851720541da883e850f0ed43c9427d82d2013213bc2770ca20ed43224277876e0ee44004275876e2b02128ca2704a1004e009822684c71e4c1dc862a84bf197c1dc880c811b023453288f905ae2402125c1ef044d07c63fe83b90c99070e1db83b50c8105d60f88acd0c2102ee11e824b038602ec0b98175082e20220bac755083a1c4a013c16b02ea009a12bc3bd1295092e0e1824a81730a041ef80b907c5092e125841b0d42107c3f3424b886a10bc20e86ba8493063c04d41fd84d207f2116c2450bfd082647b827e8387117c05dc22d01760824090841d038508b621484110176090c3c4421d901a1b64407847507da192c22781b70ed5086e1c48393105108461c983891055083e1da863c84131ebc20e878683d701141b241e3848a07aa0afc025002a05fa05dc007017609840af41d1826e08c205dc00701760744133805103c6089c515811708ae1214198832b0755078e10481e3083a051a05dc00700a207442068213093e0a0c05d822b151d08262088429047a1c3a103c3a906521582102c3b510650746003815f84fe084c028c05102be01440e8869a84070d9c48283a88027037c00984c502fd07f60a68280810b0214545404b848a012a0fbc72707621d1a060c0e90182089a05fc4f7081a02fc04d8a13093d07be06c81ee809b013411341f58bd20d9205ac389016907ce26b8a2a83e30edc56341ef81a6009a0f6c21104f907ae121869083cf0f1c1d382ed13ee0bcc17a8ab683cb08f43a641e3847a1d220f0c23d0e6d077e1d883af0fed077631283b90f05076e0aa82110505031606180dc8127024c06241d98f920ee431b41d7836e14e20eac1b700fd00360a98065001a1b720e9c3b90f9906fe14a81be83a3107c3ef41cb8422082c04d41c58aa601120e1c2430fc503ae07780eb116506e648a80ef12f506d63f183890fad06be32e83a680df01bc185415f8856104434e4147847a1c32062c15f0f85003600680c4823300342804115801a098a089c00d0e1103ce006834681c300341a640bf801a286205cc00d13a9026e006809a804f00340134093876e0ed431940918fa60a743f1408f801a161c0134083801a13ba039c0b9028d013e14f8362809b003406a8aa880971ae411e867e8093234c07980ed115e22f401ec0c101d1006e1f686b48033231c07c8966802f256445f400d807a023c04180170096054c00680d700e62b9a006c019007a023c0258153002e003402480be8033012c01e801b0032084c049808306a60c0c02683d5074d01360e180168097006c049803d0032084c0a48017009a012c04881150093012c0248041115a0d840274091803600f40478017001a024413d88ad01ae02fe11e8598812301340258230802f006c01e804d0096012400b83a3022a010200bc08f007a054c0258049073e0102006c08f007a012c024800d0122035c2ed839f02a60102006c01b007a006410985fb0ba6023c0fc80930106012c0248017001a0db40a98a310122010412c85fd01c20d84027833306a602fc22d84710bf1013e0da804f0092258c0dc82c105b22562047c1130096003400b808f01b60712089c08f0096003400b80db115a01240048083057e0d9c53783a6821f08f40054091803600f4026804b022a22b2047c019009a012c0b9823104b2023c00d803d0032084c2fd85f30bfa149c2fb408f811e005c01e804d009600641188261021e006c0d7827b02e602440eb800d0106006c01e8019041a01bc109804b009212942ae85230232072c45a8967022624f20e5c049038f03bc07688da8003078c000411584f608c200cc019003502460b9803d0426)))) (q (q (ReplayFast.packedGroup 6 0x89c29b81690186094c1c5825905e201c20adc001017612942ae853b034a066c121815b076e18b20cdc001017612940cd81a2834b00040d1854b08b607220d1c24305a5067e252819b8aba05b62918a3882b706a43d14159877a0e9a0abc14b1165052633683b9103d04f604a81bd04a904e603d809a826320141da882e823f04c408f41338ef206dc37241318bbe080c2584127824e260a084c10905ee0eb2093c0ed12fd0466425884508ea214a078c81b076221aa04fc3e5080e14b41f9408181e20ebc04f882701020afa08ac84b05d21dc2078c0f11086212207ec837107e11cc41d40f190a2211c42640ef8402167a06ec0dd107a0a5c14d881281bb0a6414d87fe805726f401540d7853e020a060c65d0ac10266027846a8117022c07c80ed1175022e4ae80ef11a1008e0118074811307bc17b8560810311cc433407585ee2392038c205038607242938276809304f42aa808e808f0de41d4403390360ee43354019858e0202009c9b106022462004c09901120862000c31d0032004c23280330002003403982270012001c00bc91501f206e454b89808027000400983fd002e0a92019c01307f600ca009c0010012055c02380cb00920034153801308ca19e2024c3f9008f000400680470002055c065845b001200cc0388013009101c60198001008e055c065845b0012052419082e50093001c16540478002002402381530dba27a419187c506a5011e0008157019600241a78033002619e2021c567052500ce004843c8027004c01982d705b22452019c90f05ba26ca015c7f30f9a0cec3ee40098012006600085b9073d00260008009002f035c1b2400988be002423082a4801300240008ae7073d0026004845f08c6005c21880190426239c24f401982be0aea00bc0090002003457380cb08c20b9433c4009805a118424d800115ce0034019867880030c740008457002e00ac004801902d20124021804680d706e407e80f1118d0126035828f0495010e00b81a7044e010c2b040198056005c00c8047836608ac13f401980020064004801702d201ac17b824a8033005c0d381690002002402181bb00d20064149824a808701c413081d08057069400b4019856e037200bc00108ae000400b845d08b2116c38e401780120004222822701a6131422c8143002e179451b8a3d0e020d8c00c83190505006608a823104f6006200bc45d000100461eb83a88003005c2438009002203041388223044e13140698133024e0d84230845f00ea1c7415484f7005604640c98a2b159e084c0ed828d147a1b8c0a78a9704ce026c115830d069206cc24c8049008600043f783890fb1000600080f10115010e023800100850126098804907360e1c4304049808e06c40248043919623bc45288f500862312098c131073606c4189804981de0122098c131048e13d427380fd059104c60d883131286091c27984f513fa139c2b487ed1325049e00b845f00120d8c00b8011026228ac56783d704c204e41d44043824e010a098c0170182089c23084c502be28dc51e8096822b04c40744017802e0ff40048017044e034c060811502d200ac08c8a3d11c9045600480c10022005c16f843d044e1c740a18a4d08fe0c1c1f182cf152e0b144bf80ef1231005e004801706c500ae0de81c1010e025404c8114802f0564004801106ce030409983cd002e056c1f7817302da00ac016c567056e0e9a015c47f011a0b140158ad91362269c4a48919062200b417f831b061100ae48989b7128e263c0cf80bb083600aa0b6c9ef0411056e0ad816d056e0c2c235416d83260f34046800708fe0b144db89b1134e252448c82ff062200b4184415b879a057c0a185e5057611fc235808d05f60b144db89b1134e25244c88919062200b40cd8308802f03040ac800900220dd41b380d307b60a0c14081f9017a07a4134821901d205cc21880070346005c2e885d50bb20d2c2e7415987f210f2099c1cd1415020646b815b01da230c45f4011838e0044004816914562b3c09981590102092c0b6828f018227741138a3d0ac1071e008845f00221184060815f115205b63808008802300241d08073002205cc1608007087a0d8c48a82cb149a29e2008c3a1001203041b18a4d02da1114039805100220b2c16780a901d206e20b6c16d054213dc1254073838e01ca060c463059a05dc0b7844100a2073c13f828304b227bc09981a103e60b8c0e980c10371074e141800907b60b7c220805104fe09640d081f303a60adc04642e387360c1216fc361044d074e141800903a60d8a166c46302ee00240b7844107420d8c0288a4d05960b3c234834e859701cc23f89bb058b0bac16541f3862a1a7a0e9c3d7074d071e32d82fc809325b42a3896a8003012407e80ef12ee25f4000893a809303f40778968802f071c00c8049058a005a0e3c4bf05ba006206ec8e708a9024e0e98638802726944d082e311f90026004801303e60162009c0930012004c5678213045606ca049c39f0012126c009845f02e2118411382a501ba008c15d80330125004e004801308c60022009c45f002506c64718989059a263200cc1c70031002600480bb073e032c187831f05be06c426b898101da25ea18fc059061d0056011801501b90c3e187800901960e7c05d82df03710c3e21e817308890a9e232834e8347) (q (ReplayFast.packedGroup 6 0x11a422e803700ce038406f80eb00c204d413c8a0c81d725544a9800301ee139c502856912a2065c11480eb129d038606e80c5041a134c234845d144209841f7803881bb11a405d845d0cb6042a06ccab90e41035e04a83b9013d03563d182410d55034e122823d0d01033e22e8038818f0fbc231843c818b14941f2837b073602ec51a40c3875e1cc2060c23d02e902fe0cf872c813b090c04e40b5832a2532055c61d076e1cc2051c609076e1bca04fc243048a1a2a04ec23d0df9025e1cd837a812b090c1164093847a1d1a048c15503d9023e39083b90c3100be02a8a89005e0d9a02cc01500b101960e28364808701940f381388073010c08f806e806b00e401a8366811711cc4ad40898c0a0ee436240878036002a041c3b50a3901fe4018823103a1f2c569881880f31c6c1dc861280eb1adc1b28363051e025a038c14f0b3901be021836680d32934167406784c22ba2029c261147a059404c404f827e0ea2026c14d0b3901261c9867a8087018c04b4023802a090c1228698803b06340c887bf032207fc36a40198d4e0ee43014015809200740b4816f0032005422d80aa802b006400e8169044e05bc026817100ce277c061808305de0e9c09e8023016e11fc0b98015026e035c0278043010a27c4037404387ae001c21e8126803b0064011800102de05cc22d8461016e007444d87bf0efe1bb4444889704b6075a00ec01d0daa1ed43e087bb0ed21ef454a81b7055a01fa00ec0b7003a010c0298069112a224412d853880d32a54290852b1386138c13289bf0ddd014e05b801d00861e0412d81510a4e06dc44840438efa1b3c021840f14b621b200ec77910fe1b9444282010039013622d80188093118400c40438efa1de454a877e803301240b7801902d2010c0554049808605bc00c8163044e031c0b985b900460a9404880cb073e265408a80b500e214a428a835f06b204c2021c049003205cc11380d5019e05a4034804304f901262dc801880670ce40514019803205bc02489df02e2089c06280230c86012400c816f13be04340a2826b04b202241138067010605cc011846b006617340d78079077a02fc07e8109029215b452a4033805a09641b0829305ce04240a487190065012602480e080870bdc04782a50085012622b801902e2019c0b4824b05ee0eb411380d3009202640c2802302e6013433783b91041013607e8109129a00ca012c2b1013d0066011815d000205bc011802d044e00d406980d90ac20b9c0b980c1030e0d840268097004a0bcc0e0808b003206140c7822f0456065c0d381ab090a014c24f808d000e02dc18b87ee80a7158417383d900a500661b08075010e025404e805501c600f41d483d50032024a045c8130cca1b9442d887f016a1f8c03682b11281014e02980fd0212022c33584130c71014e084805301170ee406e808a80a719ac029866c821320941dc867281fb204c1dc8664809b13dc02640ef88262b4a06ecadd0f31024606e809081c3008c0ae40b582662212038c3f5149e0f94448402382de05cc0118461004604240388169027a089c4ef80c30176000407785b9028a096413580fd02420dd405a8363052a0fdc29089c301c20dd41ee83bd095a090c3c64121894a15742ad853b1386042c09182b2821712942ae852307ee299c51c8a9281fb01c407785b90176196c07e404f809e07ba084c10908c2008a084c10901de0dd42dc80c106c90426038800101de16e405d84a50ac614cc2ae85230212090c13141098212090c0ee410983b20424121879682130ee40a0866881fb18ec533855e81df01c405d8001019612942ae855b0a76270c07781210516066c1da8257107103be252855d0a46299c51c8817076a210204cc1d104a50226136810a80eb01d45718231027e281c1d44075955a09bc1d4407188ae008e01185cb00ea01c40b4802306ea089c04c81ee80eb05c40b4802300e216e4034808900e902d61cd81b48113089c0f780d3011e0bdc09d8a0f075a10f4024808915c50126127804881130dd405d819700d501d61ba84f701120d92038c023000202d410d87850b5e083c0778206809b01d404140238046089c033804d02d207bc06985b901760004038814504b212942ae85630ab614ec25b89c301fa056408487b682b3048c25c82ef02b105160b4813d04a2063c571412384be087432583b90cc10426440888b0dce06b444340fd894a159427e855d09c2148c5338a39111e1ba433481450f7101c60268023044e019c0b481ef02e2034c2dc80bb08b6023c17b83bd094a156c4e180710566097c54f829c80e312942ae852307ee0a540214023800202ec01184a50aba14ec0ad82430351008e02684f702d216e4011824a809b01c40b480fd00ce013408480aa81fb000405d8071024603f4252855d0ac6156c29d84b71386068c0d281a98f661d9c36987af00fa1ec20d2c1a510f61ddc15c887c834b069412b8882834b0994239886d0d99068e440888b0ef61b9c03e88868337087414540fd80e205a411380d5019e02ec00084f7011e116c1de89c5051609d425484bb050e03f2091c0010176048c0adc4a514ce15742918a390555048e0b4822701aa033c05d8001094a15742ad85230a2e0fcc1fb8a3909420a54034804d011e0bdc22d83bd05260abc1b8885f05a2048c3b9407182b6) (ReplayFast.packedGroup 6 0x12dc29980bb08e62a9454f805d092609641de818503f2041c118804d01d100fe01f804187420d8c0fa82a102d6044c020403f803e005c007873c803f005c05f801710d6106442b82b1090e003c432886b10f211cc43588570e8a0e84039801f0062202c41a8a4906b21dd41108a1b07da116c438401f8c1a007c1a789b500ae26a2014c00f0095005e00b8047007e0e5405d83b1067a121c2528563096e124402880d90c7e00a432c879a80a300e422d8080808f00fc0078104807f003c08183b1006f119428e40298dae08dc365401780520cf41d983b1002e270401f8395006e1b2c3ac862103ee27ac524855d0dee116c29d807d001500de24384a50c7e158c39084b70922116c01b403f807e1d8a00bc23d007e119400b403f87620ebc19e803f004603c401c8844807f0efc402882f00730a8c3804029867a121c00783af00e60e84003843d136602a421889f1135a00a41e8803913020ad44148a4906ca045c023403b847a223201cc3bf05622202012c1b7132d008e23989ca801f00e4012800f07de019401d85b900b2008c0a180b308c22b6a011c02308c22b6c06d83b5047e1e9a01dc065004a0fbc048805900a2003c012803b08c6008e04d80b7004602d41ae803f0f8100ee007802507de035c01d815f1412288c51b8461003202d422181a1042a1f4417c810081af10fc00e82170109016601280d708ba02440328039004a003c1f7845701360164011c6970d86008c35e405988ae085c21f803b144601640d040db847e1e62059c4150165035e1f78050816b08fc3de40b3847e1eea04dc7bf047e1b02042c47f010900fe01f87ba8123089c01c4085816e2662032c001007100be017873280730194231803880cb003c03280250d061d843b1803f0ead019611c8025001e1b04351803908ba1b0c35f83e708e216ac23486a680bf08e43b0405584721c52027c2390e8900fe213847315aa153c05a84928073035c012c4f7004900be1db861e8053001c21e83a100e626e2012c029007e00bc007802501b6013c176803904ce03cc04d81550585013e0a783c910ed00e617681cb04fd00960188a49002a00e408c8845105e00943e94039875e1d14438877510ae0884112402f807e00a402783ef0086005402a803908c20fbc007804300aa005401c82ed016e017c21e800708fe0bb4048802f00e20924547402f85da072c0a78983005e03e448c405f84ce09a40ed809a80ab09845108052809f00a401f80b3001e0fbc0704041809e0e8403281f5010a017c02a804081c311841d0807308fe02dc003843d137502ce007864314920fbc02783a10e0206bc1b281f50422021402a8117008100fe014800f007e02cc22d80db81be0572059c45b101500fe01480b308b61e3c1f7801508ba010c010c181007e008406d83668167003c1f7845b08ae0252051c8750762208204ac43d000e0e84039834f003e26ca027c137009e011a011c023152900a6007801501ba039404a80ab0a0a00a4557837b082629842968ad28053115c0144095812a003c00a85050052115c051402588260092051c015155e03740728475002a05841de84a90ae614c4077837a8053005400780e50052003c00a81890146037204ac00f002a039428280dd016600a400a8aaf08ea0f94075809508c602ba04ac1b7089e14e429e825b0e0e08842784029801e0054557850508fe003c00a80950312037423a80e500520fbc070851d05da0dec21e82bd0331038623a83e501c102ce00a800f0146115c0c440a3802a141423983e50166028c28e40b38a0a28bc1bd83bd056202ca070c015014716ac1bd4029801e005405180e1005103ae097876881cb1cec11a87a881c3003c00a80bf0762118428e40dd8f7608d43ab4095831202542078aba8053003c00a8189017e0fbc1bd8073087a001c1d0833d136602a41a789f1145e00a205fc12b0f5902be36482350da902ae52b87a681472aac11a88ab0e89008e29085231386153401140958ec2103c3ab402b894621b2011c47304e62a0200fc02b10ea0b843f9401790f20ec4412400f87de005c011801f001e05fc011800f003e005c1f780150301008e0118001017e02bc06e8023012a02fc00b823d03e202f407080bb094a157429d81f105b6028c22d80ab0015038630283b70d8d02ae0f881d508c202aa04ac023012a037e2698a3101ca082c13481e70135037600b80d787de05f205fc095004602fc1ba801707de0116006836503ea01140108180817f005c1f780bf02f9031e05d84d31462096413382690d0a018443484b8818b098404c81a704fd02fe0118095047a010c05d84a50aba148c52a8a390016116c047404389a603941058042812b008c00080950df608f404a80bb094a157429180bf0e520fdc14d870a817f02ec11e8095075e02fa04ac65b012902f622d8052812b02ec0df870080c302f404d83490431008e12180c5002a09140308095004602ec34788df0ac60ee4299809f08b61a543448ad30d25018606280150b72090c05d8785094a1574122816d0d2500de228800a802f018401b8227018e02ec02c839f0196005a030c469006e00042dc806080cf00541dc809480c3005406b4037818a118c01b80d3017611740878a550d0a148c10f4037818a0374063846304e202ec0c9820d03b6059c51084d304b2))) (q (ReplayFast.packedGroup 5 0xa0c004806105120af405c808d014202b407a814a8023001422f801702aa001401c80030062004402f81ff0026039c02f844500aa10cc22c80848027055402f805b088a0154232843304fe00244e682bd08b202dc181801280231a0c30180c907b21b0435e86a300b61114016841908ca055c04680ad059d00160be80038006004400280ab08ca020a002c01108be000c072837b0a0a062405780dd08e61064002886d0056153c12c825b0a6203ac02e818501310016001801701ba00441bd81890832141423980e5006e009c3cc83390116008c066854f00f60ef412c8531020e01740748004804f044420c835b079a0bec151836701a2009c142845b0f7a2b4c01f852f078214ec16a8a5c806f04941dc80368023003c08180038076117c01d800f002e1e2c33280470076003c3f1885b10fe0ac456880170f161994372874f042601c4064838708c200d4409806d0006018c071803d0576251449c80ed002224fa01dc01701be00ec0ce803908ca116403780b7042203fc02683b90cda19ac311861f0086181a026c7250eda206c36d881f00870884126403b802e010c01d8016808f0edc41e403b801e222442d866500760ee440980bd01f60bb422d825d110a11c43f1887f000e10f423f81988073116402940258fe61bb443188930efe225c15880248063011c33b40298d8608e43b1401f803e1ae200bc0310052005c11e870a806300c422f8029002e00e401480bb002e0134389870f08e60e6431f83cf0901013611e8028807308f438b40318052005c00781468053005c3ee8029002e0ec41d787cd00721f4a014c017001e1f8a00bc01708be00a4007873d0061005e0148031002e08f43a14041847a185a014c04108be01340148030809b010422f8041009a003c23081de807700ec3a8404d80620104007804d009e0ec4094404f88c20102026c21315a211840c383a1075a0d9408b82828083005c01880d3002e00c40268041047a030a026c0bb072a12942b18533001e222c43e885915a60ec4441845b102100c6018801710ea003c22f8864807f08ec2ba8ad28063003c00b83af0062117c1d8800f08c2204a018c889014600e44274017802e091400b804f002e10cc0c9833d075e00fc018880b04661b7c52481ff092e1534270838f08b6045201fc017090e064c007803f003d011e11c86c8807f0e841b283630c1a28241a7844500d1007e11c874e802f005c00f86b3047a19f200fc01f002e027400b801f007e0ddc0608093008e08f439f4047954e156c4e18563096e02ec239863f154a2a7c0238493067e0cd409685e10dc217740fd83c2808f2a9c2ad89c30ac6) (q (ReplayFast.packedGroup 4 0x10f40038a8f045201ac067839e8013000c233800f000a0d3c03983a1087a001c04a89b303ca00cc0a3400588d2000e0018005001e041422f8003000a002428e85050176025c2528563096e062c37c80bb01161492004c003000a003c2328104800b000c00b8005001200341ba80c68013003c00180050096117c0018005001205ec005837503d60122005c00f009600e406980bb094a15742b1853b0a6611640054009801e000c00284650095001600b80050f16002422f801080131184002c01701be000c00280c50012004405d80cb094a15742b1853b0a66116400581c28013000c00280110176031422c807506ea12942ae85630a7614cc005807f077219540048290801708f40448079011e002c00d807d0de1004600782050f1e0082002c01701be11940024009847a1d543898ad3001500160078003001200141db80408013003c00181e103ca005c05d804508b60dd425281470ac614cc11e80870e91001611e872a800700140018540800b000c00b800909a607f4518826700c20014014815307c228c4133825909a607e430a800d08be0e7c10c807701620474052845906c2060c1de8567088a02dc046802515b2029a004c003001205e411c802e8013001422f8011002e000c002828104ce09a42228465006a006402f80550866) (ReplayFast.packedGroup 3 0x27b80030002001422f80068003002400180010b72001400582430f09002e0038177002a02ec2dc84a50ac612dc232809f001609141da80d50d5a19d434681ad0d51002e22c80068013000c002800708be000c00a8005000e05dc006400180060004004800b002a003c04f800100cd003e00a800102ee117c006c445042e007404d8459010a0bd456c400b88ca00260018005000f005400781e30d7208fc3da40058002000e002846700050016002800f0096007a002c00508c6000a002c00308ce003c08d800900060014510820d03b6134c14184d704c2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14429 : (runProg 6 (evenMask 217) (s14429,get4 s14429 0) p14429).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h46 h64 h76 h82 h91 h94 h100 h109 h123 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u123 (R u121 Z2949 121) 123)
  have u125 := (R u123 (R u121 Z2954 121) 123)
  have u113 := (R u123 (R u121 Z2955 121) 123)
  have u105 := (R u123 (R u121 Z2956 121) 123)
  have u89 := (R u123 (R u121 Z2957 121) 123)
  have u59 := (R u123 Z3018 123)
  have u124 := (R u123 (R u121 (R u91 Z3048 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3057 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3059 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3060 91) 121) 123)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u118 := (R (R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126) u128 128)
  have good : Claims4 f s14429 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5716 u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1197,Z2620,Z4911⟩,⟨⟨(R u71 Z318 71),(R (R Z5856 u115 115) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R Z2873 u115 115) u127 127),Z5085⟩,⟨⟨(R Z621 u45 45),Z6864,(R Z621 u45 45),(R Z621 u45 45)⟩,Z1951,Z3642,(R Z5347 u115 115)⟩,⟨⟨(R u82 Z915 82),Z7484,(R u82 Z915 82),(R u82 Z915 82)⟩,Z2248,Z4126,(R (R Z5586 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5750 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u57 Z1242 57),Z2676,(R Z4951 u127 127)⟩,⟨⟨(R u7 Z336 7),Z6716,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1746,(R u57 Z2945 57),(R Z5135 u100 100)⟩,⟨⟨(R u7 Z710 7),Z6888,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u71 Z2010 71),Z3775,(R Z5368 u115 115)⟩,⟨⟨(R u28 Z987 28),Z7808,(R u28 Z987 28),(R u28 Z987 28)⟩,(R (R (R (R Z2293 u76 76) u100 100) u107 107) u124 124),Z4297,(R Z5612 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5779 u115 115),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u28 Z1412 28),(R (R Z2715 u100 100) u115 115),Z5009⟩,⟨⟨(R u65 Z415 65),Z6758,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1819,Z3382,(R Z5190 u124 124)⟩,⟨⟨(R u71 Z751 71),Z6975,(R u71 Z751 71),(R u71 Z751 71)⟩,Z2052,Z3818,Z5399⟩,⟨Z1074,Z2418,Z4458,(R (R Z5652 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5812 u107 107) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u91 Z1580 91),(R u126 (R u118 Z2812 118) 126),Z5043⟩,⟨⟨(R Z490 u76 76),Z6812,(R Z490 u76 76),(R Z490 u76 76)⟩,Z1836,Z3528,(R Z5278 u107 107)⟩,⟨⟨(R u82 (R u65 Z840 65) 82),Z7195,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,Z2177,Z3861,(R Z5415 u124 124)⟩,⟨(R u7 Z1146 7),(R (R Z2504 u110 110) u128 128),(R Z4595 u107 107),(R Z5695 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5734,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1207,(R Z2635 u59 59),Z4938⟩,⟨⟨(R u71 Z322 71),(R Z5860 u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u1 Z1666 1),Z2884,(R Z5115 u100 100)⟩,⟨⟨(R u109 Z635 109),Z6869,(R u109 Z635 109),(R u109 Z635 109)⟩,(R u118 Z1969 118),Z3663,(R Z5351 u127 127)⟩,⟨⟨Z940,Z7614,Z940,Z940⟩,(R u12 Z2252 12),(R Z4170 u115 115),(R (R Z5593 u100 100) u115 115)⟩⟩,⟨⟨⟨Z35,(R Z5755 u107 107),Z35,Z35⟩,(R u91 Z1384 91),Z2680,(R Z4982 u107 107)⟩,⟨⟨(R u7 Z342 7),Z6731,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1761 u100 100),(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z5152 u115 115)⟩,⟨⟨(R u7 Z719 7),Z6893,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u71 Z2018 71),Z3782,Z5375⟩,⟨⟨(R u82 Z999 82),Z7823,(R u82 Z999 82),(R u82 Z999 82)⟩,(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R Z4306 u124 124),(R (R Z5623 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5783,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1447,Z2719,(R Z5016 u115 115)⟩,⟨⟨(R u12 Z452 12),Z6763,(R u12 Z452 12),(R u12 Z452 12)⟩,Z1823,Z3388,(R Z5206 u124 124)⟩,⟨⟨(R u12 Z775 12),Z7036,(R u12 Z775 12),(R u12 Z775 12)⟩,Z2064,Z3825,(R Z5403 u115 115)⟩,⟨(R (R (R Z1098 u18 18) u30 30) u54 54),(R u109 Z2431 109),(R (R Z4478 u100 100) u107 107),(R Z5659 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5844 u115 115),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u91 Z1585 91),(R u126 (R u118 Z2818 118) 126),(R Z5047 u115 115)⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z6817,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,(R Z1893 u45 45),Z3548,(R Z5303 u115 115)⟩,⟨⟨(R u82 Z892 82),Z7223,(R u82 Z892 82),(R u82 Z892 82)⟩,(R (R Z2188 u110 110) u122 122),Z3868,(R Z5519 u124 124)⟩,⟨(R u71 Z1163 71),(R u57 Z2515 57),Z4662,(R (R (R Z5700 u100 100) u115 115) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5740,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1225,Z2668,Z4942⟩,⟨⟨(R u71 Z328 71),(R (R Z5864 u115 115) u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u65 Z1698 65),(R (R Z2899 u54 54) u64 64),Z5121⟩,⟨⟨Z652,Z6876,Z652,Z652⟩,(R u7 Z1984 7),Z3694,(R Z5359 u100 100)⟩,⟨⟨(R Z966 u115 115),Z7632,(R Z966 u115 115),(R Z966 u115 115)⟩,(R u12 Z2257 12),(R Z4182 u124 124),(R Z5599 u107 107)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z5760 u107 107) u127 127),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,(R (R u91 (R Z1388 u89 89) 91) u92 92),Z2684,(R Z4990 u127 127)⟩,⟨⟨(R u71 Z363 71),Z6744,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1773,Z3318,(R (R Z5163 u107 107) u124 124)⟩,⟨⟨(R u71 Z736 71),Z6897,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u71 Z2023 71),Z3787,Z5379⟩,⟨⟨(R u82 Z1012 82),Z7832,(R u82 Z1012 82),(R u82 Z1012 82)⟩,(R u62 (R u46 Z2362 46) 62),(R Z4422 u100 100),Z5639⟩⟩,⟨⟨⟨Z164,(R Z5787 u127 127),Z164,Z164⟩,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R Z2744 u54 54) u61 61),(R Z5020 u127 127)⟩,⟨⟨Z473,Z6784,Z473,Z473⟩,Z1827,Z3470,Z5237⟩,⟨⟨Z798,Z7105,Z798,Z798⟩,(R Z2078 u100 100),Z3829,(R Z5407 u127 127)⟩,⟨(R u118 (R u82 Z1121 82) 118),(R u46 Z2458 46),(R Z4504 u100 100),(R Z5665 u100 100)⟩⟩,⟨⟨⟨Z295,(R Z5848 u124 124),Z295,Z295⟩,Z1606,Z2827,(R Z5055 u127 127)⟩,⟨⟨(R u28 (R u12 Z556 12) 28),Z6827,(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,(R u109 Z1905 109),Z3566,(R Z5328 u100 100)⟩,⟨⟨(R u82 Z904 82),Z7267,(R u82 Z904 82),(R u82 Z904 82)⟩,(R Z2210 u59 59),Z3882,(R Z5549 u124 124)⟩,⟨(R u71 Z1171 71),(R (R Z2581 u54 54) u58 58),Z4682,(R (R Z5704 u100 100) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5744 u115 115),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1231,Z2672,(R Z4947 u115 115)⟩,⟨⟨(R u71 Z332 71),(R (R Z5871 u124 124) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1724,(R u118 Z2905 118),(R Z5126 u127 127)⟩,⟨⟨Z689,Z6883,Z689,Z689⟩,(R u7 Z1995 7),Z3742,Z5363⟩,⟨⟨Z977,Z7732,Z977,Z977⟩,(R u12 Z2261 12),(R Z4266 u100 100),(R Z5606 u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5775,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u28 (R u12 Z1408 12) 28),Z2692,(R (R Z5000 u100 100) u124 124)⟩,⟨⟨(R u71 Z368 71),Z6752,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R Z1814 u100 100) u115 115),Z3341,(R Z5181 u124 124)⟩,⟨⟨(R u71 Z745 71),Z6910,(R u71 Z745 71),(R u71 Z745 71)⟩,Z2042,Z3801,(R Z5386 u107 107)⟩,⟨⟨Z1049,Z7849,Z1049,Z1049⟩,(R u62 (R u46 Z2368 46) 62),Z4442,(R Z5643 u115 115)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z5804 u107 107),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,Z1553,(R u126 (R u118 Z2803 118) 126),Z5036⟩,⟨⟨Z486,Z6789,Z486,Z486⟩,Z1831,Z3505,Z5262⟩,⟨⟨(R Z806 u76 76),Z7165,(R Z806 u76 76),(R Z806 u76 76)⟩,(R u57 Z2086 57),Z3854,(R (R Z5411 u115 115) u127 127)⟩,⟨(R u7 Z1137 7),Z2489,(R (R Z4512 u100 100) u127 127),(R (R Z5676 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z5852 u124 124) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R Z1630 u30 30) u64 64),Z2848,Z5075⟩,⟨⟨(R u28 (R u12 Z563 12) 28),Z6856,(R u28 (R u12 Z563 12) 28),(R u28 (R u12 Z563 12) 28)⟩,Z1920,Z3609,(R Z5340 u100 100)⟩,⟨⟨(R u82 Z910 82),Z7275,(R u82 Z910 82),(R u82 Z910 82)⟩,Z2244,Z4098,(R Z5575 u124 124)⟩,⟨Z1182,(R u118 (R u82 Z2599 82) 118),(R Z4714 u124 124),(R Z5712 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5722 u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1200,Z2623,(R Z4919 u124 124)⟩,⟨⟨(R u71 Z319 71),Z5857,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R Z2876 u115 115) u127 127),(R Z5086 u124 124)⟩,⟨⟨(R Z625 u45 45),Z6865,(R Z625 u45 45),(R Z625 u45 45)⟩,(R u118 Z1953 118),Z3645,Z5348⟩,⟨⟨(R u82 Z916 82),Z7488,(R u82 Z916 82),(R u82 Z916 82)⟩,(R u12 Z2249 12),Z4138,(R Z5587 u100 100)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5751 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1288,Z2677,(R Z4977 u124 124)⟩,⟨⟨(R u7 Z337 7),Z6724,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1755,(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61),(R (R Z5136 u100 100) u124 124)⟩,⟨⟨(R u7 Z713 7),Z6889,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u71 Z2012 71),Z3776,Z5369⟩,⟨⟨(R u28 Z988 28),Z7810,(R u28 Z988 28),(R u28 Z988 28)⟩,(R (R (R Z2294 u76 76) u100 100) u124 124),Z4298,Z5613⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5780 u115 115),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u28 (R u12 Z1413 12) 28),(R (R (R Z2716 u100 100) u115 115) u124 124),(R Z5010 u124 124)⟩,⟨⟨(R u65 Z418 65),Z6759,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1820,Z3384,(R (R Z5192 u124 124) u127 127)⟩,⟨⟨Z758,Z6987,Z758,Z758⟩,Z2053,Z3822,Z5400⟩,⟨Z1075,(R Z2423 u45 45),(R Z4462 u124 124),(R Z5653 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5814 u107 107) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1581,(R u126 (R u118 Z2813 118) 126),Z5044⟩,⟨⟨(R Z492 u76 76),Z6814,(R Z492 u76 76),(R Z492 u76 76)⟩,Z1837,Z3534,(R (R Z5283 u107 107) u124 124)⟩,⟨⟨(R u82 (R u65 Z843 65) 82),Z7197,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,(R (R (R Z2183 u105 105) u110 110) u122 122),Z3862,(R (R Z5417 u124 124) u127 127)⟩,⟨(R u7 Z1148 7),(R (R Z2506 u110 110) u128 128),(R (R Z4614 u107 107) u124 124),(R (R Z5696 u100 100) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5736 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1213,(R Z2638 u59 59),Z4939⟩,⟨⟨(R u71 Z325 71),(R Z5861 u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,(R u1 Z1672 1),Z2885,Z5116⟩,⟨⟨(R u109 Z641 109),Z6870,(R u109 Z641 109),(R u109 Z641 109)⟩,(R Z1972 u110 110),Z3666,(R Z5356 u100 100)⟩,⟨⟨(R Z942 u27 27),Z7621,(R Z942 u27 27),(R Z942 u27 27)⟩,Z2253,Z4177,(R (R Z5596 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5756 u107 107) u115 115),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u123 (R u91 Z1385 91) 123),Z2681,Z4985⟩,⟨⟨(R u7 Z343 7),Z6732,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1762 u100 100),(R (R (R Z3233 u59 59) u61 61) u64 64),Z5153⟩,⟨⟨(R u7 Z720 7),Z6894,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u71 Z2019 71),Z3783,Z5376⟩,⟨⟨(R u82 Z1000 82),Z7825,(R u82 Z1000 82),(R u82 Z1000 82)⟩,(R (R (R u109 Z2345 109) u110 110) u125 125),(R Z4310 u127 127),(R (R Z5624 u107 107) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5784 u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1461,Z2735,Z5017⟩,⟨⟨(R u12 Z453 12),Z6775,(R u12 Z453 12),(R u12 Z453 12)⟩,Z1824,Z3443,(R Z5207 u127 127)⟩,⟨⟨Z782,Z7038,Z782,Z782⟩,Z2071,Z3826,Z5404⟩,⟨(R u82 Z1103 82),(R (R Z2452 u107 107) u127 127),(R (R Z4480 u100 100) u107 107),(R Z5660 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5845 u115 115) u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u91 Z1590 91),(R u118 Z2821 118),(R (R Z5049 u115 115) u124 124)⟩,⟨⟨(R u28 (R u12 Z549 12) 28),Z6822,(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,(R Z1897 u45 45),Z3550,(R (R Z5305 u115 115) u124 124)⟩,⟨⟨(R u82 Z894 82),Z7234,(R u82 Z894 82),(R u82 Z894 82)⟩,Z2196,Z3875,Z5536⟩,⟨(R u71 Z1165 71),(R u57 Z2516 57),(R Z4666 u124 124),(R (R (R Z5701 u100 100) u115 115) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5741 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1226,Z2669,(R Z4943 u107 107)⟩,⟨⟨(R u71 Z329 71),(R (R Z5866 u115 115) u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,(R (R Z1706 u105 105) u113 113),(R (R Z2900 u54 54) u64 64),(R Z5122 u115 115)⟩,⟨⟨Z654,Z6877,Z654,Z654⟩,(R u7 Z1987 7),Z3696,(R Z5360 u100 100)⟩,⟨⟨Z970,Z7639,Z970,Z970⟩,(R u12 Z2258 12),(R Z4186 u127 127),Z5602⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5768,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u28 Z1405 28),Z2685,(R Z4991 u100 100)⟩,⟨⟨(R u71 Z365 71),Z6746,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1788,Z3319,(R Z5176 u124 124)⟩,⟨⟨(R u71 Z739 71),Z6898,(R u71 Z739 71),(R u71 Z739 71)⟩,Z2030,Z3789,(R Z5380 u124 124)⟩,⟨⟨(R Z1021 u92 92),Z7844,(R Z1021 u92 92),(R Z1021 u92 92)⟩,(R u62 (R u46 Z2364 46) 62),Z4426,Z5640⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z5788 u124 124) u127 127),(R Z188 u76 76),(R Z188 u76 76)⟩,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2761,(R Z5023 u107 107)⟩,⟨⟨Z476,Z6785,Z476,Z476⟩,Z1828,Z3498,Z5241⟩,⟨⟨Z800,Z7116,Z800,Z800⟩,(R Z2079 u100 100),Z3830,(R Z5408 u115 115)⟩,⟨Z1129,Z2463,(R (R Z4506 u100 100) u124 124),(R (R Z5670 u100 100) u124 124)⟩⟩,⟨⟨⟨Z296,(R Z5849 u127 127),Z296,Z296⟩,(R u28 Z1611 28),Z2830,(R (R Z5056 u124 124) u127 127)⟩,⟨⟨(R u28 (R u12 Z558 12) 28),Z6832,(R u28 (R u12 Z558 12) 28),(R u28 (R u12 Z558 12) 28)⟩,(R u109 Z1908 109),Z3581,Z5330⟩,⟨⟨(R u82 Z905 82),Z7268,(R u82 Z905 82),(R u82 Z905 82)⟩,(R Z2213 u59 59),Z3883,(R (R Z5554 u107 107) u115 115)⟩,⟨(R u71 Z1172 71),(R (R (R Z2582 u18 18) u54 54) u58 58),(R Z4686 u124 124),(R (R Z5705 u100 100) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5745 u115 115) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1232,Z2673,Z4948⟩,⟨⟨(R u71 Z333 71),(R (R Z5872 u124 124) u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,Z1726,(R u118 Z2916 118),(R Z5132 u100 100)⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z6884,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,(R u7 Z1996 7),Z3754,(R Z5364 u107 107)⟩,⟨⟨(R u28 Z978 28),Z7798,(R u28 Z978 28),(R u28 Z978 28)⟩,(R u12 Z2262 12),(R Z4278 u107 107),(R Z5607 u127 127)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z5776,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,(R u28 Z1409 28),Z2705,Z5006⟩,⟨⟨(R u71 Z369 71),Z6755,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R (R Z1815 u100 100) u107 107) u115 115),Z3351,(R Z5184 u115 115)⟩,⟨⟨(R u71 Z746 71),Z6913,(R u71 Z746 71),(R u71 Z746 71)⟩,Z2044,Z3803,(R (R Z5388 u107 107) u124 124)⟩,⟨⟨Z1070,Z7851,Z1070,Z1070⟩,(R u46 (R Z2370 u45 45) 46),Z4446,(R (R Z5645 u115 115) u124 124)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z5805 u107 107) u124 124),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,Z1557,(R u126 (R u118 Z2806 118) 126),Z5038⟩,⟨⟨(R Z487 u76 76),Z6791,(R Z487 u76 76),(R Z487 u76 76)⟩,Z1833,Z3506,(R Z5266 u124 124)⟩,⟨⟨(R Z809 u76 76),Z7173,(R Z809 u76 76),(R Z809 u76 76)⟩,Z2136,Z3858,Z5412⟩,⟨(R u7 Z1139 7),Z2498,(R Z4582 u124 124),(R (R (R Z5678 u100 100) u107 107) u124 124)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z5853 u115 115),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1640,Z2850,Z5078⟩,⟨⟨(R u28 (R u12 Z565 12) 28),Z6858,(R u28 (R u12 Z565 12) 28),(R u28 (R u12 Z565 12) 28)⟩,Z1924,Z3613,Z5341⟩,⟨⟨(R u82 Z911 82),Z7288,(R u82 Z911 82),(R u82 Z911 82)⟩,Z2245,(R Z4102 u115 115),(R Z5576 u127 127)⟩,⟨Z1186,(R u82 Z2602 82),(R Z4722 u124 124),Z5713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5723 u107 107) u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,Z1203,Z2632,Z4921⟩,⟨⟨(R u71 Z320 71),(R Z5858 u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1659,(R (R Z2877 u115 115) u127 127),(R Z5087 u127 127)⟩,⟨⟨(R u109 Z629 109),Z6866,(R u109 Z629 109),(R u109 Z629 109)⟩,(R u118 Z1956 118),Z3649,Z5349⟩,⟨⟨Z917,Z7576,Z917,Z917⟩,Z2250,(R Z4142 u100 100),(R Z5588 u100 100)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5752 u124 124) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R (R Z1313 u18 18) u30 30) u58 58),Z2678,(R Z4979 u100 100)⟩,⟨⟨(R u7 Z340 7),Z6727,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1759 u100 100),(R (R (R Z3092 u58 58) u59 59) u64 64),(R (R Z5137 u100 100) u127 127)⟩,⟨⟨(R u7 Z714 7),Z6890,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u71 Z2013 71),Z3778,(R Z5371 u124 124)⟩,⟨⟨(R u28 Z990 28),Z7813,(R u28 Z990 28),(R u28 Z990 28)⟩,(R u109 Z2336 109),Z4299,Z5614⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5781 u115 115) u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u28 (R u12 Z1414 12) 28),(R (R (R Z2717 u100 100) u115 115) u124 124),(R Z5011 u127 127)⟩,⟨⟨(R u65 Z424 65),Z6760,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1821,Z3385,Z5197⟩,⟨⟨(R u12 Z770 12),Z7018,(R u12 Z770 12),(R u12 Z770 12)⟩,Z2055,Z3823,(R Z5401 u124 124)⟩,⟨Z1076,(R Z2425 u45 45),(R Z4466 u127 127),(R Z5656 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5841 u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1582,(R u126 (R u118 Z2815 118) 126),(R Z5045 u124 124)⟩,⟨⟨(R u12 Z497 12),Z6815,(R u12 Z497 12),(R u12 Z497 12)⟩,Z1838,Z3545,(R Z5301 u124 124)⟩,⟨⟨(R u65 Z849 65),Z7198,(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R (R Z2185 u105 105) u110 110) u122 122),Z3864,Z5511⟩,⟨(R u71 Z1158 71),(R u57 Z2509 57),Z4650,(R (R Z5698 u100 100) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5738 u115 115),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1219,Z2666,(R Z4940 u100 100)⟩,⟨⟨(R u71 Z326 71),(R (R Z5862 u124 124) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,(R u65 Z1689 65),Z2888,Z5117⟩,⟨⟨(R u109 Z644 109),Z6872,(R u109 Z644 109),(R u109 Z644 109)⟩,Z1977,Z3670,(R Z5357 u100 100)⟩,⟨⟨(R Z943 u27 27),Z7623,(R Z943 u27 27),(R Z943 u27 27)⟩,Z2254,Z4178,(R (R Z5597 u100 100) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5758 u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u123 (R u91 Z1386 91) 123),Z2682,(R Z4986 u115 115)⟩,⟨⟨(R u7 Z344 7),Z6733,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1764 u100 100),(R (R (R Z3234 u59 59) u61 61) u64 64),Z5154⟩,⟨⟨(R u7 Z725 7),Z6895,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u71 Z2021 71),Z3784,(R Z5377 u115 115)⟩,⟨⟨(R u82 Z1008 82),Z7828,(R u82 Z1008 82),(R u82 Z1008 82)⟩,(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),Z4370,(R Z5636 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5785 u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z1472 u30 30) u61 61),(R (R Z2740 u54 54) u61 61),Z5018⟩,⟨⟨(R u12 Z456 12),Z6781,(R u12 Z456 12),(R u12 Z456 12)⟩,Z1825,Z3446,Z5229⟩,⟨⟨Z787,Z7049,Z787,Z787⟩,Z2076,Z3827,Z5405⟩,⟨(R u82 Z1114 82),Z2454,(R Z4486 u100 100),(R (R Z5661 u100 100) u124 124)⟩⟩,⟨⟨⟨Z267,(R (R Z5846 u115 115) u127 127),Z267,Z267⟩,(R u91 Z1591 91),Z2825,(R Z5052 u124 124)⟩,⟨⟨(R u28 (R u12 Z552 12) 28),Z6824,(R u28 (R u12 Z552 12) 28),(R u28 (R u12 Z552 12) 28)⟩,(R u109 Z1899 109),Z3551,(R Z5310 u124 124)⟩,⟨⟨(R u82 Z899 82),Z7244,(R u82 Z899 82),(R u82 Z899 82)⟩,Z2198,Z3880,(R Z5540 u124 124)⟩,⟨(R u71 Z1167 71),(R u57 Z2518 57),(R Z4670 u127 127),(R Z5702 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5742 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1229,Z2670,Z4945⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5868 u115 115) u124 124) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1712,(R (R Z2902 u54 54) u64 64),Z5123⟩,⟨⟨(R u46 Z667 46),Z6879,(R u46 Z667 46),(R u46 Z667 46)⟩,(R u7 Z1990 7),Z3713,(R (R Z5361 u100 100) u124 124)⟩,⟨⟨(R u28 Z975 28),Z7663,(R u28 Z975 28),(R u28 Z975 28)⟩,Z2259,Z4202,(R Z5603 u115 115)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5772 u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u28 (R u12 Z1406 12) 28),Z2686,(R Z4992 u100 100)⟩,⟨⟨(R u71 Z366 71),Z6748,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1790,Z3326,(R Z5178 u115 115)⟩,⟨⟨(R u71 Z740 71),Z6899,(R u71 Z740 71),(R u71 Z740 71)⟩,Z2036,Z3795,(R Z5381 u127 127)⟩,⟨⟨Z1023,Z7845,Z1023,Z1023⟩,(R u62 (R u46 Z2365 46) 62),Z4430,(R Z5641 u124 124)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z5796 u107 107),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R Z2771 u113 113) u125 125),(R Z5026 u107 107)⟩,⟨⟨Z483,Z6786,Z483,Z483⟩,Z1829,Z3500,(R Z5245 u124 124)⟩,⟨⟨Z804,Z7126,Z804,Z804⟩,(R Z2081 u100 100),Z3833,(R Z5409 u115 115)⟩,⟨(R u7 Z1132 7),Z2485,(R (R Z4508 u100 100) u124 124),(R (R Z5673 u100 100) u107 107)⟩⟩,⟨⟨⟨Z298,(R Z5850 u124 124),Z298,Z298⟩,Z1614,Z2836,Z5063⟩,⟨⟨(R u28 (R u12 Z560 12) 28),Z6835,(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,(R u109 Z1911 109),Z3583,(R Z5338 u124 124)⟩,⟨⟨(R u82 Z906 82),Z7273,(R u82 Z906 82),(R u82 Z906 82)⟩,Z2242,Z3884,(R Z5570 u124 124)⟩,⟨(R u71 Z1174 71),(R (R (R Z2585 u18 18) u54 54) u58 58),(R Z4698 u115 115),(R (R Z5706 u100 100) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5747,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1233,Z2674,Z4949⟩,⟨⟨Z334,Z6713,Z334,Z334⟩,Z1729,(R u118 Z2920 118),(R (R Z5133 u100 100) u115 115)⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z6885,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,(R u7 Z1997 7),Z3756,Z5366⟩,⟨⟨(R u28 Z979 28),Z7799,(R u28 Z979 28),(R u28 Z979 28)⟩,(R (R (R Z2289 u100 100) u107 107) u124 124),Z4286,(R Z5608 u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5777 u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u28 (R u12 Z1410 12) 28),(R (R (R Z2713 u100 100) u115 115) u124 124),(R Z5007 u115 115)⟩,⟨⟨(R u71 Z370 71),Z6756,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R (R Z1816 u100 100) u107 107) u115 115),Z3353,(R (R Z5185 u115 115) u124 124)⟩,⟨⟨(R u71 Z748 71),Z6915,(R u71 Z748 71),(R u71 Z748 71)⟩,Z2047,Z3805,Z5397⟩,⟨Z1072,Z2401,(R Z4450 u115 115),(R Z5648 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5809 u107 107) u115 115) u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R Z1574 u27 27),(R u126 (R u118 Z2807 118) 126),(R Z5040 u124 124)⟩,⟨⟨(R Z488 u76 76),Z6806,(R Z488 u76 76),(R Z488 u76 76)⟩,Z1834,Z3519,(R Z5268 u107 107)⟩,⟨⟨Z811,Z7193,Z811,Z811⟩,(R u46 Z2154 46),Z3859,(R Z5413 u124 124)⟩,⟨(R u7 Z1141 7),(R (R Z2501 u110 110) u128 128),(R Z4593 u107 107),(R (R Z5691 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z5854 u115 115),(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R Z1653 u92 92) u94 94),Z2851,Z5081⟩,⟨⟨(R u28 (R u12 Z566 12) 28),Z6859,(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,Z1925,Z3619,Z5345⟩,⟨⟨(R u82 Z912 82),Z7289,(R u82 Z912 82),(R u82 Z912 82)⟩,(R u12 Z2246 12),Z4110,(R (R Z5579 u115 115) u124 124)⟩,⟨Z1193,(R u118 (R u82 Z2605 82) 118),(R (R Z4730 u124 124) u127 127),Z5714⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z5732,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1205,(R Z2634 u59 59),(R Z4935 u124 124)⟩,⟨⟨(R u71 Z321 71),(R Z5859 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u1 Z1663 1),Z2878,Z5102⟩,⟨⟨(R u109 Z632 109),Z6867,(R u109 Z632 109),(R u109 Z632 109)⟩,(R u118 Z1962 118),Z3661,(R Z5350 u124 124)⟩,⟨⟨(R Z938 u27 27),Z7586,(R Z938 u27 27),(R Z938 u27 27)⟩,(R u12 Z2251 12),Z4162,(R Z5592 u100 100)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5754 u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),Z2679,Z4981⟩,⟨⟨(R u7 Z341 7),Z6729,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1760 u100 100),Z3231,(R Z5146 u124 124)⟩,⟨⟨(R u7 Z716 7),Z6892,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u71 Z2016 71),Z3780,(R Z5372 u127 127)⟩,⟨⟨(R u82 Z997 82),Z7817,(R u82 Z997 82),(R u82 Z997 82)⟩,(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),Z4300,(R Z5615 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5782 u115 115) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u28 (R Z1416 u27 27) 28),(R (R Z2718 u100 100) u124 124),Z5015⟩,⟨⟨Z440,Z6762,Z440,Z440⟩,Z1822,Z3386,Z5198⟩,⟨⟨Z773,Z7030,Z773,Z773⟩,Z2058,Z3824,(R Z5402 u127 127)⟩,⟨Z1079,(R u109 Z2429 109),(R Z4474 u100 100),(R Z5657 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5843 u115 115),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u91 Z1584 91),(R u126 (R u118 Z2816 118) 126),(R Z5046 u127 127)⟩,⟨⟨(R u12 Z500 12),Z6816,(R u12 Z500 12),(R u12 Z500 12)⟩,Z1871,Z3547,(R Z5302 u127 127)⟩,⟨⟨(R u82 Z891 82),Z7200,(R u82 Z891 82),(R u82 Z891 82)⟩,(R (R (R Z2187 u105 105) u110 110) u122 122),Z3866,Z5515⟩,⟨(R u71 Z1161 71),(R u57 Z2512 57),(R Z4654 u115 115),(R (R Z5699 u100 100) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5739,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1222,Z2667,Z4941⟩,⟨⟨(R u71 Z327 71),(R Z5863 u115 115),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u65 Z1692 65),Z2897,(R Z5118 u107 107)⟩,⟨⟨Z646,Z6874,Z646,Z646⟩,(R u7 Z1981 7),Z3691,(R (R Z5358 u100 100) u115 115)⟩,⟨⟨(R u91 Z948 91),Z7626,(R u91 Z948 91),(R u91 Z948 91)⟩,Z2256,Z4179,Z5598⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5759 u107 107) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u123 (R u91 Z1387 91) 123),Z2683,(R Z4989 u124 124)⟩,⟨⟨(R u71 Z362 71),Z6740,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1765,(R (R Z3235 u61 61) u64 64),(R Z5155 u124 124)⟩,⟨⟨(R u71 Z733 71),Z6896,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u71 Z2022 71),Z3786,Z5378⟩,⟨⟨(R u82 Z1009 82),Z7831,(R u82 Z1009 82),(R u82 Z1009 82)⟩,(R u62 (R u46 Z2360 46) 62),Z4394,(R Z5638 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5786 u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1487,(R (R Z2741 u54 54) u61 61),(R Z5019 u124 124)⟩,⟨⟨Z472,Z6782,Z472,Z472⟩,Z1826,Z3449,(R Z5233 u124 124)⟩,⟨⟨Z794,Z7051,Z794,Z794⟩,(R Z2077 u100 100),Z3828,(R Z5406 u124 124)⟩,⟨(R u118 (R u82 Z1115 82) 118),(R u46 Z2456 46),(R Z4500 u100 100),(R (R Z5663 u100 100) u107 107)⟩⟩,⟨⟨⟨Z294,Z5847,Z294,Z294⟩,(R Z1603 u127 127),Z2826,(R Z5054 u124 124)⟩,⟨⟨(R u28 (R u12 Z554 12) 28),Z6825,(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,(R u109 Z1902 109),Z3563,(R (R Z5312 u124 124) u127 127)⟩,⟨⟨(R u82 Z901 82),Z7265,(R u82 Z901 82),(R u82 Z901 82)⟩,Z2202,Z3881,Z5545⟩,⟨(R u71 Z1169 71),Z2560,(R Z4674 u115 115),(R (R Z5703 u100 100) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5743 u115 115),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1230,Z2671,Z4946⟩,⟨⟨(R u71 Z331 71),(R Z5869 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1723,(R (R Z2904 u54 54) u64 64),(R Z5125 u124 124)⟩,⟨⟨Z679,Z6880,Z679,Z679⟩,(R u7 Z1993 7),Z3716,(R (R Z5362 u100 100) u127 127)⟩,⟨⟨Z976,Z7672,Z976,Z976⟩,(R u12 Z2260 12),Z4262,Z5604⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z5774 u115 115),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,(R u28 Z1407 28),Z2689,(R Z4998 u100 100)⟩,⟨⟨(R u71 Z367 71),Z6749,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R Z1813 u100 100) u107 107),Z3335,Z5180⟩,⟨⟨(R u71 Z742 71),Z6900,(R u71 Z742 71),(R u71 Z742 71)⟩,Z2041,Z3800,(R Z5384 u107 107)⟩,⟨⟨Z1032,Z7848,Z1032,Z1032⟩,(R u62 (R u46 Z2367 46) 62),(R Z4434 u107 107),(R Z5642 u127 127)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z5800 u107 107) u124 124),(R Z190 u100 100),(R Z190 u100 100)⟩,(R (R Z1499 u89 89) u125 125),(R u126 (R u118 Z2800 118) 126),(R (R Z5027 u107 107) u124 124)⟩,⟨⟨Z485,Z6788,Z485,Z485⟩,Z1830,Z3501,(R Z5246 u127 127)⟩,⟨⟨(R Z805 u76 76),Z7156,(R Z805 u76 76),(R Z805 u76 76)⟩,(R Z2082 u100 100),Z3835,(R (R Z5410 u115 115) u124 124)⟩,⟨(R u7 Z1135 7),Z2487,(R (R Z4510 u100 100) u127 127),(R (R Z5674 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z5851 u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u28 Z1623 28),Z2839,(R Z5071 u124 124)⟩,⟨⟨(R u28 (R u12 Z562 12) 28),Z6837,(R u28 (R u12 Z562 12) 28),(R u28 (R u12 Z562 12) 28)⟩,(R u109 Z1914 109),Z3594,(R Z5339 u127 127)⟩,⟨⟨(R u82 Z908 82),Z7274,(R u82 Z908 82),(R u82 Z908 82)⟩,Z2243,Z4070,(R Z5572 u115 115)⟩,⟨(R u71 Z1175 71),(R (R (R Z2586 u18 18) u54 54) u58 58),(R (R Z4702 u115 115) u124 124),Z5711⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5748 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1234,Z2675,(R Z4950 u124 124)⟩,⟨⟨(R u7 Z335 7),Z6714,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1743,(R Z2929 u128 128),(R Z5134 u100 100)⟩,⟨⟨(R u7 Z707 7),Z6886,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u71 Z2007 71),Z3763,Z5367⟩,⟨⟨Z980,Z7801,Z980,Z980⟩,(R (R (R (R Z2292 u76 76) u100 100) u107 107) u124 124),(R Z4294 u115 115),Z5611⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z5778 u127 127),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,(R u28 (R u12 Z1411 12) 28),(R (R Z2714 u115 115) u124 124),Z5008⟩,⟨⟨Z387,Z6757,Z387,Z387⟩,(R (R Z1817 u107 107) u115 115),Z3359,(R Z5188 u124 124)⟩,⟨⟨(R u71 Z749 71),Z6939,(R u71 Z749 71),(R u71 Z749 71)⟩,Z2049,Z3806,(R Z5398 u115 115)⟩,⟨Z1073,Z2407,Z4454,(R Z5650 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5810 u107 107) u115 115) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R Z1579 u27 27),(R u126 (R u118 Z2809 118) 126),(R Z5042 u115 115)⟩,⟨⟨(R Z489 u76 76),Z6807,(R Z489 u76 76),(R Z489 u76 76)⟩,Z1835,Z3527,(R Z5275 u124 124)⟩,⟨⟨(R u1 Z823 1),Z7194,(R u1 Z823 1),(R u1 Z823 1)⟩,(R Z2160 u58 58),Z3860,(R Z5414 u127 127)⟩,⟨(R u7 Z1145 7),(R (R Z2503 u110 110) u128 128),(R Z4594 u107 107),(R (R Z5693 u100 100) u115 115)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R Z5855 u115 115) u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R Z2872 u115 115) u127 127),Z5082⟩,⟨⟨Z599,Z6861,Z599,Z599⟩,Z1937,Z3620,Z5346⟩,⟨⟨(R u82 Z913 82),Z7292,(R u82 Z913 82),(R u82 Z913 82)⟩,Z2247,(R Z4114 u124 124),(R Z5584 u124 124)⟩,⟨Z1195,Z2619,Z4908,(R Z5715 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14429 ok14429)
