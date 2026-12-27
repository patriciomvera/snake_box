import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1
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
private def s12275 : Store4 := (node (node (node (node (node (lf 286725) (lf 14295916741) (lf 117659824472116) (lf 9371972909123995729972)) (node (lf 53330676293661) (lf 131407277777095) (lf 6715317487938654404632) (lf 8855464099248444571744)) (node (lf 7449468967) (lf 811059) (lf 6862963500321660567580) (lf 127555697704972)) (node (lf 139650796044470) (lf 3309867) (lf 7896026213243641315372) (lf 936857586492899398))) (node (node (lf 42333143932933) (lf 696345) (lf 119859250413626) (lf 1008908577555349562)) (node (lf 10846928735012479320070) (lf 66528037642341) (lf 6862999526919656341528) (lf 675614715862499336)) (node (lf 101167217918116) (lf 16712130791) (lf 7822230220953321111580) (lf 101166075953188)) (node (lf 5436399685) (lf 3424613) (lf 8855355984270085161004) (lf 1071978764487606346))) (node (node (lf 14295670941) (lf 123710025195735) (lf 16643981376) (lf 1144026463994478656)) (node (lf 15637717129) (lf 1630363545429098538) (lf 9150422813661565763608) (lf 855758700152176648)) (node (lf 12416622745) (lf 140203773386943) (lf 8633913981795782049820) (lf 936849888703545382)) (node (lf 663561) (lf 3424633) (lf 7822257255745224917044) (lf 663561))) (node (node (lf 10805780617) (lf 7181475939) (lf 128658162139236) (lf 1080987063388209216)) (node (lf 3288703019) (lf 139654084813034) (lf 9150539907251877609496) (lf 7674737322161552801800)) (node (lf 532525) (lf 3162383) (lf 9371927859933582409756) (lf 1044939574134423594)) (node (lf 6375989323) (lf 98966515908636) (lf 8855355988668131672116) (lf 6375989323)))) (node (node (node (lf 9518817198302440767492) (lf 1108007568553951382) (lf 128654940913716) (lf 837769590544482358)) (node (lf 15033704604) (lf 9076870068535266394310) (lf 8264843990133075312664) (lf 9372026979807314968678)) (node (lf 11215908654132681342992) (lf 2023603) (lf 7895981168451274506268) (lf 101165807435802)) (node (lf 6778626117) (lf 3391797) (lf 9150422824656682041388) (lf 127555697705034))) (node (node (lf 9887797121271134814221) (lf 8120967193) (lf 128655343566906) (lf 7896125300132025040954)) (node (lf 11879637157) (lf 132506789404901) (lf 8264952076524132401176) (lf 6125057697579801018376)) (node (lf 105015777091751) (lf 16577781975) (lf 8486313007608072929308) (lf 891813892295540772)) (node (lf 663623) (lf 3441003) (lf 9150539918246993887276) (lf 663623))) (node (node (lf 14228553884) (lf 139653010940118) (lf 131955086458956) (lf 1053958868151468096)) (node (lf 1044936279761125512) (lf 1949931) (lf 963853888912883736) (lf 7010555456314998652936)) (node (lf 1116994424628740248) (lf 2040049) (lf 954848888547180572) (lf 891803990651093030)) (node (lf 12175256455500821782594) (lf 3219847) (lf 918833285130879028) (lf 12175256455500821782594))) (node (node (lf 50031738740763) (lf 15772475619) (lf 128658296356966) (lf 1144039658134208576)) (node (lf 3288703013) (lf 62129856913489) (lf 9150548914451132366872) (lf 8560226073697495678984)) (node (lf 368669) (lf 3211543) (lf 6862999537914772619308) (lf 1071965570347876394)) (node (lf 7584096337) (lf 102266124582956) (lf 8265096207105371308084) (lf 7584096337)))) (node (node (node (lf 4630814725) (lf 8120885333) (lf 12214337590) (lf 1116992771199598646)) (node (lf 1351717) (lf 9076870067985174806694) (lf 6641602569237720039448) (lf 9372063014101892137072)) (node (lf 3691421747) (lf 135255098540210) (lf 8633850931400998748188) (lf 104465953177626)) (node (lf 125358554316997) (lf 3342667) (lf 1026915279751872556) (lf 8781695118660283990078))) (node (node (lf 3288473613) (lf 14899962066) (lf 14227767360) (lf 9150539925943575281722)) (node (lf 12416589991) (lf 16712016103) (lf 9371756720948718764056) (lf 747672307753074696)) (node (lf 9076653869361651925142) (lf 206716307161192) (lf 9371756723147742019612) (lf 1071947978161602598)) (node (lf 581641) (lf 3441009) (lf 9150638997438796218412) (lf 581641))) (node (node (lf 14362542231) (lf 6510223393) (lf 128657491050586) (lf 1008923970718318656)) (node (lf 58827831894059) (lf 69826572574827) (lf 1080947480969347096) (lf 1044936277747367944)) (node (lf 1556667) (lf 3195139) (lf 1026906483658850332) (lf 8781587019075087368230)) (node (lf 44535388921869) (lf 3408255) (lf 1008905279020466228) (lf 44535388921869))) (node (node (lf 18143888236557) (lf 1603338648727093284) (lf 131957099724906) (lf 1080992560946430016)) (node (lf 1441965) (lf 1657386792662138928) (lf 8486511163792654336024) (lf 1071947978161569804)) (node (lf 69823350956087) (lf 3211553) (lf 8264952087519248678956) (lf 8191210149419573297200)) (node (lf 16107962577) (lf 125355869110316) (lf 9371900851529957670964) (lf 16107962577)))) (node (node (node (lf 581639) (lf 794709) (lf 12482773050) (lf 9372062982216054931510)) (node (lf 15369347237) (lf 7047274597) (lf 8633850929201975492632) (lf 792708304429219848)) (node (lf 12550856883) (lf 8121147447) (lf 6715425576528734748700) (lf 855785095008075808)) (node (lf 6912925767) (lf 3318163) (lf 1116987273641459756) (lf 1071965570347909190))) (node (node (lf 1812127763) (lf 1826911) (lf 15301640256) (lf 963882476215304256)) (node (lf 12416589989) (lf 1117024664621465828) (lf 8264961083723387158552) (lf 747672309900558344)) (node (lf 136901614297269) (lf 1720444884563640414) (lf 7822257242551085383708) (lf 855785095410728998)) (node (lf 5436383241) (lf 3391859) (lf 7822239241346715402292) (lf 5436383241))) (node (node (lf 2214797321) (lf 15101206689) (lf 126458870415456) (lf 1053962166686400576)) (node (lf 10994736881380318609451) (lf 140203907735783) (lf 7896161310237346398232) (lf 7305793433487435923464)) (node (lf 483381) (lf 3178765) (lf 1116978477548437532) (lf 891809487940616234)) (node (lf 13960323268) (lf 98966247473176) (lf 1080962874132135988) (lf 13960323268))) (node (node (lf 2080595991) (lf 61029942616103) (lf 139654083887216) (lf 9150548947436481200212)) (node (lf 3288719399) (lf 16174948529) (lf 9150666008041444212760) (lf 855780690384781324)) (node (lf 12819316918) (lf 3227943) (lf 9150395803058917769260) (lf 999903583229689918)) (node (lf 14430150867) (lf 136350985551916) (lf 8855446060660679245876) (lf 14430150867))))) (node (node (node (node (lf 548869) (lf 14295908548) (lf 119858847760436) (lf 8855473082258443518004)) (node (lf 87046200935750735069642768) (lf 127008828350631) (lf 702645109048705048) (lf 9371981940512506298464)) (node (lf 7449600047) (lf 1666396739890462770) (lf 774704902110019612) (lf 1071965570347876364)) (node (lf 5033746499) (lf 3178801) (lf 9150404810258172526636) (lf 999907981276201030))) (node (node (lf 9887652997286160605188) (lf 8120868889) (lf 123157785346106) (lf 1026922976333267002)) (node (lf 10847144907794593103878) (lf 7584161893) (lf 810731500105793560) (lf 747672307484540936)) (node (lf 1499191) (lf 16712130775) (lf 7896017197248293535772) (lf 855774093314965540)) (node (lf 581701) (lf 3457381) (lf 9150503889449974857772) (lf 581701))) (node (node (lf 12080873624) (lf 140202833862871) (lf 17046683712) (lf 963886874261880896)) (node (lf 12416589961) (lf 1630361895557480490) (lf 9371783742546483036184) (lf 891787497708011528)) (node (lf 16711622837) (lf 2089209) (lf 8855274910680699322396) (lf 999900283486847014)) (node (lf 7047094281) (lf 3449251) (lf 7896044232040197341236) (lf 7047094281))) (node (node (lf 12416458905) (lf 7181492323) (lf 131956697071716) (lf 1117015860944044096)) (node (lf 26941055131661) (lf 139654084813030) (lf 9371900836136794882072) (lf 8191246156226359771144)) (node (lf 532509) (lf 3211535) (lf 9371981903129110954012) (lf 1071961172301299754)) (node (lf 7449731147) (lf 102265050841116) (lf 9371864822732938641460) (lf 7449731147)))) (node (node (node (lf 872488965) (lf 1108003719927611542) (lf 131953475846196) (lf 9150422830154240180278)) (node (lf 15033704600) (lf 8781695141208057757862) (lf 8412417942723020161048) (lf 9372063008604333998182)) (node (lf 11216124826914795126800) (lf 1859795) (lf 8264916049926136627228) (lf 101166210138138)) (node (lf 6778691653) (lf 3350935) (lf 918828887084367916) (lf 1044949475108126800))) (node (node (lf 9961593105864873607174) (lf 991257) (lf 131953878499386) (lf 8855355991966666555450)) (node (lf 12416508069) (lf 136904835916005) (lf 8412526029114077249560) (lf 738665108498317320)) (node (lf 105015642841239) (lf 16577781943) (lf 8633886960198017777692) (lf 936849888569327652)) (node (lf 7047094343) (lf 3457387) (lf 9371900847131911159852) (lf 7047094343))) (node (node (lf 84023517438318590189256710) (lf 139652943790294) (lf 136353669906516) (lf 1080980466318344256)) (node (lf 1044936280432230536) (lf 1925346) (lf 1008889885857677336) (lf 855785093397463048)) (node (lf 34638576050203) (lf 2040033) (lf 963856087936139292) (lf 7674737338654227218470)) (node (lf 12175328513094859710530) (lf 3416479) (lf 954862082686713908) (lf 12175328513094859710530))) (node (node (lf 10404224882845128286226) (lf 1876069) (lf 131956831289446) (lf 1053968763756265536)) (node (lf 26941055082509) (lf 62129856716849) (lf 9371909843336049639448) (lf 855774093314916364)) (node (lf 1564735) (lf 3162395) (lf 810742495222071340) (lf 1071971067906097194)) (node (lf 131956429430988) (lf 11543248940) (lf 8412670159695316156468) (lf 131956429430988)))) (node (node (node (lf 73735) (lf 8120967255) (lf 126456051843126) (lf 8486511180285328752694)) (node (lf 55528894341157) (lf 1908841) (lf 774702703086764056) (lf 738665108095467528)) (node (lf 3691405331) (lf 8523817079) (lf 8855211860285916020764) (lf 127555697704986)) (node (lf 14228750533) (lf 3391829) (lf 1035922479140831276) (lf 7674737355146901635140))) (node (node (lf 5435957261) (lf 1818843) (lf 14362001472) (lf 9150593969139103825978)) (node (lf 11879637129) (lf 16175145189) (lf 6863008534118911098904) (lf 828753600028393480)) (node (lf 9076626847213796245654) (lf 16712016057) (lf 6863008536317934354460) (lf 828759099599880230)) (node (lf 7047012361) (lf 3457393) (lf 9150666019036560490540) (lf 7047012361))) (node (node (lf 117659959230615) (lf 15101321425) (lf 131956025983066) (lf 1026938369496236096)) (node (lf 58827831861283) (lf 69826572574823) (lf 1116976278525181976) (lf 7305766411889671651336)) (node (lf 1532082) (lf 3227907) (lf 1035913683047809052) (lf 8781650069469870669862)) (node (lf 42336231399437) (lf 3441023) (lf 1026919677798383668) (lf 42336231399437))) (node (node (lf 1310877) (lf 127558718603460) (lf 136355146301546) (lf 1117021358502264896)) (node (lf 1417380) (lf 1657386792259289136) (lf 8634085116382599184408) (lf 12348375052)) (node (lf 69823216705591) (lf 3277089) (lf 8412526040109193527340) (lf 8781541988576371720240)) (node (lf 1728595) (lf 126455380754476) (lf 8412679166894570913844) (lf 1728595)))) (node (node (node (lf 1122313) (lf 8120967253) (lf 112162668904506) (lf 918836583665762362)) (node (lf 15369412773) (lf 66528037642343) (lf 9150359763266782461976) (lf 855758700151930888)) (node (lf 169328347856932) (lf 8523800679) (lf 6862999529118679597084) (lf 891813892027105312)) (node (lf 1753287) (lf 3514795) (lf 1144008871808335916) (lf 8560226107782356140102))) (node (node (lf 12147990681) (lf 69825498701915) (lf 15435874368) (lf 1008918473160097856)) (node (lf 11879620745) (lf 1925227) (lf 9371765728147973521432) (lf 8781397851398063046664)) (node (lf 12416639129) (lf 1720444884563640382) (lf 7896044218846057807900) (lf 882806693175001126)) (node (lf 565257) (lf 3252619) (lf 9371765743541136310324) (lf 565257))) (node (node (lf 10805780631) (lf 123709957996704) (lf 128657893703776) (lf 1026943867054456896)) (node (lf 10994736881380318601250) (lf 140203773485287) (lf 8265096191712208519192) (lf 7674728314962298044424)) (node (lf 483373) (lf 3195149) (lf 1144000075715313692) (lf 108863999754282)) (node (lf 6376005711) (lf 102264782405656) (lf 1116991671687970868) (lf 6376005711))) (node (node (lf 6375596059) (lf 57731273252903) (lf 139654620758136) (lf 9371909876321398472788)) (node (lf 7449485359) (lf 974947) (lf 9372062965723380514840) (lf 104465953177612)) (node (lf 139650796044470) (lf 3162411) (lf 9371756731943835041836) (lf 1044939579503476798)) (node (lf 14698586323) (lf 139649520484396) (lf 9150593965840568942644) (lf 14698586323))))) (node (node (node (node (lf 548871) (lf 6376054807) (lf 123157382692916) (lf 9371981916323250487348)) (node (lf 123705863938201) (lf 131407143297191) (lf 7822122132363240767512) (lf 9150639029324633423974)) (node (lf 1450033) (lf 2023651) (lf 7527046286976412385308) (lf 828753600967917590)) (node (lf 1613893) (lf 3211569) (lf 837764092986343468) (lf 1044943977549987910))) (node (node (lf 9887797112474236461060) (lf 991329) (lf 125356808634426) (lf 1053944574500143162)) (node (lf 15503646887) (lf 8121032805) (lf 7822230218754297856024) (lf 855758700152045576)) (node (lf 34638307581975) (lf 16712130743) (lf 8264952078723155656732) (lf 891802890870800420)) (node (lf 7047012421) (lf 3457383) (lf 8265096202707324796972) (lf 7047012421))) (node (node (lf 14228357272) (lf 140202699612375) (lf 125358016593996) (lf 1008922871206674496)) (node (lf 15637815433) (lf 15973834978) (lf 918817891968090136) (lf 936823494652805128)) (node (lf 136901614280857) (lf 2089201) (lf 9150422815860589019164) (lf 1044936279760633894)) (node (lf 860169) (lf 3473785) (lf 8264979113515059462196) (lf 860169))) (node (node (lf 828750302635278472) (lf 15504023779) (lf 136354743648356) (lf 1144037459110920256)) (node (lf 3020251173) (lf 139654017663206) (lf 8265105198911463276568) (lf 8560181037701221892104)) (node (lf 434221) (lf 3260687) (lf 9372026939125384740892) (lf 108856617779242)) (node (lf 1712209) (lf 10469507100) (lf 7896161325630509187124) (lf 1712209)))) (node (node (node (lf 2483134469) (lf 9076798001593970114710) (lf 136351522422836) (lf 954863182198341686)) (node (lf 2617548835) (lf 9076843046387410583718) (lf 8633778871607937433624) (lf 9150666053121420951658)) (node (lf 16174686381) (lf 1859763) (lf 8412490002516081475612) (lf 891803990382395418)) (node (lf 55531042086981) (lf 3162443) (lf 954857684640202796) (lf 1071971072872398928))) (node (node (lf 1140957193) (lf 52232909840411) (lf 136351925076026) (lf 7896161328929044070458)) (node (lf 11208532105) (lf 15638257893) (lf 8633886957998994522136) (lf 6493992579054663139336)) (node (lf 7010591510958326464662) (lf 16577650871) (lf 8855247889082935050268) (lf 101166210170918)) (node (lf 5436399625) (lf 3285391) (lf 9150593961442522431532) (lf 5436399625))) (node (node (lf 118209782161559) (lf 1843297) (lf 125358956118106) (lf 1117009263874179136)) (node (lf 1044936280432214152) (lf 1957999) (lf 1026904284635594776) (lf 891813890416492552)) (node (lf 12752216242) (lf 1974497) (lf 981870486714056732) (lf 8781541983078813581350)) (node (lf 12175328519692063703115) (lf 3359103) (lf 963869282075672628) (lf 12175328519692063703115))) (node (node (lf 10404368998033204142098) (lf 1603338648727339076) (lf 136354877866086) (lf 1080990361923141696)) (node (lf 11812577444) (lf 62129454063665) (lf 8265123213309972791320) (lf 101166210138124)) (node (lf 35738356244535) (lf 3195163) (lf 7527082324569524437036) (lf 891813893100847152)) (node (lf 16107839692) (lf 119858310889516) (lf 8855392017465150701620) (lf 16107839692)))) (node (node (node (lf 188423) (lf 991319) (lf 136351656640566) (lf 8855446061760190873654)) (node (lf 10773132750418740527108) (lf 62129454243941) (lf 7822194189957278826520) (lf 747672307484426248)) (node (lf 12282405043) (lf 8121147495) (lf 9150359765465805717532) (lf 1071965570347876378)) (node (lf 15302492357) (lf 3473755) (lf 1053936877918748716) (lf 8560181070686570725444))) (node (node (lf 2214731785) (lf 1794258) (lf 14630469696) (lf 9372062984415078187066)) (node (lf 12416508041) (lf 16712016101) (lf 819738699360550936) (lf 7010510420318724866056)) (node (lf 9076653869361651826838) (lf 136905708339384) (lf 819740898383806492) (lf 7305703377987562766374)) (node (lf 663621) (lf 3482023) (lf 9372062976718496792620) (lf 663621))) (node (node (lf 1253401) (lf 123710025113761) (lf 136354072559706) (lf 1053959967663112256)) (node (lf 10994520702001000833058) (lf 69826438324327) (lf 1143997876692058136) (lf 855758700957646856)) (node (lf 12752216242) (lf 3482023) (lf 1053928081825726492) (lf 101166881308714)) (node (lf 1704141) (lf 3506559) (lf 1035926877187342388) (lf 1704141))) (node (node (lf 2214846487) (lf 127558718603428) (lf 139653681234026) (lf 1144042956669141056)) (node (lf 11812577444) (lf 132507191877809) (lf 8855446045267516456984) (lf 104457765732364)) (node (lf 69823216672815) (lf 3195173) (lf 8633886968994110799916) (lf 8781650074967428808752)) (node (lf 6107603027) (lf 128654404042796) (lf 9371927873127721943092) (lf 6107603027)))) (node (node (node (lf 9739988966106397196292) (lf 6510256153) (lf 116560715481146) (lf 954865381221597242)) (node (lf 125906229502117) (lf 7584161895) (lf 9371720692151699734552) (lf 891787497707765768)) (node (lf 12416622771) (lf 8523800631) (lf 810733699129049116) (lf 8191210140623480274976)) (node (lf 1884359) (lf 3375461) (lf 8412634126500250615852) (lf 8781587036667273412678))) (node (node (lf 14295474329) (lf 69825498701911) (lf 15704342592) (lf 1053954470104891456)) (node (lf 15637815461) (lf 61030076604459) (lf 837753097870065688) (lf 792708304429465608)) (node (lf 16711622839) (lf 1720444884563509310) (lf 8264979100320919928860) (lf 891813892429758502)) (node (lf 7046995977) (lf 3375481) (lf 837768491032854580) (lf 7046995977))) (node (node (lf 10268893321) (lf 1859683) (lf 131956428636256) (lf 1035951066443415616)) (node (lf 1417261) (lf 1144046262788374758) (lf 8634031073187070640152) (lf 8560172030501967134728)) (node (lf 483357) (lf 3244301) (lf 8633995046589074866204) (lf 127555697705002)) (node (lf 7449747535) (lf 119856968712216) (lf 1144013269854847028) (lf 7449747535))) (node (node (lf 6375858207) (lf 61029808136231) (lf 6346382606463792283672) (lf 9150593983432754987092)) (node (lf 3154468903) (lf 974931) (lf 6641602571436743295004) (lf 108863999754252)) (node (lf 17047216314) (lf 3195179) (lf 819749694476828716) (lf 1071961177267748926)) (node (lf 14698602707) (lf 102266661453876) (lf 9371954894725486215220) (lf 14698602707))))) (node (node (node (node (lf 548899) (lf 999917328870719638) (lf 125356405981236) (lf 9372026952319524274228)) (node (lf 10805805208) (lf 135805189808295) (lf 7895909108658213191704) (lf 9150666050922397696102)) (node (lf 62126769446957) (lf 2023635) (lf 7822194192156302082076) (lf 855785094336987158)) (node (lf 55530505150531) (lf 3244337) (lf 7822257251347178405932) (lf 1071965575314260038))) (node (node (lf 9887797121270329483268) (lf 794649) (lf 126456320278586) (lf 1116994970222854202)) (node (lf 15436529831) (lf 8121098345) (lf 7896017195049270280216) (lf 891787497707880456)) (node (lf 101717107957911) (lf 17114783975) (lf 8412526031313100505116) (lf 7010555471708161441828)) (node (lf 4765294601) (lf 3391851) (lf 8855392013067104190508) (lf 4765294601))) (node (node (lf 14228553880) (lf 139653010940122) (lf 126457528238156) (lf 1026937269984591936)) (node (lf 1044931881714614408) (lf 15973834978) (lf 954846689523925016) (lf 1071931485487185928)) (node (lf 16711622809) (lf 2089185) (lf 918820090991345692) (lf 1071957877524906022)) (node (lf 58829979623499) (lf 3187075) (lf 8412553066105004310580) (lf 58829979623499))) (node (node (lf 50031738724379) (lf 15772459235) (lf 139653278580836) (lf 1053967664244621376)) (node (lf 24741897609229) (lf 1974385) (lf 8412679151501408124952) (lf 8781541966586139164680)) (node (lf 434205) (lf 3326223) (lf 6715425585324827770924) (lf 936857579513495594)) (node (lf 7583965261) (lf 100067101294636) (lf 8043735278220454035508) (lf 7583965261)))) (node (node (node (lf 4630618117) (lf 712789) (lf 102266795671606) (lf 1008906378532094006)) (node (lf 2885984291) (lf 9076870068535266164902) (lf 9150287705672744402968) (lf 9372063010803357253738)) (node (lf 16107577516) (lf 1728691) (lf 8486276978811053899804) (lf 1071947978161569818)) (node (lf 125908377247941) (lf 3293515) (lf 1008900880973955116) (lf 1044939574134521918))) (node (node (lf 2214731789) (lf 1558297154224275530) (lf 139650460008506) (lf 8265096210403906191418)) (node (lf 15637733541) (lf 16175145191) (lf 8855247886883911794712) (lf 7305649318299359805448)) (node (lf 9076653869361651925158) (lf 2039929) (lf 9150395794262824747036) (lf 891803990382428198)) (node (lf 860231) (lf 3408241) (lf 9371954890327439704108) (lf 860231))) (node (node (lf 12215058583) (lf 6510338081) (lf 126458467762266) (lf 1144030862041055296)) (node (lf 58827831877675) (lf 62129856929895) (lf 1053925882802470936) (lf 936849886690279432)) (node (lf 12752216242) (lf 139654621692128) (lf 1008892084880932892) (lf 1071947978161864742)) (node (lf 1679437) (lf 3383707) (lf 981883680853590068) (lf 1679437))) (node (node (lf 1286173) (lf 1603338648727339044) (lf 139653412798566) (lf 1144040757645852736)) (node (lf 11812577444) (lf 1657386792662138960) (lf 8412724187497681911832) (lf 891803990382395404)) (node (lf 69823350956091) (lf 3277083) (lf 7822230229749414133804) (lf 936849889374634032)) (node (lf 131956429430988) (lf 123156845821996) (lf 9150539922645040398388) (lf 131956429430988)))) (node (node (node (lf 319495) (lf 712729) (lf 139650191573046) (lf 8855473083357955145782)) (node (lf 12148121765) (lf 66527500755045) (lf 8264916047727113371672) (lf 74769609359368)) (node (lf 12550840499) (lf 8121147479) (lf 9371720694350722990108) (lf 828753601639006240)) (node (lf 15302557893) (lf 3490139) (lf 1080958476085624876) (lf 8560226106682844512324))) (node (node (lf 5436219409) (lf 14899962066) (lf 123151745286151) (lf 954875276826345536)) (node (lf 15637733513) (lf 16712081641) (lf 7822239225953552613400) (lf 7305658325498614562824)) (node (lf 12416639157) (lf 2089087) (lf 837755296893321244) (lf 8781442903887011250214)) (node (lf 7047094341) (lf 3359091) (lf 819754092523339828) (lf 7047094341))) (node (node (lf 1677910025) (lf 15101321377) (lf 125359358771296) (lf 1144031961552699456)) (node (lf 10994736874783114616866) (lf 132507192090855) (lf 7896125281440327368728) (lf 8781505937789120135176)) (node (lf 532539) (lf 3227913) (lf 1080949679992602652) (lf 855780690384781354)) (node (lf 1679556) (lf 16643981319) (lf 1053941275965259828) (lf 1679556))) (node (node (lf 6375612447) (lf 61029942616135) (lf 136355548954736) (lf 1144050653250650176)) (node (lf 3288719403) (lf 16175145169) (lf 9150593950447406153752) (lf 108856349114380)) (node (lf 140200551866551) (lf 3211559) (lf 8855247897879028072492) (lf 891817192172601406)) (node (lf 6107586579) (lf 131952938975276) (lf 8412724202890844700724) (lf 6107586579)))) (node (node (node (lf 1245321) (lf 991317) (lf 117660227125306) (lf 963872580610555962)) (node (lf 125356406571173) (lf 8121032807) (lf 6715425574329711493144) (lf 7010438362724686807048)) (node (lf 12416622757) (lf 7986798679) (lf 7527082315773431414812) (lf 828753601907441700)) (node (lf 15436792007) (lf 3391845) (lf 8486421102795223040044) (lf 8781650087062056714310))) (node (node (lf 14295670937) (lf 69825364451415) (lf 16107044928) (lf 1080976068271767616)) (node (lf 12416491657) (lf 1630363545429098570) (lf 8264979098121896673304) (lf 101164196904968)) (node (lf 136901614297241) (lf 17114718399) (lf 8412553052910864777244) (lf 101166210433062)) (node (lf 860241) (lf 3408249) (lf 7527109350565335220276) (lf 860241))) (node (node (lf 12416393367) (lf 6913040483) (lf 126459138850916) (lf 1053965465221333056)) (node (lf 26941055131685) (lf 131957436268774) (lf 8855392002071987912728) (lf 891787497976676360)) (node (lf 532533) (lf 3260685) (lf 9371864809538799108124) (lf 891817184522125354)) (node (lf 5302214727) (lf 136349643374616) (lf 7822338320538517733428) (lf 5302214727))) (node (node (lf 1318945) (lf 108203214782563847118798918) (lf 6641530511643681980440) (lf 9371954912317672259668)) (node (lf 7449468971) (lf 811091) (lf 6715389547731715719196) (lf 114361557975052)) (node (lf 17047216310) (lf 3244331) (lf 7822239236948668891180) (lf 1044942878038360132)) (node (lf 186922681647172) (lf 954862082686615559) (lf 8855464075059188760628) (lf 186922681647172))))))
set_option maxRecDepth 524288 in
private def p12275 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x14c60b485309007080c0c28384867b0e5419e47f186120a322b7c17f02990e161c282fc8a3b05842b744fd89fa057c0b3851c89fb1fc427e480182be162a157c2af05111ffe0af87fe8ae315c42e84795814a1e523ffc1650b3115e60b085788ae305842b845dd8bba057c0b2859a8bbb15ec0b085dc8ccb057c33247fd82c217223e1c25f062a1f0a3fdc30d02a51fe608c832b02651fb6132832b0fd91fde0af85268fe7057c3f945d782ca16422bac57502c2175a2b9c1610ae50f4615283d08a3b059428144fd89fa058428e47f182c61fc23fac15f02ca16323cac32b0f291fce0b285948fe305a42b547ef821a03ba3f6c0a505191fae08687108a4b057c29247e982ce17423f3c15f0aa50aa613282a904e9147e28f81630b911f760c7820284ff09fc0ac87dc8cbf086c32f47e582be191a19dc31d02e20cea2fbc21b0bed14a629481630ba914be297816702be1562297c52f02c6176a3f1c7e10a591f5e0c281fe838b07143eb46f9855609943f1431b86360b4c19c452b8df214aa3f1c32105111f860b3815f0aad07160b3815f0ab500760e2801c8fbf059c29a4779847e1de23eec15f0c3909fe2e081570b9506660cc827e8fb71e941e647d9855a09d2296c52d02c617623ebc53102c617721e6c2d307991f560b3815f0a9d0ea61d4826e8dd7026413a45378a6e1baa3e9c5d30fa3058c29345218a42059c0af85488a4314840b185ca8f9f0a8c1e8452b8a56058c2eb47cd8c060b54303453782be059c0ac85368df3057c0b385548b770c4c18c85ba8dd71bac28dc16302ae146a375c51d02ba16f2011c02f00450ee637c86ea806b00d41dc414f861a053a13ec1e504f906960d981a4845f0b4411747b5852a1ed21ccc02d07311e5608c812e8a730c34146448f82b2055c25144858a72055c0ae85488757121410f848e84fb06b40dc41c5838a0eaa00ec1c5003a1ba20e2c1b1038906060a9818083870a040ce40a384fa028a0dec34d03d906e60e181b9037a1e6a0e1c79303861e520d2c1ab0349028604680a08f970b4c0b883cc8f930b4c3c343d5865a0f521d2c3a50f891f1e0758382838b07040e2879a834b069436d428f84ca09d2145c28f060a0a2a3dec313067109061468241051d1eae1a481f08203099414640a38202028a02dc05b00a11c9e0fc832d06210c06180811a87a3062c17ec26104d90bee0c482a504d908be11d822f05fe0bf415f83d1067108be11d82fb047608ba1d8c2cf04c60afa1cdc39b0761027604e80f28e3b0c1416546f381d61bca0f3c1e705dd065e133819703ad1c4604c80ec8df3039c06f86f88dd71bac07187268e13098413741fb83f608d2122c173088507f60fe8245046d127e04b80f287cb07c40ea4081893e02040ae815707c91bee0ab8440810302041f1849f872201ca040c081093e059c1fe449f8282013a040c06f0832103c0bc849f085a0d2c1a18089084610bc1c5808102e21c7411986738476108224fc419081e05e41c8849f0df605b433946fb8df601c438c467382e210bc1a382250845127e3848711010205b40b88423068e10ba1eac04d03f21ef21e6c31b06750e961e683bc872f058433943858f560cc21b0c5a902c21932142c3550789042e0af849e81b70a14053406b8696022a034c079007201aa003c00d021500160f182bd01fe00cc0e8802506b20dec1c681cb039a0014003836100d2036a085c1d101d6009c1c2810a872b05ac0a642fb872e0f541ca83a505a20afc17d83388f7f033c16887628f6f04640a645398a72058c30e47b584be09ba3d1c0970241144e168833a87530e6c1d443cf822e054a098c32d02610f2e196804d04110f2604d812085870984161436183c60d821b8c26905890bd617a82de848309a4170402380460dc4041423183fa090411843c783f2080a1e1c1150241017e02f8042802700b40058012877705f40bf83b78232054a1dac2e305c20eb613482ca86e30d6c1b8426784ce0b2a09ac051065a04ba096c12d061204d21d5c2930f6d00760e087b48027004c00e40a1802e0282025c01500950e863d1851287370f0c1d04009877600221b0c3c706c10e361e3838c872f0e6c1cb43a5876a0eaa1d1c3b507490dd61da83a286070f3c1814373875a0dca1a9c3c906e90c0e1db830280130d4c00443b980b2020a1c8c05b009d0e2e123824906d707f411a436587160e42084c3c706d5028e00b80a280570d940154095812a057c08443998016009a1b3c36700550d861b0802a87030f2c1dc830286a3002401587bf06a10d8e1cc838086bb0d8c015435786ae0d723e2c31306610f061e183c087270f2c1c947c3852e1eb21e6c3cf079a0cf21bdc3c706f50de61dd837886af0eec1ab435b87920d6a1c1c38302151f063d2839c86fb0f241be438586b60f241c2436f875a0dba1b6c3c906d91efe1e4836287a30f441d3c3cb074d0ece084838380560e0c1e3836086ab0d541d947bd833a082a3d3c3130f4d1eee0268132867b0c4c19e438987960e223dcc31d06791ede3da86e9035e1b823dac1bf03521b923d9c061003d1ec608b81208f5f0c8419a42078412081c194819c8f5b0cc413787ab877e0e7e1e5839e8f530c3c183813b014a04ca3d3c33106760ef43d2c3cf07991e8e0b181690b2d144e2ab81610a25194610a82250ca1) (ReplayFast.packedGroup 6 0x1032144c1710d9504be052828d061a04ba0e5c3f708e2033c21541298d2e1aac07586bc81630a4c16d81cb0d9a0d94058832705120d041b140b186ca04a411a86a70d86092c19480b1085a05f41aec14b0da502c60a9830d022e0a3405580b10d5e03b40494129860e0c2c1878289051a0d741a0812886bb1a9c36186d302aa0d72094c12903010d961b286a686c71a9c36186d302a20d760a5842c85131b0c36f86e705120af4134847283971a9c36186df06860d2c1a483ad076a0e2c37381cb04660d7216dc2db06c60a6423243658466072c22a43638d4e1b0c36f834306960d241da838b04661b9c16481cb06bb0af422843578dce09e435b42db88da117c151834908d50ab613386c30dbe1b9c15e84730df211a2148c18d05f906661ab839882270a4415c40d5855a13dc08984ef068a13d415080d506ba04dc25c831906620efc1c984cb05b6058c24481fd0082066426d42db86ba132c0b184890082139426d42ad899603540a182ac8053041401440d581aa0d0c27b40d581aa13cc0bbc2db06e1035606a84bf02ae132a06ac0d5063205dc25c40d586c60354254436382be132a06ac11309de09841a284f5054203543d8417782ee1e521aec4cb055b057c254411384ca0ab4375811286b7059424b419989de13b40c5857e81fb0a740cc40018e961d3439a80010ddd03de07f80fd01ee1cda1a9c1f90af10b5e11d87bc812b0ddc1bc8353070e0252160c137078507fe16b837083c71ddc13d873883b7062413641d183a21d2413b874e83a309ec13c8798812711941fc80930819012e01c804a839b00e403641cb8dc608b436f41c984ca1f62077c0ef100215b2077c29301de168c0ba859d06920a8c2d041758286026c27c40ef81de0a7c2cf40ef81de026c15482a70b4103be152859c81af035c24b821b092903662d482c10b59035e114849a80fb0bbc1cd826c806f01f40ba803681ab02443d64067879a1f043da4037806e076c1d9402984c20dd4077826e804f057c2f74005872607fa001c18303be006403c836706ba0d941be835b03920354033802880030af407d81e303a2001407180030002072c06b8363071d00160e880e3057a03ec01b81e3000a009c1ac837b071a036403381cc849f0d2c3d54035849e01dc01a41a7834e1e5a142c285066103be04880ee8b07053c163451b82be146a2bbc23b0f710ace1598577013613e40a0834d100d0f2e1c58232826301341e5830f02611606206815f088115de1a688090aed15fe0fa81fe896705bc2594579865a01341054577869a0e5e2f7815f072d138627086768ad3046424c456782ae15a21c1c21f070513ee3aa86f30e410ee61dc87570dea03ac3914133844a087c317405180a204ca270c63502da186209ac13502590cf619e84e089f309d4186812089d316b410c85a889c3189c0b9861089871fd440782270cf9127610f867e89330cb43dd43a9809a04b21cbc3950c9a08643314395843e204212dc08504b50d860b684c2867b05c40b7860a8607087c2f8421786621f142fd420f813203ca070c3b701c107ce1ca851281cb085c110820e81c30dfc1a68361067a038402080e5072e07cc115849883e70c4c152826109c20cc41c283bd030a080c0f981f9060608540888580872f08ac01e849c81cb0d84070804101ca059411583a881cb0394189803d054a0e5c26ec1f91005039619e85dc81c30d8419e80e101ca15d410f84dc89c315ac2bb856702e20a8440944dd8b5613842d3858d0afe0a8426e40e581c20d84072857489bb05c43d340e5867a177407281651015038601d80e106c2136610f822b092903861b0833d00760384256c21f04561372070c21f0456138c07084de894f087c11584d8872f08541158165094d0e0e10a864286c315e4020833d07060d841cb85b10b3216d42d984ad0b050e5e1c18397067a01041c18361007613a4070822109f113a611084fa89c316ac16885a6842f19e410b84e0841f083c2744817809e082a17dc26105f515e61c18578857f098415f47ff803e032a2fcc34d06fd165e3ff8596895b0b443e787c106750666167819887070d2c1bf433d868e0dfa070c2d105460382176c2ed070508fe11f833c8937088c2d24499807a1262072c2d101c90cf61de87a506790ea601e84ac811f0cb404742c1843a126a072c2a101c303841d7839f074e1c2407282c0870300dc17580fb070507de0af85f88227132c0b0849681d307dc089838081c3098417880e101d20ea41604815828e0cd23ffc15f1015165e2cb85d88ffb057c30047f382d605423bac2d1020e1dd2160c2610581175e0af859782ca165a2b9c5d702be15ca2ebc5d70ba515d63f985748ae3057c3fe451d848e0822272c20f044213921bfc80906fe0f3c2b882190a390dfe0b2815f07d50ce6168833a827b04f419a431d85a20c7419c408f82761eea004c08f00120dfc06a47f58442203a2bcc7ff0af1172e3fa851d8a3a172a33fc2250cfd204e16887a69023089432245fb862a18122f7c8110bf608642f74811844a087c2f4480f89ee086427047fd8ffa15b2406c2e10511202e2bb81610bb11e8611d82d5038e1e82404c03d100f022c039422f838e08ba0c7c18f03ad2016155833485370b4c14d82ee8bb7066c14642b185621eba0a6c11902ee05322bcc5790bb5)) (q (ReplayFast.packedGroup 6 0x2c4149817506920d0c1a582e307160b24119832a8003001c1e7800100360a4c05881430642000c1a180a502fe0d2c1a48081075a0e2c06682e1101a08cc04b80a906160834019842908ea10f41fa810708e100ce0198419083e10bc211842b07d208f43ba403382fe00cc05980cf02ae0faa019c033048a1042019c03302da105a059c1b30ebd02c60038093879e0d9a03dc10d01e101b61da82c8800f000400385808073201c021403382de05c42074007852600cc1a18147000e05f401c806d064a0d24097843f053a10ea036c443000e10640be8411066a05cc1918235049610cc3bc843480730a4c0198343028e001c0be803902be0ff40b78335064608d412584010ef2100a01cc033068600e4003c00700d705fc0a84007800e1eda01cc14705260d0c0be8039064a0d240978479053a11ba01cc42f082e05b40d987768067010c015c06b00e5008614981b303710066192813c800f0d0c1db817c80070d0c19083490481000601c802b0006024c133802106920d2c1a1838b04660edc1f2813504ce1c4411983e5003207bc0be800105be01b4061807b04ee040c36187670eb21bdc3b280ad05d200cc003872480f71da40d5876a80db099c14e81ca80330fd41fb83fb07de0fb411780ee800308cc16f83e503de04d40e8806d01ee000405880b3003209ec0ef870f0de21d4c3a8803101c601ec17640b38e9a1c54381879f0f3a005c01880e300f60784176400180da074413c827700021c32036c06d04f209dc3974021812600e4388802b04ce11cc23683f9004202d421680cf016602fc1a282e4816b0edc0014021812600e438883f904ce11cc00183b7085a033c05a802101561afa05ac0b506f1030e36080ad077102fe2168441068a11ec0be82d502de1d8a059c02b08da024c133847305be11dc167806d8ed209ec39840398056024c1338293017e11cc236806d021a0fe40688275061a054c21680cf01a602cc061803881a71b0c13b86c705ea06ac36240d18126000c05f802b00da04341fc846d04ce11cc05480bb024a033c216814d05ca11ec0e882d506ca09ec37340bf869201b6107810e80731cb413d875a8057000c04982930fd9000e04982670526000c01c802b017602cc15480be80570994375810f00da0aa4054802a817f0404145832705c101b608782a9068a02e4123841508820a2423d40398006024c13380a700da02fc069817901be034405c80ed0072049409480e707ce0fa415183ea82531abc13d86a8824b1b0c13d86b081db05e42138413087611a41f980cf02da1b0206fc0d302f2024c001806d04ce0b940a781250559034e04980bf0006043c03680d3069203b2069c0930526000c0bf80d101721fec13a40d18126000c03680a7068611b4359827b0d9902fe107809280db083c05d80c30526043c13a830d02a60d240bc80a7082a1104216846d02da078a001c00302f20f3c0bf83430b0100e634e827b0d2900ae0808155064e0602010c12900421a4c06f86988043038c07386ac8007024c13380bf05320f5c20a847308820544040842d046e05b435286c10d361b54364869f01a2033c069803103be060c03c8039000600ac1a881c706de008403640ed8882105423680a701da0a8e11b816d04f61ad214cc093017e0a6415180a70876054420c823704f60d8c35a42a38686091a14cc343012602fc1338247029e0d2414c414f8126099c17280a7029e0d5a14cc2e508d611bc209846905a205c436b424784ce1be41a482e0824b024c1338125029e11a211bc6c306ba1a9a0a7c27b057502fe05f814f02ae08da083c16f020e1efc3b8845b0476114211bc14f02a2099c214834b06860d24078838b084610bc170842b07d208cc3398774829f054420c8711025b056c1f540bf84ce11cc20a84410e220fe405f80a7015a0aa423b8151020e10b40b680cf0ead02fe2208415052602fc0a7846c81631cdc13d8772812702c4049812c817f110405f816d01db054421640bf83c602fc076412d825a1194149829908da0a8c23b823702fe0c9c16c82af061a054c0bc4237882a0d14220847b02e2053c05980ad01db03b41dc83f8829f053c1bd4155861214e20a7c155029e1fc2096c349068604b211ac307046904b60968307046e08d41234237825a0c1c11b871d06420d2c195c3e505ba0caa096c293066a051c00f409386ee024c1a4832505260d2c1da838b059208cc09683e5065704d41958445052a1122195c32b08f2117423887a108a50cae14a846708ae1184117844c826b11ac22c846908de113c117844681270ddc1498465012611dc14a846d065604b605282408127119404981ff053211b2049c0b106ee11ec239844107761edc216816f012604dc08a87a307f2033c09680a508da0b9416a8762825b0454096805d0269024e3db842d0126027c05d80f0812703cc1fc8093019e1c8a1bdc15708590de605684fa86ef05341a1836686eb05341b3c6fb08590d8e358814b0d450aee05386b10d460aec17282cb061a060435a8155029610642078171085d0aee05386b906ca1aec13b82c908d1049604080a705760b94092836306ca09ec209846f02e6109a1b2c6b1057a1aea1b1c6c1057a1b5a092c0a70daa1a8435c81d1024a104a1a0c195040502c60d780b0848f0d2c12340cd819a03cc08742db82be) (q (ReplayFast.packedGroup 6 0xa240b1848c818708ac06180d3043e12da069c0c3045612d406981630901034e11580c3096a010408540c3818609e411580c3020a0a54020816102be1242061c32f01a608ac06181e302c60eaa0f1c2770187030c04e822b01a60c64000829d06620efc1cf82cf078e061417e81e2859f0a7411580d302c60b3a14ec22b0632000414e42db842a135a167c215090d030e11580d30186058c0af847e83670f1c0c282fd03650af60b18524845f1fa42a740d381a608ac167831900020cc41de87a5057a01041a6821f068e138c11784de81a70af402080d2859f0af40208276857b0af411582ce85b3129410d84a8859f0c640008331077a1e9419782cf02be0b6425582b3068e12bc11784b085b3000416ac261055a1eb2167c15f058f089425442c182be17a215ec277020b08ac18c8001020a0d342688331078a0d5414e818f068e131426a82bb85a2079a14ec4cd070a06141e38238820b089426540f5820a03d2137c29d04dd0a6614c87df0b6d0abe0ef84fc839307242ec42ad812203ca154c15f0b710a9e0b181610a0d0a8e251816509250a7e0b181570a650a760b1816109fd0a660af81630a310a560b1816108f90a2e0b3854a851301040a742878b9a175407e85d8819b033427e409581f2025213dc27b09d103f618f80fc84f7087c11285a483bf09ec14183cf03bd0a0e01d817f04fb00fc123427b893e0694020827989b2058413bc21f0456131a0d2c49f079e02c205ac1a502c202d213ac48302d2124a137c53502d215f2092c1250a9d09b6304815d0a69098e2a7815d0c4108e6115823884bf16340b4854884b7096c2a381690b15096e0b081630a09092e125859502d21552125c16102c61442122c2450c4a05742aa4247843e1212122c16302ae1502120c1630ab9064e1888201032508f610f822b09c508e610a84c883ef085410f867a81ab089411580d483c307dc330415582aa055c0f042378f9a102211ac52902ce1f9a119c3070616203202bc70700ae1b2a0d3c5f302be194a0d1c1a3034d06de0db823283b3076428781610aa507660b181d8819b0dfc035c06b019a159c2b541b782c606da119c55b02d2166a0dbc1610a2d06962c6815b0c39008601081a50db206dc370422f82e2144a0f2c23903ca096a0e8c32f03a10836103821f02be17aa103c21f0c8d081601e84fc83a30acc27e41ab83de07420d0c1ab034107be0b181610a19078e0b1848a83c305742a841df807602c20ecc1690b2502c6058816302d205742c241d18aa205a42c841cb854214b415087e08393059c2ab41b9834615420d9c15f0fa506b63f285ea8357057c0ab85c68343068431141a78fee15420d1c16302ce174a0d0c1590ba5060e0c6838480530b440144105820a07620c0c09102e9038e07182fc82ff045c0a087a282f30cfc163410185fe0402014c35500520bc20bac1410f6103f613180fc8227097c14a826c8007000c37481a70f3502be0578112800709f400186e4828b0c8c0a2416d8f221e3c15e8760827b147c0af816c809708140254139827a04e20b9c0cb0c0904c60be813082df07e4103416d82ce151a0aac62302c614fa0a7c15f0811000e0d58002819b0374066413583ba0e02072c13501c9012e03c804a806300c43e3414b829606c40d481a30db5052e0a581bb036a1b820a5c79303821b62082c10503ca0bca0a2c2b5102904f609e868705aa1a3209ec2d105a61a1209cc68b0d220b3c3474095811a03ac018800d012901f6169807c826b0854253412f8fb60e72096c0910f8504a60fc8340810701d404140b18162140c0ab8500824b05a40b1858e820f0a843d34103873e0e24180826e8203063413640f78ef61d740a5871281df025c160407d852a097c03e40ed83f21f72071c18503ad037e33285fc819702640e440338066032c0b881730979036614182870621035e26180d3843e08ac11284da81a318c410e8632819f16640ab8588819b01ac0ad81610b79032e019836109a9030e2518167090500ce01984ba817f0cf427040b582ae161a059c0d701b101ee196820880d7057c0b281590b09018e24784bd02be128200dc01b01e500ce25984b4800706b40d086dc8003018c01982930002026c0a084f88003018c0018001065e0acc3f584fc80c700041528063080e057c21c4063879e109424f815b07e1017e06480630195000e03d806b041e0fdc001820f07ee0f3c0b2805e810f006c0784033806601160398043079e021c24f83eb008a02c60ad83e2810f010c1e7804502ae0f8a022c3cf02c6057420c403380020a4c019804500be01ac043829f08d6099437585d6810f011403dc06b00020a94231406b854e000202fc001054e102a027c4210836071c2144045869a022a019c0870082013c019804502b601ec1f5404f810e0104019804f02ae000421c82a1087d013e0438041013a00cc0968045810e01040ab8033879e000420e822307b5000e0ad842a80030004001401b821a027a003c3b700d50006000819d000e0a4c1908033100e00f419a8145003500ce1908293102a00040cd8321000e0a4c02281fb03f20d0c19a851d00be00cc0274063812e043a019c1390f5d006e024806300e5001e1a580038882006c003800302f9001e1ba8007003711040a8837a800f11040bc8003879e0b6a000c0070002) (ReplayFast.packedGroup 6 0x7c02f80db06e2002407140e7834a00ec07380d30696069402083710012112c11083de81cf0694140803b061e0ca440b4081861e020410540e3800205ec23980bf02d903860bd847307f210b423d8477017e1efa069c1a50076201a001c1ed0005032605380c880cf05ac0d581b70742019c0ec40b1893e02c2066c0bf02721df2065c4d30187055c26040b5852a09d2055c2e3059100fe3c581b50efd00a61c8820a8007064400140218e3e1bb4073872c8007008400140278156176a008c22b042a139a004c0c30012009c01d801104dd009e0048027043e0aa4306401182fe0042013c0090186034c01f829880230a7c1364009802200241258105002200242ba40118012009c00880c302fe0912013c0090a560046061803b002200240a7401180120c640618001004e19c4014803d0c92004401d8409066204441df83c507120e4c1aa836b0236196404881f50fae03d2008c0090022030c1a38675004e19c418c8001016a0cc41e283bd06aa1e94065866b0536079418d40b58012030c01e86490c7a199c0c6831900020cc41df839f000b040400240298012030c32a803d04221922013c34d00230024061803d0cbe1922004c0270186004400481d7004e002427e4027818600ec0148347001202d418c8027000204f2014c0c30012042a008c009055e030c01d80e1001300a404e8027001203f401480ed016a0c64000833102be0ef43d28011068e087c2f883390bd900a60618029019a09f406680290a36009a066c0c3019a05fc01480b5004e000418c8331077e0e7c0b1815f0a5a1f3c29340cd818605fc01480fd0632009c000816302be148426e8526805302d40138001018600ec18c833102be0b5401e83bd0f4a17fc0148339068e180205ac009016a033407e821f01da0cbc1598484819b02d406180cd02ea0742066c32f018603f400480b50566009c0bf80cd069a086c15e40cd82fe03b429040b5804e030c06680e30162087c061803d004e033405a80e3800217e427e81ef0632038a066c1250002030c01380cd04fa146a092c0c302fe000406180fd004e03340e48319078e06140af83850fa1033618c815f05aa0d3401e803b005317dc2f54027805203340588125018605d401341258052033405880cd005206ac18c80c3004e0004071c331077e0e7c0c08708819b0414013402981860a0c013c02909fa00a401380c3024a0332070c06b01c215ca066c0cd005303f4004802901da072406180fd001200a4013800101c60d1c0768319035a0cc2071c00901fa00a40768394805303f40008029063206e41c28185078e0722014c0270186000401e80e3068e0c6419883c5043e00a432340e381860024000831906620efc1cf80e302aa0ab438441558436196a071c331077e0e7c01e80e30c8d03a60b3854c804f030c013834d01d1009e01e834d072900260618009004e00fc01d8155043e0a9a0aac0c30012009c01d803f0632000412f825b0306075c0d540278012009c27e413d86620ef43d285dd0672165a013c0c3004e00240fe8125868e0c6400085dd0b2e061c198400981fa030c0138125001204f401d81fd0632000419883bf02ae08c41de87a5074e058c1a3815502e6157a0aac33902a905ce2b28561038e032c1d8856282ab05fc2a1413d81fa009c09281fd00120d1c18c800106620ef43d2815f0462078c18c800106620ef43d283bf074e04f419d8339019608da09ec6070bea071c1d8817280130c640008331077e030c004803f027a09dc1cf83d102a904f6061803b0013000406180fd004e049418c8331077e06cc0fe80dd068e00240af831906620ef43d2813d03c7178c19c85e0827b0c6419883bd0f4a0efc1cf8291027a0ce42ff400982be00242ef41b3873e00f40d9413d86320cc41df839f05221ff200dc01b01e1049609280c3027a078c0bf824683fb0d3401341e3827a04940e4c21f0a4104f601381250632030c000832f027a0acc1988347000206b60d68187043e193a0d6c21f0c95061e1de87a5078a0d54168831d03ca0bba09ec125027a087c31b413d824a0c64000820703120e12092c027068e030c01e803f0632000409e81c5069a072414282ba804f030c0c3802709fa04940b181610a16086c01f82a6824b08940924187830e009c06181ad02c6055c13c81e302fe14f20f1c21b04ed06b60d6821b02fe098a0d6c03f04ed061e0138187044a0af20c3c02701d308941174027818600ec061803d01d2004619780268013055c0af831906620efc1d383ff035a170413083850f5a00440c381e30012179a0f1c1fd000d03a6061803d072900260e380e90011075e0ba80b081ff056430d40fd81fa03fc06181d70076058c0b082150a1103fe06180fd03ae00ec01f815702fe0a1c0b180fe82eb026c0ba40ff842214ea004c2bf058603fc00441d783ae03f40618289043e078a144c03d02c608542914287842a18b20f1c2150bc9075e0af80fd81fa09e41c140fd81fa078c27e40fd83c6075c144800101960c6419883c507460a1c14581670aae03f42a94289869a19420ebc1df03ad00a632580290c9d075e0f1800106320cc41df839f03720e1417d818503ae04f213cc03f018505560bf815484ef05fc24241e3818600f41c1410b80760332082c03b0185034e01e80c3818612b4061822b099e)))) (q (q (ReplayFast.packedGroup 6 0x8940018050801b010c00380030089001e015803d00a6010c020801f000e0034019817b00621b2c031805700b20e4438c400d8062032c0bd80bf0d96015c02c83910019001e0298006805700f40154053809e00ec029815302a20c340bc40538686010c00480e1009f00f41a38806801b05ec00640458a5e033c0d14043809e010c0ea80f105f20f9412c8044809f083c094404380860f541a981f901b2023a021c3c7009e04540298073008604ec052809c80a7083c08a8195031e03cc04383e4809f046402981f9011208c412c825700f604ac09381d501e603c405e804e80a702bc001872701e2043401280f3068e02e405488090932010a027c00101ee013c3c4405182ca101200ec19f0039012e01e81c4809308ac1ec40378006102a01ac40900021c22018c003029100be0008330805b04fc064402584d202aa011c6130d0605c432e402182260e7c1d7839d0f4a0b4c1e6807d06361f2c01b82f0802b1884001815f0b89004e15a801901ad003e32280030581003605f87188017003439e800f0016000c02483c70335003e007873d001b1bb4018824d00aa06c40d786b30e8a039c3d980c1018a1c1438b871f0e6601d400680eb004601c4385400f801e1acc00f805d0e0a004c00a87408027003c359801f00ba002c07480310336094c0b7400f8dda002c02a81c10e8203a410080ef039e1f7400980dd013e0082005c6ed005e1acc071804b0e2e00bc359800f0e7600c4037800b0696065415981ec8017002c01681cf004a094c1af874306e600d2025c02f00de00c4385804b0e0a016c1188051010a015412a87430e7e08b41ee404b80aa01e402882550e86012c1b4836d039a08b439f405181ca1d02017c05100fe01ca007c00f005a00bc35980518f661c5a007c185001e1c140dd86b3013201741e3805300a2080a007c70b0062003c037824d00aa03d4012835906be04241b9806901061c5c0428003091d03d60e9873e81df06f4018409980ba0262074c0030091038e0e087408063038c3a080e90e7a03bc3828015802a06fc0e087450d66030406281c30f661c7c39987470e2e077407d82eb00ea00c437640ef81c61d040e080e70d6503a607181a90e81039e02e801e81c707c417b80010e89015602a80e30e2e022c071871701ce09643a040e780aa007c072c1c10d65038e02c86b300aa007a04cc003008d019e04c806681c3000c29740db8642201206bc1f90646067440b402784ca0aac19080268113202404440a181f20282069c32306690146183805081930d2c1a1838b076e04c2028c30f00a102ee0978112814b0294196804d075215a43d48209048605f2049c1d50126033c12c80728167087c2e5409380060a9404981cf045602ea049c0b30192033c115822506b6024a059c0b3019301540e780bb0191020601e80808177037407880f3017202f405d80d28193033c01e80c881a71b44009870081670cbc059816505b2088c11485e8819f000c06781cb001207fc06782970469033e00480cf09fa05dc079812d0469033e00480cf0a6e07143f180d30fe6041a069c2cd05a60dc411a40cf868a0d3406b80cf02be0d3406b80cf0a6e1f540a8816b038a0e9411d80e8819f16ec19883bd0f4a14dc0e280db01a600242e780cf0b6d036e06985d081af0d341e540d382c60f82068c18904e1027e001809e80bf017c0b2853080bf017c28b4005873e0012067c57705ae05ac1668582800b063400240c9865e17bc0b2827a80cf00a40648809065e019c064c347000e000c079806a8187055c2e440b183ce02b616682c4813b0f54021409b842a08ac275409784560b6a049c03d058d020619785ef02b204ca033c003072d017e0b3857a80270664009402981e600a201dc0030a6d00a627e8003800600a40ef80928053050c1584003879e019c01d802b0052020400180ef00bd02061a18067005202043d18097068a00ec04e80ac81030d0c02f4067805202c408b87a303be020405880290f62045c3d180c30006026c04880670f6d02061a4808081870d0c0588029022e1e8c06740ad822a0ae40564029879e0504064814303be04dc01483470082034c061815701a1034e269864d043a198a064c14303be0322067c1df0101031e08e819280bf077c02f40b584ce0022053c6570422193a014c0a7012e1fbc01440a7814e0104014834d000605040a180d6814f000c0a080a7045602d2053c003028602060408161018d00a606680a70006050c014809d0012017a066c1170add0326064815702ba1562064c54502c6189a063c55902d21662014c0290155029e0018141003e00a40538003028600a415c811f018e127c0874029893e0eb40018143079e00a2040c51502c6166202fc081019d00ce11580328053002402f400381a60d341e780d30696000c01482dd001205ec066402981a60d2c0d28041007603940d28003059601cc1858305033a00a2057c30d059502b600f80c88103056c0b086268007069401d8003034a0104069834b01c9017e17080e080070f3c06981a500820d2c02f87a3024200ec1e4808100e6043c00187ff01b602ba001c32900520c2c119828d032e02b40014081834a017c09083c90f460ca4069834b00e6020414080af86e200240704081869600a418583b5015d017e0d2803b01a60ca4073834b0102) (ReplayFast.packedGroup 5 0xa8400a8009005604641df83c1073e00c4384803f012200a4020814d00ba1902018c01b000a005431e8031008200da018c01b04810056197800d05ce005400682e7068e01b200ac045029a0d3a006c005003600ec0068031019e010c00a863e8063003400d863f000a00ec003800d0036005631c834d042618ea006c00d0006006c1a2803c801b003400d815f006900360ab8031003618ac1a68031002a006c002826b065e00ec00682130c5100c61db8337008a03341a6815f08150016002802584d60092017c01b00950016002805f00b1001600d805f0056012401880050782000c0178119006e00f401f805d006500fe1898052807b102c0af863e806f053c31e40338092017c018801b04d6088c053803309a900d600185e280630edc018400580560efc0008004803700dc049800100560efc00d80910205006e001809300560efc1cf801b006a024401bc0f30075006e00d800301260edc29b401b8076000c135803d003600da01ec03d009e012201ec2e700d900ee001806b04d60edc0124033865e013401d800303d600cc09d803d0572030405b87f9010200a201ec13b00021e2c09d8001036a06543bf40338066013409d80648077000419781290276015c15c81ed032200fa019c02500660edc01d4033810a00f40194063816a009202fc34d00650096001802480bb057c2f1402580ba0124004801100be01141a68025054a01a43e283bd0f4a018c056833a80d3017402f804902be0c0a031c21f0551017600880cf007a0044049805f00ba15c402e80110126033c003809680bb0044152805d00c61f141df839f078a0d5402f804503b60974004815f069a02c4205405d80ba0042031c09b0022033c00385dc80bf017c10f843080bf00440678041007a017c11582a280bf0044067803d000e08e202ec3470089004600185730006068c02e8007007a004202ec0030419016e21a815f0006100a02cc04900d90156001860080a70f4c0f9404b800600ba024c347006500be017815f01fd00be06185be80570124015802f062e012c0ac815f029a187a025c02f009200ac18b80030b9a055c0a685c2809300043e2802b03ee000c01580010f8a012c04d402b80a600ac1a380010f8a012402183fa8093014c0158347008600043e28003009200f402f404982ca0122015c053008600043e28055044a00aa02ac02f062a0154112822b01aa13c202ac0530006010c102405380660d1c017831500021f14029866f02be0152029c0010f8a014c11e80578276029202ac0010006085a015c02b0b5d014e00087c5093901160198809019d00ce112821f001d00c6001827e8057)) (q (ReplayFast.packedGroup 4 0x4c00181e0803307a400a802b001d005e33681e90cb9002e01b8025002600340018005033e009c0df81a9038209443c286cd018a02dc3b6800b002e09243c1807700320b8c3c3401980a204d2004c019004a00b400480b700160304062819f0352048c3b687290142025437e40098352067c004402d800e000c0168046807310140f48602806f004c01c8037004a00a403081c1035206743664039800a07c201bc005011500460088035004a067c002801303e200a40d481bf0f09009e0d4871a8003009c000403581a60002016c02d0001006600c80008067093c000403186660002017c147000100ae0c580ba80530004158819d0f0200040d7878b03621b3c1a182b70f16031437f876f01821cac05b800b011a025405182e30f190096158800080370884113800e802b000c06f401386920002008c2b5000100361a18000800f00041a5834907ca001a004c1c10d99001e0948007028a004a003c14501da0c8c06d82ab04ca0d2c13980c7007100161a580018006160400280030002068c03384fc800b00240fd805b000a018c0018067076e01aa002c0010012018c01580030ae606840038119034e08fc0a680048013000c0048067016500260008010800b19a40af8054800300ec156802500560efc1cf800101a200bc00d8005001a) (q (ReplayFast.packedGroup 3 0x1426580010045001e002801b00030004005801e800300240008033001a001c0ca814a800f001c0cd400d802600141f24009800e0034002801303e20072000c00d000e0a3c0008008801b00c4004400b805e002600480330051002600880250026003400180090016001c00280350526006400b802b002a1014007802702be10dc32d860f0316059401040278cc205c430a4023843210c200bc017004607a434481710c2d00660028003004a004c00c803902be005a00cc025003206740068013004a0b8c00280370022009c0d480150f921a0200cc019005700dc012819d004f09440134019801a002c00380050032) (ReplayFast.packedGroup 0 0x16000c00383d902be)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12275 : (runProg 6 (evenMask 217) (s12275,get4 s12275 0) p12275).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h44 h64 h69 h74 h84 h96 h100 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u71 (R u69 Z318 69) 71)
  have u79 := (R u71 (R u69 Z324 69) 71)
  have u87 := (R u71 (R u69 Z325 69) 71)
  have u103 := (R u71 (R u69 Z326 69) 71)
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u108 := (R u44 Z2242 44)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u70 := (R u71 (R u69 (R u65 Z221 65) 69) 71)
  have u77 := (R u71 (R u69 (R u65 Z231 65) 69) 71)
  have u85 := (R u71 (R u69 (R u65 Z232 65) 69) 71)
  have u101 := (R u71 (R u69 (R u65 Z233 65) 69) 71)
  have good : Claims4 f s12275 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u74 Z2171 74),(R u69 Z4280 69),Z5407⟩,⟨Z774,Z2645,Z4736,Z5840⟩,⟨(R u7 Z1148 7),(R u57 Z2946 57),Z4923,(R (R Z6999 u28 28) u70 70)⟩,⟨(R (R Z1605 u79 79) u87 87),Z3524,Z5213,(R Z7749 u28 28)⟩⟩,⟨⟨Z265,(R u44 (R u36 Z2257 36) 44),(R u69 Z4392 69),(R Z5514 u96 96)⟩,⟨(R Z938 u20 20),Z2677,Z4785,(R Z6758 u101 101)⟩,⟨(R (R Z1336 u94 94) u122 122),(R u121 Z3046 121),Z4942,(R (R Z7502 u28 28) u85 85)⟩,⟨(R u36 Z1819 36),Z3778,Z5265,(R Z7841 u101 101)⟩⟩,⟨⟨(R u74 Z485 74),Z2428,(R (R u69 Z4464 69) u96 96),(R Z5607 u96 96)⟩,⟨(R u84 Z1012 84),(R (R Z2741 u54 54) u61 61),Z4824,(R Z6820 u85 85)⟩,⟨(R u84 Z1434 84),Z3257,Z4975,(R Z7592 u28 28)⟩,⟨(R u44 (R u36 Z1836 36) 44),Z3860,Z5330,(R u44 (R u36 Z1836 36) 44)⟩⟩,⟨⟨(R u74 Z583 74),(R u57 Z2512 57),(R u69 Z4680 69),(R Z5635 u96 96)⟩,⟨(R u30 Z1078 30),(R (R Z2875 u87 87) u103 103),Z4866,Z6864⟩,⟨(R u62 (R u30 Z1515 30) 62),Z3382,Z5035,(R Z7658 u85 85)⟩,⟨(R u7 Z1992 7),(R u69 Z4060 69),Z5370,(R u7 Z1992 7)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z2238 u108 108),(R u69 Z4300 69),(R Z5418 u96 96)⟩,⟨(R (R (R Z808 u72 72) u79 79) u96 96),Z2660,Z4744,Z5867⟩,⟨(R Z1203 u20 20),(R u121 Z2957 121),Z4928,(R (R Z7297 u28 28) u77 77)⟩,⟨(R u36 Z1724 36),Z3564,Z5233,(R (R Z7757 u28 28) u101 101)⟩⟩,⟨⟨(R Z271 u5 5),(R u44 Z2261 44),(R u69 Z4408 69),Z5533⟩,⟨(R u84 Z997 84),Z2693,Z4792,Z6793⟩,⟨Z1372,(R u121 Z3058 121),Z4947,(R Z7524 u28 28)⟩,⟨(R u44 (R u36 Z1823 36) 44),Z3805,Z5275,(R u44 (R u36 Z1823 36) 44)⟩⟩,⟨⟨(R u74 (R (R Z491 u66 66) u73 73) 74),(R (R Z2452 u79 79) u103 103),(R u69 Z4544 69),(R Z5613 u96 96)⟩,⟨(R u84 Z1020 84),(R (R (R (R Z2769 u85 85) u101 101) u118 118) u125 125),(R Z4829 u96 96),Z6830⟩,⟨(R Z1443 u96 96),(R u128 (R u126 Z3301 126) 128),(R Z4981 u96 96),(R Z7612 u101 101)⟩,⟨(R Z1893 u5 5),Z3868,(R Z5341 u96 96),(R Z1893 u5 5)⟩⟩,⟨⟨Z615,(R u121 Z2544 121),(R u69 Z4696 69),(R Z5642 u96 96)⟩,⟨(R u30 Z1087 30),Z2884,Z4874,Z6876⟩,⟨(R u62 (R u30 Z1520 30) 62),Z3424,Z5194,(R Z7672 u85 85)⟩,⟨(R u36 Z2047 36),(R u69 Z4200 69),Z5375,(R u36 Z2047 36)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u44 Z2245 44),(R (R u69 Z4320 69) u96 96),(R Z5441 u96 96)⟩,⟨Z864,Z2665,Z4768,Z5872⟩,⟨(R u57 Z1239 57),(R (R (R u121 Z2964 121) u122 122) u125 125),Z4933,(R (R Z7353 u28 28) u77 77)⟩,⟨(R (R Z1759 u97 97) u100 100),Z3670,(R Z5241 u96 96),Z7796⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z2342 u101 101) u110 110) u125 125),(R (R u69 Z4432 69) u96 96),Z5549⟩,⟨(R u84 Z1001 84),(R u84 Z2701 84),Z4798,(R Z6806 u85 85)⟩,⟨Z1390,(R (R (R Z3093 u28 28) u58 58) u64 64),Z4951,(R Z7577 u85 85)⟩,⟨(R u44 (R u36 Z1827 36) 44),Z3828,Z5308,(R u44 (R u36 Z1827 36) 44)⟩⟩,⟨⟨(R (R (R Z541 u67 67) u73 73) u79 79),(R u44 Z2472 44),(R u69 Z4636 69),(R Z5618 u96 96)⟩,⟨Z1038,Z2827,(R Z4835 u96 96),(R Z6846 u28 28)⟩,⟨(R (R (R (R Z1497 u77 77) u85 85) u94 94) u125 125),Z3319,(R Z4985 u96 96),Z7626⟩,⟨Z1928,Z3882,(R Z5345 u96 96),Z1928⟩⟩,⟨⟨Z654,(R (R Z2586 u54 54) u58 58),(R u69 Z4712 69),(R Z5647 u96 96)⟩,⟨(R (R (R (R Z1126 u70 70) u85 85) u94 94) u118 118),(R (R Z2900 u54 54) u64 64),Z4884,(R Z6970 u70 70)⟩,⟨Z1560,Z3470,Z5201,Z7702⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),(R u69 Z4232 69),Z5381,(R (R (R Z2081 u72 72) u100 100) u103 103)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u44 (R u36 Z2253 36) 44),(R (R u69 Z4372 69) u96 96),Z5508⟩,⟨(R u84 Z903 84),(R u36 Z2669 36),Z4780,(R Z6720 u70 70)⟩,⟨(R u121 Z1274 121),(R u57 Z3022 57),Z4937,(R Z7444 u28 28)⟩,⟨(R u36 Z1773 36),Z3756,(R Z5245 u96 96),(R Z7822 u101 101)⟩⟩,⟨⟨(R u1 Z398 1),Z2401,(R (R u69 Z4448 69) u96 96),(R Z5599 u96 96)⟩,⟨(R u84 Z1007 84),(R Z2713 u100 100),Z4806,(R Z6812 u101 101)⟩,⟨Z1424,(R (R Z3232 u61 61) u64 64),Z4969,(R Z7588 u28 28)⟩,⟨(R u36 Z1831 36),Z3835,Z5317,(R u36 Z1831 36)⟩⟩,⟨⟨(R u44 Z564 44),(R u128 Z2500 128),(R u69 Z4656 69),(R Z5628 u96 96)⟩,⟨(R Z1047 u5 5),Z2856,Z4859,Z6856⟩,⟨(R u62 (R u30 Z1507 30) 62),Z3372,(R Z4989 u96 96),(R Z7636 u85 85)⟩,⟨(R (R (R Z1976 u70 70) u110 110) u118 118),(R u69 Z3988 69),(R Z5349 u96 96),(R (R (R Z1976 u70 70) u110 110) u118 118)⟩⟩,⟨⟨(R u7 Z716 7),Z2620,(R u69 Z4728 69),Z5759⟩,⟨(R u7 Z1135 7),(R u128 Z2924 128),Z4901,(R Z6983 u70 70)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),Z3501,Z5206,(R Z7738 u28 28)⟩,⟨(R u121 Z2112 121),(R u69 Z4248 69),Z5400,(R u121 Z2112 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z2183 u108 108) u110 110) u122 122),(R u69 Z4284 69),Z5409⟩,⟨Z780,Z2655,(R Z4738 u96 96),Z5846⟩,⟨(R u7 Z1149 7),(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4924 u96 96),(R Z7021 u70 70)⟩,⟨(R u1 Z1672 1),Z3545,Z5220,(R Z7751 u28 28)⟩⟩,⟨⟨(R Z268 u5 5),(R u44 Z2258 44),(R u69 Z4396 69),(R Z5515 u96 96)⟩,⟨(R Z940 u20 20),(R u36 Z2678 36),(R Z4786 u96 96),(R Z6766 u77 77)⟩,⟨Z1341,(R u121 Z3047 121),Z4943,(R Z7503 u85 85)⟩,⟨(R u44 (R u36 Z1820 36) 44),Z3780,Z5266,(R u44 (R u36 Z1820 36) 44)⟩⟩,⟨⟨(R u74 (R (R Z487 u66 66) u73 73) 74),Z2433,(R (R u69 Z4468 69) u96 96),(R Z5608 u96 96)⟩,⟨(R u84 Z1013 84),(R (R Z2744 u54 54) u61 61),Z4825,(R Z6822 u85 85)⟩,⟨(R u84 Z1435 84),(R u128 (R u126 Z3291 126) 128),Z4976,(R Z7594 u28 28)⟩,⟨(R u36 Z1837 36),Z3861,Z5331,(R u36 Z1837 36)⟩⟩,⟨⟨(R u74 Z584 74),(R u57 Z2518 57),(R u69 Z4684 69),(R Z5636 u96 96)⟩,⟨Z1079,(R (R Z2876 u87 87) u103 103),Z4867,Z6866⟩,⟨(R u62 (R u30 Z1516 30) 62),Z3384,Z5050,(R Z7659 u85 85)⟩,⟨(R u7 Z1993 7),(R u69 Z4068 69),Z5372,(R u7 Z1993 7)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z2239 u108 108),(R u69 Z4304 69),Z5429⟩,⟨(R (R (R Z809 u72 72) u79 79) u96 96),Z2662,Z4745,Z5868⟩,⟨(R Z1205 u20 20),(R u121 Z2961 121),Z4930,(R (R Z7322 u28 28) u77 77)⟩,⟨(R u36 Z1726 36),Z3613,(R Z5236 u96 96),(R Z7761 u28 28)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u44 (R u36 Z2262 36) 44),(R u69 Z4412 69),Z5539⟩,⟨(R u84 Z998 84),Z2694,Z4793,(R Z6794 u85 85)⟩,⟨Z1379,(R u121 Z3059 121),Z4948,(R Z7526 u28 28)⟩,⟨(R u36 Z1824 36),Z3806,Z5276,(R u36 Z1824 36)⟩⟩,⟨⟨Z515,(R (R Z2453 u79 79) u103 103),(R u69 Z4584 69),(R Z5614 u96 96)⟩,⟨(R u84 Z1021 84),(R (R (R (R Z2770 u85 85) u101 101) u118 118) u125 125),(R Z4831 u96 96),(R Z6839 u28 28)⟩,⟨Z1461,(R u128 (R u126 Z3302 126) 128),(R Z4982 u96 96),Z7613⟩,⟨(R Z1894 u5 5),Z3875,(R Z5342 u96 96),(R Z1894 u5 5)⟩⟩,⟨⟨(R Z620 u5 5),Z2560,(R u69 Z4700 69),(R Z5643 u96 96)⟩,⟨Z1088,Z2888,Z4875,(R Z6950 u70 70)⟩,⟨Z1553,Z3441,(R Z5195 u96 96),(R Z7681 u85 85)⟩,⟨(R (R Z2077 u100 100) u103 103),(R (R u69 Z4204 69) u96 96),Z5376,(R (R Z2077 u100 100) u103 103)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u44 Z2248 44),(R u69 Z4352 69),Z5489⟩,⟨Z882,Z2666,(R Z4771 u96 96),(R Z6717 u70 70)⟩,⟨(R u57 Z1251 57),(R u57 Z3019 57),Z4934,(R (R Z7360 u28 28) u77 77)⟩,⟨(R (R (R Z1760 u66 66) u97 97) u100 100),Z3708,(R Z5242 u96 96),Z7798⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R (R Z2345 u77 77) u101 101) u110 110) u125 125),(R (R u69 Z4436 69) u96 96),Z5570⟩,⟨(R u84 Z1002 84),(R u84 Z2705 84),Z4799,(R Z6808 u28 28)⟩,⟨Z1391,(R u128 Z3115 128),Z4952,(R Z7578 u28 28)⟩,⟨(R u36 Z1828 36),Z3829,Z5310,(R u36 Z1828 36)⟩⟩,⟨⟨(R (R Z543 u67 67) u73 73),(R u128 Z2488 128),(R u69 Z4640 69),(R Z5619 u96 96)⟩,⟨Z1041,Z2830,(R Z4836 u96 96),Z6849⟩,⟨(R (R (R (R Z1498 u77 77) u85 85) u94 94) u125 125),Z3321,(R Z4986 u96 96),Z7631⟩,⟨Z1931,Z3883,(R Z5346 u96 96),Z1931⟩⟩,⟨⟨(R (R (R (R Z702 u70 70) u77 77) u94 94) u110 110),(R (R Z2607 u118 118) u122 122),(R u69 Z4716 69),(R Z5648 u96 96)⟩,⟨(R (R (R (R Z1127 u70 70) u85 85) u94 94) u118 118),(R (R Z2904 u54 54) u64 64),Z4885,(R (R (R Z6972 u28 28) u70 70) u85 85)⟩,⟨Z1566,Z3472,Z5202,Z7717⟩,⟨Z2083,(R u69 Z4236 69),Z5384,Z2083⟩⟩⟩,⟨⟨⟨Z141,(R u44 Z2254 44),(R u69 Z4380 69),(R Z5510 u96 96)⟩,⟨(R u84 Z905 84),Z2671,Z4782,(R Z6722 u70 70)⟩,⟨(R (R (R Z1312 u10 10) u28 28) u58 58),(R u57 Z3029 57),Z4938,(R Z7446 u28 28)⟩,⟨(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),Z3763,(R Z5246 u96 96),Z7825⟩⟩,⟨⟨(R u74 Z478 74),Z2404,(R (R u69 Z4452 69) u96 96),(R Z5601 u96 96)⟩,⟨(R u84 Z1008 84),Z2719,Z4812,Z6817⟩,⟨(R u84 Z1428 84),(R (R Z3233 u61 61) u64 64),Z4970,(R Z7589 u28 28)⟩,⟨(R u44 (R u36 Z1833 36) 44),Z3854,Z5326,(R u44 (R u36 Z1833 36) 44)⟩⟩,⟨⟨(R u74 Z573 74),(R (R Z2502 u108 108) u110 110),(R u69 Z4660 69),(R Z5632 u96 96)⟩,⟨(R Z1049 u5 5),Z2862,Z4861,Z6858⟩,⟨(R u62 (R u30 Z1509 30) 62),Z3373,(R Z4990 u96 96),(R (R Z7645 u28 28) u85 85)⟩,⟨(R u7 Z1986 7),(R u69 Z3996 69),(R Z5350 u96 96),(R u7 Z1986 7)⟩⟩,⟨⟨(R u7 Z720 7),Z2623,(R u69 Z4732 69),Z5760⟩,⟨(R u7 Z1139 7),(R u57 Z2939 57),Z4903,(R (R Z6992 u28 28) u70 70)⟩,⟨(R (R Z1602 u79 79) u96 96),Z3517,Z5207,(R Z7739 u28 28)⟩,⟨(R u121 Z2115 121),(R u69 Z4252 69),Z5401,(R u121 Z2115 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u44 Z2196 44),(R u69 Z4288 69),Z5411⟩,⟨Z797,Z2658,Z4741,Z5864⟩,⟨Z1182,(R u121 Z2955 121),Z4926,(R Z7217 u28 28)⟩,⟨Z1712,Z3546,(R Z5222 u96 96),(R Z7752 u28 28)⟩⟩,⟨⟨(R Z269 u5 5),(R u44 (R u36 Z2259 36) 44),(R u69 Z4400 69),(R Z5517 u96 96)⟩,⟨(R u84 Z952 84),(R u36 Z2680 36),Z4789,(R Z6770 u77 77)⟩,⟨Z1358,(R u121 Z3048 121),Z4945,(R Z7505 u85 85)⟩,⟨(R u36 Z1821 36),Z3789,Z5270,(R u36 Z1821 36)⟩⟩,⟨⟨(R u74 (R (R Z488 u66 66) u73 73) 74),Z2439,(R u69 Z4532 69),(R Z5610 u96 96)⟩,⟨(R u84 Z1015 84),(R (R (R Z2766 u101 101) u118 118) u125 125),(R Z4827 u96 96),(R Z6824 u85 85)⟩,⟨Z1436,(R u128 (R u126 Z3292 126) 128),Z4977,(R Z7595 u28 28)⟩,⟨(R u44 (R u36 Z1838 36) 44),Z3862,Z5333,(R u44 (R u36 Z1838 36) 44)⟩⟩,⟨⟨(R Z597 u108 108),(R u121 Z2535 121),(R u69 Z4688 69),(R Z5637 u96 96)⟩,⟨(R u30 Z1081 30),(R (R Z2877 u87 87) u103 103),Z4869,Z6867⟩,⟨(R u62 (R u30 Z1518 30) 62),Z3386,Z5055,(R (R Z7667 u85 85) u101 101)⟩,⟨Z2030,(R (R u69 Z4072 69) u96 96),Z5373,Z2030⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z2241,(R u69 Z4308 69),(R Z5433 u96 96)⟩,⟨(R u1 Z814 1),Z2663,Z4747,Z5869⟩,⟨(R u84 Z1221 84),(R u121 Z2962 121),Z4931,(R Z7325 u77 77)⟩,⟨Z1729,Z3661,(R Z5237 u96 96),(R Z7762 u28 28)⟩⟩,⟨⟨(R u7 Z335 7),Z2310,(R u69 Z4416 69),Z5542⟩,⟨(R u84 Z999 84),(R u84 Z2696 84),Z4795,Z6795⟩,⟨Z1388,(R u121 Z3060 121),Z4949,(R (R Z7568 u28 28) u85 85)⟩,⟨(R u36 Z1825 36),Z3823,Z5296,(R u36 Z1825 36)⟩⟩,⟨⟨Z529,Z2454,(R u69 Z4628 69),(R Z5615 u96 96)⟩,⟨(R u84 Z1022 84),Z2825,(R Z4832 u96 96),(R Z6841 u28 28)⟩,⟨(R (R (R Z1495 u85 85) u94 94) u125 125),(R u128 (R u126 Z3304 126) 128),(R Z4983 u96 96),Z7617⟩,⟨(R Z1895 u5 5),Z3880,(R Z5343 u96 96),(R Z1895 u5 5)⟩⟩,⟨⟨(R Z621 u5 5),(R (R Z2581 u54 54) u58 58),(R u69 Z4704 69),(R Z5644 u96 96)⟩,⟨(R (R (R Z1123 u70 70) u85 85) u94 94),Z2897,Z4876,(R (R Z6961 u28 28) u70 70)⟩,⟨Z1554,Z3443,Z5197,(R Z7690 u28 28)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),(R u69 Z4224 69),Z5379,(R (R (R Z2079 u72 72) u100 100) u103 103)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u44 (R u36 Z2250 36) 44),(R u69 Z4364 69),Z5491⟩,⟨(R Z885 u20 20),Z2667,Z4774,(R Z6718 u70 70)⟩,⟨(R u121 Z1265 121),(R u57 Z3020 57),Z4935,(R Z7382 u77 77)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u100 100),Z3738,(R Z5243 u96 96),Z7801⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R (R Z2346 u77 77) u101 101) u110 110) u125 125),(R (R u69 Z4440 69) u96 96),Z5586⟩,⟨(R u84 Z1004 84),(R u84 Z2707 84),(R Z4800 u96 96),Z6809⟩,⟨Z1392,(R (R Z3121 u108 108) u122 122),(R Z4953 u96 96),Z7581⟩,⟨(R u44 (R u36 Z1829 36) 44),Z3830,Z5312,(R u44 (R u36 Z1829 36) 44)⟩⟩,⟨⟨Z546,Z2489,(R u69 Z4644 69),(R Z5621 u96 96)⟩,⟨(R Z1044 u5 5),Z2836,(R Z4837 u96 96),(R Z6850 u101 101)⟩,⟨(R (R (R Z1499 u77 77) u85 85) u125 125),Z3335,(R Z4987 u96 96),(R (R Z7633 u28 28) u85 85)⟩,⟨(R (R (R (R Z1974 u70 70) u101 101) u110 110) u118 118),Z3885,(R Z5347 u96 96),(R (R (R (R Z1974 u70 70) u101 101) u110 110) u118 118)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z2608 u118 118) u122 122),(R u69 Z4720 69),(R Z5649 u96 96)⟩,⟨(R (R (R Z1128 u70 70) u94 94) u118 118),Z2914,Z4886,(R (R Z6973 u70 70) u85 85)⟩,⟨Z1571,Z3489,Z5204,Z7731⟩,⟨(R u57 Z2089 57),(R u69 Z4240 69),Z5396,(R u57 Z2089 57)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R u44 Z2255 44),(R u69 Z4384 69),(R Z5511 u96 96)⟩,⟨Z908,(R u36 Z2672 36),Z4783,(R Z6724 u70 70)⟩,⟨(R u74 Z1317 74),(R u57 Z3031 57),(R Z4939 u96 96),Z7458⟩,⟨(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),Z3775,Z5262,Z7826⟩⟩,⟨⟨(R u74 Z479 74),Z2407,(R (R u69 Z4456 69) u96 96),(R Z5604 u96 96)⟩,⟨(R u84 Z1009 84),Z2735,(R Z4813 u96 96),(R Z6818 u85 85)⟩,⟨(R u84 Z1429 84),(R (R Z3234 u61 61) u64 64),Z4972,(R Z7590 u28 28)⟩,⟨(R u36 Z1834 36),Z3858,(R Z5327 u96 96),(R u36 Z1834 36)⟩⟩,⟨⟨(R u74 Z574 74),Z2507,(R u69 Z4664 69),(R Z5633 u96 96)⟩,⟨Z1076,(R Z2872 u103 103),Z4864,Z6861⟩,⟨(R u62 (R u30 Z1510 30) 62),Z3375,Z5008,(R (R Z7650 u28 28) u85 85)⟩,⟨(R u7 Z1987 7),(R u69 Z4020 69),(R Z5351 u96 96),(R u7 Z1987 7)⟩⟩,⟨⟨(R u7 Z725 7),Z2632,Z4734,Z5772⟩,⟨(R u7 Z1141 7),(R u57 Z2940 57),Z4921,(R (R Z6994 u28 28) u70 70)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),Z3519,(R Z5209 u96 96),(R Z7740 u28 28)⟩,⟨(R u121 Z2121 121),(R u69 Z4260 69),Z5402,(R u121 Z2121 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z2237 u108 108),(R u69 Z4292 69),Z5416⟩,⟨(R (R (R Z805 u72 72) u79 79) u96 96),Z2659,Z4742,Z5866⟩,⟨Z1197,(R u121 Z2956 121),Z4927,(R Z7248 u28 28)⟩,⟨Z1718,Z3547,Z5225,(R Z7753 u28 28)⟩⟩,⟨⟨(R Z270 u5 5),(R u44 (R u36 Z2260 36) 44),(R u69 Z4404 69),(R Z5519 u96 96)⟩,⟨(R (R (R Z969 u67 67) u81 81) u87 87),(R u36 Z2683 36),Z4790,(R Z6772 u77 77)⟩,⟨Z1370,(R u121 Z3055 121),Z4946,Z7513⟩,⟨(R u36 Z1822 36),Z3803,Z5274,(R u36 Z1822 36)⟩⟩,⟨⟨(R u74 (R (R Z490 u66 66) u73 73) 74),(R (R Z2451 u79 79) u103 103),(R u69 Z4536 69),(R Z5611 u96 96)⟩,⟨(R u84 Z1019 84),(R (R (R Z2767 u85 85) u118 118) u125 125),(R Z4828 u96 96),(R Z6828 u85 85)⟩,⟨(R u84 Z1440 84),(R u128 (R u126 Z3293 126) 128),(R Z4980 u96 96),(R Z7596 u28 28)⟩,⟨Z1879,Z3866,Z5334,Z1879⟩⟩,⟨⟨Z609,(R u121 Z2538 121),(R u69 Z4692 69),(R Z5639 u96 96)⟩,⟨Z1082,Z2878,Z4870,Z6868⟩,⟨(R u62 (R u30 Z1519 30) 62),Z3390,Z5193,(R Z7668 u85 85)⟩,⟨(R u36 Z2042 36),(R u69 Z4196 69),Z5374,(R u36 Z2042 36)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u44 (R u36 Z2244 36) 44),(R u69 Z4316 69),(R Z5436 u96 96)⟩,⟨(R u1 Z817 1),Z2664,Z4749,Z5871⟩,⟨(R (R (R Z1232 u72 72) u87 87) u96 96),(R u121 Z2963 121),Z4932,(R Z7331 u77 77)⟩,⟨Z1755,Z3668,(R Z5240 u96 96),(R Z7785 u101 101)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z2316 u46 46) u61 61),(R u69 Z4420 69),Z5544⟩,⟨(R u84 Z1000 84),(R u84 Z2699 84),Z4796,Z6799⟩,⟨Z1389,Z3071,Z4950,(R Z7571 u85 85)⟩,⟨(R u44 (R u36 Z1826 36) 44),Z3827,Z5297,(R u44 (R u36 Z1826 36) 44)⟩⟩,⟨⟨(R (R (R Z540 u67 67) u73 73) u79 79),(R u44 Z2461 44),(R u69 Z4632 69),(R Z5616 u96 96)⟩,⟨Z1032,Z2826,(R Z4834 u96 96),(R Z6843 u28 28)⟩,⟨(R (R (R Z1496 u77 77) u94 94) u125 125),(R u128 (R Z3315 u96 96) 128),(R Z4984 u96 96),(R Z7622 u101 101)⟩,⟨Z1924,Z3881,(R Z5344 u96 96),Z1924⟩⟩,⟨⟨Z652,(R (R Z2582 u54 54) u58 58),(R u69 Z4708 69),(R Z5646 u96 96)⟩,⟨(R (R (R Z1124 u85 85) u94 94) u118 118),(R (R Z2899 u54 54) u64 64),Z4883,(R Z6964 u70 70)⟩,⟨Z1557,Z3446,Z5198,(R Z7692 u28 28)⟩,⟨(R (R Z2080 u72 72) u103 103),(R u69 Z4228 69),Z5380,(R (R Z2080 u72 72) u103 103)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u44 (R u36 Z2251 36) 44),(R u69 Z4368 69),Z5500⟩,⟨(R u84 Z901 84),Z2668,Z4777,(R (R Z6719 u70 70) u85 85)⟩,⟨(R u121 Z1268 121),(R u57 Z3021 57),Z4936,(R Z7413 u28 28)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u100 100),Z3739,(R Z5244 u96 96),Z7810⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z2347 u77 77) u101 101) u125 125),(R Z4441 u96 96),(R Z5598 u96 96)⟩,⟨(R u84 Z1006 84),(R u84 Z2710 84),Z4803,Z6811⟩,⟨(R u84 Z1422 84),Z3211,(R Z4966 u96 96),Z7587⟩,⟨(R u36 Z1830 36),Z3833,(R Z5314 u96 96),(R u36 Z1830 36)⟩⟩,⟨⟨(R u44 Z555 44),(R u128 Z2490 128),(R u69 Z4652 69),(R Z5624 u96 96)⟩,⟨(R Z1046 u5 5),Z2852,Z4850,Z6855⟩,⟨(R u62 (R u30 Z1504 30) 62),Z3353,(R Z4988 u96 96),(R Z7634 u85 85)⟩,⟨(R (R (R (R Z1975 u70 70) u101 101) u110 110) u118 118),(R u69 Z3966 69),(R Z5348 u96 96),(R (R (R (R Z1975 u70 70) u101 101) u110 110) u118 118)⟩⟩,⟨⟨(R u7 Z714 7),Z2619,(R u69 Z4724 69),(R Z5652 u96 96)⟩,⟨(R u7 Z1132 7),(R u128 Z2921 128),Z4887,(R (R Z6975 u70 70) u85 85)⟩,⟨Z1592,Z3500,Z5205,(R Z7734 u28 28)⟩,⟨(R u57 Z2102 57),(R u69 Z4244 69),Z5397,(R u57 Z2102 57)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R u44 (R u36 Z2256 36) 44),(R u69 Z4388 69),(R Z5512 u96 96)⟩,⟨(R (R Z915 u66 66) u81 81),(R u36 Z2674 36),Z4784,Z6755⟩,⟨(R u74 Z1328 74),(R u57 Z3032 57),Z4941,(R Z7491 u28 28)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u100 100),Z3776,Z5263,Z7831⟩⟩,⟨⟨(R u74 Z482 74),Z2413,(R (R u69 Z4460 69) u96 96),(R Z5605 u96 96)⟩,⟨(R u84 Z1010 84),(R (R Z2740 u54 54) u61 61),Z4819,(R (R Z6819 u28 28) u85 85)⟩,⟨Z1430,(R u128 Z3246 128),Z4973,(R (R Z7591 u28 28) u101 101)⟩,⟨(R u44 (R u36 Z1835 36) 44),Z3859,Z5329,(R u44 (R u36 Z1835 36) 44)⟩⟩,⟨⟨(R u74 Z575 74),(R u57 Z2509 57),(R u69 Z4676 69),(R Z5634 u96 96)⟩,⟨Z1077,(R (R Z2874 u87 87) u103 103),Z4865,(R Z6863 u101 101)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z3376,Z5011,(R Z7653 u85 85)⟩,⟨(R u7 Z1990 7),(R u69 Z4044 69),Z5363,(R u7 Z1990 7)⟩⟩,⟨⟨Z758,Z2634,Z4735,Z5773⟩,⟨(R u7 Z1145 7),(R u57 Z2945 57),Z4922,(R (R Z6996 u28 28) u70 70)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),Z3521,Z5212,(R Z7746 u28 28)⟩,⟨(R (R (R Z2161 u10 10) u46 46) u58 58),Z4273,Z5405,(R (R (R Z2161 u10 10) u46 46) u58 58)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12275 ok12275)
