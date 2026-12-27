import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s34303 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3228009) (lf 8560009900915381501960) (lf 155653)) (node (lf 55528357437477) (lf 1080990363466727526) (lf 7231916398394055458848) (lf 55528357437477)) (node (lf 98531217821735768226848774) (lf 1035922479141044268) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407143297191) (lf 8634040102376557953088) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1138699) (lf 819747500486737960) (lf 8560289124092278980616) (lf 1138699)) (node (lf 128104984289445) (lf 7822284264148849655836) (lf 7453367402570055188518) (lf 128104984289445)) (node (lf 7449747535) (lf 8412670159695316156468) (lf 7449747535) (lf 7449747535)) (node (lf 1080992568731861164) (lf 1080989262411497544) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 1543675923) (lf 864791193341919286) (lf 720657308400746516) (lf 1543675923)) (node (lf 91880723694654925561987088) (lf 9150395800859894513704) (lf 999907975236206654) (lf 91880723694654925561987088)) (node (lf 12617996333166656798742) (lf 918834384642572342) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 16712007896) (lf 9150621005030519259220) (lf 16712007896) (lf 16712007896))) (node (node (lf 837756402579759242) (lf 126452897726536) (lf 891795194289569814) (lf 837756402579759242)) (node (lf 1414164371814629418) (lf 9150593959243499175976) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 69825364451415) (lf 7527136375461634375738) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211569) (lf 8855491123045232099428) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1335431) (lf 3457393) (lf 7674593206973476683784) (lf 1335431)) (node (lf 8412526040113757855906) (lf 6641584557038233780252) (lf 8781532972581023940640) (lf 8412526040113757855906)) (node (lf 44535120453641) (lf 819754093060210740) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129454227497) (lf 9150611986836148224064) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 81000834017453136398098442) (lf 1080956277062172679) (lf 8191020978444014092300) (lf 81000834017453136398098442)) (node (lf 90068884532267570048622602) (lf 8412634117704157593628) (lf 8191327237512327004198) (lf 90068884532267570048622602)) (node (lf 16040845519) (lf 1035926877187555380) (lf 16040845519) (lf 16040845519)) (node (lf 140203907735787) (lf 8855392030659290234956) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 99516339626117) (lf 1035927976698888199) (lf 8560181044298291658772) (lf 99516339626117)) (node (lf 8855301943827497320616) (lf 9371783751342576058408) (lf 8560181070686570725444) (lf 8855301943827497320616)) (node (lf 5973401685) (lf 8486421108292781178934) (lf 5973401685) (lf 5973401685)) (node (lf 3482023) (lf 8855446079352376918102) (lf 3482023) (lf 3482023))) (node (node (lf 86321998758028) (lf 1080976070084001868) (lf 8781541974282720559126) (lf 86321998758028)) (node (lf 96114251522628260181950494) (lf 7896017206044386557996) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1144036915261587614) (lf 9371864826031473524794) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3522881) (lf 630578718783406088) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630618117) (lf 3416479) (lf 8560081958509419560968) (lf 4630618117)) (node (lf 127005875314855) (lf 7527082315773431414812) (lf 7674593222366639472676) (lf 127005875314855)) (node (lf 99135754527527676485861384) (lf 7822284277342989189172) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132506789404841) (lf 1053954470104891464) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1302667) (lf 1053936880133685292) (lf 765688906628022284) (lf 1302667)) (node (lf 1351106279510409228) (lf 1144000075715526684) (lf 8560172049193664806954) (lf 1351106279510409228)) (node (lf 132506252353743) (lf 8634112153373526245428) (lf 132506252353743) (lf 132506252353743)) (node (lf 1657386792662138960) (lf 8855446073854818779212) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 963857191810515078) (lf 1026922978950807610) (lf 7231844335302459260950) (lf 963857191810515078)) (node (lf 1499191) (lf 1008898681950765096) (lf 8781650087062056714310) (lf 1499191)) (node (lf 8120901705) (lf 8412679167994082541622) (lf 8120901705) (lf 8120901705)) (node (lf 3326223) (lf 1035953265466703962) (lf 3326223) (lf 3326223))) (node (node (lf 10671579287) (lf 1035945571099918422) (lf 6272640667264605274138) (lf 10671579287)) (node (lf 6644359235) (lf 9150404810258172526636) (lf 6644359235) (lf 6644359235)) (node (lf 123709555343520) (lf 8855473085556978401338) (lf 123709555343520) (lf 123709555343520)) (node (lf 3342667) (lf 7674512142180183867400) (lf 3342667) (lf 3342667)))) (node (node (node (lf 319495) (lf 85771235688476) (lf 7674737322161552801800) (lf 319495)) (node (lf 3288670245) (lf 819740900128636956) (lf 765703200279183398) (lf 3288670245)) (node (lf 44535388921869) (lf 1035926877187407924) (lf 44535388921869) (lf 44535388921869)) (node (lf 1630363545428901930) (lf 1053959967663112264) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 3288473609) (lf 98965375369268) (lf 8781587004781436207116) (lf 3288473609)) (node (lf 4228243495) (lf 7084324435803647606824) (lf 8560172052492199690288) (lf 4228243495)) (node (lf 119311307415701) (lf 8633913996089433210934) (lf 119311307415701) (lf 119311307415701)) (node (lf 203416228479026) (lf 1053958868151517268) (lf 203416228479026) (lf 203416228479026))) (node (node (lf 729109) (lf 1053947875249963072) (lf 7453232285785140805654) (lf 729109)) (node (lf 450601) (lf 8412670153098246389800) (lf 450601) (lf 450601)) (node (lf 745549) (lf 9150593966940080570422) (lf 745549) (lf 745549)) (node (lf 3162407) (lf 8634103170363527299168) (lf 3162407) (lf 3162407))) (node (node (lf 864779649745649808) (lf 139647305891930) (lf 7453376403172240179226) (lf 864779649745649808)) (node (lf 125908377182403) (lf 918828888023990316) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029942616135) (lf 918839883140268096) (lf 61029942616135) (lf 61029942616135)) (node (lf 3178845) (lf 6125012661583527231496) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 286731) (lf 3391851) (lf 738665109840494600) (lf 286731)) (node (lf 88255274378863047984037892) (lf 1117019159478976523) (lf 7969786161343779700768) (lf 88255274378863047984037892)) (node (lf 127008023109831) (lf 1144008871808548908) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129454243941) (lf 1008911876090445888) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 614411) (lf 92363808899083) (lf 5682263784414951669772) (lf 614411)) (node (lf 1044931881915957412) (lf 8486367050803601473564) (lf 7453376409769309945894) (lf 1044931881915957412)) (node (lf 6375989319) (lf 9150539922645040398388) (lf 6375989319) (lf 6375989319)) (node (lf 62129856929839) (lf 1117019159478976584) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10403094675) (lf 918834388602028086) (lf 7453223277486374420500) (lf 10403094675)) (node (lf 106114751783085) (lf 819747495990444072) (lf 999910174259494974) (lf 106114751783085)) (node (lf 14564384967) (lf 1008906378532159542) (lf 14564384967) (lf 14564384967)) (node (lf 210015244632126) (lf 9371999948313946046548) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 18143888236565) (lf 128652189450312) (lf 999881586957074454) (lf 18143888236565)) (node (lf 12550750362) (lf 8634112146776456478760) (lf 12550750362) (lf 12550750362)) (node (lf 105785658228184424664121374) (lf 8486367067296275890234) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3326257) (lf 8855491124144743727206) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1597579) (lf 3424627) (lf 8781397851398063046664) (lf 1597579)) (node (lf 8412526040113757855876) (lf 8264898035527627112476) (lf 8560181050895361425440) (lf 8412526040113757855876)) (node (lf 48933703852101) (lf 819754094268170292) (lf 48933703852101) (lf 48933703852101)) (node (lf 66528037642313) (lf 9150620994035402981440) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7527046286980976582794) (lf 1116985075625295912) (lf 7453160222693544607756) (lf 7527046286980976582794)) (node (lf 6862972516324592599178) (lf 954848888949997596) (lf 8781695105466144456742) (lf 6862972516324592599178)) (node (lf 62127843434569) (lf 1144013269855060020) (lf 62127843434569) (lf 62127843434569)) (node (lf 131407411994799) (lf 8265105227498765598796) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 810733704834072708) (lf 1053942377691824182) (lf 8191327227616722354196) (lf 810733704834072708)) (node (lf 8855301943827363070096) (lf 7896071247040891846696) (lf 8560226106682844512324) (lf 8855301943827363070096)) (node (lf 66526426882121) (lf 9371864823832450269238) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227913) (lf 9150621006130030886998) (lf 3227913) (lf 3227913))) (node (node (lf 2214846487) (lf 1008922873824018516) (lf 8191291199919214952470) (lf 2214846487)) (node (lf 35738356162593) (lf 9371756731943835041836) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332689952801) (lf 8412670162993851039802) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227973) (lf 7674476113383164837896) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10000343173) (lf 3441023) (lf 909801896486092808) (lf 10000343173)) (node (lf 8486322024707362447494) (lf 8412526031313100505116) (lf 8560054952304818077732) (lf 8486322024707362447494)) (node (lf 99740291179273090748661770) (lf 8412580087702768582708) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136904835899561) (lf 963886874261880904) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1433735) (lf 819754097288069172) (lf 7453277316283856453644) (lf 1433735)) (node (lf 97318390243469) (lf 8855446047466539712540) (lf 7969903260431649685546) (lf 97318390243469)) (node (lf 132506252353681) (lf 8855491096656953032756) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175194321) (lf 9150639015030982262860) (lf 16175194321) (lf 16175194321))) (node (node (lf 1543675913) (lf 1116994971498381370) (lf 8191075027137100775446) (lf 1543675913)) (node (lf 3691307031) (lf 1080956277062434856) (lf 8560289160376162697290) (lf 3691307031)) (node (lf 1117015867454570708) (lf 9371909859828724056118) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3293463) (lf 1144039658134208602) (lf 3293463) (lf 3293463))) (node (node (lf 4362346525) (lf 1117010364392734806) (lf 8191102050933888303130) (lf 4362346525)) (node (lf 111063963566275) (lf 9371783753541599313964) (lf 111063963566275) (lf 111063963566275)) (node (lf 1876069) (lf 918839882200711232) (lf 1876069) (lf 1876069)) (node (lf 3293521) (lf 6051207670890045292552) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1368199) (lf 85771235835932) (lf 8781541966586139164680) (lf 1368199)) (node (lf 7046766629) (lf 8855256896282189807644) (lf 8560054953404329705510) (lf 7046766629)) (node (lf 14027432139) (lf 1144013269854912564) (lf 14027432139) (lf 14027432139)) (node (lf 131407411765419) (lf 125351037190216) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 5436219409) (lf 1035926877187244043) (lf 5903633724897170210836) (lf 5436219409)) (node (lf 11879702695) (lf 9150359772062875484200) (lf 7969930285327948841008) (lf 11879702695)) (node (lf 14295793812) (lf 864791188845625398) (lf 14295793812) (lf 14295793812)) (node (lf 2039991) (lf 8412724220483030745172) (lf 2039991) (lf 2039991))) (node (node (lf 729097) (lf 1144019867797536832) (lf 8781397859094644441110) (lf 729097)) (node (lf 532533) (lf 9150539916047970631720) (lf 532533) (lf 532533)) (node (lf 794653) (lf 8855464076158700388406) (lf 794653) (lf 794653)) (node (lf 3309863) (lf 8634112177562782056544) (lf 3309863) (lf 3309863))) (node (node (lf 1008911880453079184) (lf 1080987064931844192) (lf 8191264180520473935898) (lf 1008911880453079184)) (node (lf 954875284410613892) (lf 954857685043019820) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 61029808136231) (lf 9371864829330008408128) (lf 61029808136231) (lf 61029808136231)) (node (lf 3514795) (lf 7674539163777948139528) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162479) (lf 7969732104954111623176) (lf 77978150488493595035746308)) (node (lf 125906229436579) (lf 1080992562758418538) (lf 936836688792502304) (lf 125906229436579)) (node (lf 1035945575865442438) (lf 9150593961442522431532) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 66528037642343) (lf 1116998268757950528) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1663115) (lf 963862688294420520) (lf 6272559594774731063308) (lf 1663115)) (node (lf 1400875) (lf 954848888547246108) (lf 7969903258232626429990) (lf 1400875)) (node (lf 14027448519) (lf 8412679166894570913844) (lf 14027448519) (lf 14027448519)) (node (lf 69826438324327) (lf 1144042956669141064) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1946329107) (lf 963870384875814966) (lf 7453277320681902964756) (lf 1946329107)) (node (lf 106114751766697) (lf 819747497198403624) (lf 1044949469739221054) (lf 106114751766697)) (node (lf 122609976533143) (lf 1080963973643829302) (lf 122609976533143) (lf 122609976533143)) (node (lf 17114710238) (lf 1026938369496268886) (lf 17114710238) (lf 17114710238))) (node (node (lf 18143888187405) (lf 136348770959432) (lf 7453367393773962166294) (lf 18143888187405)) (node (lf 35738356211743) (lf 9150638995239772962856) (lf 35738356211743) (lf 35738356211743)) (node (lf 123710025162911) (lf 954865381221662778) (lf 123710025162911) (lf 123710025162911)) (node (lf 3522869) (lf 9150666053121420951658) (lf 3522869) (lf 3522869)))) (node (node (node (lf 7158066364012550996100) (lf 3375481) (lf 7674611221371986198536) (lf 7158066364012550996100)) (node (lf 88858040197222780681601030) (lf 774704902646890524) (lf 8191264183819008819232) (lf 88858040197222780681601030)) (node (lf 48933166948361) (lf 8633895980591412068404) (lf 48933166948361) (lf 48933166948361)) (node (lf 108807751488355205487820872) (lf 9150666030031676768320) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 647185) (lf 819749699241558060) (lf 6272586616372495335436) (lf 647185)) (node (lf 8633913991695749628042) (lf 8855392004271011168284) (lf 8781442906086034505770) (lf 8633913991695749628042)) (node (lf 62128917192781) (lf 8855446060660679245876) (lf 62128917192781) (lf 62128917192781)) (node (lf 9372026984762365821102) (lf 1035940071327088716) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 954862087519248516) (lf 1116992772475125814) (lf 7453178242589612261398) (lf 954862087519248516)) (node (lf 3959873587) (lf 8486367057400671240232) (lf 8781560015069509140550) (lf 3959873587)) (node (lf 66526963769429) (lf 8412670160794827784246) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244301) (lf 9372026971011221946454) (lf 3244301) (lf 3244301))) (node (node (lf 4228112411) (lf 1080980467862077524) (lf 8781623039076013375510) (lf 4228112411)) (node (lf 1581232) (lf 7822239236948668891180) (lf 1581232) (lf 1581232)) (node (lf 123710025179345) (lf 9150548933142830039098) (lf 123710025179345) (lf 123710025179345)) (node (lf 3260743) (lf 5903624711100845686792) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074117765) (lf 100064618266635) (lf 1044909887320473608) (lf 11074117765)) (node (lf 2751782949) (lf 9150395794262824747036) (lf 8781442902787499622436) (lf 2751782949)) (node (lf 129206509461699) (lf 9150449850652492824628) (lf 129206509461699) (lf 129206509461699)) (node (lf 1080992019110461608) (lf 1053958868151468104) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1695919) (lf 98965106786356) (lf 882782497342472204) (lf 1695919)) (node (lf 1433647) (lf 9150611967044938924060) (lf 8560226092389193351210) (lf 1433647)) (node (lf 1080987069898670224) (lf 9372026952319524274228) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16175145169) (lf 8412679184486756958292) (lf 16175145169) (lf 16175145169))) (node (node (lf 5972959255) (lf 963875882433953856) (lf 7305649325995941199894) (lf 5972959255)) (node (lf 12282282134) (lf 8265060171711282511912) (lf 8560262142076933308496) (lf 12282282134)) (node (lf 136354476007636) (lf 1053942375477100598) (lf 136354476007636) (lf 136354476007636)) (node (lf 3244315) (lf 1144040757645852762) (lf 3244315) (lf 3244315))) (node (node (lf 6510092321) (lf 123154631229530) (lf 8781415875692177211418) (lf 6510092321)) (node (lf 46734412161093) (lf 7896071249239915102252) (lf 46734412161093) (lf 46734412161093)) (node (lf 1603336999258325028) (lf 1008911876090298432) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3473749) (lf 7231799291609604079624) (lf 3473749) (lf 3473749)))) (node (node (node (lf 79791760605864921497911300) (lf 1053928084040663068) (lf 8560199052099731406856) (lf 79791760605864921497911300)) (node (lf 7046766601) (lf 7527109337371195686940) (lf 8560081975002093977638) (lf 7046766601)) (node (lf 114912724033677) (lf 8486421107193269551156) (lf 114912724033677) (lf 114912724033677)) (node (lf 1925325) (lf 136347495645256) (lf 1925325) (lf 1925325))) (node (node (lf 14026940557) (lf 1116991672695062580) (lf 7453160227091591118868) (lf 14026940557)) (node (lf 16040452263) (lf 7822230227550390878248) (lf 909834881834975294) (lf 16040452263)) (node (lf 52232775720983) (lf 864791190053584950) (lf 52232775720983) (lf 52232775720983)) (node (lf 1892567) (lf 9150593983432754987092) (lf 1892567) (lf 1892567))) (node (node (lf 85232590831888008332066826) (lf 117656804573256) (lf 8560054944608236683286) (lf 85232590831888008332066826)) (node (lf 991285) (lf 1008898681950912552) (lf 991285) (lf 991285)) (node (lf 12839366270349736509468) (lf 9150620988537844842550) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 3244331) (lf 8855491120846208843872) (lf 3244331) (lf 3244331))) (node (node (lf 2885984291) (lf 1144037459983581280) (lf 8781695098869074690074) (lf 2885984291)) (node (lf 1630279) (lf 8855392013067104190508) (lf 1630279) (lf 1630279)) (node (lf 13208364209916567142438) (lf 8412670166292385923136) (lf 13208364209916567142438) (lf 13208364209916567142438)) (node (lf 3457381) (lf 6493974564656153624584) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1335429) (lf 3309935) (lf 747672309095251976) (lf 1335429)) (node (lf 125906229469349) (lf 1117024658312331376) (lf 1071944679626883104) (lf 125906229469349)) (node (lf 57729259987013) (lf 9150666019036560490540) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500754985) (lf 9371954901322555981888) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 42334217805837) (lf 1026913083077722152) (lf 7305577262904345001996) (lf 42334217805837)) (node (lf 58827831894059) (lf 1116978477548503068) (lf 7969930279830390702118) (lf 58827831894059)) (node (lf 14966972619) (lf 9150548929844295155764) (lf 14966972619) (lf 14966972619)) (node (lf 69826438291503) (lf 954875277229064268) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 83418980840616371454885892) (lf 1008906381149601846) (lf 7969876226739257507860) (lf 83418980840616371454885892)) (node (lf 106114751733905) (lf 8855256902879259574312) (lf 1071978764487606334) (lf 106114751733905)) (node (lf 1777753) (lf 7896125297933001785398) (lf 1777753) (lf 1777753)) (node (lf 3227907) (lf 1117010363385856086) (lf 3227907) (lf 3227907))) (node (node (lf 88521223348365) (lf 112159514902604) (lf 7674737329858134196246) (lf 88521223348365)) (node (lf 69823216705583) (lf 6715425585324827770924) (lf 69823216705583) (lf 69823216705583)) (node (lf 1008928926440472734) (lf 1144016568389795898) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3244351) (lf 5534653800828964536328) (lf 3244351) (lf 3244351)))) (node (node (node (lf 2483101701) (lf 3473785) (lf 792708305369038856) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 9150359765465805717532) (lf 8560289137286418513952) (lf 88859811120685952352403462)) (node (lf 57729796874249) (lf 7084387492795500675124) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807751488355205487591464) (lf 112156226453576) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1187975) (lf 94567328710700) (lf 738667308863750156) (lf 1187975)) (node (lf 24741897609229) (lf 1035913683048022044) (lf 972870983906476074) (lf 24741897609229)) (node (lf 101553901283135817486237712) (lf 8634103146174271488052) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129856913489) (lf 1144026463994593356) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5838921751) (lf 102263910105146) (lf 8781343815899115896854) (lf 5838921751)) (node (lf 1482916) (lf 918826688061177896) (lf 8191327255104513048646) (lf 1482916)) (node (lf 8120901717) (lf 9150539923744552026166) (lf 8120901717) (lf 8120901717)) (node (lf 3211535) (lf 1053965465221333082) (lf 3211535) (lf 3211535))) (node (node (lf 6375858207) (lf 117657073041494) (lf 6272613645666841002010) (lf 6375858207)) (node (lf 1597507) (lf 8412535047308448284716) (lf 1597507) (lf 1597507)) (node (lf 123709958062288) (lf 8412724206189379584058) (lf 123709958062288) (lf 123709958062288)) (node (lf 3162443) (lf 666607515802435592) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221798021) (lf 819740903148535836) (lf 7674728314962298044424) (lf 13221798021)) (node (lf 57727649128487) (lf 819740898920677404) (lf 7674737337554715590692) (lf 57727649128487)) (node (lf 1053954476615417994) (lf 963869282075738164) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1925227) (lf 117653784674376) (lf 1925227) (lf 1925227))) (node (node (lf 2214731789) (lf 954862086109429812) (lf 8560172032700990390284) (lf 2214731789)) (node (lf 7449485359) (lf 9150666010240467468316) (lf 891809487940730928) (lf 7449485359)) (node (lf 6107619411) (lf 7822257256844736544822) (lf 6107619411) (lf 6107619411)) (node (lf 1085498367650955440) (lf 9371909876321398472788) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 2214764553) (lf 1008911878707740736) (lf 6494001593950499291158) (lf 2214764553)) (node (lf 8120623157) (lf 9150503887250951602216) (lf 8560289168072744091736) (lf 8120623157)) (node (lf 52232909840411) (lf 8412724203990356328502) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277089) (lf 1117024657037197402) (lf 3277089) (lf 3277089))) (node (node (lf 106113677893777) (lf 131950724382810) (lf 909811792090742810) (lf 106113677893777)) (node (lf 55531042086981) (lf 9371810775139363586092) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108474179749) (lf 1080969471201968192) (lf 128108474179749) (lf 128108474179749)) (node (lf 3424599) (lf 7969669054559328321544) (lf 3424599) (lf 3424599)))) (node (node (node (lf 756683911430455428) (lf 774711504212951080) (lf 8781587002582412951560) (lf 756683911430455428)) (node (lf 97318121824393) (lf 8855274910680699322396) (lf 999890383050096678) (lf 97318121824393)) (node (lf 1695823) (lf 9371864822732938641460) (lf 1695823) (lf 1695823)) (node (lf 1974445) (lf 1117015860944044104) (lf 1974445) (lf 1974445))) (node (node (lf 11879587985) (lf 837769595577647158) (lf 8781325800401094754324) (lf 11879587985)) (node (lf 62125695672361) (lf 8412526037910170271784) (lf 1071964470836232254) (lf 62125695672361)) (node (lf 52232641372183) (lf 8633941017687197483062) (lf 52232641372183) (lf 52232641372183)) (node (lf 2039929) (lf 9150611997831264501844) (lf 2039929) (lf 2039929))) (node (node (lf 102815008792731) (lf 123154362794056) (lf 7969786155846221561878) (lf 102815008792731)) (node (lf 991273) (lf 1116985074618417192) (lf 991273) (lf 991273)) (node (lf 69825498701911) (lf 9150666024534118629430) (lf 69825498701911) (lf 69825498701911)) (node (lf 3391789) (lf 9372026976508780085344) (lf 3391789) (lf 3391789))) (node (node (lf 11476983971) (lf 1117018060974129252) (lf 7969741125347505913888) (lf 11476983971)) (node (lf 56630687883331) (lf 8265105209906579554348) (lf 56630687883331) (lf 56630687883331)) (node (lf 15638257863) (lf 9150539929242110165056) (lf 15638257863) (lf 15638257863)) (node (lf 3408231) (lf 7453205256490795139080) (lf 3408231) (lf 3408231)))))) (node (node (node (node (node (lf 286725) (lf 3309929) (lf 8781370829800298774536) (lf 286725)) (node (lf 55528894308389) (lf 1080990361923141643) (lf 7305703374689027883040) (lf 55528894308389)) (node (lf 98531217821735768159698950) (lf 1053936877918961708) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15503777959) (lf 8855401031261475225664) (lf 15503777959) (lf 15503777959))) (node (node (lf 106507) (lf 837761898996252712) (lf 8781650052977196253192) (lf 106507)) (node (lf 128104447385737) (lf 864776896402423836) (lf 7674728331454972461094) (lf 128104447385737)) (node (lf 5302214727) (lf 8486457135990288580660) (lf 5302214727) (lf 5302214727)) (node (lf 1957999) (lf 1117018059967332424) (lf 1957999) (lf 1957999))) (node (node (lf 1812111379) (lf 100064618414134) (lf 7453205263087864905748) (lf 1812111379)) (node (lf 91882494649641645491191848) (lf 9371756729744811786280) (lf 1044943972181000254) (lf 91882494649641645491191848)) (node (lf 122610110881991) (lf 954863182198407222) (lf 122610110881991) (lf 122610110881991)) (node (lf 2089087) (lf 9371981933915436531796) (lf 2089087) (lf 2089087))) (node (node (lf 837755303000948874) (lf 126450682888203) (lf 909809593067487254) (lf 837755303000948874)) (node (lf 1414164371814629402) (lf 8486529186987256873000) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 69825364451407) (lf 7822284280641524072506) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244337) (lf 9150639028225121796196) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597575) (lf 3482023) (lf 7969741112153366380552) (lf 1597575)) (node (lf 8412490009117514285188) (lf 6715371533333206204444) (lf 7453376406470775062560) (lf 8412490009117514285188)) (node (lf 57730333745223) (lf 7527091336166825705524) (lf 57730333745223) (lf 57730333745223)) (node (lf 66527500738633) (lf 9371972915721065496640) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 6346382602072256233604) (lf 1080956278606266408) (lf 8559955859918876213260) (lf 6346382602072256233604)) (node (lf 90068884532267569981440010) (lf 8855355975473992138780) (lf 8560262118987189125158) (lf 90068884532267569981440010)) (node (lf 8781650092566125297862) (lf 1053941275965472820) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203907735783) (lf 9150539935839179931724) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 117108525670533) (lf 1035927978913873974) (lf 7674755343157132083220) (lf 117108525670533)) (node (lf 8855234388183685070992) (lf 864783492264230952) (lf 7674755369545411149892) (lf 8855234388183685070992)) (node (lf 53332287348809) (lf 8633995060882726027318) (lf 53332287348809) (lf 53332287348809)) (node (lf 3514795) (lf 9150593984532266614870) (lf 3514795) (lf 3514795))) (node (node (lf 87971467526284) (lf 1117004866834595916) (lf 7674755344256643710998) (lf 87971467526284)) (node (lf 1581121) (lf 810742496966901804) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 7896161328929044070458) (lf 1843297) (lf 1843297)) (node (lf 3547567) (lf 7231754255613330292744) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483200005) (lf 3359103) (lf 8781442887394336833544) (lf 2483200005)) (node (lf 6715398561535624495238) (lf 7822230220953321111580) (lf 8560036937906308562980) (lf 6715398561535624495238)) (node (lf 1663051) (lf 7896071253637961613364) (lf 1663051) (lf 1663051)) (node (lf 136904835915945) (lf 1080976068271767624) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1433739) (lf 1080958477897957420) (lf 7453250294686092181516) (lf 1433739)) (node (lf 97318390292645) (lf 8412724189696705167388) (lf 7453376411968333201450) (lf 97318390292645)) (node (lf 132506252353741) (lf 8855473082258443518004) (lf 132506252353741) (lf 132506252353741)) (node (lf 1657386792662138928) (lf 9150593979034708475980) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 963870385950048390) (lf 1035930178205564986) (lf 7305631311597431685142) (lf 963870385950048390)) (node (lf 3691405351) (lf 1026913080728682536) (lf 8781695123058330501190) (lf 3691405351)) (node (lf 123709622509781) (lf 8486466144289054965814) (lf 123709622509781) (lf 123709622509781)) (node (lf 3227925) (lf 1053967664244621402) (lf 3227925) (lf 3227925))) (node (node (lf 14966579355) (lf 1035945568885194763) (lf 747682204699901978) (lf 14966579355)) (node (lf 13356277955) (lf 9371765739143089799212) (lf 13356277955) (lf 13356277955)) (node (lf 6913040483) (lf 9150620990736868098106) (lf 6913040483) (lf 6913040483)) (node (lf 3178833) (lf 7969660047360073564168) (lf 3178833) (lf 3178833)))) (node (node (node (lf 581639) (lf 918820095219302428) (lf 7969885227341442498568) (lf 581639)) (node (lf 26940786647049) (lf 8412535038512355262492) (lf 7305676356389798494246) (lf 26940786647049)) (node (lf 42336231399437) (lf 1053941275965325364) (lf 42336231399437) (lf 42336231399437)) (node (lf 1630361895557480490) (lf 1117010363385823304) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 5435957257) (lf 1008905281637974068) (lf 8560262104693537964044) (lf 5435957257)) (node (lf 7449468967) (lf 7822194198753371848744) (lf 7969885249331675054128) (lf 7449468967)) (node (lf 14497259716) (lf 8855274924974350483510) (lf 14497259716) (lf 14497259716)) (node (lf 2089209) (lf 1080980466318393428) (lf 2089209) (lf 2089209))) (node (node (lf 270345) (lf 1080969473014235200) (lf 7969741119849947774998) (lf 270345)) (node (lf 8120623145) (lf 8486457129393218813992) (lf 8120623145) (lf 8120623145)) (node (lf 745501) (lf 9371954895824997842998) (lf 745501) (lf 745501)) (node (lf 3211559) (lf 8855464099248444571744) (lf 3211559) (lf 3211559))) (node (node (lf 1008894837821505680) (lf 1026943869403299936) (lf 8191246166121964421146) (lf 1008894837821505680)) (node (lf 125908377247941) (lf 8265060173910305767468) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029942616103) (lf 8265060184905422045248) (lf 61029942616103) (lf 61029942616103)) (node (lf 3277151) (lf 693629113566707720) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 548875) (lf 3441003) (lf 7231862342004387381256) (lf 548875)) (node (lf 88255274414891845003001860) (lf 1117019160754192486) (lf 8781442900588476366880) (lf 88255274414891845003001860)) (node (lf 963883583311200390) (lf 8412724198492798189612) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 66527500755045) (lf 1026926274868363328) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1155211) (lf 92368305455144) (lf 5903624713299868942348) (lf 1155211)) (node (lf 1044928033423917192) (lf 9150449837458353291292) (lf 7674737338654227218470) (lf 1044928033423917192)) (node (lf 7449731143) (lf 9371900851529957670964) (lf 7449731143) (lf 7449731143)) (node (lf 69826572574823) (lf 1144040757645852744) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10403111059) (lf 918834388870463542) (lf 7969732111551181389844) (lf 10403111059)) (node (lf 106114751783081) (lf 7527091329569755938856) (lf 1044946171204288574) (lf 106114751783081)) (node (lf 119311441649815) (lf 1026920777310076982) (lf 119311441649815) (lf 119311441649815)) (node (lf 210015244501054) (lf 9150666041026793046100) (lf 210015244501054) (lf 210015244501054))) (node (node (lf 18143888236557) (lf 131950455947336) (lf 1044917583901868054) (lf 18143888236557)) (node (lf 12550750362) (lf 8855473075661373751336) (lf 12550750362) (lf 12550750362)) (node (lf 105785658228184424395685918) (lf 8633941019886220738618) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3391797) (lf 9150639029324633423974) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1335443) (lf 3473779) (lf 765686707604766728) (lf 1335443)) (node (lf 1368103) (lf 9150341751067296202780) (lf 8781541979780278698016) (lf 1368103)) (node (lf 57729796874309) (lf 8264961099116549947444) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642281) (lf 9371981922920320254016) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7527046286980775231620) (lf 1116985075893731368) (lf 7674521151578461880332) (lf 7527046286980775231620)) (node (lf 8633859947400709554314) (lf 8265096193911231774748) (lf 792726997066711082) (lf 8633859947400709554314)) (node (lf 62128917192783) (lf 8412724202890844700724) (lf 62128917192783) (lf 62128917192783)) (node (lf 9372026984762366017742) (lf 9150548943038434689100) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 954848892909928580) (lf 1080963975187660854) (lf 6125012669280108625942) (lf 954848892909928580)) (node (lf 3691421747) (lf 864783493472190504) (lf 8560262135479863541828) (lf 3691421747)) (node (lf 5973401673) (lf 7896161326730020814902) (lf 5973401673) (lf 5973401673)) (node (lf 3293449) (lf 9371981935014948159574) (lf 3293449) (lf 3293449))) (node (node (lf 4228128799) (lf 1008922874092453972) (lf 8560226081394077073430) (lf 4228128799)) (node (lf 4362477601) (lf 6863008545114027376684) (lf 4362477601) (lf 4362477601)) (node (lf 6510223393) (lf 8855392020763685584954) (lf 6510223393) (lf 6510223393)) (node (lf 3162439) (lf 8559919828922833928200) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11074084997) (lf 3473791) (lf 936823494652968968) (lf 11074084997)) (node (lf 8486322024707295297670) (lf 8486313007608072929308) (lf 792723698531827748) (lf 8486322024707295297670)) (node (lf 99740291233317385788735498) (lf 8486367063997741006900) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136905372803241) (lf 116554273030216) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1695879) (lf 819754097556504628) (lf 7674638245168773726220) (lf 1695879)) (node (lf 11879686309) (lf 9150593952646429409308) (lf 8191264189316566958122) (lf 11879686309)) (node (lf 1080987069898670284) (lf 9150639001836842729524) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 16175194289) (lf 9150666036628746534988) (lf 16175194289) (lf 16175194289))) (node (node (lf 188437) (lf 1144016569262653498) (lf 8560009908611962896406) (lf 188437)) (node (lf 30239992635415) (lf 1116985074618269736) (lf 8781650089261079969866) (lf 30239992635415)) (node (lf 123159866687700) (lf 1008906378532306998) (lf 123159866687700) (lf 123159866687700)) (node (lf 3490073) (lf 1053968763756265562) (lf 3490073) (lf 3490073))) (node (node (lf 6509830173) (lf 1117010364661170262) (lf 8560036932408750424090) (lf 6509830173)) (node (lf 1613893) (lf 864785691287486508) (lf 1613893) (lf 1613893)) (node (lf 57731139018789) (lf 954868679756546112) (lf 57731139018789) (lf 57731139018789)) (node (lf 3342673) (lf 6124994647185017716744) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1630343) (lf 1026906486276390940) (lf 7674755336560062316552) (lf 1630343)) (node (lf 3288670217) (lf 9150404801462079504412) (lf 8781415882289246978086) (lf 3288670217)) (node (lf 13758980293) (lf 7896125296833490157620) (lf 13758980293) (lf 13758980293)) (node (lf 130857655943338) (lf 126450683035720) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 9731940489) (lf 1035926879670681652) (lf 6124994653782087483412) (lf 9731940489)) (node (lf 16040468655) (lf 6715425583125804515368) (lf 8560226095687728234544) (lf 16040468655)) (node (lf 118761551593620) (lf 7527136373262611120182) (lf 118761551593620) (lf 118761551593620)) (node (lf 2089191) (lf 8486511196778003169364) (lf 2089191) (lf 2089191))) (node (node (lf 10330573015638220111880) (lf 112159246352456) (lf 765694404186161174) (lf 10330573015638220111880)) (node (lf 8120705077) (lf 8265105207707556298792) (lf 8120705077) (lf 8120705077)) (node (lf 696397) (lf 9371972910223507357750) (lf 696397) (lf 696397)) (node (lf 3326247) (lf 8855473106447699329120) (lf 3326247) (lf 3326247))) (node (node (lf 1008911880453062800) (lf 1117015861950873696) (lf 8560199061995336056858) (lf 1008911880453062800)) (node (lf 1026932878448541828) (lf 8265096202707324796972) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13208364209916567371846) (lf 7896161332227578953792) (lf 13208364209916567371846) (lf 13208364209916567371846)) (node (lf 3375461) (lf 8559982879317617229832) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1106053) (lf 3244399) (lf 8560027915313891016712) (lf 1106053)) (node (lf 99517413531813) (lf 1117021359777448042) (lf 972865486348337184) (lf 99517413531813)) (node (lf 8486466157489704943750) (lf 9371954890327439704108) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129454243913) (lf 1144019866924826688) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1155085) (lf 963862688562855976) (lf 6493920523659648335884) (lf 1155085)) (node (lf 32438747504683) (lf 85767947354140) (lf 8191264187117543702566) (lf 32438747504683)) (node (lf 14966989007) (lf 8486466143189543338036) (lf 14966989007) (lf 14966989007)) (node (lf 61030076833871) (lf 1117024657037197384) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 3557007381) (lf 963870385144250422) (lf 909808493555859476) (lf 3557007381)) (node (lf 132503030833321) (lf 8264961092519480180776) (lf 999917870841004094) (lf 132503030833321)) (node (lf 14967038103) (lf 1116992771199664182) (lf 14967038103) (lf 14967038103)) (node (lf 3162371) (lf 1035945568885227606) (lf 3162371) (lf 3162371))) (node (node (lf 2214830093) (lf 139647037456456) (lf 7674728322658879438870) (lf 2214830093)) (node (lf 69823350956087) (lf 9150666016837537234984) (lf 69823350956087) (lf 69823350956087)) (node (lf 140202833862863) (lf 1035930175722291258) (lf 140202833862863) (lf 140202833862863)) (node (lf 3227961) (lf 9372063010803357253738) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1089541) (lf 3408249) (lf 7969759126551875895304) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 7527046286976412385308) (lf 8560226086891635212320) (lf 88859811084653856798556166)) (node (lf 57729259970569) (lf 8855256909476329340980) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751488355205487820840) (lf 9372062987713613070400) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 385035) (lf 819749699509993516) (lf 7453178237092054122508) (lf 385035)) (node (lf 1417261) (lf 9150539909450900865052) (lf 882798990016888874) (lf 1417261)) (node (lf 62128917192777) (lf 9150593965840568942644) (lf 62128917192777) (lf 62128917192777)) (node (lf 9372026984762097385646) (lf 1053954470105006156) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1237015) (lf 1144014369970962486) (lf 7969687076654419230742) (lf 1237015)) (node (lf 1482805) (lf 8855301938875533361192) (lf 7969930297422576746566) (lf 1482805)) (node (lf 6510288981) (lf 8486457137089800208438) (lf 6510288981) (lf 6510288981)) (node (lf 3260685) (lf 9372062999808240975958) (lf 3260685) (lf 3260685))) (node (node (lf 6375596059) (lf 1080980468130512980) (lf 8560289131788860375062) (lf 6375596059)) (node (lf 1581216) (lf 7896026213243641315372) (lf 1581216) (lf 1581216)) (node (lf 123710025179297) (lf 9371909862027747311674) (lf 123710025179297) (lf 123710025179297)) (node (lf 3293511) (lf 6051198663690790535176) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221601413) (lf 136348770959367) (lf 1071931485487349768) (lf 13221601413)) (node (lf 57727112241189) (lf 9371756723147742019612) (lf 891802890870964260) (lf 57727112241189)) (node (lf 927853687049044106) (lf 9371810779537410097204) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1117020816129425576) (lf 1080980466318344264) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 7600842271574581133446) (lf 98960878764043) (lf 909804095509348364) (lf 7600842271574581133446)) (node (lf 3288719403) (lf 8634112140179386712092) (lf 8560262121186212380714) (lf 3288719403)) (node (lf 1080987069898653840) (lf 9372062981116543303732) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 16175145137) (lf 8634040113371674230868) (lf 16175145137) (lf 16175145137))) (node (node (lf 188425) (lf 963875882702389312) (lf 7453223278585886048278) (lf 188425)) (node (lf 4362526773) (lf 8412634124301227360296) (lf 8560289163674697580624) (lf 4362526773)) (node (lf 6376087627) (lf 1080963973643976758) (lf 6376087627) (lf 6376087627)) (node (lf 3277083) (lf 1080992560946430042) (lf 3277083) (lf 3277083))) (node (node (lf 87046201075363972919820304) (lf 125353654517850) (lf 792718200973688858) (lf 87046201075363972919820304)) (node (lf 55530505183301) (lf 864785692495446060) (lf 55530505183301) (lf 55530505183301)) (node (lf 1603338648727093284) (lf 1026926274868215872) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3490133) (lf 7305586267904576503816) (lf 3490133) (lf 3490133)))) (node (node (node (lf 92918464454789) (lf 1080949681804935196) (lf 7969930263337716285448) (lf 92918464454789)) (node (lf 97318121824421) (lf 7822257242551085383708) (lf 891803990382592038) (lf 97318121824421)) (node (lf 14027432077) (lf 8633995059783214399540) (lf 14027432077) (lf 14027432077)) (node (lf 1925293) (lf 139646433181768) (lf 1925293) (lf 1925293))) (node (node (lf 10805715081) (lf 1116991672963498036) (lf 7674521155976508391444) (lf 10805715081)) (node (lf 1071953480082866342) (lf 7896017203845363302440) (lf 936856480001851454) (lf 1071953480082866342)) (node (lf 48934106488855) (lf 8265006136212335362102) (lf 48934106488855) (lf 48934106488855)) (node (lf 1892535) (lf 9371954912317672259668) (lf 1892535) (lf 1892535))) (node (node (lf 85232590957989897477251082) (lf 117657073008712) (lf 8781415873493153955862) (lf 85232590957989897477251082)) (node (lf 532521) (lf 1026913080728829992) (lf 532521) (lf 532521)) (node (lf 1826911) (lf 9371981917422762115126) (lf 1826911) (lf 1826911)) (node (lf 3260715) (lf 9150639026026098540640) (lf 3260715) (lf 3260715))) (node (node (lf 2886000675) (lf 1035953265466703883) (lf 6125057710773940551712) (lf 2886000675)) (node (lf 56629748359235) (lf 9150539918246993887276) (lf 56629748359235) (lf 56629748359235)) (node (lf 16040927463) (lf 8486457142587358347328) (lf 16040927463) (lf 16040927463)) (node (lf 3506533) (lf 720650711330979848) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1597573) (lf 3375473) (lf 7231871349203642138632) (lf 1597573)) (node (lf 125906229502117) (lf 1144046256076603504) (lf 7305793446681575456800) (lf 125906229502117)) (node (lf 40136939708425) (lf 9372062976718496792620) (lf 40136939708425) (lf 40136939708425)) (node (lf 57731273269289) (lf 8486529200181396406336) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 80999653353768227677749252) (lf 1026913083346157608) (lf 7453151215494289850380) (lf 80999653353768227677749252)) (node (lf 58827831861283) (lf 7822338307344378200092) (lf 8191291208715307974694) (lf 58827831861283)) (node (lf 16040714443) (lf 9371909858729212428340) (lf 16040714443) (lf 16040714443)) (node (lf 110620845065368920025317422) (lf 8265096220299510841420) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 99516339626131) (lf 1008906381418037302) (lf 8560172037099036901396) (lf 99516339626131)) (node (lf 132504104607913) (lf 9150404808059149271080) (lf 1071984262045827134) (lf 132504104607913)) (node (lf 53332287348821) (lf 918834385582129206) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293443) (lf 1144031961552732246) (lf 3293443) (lf 3293443))) (node (node (lf 720662262378037388) (lf 1035940071326973963) (lf 7969885235038023893014) (lf 720662262378037388)) (node (lf 96111964126363120197550110) (lf 7084360466799689891884) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1144037465621446814) (lf 918836584605384762) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3277119) (lf 5682227753418909384712) (lf 3277119) (lf 3277119)))) (node (node (node (lf 4630585349) (lf 3506553) (lf 7305703361494888349704) (lf 4630585349)) (node (lf 127004935774371) (lf 6715425576528734748700) (lf 8781695102167609573408) (lf 127004935774371)) (node (lf 57730333745161) (lf 7896044232040197341236) (lf 57730333745161) (lf 57730333745161)) (node (lf 108807751488355205353373736) (lf 1008918473160097864) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1302673) (lf 94567328858156) (lf 7453223273088327909388) (lf 1302673)) (node (lf 26941055082509) (lf 1053928081825939484) (lf 1044928579018145834) (lf 26941055082509)) (node (lf 101553901350691461298487312) (lf 8855464075059188760628) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 62129856913457) (lf 8412724216084984234060) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 84023517546408279781031942) (lf 918836587893719098) (lf 6051252714582900473878) (lf 84023517546408279781031942)) (node (lf 1482900) (lf 954855485617012776) (lf 8560262136579375169606) (lf 1482900)) (node (lf 66526963769417) (lf 9371900852629469298742) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244303) (lf 1080987063388209242) (lf 3244303) (lf 3244303))) (node (node (lf 10805829787) (lf 1008923973335646294) (lf 7453205266386399789082) (lf 10805829787)) (node (lf 4765294659) (lf 8486322023603420708908) (lf 4765294659) (lf 4765294659)) (node (lf 123709958062240) (lf 8855446063959214129210) (lf 123709958062240) (lf 123709958062240)) (node (lf 3195211) (lf 7231790284410349322248) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1105927) (lf 819740903416971292) (lf 7969876220142187741192) (lf 1105927)) (node (lf 2751782921) (lf 7527091322972686172188) (lf 7969885242734605287460) (lf 2751782921)) (node (lf 1053955576127045770) (lf 98962086887476) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 61030076604459) (lf 1008923970718318664) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 3288473613) (lf 963869285364187188) (lf 7674755338759085572108) (lf 3288473613)) (node (lf 3154468903) (lf 9372026939125384740892) (lf 909823886718648368) (lf 3154468903)) (node (lf 5839151123) (lf 7896044233139708969014) (lf 5839151123) (lf 5839151123)) (node (lf 811091) (lf 1008922871206723668) (lf 811091) (lf 811091))) (node (node (lf 270357) (lf 1026926277485690944) (lf 747680005676646422) (lf 270357)) (node (lf 4362526761) (lf 7896161319033439420456) (lf 8781650096957661364312) (lf 4362526761)) (node (lf 12765570287405265141786) (lf 8486511180285328752694) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3195173) (lf 1144046255204073562) (lf 3195173) (lf 3195173))) (node (node (lf 123705863938193) (lf 136348502523994) (lf 999883785980330010) (lf 123705863938193)) (node (lf 97926090784102505085681668) (lf 954857684640268332) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15369543845) (lf 1116998268757803072) (lf 15369543845) (lf 15369543845)) (node (lf 3473751) (lf 8191029983444245594120) (lf 3473751) (lf 3473751)))) (node (node (node (lf 92368171745412) (lf 810740300963545128) (lf 8191327221019652587528) (lf 92368171745412)) (node (lf 128104984289447) (lf 9371783744745506291740) (lf 1044926379994890278) (lf 128104984289447)) (node (lf 5436465227) (lf 7896161325630509187124) (lf 5436465227) (lf 5436465227)) (node (lf 1876173) (lf 1144037459110920264) (lf 1876173) (lf 1876173))) (node (node (lf 14027071633) (lf 864791188308672519) (lf 6272586620770541846548) (lf 14027071633)) (node (lf 62126769446957) (lf 8486313014205142695976) (lf 909835981346619454) (lf 62126769446957)) (node (lf 12617996333166656897094) (lf 8855301946572114755638) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 8121032793) (lf 9371972926716181774420) (lf 8121032793) (lf 8121032793))) (node (node (lf 102814874558611) (lf 123151745351691) (lf 8560081966206000955414) (lf 102814874558611)) (node (lf 11511308769138041061416) (lf 8412724196293774934056) (lf 11511308769138041061416) (lf 11511308769138041061416)) (node (lf 53332690001951) (lf 9372026953419035902006) (lf 53332690001951) (lf 53332690001951)) (node (lf 3440941) (lf 9372063005305799114848) (lf 3440941) (lf 3440941))) (node (node (lf 1351717) (lf 1117018061242564708) (lf 8560036935707285307424) (lf 1351717)) (node (lf 98530627489893313900199942) (lf 9150548925446248644652) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108608413863) (lf 9371900858127027437632) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424615) (lf 7674566185375712411656) (lf 3424615) (lf 3424615)))))) (node (node (node (node (node (lf 548869) (lf 3342697) (lf 6125057697579801018376) (lf 548869)) (node (lf 55528894341157) (lf 1080990363735162982) (lf 7453277327278972731424) (lf 55528894341157)) (node (lf 127007486173379) (lf 1080958476085837868) (lf 127007486173379) (lf 127007486173379)) (node (lf 1071984270166769830) (lf 9150548936441364922432) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 221195) (lf 864783496760524840) (lf 8781695088973470040072) (lf 221195)) (node (lf 128104984289417) (lf 8265006121918684200988) (lf 7969876236634862157862) (lf 128104984289417)) (node (lf 6375989323) (lf 8634031088580233429044) (lf 6375989323) (lf 6375989323)) (node (lf 62129856929895) (lf 1053968763756265544) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1812127763) (lf 100060390408203) (lf 8560009907512451268628) (lf 1812127763)) (node (lf 91882494582086001678942224) (lf 6863008542915004121128) (lf 936859778536783934) (lf 91882494582086001678942224)) (node (lf 14967054551) (lf 963870381587365942) (lf 14967054551) (lf 14967054551)) (node (lf 69826438225983) (lf 8855491114249139077204) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 837756402512576650) (lf 126453166161992) (lf 936831191234363414) (lf 837756402512576650)) (node (lf 1532074) (lf 8855464068462118993960) (lf 1532074) (lf 1532074)) (node (lf 69825364418639) (lf 7896071256936496496698) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260721) (lf 9150666049822886068324) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1204363) (lf 3359091) (lf 8191102041038283653128) (lf 1204363)) (node (lf 8412526037914533249156) (lf 7084306414808068325404) (lf 7674737335355692335136) (lf 8412526037914533249156)) (node (lf 48933166964745) (lf 7822239241346715402292) (lf 48933166964745) (lf 48933166964745)) (node (lf 66527500738601) (lf 8634112159970596012096) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 7526974222789667537028) (lf 1080956277062172683) (lf 8781316788803793485836) (lf 7526974222789667537028)) (node (lf 102816082649251) (lf 9150503880653881835548) (lf 8560289140584953397286) (lf 102816082649251)) (node (lf 1712209) (lf 1080962874132348980) (lf 1712209) (lf 1712209)) (node (lf 140203773485287) (lf 9371900864724097204300) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 117110136348821) (lf 1035927979182309430) (lf 8781559987581718446100) (lf 117110136348821)) (node (lf 8855301943827497320592) (lf 7527136365566029725736) (lf 8560199085085080240196) (lf 8855301943827497320592)) (node (lf 66526963769431) (lf 8855355989767643299894) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178761) (lf 9150611998930776129622) (lf 3178761) (lf 3178761))) (node (node (lf 1302559) (lf 1117004867103031372) (lf 8191264178321450680342) (lf 1302559)) (node (lf 4362592305) (lf 8264952087519248678956) (lf 4362592305) (lf 4362592305)) (node (lf 6510338129) (lf 954865381624414266) (lf 6510338129) (lf 6510338129)) (node (lf 3178821) (lf 7305541231908302716936) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630814725) (lf 3383707) (lf 882780298319216648) (lf 4630814725)) (node (lf 8486285992611741450374) (lf 7896017197248293535772) (lf 765702100767555620) (lf 8486285992611741450374)) (node (lf 58829979623499) (lf 864790090541957172) (lf 58829979623499) (lf 58829979623499)) (node (lf 136905372803301) (lf 1117004865827602504) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1695883) (lf 1116987274916986924) (lf 8560054939110678544396) (lf 1695883)) (node (lf 11879686315) (lf 8486511165991677591580) (lf 8781541985277836836906) (lf 11879686315)) (node (lf 123709085556881) (lf 9150620987438333214772) (lf 123709085556881) (lf 123709085556881)) (node (lf 1657386792661942320) (lf 9371954907919625748556) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 963870386419851398) (lf 1053944576715079738) (lf 7674566193072293806102) (lf 963870386419851398)) (node (lf 4228309031) (lf 1035920280117641256) (lf 8560226109981379395658) (lf 4228309031)) (node (lf 136903762043093) (lf 8855401025763917086774) (lf 136903762043093) (lf 136903762043093)) (node (lf 3227927) (lf 1080989262411497562) (lf 3227927) (lf 3227927))) (node (node (lf 14966579351) (lf 1053959969877868630) (lf 7305658335394219212826) (lf 14966579351)) (node (lf 13624713411) (lf 7084387488397454164012) (lf 13624713411) (lf 13624713411)) (node (lf 7181475939) (lf 9371981919621785370682) (lf 7181475939) (lf 7181475939)) (node (lf 3211601) (lf 8559955857719852957704) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1122439) (lf 954848891969896476) (lf 8191246156226359771144) (lf 1122439)) (node (lf 57727649128485) (lf 8486322014807327686684) (lf 7453250308979743342630) (lf 57727649128485)) (node (lf 5167996941) (lf 1080962874132201524) (lf 5167996941) (lf 5167996941)) (node (lf 16040943819) (lf 1144031961552699464) (lf 16040943819) (lf 16040943819))) (node (node (lf 3288604689) (lf 1026919680415924276) (lf 8781695091172493295628) (lf 3288604689)) (node (lf 7449600047) (lf 8264916056523206393896) (lf 8560181059691454447664) (lf 7449600047)) (node (lf 14497259668) (lf 9150422830154240180278) (lf 14497259668) (lf 14497259668)) (node (lf 2040039) (lf 1117009263874228308) (lf 2040039) (lf 2040039))) (node (node (lf 5972959241) (lf 1116998269764829248) (lf 8191102048734865047574) (lf 5972959241)) (node (lf 991287) (lf 8634031081983163662376) (lf 991287) (lf 991287)) (node (lf 794709) (lf 8486529194683838267446) (lf 794709) (lf 794709)) (node (lf 3227943) (lf 9150612004428334268512) (lf 3227943) (lf 3227943))) (node (node (lf 1008911880453079196) (lf 1035951068658057312) (lf 7674755346455666966554) (lf 1008911880453079196)) (node (lf 117111747289221) (lf 9150503889449974857772) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731273252903) (lf 8633995066380284166208) (lf 57731273252903) (lf 57731273252903)) (node (lf 3318163) (lf 7305604282303086018568) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 286739) (lf 3457387) (lf 7305649318299359805448) (lf 286739)) (node (lf 99517145063587) (lf 1144040757645852683) (lf 882793492458749984) (lf 99517145063587)) (node (lf 1035941177349128326) (lf 8486511174787770613804) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 57731273498697) (lf 1053947873035239488) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1269899) (lf 918826692020633640) (lf 6051198665889813790732) (lf 1269899)) (node (lf 1044931881915957384) (lf 9371810766343270563868) (lf 8191246172719034187814) (lf 1044931881915957384)) (node (lf 7449862223) (lf 963869282344288308) (lf 7449862223) (lf 7449862223)) (node (lf 62129856897103) (lf 1080992560946430024) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 84672462880915) (lf 954863185621057590) (lf 7453232284685629177876) (lf 84672462880915)) (node (lf 132503030849705) (lf 7822239234749645635624) (lf 1071967769371164734) (lf 132503030849705)) (node (lf 14564384919) (lf 1035927976699035702) (lf 14564384919) (lf 14564384919)) (node (lf 1720444884026638398) (lf 9372026969911710318676) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 15944730714125) (lf 131950724382792) (lf 1071939182068744214) (lf 15944730714125)) (node (lf 35738356244535) (lf 9150620980841263448104) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025162959) (lf 9150449853951027707962) (lf 123710025162959) (lf 123710025162959)) (node (lf 3424565) (lf 9150666050922397696102) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597587) (lf 3506547) (lf 7305676339897124077576) (lf 1597587)) (node (lf 56628540153895) (lf 6641602571436743295004) (lf 7674755349754201849888) (lf 56628540153895)) (node (lf 44535120437257) (lf 8412535051706494795828) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129453998121) (lf 9150639008433912496192) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 253969) (lf 1144006673658003496) (lf 7969669056758351577100) (lf 253969)) (node (lf 8633913991695816810634) (lf 8412670146501176623132) (lf 7453277332776530870314) (lf 8633913991695816810634)) (node (lf 53331750395977) (lf 8486511179185817124916) (lf 53331750395977) (lf 53331750395977)) (node (lf 9372026984762366017710) (lf 1008918473160212556) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 954862087519248530) (lf 1080963975456096310) (lf 6272586621870053474326) (lf 954862087519248530)) (node (lf 3959857203) (lf 8265006128515753967656) (lf 8781695121958818873412) (lf 3959857203)) (node (lf 8120901719) (lf 954863182601158710) (lf 8120901719) (lf 8120901719)) (node (lf 3326217) (lf 9150639020528540401750) (lf 3326217) (lf 3326217))) (node (node (lf 6375612447) (lf 1026937272601968724) (lf 8191327228716233981974) (lf 6375612447)) (node (lf 1441187619047604256) (lf 7084369473998944649260) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 53332287299617) (lf 9150539925943575281722) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211591) (lf 5534689829625983565832) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221568645) (lf 3506559) (lf 972852292208803848) (lf 13221568645)) (node (lf 1384489) (lf 8633886960198017777692) (lf 7969786163542802956324) (lf 1384489)) (node (lf 113813212455107) (lf 8633941016587685855284) (lf 113813212455107) (lf 113813212455107)) (node (lf 1117024664621465828) (lf 1008922871206674504) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1433759) (lf 837768496066019380) (lf 8560081960708442816524) (lf 1433759)) (node (lf 11879686285) (lf 9371954881531346681884) (lf 8560199070791429079082) (lf 11879686285)) (node (lf 1008921229322190992) (lf 9371999930721760002100) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 132507192074449) (lf 963886874530332756) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 2214780937) (lf 105562176553024) (lf 8781370837496880168982) (lf 2214780937)) (node (lf 34638307581975) (lf 1144006672785145896) (lf 8781695125257353756746) (lf 34638307581975)) (node (lf 136354006221012) (lf 1026920777310224438) (lf 136354006221012) (lf 136354006221012)) (node (lf 3162395) (lf 1080990361923141722) (lf 3162395) (lf 3162395))) (node (node (lf 53328528777233) (lf 1144031962157006934) (lf 765696603209416730) (lf 53328528777233)) (node (lf 55530236715075) (lf 7527136367765052981292) (lf 55530236715075) (lf 55530236715075)) (node (lf 1603338648727339076) (lf 963875879145504832) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3375445) (lf 6493929528659879837704) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1122313) (lf 1035913683047514123) (lf 7969903241739952013320) (lf 1122313)) (node (lf 7046832169) (lf 9371765730346996776988) (lf 7453277330577507614758) (lf 7046832169)) (node (lf 13758980237) (lf 918833286070501428) (lf 13758980237) (lf 13758980237)) (node (lf 1974507) (lf 128649974726728) (lf 1974507) (lf 1974507))) (node (node (lf 10805715085) (lf 1053941278180196404) (lf 675621312126959636) (lf 10805715085)) (node (lf 11745452199) (lf 7084360464600666636328) (lf 8781695110963702595632) (lf 11745452199)) (node (lf 1761367) (lf 7822284278442500816950) (lf 1761367) (lf 1761367)) (node (lf 2089175) (lf 8634085149367948017748) (lf 2089175) (lf 2089175))) (node (node (lf 50031738724379) (lf 112159514787912) (lf 7453250300183650320406) (lf 50031738724379)) (node (lf 434217) (lf 8486466136592473571368) (lf 434217) (lf 434217)) (node (lf 696349) (lf 8634112154473037873206) (lf 696349) (lf 696349)) (node (lf 3162411) (lf 9150621011627589025888) (lf 3162411) (lf 3162411))) (node (node (lf 1335331) (lf 1117015862219309152) (lf 8191327230915257237530) (lf 1335331)) (node (lf 1026937276495052932) (lf 8412670155297269645356) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13208364209916567371814) (lf 954868680159297600) (lf 13208364209916567371814) (lf 13208364209916567371814)) (node (lf 3391845) (lf 6051252706886319079432) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1138821) (lf 3260783) (lf 6272640657369000624136) (lf 1138821)) (node (lf 125905692598437) (lf 1144042957541720170) (lf 999887084515213344) (lf 125905692598437)) (node (lf 44535120453701) (lf 8855473077860397006892) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129454243881) (lf 8634085138372831739968) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 42334217707533) (lf 92368305602600) (lf 666609714825691148) (lf 42334217707533)) (node (lf 32438613270563) (lf 1008892084880998428) (lf 8560199068592405823526) (lf 32438613270563)) (node (lf 16040730831) (lf 8634040095779488186420) (lf 16040730831) (lf 16040730831)) (node (lf 69826438324303) (lf 1144046255204073544) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 5704491029) (lf 100064618561590) (lf 7305793440084505690132) (lf 5704491029)) (node (lf 106114751766673) (lf 8412535045109425029160) (lf 1044953867785797694) (lf 106114751766673)) (node (lf 14430036119) (lf 1144014369366540342) (lf 14430036119) (lf 14430036119)) (node (lf 3187075) (lf 1053959967663145046) (lf 3187075) (lf 3187075))) (node (node (lf 88521223397525) (lf 954875280248963148) (lf 7969876227838769135638) (lf 88521223397525)) (node (lf 34638576148511) (lf 9372026945722454507560) (lf 34638576148511) (lf 34638576148511)) (node (lf 140202833862815) (lf 1080966172667084858) (lf 140202833862815) (lf 140202833862815)) (node (lf 3391803) (lf 9372063014101892137072) (lf 3391803) (lf 3391803)))) (node (node (node (lf 872488965) (lf 3424633) (lf 8560054936911655288840) (lf 872488965)) (node (lf 88859811120682653817520134) (lf 774704903854850076) (lf 8781587015776552484896) (lf 88859811120682653817520134)) (node (lf 57730333810761) (lf 9150404814656219037748) (lf 57730333810761) (lf 57730333810761)) (node (lf 108807456308923179341512744) (lf 954875276826345544) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 81605370723245044590002182) (lf 864785690750451719) (lf 6272613637970259607564) (lf 81605370723245044590002182)) (node (lf 26941055131685) (lf 9371900838335818137628) (lf 891806189405847594) (lf 26941055131685)) (node (lf 62127843385361) (lf 9371954894725486215220) (lf 62127843385361) (lf 62127843385361)) (node (lf 9372022478413690945710) (lf 1080976068271882316) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 5838659603) (lf 1144014370239397942) (lf 8191048005539336503318) (lf 5838659603)) (node (lf 3557072917) (lf 9150449844055423057960) (lf 8191291226307494019142) (lf 3557072917)) (node (lf 66526426865737) (lf 8634031089679745056822) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293453) (lf 1026943867054456922) (lf 3293453) (lf 3293453))) (node (node (lf 4228112407) (lf 1117009264881107028) (lf 8781650060673777647638) (lf 4228112407)) (node (lf 12953452704) (lf 819749696221659180) (lf 12953452704) (lf 12953452704)) (node (lf 123710025113761) (lf 1008908577555562554) (lf 123710025113761) (lf 123710025113761)) (node (lf 3342663) (lf 6124985639985762959368) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11074183301) (lf 756690508633669660) (lf 7305793433487435923464) (lf 11074183301)) (node (lf 3288670247) (lf 6863008536317934354460) (lf 909817289648881700) (lf 3288670247)) (node (lf 8634004080183119200394) (lf 918833285130944564) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1117024664621465768) (lf 1117009263874179144) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 1187857) (lf 98965375221812) (lf 1044912086343729164) (lf 1187857)) (node (lf 3288719399) (lf 8855491083462813499420) (lf 8781695107665167712298) (lf 3288719399)) (node (lf 5839167571) (lf 7084387493895012302902) (lf 5839167571) (lf 5839167571)) (node (lf 16174948529) (lf 8855401042256591503444) (lf 16174948529) (lf 16174948529))) (node (node (lf 5972877321) (lf 105562445135936) (lf 8560027923010472411158) (lf 5972877321)) (node (lf 3691421737) (lf 8633995053186144632872) (lf 8781650092559614853200) (lf 3691421737)) (node (lf 6376087579) (lf 1116992771199811638) (lf 6376087579) (lf 6376087579)) (node (lf 3293467) (lf 1117021358502264922) (lf 3293467) (lf 3293467))) (node (node (lf 123705863954589) (lf 126450683035659) (lf 7453277323980437848090) (lf 123705863954589)) (node (lf 55531042054213) (lf 8486367059599694495788) (lf 55531042054213) (lf 55531042054213)) (node (lf 15638241477) (lf 1035933474257174592) (lf 15638241477) (lf 15638241477)) (node (lf 3359063) (lf 7453160220494521352200) (lf 3359063) (lf 3359063)))) (node (node (node (lf 756683911430455428) (lf 1116978478823964700) (lf 8191291192222633558024) (lf 756683911430455428)) (node (lf 92919941079177) (lf 837755298638151708) (lf 909818389160509478) (lf 92919941079177)) (node (lf 13758931085) (lf 8855355988668131672116) (lf 13758931085) (lf 13758931085)) (node (lf 1974501) (lf 1035951066443415624) (lf 1974501) (lf 1974501))) (node (node (lf 11879456905) (lf 1144013270459334708) (lf 7969669061156398088212) (lf 11879456905)) (node (lf 1450033) (lf 810740297943646248) (lf 972885277557686334) (lf 1450033)) (node (lf 52232641470535) (lf 8412580088802280210486) (lf 52232641470535) (lf 52232641470535)) (node (lf 1761463) (lf 8634103163766457532500) (lf 1761463) (lf 1761463))) (node (node (lf 85232590957989897410068490) (lf 9060433992) (lf 792716001950433302) (lf 85232590957989897410068490)) (node (lf 8120705065) (lf 1035920280117788712) (lf 8120705065) (lf 8120705065)) (node (lf 53332690034775) (lf 9150639002936354357302) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309867) (lf 9371999954911015813216) (lf 3309867) (lf 3309867))) (node (node (lf 11208532131) (lf 1080989263955099748) (lf 7453223284083444187168) (lf 11208532131)) (node (lf 56630687899719) (lf 9371900847131911159852) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407277777095) (lf 8634031095177303195712) (lf 131407277777095) (lf 131407277777095)) (node (lf 3539301) (lf 7231844327605877866504) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1138823) (lf 3408241) (lf 7305658325498614562824) (lf 1138823)) (node (lf 125906229436549) (lf 1144050653854679160) (lf 7453367399271520305184) (lf 125906229436549)) (node (lf 48933703852103) (lf 6863008549512073887796) (lf 48933703852103) (lf 48933703852103)) (node (lf 66528037642341) (lf 8634103152771341254720) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 81000833945388945089052676) (lf 1035920282600914984) (lf 7674512144379207122956) (lf 81000833945388945089052676)) (node (lf 90067113590792198824411146) (lf 918820091930968092) (lf 8560226090190170095654) (lf 90067113590792198824411146)) (node (lf 14966972615) (lf 1008905279020679220) (lf 14966972615) (lf 14966972615)) (node (lf 110621361578709332299202606) (lf 8412670172889455689804) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 117108525670547) (lf 1026920779659116598) (lf 7674737328758622568468) (lf 117108525670547)) (node (lf 132504104607889) (lf 9371765736944066543656) (lf 7674737355146901635140) (lf 132504104607889)) (node (lf 48934106603593) (lf 8265060179407863906358) (lf 48934106603593) (lf 48934106603593)) (node (lf 3318163) (lf 8412724221582542372950) (lf 3318163) (lf 3318163))) (node (node (lf 87971467575444) (lf 1035940073810214988) (lf 8191246163922941165590) (lf 87971467575444)) (node (lf 96114251527134608856825886) (lf 810742495758942252) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1144037465621381278) (lf 8265060181606887161914) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3309887) (lf 6124949611188743929864) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1409392645) (lf 3187075) (lf 7453277314084833198088) (lf 1409392645)) (node (lf 100617059377319) (lf 7084360458003596869660) (lf 6494001601647080685604) (lf 100617059377319)) (node (lf 99135754527527676485877828) (lf 864790089333997620) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136904835916005) (lf 1026932871938015304) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1433745) (lf 1035922479140667403) (lf 8560027917512914272268) (lf 1433745)) (node (lf 1351106279510458404) (lf 1080949679992815644) (lf 1071950177185021994) (lf 1351106279510458404)) (node (lf 101553901350691461298454544) (lf 9150611980239078457396) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 62129856716849) (lf 8486511192379956658252) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 118209782145171) (lf 102263910252602) (lf 6125039690877872898070) (lf 118209782145171)) (node (lf 12148048020) (lf 963862685005971496) (lf 8781623065464292442182) (lf 12148048020)) (node (lf 6510288969) (lf 963870381855916086) (lf 6510288969) (lf 6510288969)) (node (lf 3260687) (lf 1117015860944044122) (lf 3260687) (lf 3260687))) (node (node (lf 10805829783) (lf 1008923973604081750) (lf 8560009910810986151962) (lf 10805829783)) (node (lf 5033730115) (lf 8633895976193365557292) (lf 5033730115) (lf 5033730115)) (node (lf 123709957996704) (lf 9150611983537613340730) (lf 123709957996704) (lf 123709957996704)) (node (lf 3244363) (lf 7305577260705321746440) (lf 3244363) (lf 3244363)))) (node (node (node (lf 73735) (lf 837755301926486044) (lf 8560172030501967134728) (lf 73735)) (node (lf 7046766631) (lf 7822239228152575868956) (lf 7674755351953225105444) (lf 7046766631)) (node (lf 1679437) (lf 1008905279020531764) (lf 1679437) (lf 1679437)) (node (lf 1630363545429098570) (lf 1026938369496236104) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 5435957261) (lf 963869285632622644) (lf 7969903243938975268876) (lf 5435957261)) (node (lf 4228243499) (lf 6641602578033813061672) (lf 972874282441359408) (lf 4228243499)) (node (lf 1744981) (lf 8412553067204515938358) (lf 1744981) (lf 1744981)) (node (lf 811059) (lf 1026937269984641108) (lf 811059) (lf 811059))) (node (node (lf 172041) (lf 1035933476472012864) (lf 7231871356900223533078) (lf 172041)) (node (lf 532535) (lf 954855486019764264) (lf 8781695132953935151192) (lf 532535)) (node (lf 794715) (lf 8634085132875273601078) (lf 794715) (lf 794715)) (node (lf 3227941) (lf 1144050653250650202) (lf 3227941) (lf 3227941))) (node (node (lf 123708011454621) (lf 136348770959450) (lf 1071941381091999770) (lf 123708011454621)) (node (lf 97926681079912863791333380) (lf 963864884029227052) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 127558718357668) (lf 1144019866924679232) (lf 127558718357668) (lf 127558718357668)) (node (lf 3490135) (lf 8559964864919107715080) (lf 3490135) (lf 3490135)))) (node (node (node (lf 92368641532038) (lf 810740301231980584) (lf 8560262102494514708488) (lf 92368641532038)) (node (lf 128104447402121) (lf 864776895194464284) (lf 1071947978161766438) (lf 128104447402121)) (node (lf 5436465223) (lf 954862083089530932) (lf 5436465223) (lf 5436465223)) (node (lf 1876141) (lf 1035953265466703944) (lf 1876141) (lf 1876141))) (node (node (lf 14027202705) (lf 864791193073483830) (lf 7453178241490100633620) (lf 14027202705)) (node (lf 62125695672337) (lf 8633886966795087544360) (lf 936857579513495614) (lf 62125695672337)) (node (lf 12617996333166656897046) (lf 9150449851752004452406) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 206716307046488) (lf 8634112170965712289876) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 6862900449933387776138) (lf 125353386082376) (lf 8781442895090918227990) (lf 6862900449933387776138)) (node (lf 1531963) (lf 8634085125178692206632) (lf 1531963) (lf 1531963)) (node (lf 69825498701903) (lf 9372062982216054931510) (lf 69825498701903) (lf 69825498701903)) (node (lf 3522861) (lf 8855473108646722584676) (lf 3522861) (lf 3522861))) (node (node (lf 55528357404707) (lf 1053968763756265483) (lf 6494019613846566944800) (lf 55528357404707)) (node (lf 98531217785703672605851654) (lf 1008900880974168108) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911047) (lf 963875879414054976) (lf 16040911047) (lf 16040911047)) (node (lf 3457383) (lf 7969714090555602108424) (lf 3457383) (lf 3457383)))))) (node (node (node (node (node (lf 155659) (lf 3359083) (lf 6493992579054663139336) (lf 155659)) (node (lf 88253503491431971867082756) (lf 1117019160485757030) (lf 7674638256163890004000) (lf 88253503491431971867082756)) (node (lf 127008023044291) (lf 1116987273641672748) (lf 127008023044291) (lf 127008023044291)) (node (lf 1908841) (lf 9371909865326282195008) (lf 1908841) (lf 1908841))) (node (node (lf 352267) (lf 92368037019688) (lf 5534689831825006821388) (lf 352267)) (node (lf 792726454291169416) (lf 8412580074508629049372) (lf 8191237165519779430438) (lf 792726454291169416)) (node (lf 7449731147) (lf 8855392017465150701620) (lf 7449731147) (lf 7449731147)) (node (lf 69826572574827) (lf 1080990361923141704) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10134659219) (lf 100064886849590) (lf 7231862348601457147924) (lf 10134659219)) (node (lf 91882494649641645491159056) (lf 7084369471799921393704) (lf 972888576092618814) (lf 91882494649641645491159056)) (node (lf 122610110881943) (lf 100061598515254) (lf 122610110881943) (lf 122610110881943)) (node (lf 210015244632158) (lf 9150639019429028773972) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 1286173) (lf 128651921014856) (lf 972859988790198294) (lf 1286173)) (node (lf 1532058) (lf 9150611973642008690728) (lf 1532058) (lf 1532058)) (node (lf 105784551419033653416149022) (lf 8412580091001303466042) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309873) (lf 9372063007504822370404) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1335435) (lf 3391859) (lf 8560036922513145774088) (lf 1335435)) (node (lf 8412526040113556504708) (lf 756690504137375772) (lf 7969885240535582031904) (lf 8412526040113556504708)) (node (lf 57729259986953) (lf 7896026217641687826484) (lf 57729259986953) (lf 57729259986953)) (node (lf 57731139051561) (lf 8855473088855513284672) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 7527046280383705464964) (lf 1080956278874701864) (lf 7231799293808627335180) (lf 7527046280383705464964)) (node (lf 129205167055019) (lf 9371864809538799108124) (lf 8781650069469870669862) (lf 129205167055019)) (node (lf 62127843434573) (lf 1116991671688183860) (lf 62127843434573) (lf 62127843434573)) (node (lf 131407411994831) (lf 963882476483821644) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 117110136283269) (lf 1053942377423388726) (lf 8560226080294565445652) (lf 117110136283269)) (node (lf 8855301943827497287824) (lf 7822284270745919422504) (lf 7969930296323065118788) (lf 8855301943827497287824)) (node (lf 6510288983) (lf 9150503894947532996662) (lf 6510288983) (lf 6510288983)) (node (lf 3211529) (lf 9371972927815693402198) (lf 3211529) (lf 3211529))) (node (node (lf 2214846491) (lf 116557561413716) (lf 7969930271034297679894) (lf 2214846491)) (node (lf 4362592289) (lf 9150395803058917769260) (lf 4362592289) (lf 4362592289)) (node (lf 53332690018385) (lf 8265096210403906191418) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195205) (lf 7453115184498247565320) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9463472261) (lf 3408255) (lf 891787497708175368) (lf 9463472261)) (node (lf 8486322021408760414342) (lf 810733700873879580) (lf 7453250307880231714852) (lf 8486322021408760414342)) (node (lf 99739700883462732043010058) (lf 8265006135112823734324) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132506789388457) (lf 1144026463994478664) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1302663) (lf 1144008872681259052) (lf 792710504392294412) (lf 1302663)) (node (lf 11611234469) (lf 8634085118581622439964) (lf 7674755355251759988778) (lf 11611234469)) (node (lf 132505178579089) (lf 9371981916323250487348) (lf 132505178579089) (lf 132505178579089)) (node (lf 1657386792259289136) (lf 9150611993433217990732) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 7896026205551422750854) (lf 1080966174479351866) (lf 7969714098252183502870) (lf 7896026205551422750854)) (node (lf 4228309015) (lf 1053934678895558696) (lf 8560262138778398425162) (lf 4228309015)) (node (lf 136904298930389) (lf 9150548930943806783542) (lf 136904298930389) (lf 136904298930389)) (node (lf 3277079) (lf 1117018059967332442) (lf 3277079) (lf 3277079))) (node (node (lf 1318945) (lf 1080981567373705302) (lf 7453232287984164061210) (lf 1318945)) (node (lf 13624729795) (lf 837764093523214380) (lf 13624729795) (lf 13624729795)) (node (lf 7181492323) (lf 9372062984415078187066) (lf 7181492323) (lf 7181492323)) (node (lf 3244369) (lf 5903633718300100444168) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1237127) (lf 963856091493089308) (lf 8560181037701221892104) (lf 1237127)) (node (lf 2751766537) (lf 8633895967397272535068) (lf 8191120071929467584550) (lf 2751766537)) (node (lf 44535388872717) (lf 1116991671688036404) (lf 44535388872717) (lf 44535388872717)) (node (lf 15772246187) (lf 123151745499208) (lf 15772246187) (lf 15772246187))) (node (node (lf 5436088337) (lf 1035926879402246196) (lf 5682272796012252938260) (lf 5436088337)) (node (lf 11879702699) (lf 8486276985408123666472) (lf 8191264192615101841456) (lf 11879702699)) (node (lf 118761551593620) (lf 9371783759039157452854) (lf 118761551593620) (lf 118761551593620)) (node (lf 2040023) (lf 1144030862041104468) (lf 2040023) (lf 2040023))) (node (node (lf 729121) (lf 1116998270033264704) (lf 8560036930209727168534) (lf 729121)) (node (lf 4362510377) (lf 8855392010868080934952) (lf 4362510377) (lf 4362510377)) (node (lf 794701) (lf 8634103147273783115830) (lf 794701) (lf 794701)) (node (lf 3260711) (lf 9371972933313251541088) (lf 3260711) (lf 3260711))) (node (node (lf 8265006124671624773776) (lf 1035951066443415563) (lf 7969903251635556663322) (lf 8265006124671624773776)) (node (lf 1026937276964839618) (lf 7896161321232462676012) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 56631493189671) (lf 9150503900445091135552) (lf 56631493189671) (lf 56631493189671)) (node (lf 3490145) (lf 7453178234893030866952) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 548899) (lf 3539307) (lf 7674584199774221926408) (lf 548899)) (node (lf 99517413499043) (lf 1144040758518464614) (lf 909815090625626144) (lf 99517413499043)) (node (lf 1035945575395639430) (lf 8855446056262632734764) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 57731273498665) (lf 1080969471202115648) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1400971) (lf 954855489039663144) (lf 6124985642184786214924) (lf 1400971)) (node (lf 1044931881915941000) (lf 918820090991411228) (lf 7674755353052736733222) (lf 1044931881915941000)) (node (lf 14027448523) (lf 8265105214304626065460) (lf 14027448523) (lf 14027448523)) (node (lf 69826572574799) (lf 1117021358502264904) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1220629) (lf 954863185889493046) (lf 7453250299084138692628) (lf 1220629)) (node (lf 132504104607919) (lf 7896026211044618059816) (lf 972891874627551294) (lf 132504104607919)) (node (lf 14967038151) (lf 1053942375476953142) (lf 14967038151) (lf 14967038151)) (node (lf 17114718431) (lf 9372062998708729348180) (lf 17114718431) (lf 17114718431))) (node (node (lf 1946378253) (lf 136348502523976) (lf 7305793441184017317910) (lf 1946378253)) (node (lf 69823350956091) (lf 8855491090059883266088) (lf 69823350956091) (lf 69823350956091)) (node (lf 140202833862871) (lf 918836583665827898) (lf 140202833862871) (lf 140202833862871)) (node (lf 3473717) (lf 9372063008604333998182) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597603) (lf 3252619) (lf 7453250292487068925960) (lf 1597603)) (node (lf 30239724199971) (lf 6715389547731715719196) (lf 7969903254934091546656) (lf 30239724199971)) (node (lf 57730333745221) (lf 8486322028001467220020) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500509225) (lf 9371999937318829768768) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 385041) (lf 810742500255236140) (lf 8559964867118130970636) (lf 385041)) (node (lf 8633913990596238000266) (lf 8486457122796149047324) (lf 8560081977201117233194) (lf 8633913990596238000266)) (node (lf 62127843418185) (lf 8634085131775761973300) (lf 62127843418185) (lf 62127843418185)) (node (lf 8855513644349823500462) (lf 1026932871938129996) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 954862087049461892) (lf 1116992772206690358) (lf 693636810148102166) (lf 954862087049461892)) (node (lf 3557187619) (lf 8412580081105698816040) (lf 8560199086184591867974) (lf 3557187619)) (node (lf 53332287332425) (lf 8265096208204882935862) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195149) (lf 9150666042126304673878) (lf 3195149) (lf 3195149))) (node (node (lf 2080595991) (lf 1035944469373550603) (lf 8560262110191096102934) (lf 2080595991)) (node (lf 12953452704) (lf 819749695013699628) (lf 12953452704) (lf 12953452704)) (node (lf 12986944728738332016672) (lf 9371900854828492554298) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3227975) (lf 5682263782215928414216) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10000375941) (lf 3539327) (lf 999873890375680008) (lf 10000375941)) (node (lf 26940786663461) (lf 8855247889082935050268) (lf 8560081973902582349860) (lf 26940786663461)) (node (lf 129206375243971) (lf 8855301945472603127860) (lf 129206375243971) (lf 129206375243971)) (node (lf 9150666052579048063144) (lf 1026937269984591944) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1695903) (lf 864790093830291508) (lf 8781442889593360089100) (lf 1695903)) (node (lf 792728653582860428) (lf 8634103132980131954716) (lf 8781559999676346351658) (lf 792728653582860428)) (node (lf 1080978823360118928) (lf 9150666023434607001652) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 132507192074417) (lf 8265105231896812109908) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 270359) (lf 105557948629003) (lf 6125057705276382412822) (lf 270359)) (node (lf 12282290327) (lf 7822338313941447966760) (lf 8191327260602071187536) (lf 12282290327)) (node (lf 136354476007638) (lf 1035927976699183158) (lf 136354476007638) (lf 136354476007638)) (node (lf 3195163) (lf 1117019159478976602) (lf 3195163) (lf 3195163))) (node (node (lf 4362346513) (lf 1144031962425442390) (lf 7453250302382673575962) (lf 4362346513)) (node (lf 55531042021443) (lf 7822284272944942678060) (lf 55531042021443) (lf 55531042021443)) (node (lf 1603338648727339044) (lf 105559156654144) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3391829) (lf 675614715057192968) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4899282953) (lf 1035913685531148316) (lf 8191264170624869285896) (lf 4899282953)) (node (lf 57727649128457) (lf 7084387479601361141788) (lf 7969786164642314584102) (lf 57727649128457)) (node (lf 14027432133) (lf 8265060178308352278580) (lf 14027432133) (lf 14027432133)) (node (lf 1925349) (lf 131948912263240) (lf 1925349) (lf 1925349))) (node (node (lf 11879456909) (lf 1080962875944468532) (lf 7305586274501646270484) (lf 11879456909)) (node (lf 16040452267) (lf 810740296735686696) (lf 891820483057057854) (lf 16040452267)) (node (lf 52232775721031) (lf 7896071254737473241142) (lf 52232775721031) (lf 52232775721031)) (node (lf 2089143) (lf 8855446078252865290324) (lf 2089143) (lf 2089143))) (node (node (lf 85231410240267290920763402) (lf 116557292929096) (lf 8191120063133374562326) (lf 85231410240267290920763402)) (node (lf 8120606761) (lf 9150548923247225389096) (lf 8120606761) (lf 8120606761)) (node (lf 630813) (lf 8855473083357955145782) (lf 630813) (lf 630813)) (node (lf 3195179) (lf 9371981940512506298464) (lf 3195179) (lf 3195179))) (node (node (lf 2617548835) (lf 1144037459715145824) (lf 8560262112390119358490) (lf 2617548835)) (node (lf 1026937276964839556) (lf 8634031084182186917932) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 13208337187768711561254) (lf 8265096213702441074752) (lf 13208337187768711561254) (lf 13208337187768711561254)) (node (lf 3424613) (lf 6125039683181291503624) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 6494001586253917896712) (lf 1204357)) (node (lf 99517145063557) (lf 1117024658043895920) (lf 1044923081460006944) (lf 99517145063557)) (node (lf 48933166964805) (lf 9150638997438796218412) (lf 48933166964805) (lf 48933166964805)) (node (lf 66527500755017) (lf 8855446067257749012544) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 42333143932933) (lf 1008898684568207400) (lf 7231790286609372577804) (lf 42333143932933)) (node (lf 58827831877675) (lf 1053928081825792028) (lf 8781559997477323096102) (lf 58827831877675)) (node (lf 13893198023) (lf 8855401024664405458996) (lf 13893198023) (lf 13893198023)) (node (lf 69826438291535) (lf 1144050653250650184) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5704687637) (lf 100064886997046) (lf 7674728321559367811092) (lf 5704687637)) (node (lf 132504104607917) (lf 8486322021404397453352) (lf 1071975465952673854) (lf 132504104607917)) (node (lf 999917878962077846) (lf 7822338321638029361206) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3195139) (lf 1080981565830021206) (lf 3195139) (lf 3195139))) (node (node (lf 86322065875085) (lf 954875280517398604) (lf 8560172038198548529174) (lf 86322065875085)) (node (lf 69823216705591) (lf 9372062974519473537064) (lf 69823216705591) (lf 69823216705591)) (node (lf 1144037465621446862) (lf 1116994970222919738) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3211583) (lf 5460866824533992112136) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1409359877) (lf 3449251) (lf 8781415865796572561416) (lf 1409359877)) (node (lf 88859811120685952419553286) (lf 8855211860285916020764) (lf 8560262115688654241824) (lf 88859811120685952419553286)) (node (lf 48933703852041) (lf 9371765743541136310324) (lf 48933703852041) (lf 48933703852041)) (node (lf 108807751456828358694338600) (lf 963882476215304264) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1187979) (lf 864785695783780396) (lf 7453205258689818394636) (lf 1187979)) (node (lf 26941055131661) (lf 1008892084881145884) (lf 909820588183765034) (lf 26941055131661)) (node (lf 101553310987325458780586000) (lf 8486529193584326639668) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1974385) (lf 1117004865827717196) (lf 1974385) (lf 1974385))) (node (node (lf 5838725143) (lf 864793392365174842) (lf 8559982887014198624278) (lf 5838725143)) (node (lf 1387137825643986964) (lf 9371810772940340330536) (lf 8560226107782356140102) (lf 1387137825643986964)) (node (lf 5973385289) (lf 8855392018564662329398) (lf 5973385289) (lf 5973385289)) (node (lf 3162383) (lf 1035951066443415642) (lf 3162383) (lf 3162383))) (node (node (lf 6375596055) (lf 117656804606038) (lf 8781695096670051434518) (lf 6375596055)) (node (lf 12953452704) (lf 8264961094718503436332) (lf 12953452704) (lf 12953452704)) (node (lf 123709622460577) (lf 1116994970223067194) (lf 123709622460577) (lf 123709622460577)) (node (lf 3490121) (lf 6493920521460625080328) (lf 3490121) (lf 3490121)))) (node (node (node (lf 13221666949) (lf 810733703893778460) (lf 7453367386077380771848) (lf 13221666949)) (node (lf 26940786663433) (lf 7084369465202851627036) (lf 972867685371592740) (lf 26940786663433)) (node (lf 1053955576194228362) (lf 954862082686779444) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 1117024664621449384) (lf 1144030862041055304) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 1140957193) (lf 918833289358835764) (lf 7674728317161321299980) (lf 1140957193)) (node (lf 4228259887) (lf 9371999917527620468764) (lf 882802288551772208) (lf 4228259887)) (node (lf 6107603027) (lf 837769591081353270) (lf 6107603027) (lf 6107603027)) (node (lf 132506789224625) (lf 9150548947436481200212) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 729111) (lf 1008911876090232839) (lf 6272640665065582018582) (lf 729111)) (node (lf 450613) (lf 8855355982071061905448) (lf 8781695128555888640080) (lf 450613)) (node (lf 6107521051) (lf 1144014369366687798) (lf 6107521051) (lf 6107521051)) (node (lf 3326235) (lf 1144042956669141082) (lf 3326235) (lf 3326235))) (node (node (lf 123708011454623) (lf 128652189450330) (lf 891797393312825370) (lf 123708011454623)) (node (lf 55530236715013) (lf 9150449846254446313516) (lf 55530236715013) (lf 55530236715013)) (node (lf 15638241445) (lf 1053947873035092032) (lf 15638241445) (lf 15638241445)) (node (lf 3408215) (lf 7674521149379438624776) (lf 3408215) (lf 3408215)))) (node (node (node (lf 79174032212100) (lf 1144000076588236828) (lf 8560226073697495678984) (lf 79174032212100)) (node (lf 128104447402149) (lf 8264979100320919928860) (lf 972868784883220518) (lf 128104447402149)) (node (lf 936861435992506508) (lf 9150503893848021368884) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1974477) (lf 1080987063388209224) (lf 1974477) (lf 1974477))) (node (node (lf 14026940553) (lf 1144013270727770164) (lf 8559964871516177481748) (lf 14026940553)) (node (lf 35737416605737) (lf 8264952085320225423400) (lf 1044942872669356094) (lf 35737416605737)) (node (lf 47834326425623) (lf 8486367065097252634678) (lf 47834326425623) (lf 47834326425623)) (node (lf 1144050660230742198) (lf 8855464092651374805076) (lf 1144050660230742198) (lf 1144050660230742198))) (node (node (lf 87421711769747) (lf 9328869448) (lf 7453277321781414592534) (lf 87421711769747)) (node (lf 991297) (lf 1053934678895706152) (lf 991297) (lf 991297)) (node (lf 69825498701915) (lf 9371999931821271629878) (lf 69825498701915) (lf 69825498701915)) (node (lf 3375405) (lf 9150666047623862812768) (lf 3375405) (lf 3375405))) (node (node (lf 11476967587) (lf 1080989264223535204) (lf 7453232291282698944544) (lf 11476967587)) (node (lf 47834057990211) (lf 963864884297777196) (lf 47834057990211) (lf 47834057990211)) (node (lf 131407277777063) (lf 8855392024062220468288) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359079) (lf 7305631303900850290696) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1204359) (lf 3441009) (lf 7453232278088559411208) (lf 1204359)) (node (lf 6641602578041397330052) (lf 1144050654123114616) (lf 8560172043696106668064) (lf 6641602578041397330052)) (node (lf 57729796874311) (lf 7084369478396991160372) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129454227529) (lf 8855464081656258527296) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 81000834017446539126980612) (lf 1053934681110429736) (lf 7969660049559096819724) (lf 81000834017446539126980612)) (node (lf 90068884478223274941366282) (lf 8265060165114212745244) (lf 8781587019075087368230) (lf 90068884478223274941366282)) (node (lf 16040714439) (lf 1026919677798596660) (lf 16040714439) (lf 16040714439)) (node (lf 110621361574202983892762670) (lf 8486457149184428113996) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 117110136283283) (lf 1026920779927552054) (lf 7969885233938512265236) (lf 117110136283283)) (node (lf 7084346957107568115856) (lf 7084387486198430908456) (lf 7969885260326791331908) (lf 7084346957107568115856)) (node (lf 66526426882133) (lf 8412634131997808754742) (lf 66526426882133) (lf 66526426882133)) (node (lf 3350935) (lf 8486511197877514797142) (lf 3350935) (lf 3350935))) (node (node (lf 87971467575436) (lf 1080976068271767559) (lf 8560181045397803286550) (lf 87971467575436)) (node (lf 96114251527134608588390430) (lf 7822230229749414133804) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 9371954918370892693662) (lf 9150503897146556252218) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3350935) (lf 6272523563778688778248) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 3219847) (lf 7969786148149640167432) (lf 2483134469)) (node (lf 127005338443943) (lf 810733699665920028) (lf 7453232293481722200100) (lf 127005338443943)) (node (lf 99135754527523827993837576) (lf 7527136372163099492404) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 136905372803303) (lf 1035940071326974024) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1695889) (lf 1035922481624170540) (lf 7453232280287582666764) (lf 1695889)) (node (lf 1351104630041640972) (lf 1116978477548650524) (lf 7453367404769078444074) (lf 1351104630041640972)) (node (lf 123709085573325) (lf 9371972909123995729972) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129454063665) (lf 8634085144969901506636) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 819742003734659206) (lf 1008908580441292858) (lf 720658407912374294) (lf 819742003734659206)) (node (lf 12148048020) (lf 92365017120808) (lf 8560289158177139441734) (lf 12148048020)) (node (lf 8120967257) (lf 8265105215404137693238) (lf 8120967257) (lf 8120967257)) (node (lf 3293455) (lf 1144037459110920282) (lf 3293455) (lf 3293455))) (node (node (lf 14966595743) (lf 1026938371845161046) (lf 7453223280784909303834) (lf 14966595743)) (node (lf 5033746499) (lf 8855256905078282829868) (lf 5033746499) (lf 5033746499)) (node (lf 1013431976446263456) (lf 9371972912422530613306) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3260747) (lf 7453151213295266594824) (lf 3260747) (lf 3260747)))) (node (node (node (lf 188423) (lf 85770967253020) (lf 7453376393276635529224) (lf 188423)) (node (lf 57727112241161) (lf 7896026204447548293148) (lf 7969930278730879074340) (lf 57727112241161)) (node (lf 44535388921925) (lf 1026919677798449204) (lf 44535388921925) (lf 44535388921925)) (node (lf 1630363545429098538) (lf 1035945568885194824) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 2214731785) (lf 98965106933812) (lf 8560226075896518934540) (lf 2214731785)) (node (lf 7449468971) (lf 6715389554328785485864) (lf 1044931877553029168) (lf 7449468971)) (node (lf 12544182333624451366932) (lf 8486340043499488362550) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 679987) (lf 1035944469373599828) (lf 679987) (lf 679987))) (node (node (lf 5972860937) (lf 1035933476740448320) (lf 7305658333195195957270) (lf 5972860937)) (node (lf 8120705079) (lf 8265096200508301541416) (lf 8781695136252470034526) (lf 8120705079)) (node (lf 745557) (lf 8855446061760190873654) (lf 745557) (lf 745557)) (node (lf 3309861) (lf 8486529217773582450784) (lf 3309861) (lf 3309861))) (node (node (lf 123708011454609) (lf 139647037456474) (lf 7453367395972985421850) (lf 123708011454609)) (node (lf 117111747289283) (lf 1116987273641525292) (lf 117111747289283) (lf 117111747289283)) (node (lf 1892455) (lf 7822338327135587500096) (lf 1892455) (lf 1892455)) (node (lf 3391835) (lf 8781325793804024987656) (lf 3391835) (lf 3391835)))) (node (node (node (lf 92368641532036) (lf 819747500218302504) (lf 8781623031379431981064) (lf 92368641532036)) (node (lf 97318121808009) (lf 7527136358968959959068) (lf 7305793449980110340134) (lf 97318121808009)) (node (lf 6376005711) (lf 8265096207105371308084) (lf 6376005711) (lf 6376005711)) (node (lf 1679533) (lf 1053967664244621384) (lf 1679533) (lf 1679533))) (node (node (lf 1204243) (lf 864791188308672523) (lf 6272613642368306118676) (lf 1204243)) (node (lf 62126769446953) (lf 8855247895680004816936) (lf 972886377069330494) (lf 62126769446953)) (node (lf 12617969311018801217558) (lf 9371810780636921724982) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 16712016089) (lf 8855473099850629562452) (lf 16712016089) (lf 16712016089))) (node (node (lf 711654513434574986) (lf 125353654517832) (lf 882787994900611094) (lf 711654513434574986)) (node (lf 34638576050203) (lf 8855446054063609479208) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909938767) (lf 864793387868880954) (lf 52232909938767) (lf 52232909938767)) (node (lf 3178801) (lf 9150621013826612281444) (lf 3178801) (lf 3178801))) (node (node (lf 29140078370853) (lf 1053968765970890854) (lf 7453250305681208459296) (lf 29140078370853)) (node (lf 98531217821732469624815622) (lf 1026915279752085548) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911015) (lf 8265105220901695832128) (lf 16040911015) (lf 16040911015)) (node (lf 3178857) (lf 8191075019440519381000) (lf 3178857) (lf 3178857)))))))
set_option maxRecDepth 524288 in
private def p34303 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x53460df85b303c5104e0358412a99f06fc2d054cd82ea532e1519457a8ae1d4aa5dc0fb099d40f6a5d94cb297a40f480f815322c11e763f2879ca07b5304a66903d02a645daa66c3a5298645b40a9902ea9870b8403081b128da530c9ee54c184aa5302a65d0492993054c8c154c7874a4ab2a62c2e103620dfc9ee83a129871d944178798a983096c81e54bf874a0e9c90254bd868a0d1c8b054bb9fce054c89854b98af22fda3e0c79f0f811d3641e874ca7f34f7414b93f8a96f03d49fa538d80964e32a5acba3180e0dac5e954b384f203e4034807ca96306f406954af83ea088aa19d433054552b60269372a957353c6a986091a995236030948ca95303a423f80b4a94f184c26954a5808e4e7aa51c04b26e51cf639e80b4a943061c0b7549f81fa1244069549d81fa51de24980d294df0044a3b873094ab29541c98a6e80f30a1403c407f809a0a1403f549b8d7a12e2a4cc0f10345525e9f88724a92b0acc1805493897a159c25c5475877e51d2a00d4010169524616d93dc8f7720fc3dd548f811e0b9c06944578122115aa46c3450471522e12d948980ba02d439b883d0e4a01c40018228a76703e40f147aba7661eaa5cac54307d1116e048845a971f2e2c5c786911729521e03482e901a5520e0d88085290552161a293dca90704141a69402a9031a14748547f8b46162aa3dc47b00ba0efca3d547d80ba51ee21083fc8e771cec05a54798f8612e29f2d3e501691cee39d942d00e11d063a080b4a8ef20bc38c54758cb6112aa35c0bb018251aa9c2c5a9270951ce39b80b4a8e31dfc1d58306a8df0c6c1da4229845208caa33d4670169209e42088270dc12c161c78b04a8db0dfc1cd546b88e20292a34c3a9060d5006a008236a8cf1cf43cdc8170f354fb600880b527da1c5aa32c7e50ee9518e03381c50a0e0502a30c1b1010a51823d4c82f0f511ed63cf87b48d9f1b3c1935461873605bc3ce87e50ea9517e39c80b4a7df0dfc05a93ef02dd4e1605a84bd270a1cdaa2ec0bb063d0a761bf829c904301a4410545b810e0a72a2cc8470f2b21043ca5457902e1dcaa2ac29f28a7026ca28c7750fca1cd2a27c08b01de0b24a11471d8e3a1f2aa26c2e9048501d6032804900ea03d4a25c0f30769502e05d80c7281520861748820a893157465747df90821f7a41ac8371069511e39f80b4a88b1f743f4884c8f9f21043e754438eda4ecc18054419a6a15946ae543f8af21c2aa1ed3fd076d50ee02380eb27290e0e198839707054ff607693fc90872114421870aa873012c03d5437892a034aa1ac04900f54ffe07593fea7af02ec06093d6a86702d49f6876ea77b012c9de543183e617a411c542f905e1d92a16c82f0e51500e02f80b5280604eaa15c5b703d150a63b7940d06091cbe41f872ea84f4f641825425a6d21faa9f4c6e127d21faaa11c05101454f56033804727a9508641f876ea80350043b2541f83ba0edaa0ec061282d4ffe045804701451c7e3da871d816a1c7c3a047158ec21da438a871d0e4a1ecc9ff541b8e7602d29ffd3ff00e11ebe41787aea8331da43f287b2a82f07cc1195415808e01de0338076a7cf01949f34dc1852e3702a09c3bf09f2100aa08c049272d4e2e025938aa81f026c180872f281b20fc3c0540b809201d2a04c04901e601faa03c091091e034aa02c82f0e89500e3a29401905e1cea3c3c71d0f0d4ffe00283fca7fb022c0cc93d6a7f7205c3a953f9a76a0c029fbc83d0ec14fd60328074a7e720fc3a753f1907a1eaa9f7c74f27db20fc39c53e5a7ca1cfa0c0c08d03014fae083813e8e8f1d1c40b8766a7d3211441253e7808e01da9f2c23127c71c743b453e183ba16f29efc8471013210440442298ed202d438e873e8443088400c8228a7bb07cc11853db86024f6605a877f107a1cda9ebc04f014520860fa824280f7019403d47218e4220829eac0eb00ed4f4e384936ba6d61bf29bcc04d26f14f4610c8338830b02340c253cf893a16e23c5c8410f154f361fa84fa90530494272474b90521b82391c7230e954f2e037852b1fb14f260ee85c08fab21143ea478d906e1e329e3c3b5278b0c7418780d2a7870bb415544d38e0e1b0442188451035132e26580bf09a54f0600b802d07d14efe288810ca77b0194141807aa6ff0f1c9bf53bb8122125c1e3845aa7734ee4839841f20c54ee69d79077084641829dbc129005608929dac761276720f43bf53b1817e033c0f153af886a107483353ad80d61034378840aa75703cc03b53a9902e1d1a9d3c5f908194e9606280cb00614e8e035849708154e8637186e70b2d4e7e03280fb00ed4e7607981bd03c14e6e0df8598a73303cc0de81e2a72f03cc9cac06500ed07ae083812a83cb07ac05d81e4a72716d49c8c49309a14e3e32b86e50ca14e3603280f504fe01e29c5c065050601e29c4c0f906494e1e3d59385907a1f0a9c1c6e30dd619329c0c2eb0d654dfe048849708a54df628b86f10b37124403583c30819165e2cd80cf0b2d4dee24884d0a6f3019407b8078a6ef06fc2da84930b394dd6032849108194dce03280f700ed4dc6248840aa6df08741088030a6db20cc3f6c8410fd94dae4189369908a210a98cc331071a0e02980d319260217a493c536783f20bb412553658a4612b421e536385f60af29b0c4af09663b0a21ec3f50879) (ReplayFast.packedGroup 6 0x4bec05a9308822303b4a0a4077813e01dc253868d05ae04441f991c71fce42cc8e791bb04ae020c15b81f3053e1d149d543f387e61c5c394902e8e2f021416b837f03e60a8c38b825728191c5e16b8ff9290a3e9a1f9c08505ae499480f91f7217e0dfc070818b006a0adc39f4111822240bc3b6839182ba443a05ac489016a08a439b8739107a20fc392871700e20fcc00841118eda06f416b8067010e40f487e91c71fce42cc01b806103e6038412b82b7053e1dc43b78775105e20fc3f287650f021cd49ee8301013604441c8813f005a525281ec0870eda0b5c0d8837f207a07cc1518771105e52fa81ec087217e443415b8103031a0a84a2b816e8edb06f43a7c06727d5129e03b84a70d1b4754936859ba55a02141bf82e103e6166a253c077013e129c8e7902f0d1a1ca60b191fe8d1b4994a6381bd00ce04fc083910f006e005c0a280ed04ae01840d8808505ae1a340af92c88d1b0384045850b0a0e4b0c9658489016a4f6c39b82b3107a029c39280710842106c9638471257d129e03b809f0eda129a2cdc2a30ee220bc81e44a78e9e129c7f3858382c646ea253c1f300c2021c16b806703620dfc15187710ede1dd4417883f0fca1ca43b287390f021e5c3aa868d094e041c09f8143038a417c0708257016a505c2ef8583075248c4a548489245a488c285859b245e487401d843100e1160e2ef80cf019a06c416b839d06020c1c381869705661adc9eb86b3030e4d2c2c18172a0bf0714083804f03620b5c7fc906f01ca0ea4a5480b5073a41ac244858320be05cc2858187025651ac271468d85ae021c0f9837f05461dbc41f87390ee220bc3b287290e3206c4030810322ee06247fc80e104ae00dc05a9417002201c423c85df07720fcc2069222894f0b5c04381f306fe0a8c3b7883f0f2e1e0439c8771105e1d940d8806100ce3efc88180e104ae0ea405a941728d20e7423c85df0d6e1a3438191250d6602f406684a7027d1d3e04382d700ce407c8e391f701c206c41bf8159221a041c09f814301760714949946d107e1d3c3b782a328460034a50546d80ba1ce405a84892512142c0b292908edb01dc04f876d28d952fe16b903d8eca01841a294c127b91db60f981bd05ae019c09f801701fe041c81e8fe70ec3057487e439583e6018404381b923d2144428391e123ce10940388725107a1d843b693dd072a0a8aa4ac1f300c2021c3b8876f105e20fc38c87290eca1ce40088071282e02d41f985df08f210348f0503d81da022c8bb8187207951b603b809f203e471c1bf81b1037a03b416b8067027e051407f8107221a1d4c135946c8ea700dc070805d037a021c1d181e103d2061c0b787510ea620bc40b87290ee60a8417b807102be4a4428585b725121084947546d806e03fc00b837f0362038402e80ed010e0b5ca29818702de1d443a7882f107e1ca439c878100e202d4183815f08f21adc254929129a64a3aa29c0ed011640f6052867f0145129e07f801706fe021c16b808b054645dc3b78187107e028c3c0949480ef027c03b91d5094e49b23b4c067037a04fa253d2ad05c202140f9837f05461dbc41f87970362129c1a294bf28d9129e03381bd207a04fc0c380ff22ed01de04f82d70ed2514c8e78085094e47fc07283a927aa430c0c594d500ce01dc05d815b027e041c88754d58066012c923824f0576503aa29c2d7010e07cc25393d528a642cc8dd82b7053e1dbc41f878104aa4eaaa42c0db056e062ca4254cba996062c0c4909aa99742dc0c69102a90b021c1bf82a30eea1f9439a91770002026a9d5c2d72755514e0f9808700c20b5c1bf82a30ee220bc3b2834529a950363b8882f0eca018416b9484a75703941d48300a5cf0d14a615177810e06c41bf94cb02dd40f61d8939c8ed30b5c93291c7010e06c41bf84a723ee03949ea90bf056e062c15087750fca1cd43aa94dc8e8b50343b744a780ce06f409f8017094d1cfea2982a0894f019c9d5409fa07a027c93a92db23b24adc8c184a7029e483a253c1f3010a0b5403084a721a60adc14f8771105e1d941a494d4894f07cc16a8061069209549ee8765105e1dc40a5829f22260acc9fe409f813e475493692ad22ee02140d8837f020a018417081f3069a0a8ca3387710ede1dd4417883f0fca1d143cb8755027651b41d0816f074607242c08187240a4b9c07981bf03c1027e16b943b29b6535c8e7916d218602140d88105069a027c92383f7029e47fa1fbc04b272d027e06d806100ca07bc12782bb007e08c43b487610fca20f439f871b0e6a1d243bf80b50022027c09d830507720fdc25384ed25864dc496354d785ae021c0f994d929ae44c2a6ec09b000205baa6cc1f3010e018416b834d29ba0d340f9808700c20b5c1bf94d90545537685982b7053e5366a6c8770a9b70b5c93291c722c242fc04381b106fe041415b82a10eea1f943aa816f031606348fb941122195366417876529a9535e1bf82a30ee220bc3b2806105ae52f4a6ac25527b9533600f802d0819519e04294cca847021c04582a3054207c41599423247d052608281b101c201741bf808705ae05240ba816f030e519c949814d23ee03b40aa94d12521519e2bf94030276160c3a4879d074115fe2c0857f28ce0e820a4c0870ea6205c3b982a1029a052415991f727fa4432a69c5b709a1)) (q (ReplayFast.packedGroup 6 0x4e8e1e1840a879f0f3c105409b8572026a9c9c67b07d94dee288840aa6e3124426653678a06102a967c3c307d14ab601783eaa4db13e409d522f8fd251e2916c4ed0b310566a178158a0bf06cc9f1905ea44750b403851d58b361dc2888c0d5272943261699429053d417e24494468f2f00ac19d82268ea717641f646e18fba1b8239ac0f108e2029a04dc03f03e2026ca28829e87230acc0c393fe8223021c15a81f1022105ce02593f482b306cc23f941a80ef07c419a829f040e1d743b8403780ee00dc0ac839125b6475495690c905ba0dfc0d881f305461dcca3293fb0e6a1d4c902818b01b205cc41f800124451d4e96d81f30956444416e837f06820a8c3b8942f04620934a0494c0895706343a8439182b200dc03b83410f2e0e4495b91ff06a212ac0b1902e8957430c8ff83a9239e062c82f924701b606c404282d529aa12ac3a9818b04aa036c16a8003001a06c411b87630e5e4fcc91647538bbe059c96493bd259a178c2f292cf2586127c3a944ab84aa0ea416a806104621d9c9f193f7272a1d64a23877f01ee074c2558836a0bf0b5412780db007e0aec82f4797806e095403b803707220564861835106821e5c917523181f61332917c351205e06f40ae910f020e47da916c1712447158404e479781e61e5c923921d80964e523cbc0db05aa00fc0f782bb04621d8c9fb872f0efe026c180818707464e721c8c03705aa056403b834103e60e4485982b70f2e0a7a1c8c1f305aa0e443cbc771285e0954118459ba85e1dd21c8c2a3053e0dfc15b90d282b300dca1d815925b6166c8ea4159a87605648178729013e0e423a9c50b0821027e027809e82b300dca1d80770ea605648248163241d05660f982d50682056412b8ff91fce0ea41bf878102cb0a8ca10879682b307cc04382d500c20d043ba87630ece4f8ca1087590f360a8c14f837f05663f9c8dd80e102b20ea40a681ab21fa0e7c8989447020e48740c381d302ca15f48f3946323d1487608393d723ef1bd40a0475383e60b541a087532092095c3ba876328420a7c15993fd0eab05748894753868253040f982d50eea1d8ca1082a3053e0dfc1598fe727fa1d82255c4ab258d1d46081883e854308dc0b7d41907f900de03b8341238e49d4932926d06fe0b7401b90bf056e0a843b9879b074a1e0201bd27524ca49b403b83412876407c01b814982c647da01bd1c7029245840de81b106fe1d4401b8199221900de8e3837f036205248b081bd0ea2061c16e8103006e05bca30875505ee5194150475181da0b740f094230746057e3b9879b073500de01b91c7020603b40a49161037a038402e81b105ba0dfc042818702de51843a8875527e60e8c3a9942d0f3a517c0f4814100e20e8423c802d02be1c0c2059291251216842db848922ef108494d457f837215fa892c06127f104461698110a0bf020ca07422980c208a281ec0612801211603593a6908301249ca471580c61c5241fc2dd22ed20f603094c4853b021c14e483785ae51a2417c08928e920b617094829057018ca184825890a504a411c6072771206602a93b680f301ac03c481780d6527a408c47d28f9203621b93ae80e30174038416f810a05ba118c06104610a7e043829e82e302140b84175810a05d21ffc06307fd0ff603183fc8137020c04d4449811211221fdc06307f5100e03184028803018c2004173810a05ca11ac061046908e6030823884670184119423780c208da09dc05f0275111e0448446813b020c04e40a181060282151c0870545112e044844a8543021c150474b906e1d2a3fdc8370ff51f6641b87d88fdf20dc3f7477990821de238cc82f0e31200641788008f2720bc3c9475d905e1d723a1c82f0e851fa641e94728e2720f438947b9907a20423d1c83d0f711e863d187a08f231e8c3c8477d8f461df23f3c7e90fcd1f763f487dc8fa71fa43e947b78fd21eda403c82310191ff641187fc8fe3208c3f8471b908a1c6a402c845100d1fde42287f68f3f1e7c40247cb8f3e1f2a3f2c7e51031200e3f288028ebf1f943af47e3902e1f8a3acc8170eb11e9e41f87a68eb720fc3ad46e1905a1b823f0c82b0dc11c6e41286e08ae31f842b840118e36004238cc71900211c4e38980108f030dfc0d882dd07351dd603094908edf03ac02393f48ecb01a4a26473f811e4f0a39cc06b26e11cde07b937a8e2f03ec9c944538122114a055c08b0155029e04580a6848701a412144558122115222cc09108b1092e034824a848f01a4123424580d20912124c06904910ac604782b08553023c15442ab811e0aaa156c08f05590abe04782ae881b01ac206413f80ce04fa0a2c0670289051e033814680fb019403e40a581160292051c08b014502a604580a88287019c0a1414180ce05020bfc08d02fd05f6046817c830702340c1440f80d6103a208c06b0821102e035840a8d1b0f1c9d144a781ee4e2a1f9c04d272d02d60349366813f0664a294077813e01dc93a92db23b24adc16a808503e602d490780e507e6434c15b8255075604421f9c0b5241e4f540b190488223510c14f40b5a56e07cc8ec808525b60b543b69113016a434c06d82b7007a0634a2a40b58eda444c8ec811120924b6c0de92b700ce051405a81b32612141c0af9306816b00dc12b80e1020607cc04282d500c2057c983850b0a0e) (q (ReplayFast.packedGroup 6 0x1b3c89781b723b51b3e0da81b1037244d234bc1812269079e07d81e68b0706cc0d891888aff1cbc3d644ab81c6035c07090ca879f0efc213839587fa525c0384391837e03eca3b426f80760384137843300e10cd616b83a9288e1e741cd4165a97a460a0afc10b0ed1052635c85e10d350466376859880ff03d403f4103821206ec0ca817c81370cec1104043886a1bec31c403d856a07c48644037806e00f49328043205e026c39440df86460344267409b808640bc8e7808504b605a40a9815d259245b488781bd020e0504a31850b25964b0c0d98489281e430c01a80df01ae026a06fc421084e106c96392cd29224afa04dc06100e21c943f482e1256d010e07a804323fe056ca30404381364b1c02180dd27e6430a04dd411221e05840a592c922da16dc9f981a12731010e9c6924703de01848e792c704a2010c9d74077810a018417081b127c9010e9c69247010a040c021833507e64afc9f990c3031a119c04e87310e861d7438c83cf023100f601b814900ee035401e80df01c6035c04d83952375036616d81f306fe0d34a35409b81360364859940f0ec1036606c940f0afe434a06cd0bf037a1d540b287812855026e86d940f21e100f603b80d5007a026c7f391bb01b24f9c859409b807a01dc0a480370136057c888807681370b6c7df938d01aa01f49ca824d008e440c25580d9290500f601e809b28223f9a04dc09b007b01dc06a814905b600dc1c88fe721fa4e3401e439180ee03540a4803707220b6c0af938d273e011c03e824d28f90e4603b803702920e4406e82db02be4e342c190bb04a251f22c1c0370292057c9c685830d2e061c19f883e8d2f50549ce458380ee160c073814f2345160e03b80d50b061a5c4208ff88d2f160c04dc09b0291160e03b8149006e0e4406e815f271a160c8c1915304a241ba2c1c5830296426a2c1c2db0ede09340a59112813750440af407780ee026c2c1814900ee026c0b183958afe483a04dc077029200dc04d815d21fa0b6c0308087281e4764859825b02d2054c1a2803523ce44c43ba8107037a4f8ca31814123d20e542859447091247820acc4d90dc213fa04dc037029201dc85b815901361a5c0de857f29911a5e07c81e90b6e05962bf8169260d056616d81f300c2021c0b2825b02d2054c9839183020e06f43b6814128c60d0428593090eea417c97d409b806e052403b90b701f244240ac80cd034a06f40df809b2991056616d8061010e07a42bf930504b605a40a99307230616cc0ac876c8aff096c837409b85b607cc030808706fe50cc15187710ee65014a17879b013604141a6813b28ce1dd411c83a10afe093412f869726961b3c9a4510985b607cc030808702ca4c1412d816902a64c1c8c181070eda518c0acc341261205643ba50f182ba448a85fc15302ba43c285bc2db28da1d523c0c1f305b60dfc15187730f3606c4a11409ba34611fc8d24077829201dc04d87809f7f3fe40ad8fbe813700dc07a81491082026a837c2db28f1026e04d91bb02b643f204dd38d01ea0b6c9f394cb0956026c884815b23e912ae84d815b216d01de0a4803700ee41bc3c082db271a12ac87e91bf217e061c04d94a5216542fe0a581612262479c2db939880ef052403b906fa8221e067f3815f85b607cc824947306fe06c41a2837302bd05961bf81650f011d462c785b880ef00dc0a481f300c20e4403b8fe71f7e0584836906f030e1d42837c0f929a241bc0d9847f2866412203bc037029203e416d938d221a43f401ed1bf066a010c1288077007a0fcc15990b323be011c3b780a7050a0cfc85f91eaa21b00dc2558148907f00dc3b78285049a011c9c680f902920b6c0f99113020620fc92a930b00860cd4a3480a707e64bc485fc6710cf6172c65c44aba71a12ac16d947d28ea42fc86993c324a942fe0f9825128a512ae07c93e687230b6c83591e522464e3492e8251007a436c1c89304829312ac80f81490956407c01b910d01ae42fc0ae9412a21b00dc255901f02ba44340b481532522458408381bd0282142c94491c70842106c213928f25024a54a48c5b70dae11bc26551c78956407c0b4929102a645840ae910d020e518c94981bd0282142c9448489238e06cc276805d24ea021c16e94330e82003c3da83faa7df021c16e93ee895700dc07a8841095550ce04382dd06fe50ca91fc0f5108112ae01b938d247e44348e381f127e642fc2559274a8db096ca3c511383e651b4889548589221032888c0492221520e85b803d23e9440e88180d9213551f6a3c911321a600f492a547983e651b23a8d0490ea23efaa3ac25122115056a0a93fea8e707cc824946d86fe0d14a35d1d5054551a60f982b3053e1dc4a178775068a01dc92a5465893e1032a30c841221d515e24e8412a8ab16d40f45453a17612ac8845451802a4fd2a26c0152729510e175831ea8470e8ca115431849a4fd2a14c3450ee9508e1a2839aa82f019ca58541586221dba0afc15f0545079e2da81e68f030e8c3c083410eda52f2a09d10d281f0b349fe540d867204c2a00c0f527294f561dd83fa807b00f49ea53f989da05029f9c0f527cd0e460f882dd0206010c41f839100ed4fae0838146a7bb177c20653d7828200b420553d5857201da9e1c18d01354ee63b493b7802e4e529d7d411221d4e9e119800f07f9) (ReplayFast.packedGroup 6 0x230630e862b0cfa226a43bc8ab0c4219f44fd48718116023c1888213059d16662cc885d90e224fc925885d0ac624f2438c55d12791a5e8c6834522d1166634b85991356439c43889e1118219648ff80c501861b9437188bf0d6a231c3488397231a0d2493e4871a1ce492c8ff808f121e278443882970dc621dc1cb89b8921f439c37391ff018a030404689bd02da1b8c4f085a1121e44d414b89c50b02285289ac08f011a47041a291cc93a302440458029002a4e4c23b49bd93a226f414b89d713c303140618091011e1b94371929093a31b8c92349bda1ce47fc04789b9a4c20d248b549ab8b324afc4ee924b0ac621d2433c16d13b9166695f859913da15744ee45998d2e27842cc8867137226ac2af89d093731a5c4f0859910ce15942ae89a6922708042e948678116023437381a1024a0d5c46e4599937a2784873869723fe1b9c43380c5018202344dc8599122526f64f089bca15712bc3604faf8da60ec24dec6e70dc626e44de8577139d27867d786e313c1429e89a90ab08be429a89ac46108c6464a7d7c6970dc613b487391ff018a03042cf8faea1cf030c01386e504953ebe047808d121e27c41bf813922dd27c68c4834924f127864f889d10af227824f8c5750b0227c248dc1392292058c7ed491382da243e89a83492391216e19183b68d2f1a5c48b855d12351a5e95f893123fe03140608029011a492c42d891702da1b9c489890f0a8e1b943718413126a16842c0869723da13cc8f1490f921e492c42d816d016e009400a808d02564e5408a8faf02a6439a95fd2bf25860d9442d8563122d241e1e98906a58f0e5c47452c3a4960d9448d52bf8ad20d9442d92bf0aca243a95fc08b011a0684092837111954a46335866d0d65046608c8710a51f0d9445952818ade158c4cc478f8fe21e3a10ac215059d492e045808d250143fe2a184e4a1f70ae415a90c6a17342e415b924aa16b17142e7418b852e062604790fb0312062c0c690fe831343ec045808f2122062485a528183ba067a93ac2970cbd198e2e28297088a198a8dcc61f132143ee045808f011a42c48dc819121f549c69388935071e2402938c38d24cb0e5c4b4525d92520e5c50a524793c20e5c48b43cf89060f3a907c6250c3a229a8ffc025018204fa8fad38d076d47ae045808d033d47a61a988cca3cf1d2c42451e5818a02dc26851e18aee24f28efc2ed03f209128edc0f904e607d417491d9844619d41914b6185d207d41398244969f014c0534b3b96c22d3c1e98b3aa39f16cc2cf471380c207bc38951c7890e0efc2f48402a37f022424287e8a3770b840dc941aa34b169c2c551a181f206fc0695183893e10428b0c2e7058607dc1545041a2c2410412d9270a2db03cc0b9516184da09541359026a2a7188c30e8e86a263184430b860b1d01210e4218830a207019c881512f8a8620a2889c5c50ba14446230845f212d443e361910d8e4220e20aad09f02aa421a884c66b0ce2114a881c06b0a2d43f607d80ed213943c68cf91a10bc6457a86dc437085a4652865c055025d4326300824aa1774eec338937e820304040829088a16f0adc0f9945aa1670b4c180874528b50a7e16981f1056a0a7a82fc48b0bc20ff2506c0d1017e28261228a0380324fd24fec6bd060d27ce0e0810b028d279e28189d5893a1042398c4970e61270e32f89af85220e124cdc6870e0d260e166832981de029a190c329017a0c82474c2970d0e4af245ec4a1270120fe1a39162906b170c2e7480f8bda1dc63fb87ea826304240be412d8262005c09647298d0e1c222adc72913aa156c2ae89e68ab7156c50489d50a8e4322398c3c708191ca64c1873109c61ca44d74731901e1cc433f88bc8e63203c39888350796043c1f189f3107e23a43b88083010e0afc436c1fb06711dc63bb88050ee120fe0418087040a0afc3bd878d0fde0cdc36e85d0901f20fc4cd43ef8cfe0f9e1f3801b07dd1f7e407877d26c51e0607880a68e63139441a47298ad6266c33b86710ee219ec50189fd101627cc2e287ef0c3e0f542e6455b90da1ca44d7855b0a321392394d0b70ab742cc4f9855b1066417a2adc55b10121cc22adc8090ab6279c2b387711335156e85989f3140618743ef87ed10da1ca4506808501121e044d784e909ca0f2c2a185cd13861b6c4ea85810ab542ce85d883310121ca45068089010e19d433790b3140543262af89aea17f086419f50bb9306150437e86290cea280a436c86d13a9417e82f86fc90db158c2af886ca16f14d44c1486d90da26ba859c9fd0cc31a1c330506f83ba0eca82fc623130521b6436812506e223a2817c7a70f893fe610983389fcf048c2744fbf8ede16f2394c729106b26bc3c0c55f13a91dbe0ed81d501a51ca6394876f10da19dc2b7899a8edf020c04386750cf21cc44f9876f11791ca639489d50ac219c44cd472993fa20fc4cd8a030dda1b8c4e18a09106a1e0441988090e5120fe2b089d4906b18a44c147818a5a1bf2394c7290cf627ca3b9c1f705551dc6338867b13fa27cc394c089010e1ca23b7c80f0efa0afc0fd820511d21d86092833e8eab20d4405474386220ec20b2c165297a0d2493a47318112021c33a866d13e627f4394c5c50cc51c6603087b30f5e4f8ca0d800904651b8604484870fd11b3e1bf83a08b071b3c0d785828d9f)))) (q (q (ReplayFast.packedGroup 6 0x43aea09891894030dcc43f4395801e000c1ca498789aa4f322bfc06900ce0d442bf496b82963f4a451c06b114610842169114914701ac0328fbd082a3eea447c06700ca4e722bfd1ad26fe01ac033857f111e228c210842d02ba054c87784e1231d228e44791ad0afe15149cc937f120625c409c8a01120625e406580c9018e02e4033825b02ba058ca0783571146192c4688981131612c44b586710d5e261c342914d135243e2500c0c7017201a4033815d02c60d5c875913d11a226a609281e2911f46b42bf937f018e02e4035806900ce0194447901d1f96052c0a78fb51fde13840f1901b024a10549f2488fa35a15fc2a2888f120626a44b8488fa35a15fc2a2939926fe223c25684b3140226a49a0892a935304e44d44a01938e192c31f93f29353019c03283451f9d223e035806700ca24644dd813906c23f4c44b83f50c8627922bfd39926fe019c0328023002615fc50092c907da223c48c8979135250544f1488f8046004c9bf8a0107da4f0c447890313eb019c032834513630d247e7488f80ce019425989b10c9621fc4479415113126c60338065136224ac4fa941587aa0d247e848a38c8618fc45153c394024f0c31f83611206504e259892aa78709343288361120612b49a0c67712114b269bf857f259210b49e14a018c9228049a08896a78745740a9806b00ce463c2108903068a45fa8aec02300260fb433d83e88aff4e649bf806900ce4f0c276857f282a054ca09915ca82b10b4481803b085a038c035806900ce054c1b0915f00e211f41dd872527e20fea2bfc06900ca01ac033801f002640747e5847d0296053c7da8fef025606640c38f9d01ba504c80d84150776010423383fb0afe0272a09c023002617541f6540f92060d8444353c38a9646b29ccc6e927864dfc0329399233a4206210841f21014676035806700ca41940a9919ca78701ac034806712064f0c3729399130245948ce85e523654f96481835711a14f0e09c92fb8dce25c28d6d2fb26fe01ac034806700ca4e6483d91ad25424ce41a484210dd2240a9a0c6451147221c25988a2a5f701ac03392fb2682225c9cc85171122148c4435341a6fe4e64033806b0a2e032c06486e50dd21b8c380864b0d664f0c9f29341086e262c4c0868b13254f0e4888971083a4d2a97dd37f00d601a403393990a2e4beca09928d2786459297dc06700d6145c032825b20ca4f9420e8970940318f432292fb281e12cc495822d1401504e035806900ca107421b901ca5f718f497d540f923208b44f253f39122244411689c0a7cf19c435753e580d6019c032907b1fb613cc832534180d6019c9ad934109e646d29e1c4f312e14e6606580c70dce1b8c2cf4fc782ae3f1a9bfc6e327324dfa9ced0e9273a056c9d7c14f1f594e7603390e900ca3ec67e3814b1f6143a60b1815d02a643a209dc2390e8e04ea9ccc0cb018e16729bfd37f2727032c05c84d10cee13329bfc06700ca4dfa9afd35f267e178c9a0535f8bca17a49af537fa352054c83a534b80d601a4033919d06924a329a4c013004219ec33f8226a6130b0c18f5305912204e443f52fb920608b44c052cd83d2451243dd2cd06ae0d8443d52cd90fe0db4464514580ce01948a28fd7029e3fea8a2c16302a64512965c069259609ac133923ca59701a4032901704c24012964c96f0aca25e2961c06900ce0d4295fc1ef0f5a1ecc3ad93e31006082c11a83590c6d49e6142807ca4bb09e4923d3f50032090a911c3a504aa0c1a8f6c2d504511c5638a8232a3c70eec20b83faa39707bc8e4c2e30465471625b92230f8d4706026807a8f7b11ec22f844707b61ea43de516fa74a10328b5c3c508a5456e1d2826d060d05d62ac8174a26b06bc082813aa2570b6c11c4a1b836a04ea4e7c37306d22c0246cc56d1a6d21960cf81a30212061242bc8d910ae045c43248d9822a044c46c49c580ce050401280d2937b01a4122802701a526163f685cc925b0f5448fc5c50b99243e1e986230b99241e32e93df0e0d22760cf819d009e029a43bc0530155217643b885d0b3247fc06280c3121e24b44838881113a1b8c4f086b5115a26141cb868b06924632485c10f067d241e2cc887706c224944d0891f137a170c2e6867f120e242a4dec59910ee243c4968361124a26f44dcc7ed135720741d882f50d85268633e8598930b166433c80c501861abc42e8877121e24b4013824323fe00a404786e70dc6104c4c286ff135649744d0868524d526ae8ad927d24e649dc34284f313892686046839706fe20fc4e7912b09e647124c2c08f011a49a48e5837f24f524b633c892d0cfa278433c89f7140a28442e389850fd6173433f89a107a626324c2ca051422171c453822d0fee17b434886e31435243e2cc8679121e19f4327490f8b3219e448788770186009c12185990cf247fc4c289ab110219cc44e80c50186227c3578685236e0d2495449ab93560d8c49249ab90ee030c01382430b3219e406289ab137219cc35749b986c626f404689b923e1439e3f7881e937b1a1433989289373155c48b49ab818a030c048808f011a00dc32c86850d5e4d324c2c93106c222aa460ca0b0c2a22aa43bc8770b3219e446088a7140a186c4c648c190ee230444e8613111523063168615130921de2cc86790dca243c4608876921f28644968363114d) (ReplayFast.packedGroup 6 0x15746554eb99d8a15742b38eb8ab8735642ae8d4cab8313a4adfc195070d3b1676285611e7d378eade8de30ac23822adec55d0ace3782addcdcf0c4614ecaaf85ce950b2a0c2ae8a84ab7310d4217842326393c762c08f1cab6f15bc63b478d8f1a1fbc19b8ebb0ba156d61bb8c48ab670d9460f4ebb8796043c2744ac395862a942b38aca958715bc2b48ec295432b0c2b3856915412b0e75d856f15853a7e74f8ec50ade2b3274fc5670ad22a9a54fcedf0ac23a7a403c691100e2a7aad8c5611d4956be696855d1a5d56b61558384955713645f34aa9955215742b18aaa95533b6c2b48aa8ab5737b42ae8deeab53158475155a79dca15747785433953e182ca1955a58abe3d5255bc56d156d568e2af856b1d5d56861bb8c4c9577157455d559f8abe159479c4ab78abe159455b44c3891e130aacec55f0ad63ae2acdc37718a556663488706ab2f157c7a3559586b2352aac9c359176956463118c5aab1f15942af8f3cab1b15ac75b558b8abe159464e4ead8abe15ac2b28eacab13157c2b28f3eab0f157c7ae55858abe32a2261c4c308ad560e27c90a0ab0303d492e557f8ad62a92abec8030f6555ee9ce908e8eab1d5432e55798b8e1a44a80557786b234baabac31b076155ce06681e0aae31594565556f8aca3dcaab1d56318a524b6311892caadb34d41a98df4953f171c348865c95372a7cab68a9b0ace2aaaab6c5690ade3a6a54fc56b0aca15b454f556b956615bc7515557aaae37e2ab4cef3072634baab3c78f066d559630586fcaac71a4462555618b9a557e9b686fcaabb12942dc555b86c62bb2aacc51f0a6a3982aabc3531a7155561a98d54aaa72c041ad8c34aaa303f41da554f8c5e185c5c1554d8122138c27283c5023a00c2aa5c61d0c463192aa4ce0d06be3542aa3c365186d55162bc8f10aa87187430f8e8e9fcf0f947f3554190161fbc48f553f805a006c097553d86b233c2a9dc3691c6554e630f8dceaa6f54646595535900a206aa99c3930e1154c61af8c28aa5f0d646a8552d84a217b2a95c7d30fe554a61778710aa4f184437e55258c521bf29e9c68b0c224f4aa91c1c1021605faa90c0fb09a1547e1af8c32aa3b1874361551b89361ac2a8cc55d194d545e40e86c0aa2b12cc36055138d161c1aa88cf050d163bf2a87c36706a62c72a86c6870d223a1a7b5c6870d223daa9e5c13927953bfe34386911dfd208e343869119852036411880c9e3f160478f550b8d224daaa84c58113e1541e074922eaa0b523c1d8550387aa4bda781c6851e0554061fa85eaa9ff1a1c30e936a9b7b0e3c6de54d9a9b23a32a7ec68727a5201e403884b0e11536e3458708a94b17949b554338eaa1bf2298c61f125914be18b83b08a3714bc298851b1cc5471607191c4a7df06c49f75223836250ca3cbc1070f2d203e304880ea2b70b5c91150fb85ae456a3dec3bd0f7942e687d90b893fb03a44fe51bb80c246ea8d2c47f23491b3e16e86ce8293122c0a4541d81ee2102a0ac4a529b54976174925ca683109c9a051cfa82a50720bac1b302e9273e1bb89cea2a7182c8a94837837e473a14ec2dd053920be07288369057120c41742df85be20aa412c0631049070e0e194a4a9f7070c0bf54f9837a0502a7bc6091069432617890c8a9eb0e4c38541e7837e079a03cc0f500f153ce0288226a9e30aac17782e70db153be320840ca9db0fac27154eb8bd20e52a74c54709c5539e17a83b0a9cb183c1008834a9c70ba412454e183ea091a410c27310410ffe1dd83fea7570ad49d5471589360bbc33486ae872b0e5438a512b83de09441184fad83e644aa54ec55f0ada15ac54e416182c23eb2a6ac61f29a9537e30f86130c523dfaa6ec0ef05920c92a6dc42128e95206a6c94811d15536634586871d09185630a86110c562d1230acb4b0c2a3a22411d37f1045504e1bb8371187920369bf9077101a41f29bfd41326fd535ea6a8e830c562d0aa6ac62d0c522e1aa69c3d907aa2ce2a65c6090c3e187474451319d0644c473e54c98ba6531e87386c2a98b07bc1708230a98307dc111536ba6d61c1aa5fc5f528c91cfe0fc873ea97b0b841a2903ca96303cc03e54a9808a10ac2e583dca94b12642ce54a181f243d618f8679064d1ab60fa824a8d571aac06886ac901f170c41a868b101d082e0f7823104161d6c3b14fc39f86054c87a549f810a04140d793eca92f148429394958a5a3bc2a48c04d2729520e07a9278a8fb006c20551c98bd24722a3cc0cb019219dc9f3546980ce51a420d842123254e760f7939ca8ef236c1fa88e694df0efc5375475a8ea10b42199336a8eb4c7421c9320a8e70b8c16d92c4a8db13a42a8546b9fea3fec20a8ff6a8d3019c0328fd128cf10547eb5341883e4d02a30d10d0d811c763e784de89771c7425d5319852e4c62a29c68b0bd550ae20d9194a847108c2179054a83b507498f843b2641507621884332675505620d8427084a4caaa09c4250842109c9a8540f83e608a29f9c2db28394f9606580b908de445426753c3a0ce105c82e539d849e47b2835c4e122b93ea683584631f514e6621091a8a6ff4dfc21b843926754dfe999843b266d4d0620c9058a593032405c86d30cae19f419151ad8b8617328a6c1a9210d1d4e01180130ea51b7e36f84faa22b008c00986770cea0faa87cc2050ba5)) (q (ReplayFast.packedGroup 6 0x2fdc19c833b032a165c1db938d0aba3d246a68f112a8a246a5fbc9f3070d213e8f3899a8f7b1c1ca1290b48e1b5a849ef870c875b15743de83ad2b7a159c63683530dd2346a3dec3ad2c5a3a621d6c6e707591e8630f9514875b19dc75383ad0f4215747a247a1875a3a9c37196ab2d3a1574aa28bff1e861a1c38388470ef24d8c1b48c9e8b57187ca64409381260f2c2219694875b19dcb5185ab0f423014a5c85650aba2fdc60181d10a4e171434383ad0e0e211c42687ed10121f9c32e85af09661afc48f85cf008a1ef23d0c55d17a516aeb5186771bfa15742d594952c5a0da465245ab8dc654e417d855d2d4a5a1c1d6c55d0d0e1c1c425884f0e421e8436284b30b560eb41c996af8dd2341ab52d6a52c5a57b2b52c6870e0e211c3bc9362aa730bec2ae85790b4a3c5434386c5103a1de4a9c4f178aee15e478b5539a6c60da4b154dfd8cee37f4b5285650aba37b470696af108e1fb4b168c45040a54e485a56af93363832b51c6e32d465ab62b2855d2c5a3b9a9b1c9af10da4d8ab55c55d1e915aa62b295aead4f15742b28be8a97315dca5c56a58aba383a6fec5771bf95a8eae2855d06d2384ab0ac3692c295a862e2865e9047208c3428cc6857f081487c82bf0efa1fd2a4ac56529295a662b29698ad3f15942ae8e4a980b1574602569d8aba382ab4dd0e70d8d5a3e2b2968ead33157476e56978aba3b7ab4ac4a508ed5a4e116929cad2303cc0d1568f8aba31f2b46cf4318063d4c2e987ef0ef55a2e11685ecad130d4c683568786d2328a220c7f30f6e1102afad5f518f95a1629e85271c915a0e29b85211cb55a0605f859eacff14f472a567d870a046415581f70671046606882ef023159ee1b28d36acf3126422b567785f21b0ab3ac48f08ad59ce40d86c0ace331fc2af8c9cacdf1c04b36c6e70a9559ae2bc9512acd33b8c17d8be8accf200c31b55f5abea37b2b32c55d0aca3b9ab31c2fb0d85598617583b0acbf1fdc40d565d8d0a3dba753cea70cf63a62b2dc2e70709596640d93690e0d198640e8809135e1982b2bc49908a959561ac8d2aaa3f1bbcb1c510dabf24434a934edbaa3e313a756c1f72c093a667568e989d3706740d080ed014d3a6674d85670aba3a6274dce9b0ac23b6ab29ce350ace3932aadd65306be556ab29caeb06ea307ab28c5330a6e39e2b27c76d26f95936a098c6706d2376ab22c5650abe3822b04d60906a60d5459a549786d60dbc1ac8b06a92b1574771451ba92a146c29f94971dad5256a4a96492c89589e2ae8ee4ac3b589cb0e5495a92a3b3ab25c5291c99592628f85351cb5591e2058604ac8b39e428e8f22ac870e1c0bc964182820d42b1fc4b109663152b1ec54118b958ee6538525191958e61b28c28ac6f0d9461556358b8e1a1432f5633986a0d7462856318c52184c662562f8ace31d2753cea72c5b049419d562bac5232a42ba8c9a9d4f19ec7539622ac5315e42bb8c8ca8c312bca305553aaa63142b13c0c90555589629f852d191d588e9aa95ccac4318a4630561f999218a463156198a9e138ab01c68726d54d562b3855d18d93a9e75386e31d4e1bb49aa96192c060f8c2a795bd2c27584c2725355a6aa3a9a1c4c08d011e0e229aac6ef26a9586675386e32c3147ae05b80c103d247aab0ec03102f705ec1c3561b8a5a150472d5619ac060f8c1b595daac2f023404581a0ac2b0d5c1b68b06ac1f07a40cf56038cf6580c274960f2c2757641c356119c2215846f3560d86d25832b07c3692b7958361b8835719f9582e2b3855d1a35582658d836719f9581e1ab836919e5581617382aaac070dc475386ef0dc63acab00c359126557061ab892ea6ab0dc4759c3571ac13a9e753867b27420dc4aed4ea986e23dca753d6012b820f8c75483711d6619d4265855d0ace0f8c75b8eb51c721b9c34384b31d4e15e49aa86e50d553aceae083e31d663aa24e1c5c70d22270aae0d60506e23aa433a867b2c063acc34396070af21c1c42587210ace5704b0486c4ab83159c5f082f505f656f4ae083b6ac1312cc71c5607abb657ec2b38ea6ac0b157475456038ace3ad26fec5791bf93aa675496018cf63ae2754cea906e23cf43748ec186ae352a75fc3531a953aa6b008ebf06e219d4760868707c61584aed86e71d513b061f18ec0ac033afc1b886750cf63b0434385612bb657ec754cea90b02136438388490dd23474195874b0b8e1b9475e4ec18ac23b02affc687106620c440493690cc2154c38355fd8b021c1a75fcf390cf63afaafdc54509c557e634586110d8157de24f840aabeb0d4c69655f3856a1b0aaf8cd4b0ac234725f1c56117c51dee3bd89af26c557beaf595ed8aca157477055ebab3e3bb2af4c3f528a5579e259868b0c2615e426955e59d663afc79c55e386ae354275fc5611d7d3e067c0861d0c5239fa7c0cf810c463a32af0c19502fd5126a248ca29d67159c2ae8eb2957715a455d55df86ae3572aa2c5772a893abe2b3855d1d5d57761b48e10abb7576c2b0855d1d85576e79e85671d6d1b7636e8336abb306541d955d79aaa38441c98f5cabab3d1c2ae8f64aba7013cae8c0ef0145573e2c085771e455556aaa8e109597573c79e85631595573e2ae8569157d573663785611939572e378854eab930ddc62555c7995a157465055c59952157465a4ec5993e) (q (ReplayFast.packedGroup 6 0x3aca3f0cbf902320b0460882051e7a3c8c26c8ec30fc23582761c11905823cf45fc8c11040a1bbc7bd85612b9e3b0c37986771eda3ddc3048835284a56623f0c5c506561f84aed87f10cee42d47bb861f1cf113ee42388490fda1f6485a84fb2225374634382fb01261c1a609c37117f304646e8962d17f204646098f6b06ca35726e8cbf902f60d947798c2a9827304c08c967098272fe460981191ba251bc19c81fb2a5e42d43f588051386547aa97d46f0c16547e29c86f11dd551beb24964b1d9d37465fc81191ba23dac19c833b03f60e1c5fe81950c4a1874a85946f06ca357aa85c365162537465fc8119067207ec5fe862306ee3742a64c61d2a29304e5fc8119182658b465a86ef2c6d52e61ef84e89827046460986c497f304641608bf91965479e02c83eb229f00bc1114f4d827253d475fd44509f92fe6b168bf88233157408c4caf86f22c0a5bac3772b6504665ba837102312dd65ba86f52a7258e408c4b75995e0464a9c82c11d7e453c29f91e70de62dd46018f4b040a170c305956526da173a5bac36f16ea2ff410294b92a1630025bac60b0c3a2dd4aba8f4ca3cf54bcac9820506b22ff430e8d530cee582a8a7c1190a7e0b04a9c81191d7e453c6048f57040a2ff41ac860b1aae1bcc7a8514f858254e408c8ebf0dde54bcac9820506b22ff430586eb1a9d3afeb1d8ca32a3e32a4b1594ff23ce3292657cebf0dea32ba75fd539058252d475f820502320dac70685c52b753afe65781192a720b0475f963b194658a48a7883126d256648a8c6f31941453eac886fc9d7f32bca9c86ef195132be08c95391d7d276eb0696328233157416095390232329c1ab86f51aa90466aca8bf9058254e46038f551e32171408c8ca7040a15e44ed8d55070a0a443798f4f0d2232bcacc49db8b8a0cacac4899b2bb619dc7ac411985822fe47aa85c51e32276c60383892aee3d7410283870dde05e44f983851aaa0a4439f811929920aac1d9880b03ee076432f80d30d0604e4388914f093a1bac8a885e91e9d565616095392ad156263c6884889f7106427d55778582329aab4d5dd194d54e6b1685652a7155061068217006154e65fc8f6b2a720d9469a5539aa722fe4aa0853f2a2955067b5861d0c4a55041c3833b032a51bcb3d554186ca2c32a9ec387032a0ceaa9ccbf90aba0ddc6f64df38de637caa98c36519d954564368bfca98f38bc1af8d7698df0dac6454bf997f231ba9efc55f180d3dae0bd8ef3870a1cfc37a96429d831a1c4cd8cafa7be197a637c2c12b4d304e7538c13195e3b046378cab06b21bbc6ac4ec19d4e304cb4c4caf98260b047538c7f9eca159477c4c13995e304c7608c7f18de1bd42af95952b1531fe7608caf182631bc63f86f52aed3b0660982c12b1e3bc2609c56518253afe75f836b2a613afea9e8c449c33354c33b8d1a9c2f0ad4b504dff86ba38b26f7cf590cee3ada609ccaf182631bc37a968f06b25aa26f1c35f1be934beaa096a0875b0d941d64caf8dde32bc6978bf91bc60d646a5c55f1a95378e69786ef195e31bcb1b8bf89a5f32bc37782c11de234bc637835918fd32be2b286ef18de304cb4796552bda1494657820517fa157430586eb1dbd32be2ae8be898df0e1c0bc967c98270b04b134bff86d62e7a5fec6fd26da42d25fcc2c12b1d2fde1af8d2c875b0ddc67642c19d4e0eb416086e91ab22fdc774962d06ae32aa5fbc2c1075a3a9c5f1c55f1e690b0637483ad05822f8caef8cae97c758b416083ad2bd52e965f18bfc85831b9c160474b9e76157c777470d8c420bfca6390b485830eb4374870d05822ffc2b08c6f06ae3472386c6e30dd217141d6867705821c345ff874b17f22e923a5c3ad0dd20b043a58d3f06ae323a3a5c3ad0dd219dc16085c50dc61c345ff84d90b022fdc1028c130e0e211c42487ed0e9642d46af86090dca356a609c6e51bf92fde1d686e90dc60b04386867717fe16042cb8c2b19621a1c5fb81390dca1aac8da4bff9d8232725fccbf9176e213c607470d9ac60d5c65a42c197fe0b02362d5891de50b0637483ad0e1a378c1d6870d0dc61ba433b85c51bfe0b045d28c1317fa2fe46078bb70d0e1364a99874b10910b06a8a82fb1bde385c3438f6b040a024ca9995fd1a7d024e2e2884710961fb43bc88090e42444c160865d01261b1270bcd6306a632d26ffce191c1237fc6238e1719e6213e26c8581109d37be75f8c9c8e1b58b474c962d0dd21c325f5cbfd0abe2faa386c3ad0dc619dc6f7838505221c349aa855f2ad14d566a583931e7d1c369aa855f1d9e3bcc2c0870c9bdf38242af8dee9bc7378cae683532be154566af8353196152ae38d87eb21694d561ae8d4a9ed70d746154dfd9ed659747bc470d9dde3bcc343870c92370d5c69b43ad8dce3a9c37483ad12363b141ab95c2875b1ba41d6855d2bc63a9c1d68dfd0aba1ba49aa86e9295619dc1ab960aa95715e42ae86e906ae2ed46a982051336211c3f686e5295642d2a64c32b0f194d561ab8d3c9bfb0eb437486e30aba0d5c6ab474b86561d2a3d0c5651e110eb63718dfd075a58ac3d091e78cee4d523d0c55d194632944cd868710961c843d08c5a875b2ffc1d64dfd8dc6571437196ac909f0cac42749138c4e01bc2208912980b1edc3f94bff870e576419d491b875a1ba43718ea7070e) (ReplayFast.packedGroup 6 0x54ec6694df7875a04642a38bd313b5377e628820517ad0f665e986e31bbd0a9608c83891d5e0e141ec82a509c63f9c1ef961c87b30f646f947558eaa06542dd4df3858216e42e085930edd377e37789da98df0f0c2074bff8b8a19725fbc28d243a0a225e9d62d07592ea63068f8c8fe3188c312861d16911c263848f5c8eab13ac23785b889af58141c243d980420aaa1d6c4fb09ae0eb43aa83770abe38321d6c4d7075a2ea41bb86770abe17146f083d90fe255825d4cba9075a135c1bb86771bf6377c6f68445286637cca984ba989ae0eb43778ba917a6157c35b856b06be38625e9c6ef0cee2fdc2b0835d1a2d2ea637795310abe19dc2b58de08fe3188c6e743ad89ae0eb45e98ba90fe22ffc1b5855f19492ffe78d87f19bee157c3f84ba997a6135c1d68bff18de3dac76d836b0c3a2ea4a7e83a51dcd3b6e1b5861d05f63b9cac24c6f9e8a3c546374bff8fe2157c6fa8ee1179d2f4e1d684d717a62ffc1b586ef1db52ffe62783590dde33ea5e9c3ad09ae2f4c7a68bfe9ed7157c1b58ca29e9b3d341af836b0dde30c27a6c6f90abe52d417d836b0abe187437e88390e421b0c34286eb19412ffe7a28bff0c3a0bec1b586fd10721c8436186850dd6320a5e9c4d70c3a0eb47b5855f188a38347a68bd29ed718746208df5179e3d361028bfc9e8b0dac6424f1b86d6321a1d6c3ad09ad3b8e77185611d413c5630e86fd10721c8441988090b8a53fc34386c30cba154cb3443ad875a3c542af83770fe1383eaa083388fe3384c7068e0f0d0e187437e87f110653c561d686ef1e2a157caa44f158dde0eb42af8f1529920d7c6a94f158abe532470743ad875a1d561bb8df4875b17141d68f1517d22fc45fa861d29fe1a1c37e85530ea93c561bb8ee09dcf1a1c88786fc9dc337b46fb8dfb0cc2187434386fd17fa1b0c15a95fe875b1bbc1d64ea987b23aa2760cec12aae157caaa4ec1994e157c6444ea78da2170270bc06f202114c63438531284a54ca6f7c55f19453746ab68c8498135a246e7499b8d0a54023e8c3531a0516ae6f58dcb1bee33b426c861f1e89135e26b85ab0dce3c422d5c4d70dce1f442d586770dda0464604855f1eba3d64343899b094a39c4298861f0fda545a4cdd3e10ae6266c73888470fda14c2604cbf31e1e3b9478586871812129472a861f0b09302634385c527c215cc760899b2cb23954423861f0fda57cc85a45ab8dda1f64ad286770dda1f649ef86ed0fb230244d7855f0fb23d746538f59040a0bec3438e7107aa16aa604d3df0dea1b7e4d7855f1eba575c36f8f58935f157c70847d99e1e1f646fc482787261b7a3eccf071dca2fcc72a877b0cee3c2a3bdc61f05f61a1c33086c28b0b198436044d79bde135c78884fb0dd216143bd87d90abe37ac1ae8d2a8fb3157c26c85810ac2345c7a68dde8ef73a9c2b58d1b06ba37822c2c5850abe56c22c2d59d1dcd135e6f784d70cee1f442c285710fb21dec2c0855f1e161a1c38388470fe320243efc9af2d411f667ac86871dca3c6426a811903ba3dac6aa81390fa615cc2a685ba8fa73afc38345858b0a1f46ad28f068b0b19dc2c2477b8abe3b5a2c2c5710b0a157c384ce11180e3d643438709194e08141c282910fbe5a82384cc071c2205ec36f95d7070e0e140bc873f2c811b7e34382fb0e1221b404945859dae2fcc6fc8f0b1dca16046e881fb040a0ce46444571ab0e3c3a26bc4d709f741bc08c44d78ae2157c26b8df51e123b4c2c084d91da63d343748d3489af157c33b858509ae37dc5f88ed50b02136472986df09f607ec1028339190d1b7ea7a86e91a6d135e2e2855f0d0e1dec30f86610d861b043e884d717ce1604383884710921fb441387d9123e105436f47d18fa20bec6f546618d0e59642a986608fa3187c343858109b21c1cb2c884709f61b0c4048e168ef7157c6e58e4917b616046e881fb040a0ce462b45858dd237ec1ae8d3a8ae319dc2b88f15180638347708f5309aa39b41ea861f0b0a043c26f87d10fe2174c87c81fb0672328a2c2cc032d1a07ec102833d194515c63bd81190ae2161437486771c1e0d746a945858d0e16141ea861f135e34ba2c2cdcf06ba5aba2b8c67708ba168c0c385711d9a37b477187a32cd21a1c725861f0d862074b2c86610fda161448f83cd088d1dee33b8f1b1eae30247738e131eb6135473983d50a621fcc3f787d309be043c3bd8205067632a27a2c5c5040a0caca554f43817e16826f7cdef0dc63c46788855f2b513c46ac68ee49d4f3a9c6f64def82321b8c8378def0abe37e4377835d1a7137be22e8e111eaa3b946038f190b8a135437786eb1bde35547a782fb0c121a14361881d103e209c3fd83430bd93abe0bc83869d530f547224ea786ba34b2555d5290709135e26b8aaa8583131425f80d2823304647538ea905823d947578ec386e232aa757d62d02323aa47538be31dd13aa608c8ea71d5215747a14ea982323a9c2ae8ec31a9a1bd408c8ea70aba3b0c6a68eaf0cee3d1475486ef1e223d2429286f32a8a3d0430896029d873aa408c8ea71d860d647624ec3ac5a3b0a779c36506e230b2761c1191d4e5a62754c11905823a9caea4c1398d2243c63c4bf98c3e319a3f0c6bf284d04665fc81190fc20b0475447e198261f82608c3850e7e05ecb2147e182320b045fc87e10dea))))) (q (q (q (ReplayFast.packedGroup 6 0x68c0cf810921952f2eae78c031e792bb66e38e32939f2f2c4e78aeca3ef0de41b28b06a173068c0cf811b2171443e14b82bc843f015410f4807888a201a6ced10f1b6a15846ce510f8aba159c6cd50b9811a00c2820ccdb0db13f9e85c92ab21820aec9224fc3830a067a5d5c393071e2eaa18fc0b901920c7a7b5c6050de21a327a6c2e705593d1637896469da703447694f4385ce0aa2796c1c102813c6e1b28ce89e2b0334a2e4ed799b6510a769c0bf063d3b360fb82ae9d830d84757c36d186939867e1815d02963f62724c1c1021604fa657c371195d386606882a89c2704942744e0381763d0a6ffc9b50aca27aa576c37106f22bb20bbc177033a06f40864dc79b8e0e346be4df3a3ee0d426e8c41920c530266e8936e930b26146044cd7871e335a60dc8050cbd2cde1c682971aed2c8658e8b21071a2cda582cc1b160a2c1a6efc53f2c35375e96e9257056a4ae2362d6650d89374608d833a9b474cfc840935299cb046c018473580a61cd266dc0bd017e1ad2669c493099931467ee84f920cd306e1c98397163d305e1788244982714e429f8e4c981336341cb8cfc980715e478c49efaca259fc77849dfaac63132294c9ef13be15d44e644fb89f614a25fdcc0317f63862601ce3306e2314a5fdc36b2b352fbe1c7839319b52fa66fd855f1c25213e1c7884e97bb12bc21e4bd1874a0e9c90445338a665a125e5cc51139e0db459a4b9f973e0d741b98b1a973f33f41b08b3496d3360c1cb8cec95570ddc67f498587260e3c672484f9b4616046d247df8fa21f66820827104da097480b47d1ac2a2bac1ae8aec8f7b2da42b58b588eab18545a48e870c323a4a3a8cb032a1e2cda384c39713e11b7e0f992228cc331142c08c428b57157c59545858b0a5824aa94585a92e556a298d60111e912fe2988537097d14c676c852b1cad134e298853709a514c66f5852b1b9514a62d58df889f714e429844d38a42373225fc5211cc90a9634384d2812713ec33b817b054a12fc37a80930b0a58b43e8836b1c0214a46eb458582f60a9404986f50dd23cb42958e8e812705ec15284bf0dea1bbc049962d0cc2161436f852906d62e8236fc36b173916165e885291795024e2e2817b054a1bd437780930dd22fec5ef87091836306430f85810d0e16143838429130a211a330c6df0cc20dac64b852918c919861b587550cc232342948c5a8dbf3c6c36f8751040a42d43f588050ef637642948e028ef71a1c3ef4751988614a461e46df9bba14a47034093854a1bd40bd82a501261ba4749852b1e5d024e3a886df02f60a9437782fb0dd21c2466982050f7a1dec3438e63012657f23dece970a563cca3a8c2a50ea21ba47184751854a1bd415287510d0e1b7c37786e90e12377c6ed8e050c3e16043de47518dde1ba471946dfac5a12fe15286f502f60a9437787d90ea21b7c29c84bf0a62213c330852d1da9198617d86870cc25472427c52d1db1209e7308f448fb31ba437a89c28b57148470242a58cee0a942d5962d18211f462a08c628eab150463445ab8b560a940bd853906e2150462b45ab8b560a940bd8539179e0d745d845ab854a05ec2d587550a72150472847558a72150441345ab8b561bb43e885410ea91f4629494128eab34141ac8c588ea314e42968be68b5758b408c851907123abc28f858f0ea22aac88182c08a3f16ac28f46dfaab239442948ed28b57157c2a0852d1c9114c66e585291bd5147e25f85350a3e396225fcecd0a52392a152c4bf13b605ec28c8119054a139427195bf1e290a961528531097e05ec2d58bef0abe300a2d5c6e70b8a2f745cf8bf517e22f9c5d8884f17d114c6152817b0a3214c408c86e70ea914c637382a5097e05ec29885ab0abe14dc60445ab8abe316c28e8c8c8a633744afa8531190e322c62b877b188114c62d587d10a563b5a152c4bf02f61b8c28c82a51d8112fe0bd962d1be612fc37387d90dbe305c5eb8c1b18322f042988bde8dbf37cc0bd84bf0dce37fc6f9817b2c5a12fc37386df0fb112fe28c953d0232304c25f83870b7605e42d04bdd8a6e14845ee4e618a6e14847304f459da614ac7284ed79bd63b543bd8ed8904f372c7298d03104e395a6f9c38902f6146408c8eaf1dae163c55591031be53b5eb16817b0dc6270e4e1855f1dae14ac72a4dff9bfe35d2609c1190b8204640ea95bf067a2f4c06885a10b712f4e3b9838493873b942908f18921f464c7e88421231d05ee27d817a87b3373409c8ce8875b33e409c8e0082f705ec1b883ad0cee05ec5e983d916ea3b8463986230dfa20cc40487ed0b8a304c48789c30de631c2770cc5b0ac231521ecc6ef16e90eb677083d902f62f4c1d695a12a961bf441987ed123e0f2c2714f1b8c4618746ec4ee186e205ea608c37116e90f6608c83ad0a8630440bd837102f62f4c5ba417b82f61bd45e9817b0dce276a0bdc3d902f63b841d68f1b09c931ce639856119453c6eadf81190b76170475784c10b413b8678d86f51dc13c6e5e989db02321a040bd83ad070e3b8487f95fb032a3c5623785c09dc304641d6817b0d020f643aac3870eaa05e42d084bf0b8206542724edb8cee37de6fb83692c2137de653856118ed31464e78c5082f704641d6854302f60e1c1c281790e7e05041a88df699a731446678ba718ce329c3bd8cd29c33) (ReplayFast.packedGroup 6 0x29255dcabb158e158c79c526d8c3e49b2acad43b03453bc62b48ef097ff110c5ff55939952158c5295591893e505aac6c1dd0b754fa69f485ccab13157c73855879566045c52853d981d24f62ac2c1bb276555de281868ca4b3403c2129258a55b006495643e387c6138aa21c4a1288555b6b4d85d29337184c4cd40eb80ba017c0318fd2808f011c0755567925a14d4aaf5565a1fe150cab1c05709c50e061cb83310701197e343865eaab70d14aad5561811e0bbca554f299e521484780555b85c208daaacc2b306fa0aa2715c5e505c20a826c4ce2b1b120e5c67b54eb891653aaaabc0d700e1555617782b0aa971244208534d87a61732998c64b0e014cbe2dc80fb0b754a5e9449295265e17a49a65289a6624a242f09296a66317942f19330a37b09e41d7416fa12e423c84c848b03de0eec20b816e83235554aa5418d832206348de5555aaaa555c5c28611170507feaac8c2d03fe2ee2aacc20304022e62aabc60b0c3a2e2aaaac6190c4a18ac7be554baa962d2c5c3861f1725552eaa58e932aa7189c7c2554b8c5a1852aa4c0d3004e090aa9dc14f02c6059c7ec5539805604a224cc49922d554c62fb82448faf17643eb552f81fa133aa94c0bb019e133a877c42121dd547e00b94a4aa1f19c4a82c66f07d5539e0e28144a75f056c0e390e9275d52a6043808521614f6616c93d913f942ce0f882b521650446849908d02224242a52c02d07d5526e84a90872112423c06c9090a4fb559c87c5261a4c2196c93e49bb869226ea562c0f700f92a2656281d11511502e0fc82ed0485041e083940b027d51de05e93f49e5b042c796545f809204ba9dbc145028602ec9db545b892e0f1c20953db844252bc9ccc05506754afe2f191cb0ed61e7c31a47198bca4afc1fe469f8e320ff4005800f04511a3e246869e8afb1a3c2be8706a6db041c0a1534b85e20922939d505070912e623d84b88faf0164113471d8fae0f2c38e50f18d1643c2936c4af07a6439e36090e70b99467614083b0a2ef18741ea85350ba64db4a925165868a334a878c9b9106941ae3fe884a9d7f539c7734cd3a9b65094a7b4a1d8dca1ba405a8288940f03a423f93da8ea31d44503835506ce33fa503cc5306b630da397c1bb02f902861df848300c602240d7874128be1f04a10872f088e516c0b680a093d703a4a4d473b80ba1cea4f2cd070aba34224f1c27503ea090a4bcc45f2951256623e84f323c5245607985c091eb023c17680d291cf120c1df83fa91bf06dc936489781ee16c4669422d845a17c238dc71b112e237c96188c891bf1c6c44b834306ca278c4784897a5860dc41ab8343125e15fc2ba891490870d5c1b488fc8e37236c1ab92c31221179e1ab89108a5314a42bf45258966451227bc48b03de05ba1a5c34b12f20d641a192c30aba24521a5c343112e236c1a5857511bd0d2e42186ef119225e41a1889700d601a4033834b09ee26ec8af44f7912e210c375947711a10d2e37788c90dd6239c46d852500ce23d42f286fd10620d2c1a4834523110d2e37588e70bce1bbc464895909ee0d2c38d49598e1e1bac47385e90dde232403480670d2d23d637788c900d6019c1a483452301210e1a1889711b6032c063859f11ea15e48ce8343112e236c47a85790196031c2cf89790a4a01a4033806513ca4094503884312b227a61a888c893cb019c03289e911ce1bcc46489e509ee3f6c4f58a07884e23424f5c8c912b2210a4f4c5e9294927964ac870b06923afa4bcc897068625e447888db13c715fc371857911e926ee1a39272936f106c9944529868614a42bc8577136d25e644b834313764e4c4f189e50dd20d5c4bc49e5943a15e44e449e38196031c2cf834300d201942bf8a1d1392263c4f183f5140e1bcc49789e5069245dc81249e580ce01949cc8fda93c715e4034806726960d4449749bb8dc61bbcae04979922215e4499495980d2019c48cc347068a459244bc6e70dea225c471d5c111e1225e37a837106ca232227ad55f10690d0e1a189eb00d2019c1b2835112310d0e4bc8343112e13d21a1c34300d601a403380651f96457c21388e322cd225e1a1857f00d601a403284f902a640721a1d51f0692543c44b80cb017201ac03380650686192c4bc84d111c646647e9842d02ba10dc8c790ef20d6466a471d50f112e25e432189e507ea13d637389ba868715fca87889701960324035806900ce019437489192a52238c146828b0dc607ec10c89e306ba0d0c4ac86e506361b9c4f289e90d6626ec2e194f721e213d49f4552986ae547e3748918aa1f543c1bc86e913d5545e3378650aa1f0d8448c55018cee115a55bc33b044927f616c89fc8d9f06c43674aa9956e2aa2a7fc10729f14afe13492be866b06ac19a512585324492a7ac34529890c5616b94470f0e43ea0b7c5e902de4722184c3150612034aa64c057278204aaa5aca670ada34d2a55c0fb286d525e0fd85d2a8df0ddc67c545d94ce158c6a8544385d64682421c8430df950ce05e80bf0d614f7e06680cf0d6137468e7905b1ba241f29a9d395051d4cfe9ac9339084e41ea92bc3712b91488e4b38bd186d223ca075c0eb014d2dd65e892dd0756484a4ccc55f0ad626624edc9db2c1a2dd2483c5c7120d25ce296854112e5432e0ee81a29e7b594c2b2856b1c75371e0dd81849807)) (q (ReplayFast.packedGroup 6 0xa6450c832505f6474c95592d9218e4b6c8ba82950526120c1df80d7006a527a14cc6830cda1a8c5098a1f052e0e04a2c9532812b443c14b8c1b0eed00fe04a86f30022020401f885d12ce55d40088081007e0a6242ec011010200fc5e8463b806a18ecaab879f0e59214e8dc89fa812b004404095b3007f1ba404a86e311021b9430380c30dd21b8c1c4885300da031400a808f004e0234125828d051621744418313044e19bc35a81af110a224c01f894a91270e3c1c988f8910b475c2f291c291071ba4303809500da030c013824b051a0a2c05b82cb0649217642e88ea90a7025437188530dd222064b48389126e030c06080c5004e47fc48083970dca1b9c12585a112a654244aa4853818603043718389018a009c4298881119a0e3c37491ff11961b94373824b0b422374a8488e091031ba406180c10dc602541c480c50122023c01386e50dce278412586b50b4221740d79289133a0d4c9808559122d21761a9892490a71b8c47b86e30dd20d4c49a40978c0e109ca3a40958dd22842040c01101021ba404a808f011a1b8c373838b04e2030406285a1004a051c061801d016e55244428881115a220c44a8893071a542204ac6e907121b9442e4081802209c44554011816e005400893f50102025404b80110dd222ac3038027018609143ec401181021ba40084215927a0a5c4eb41af835e178c2f092628023004404b82150cde284c46288b30712252414b867510a522ce45989670022025c10a88c5012a282c3378a13018a030c045808f116e1abc50c868505f64ac48679043057209d492848b78cea0042459c0970761214e04a8a0b002219bc50980c50186023c3578a190d0a06be42992c4812f025404080110cde0314061808f011a025c0d786e9070e0c6c1888a13141625243578a19118a0a5c3429037258a09e4429c5e524d506be04086e9035e0ce491141af8022020404b86e9012a214c18988c5141619bc509808f011a09cc13f81af052e0e2c4a448af8bca41a2429c6e90533282c50c86131321025e04086e90102025404b8095141600443378a13004e030c12280b7002a023c04683870cf22524462829727ea06ba04bc6e9012d02563798081802202041c489a10cfa030c05b8094835f40b42f2901481430e2442e40979182286204ac67506490206008866f0122022c040808f011a5134457809510a624c45098967071247fc4a488b3071a3f8c8158fa1209240e47e78299052e0a6c06d8483077e06bc08280a10e7a4fb422293fb012e05c204ac011115e513445b86e512be1b8c04a48b78dc60044457866f0dca025433a88b6812b030c008866f018a1ad4013824b012a567245bc0c3018a1ad45028a0f124a27fc343839320a522ce047808d205a56947f240958bca0252457d2910dc622dc4b091ff0cde0244047808d118e0e3c45788b311e64f44494827506a60594476829711c2155c8e649298116023c7f348b3a89a19bc045808f12520a5c86092ab05760bdc922888104322cdc46548af916e22bc33e88b2915f23cc9e8821506a622ba463c935139619f446349cb871a19bc50a808b011e0a5c86092ab05760bdc92288ad06a6086447b4961916e0e2447c88f327a247a245bc389289a24dca2689010cfa19bc4b088b7052e258406280c3011e1b8c4b486e5072e272c4af5291a89a4a444b3544d87122682948c93125220d6c45552918cde284c498808f011a28444b38215118a19d450c838705f625241c6829725550856045808f0429004600880b728993f8684685cb212d2cde1b483571201272e35a8691257923ce05b9450802323cc00889cb0dd2282a4e5c8f313961834374899093971ba44fd48f3802223ccacd40958186031404a90090d6926761bf893711f20e4c4a540958186009c1258091203e120c0458f9d011a3f84047901500c63f5481485e113fe19cc33888bf133a272c04c809527de40624e5c08d1fc203040128105027e3f2a479c0c3004e092c060802511e61b8c3768a0b028e272c2f285e11f9640a427c870f204923ce06180270496023c046838b11e6402459b8928a01303140618091011e4a4259bc9ff142a25142f28397203123ce8ff80c3004e092c062808f0cb21ad44798b371faa17944928a0f072e250a7ead0150cb640a259bd02b0cb6414a479c0c3004e092c04890491faa407c944834d12491d7e27083ec80231b9400842258f5e0ff201fcb37118d00463758a1f2b36018c0618091011602040478027011a0894479838712921bcc49891ff072e3f3c7d090491fc640ac0828349077e4064121824d2b76402401f81f1057200443af8206ab77023c815808b1f4209cc1099039056e2312112c6f3066627ec00a802712620d4c4b38389142225244558225072e080c8044a1187121d0c2cc48c39186284414b8946ab4b0dfc823559bab361b94ad255b392620d5c47955a5811a3f94047902d208e0e1c1bf8948ab37566cad295b193f618344c855a9934a11144ee55a58dc60314061802713c21ba435a824b2b3b41a42f1901cab37282c06180270dd2092c492901d068a411aab8c14f1fed559e3118f3faabe247a79cc6232acd3826ab88ab294e738242b1855f14e5382653a856d1b4929de53b8db50ad229d253bc5630aba29da560cac10ad23cfa542ca850ad2158c7044ac781de) (q (ReplayFast.packedGroup 6 0x178420f847d285a50bc4008071046618d47cb908f0b920134455908d056a424439f865902921ee43e18894915709d4a5748a78bc2107c16c86bd01d211f43c1877f0f121ebc3dc87cb20be10040a4869d13d612f41dc83bf0af2196422e909b2cae428244fd0930d7a093407484211136428c44f878721f6425244fc7b30e56417c002807091370b64074824d084253ac84786bd08fa09dc846803900e21cb43e5889593d6224e2b384bc89ef0b6435e824d01d209f4141908f211a17a427b91cb082a50bc84b878307e6222e18383ab2115162e852873926ea13b4288850b0bbe428484f848d212a0b9438281b90d3a20543f1858b0b461b94272887c910b17a41dd848b0805220e276851129de4284268848d0e0a06e4a3f48819102416c21093269103105420d907290fb27bc2a08c1290f3015409548739c360da465b487190e20dc41b48de690e330fc1bb8c7690df36f4710486b9b1237141c68d7290d335ac711838d1b7d219e4338cf5072e361a433c393071e3372431cd8907260e3c66f485d90ba2eb45e2839717b121765d58bc3071a2f22356c6ad0491215642a8ffd02a6451a42ac1691f8d214e4c28aec8f8b0d7c6b546ad8d5a0a3a3ddc16302a64502231c7bb2246118c84e47bb88ce117c84d477785ae1cea393c47d0b5a107425e46a580361032224c45f0972196c3e287bb089112e622f84b88d4701349fa462b8c56490c13890048c57099c13490268aaf24644f84465955e045c52543cf98562edc1028d5886270c4c0e881cb14490c4e59681c914510a661c98cd6852b34ec6d7838d1bf5081e6d98d49071a381a0d7cbdb0ada28c20cdd0e9275e3ec20c5c421082a41720c4d1ab029e48ca01fc42b266500de83a84272669007609296168023007414a801113b218a44bb401d803a0a540088389128e18a449c401d803a0a5414c401d806e00741be83130cde172414a80110cfa062431590bf011602340cd885510f2062c0d7401d852a00dc045808d0ac600740cf8872803b158c1038037002200740458029004a00540138629007e2354092886086270a5400883130c4618744c6431380220a544fb862912fd0626045808d033621cc4618188852b00dc103829485370a5c048808b011e023404c90c3216211140b68944852b00740458029002a009c14d8295217221a42b08312852b19dc14a43138cee218a14dc677250106be44f866f113500de0d780370533004410388ef0c522352103c371002106be01b8011040e06ba14ac8e10ac2235a10ac0e92165081e1038675002a009c01b8679044e00443038215052a18bc311889a852b00444bf86251115085605b801526a5081e01b867500220c6c103862506e22392103c37110f906be1bb8371119d00de01b80c1016e0784b0b8125035e19dc04041af806e00440d783770022256c30e8962835f030405b803703c2585c092867b010326644d38561132d00de19d80c1016e00dc0f18125010219dc74c40818676030405b803703c604940d78011010218744ec855f136502064e9855f135900de04080370672085410381afa7a219d40d74207802a009c1038222842b0304012801523b637ca103c1dd016e181c10a867717ee09049408206842b004410a861d13a6158c435421593b2158c4394207802221bc305886a835f00440d788a70c52222a0d7c379002100de00886790cfa21c401b4081871200442cc82930cf219f401bc037113618ac4fb4037a41e0046008803713b900fe09590b9025d00de00880370aba27b2008c0110052009400a80270dca45ba01bc011018a00a401b86e7081500de01b8677134a15844ee4037807e231401b924b10ea19fc2b789a4807f023c01b8385129228640088081007e287c925887514320314061808f011a196414b86870d62219c8e84081818a00a40d7403f942619bc4294037802200fc01b8967018a00a4047808d0716252404081af8dda102a040ca13143203140618091011a287c3588687071e4c348ee855713b900de4b38a19018602dc048808b011e023432c82950ce619c430086a50712231419289a5006e287c4a482fb071e1194863403f802200a400a8027004a45ba008c03f0102004437493d1040e56c45054011840e00fc1c480810022250c9e889410c1a24e2008c081007e0a4c103801100da08544b381af12bd0a4e1c488710b310856103803f0102004403683a3052606bc061803f040e009c1258081002201b4303828b043256c20d7c0c301820e24013824b018a0244047808d0c0e1b8c14582990426221437389e10b421ad494b81af2602156410a88ba8527030c01f8207004e092c040824d002201b43038a0b124a0e341458293042622fc14b89e113fd081e372820685330a6493289008533224c1c689348527022c0478292840f177c01f838901020934008808b011e25243798931040e3fe42cc88c512ce0e3414a8a13052e0a4e14990c0852b0244047866a852700d406b8091011e4adc1e792b4840f0044040803f0de624c41c489490bbe0ccc12680910116023c14982b310e2084c33e8967059e27ec1c683130ce619fc50c8a13134a187c14a82070536119495b42958122022cad490d2840f035c01a95570e4e1d6c1039253079e4952149d1ff1262252402e80c3016e0244045808f011a16644628967071a) (ReplayFast.packedGroup 6 0x6940d481a7210e4224283810b028109be07381c700c611ec0449483212607e4137941b0352069c84390890346548a395c1c5028112f60d5909484df09bc9de908c84df0bd4a1781c704de0eac13083af16450c1623d8089277a423425e9099060a09bc2d191c100fa425c05d80bf082a48b447344bd93ce177c2fd957a860b4ef4846847b0f8609bc8e090972222105425b426f849a09f446042638112107c8518415212e01fc84981f91022422c073847d00c606b4a2393e304c507e616882d305aa0b64848908f214a07e413e953084c7105484b841f2146013403d93bd049a09f4460908c849f093c0f782d508fa018c07480bf0942126c850909b0112098c84581ad0b521fa43e1826f082a524484b426f88fa12dca48911084c7022423e80631022098c3d987af27c6506c11881b703660d04843815f2111098e1df826f07fa179485141c39022018c84980e904c600e4038872527e24fdc0e1908f05aa07bc34d8231214a0d04250849b2142426c8df88e7036e06cc276908713e642220e1c811212603a4131803900e21cb43e5872b0f0e1c949f884790386177c18290a50942126c850909b0112239c27684f9210e3cb4844909503621dda182d09304c603a416c889f0d7a477c18282b52121070e23c80e928f6426c24d90a50d7a070c25e4147828e421a38cc019005e1c640fc81fb017e03cc07b80f521260b3c0fc9091056a427c84e908b0b5a00bc205840d0a1e17ec2df90a304ca2b9238cc509081602fc9fa41f583ea09d412244f787e2429407982f10bee09f450443f189ee0fc484944f7850a52c21f8c0f32922425c1dd83f126e64fd427b909c87e303cca48909707e2012c8468635211e09f403e4635849e22142f487b327c6472a318d48321250fc607984ed07e2421c31894910776425a1f8c4f907e24284a4184932126226c84e463181e606f40a0801726e64fd484e84f7050a424a137c3bf0906239c1fe8077214a17a4847827d296101de276826f07e2421c0de807687e313b427984f9213e42842d9939a80ef03cc0a08f2d028a271400b908906820bac17782f126e64fd484990952122423c84e824d01d207cc03b426f89da033c25090a109f2421c0a08017272d04061dd881108fa0044080833d0b96424c07486bf07e2179484782f104de0fec2d3849b213612e481789788b4f03cc032941701a6421c0df958284df172c02283bb0f5a1e9c4bc909b0f6a1cb43d98803102215ec7cb8101067a126c84986bf04de18d22bdc0e300e109be2f090a50bca423c17880690f6a1cb43d7801108fa018c074826f0af63e5c07980d3034a506c200c2d721290fc645383fc867b04041f990970776181c079881108fa4e348468fe1008a09a438c908f04f24fd419e8019182e177c2ee83fd15f21ecc1b8966682030fcc84b83bb214a052435c9093271a0fc4846404381e601940219097077622cc2d390930096423408090a50d720fc613488aa82033f84846909707760fc428c86070022204423e82eb2886428427783fb0f5a1e9c4bc909b0936505c2ee85171cb9010e00880f3009a169c005800f077e426c0218101093610042f2908f05e2505c0ab9086880303cc408806508fa100427684f309de421c85081bd00f63cb44e29443049a42241789093212a06c484780e923d9010e02685190c0e204423e83f1214a05242f090930df6010c20084ed09e613bc84390a129ce01ec374827909ca181479440438d72178407987b3100650c402145a79022169c85285e120be1ae43d9880300861bec126825d04d218c4847908d0b9207d455b45a781e6204423e810107fa0fec2f284ed09e613bc847908721420bc40de84a11389040600880f31022019423e87b10f661ebc9d493e30f8e169c0809093116e22ea080c0f300ca0baca2180d3282e428484a81bb210e04041a388de8b4f1ebc3e387b327c603cc408847d094242842d388bb21264e349fa908d049a09e4460d08f117f53d484a48bb81d21afc25e48b38292429435f881101d222cc250849b2142426c27784b9270e239a459c149214a1afc00880f310220194074847d11661ecc3d793e30f8e12f445bc5a7214206fc06982d105de0bc4848908f03e6179412c823291670eec079881108fa25648f183fd210e13b42f281bd138a0bc4847489b87e6425c1dd8149214613dca584811884210547cb871587e6425a27bc4f711363e5a2bdc5df0112426c043909102921794852908f0cd21c5433c873e83871084245881128f61004400909b0af6070c85048ad81a2278c05f8491091e125484c909b214a497484988ad214609f492348ad877e423435d8265295a22ae2f090971fc2106482f88a7aafa18d2114c0610e8208a43e0800f0895224e043940e90270d1484a47b984b2093c12b90a3211a3e5c34e84a721391a760a490a30d364ef47cb469b81d20b8c12b842129d512660a99086838711f40e188130f721ebc3e183fd13d60eec22e8499212d070e16c86bd01d211f434d869d0cb21c0c44983fd0f5e1f1c25e85a30386225684481b12129224e1dc83bb2cae11ac84b480180160b6435e80e908fa018c3a0922f0f96224a0a4c26d0bc2107c35e80e908fa05241fe87af1001052635e80e9083e11f40a488018f8e22520a4c3bb212e003c00286bd05b203a445383050566)))) (q (q (ReplayFast.packedGroup 6 0x1dc8518275211a040484e82792126004403290970776057c84381bd0415057e00094b104ea423484b8045000e42641dd8077214610647f0806501d2040484e8011047a0e448508489212a06e41a0827921260e9416b80f302ae13e484f83fb0b6e1eb43d887a70f360f741cf845d0e0a133424a90a4800f001c074c24d00ee428c0798269008705cc84640078002001ca599092800f03cc03b90a3002200040038043214a0fcc84a86bb02be52c41d280e882bf428c85286bb05ae0bd484b8479093a124424b90a1213a1b6484d847708c606e42158089133e2212074c00104ea423484a82d7037a01dc851801101e6019406988f5047a42440af82b503e2422418187450539010e1789590800f421c00394b0801b0ef49ba40078002425413c9093068e001a000c077214603cc84794b1049a08e4021909f07e6141c850800d213208dc9cb921d2122006c019908d1fc207cca3295f70bbe142c9f990870ec61d6c10482b521260d24000400d8086427c28390a107e6425c11c94b1049a423c03b90a3002203cc03285e508320eec24483fd0f661ebc9f187c727e64244177800d210e06f4a0b94ab0936427484d833d212603a435f84b8801b423ca58824d00ee428c2f28043213e0fcc84b84190776141c850848907fa1ecc9f187b127520d2411a800d11bd010e11c94b1049a423c03b90a3002203cc03283f3212e10bc021909d092a0f0484c83bb07e2424417790950722505c850908709120d3471543f1a11e01dc85183c12132179411c8043213a0fcc84b842f2962093400880f300ca0fc4066909509e24fcc843876b0f6a0ffc27684ef028a3cb48508341211251541d194c289e30d343ba876b0f6a13cc1ff43f1a11e07cc16d8291092a52ac1c8941709e1010e11c94b1049a423c03b90a3002203cc03280432132127c11b909105b607cc1f880d3282e06fc278c1bb210e428484a9089293613c41a68747107a19642ef87030d690fc611c94b1049a423c03b90a305d6425484980e90d7e0d148ad93b50ee90f0611c849f296201dc851801101e6055c8439417243a0bac144423987e601dc851908f214a178ca58824d212e0f0411c909f085e1bec31c87ff27ee556c84a4239a14a0f0484b80772146423c2f194b1049a0fdc8468fe10472472c215876b213a1e7c2db86330df251b21e0d09700ee428c84785e32962093407986b70d721aec84e909304fe42347f091cb0ed61ed43cf83c1213e141c2db90a10e6e123484c841907761c7a1e0c42f0df618da11cd08d1fc24afa03bc239213201dc84a423981e608e4847827d0bf60ef600d93f4847303cc11c90a5297e0a7e00d9394847352c484a828521260d1411c9087000f001c0ab909e847303cc9c5908d2962093484a94f5285e1e0c1429093074a27f484e84910ece1f8c0de93d7272a006c441407789ee423c03b94b08203040438a420ba956429435d88aa80030fcc9c694830bba42541f9938d2906428c7f0908d04d2425c07a813304164264000939700fa13b400d82790d1a1ce41a8847708c6347a105d48321460fcc84b848907760cf420c909d1c562b1413c908e8003520c851938d211a09a407a800100fa1d2413c93e3298a423a0dac40d0786425a003c00700bf054c7cb4007874a0b5c17a81b501e6141c1f9921d272a01f48509097211a005400d80070f3208e41cf80cf0e0a103485285f50c020a22003c24d280a50bc3d48001298a13b4847868d0e7209f484d909d21460ef44bc400180d606d402f9135143642240a7815301fe001c000800d21163e5c28383f3037603cc850921d00fa4234126820b0f321e743ae942f298a423c13e82792146424c7f082d704120ad484888f508f21244a2380e92139082e0a98f97029e422c079807d049a4e5400d921d211a06ec04681b50472424c13c8285211e428c1708fe104160da41cd837d030908e603582f505ae0e941cf8705214a127ca3294bf01a608fc1444237893e03cc032808f05de4254069941705c206940dd908721120d3411c87490f3a1e1c9f1912b211a07dc9c6909304aa0e9411b839f0736177c381837d0d660aa435b82b3060508e689a84ed272e006cafb407781e64e2c846824d29ea50bc3c1876b0f6a1d9c3f1879b27521d8ca10828521260e941a282e107e2429403b9091011e0bbc11c80cf037606f42d38811211108e6177808f01e60194ab0909d049e034a03bc3f1214a03cc9c5908d0c0e0ad414f83030602196435b80ad016203a41cf8077213a1c0c24a84d10e2e1aac36085a32142177c40e8587080620242a983c10cb904ee9dc9086801306d402f834d0012506ca01942f001a08e2004c007001204ea44bc08703e64e748f6908d049a095c0b98f968e8f08e43a39134910b1af4a83414789da13e40a34811a26a421a401c47f270917ee2fd8a0d08191dde03280f501a50b7604382dd2835044632c81108e3f0ff482f85df0bca429484782791406305a283c3f3212e16cc283909901e61ddc84e841508fa0eec031939700fa487400b824d211a518c080908721460fc4a41827d214a424c847807701d207e41a4909506a20fec48281b50e3d1dde44b86772721141e4f38503060b1b942a7426f80c611ec04480e704de105420e8263212e427c850807f212607e40d3941b0fd21ebca178304834f) (ReplayFast.packedGroup 6 0x20ac0e6c65904a64242058c0e7213a124c850848f2136156405893fb0fc605c42c481870b4607349d8908a80bf42940859089036206948478061010a03a402f827b288e1cf4a0d93e30fc61ebc11c84ed052242642f48403001e5232148c4ed021642240d8802d0a22142c850909f0e0a4694a42909c8473042c844808501d206c40d2908f00c209eca2387e527c600b414890a1047217a4207909884731c140d2908f021603a4015868f0cb2094c8488fad068208e2148c1a5211e01840859089010a03a40d8827b288e4f8c0169457213217a41a294bd22561ee412d908d21264e347cb427b8216123424584872142426484d93bf28b5017e00086f100bd08e60859089034a423c074802b04a642441a2823884a70e1c158423983620184042829106fe3eb41c58ce10ece50bc3cd941b0d2a1b3a0d2c34f0056069412541c5a14609dc84641a580021bc40a240e985ae429407485ff05ae429407482d1005609140e2800116c209e413d908d1f2e428c0d282392139082e21082631f2d07162009092834b0934000827b214600440d2948701f207c20d2c49f0416426203cc49f00020bac3bb8015002201e4851416f81ce423c84c81ef23921dac3e58007211605bc39386bd0d72424c03f90a282a303f493c40b385d650da02fc6f3028900ce00082d105b21ddc849400984a60964846938d2125000600490a1038a421c1de8f97000e422c0009099019e02ec0a89395213e006c9b34009877a3e5c0048033213a039c000909900be423c0d280cf017611fc90e9395211a006c026840d212e177c21580b3273a0e42004c033213a002423d909b08fe4284000909905c255dc84f42e180664274004847f2142071484381bf02a2422a004d09500664274073839507fe3e5c0009099019e02ec004908705c2142c14f840a85c30f7484f400980be423c019909d01ce02cc0d282e1000242641a68009207a13b41268462816700cc84e80e70002426402f908f019e022404280b3213642241e381c1210e425400484ed08150ffe27b908b07fe021484481c1029a421a1ffc05f211e141c019909d01ce0e5402f908f034a522a073c0e301ce13c21cac5df072a3e5c0009099019e02ec14f840c872b177c000909900be423c0d280cf072a103439883c32136425c044803b04b61cea1cac05f01d3141c847400180be423c0009087212a0b84019909d037a422c07380e91f2e108423e83950bd20ffc852439584b60e521ffc033213a000484381bd2116039c23e81c1211202140d2805f211e018484a82e10fd21f0c0e290a10b5203a47cb8421096e117440186b70e7a1f8c06780cd0bbe179435990a30e061b8c2c486550ab2093484d873b22d600ec84b40e980be423c0308033213a000484381bd2116039c23e81c1211202140d2909505c2506ca1787af017603a49ca8341009a4edc84b84ed050b10549ea40e980be423c05d921d00fa423412694c480030004074410182023e5a000c033213a11f402f908f000206ec0df8f972112428484a80e309f220b2019c05f211e0a14851825d00660ffc84983bd1f2e017c847938d117e4232019c3bd1f2e001c84580330413053c843403380be423c84a82e1038242241de8f9707fe424c9c6908d03de1d9c3cd87630eb60a1485180072116069405d80cd295a4e541a283a725ce3f8400c803307364244aac820887ff017c1de8f97050a154c1ff82f50511154e05d921c850b0ef47cb80072116017c847828521260b540728552850b02ec06682850dae0c8c33f95288aa70ef47cb84a7211a001c845805f211e053c84381c1038a154c84a9089214250bc04291bb090b122424290988aa7017c8479095068a44aa242c48d090a429484d83c7297d141e170909480bf017c84584f7800e06f403bc4991f2d017e1ff81a5038e058c7cb827d04f2053c8519093210e0eac07281c1038a42541d790892142021402f909d08fe16a435f83150b7a255a02fc3ff02c63e5c0a7908704f2424c13e90a304ea017c05d94ad272a006c03b90a50d76057c2c5909880ef0ffc0b18f9704ea09f4a56909702ce427c0a79087212a423427b8077213113de300850b2a9513ce06780bb09a1038607280e109e3422c0038f9689df1adc26844cd905e4252181c2d906050ffe1ff83bd1f2d118e06780bb28fa4fd202fc24d0176017c7cb93f5009642341348261072318c4851405f8722017c12683ff817601f21f8c26d21250f760de83c182ce422a1dec163211606f424c4391a10e06f40f8433d891612342439099214255dc84d43038d760c1a16bc2e521290a769fa8f96847b127c20942398022425416b82e52126429407e8495290d08de0809086846b03e4a0b420b88fa00e421c857b0e5a1f2c071820b214a1ae4a49420b88fa00e421c857b0e4a4fc424d84a1213642841df88e709f213b484380cf007210e42bd87250f461d340a08f2d01fe422484a81b10ab205c42b7844683e3058c845415fa12e0eec455413b883e22ea080c00701d3053c84540778796001c84583a703f6428c2ee82690832172c5a191bd1ba5001e07980772146000484a8007213203a4a588275211a040484e815f07e6425c7f084190276427c45685b7273e133400b867b0ed2342c1a390868277057c07981570275057e1f98001296208f4003909901d2)) (q (ReplayFast.packedGroup 6 0x1c1e0413d800e12f484540b1800e422c25e80b10c61044624d82eb0eed042e0078001028102c600380b121320406845800f0002050428580e982ce427a058c00f000202c420e909f0a1a0502058c007211609bc84d80b1212e0f1423e806301fe07e407380e9001620043f490a50f86126c25b845d08a503fe003908b001e16a42d680fe81d3001c845826f2136003c0589097009a0f1423e806303f2000407487af27f20fea074c0e7001e00043e3941b096e25ec0b3845d02822e5484f40b188fa018c0fc80072116039c0078001082a0eec9de8141027e4234276834107f61ecc3d793e328360eac130912b129e22248de908e8073001c845847d0936128484d90a104de098c2d488bb2145000e84c908f000642340f78039214a1a6c8e48f97285e001c3c1908b075627f2001c2d500c6039c23c80bf001e000434e90a50936128484d90a101120efc10580b10d3e511c3f4941b0bca4f8c39287af21460fec0a3834100064e2c7cb40b1801e00040d681b72116421c00380b11f2e239c3d987b527c61cb4074800280730b5417a849b21361284850820b0112039c23c824f1f2e00e40e1873b035a422a07fd09f28c64282074c341027d02ce07490a3094a02cc87e80f703e23e5a059d0930d9a125400080ff213e044408580d3011e4244080908f0bee1acc35786e30165042e032806702aa3e5a080c255213e04f408583ab2116001c080413d90261dd2085c25505aa0384085411181c20b4417782f1212a42448478345074a09543ba810ba85e1e0c18082b5211a129c080c1691f2d03fe366849509a2133c84980e10b6216dc850908b090a06b41d58101211e018412a80ff0bbe4f9c177909521220d142cd82dc8203424c070800100d20bc42fb89bd11ea09dc357824d022103fe0708001112e058c8488f97011e0bbc03280d281d3428c366849501fa05447cb84d102d2427c2db81f0816719bc32640b1801e00049fc407186fa0614844405f8282421a02ec0fd0165003e00790870202003c24c400380e2000c118400f805a003c852805d047a017c00790a505d6424c178908f04aa425417790912852017c00790a505e2423c030810b21124254177909106fe07cc175909301c205d4068808501d200b43b1942f2842506c15184830cb202c202ec05f001e4294178908f05de4244175909301c24254068810b2112177c2fe85f32132428c12c82e0801f017c007909305ce0ba484a9091211e01743b180ff0bbe0d147d640ff80ba1d8c02f800f21260ba4847909505ce424407f9099068a0b7a07fc05f01a2533202ec10b2112017c0079093212a0b9c848837f05d2423c0f980d101d200b4a1082a30cb2196c058400f80be0344016802b001e423c02e909901fe180c209813d048d03fe02e9099001e423c02f80d1005a08fc206405d801e423c07f8f9704d60174085908900be4254176909106fe03840ba808501d2122ca238787034a0e9407090b3060607120d2c10b2112017c007908f212a0bb4848837f02ea038404280e901fe3e5c02e848b0e7a1e6c135838b05ea0e941ce93d9163e1c0c382909d075e4ddc85040ff8216422402f800f211e4254176909106fe0e2c05e801728624254003908b0752038417a90b3211a09d41d78b1e801f017c05e8017001e093412b829c801f03840ba805f01a2042c8448085005a03fc850848d001e3e5c0d2909927ba0384a5e9094834b03842f4939d211a1a7401dd4a32139003e0ba80610216422404280e928361ebca2393e3000200ec84c85e9239240f40078341080613b40a2403b82ea042c844808501d2017c068802d000200ec42293d72146142c21d909e8077522439d85df007606d207fc02d034a1204245909d01fe42620d2c0e1212a05d40859089010a017c068802d26f642642f494bc82eb042c44a40ff8a221ce2058c45b2135017e84a81a5211e01840859089010a03a407f802b0362017c058823927f608a423c849f0942126c3a090992142426c3e0855902ea0efc1bf81cd089508a602f80b1021642240d881a5211e021407480250056000414885df0bfa17cc84c90a305ae0b8484882530562196433490a1213612242ac822885c306c4074802d03e60dfc44993f309061d8c84d942108b6196415142d78002096412f90930eee3e5a148c05f05220004158c70f0a261682148c05f0162042c844808501d206c40d2908f00c200b4012801f0002034c14887410f8208e49fd80ff00564284158909b0ab205d41bf909104a6196422583bf04790ac6844845b00c2196433486df21210a4614890a1091208f684c851504790a46000827b213211f484e82910906426a148c291098e1324b2b86a10a26167a13dc511047908e602f80b1021642240d881a5211e018404280e9005a1cf413d90a1047211f423d9099213614442fe945a847300b402f810b211206c404280e9034a423c03080b10e7a009400f800108f2034c13d90a10f0a1d9c015909d21fa527407b908b21263e5c1d48257060e1adc11c90990906426c14885df27e64244334825285231c3c359427b8912426411cc5fd28c902c600f80250002035407380d3092a427202fc10b211206c40d2908f01d203fc00f802500560004852805f01aa039c069909d0922124c24790992142426c2f487050ab202c440a87bf0d1e) (q (ReplayFast.packedGroup 6 0x35407a80f705ae424c84e814705aa11f420f80ff229a1a7a001d08f001a002485280b121460044032800104b2017406984950006427202ec0b12146096400690990bca0024852800721160bbc848909527e64ed44174043801a426405890a30066423c2f2803b000e422c01e909304b242541d483af166100f600690990012429401d80b121460044003908b00ca000402e82eb02224274069909b01ce11f420f84a1077e42841fe85a90f5e1f1c01e84b680670024852803b000e422c17891df182e07d425e9091003242349fa8087001a426403180b12146035407a80f72126427416982b504ca11f43f0400d8162428c00490a500f2424c00680f7213a1afc019908d04ca001c845804300c304ec3e44033806602c48518009214a01e4849800d01ee427435f80bd03ea423c16a825900861f243c38150808700cc05890a30012429403c9093001a03dc84e86bf01c2127c021840c806702c48518009214a01e4849800d01ee427435f80e10022019400785df0c02423c16a825900661e0c3c4942f0f9608cc0f681ef211a012c018804387860f1c84b909b085612e2019c009214a01e484980b121461804847825905aa003407b909d0d7e0542006c009214a01e4849849f007602c48518011000e422c032800101a60b4417882ef211e424484a825903e600342ef8233285e1e0c9d58042801b001c8458009214a42540d582ef2122021c03c90930162428c178908f04b2018416880e10076003484e86bf105e1e0c3bf942f0fd21dd423d847f069a426c8509087078e09ea004c03b0162428c00485df0bc61784847909900e242340fa80bd006501c605890a30012178484c85e3211e177c01d8071017a1c6412240718162428c01d80090bbe178484c85e3211e00ce9fa8a0d0d49003607b800c801300cc84e80b12146002484c803b00bf4de484b841900764de407b80b1214605cc8468fe104d217745a140338012426405890a30292424c07a86b900764e34351908d04d2057a004c03b0162428c00480bf0922125c84e909b0066424c9c686a3212e11dc88885dd1fc210ac71e40338012125c84d8089000e422c24e90a1035a124484e85a90162428c35c80e708f202fc341803b05ea0b6436c8033114212ec01ec6a3222100ce05f803b0162428c1328042801302c4851803307e200cc05890a30022000407a94870012423a019c0b1214600440008033211e00f484980f5290d00f6003908b212a06ac1d4805f213a120401e405f80762b1201ec0b121461aec17a86830076427436c88a511424f62019c007211612f405890a3002200cc01e909301c21aec0a880610162428c0088065001e1e0c3bf942f0dc208cc8e5909b03da42341e3804b006100f605890a3002200cc032800101ea523c8489095068a4fcc3b3879b001e000401e805f107a01c41d0405fa7e61d8ca1081f3000e422c1c782a30d2a073c449403d801e0004a618071073500ee05890a30022001c84580650002093401d909304fe03d413c908d211e00f405780ad01ce427402e90a50bc6472c3b3879b00be124440b830d09a242541a283a7073e1c1485085b101d1017e126803b212609fc8468279211e000405890a30022019401e80e7213a017485285e323961d9c3cd80ad015e03d4003908b001e017ca479091212a0d141d394c3073642241be81a302f9017e84c824d0076424c13f908d04f2423c00080b121460044032803d01ce427402e90a50bc6472c3b587b5001e123c249909b2142471c41284ed00bd00f601d909304f2423c28380b121460044000803b212600f43bb847904f2423c12680072116019408090a500ba01e4250909d2132428420f85e5035a1a7a080c0b121460044000803b212600f43bb847904f2423c030827f211a0934003908b0bc6472ca178101283606b48508493034e127484e816f213d0406851908f0bc61a0c044855b2136125c302403d8076424c13c908f049a02c4851800721160b4417582e7214a425484885e30356224c19e80e88077040484e80f7243a02c4851803b214a1aec00880650202427407b800102aa124406982d101c20bd41268007211642340ba908f11ea08fc1d79091059e0eac09e8087056a00f445a94270d262f520bac0b121461aec16880072116178c0f78233285e1e0c266403b8162428c00880650202427407b800102aa124406982f505e200ec14441558202427407b80e1049a02c48518011000e422c032800f000242640aa8175034a429424a80d305e20bbc8479091212a021c0f993f3075206ac8f6876709121d6485081d3030e53ec9739088834b4264080909d049a02c485186bb007652b40af403b820200ea0bac101213a4264070824d0162428c003908b03a252b484b8419077605d485283030f56417a0bac0b12146001c84581d10b46055407b80e100220194000849501a60b4417882ef211e42449f9942f0f0613bc183415581ee02c4851801100ca00042f285e1211e429417894368203001c8458101041104ee3c384cc8203001c84580b121461afc12680ff212a20bc080878921321f2c23e813a82a30384003888a828f0b5423e841f0bca22ec3e387af285e4e9a059c0f500f902c611b8607021613b4058909d094e02cc84690a5028e427c2859483158a52b484c909304fa425c31a908e828f) (ReplayFast.packedGroup 6 0x12862c791028937170c30485cc89330d6451f4497892e12647bf86271d11126630d860f1d05125e5a58b870c1a2e320c5c18b20ee26dc99b448f846e4c6a246d26904b640d20c5d4150316419a245d65f0d85121e98d930b0cb64aea242cf811f06550c7c843c1ac560f0464e44838efa443a240c4810fe2535c740862f170912062408e932aa62e4a240d4d529ae18845a5446588ca1594b4b44659e6e157c77544639eee15747ac403f883200fa225d38d22da0eda223d32b267610549a842ffa6724d3c20f935884eb09d4a1c42f785ee0bfc60c41b7a14e06dc8548467234511063439316884b2e4c57482fb1669104e91d92290bd247ea0dfc5c1037e16e2201c37706e2313a200ce3106d2333a1ffccbb06d2387a1fec15302963ee21fdd0ed02ba3f3a1f8c213067d0f766fe8f708603035ca7542dd86020b7453d43c1996a160464743bf9e3a3d9a1dec5770aea39921d5d32d2582196c99243a98692462a1d0c56f0ad62a421cfd56b0ada55fa1ced35f25490e6e1cd85210a72351a1cdcd2b0a5a34e21cad2d121be0adc9754391837a0ecc78a438b81fa134211cc4ed1bbe149c73c4237847208da1c0cddf1cc614f4791437d8c1a170c9a6434d90122ffa19ec2991b310cd61b88c4486072a2c2b18e108603295416ec2dd151a0e5c52b42e1a6ee0b82176d32f03c216ea170d37d09c50b7eac381150226322216ec38f071a29b216cc2d9240e1aec91a42d98d7e1ae490542d786ee386a16ac3712b690b4e433886885a338841b48cbc85730e5ca1f42b197963d72114c6090451057e309815e85430b5485b418b883e062a049c5c9012505ee2e4817a850b11f4142429d84a253d2052c1990149021e0ca80868523020ca5440e581ca0cd213ec0170f2d09ee28f89c284f3188caa7426f878613a2136ce591ce615e473342658bb20a049c74259803600b409f80bb272908ce1718232811302244408425083a105c82c408981120964218842920c1096698e843720a90226044931e84af30149b24253a69a0f4c22040af837e02ba116d44904da096466582570ae6094c66486e90dc61b9c3728c31199a325466095130d1621243fd8c6304ca0fd41168afc84db0964665825319921b94660861318c509962768c6304b2332c12b857304a6332437186e5199a1aac66089d50d16184c1fa82292686192465c42638a8e139212cd5a1194641bc2b18a4c84af095c1298cc904c6099428c826d19961bf441c87210d8e0bd41378c4d283e0962131c25304da098a137c26d06ee332a136c2650a8e37bc642426982020faa132c265189a563412c426586ee332c1ae86e91861098eb0f8cca84af12946f78c850b7216f42a38ccb04ae09665268563194504de09b813527d907e60fc84e284af0774ad042538cee31ca044c0892665093e99784cf0b71091605a8384847b173c3c781f4847308e47c686911f2108e6343868b1f1508de7c78f950d0a3e4a119c48b0bd20a82114c5c32a2641aca2942258d1601e2105c5332d0639342958ece8413015c3af41f98b72593c2dd41f5865a0cda0f9c5d50ca107c62a3870083df0f2cafd4171840a1fb43c586dd0b9d05860b8816083a73c2c2b28f7683a317dc9a541cfa0b2118482b41b7a14e46420dac1b5036e2d4a0e6c37306c233a20e2c019005604aa0e1c0bd2ae506de59d81b507a22d0a0dad4d3167506c623281150226320a0d6c6872d4106ae5f78dea83530e341cb8ddc834f067c027819c834b0a5cb1a40ed821205fa043c109010d0296076804f014905f65f78cee82eb19b4339832482e72f2c7bd416f82de18243098b4282e30974315416f968a187c5c1415f8c1a186c5c240038006537c0af86230c2e3df20afd4df02be3e120b0c62b04b60944809415f8b92537c5d4415580be188caaf4151805e19c415741498056005c111414789621b0209ec3e509d104ee9cc8338822315ac725410b8ad63ac2080c02d003604a2006c00d219a42f415a90c481ff2b640898cce81d303a4879815d1fad03a60a581531f81039e2ba8f3081c33c4c2bc8f3681ab3cec78b8f5a816302c48a481531ffd02c60b1814f1fb502be9d8859e815b0fd42f84095a0f641fc382904c811322042169062810f06ec0bf400b8cf2002a03cc6090b86439a03bd53b10a901c614b838080c70f2ca4b40618a9e139202fc6230ba501760e482fb240a482c32d91fc808738242b68ef0807b19c433f81188077563cad3403983760cec08495e080671a142e38094801f39840ab816902c1001623f80dd08c215640b8875727f61f043998447000a0272006c00d255e0ae4927400d85760adc9244003a262454ca658e928003000c000800f027e1bd40854003800601da005c67f099d00261739308800f034487a40038066177c0038003007a424a001c00d213200ec05890a30006017c84e4003800e00cc2ef800d2132002485280b121460044032800108fa107c35f800305e2034c24d803921361f1c1df8224800f02c485180f5212609b405890a301ea424c07b909d0d7e003484c841f08fa001c845800b210e03fc03088ba801700cc07b909d01ea424c06a85df001a426405890a3000e422c20081a9083e11f4031804327e21fa400583fc80871afca384033801a426405890a30022001c8458033211e179402180bd017e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x192c09289c7095312cc07444a180b6031c05c966f27260cec4d481fc82c30c04961812f00b64f44373816087af016c09792fa860304bc96183010dce016a180c5e711b5099630490f082c324441b08890825f0c7c02d812f02c21c04271911504ca0ec20b0c12f00b6151c1a1857f0aea05849c9962d018e02e40f181fd12e9058609784ed063e016c00f80130e3613240b081dd02521392097c12f09da016c3718300825f04bc18f801f00260cec837812a825f13b40338065003e004c38d812f07ae128442b888f001e16dc8ae850689430c7c00981dd283e300c9a4898287af004c00f812f09da1c6c18f896f111e07742e543cd88364a0a180c52900b5064e2e3899a82c3016c380831f076e0a042c540c99fba058c8a5406b829e3f7a02dc05b00d641bc18f406b8b4e032c18f816106360e2c03580c900b601a4033806503260dc41b28351119243ac09280e883fb019c0328077111e13840fe41938b120322035c0c90b4e0c7c0b0831b019601ac034806700ca064c1c5855106a2457404485328327016c064831f03ba169c0b0831b00ce019403b854d0dea457427780cb01720d94481890d03fa0f54267867b1239032602d831f00ce01940648193060204946ff854d03ba01da180c0c900b60c7c0338065001e223c0ee854e83fb13bc0358065228a154c20a842d2ae10326034806701920d4447140c9931e016c18f80c9136a37fc0ee915d09de0f441ea89a30cf627e2064c98f00b6169c18f81610636032c89781250716167a02dc5a7063e058418d80cb00ce019400f801300b603241808a17067607f44c7812b00ee150c1a1838b0a490c060b0831f0192016c37a85a70636032c0338065003e004c19d812b03fa01dc2a1838b0a660d942c741fd80b6007c00980c902c20c7c19d812b0b4e0c6c06380b900d601940f185430942138c37893e527a20ce43268003101a25f40fd898b132643c44c040c983260dc4034806706ca27a202dc05b03fa019c034831f0b4e0d440b0831b0af5016e18f85a70026007c02d8129111e019c032800f017253440b0831b0196032401183cd06021bac38894790d5e541427443cd80ce004c00f805b025201942a6800e860307f402d806700d20c7c2d38013003e04a41a88065001e14c428c816106360bd406580c900d613a418086b105c63b9c30386050ded0c0601180132a1d0b8e1b8822c83fb016c0c9c8f100d2019c1a895c080b7016c19d418d831a064c882405b80d2019c1a8805a82d7054c0a79000826f0b8c180405b89a2007c009812b02c20c7c05c85a70622028c18d82f506ca2164488892b0a5a016c1b2806700ca05ac0b184f080b70d94488852d0b4e0c7c0b0831b12560c44458885105ea016c48186292a4a20cc41c87ed0e421b1c36184af096a12a448486710cf6249c25e891d0b521a241e683d703fa04da0b5c10f120654942ac883b0e4605aa2acc06b00ce18a4a9288390e421b1c25284210aa613848cd44d1803e004c095806b00d2019c4e4892f0272263c2cd852b0ba613441a291630ab2457a268c5d300ce13442ac91868ba701a4033806513ea3f2a1edc3bb07b505860b088a900d2019c1b2835110fd172e2b6885e8b5b159c2b289948aa701ac033806528d2243c2a991988b5314cc1b2891d02aa2ff41e989270ce224222d3c3b1063d167e1a1806700ca03a425984ad142e19dc4d1459b818e02e403380650e3604940f184ba8b1f43ac8a24589a58614ce1b289028a0f01ac03288a3223a445c20d8fc082c30934034806502c21f6428385d70b12195a0b0c24d019202e4034806500260084964853302c1162e18f80c90172004c01083b70a670b2c8ec45078a0e096c965451f8dce147c33b867506c22244295888d06824c14033802300260fac44c83d3232a0d041b093050a65162600980210cf2088a2c3c2971a5d15ee1b2892a8ab3019c20d842102ba14cc27093e521e5154e2168fd28a6701ac033806509de16dc487451f863e02e4034831b0c962fda289c6852cc512e609284ea863f01a40338351063e12e41bb835d125d0c7e961831e8a2313542e183d527d11346035806900ce144218fc513063d0d9e2e183f50b9a1dc4a29431f92061b8c499831f0972032c064806b06ce192c32486430d6624ac26889230dce1a2c488852b07ea147c2a3933c89a3240c06580c70172134487592cc8a3f240c48e806b00ce0194011801307da24341ea905502a6463a289c35d097113262a386e70e3512f648e891f124d0d9e1ae8a00863f12e4035806900ce144c18f8367097a1324213851193764602264c06900ce01944d8901886cf01ac034806700ca13241a383451f96109c8af431f897214440348065123a147c43f836702c21f64464821b063d147e9e888431191144e288890312fa0d4c1ad88d127a2221a288c51106ba240a288c6e50dce14441ae89228a2301ac03380650c1a1444264891107ea467c0a990668a2301ac25e930307ea2442285c6f30ca9141e03292cb04a213e612a900689ef19c43b944f183263e62277c06700ca1eec7e884cd829e3fd2264c06900ce131e1a3834522cd12f6034806707530ea493d44bb8a9e01da25cc06900ce0d4425c836511f912e6035806900ce25944a686e712a21b94374895d11fa0fd44dd9181068a457a253c6850d81) (ReplayFast.packedGroup 6 0x182e1b8860a8c6f19d416b460b86ee31020e4c1c9151115561bc8a2489332d841d842d78c16126437986370df20b5c30b85548c17188c30584990de60ddc6ea46379c36185c6e94635aa5617422f9c3790be518ce017801b044518c679683508ba72a7476e8563155914a654e8a9e877f0efc79a44998ba60ec418d86f304f309e4294827909322d0a315c3710781189605d96808c0301242744031824e00c22ffc55f0aca36d202dc05b067517eeab294ec8bef558c2724031823e00c22e9c6f30ba517ce1bb8b2e8be315745b945e79c3a1ca471145d38df2000a2e5c1df0b530c641db45a7906620243bd45938672085c1d0c38706760424095412f825e164c549434386860e822c7c2150d8116262ae8e708a6329642b68d0288d7150c27141f9a1fe150c0fc433d84da15dc2c08e5a83530cf4298833d1a26172cb1681a8867b0d9419e846a8a670a5c0d6433d86ca008483789e4835306a41b2829885430a8472742999a06157c683414d8d4e1aa406941118222053467441a9ab1239520a6c111035235fa088c33d071a0a6468a406180c230f41b68b2280c30da41b98aee80a715642c48ce8806b1b8c01a814d0b52014c63386ef1a2655d41aa8b4a80a7014c292814c80a716a40308a9900a6163a030c5a90b4e2f7c0298d971d0600d408886770cda3914747806118ce14cc2e986ef1a25174e1988e710b8a198c3c6880a80a716a401a8053153219dc2b78e4480a716a401a814d0dde344c08880530b970d5c63345a98dde053401a95750b3d014e33c8677024a014a2d3c6790069126630c8e7c829b00d40a68e710ac219dc722414d806a0ddc6e785610cee3722030c12500c100d637180350b4e05342d48499153105362d38035029a172c2b483651cf1172e1b28a98829b05341b285a7806a169a2d6c3190616034a2d4c5631ce20dc462d45a78dde11aa0a6c6ed1cc600d454c814d0dde344c09c93830b52365c2d383b30dd6075c19d8003028a04c489b45a98a4a05322d3c16d1ce1167e1b283791611166e1b08d128b2b1fac40296a0829b165401a814c8b2b1b8c01a83770a6314c454c45938ac22a3a2c7c5691cf115561bb8e828a63158c73844bd89b2155427e410d821a04f4018446b94b2158c68341ed83da15bc2b48e3a83db2a542b38a8e829b29f42b18dce8247054c0a58fc4823b1f64513856f167103be0de814481af02fc06781e0806b14c401a81112c261b8c29883b30a62077407740a586ae2c2201ac6e3006902760db8153003f007c7d4845f08ce3e9a042c36d06c2308201ac531076612f40888531014a053408e906f024619fc22e81870206504437786ed0dd64e0c2cc936d0a9e02e4b0c800318de46bc8f7907d2676438c1ef846b01d6021408280d7006a00c49a3809d03da29ba25ec1110a62029483784750dda58620a6c14d00c10c2604f81a0829b432c23a84e881df1bb42a740a581de132c088830902461bbc37686eb27064db42a780b92c32000c9a891af255a12f49a380a521c6118471b81391a010296052943b246e053483e458ba0fa054c8d7430981de0444030c6ed00c103be29881110612014c08e812303ba162c9f08595030a507c0cf80ef1139162ea9487811f85014e86584e90e6a2d3c9f080bb00a50c26298830927c254a40ee858b10c90c2692585930b2a0c24a0f458b859a507a2c4c357187915fe72285611ce115ee633852d18b115661b4835d184114c637185308a6714cc633455385165004144404d85160a2402694008a6314c4b264533840a2f7a1f9c3f32b29067600984832932034a029c4e509d216cc0d1819d08ea014ca5281848a6358b408845298c4a182c5a24525870e00e41d940a981de02a21d0c3a11c69004e0098fbe8a3f004ca03430980260c22283c01324e513c600990b889df004c60442c180260b02268c013278d13260099540897b004caa644b58026523a250c0132341120e009876e88b7004c9e243d780264dba069c01301a500c60098030870319e4336817a86030d7458440cb9d26391406583011cf10dae33f867101250d2e2af856b1c710d0e2b6856b151d0c7e00980cf2a523efa180c4b1264d044608886770dc60c0211cc23921690c06180831f1c9615742b18e4d20de2a4218fc3010abe15942b68e6720de2a4a180c3011caa0ddc6e543018602157c7348e6f1ce2373c736861d06d6316c29c9514860319c408842a18abe39a211cc4830fe907f61098311067e0a3c0e7d411076d05862b08e4a8223044471c855f1c6904be2b785631c7104462b08110819739547548e82818f004c70740b984720e0204fcdc7034501a60dd819503c1019e1ef84e280cb4754150405b802604846724023aa4a18a4a30402180423c6c6ed402186ee0d74689401f839e3e8a009c0210672016c373801300b6032c06386e30b41004e0118013003e0c7c034958d0252019c032800e80d3016c374802100d2019437f828b10f5008e1a58339004307ec18f805b025e4b0c18080210dce25c4488851f06c2271c44886e527a227044df861321e21b8c4e6402186024b0c097834307ae02e42d6831f060204bc96183d70172004c250875306764e4c0b080cb0046008433f86710446116c1408477013e0eda05cc4a10686016c06380b900ce0194373939312220d840fe889103c6)) (q (ReplayFast.packedGroup 6 0x295c2b78cea894f12cc25346bf86e22e6a32fc3770cbd16462c88d928d7300d472b469f85d2092a32fc6230dfa20cc3f686231822017c1b28cf7067207ec10c883519e9179e3708a5b0ac229822c8cbc70a26365218fc0cd063d125e10c876082ef050c0bb814488f71c9c1b283770ac633c213cc279092d112637a8590836711ec224400583660012277c4ef067114e60e58cf2897b158c6364383a6da0cea1afc5390a82372a17ed30320a2106c97b405f9ff24f44379805f2aea017c1af864105f90d7e25e805f0c821bc437586770c461be42a6827b03520f9c37e932b262a0d7c41982d30fda0e0c2d3c3d51a2d0e0e311856b07a6247c69a435f8c461bf441987950b4e0d7c392856b0705169e31186b9071a540c3ad44bd80be1be433b858f2c5a00841b284bc8b1f150436744bd8e8a12f42b7837719d512f65338a5b07a6559a1c1c72317990bf638f830d047d018e0318e1280bf1bcc02f86230dd60bf437886dd0dfa20cc3ca869f0706164c83785a68707163c2b2856d070641bc25e45a782321d022c7c7571a6d0bf617e805f0dd6188c1d686fd10661e5419d8125097a158c1b28d52897b29e456a8a69146e01c456d43ad8df215040d44383981e3dc46af8f7900e236ea15cc17f070d0ad66a9855d1abd017e37986f10df206a4375805f056a15041c183ad20de0ce419d8593070e1afc15c43ad8c461bf41b288330ef20eb467c936317790eb641c87210d0e169c67a966317710e0e37c81a90a821dec17ec33906760e1c35f81250573047c0bf42b58df206a412686230a820ad415c82fd20de3afc1b294b485fb188c2a082fd28de188c2a082fd0dfa20cc3e787ed0bce378c1ea91770b9a07ec36d890b09bd0ae62a0865f20de1dbc1b28d3b1e7235aa15ac6230a82093415a82b920de3afc1b2945c8573188c17e946f0ece188c37e88310faa20cc3ca835f070638041d684bd1c190ad6311854106ca35dc6b58f3f0796384c53685631aad017e37886f903521bac6ef854f056a04642c986eb0df206a43788ddf0a9e0ad408c83890c461bf441987ed06720cec27181fb041a0f2c018805f07be2a8215ac6230dfa20cc40487ed0572163c1b294410efe3b9c0d6892d17fa0ad45d8458f8c461bf441987ed0b1e1d1c49683651a751d1e3d08f748b1f3bec2b28f66857309343a382b907461394092858e8573188c37e883126d20bf4a37835f1c2a380415c8d8a8e8f1d1c14984e309ca049408f8e9f0f1b0f7c06347478d72531c3118bfd03f61d843a342fd8dfa20cc40494fd0d0e3b9c169885d2d420bf45fe82fb052e42ca3bdc3651a7635ac2b6817b14d91d9e1af8d8a8bcf188c37e883126d20d7c2f3465f8d722aac31186fd1066197c1af8e2e8cbf1e543f6892d0cbd163e3118abb14ee1d9c3c686fd0b1e20cc3bd88090a651e36560855d0ac62b323c5d1eb00b51e263c4856d0abe29823c4cd2d0ac629723c3c01d00b60f7c7094785950e158c705477f9a6215946ac477b945e15a45db474786ee2a1232fc35f0e8d17fe30c865f2b3e0a5c2ff465f8cbe0a5c6d2855d1b4d1ddead785651a951dd6b4c8ee88cbf57b4776458f8dfa20e4390883310122ff42e294fd0d0e3b9c32f83970b1d1dbe784856d15ad1dae34389aa8ed31b049a2865b25a1179e16985e68ecf0d94ae1475f86220a3a3aec4b507091d6e7848daf1bf64c645fa475986ee38923abcf051e1a2fc40388daa8ea70c9439a432986ca1d4a164c2c906511d4e1bc8b188e9b4db427241bd828a06f41d9474986ca33ea3a3c7251bf51b7629685391da91b1e36386dc8e8b347c2b78a628e831d0455885691ddd1d062b2856d15911cf61958ce28e771254358473790c621aa39ac6ad05191ccead18e9d0ac23b72070c0e10aee3c7a098c13106750e3614a856b1a5237a41c68da089a30d941bb8ced0ad633aa02dc339041a016a0ecc0bb017e0764268472d8e5a2ad42b58aa68e5b15b42b78ea48e53295c2b68cec8e4f0d941bb8a568e4b2f3c6c180711be91c8e6c080711bc91c7e5e983388e370ce419d814910f11c6606695ac8e2f1c5c68b856f14b91c5e2b6856b14b51c562b085671e6d188e16b86230d5d1a7e1b2869e8e231c44551856115791c462b785631d691a7e1bb8cfa8c5f380c2de46238c4618a434f862f05ae1c449e8836516311c46314862305ae1c3e1b2837118651a7e311869e8b2316440fc4097812e4d0482a842b20c11c0e08483868df73d242ba8f268dc315bc2b18d1a8d430d9435046238cea188a36fc03106751a861b88aea8d272c4c2b48a228c471a4c31186a08dbb3a842b78ab08d9f1be401046c78ada15ac55146bf819a2f4a35ecb7d0aba2dda34fc6290c460b5c34f46b98f8a388a349d5750d251abe37c81a88d53002c2de46a58df2188c0d446a185ae0d94350423f817a08fc5fb46a186ee33d234fc3651ad11a7677b85651ec51a6e698856d14c51a562af8e0a8d270de41b282d71612188c58a468f8ace30fa31bc0bf06491866b538bea8c2f0bac146461180a201540d142d786e2186431b82d727a21bcc30b86112c41185e661861718c91a26b4f8e768d07157c2b58eb48c3318dc37986188cd3033405d83228c3319a437c86151692186474346698c5e18a430b8b8a8cc715b4512465d813a2ce231cc0d70b79) (q (ReplayFast.packedGroup 6 0x19cc337814890cf504419f48618cee0f9a42ad32b264e10e482d476583d601da1dac765076920fe808925f0842496a412c05707d9010e0219575104a010c413c6750e35209629780428f57102c9e793b08f37178c457448d891a408a34bc98912da24e445c8861053625da246d285085a4a621ded261068e1a5c32d915682d705ac12a825b207d05ae811826b24dd01d603a8349068a461a03ac83f24ed010e021816b104e0ef403a81eb0f361534246886710491e6eb3785cb0897487419c43bd82d6215403ac16b00ea112c0b5421d9e0e0f44764416b80860ef4413816b0a9a21fa0b5c21d00861b9437193d1067207ec3cd40c982d603221dec87b067107f60fe83bc8f3722043d5856d0f352206782855f1ea521ee8ce821d8672010c413821d10f61c0443fc48d107521ee2eb938e891b188c242421d867215342a5804310f221ec372848d0e360cec25b821d299204ac016840f012e39b42b18a9690f71bfc2a6487985960ec2435c09d16a921a604e8d2290bf453c1f647e990420ec2021c0430df2188c2a6827b0fd2217c0f5833910cf0a0c1fb8863a46e053c8d7485f8f961fa242ed32b20fa3744216954b26a1216e016801b02552166a06833e90af10b439c93508fd31fa402186f904f61534311883b83d6162a3f4c7e90671078e05e81e28fd3010c2eb818a83c703340f147e5869246ba1bdc67b09950a4604b834283171be4326805f0cad010e19c82910316153413d81eb06f619f410c821d0f9601dc007858b025600b4021867b27821f942078dd10c2a3a4a3f2c1df0762476c19187c781a20bac7a2437b86f61f0e1fb91f486f7062c0f5827b0a9a0a4403b800f00aa04ac01683ed0b16120410993fd076209cc1a881a91ba21a3439c837a8f671814a8d83c88f330b0c75643e984460c8c01780bf1e8a1baca19429185220ce21bdc477073d0a468ce829080eb01d419f42918672062c2eb86568317062c3e5837b0dca1ba438083390676538402a966f025600b4207884305221f6424683e9012e0cf2246c67b0f310a4637186e90e020ce4b37833b00aa04ac08488430dca00b420794e10d561f2c1c391610766077c16581490646176c33d80d108a6025c19e827184e21dac12e829084e309c412d848d2552196c94a479384b64aa21bdc37b0671164e135826704b648f225bc0df08f316dc1db43cda01a403c20a900a877b0f34810433d967e158459c426d867a09b41de8e7a86f71b941bd43cda036105480e437b83160b962eb8650845f096c0fec1fd085a108493f41fd879a4a2a0e7d03320fe196c836418b86720cec0c5938d039d062e372818b27a200d416d83a3102a07f419c821706761f9437482930d560934b378593070604ac2e58ecd005a042420783b1061609cc1178153227245cc8b492e7231908be01a82db0e021aac1178fdf0b6e053c80142dba9021eca148cfd5203d08be19c8ecd0e0200d435583b301d60a442d183a3066616cc0eb858301a61a0423c845d10ae20ec06e84b70f8e1f0ca1787930fd20dec172947305b608bc8e4903685cb40a41729018907740847f4883b2061215e7ce8fa11f364b9c7cf48558506209619f80492819062e9e886e5104a172c40a870106720cec10b921d025600b41f6840f1086025e04b818a90a3054ca15919a908716dc1d9483d82a620bc48744cd899a243a41dd2e7209520be216841b233120b60ae815321dd20ae02b8059067d2096b378815a33a0ce2409c813085a10e486c4813a1be10cc86b476ba0e240d432d9084869b3a4c01a8e830d023a5c23b8687069a1daa408d1cf2785202e2958b6e900b16e4406849d2745037e07e80de90071a04ae8847690032e4c5b78b1b172e04e434391b681332b647978b93183235e4765806f013204e47cc47ff8ffe187c7928f470b023e1a3ffcf2f1eb216047ca47f1a43a4e54093833e8fcb4ff42d480a28fc7138419d47e18a7a14ac79147cf89964794063c4e309ca0f7c08f80c68f9750d4a1c833e8f830cec3e0919d0ca2086c2ec83e30996022420887c981a202fc9d8885a81cf208419c40d581ce03523e2cdc118291f061419434888b2d642228b788f7f18b43ddc61317191ee668686091a151ed66d4829717d91ecea868e948f630a5c5f947af8ada157c55f47ad871654841db40d59e423de42c080d481cf3c5c07380d483d70ce419d805503d51eae77e8ef504ca3c223d4c3d509aa4fa23d3c0bf082112167478f91090a18b49e88b908f47015c104802d02551e869d895208f3f279c1e4479da9b23a423cdcacf15ae099456947998cfe1c6a391cad70ac63d5a341c6831dc51c5638a8eb10aba3af225ec7230ade12f23cbc7970ade158451a47979466158c5f0478f8f1e15bc2b08a748f1f366c2b18a708e831d046f0856314fd1dfe3bf8a470abe290a3bfc56d0ac631f23bdca530ada322a3bcca810ac637b234ac6951be1117e22f846721b91dd61d286c28edf1a1c3488d6e8ecf34ec2b68a6c898b4ff405184c50b811d86b0595f08eb7171c348968a8eaf15ac1e98dca8e8315bc2b08a828e4b1dd4b4c8be28e4729042b08a468cbf293c2b18ca48b1f163c32f46db89de1b6a031c0630ec1197e1bb83650cbe0de458344ef9c2600741f084ee8dc301f4a1d94352d211b76a0583848db71d84092809a8d9f) (ReplayFast.packedGroup 6 0x13a40718383088605941d842e586920846487882f05c905960b286750c65059633b8459061e1dcc3f482110a8e19dc36586d308ce21ac1dd8165088a0ef43118345090d038e00f83cd01c619dc33a957523cd038e00f86750086138c00f957501c504ee04e8ec881c7010c02f8547003e0f3419d84430cee047c09d93db0c6653043798653081e1164108809701c60edc3ec94f90cb9038e36580e302830e440a042118daa11e200fc3cd0086007c10880650f8e0f3410880650086017c00f87e30f5601643f187e923ce4e3c0f8846f100a00d435786f716960fa43ec4211803e176c021801f0676047c1e686ef00be01643f18211041a1a0423783df0b8216e49d294ce8423010c1e6805f003e1f8c19d811f23ce4f6c23781bf1be5007e021801f09c501961c48598803f0f3402f804309d2110c0938547099a007c2f080650432084400183b1069a200a108c04300ca08342748127003e0a4c36f82190bc213341e686eb04220a3418587b30d1a200a108c273076101962f08043003e0e0c266805f09d2151c28c83cd08860e8c3f4845d042219ec23e832900ca121604c83ab8b3e2d2a04cc59f0b35019604b868d0822460c06880bf06461f6443580650c461eec04c406587561dac216806523560d2494e4329879a11f4021845d0cf60e0c3758329090a17f424c96612a3512661e4865d0dbe21e43ec44859ed6038a194c3cd08ba1bac33d8383012e1a342fe83290c461214138809d16b111f615582af017a033406885068653119c435880107561dac37e8329085a20e4390876888cf09c41b0886888bb12043408477069b1a3404b86af069a3a3a00fc4cd0086017c2748547079a110c08f85a307460d0437785e108ba172410c82110cf61bcc35584990082104434680d1017e033c155832302821f64435865d00ca007c3b5862316b10196255881300ca188c2198439088a4c8a032c3ab085a4bac94e92d1224a0192020c6ab012e0b6c12f875526864cb4872908508fa010423387932389097e83c935721c24a7c12f86230c2a18ea22ec54708ba179434684770d01179612686ef0b46025c37980030d560b6c9ab9343265a4394842846708fa01048e2445d8dde168c319848127b61bcc20786ab0d02025c22e82db26ae4d0c99690e52552421423e804104b647122f0c84300bd1336021805f0bae151c8ce86568887513ca1e405f80be0ce21ddc09d16150cf6a3584cd029e0b96a338fd28137132c3d6846909220f2202fc05f2aea017c33b83cd013619d48f3409b8086026cb0c40af8086153c273811f01720d0437780af0822033c9d8814100ed02be2cb808904da4ce483d935b2542096c119409b80be55d402f83cd0086026c38086450c6619dc19d812729d9026e02f86e5079a010c37f86e929c219dc19d812709c202ac33a8633298202bc1d886e5081e025c33b86e30d6e1b2c04d41b3819217942f040e381c609c432e40e3813a390204dc40f27421164136809b067902be36a83b7276248c204dc09b204a007c83290830bd238fa04dc25b251a4a1c94d9293254e499c1dd80e30365017e021805f013602bc05c82e504321f3c001864d10f641f43ce8c6f26fd0b9604d8043015e017c1e6865509c631bc17282110cf60f8426586df101a0e2434b42e58caa02e413c81490f3a203427981410b1502be04d805f00861c0437486e307061f041728281076e02bc22142e585ca1c0204dc05f079a010c2a7809b0432085c10683b105021ba4371829307060cec36f86812742110c2708223111a200a221c6ab05b609b484181532369088eaa580a188d20f2204dc09b0bb6026c108805f00860f342a787c908221eb42eb86e90dc6025c11184430792028436f422385b622141b08b4516822cf45a382231699221616d8d0d1a2a34146878d09044715e4483409b8086153c1e687c90f5a017c0fd865101361ba4371833b024e088c017840f012e0c141b08884860b343468a8d0b04ca344202fc8910086017c18286e50de60a4c0638ac28f57031c34040b98f5602e2448c3b10dca0f340218879112201641f487c784220f8436f43e98cae088ca57802f0f8e0fa2448c043060a138a43cc0b701860c8a04dc4e101350f3643c8338845f08bc1e6488d8d1a025a405c541101522165a18b4d168a09945a4479d806a02e4355935d05b70b6c3ce487b90761eac42e483b806a02e4136859726b11eae6ef87e080870ce43e180428f3700d43cd4291a046055c7e54137852205a40a9919b236204dc856429182d2054c8b140438762010c19c414d8d1a57dc335404390f60c6c10c82810522153413d8043000620ea021c2910a9a21ec4468293050209cc10b830b06320c6c0f580430766224433881d7110a034c0a68605080a1eaa448c54d11224ec40d4880d081600b4095800e912319c4265429190f60a0410b821900861b94380966f0ce20cec1f3812b005a103c1d985b705211c266808e471b1e2244384479b9c8e390c71f82651c7917863cd901d0bc240a22f2c0c902c6054c8a185e5227922467238e390b0238da447ce8b1cbe1604735488d90f609cc0f58350911719c41f34889899e125428f866a910f27542de4885899e54a440b84950c09220e8c1866a910319bc32b487b90f60ce22d3c5a71a3d21fe04b81a890f7010c19d80550256)))) (q (q (ReplayFast.packedGroup 6 0xc2c18c887f09e6147c1e44099801e1bd404c80e78dce003a054c0e704ce096c920409995360ec404c829303b2003c19c820d0dbe0f0c0548281099606a428483bc83b305b41d880990152132c12f833903f6208410c800306760c7401a86af03b23a4c7448d131d063a5c8b2929c863b025c21a880c861f40d48138feb25ce414212fc2810671026604c8a9a81cf403c1289020815f154443e843a81330cec054816d0762003c093811f158e02bc32a867d10f2132c19c86ed07ae0f842718509012e026407340af81520ec40b68339015e0b2c0e7c3230c661032057c0a902da0ec416580ae82db1bc400740e7a9c2195426580af0b920f5c1f0866f012e01045a482db167212c4355825e815f53848f383e88153003c373800f0dea2a6c0b6833b07620c6c18b830f063a0194069839101ce003c0e780a9076606ec250838708f202bc33682ad08fa10d433a86cb03521b4c378846704f20eec35e805f068e121a23ed3ad0786138a057c517086a19d40d480af012d11e63368456839f073c1d8445d8eda0cea22cce130aa20ef2229c493099d10ee32b809a886b1384a64432381a202fc19141cf8daa132a04ac1cf012a1c8a217c509012d0f7e40692cf077b0f7c1de843b085e10d482c44459ba2473ca11881088872b442b18f468087110c021841b085a4bf2221d2f3208a1084977405f80be3f7204dc4cb07ce026a211c48908fe41821f4c2790ca6132c04b86af0756344c0ec96931d110f7e1de83df086210a483b43dfa0ba10dc99443cd970215745bc437b86f612b42598b5686f72dfc2578b50815f1bc4329409b877a026a00fc3f710cd003e00f800f0f860cfa00fc00f003e0484a0894350b524e52007c01f20de007c007962d0a95003e00787010672175c00783390dca1c04057919d0ca1062e8d390db1fb1003e1bd867b003e41bc05c818b015e003c19d86f300060a5e83e81630b1653fc91b400f8672003c00f962d20de02e41c1805907da0f0c0c580af0b16000c37581a90b2e4cfc14b862901a90dee00f800f06f6176c19c418b801e062c2ec8338831702bc00f83cd0c9a1bcc32b8293018e41bc338818b00750f3600f800f0baa0dee41483e6819740fc974842125c5003e00f80af0972003c13d80cb20de0dec1de867b1e79032e00785d70671026e35780ca801f007c83783cd003e12e413d8671015e003c1ef83bd01350f7e007801f079a12e413d8671015e1eb42488dd1013706a437980030f39003e00f83cd0cfe02bc32b864d0de60e0c03281a900b6026c044868d08ee003c0cc8076879b007c05783cd03ba56349e484932aa2133a1e6c01f097209ec05784cb079a0ef479e40cb8996032a1e6c0af102a195a1dec855077a10ac216907c877b41cc219935083b33a4c72284b11cf102be00f80af2c5a076212ec33b024a0f9a057c01f105219d443080af003e384c0ecd06f0a9502be7d786750a5e0ce41de80af03b2097418d86f323061b6212ec6330de6103a0ecc6f32a9502be1de8339003e3ebc3808e1304f619dc297906f0cea01940d481d92aea21543f48633036a123412e80ae83b319dc0ec43bd9f5e007c83787011c2609ec33b8dd11e7907660ec9370869b022479e43498d1a130c04b40ed870e1c640764329810e03b4a9485c0815f4cac6e8885720f902ae2db809680bf46ac21691968087411c20a904a803f010c00f87f10f960c64a25401f803e19b419c805f008602bc106811d01560ec214bc7ff267e108c0dbc16902ae3f4a08ec091078a1b7a055c52500be02ac021801f023a02bc1858319036e0a4c10686df07860f7c0d49161052e1f8c4064297aa5222220dbc05f061609cc10c80af023a02ac00f804306761bbc379826d09c231bc00191610cd61acc45e84950b72203441d40af86720ec402f820d023a007c0558043063206dc048868d0dbe114422784cf012e06a400f81b70086017c10680910dbe114408e866f0d1a113c18c84cf012e00d40558273052e4e041dc802d06760d4405794ff0e5616f214bc6f3035106de02f8319061609cc106811d036e02ac00f8043052e0a4c36f83c9065205042928f4286530f2420280d309c6153c182c1d707650a5e37786f304da4584804814107921b7a136c631070d06de109875e8157047402f801f00860ce40f886e527a21ba433886e3015607ec10684cb13c20e0c1d886df104206dc3468097274209b42ab8304836f0f24208816da7620eca0a6c1d7076d047608e833882831a34441411da33a017e19c801f0cda007c021811d00be05b403287c7028102ae3f1870080bf06dc021811d0706007c33780ab090219cc31996190ce21fa42748127088653040a6805f052e06a442e80971016037c3ec4297896e025c01a86f680bf1fa4302866509c612dc04b805e815706dc00f866f008604741c181fb03e21b9433884cb0676049c33994c10c661f24055814d012e1e6c229809c836f007c440801f0dca545a08ec01f023a19cc33781418ce2479a08ec043003e1ba4285833b023e19bc0b6863327b61bcc20796190ce2138c25b8097023a05041a8416d8ce6007e00f833882cb11dc04e8d2680bf026432e401f803e55d402f40e3836e2a946cf8be51d6e0a5c0b6912c80bf0f340718065003e010c02f87c70cee479a02fc04309c6007c02f83cd0086) (ReplayFast.packedGroup 6 0x4f441f583c30276035c3b682e1299e112423e93310d0111f62c7847990a611ae21a8467a30e054c82644498cda093a170c76d0dce1bc41708021063a1934336858f10a60ad615a843582ae05a47e742b5a61e413421092fe8277038c09d874d00ed0ab62e085bb1c060fa209dc0e3013601dc224874e81c70cec04d85470a86003c08f84e126da0ad40e185b70e5e4ff421a858f055a214c2c7802100861a340b2847701c604ea21ac00f0ce210d222dc00f0cda163c9b6885303d9116618785bd2cf21e7a187d54b061d10ee05589e70b790ad604d854326da151c00782b5023e0ce4264800f0136151c2a184e10dee10241e4844f086b1d041ae85e688130f1c2fe86030bf219ac8b0828c856b07b42c782b487d354a426780d10552222204dc00f013602dc1c4844b23fe031406081e50b3a07b40589271127e47844a541d9a3fe066a04dcff90135038682681632425026e554809b03b2038219fc0ab00410386070800f0136163c19f933115950cfe19f833a87c303dc225433f89c20ce410686df0432038404d800f03ca0f84a0e86d10daa102419f83e90a9e19dc37287352a960f24068845687d31bc41f44409805a050c09f86f1019a1cd21f0c339041a1b7c00780e10136163c1f0844b271a0a0c36c83d719b50f86270802d0432003c0f283e1067e02ac28483d70a9e192c1f4c1ed023a03221f0c67702861b9c56143bb867a0ebc20f842b25dd0ebe8c2814f2421038604d80e103b30cec38f811f019a0ae2070c09b001e0ce410686df07760a0c07080670e020762070c3bb08960ce410686df013603dc13a82830432003c070833a83b3163c56140e1805a02ec09f9433017e163c0f284e107ae0ebc312841101c20b740888737023a104c0c481d9068e05b21d7c5451595038619e80e1075d0eee19c820d0dbe0eec10c800f03ca01dc016800f028604fc06683ab0de21cd4373864c87af1b94ae543bb8672003c10683bb03ca07b416e85630ad24d5454243bf8006193406443bb8dbe00b42868142875f46240a79214867f079416cc11103d90ad616e85632bad07b60f68163029e3f3a0f6d13f02a63fca0ecc3a70a71026e339809a8393152c37385508137026c55441838c3e18346b7835d1c4d047639b860d05a5026e3368339041a1b7c0168219001e0cfc04d83bb075d026e01681430432083432c800f03ca09340c183af08964e34141827501ee02f405f82a901361b941548671005a050c35984110cd604742cb82b503da165c0f281d901c2184c16c8557039233da04dc0b90a9e2dd403a809b19fa33ec30e8cf4875f00b40a181e509761b942cb80b100ee038437f80c8867f003c19c820d0dbe00b410c833f075e0eee22580bb05710ebe0078339041a086419f86f10dbe1b9c3268245005a0a3415c83ab819a02ec19243919c920e1a1c5c72714d60d74545433f8dbe00b40f286f10dce0084001864d067e032422580f7017a02fc15486b30cd642ec08e81d8867f04fc2868515017613cc3f8880c856b03542ab82b4867b462c0a792168283104470c81408647410c0a9917c861f59d41e4430bac0a1cfc14642b18d163da2070c0e101a90a4e55285631d6d097e2e986c70a52334c39640e381c6027409c8eaa841f08dc9ad40e1841e038430495450df503860708f510aea3caa107c20f0c120efa107c0e11edd05ce56c85631eb103665e58173056215d4799409ba5464b4c8d791ef01b24c52007c09b001e4e3400f83b683b306240b6814f2452105490f416da32e10548cf409b801e0cfca0883b7001e48fc19f400f82da003a020ce7f1d0a3a346698e90801f0104837809b0cf219f400740af8122022c04e896c801f003c373809b0e86010404d867f2c5a02ba04dc09b008219ec2778e9883531bc4326409b81360ec206fc4b30b5d026e020800f0672037c04d831b0676048442f81d90dce06a436a845883b31b4c04dc33901be0104007833b0242026c42f80c70dce195c22c84848137010400783a3049a0a0437886e7104221f42a8809b03b200f48b041d980064a8c2c592d31c9247bc9739314839f340c35c8e51258e3642073cd591b723d8460592c71ecd037eb16804081331c942ff86c52bde1a1c69740659ec60f746dd8c0f0b0e3dc2020c00f0dea0ec404c8041001e0c6c18b80650766075c22d858d03f2209a055c83d0679010604c800f0dce0ce4020867f0426086c3f48657090202ac1db87d90756117406f83e703b1037e2a186ed05c2039c40640ab86720b2c020c3b1067602ac191833900aa513c4108099001e1bb41d9876d039e172433d86f10cde037c2ed86e70caa168c2358041299a04aa0e7c6e70cae1c6c0d485430de20b840e7825e81570ce40328281061602642e58219049a0154410800f0dce0e8c1d9876d03ae034c2c681f9025600b408483ed070e45840d4820f0156145a107c8170812000c187815300bd07660da919702a64172073c54308d60f0c2fd409981ce02640b6c6f5001d026604c8aa8818f0c8c1c54099813205b406383390676003c3788677024e047c33d81d9081a45bc10787c883b319fc31940c782da026400782930a12031a0b6c0990cee07640b684850caa097c3d083af071619fc191425f901a1f8c04b41d9813219dc14980c70fc651b408f816d06720864264864d0762)) (q (ReplayFast.packedGroup 6 0x1b9419d8cdb0d6a210430b42598cf2003c2c78853005e55541e1801b093e19d401080cb25e24acc071840719b61ad49b880a705d64bcc86892d708c20adc5f241c5813e071424f86e50dce10420e2c025013e0f0c709800f038a163c3558853080e038a0e2c66f052a027c01790c9003607141098552838b0a54012809f0786384c01790c90036003c24f84cb0042154443e81e7008e09642fe81c4852b027c2fa864c83d302441e3805a813f027c33b81e8840f4bfc987841f262907a6103809f0ce250cc9ef829508ea009400791eb03d2016c0cf802d03090a56012800f23d60f2402d4291a30e053c9094207813e19dc012800f0122016c227802d28664f7c0c2846d2c1d027e0128207013e09f6998833b024a072212ec2d302761cdc0be84d50b8618d426f4211a312054c827409f840e4f44012809f04ba384cb37409f9ff2081c321825f27a20094108882b07ce547c5a78125013e3a6a108c2070c86097c22584cb004a384c108834c84bf02f405f86b28423384cb364207801e0094103825f042220a433a802107ce11141f0803e8423003c41486cd0c8e0f9c108833884bf097c0078025040e20a42658021007e20341f3844b0cde50ca12fc00f004a081c41484cb004208cc1418338846702249e883e6843b08741788616843b1acc31b8734840f0094b16855082ab0b4c429813b07aa05520bec17d040d08460108089050600fa0bec17d072e2fbc6c242099e1a3c0c78441eb8ede35b201bc0370872420483241e787be54bc146403f807e56e40f39329083a4c8201fc447007e4c9c20f931e83cf10a420b933683b30b940fe41c580060f9c223935126564a8c398845f0fca169a0e1d0512622108498141b78c9a000c24740e38a92146c2cb80d92625032e06580e31df106be3d78ee50ac62aca0d5c8530a6a04ee14a8b69071e0e4c66c4137851e1a7c14540f5a5ea4ae410e80cb0f6a038e1e883d51d8d032e1e983d51d45026e13e814280e703341d5873480734aec96f82b721a9009604d8025003e112c07b85c1004a112c039803910b2084c012844b0176003c03980390742216413a8283043207ec07b80bf017a03d400f80cb01c61b9c372833b10b6082409d81368313105497b4169883e1064979413b8cda410209bc4110d6604dc088813b0ce20b6c90c814f231904ee088825e826f0eec08e87370312104c0a7816c81c70e84010854d10b2032c07186770cda0f9c2c788530181038e42c80cb0042038c09b888b0b1e1bc44298003067904de06088530ce2163a071c02107ce04ec06040cb84fa04fa060c3af067a10ac8bf814f241902566bc81391e5d00e6012844b01ee026c00f85430c5d0096007824d004a0ce419d8ff9041a085c01c86e5012a1c04998828100e2091419d8391071200c427183b900ce0f0c43b807701ae070ca5d86b3018204dc14880cb036e055c21a8fdf068a08ca065c07520fe08cc83140c1856a03040db815702d210747eb40c180ea032c1d286ce812b009419d8339042e026c01c854700e100e6012833b0672085c0388039004a3fe404d800f012a19b438f81c3061a3a9c02e4095804a0ce41c4820d00720cec018806704323fe400784e307860f2c1c8807701ae52ec010807703864e240fd880d04ee19343788095018214ac702835d1a8d03060658075178233f417d8d78812b15040aa80750e8900e6012833b0672085c01c80718e0604aa020c0cd075601c201cc0250676138404d83911ff2003c020866d070e1c7c01c830d00ba1b4432085bd13ce0cfa02ec28d047e0912020c025001e0e1c01c8021004a026c1c8833b09c2150c08f8ff9008202ac15c80cd2a5219c438f40418676047c7fc800f0dee180c15c85f907560a32012c09b001e010400a8025016e030406281e103b204ac02e85470dce16842dd405d8082003c06080b703c247fc03b809b00820054012800f018202dc0f081d9025603142a185a10d52010401480c5002a009400780c1016e07840ec812b0136150c20584e123fe030c048808f0042116c05584cf064a19c42c78a130e76259c462887500ba2862020cff900820cea038c64d0e6901069e880e310b6071400782110136209416c86e70e021b94998833903d6181c20781fb008201dc06b81c303ce0aa4359824f221211a4235811100e212fc29b852b035501c642880948083216c20788250112044423384bf09a604442dc85730e160d0c0d78847109619c43ca85310e420104038859085b3003c01080e310b6084416c82dd01ae11740f380fb05c209ec39c84450da2133c338858f10a6119a1a3d3072572196c98b42e18a2e1bc4a4242dd8422038c3b242d9801e0084071885b04220ef404482d901ae53bc2fc864c85b308442e0809a84233fe419d82d901c60b749e887a3001e070c37282110cee4e2437f87348423026c37286e70b6e003c3b680d708220d0c0218211068e1c5a16ed3d101360b6407193fd0b6e003c01082dd0ce2163c42987a308ee4eec02142dd81360b6407185b707ce003c010854d0276142402142d98676038c9e887a305c21b9c9b6800f05b2026c17086e50dce4db4071843b0b6207b49b6800f05ba02c42b68295109e2da2170c0e3001e1e241c5835d0ada1de209dc789071a0e5c53940e39ff20cec071809b001e047c09384e30f1a) (q (ReplayFast.packedGroup 6 0x9c28785090b7d009e1f3803f0a0a038c3828be906ee15c200ec0e72475005601280650052016cb0b810f004e005404584f123fe007406280b7011e003c2c78011081a112c05393d10dce0fb404c80cb0cfe002c02180ae81971a044e885b708d5029e8ff86ab10a608dc053409990da0242014c029067501ce1fe83fa8053019404c86e727a2023c0078011004a043c092801f1ff20ce40fd80910d0200a43808073020a032c0f483c313aa11dc0cc85bc820b11bc11140cb805a06140a186ab030e027c0f681990b66084405382db02d20f140028439084e4bf2014c06501321b9c008802913aa552c37f85b8805300940328099001e1b9c00f8011011e4f447fc810f024a0ce40fd80910d020a0401782af0d5609dc179802d028600a40f6846b0b6616dc241844d094500168248fcf1fc6412c7d081050009029e8c6815320a50266008808f0d560094007858f10a606dc24b867b1e21023e012808f0132278402d40998676019404786e70132007e225801f283a18ba04cc011001e3fe40128339067608640928065011e19c408d86e7028607ec0878091041a050404c870107ce0f2404f845100e607b42d085b70422010c44787330c121a0a04fd18b067a054ca089050813319c41f386e7050209dc1e480290ce2114433286670dfe0bcc24182ac812304ec169811107aa0972047c0110dee009419c833b001e049410c81fb002206a40018021011e19c41f392f700421344065408f83560552023c2c9014e011c0e240398022003c04c4011804a1bc437280112c5a0ce419d8ff926da56fc01c871f017a153490e807680730094008838900b6003c032833b2b7e0ce410b93d12c5a1b943788039011e19c404884050c06153401081e7283a1702048c60504ea153401083e70889023e0088025067658b403286e50de215341c3819502f21a9c2d085bf283a027a01cc6f1004a004419d83392c5a1b94141854d013d004600786e5004a3fe419d8125039e060c02d808f011602dc0618011012219c4192818910a600e446241898022022c047818900724a3a0c4d271027615ac49d4183804a0cec09286f11ff20ce49e8809b001e1b940c4820704f615342fe860300ea060a103c00f0dca00940c4858f10a60ce47fc81cf0676049437893d10136008413d854d040e50742354189839e009419d81250de23fe419c93d101361b94007821d081209ec2a68188843b073c012833b024a1bc49e8800f0dca0874010854d1116507401f421d839e009419d812527a21b94007821d0042222c222421d804a0cec09281d38dca1bc42a641cf804a0cec09286f11ff20ce49e8809b001e1b94141854d08f2163c0128065001e1bc47fc833927a2026c14186e5067604942a6807703b608342fc80210ce20fa41194091818a030c2c786b10121062613f801f16ea218c148885305a618743a441838b1e214c6ba8d79088235f208ecf0b0abe3d62032c02500ca58b47fc81190ce23a62073c14f236d038e8d9814f2471027e1c88387032a01da04cc25f08960872048c0110122023c5098853090d0196012800f0f163fe4007802500ca09f433a8021013e060c336858f10a600bc1578099078a0f0c071962d18fe0624073811d0c1a121cab74189a6364af4306811d04b1038e01686f10c0a0ce41eb8275028611aa04cc02f055e003c2c78e130cea0624010885318fe038c04c86f101ce0f5408e860d25ed026628d854925ea026495c418983924cc20c1c065001e0094325866d0b1e58b401d411d8aca3db2073cf071e021a4478740e3a5f24af404cc3d504b1019604f800f004a062433880e30cfe054404c867b023a0f2cb168065052a4c6c95e80e70552073c34486090aca39d2032c73705a601943068110823b027c0c480250132038c08e867b0ce219fc709815101ce384c338867f02a2060c16d81d307aa4bdc95982a98c1a187c3e28f888307003c33d8e132636060c34486090f720d746ea411d804a384c04f81890ce2026433d80e3001e047408842098b8617ac3b885ce823b0b4c09d83d5023a0a549964099813e0624338802501c658b404c82950412152c1059316852b074c2b283dd1bfa0ac43a342098ce2082212ccf070f6236b2073c69d01ce15946d48efb1dea23a45f642098dce09620e7c1cf1ca5074e1048eff2a21073e0e78bda8133181c01281890ce219fc071800f27a202641e5962d00c902660078025031219c408893d105a6181c33f80e31c2604ec1ea8065827602642b2806481c7027c07186f1031219ec012800f0ce2163c372802110a60a541e18e130a3615240e98c7f0c3e4c5214ac60506720cec13987e10a9e049496e9317262a1aec0e940e3801e009404f81890ce2163c32188530042038cb1683c50cfe11bc0a881d30de2146c2a48347261e12cc7b940e39c26190c37880e284bb04ec0be852104b9071605e87348313062401293d1038a0f9c09283f10d010966007858f10a6193411b84970aa221f498b4189803600b4017809f004a003c12c866b0ce60aa405e80cd014e0614b074169831205a4977842b25f906269818189262109661e281c5804a384c74c409f801e009404f81c523d6016c1e18e130ce219dc007858f0d56101c372885301c50716012800f0f16009404f81e9093e00bc1e190c91c26071433682590c96) (ReplayFast.packedGroup 6 0x1aa04ac0050e35024e5cf837723ed019e17b8e3105ee019a048c595216901ae007806a808f011c1bc8b14808f0d8c023408b800a1b6a035c00500d62e7a040cb5d0aca2dc2033c2f917ad011e1b28b1480830014a70833880671574588403186f2542a012cb590ade28aa00ac53f0a5a2daa002c0050de6005200fc5631aa9001600a86eb0009005600f86e90029007e0458015802a4f447fc80250102007cb1686710126030200fc0150672083419d8ff9008e03b200ac0250cfe011c0128677002a020400793d1067207ec00f89af023a157c7a78db7180e3d5417d8032803f36b478080311bf1005601287870082005400286f5010206bc19d8339004a19ec08f80150102011c11b86ab001e00147fc80030c9a2b2c181801f02aa09cc97683a5036d011e3388024802b0054020c6770049005600a867f004900c65f98ef91e163c1c17d86090471005637786ed002a02045654015810206bc19c820d004a0254040800f006a000c32680470082027c04d811f0062019c0b980910f1a054400a82fb0142025c9ff827f25ca4b8420a8394813f02dc061921d0ea5010605d921d0081026ea5c81450302043204ac67b0049011e702852b1c4233f47148e051b1a38442e1813907ea0cc40ac4025804a011c3718025804a58b40714025804a025437a8004812b1bb4012c095008e009204ac6e30049022e3718004804b02041cf808b000a009419c820d1ff20cec07682190cda000c326833906760e1c1368f2d010e029a045c02506720e241068ff9067603b436f83850432020400786ef0cda4e0c04d80950cce022a04cc3f50411011e3748004804b03d400286f501ea00143748081073e003c04080f5004a0ce410c833b000a3fe4085811f099207ec0828ac30196007c02384e3002a035c1e44047825e0264295878f008e00a43a0809f0da21b54146834f052e0044306838f1f1d027e04f85b88197011c06587ed103a08dc00187410e22598c3cb4105808e04bc1e9829281af116406b8456808f0414023402581ea0014374811b0cda0092082c86f1f0d009607a833b000a3fe49e88081067208340a086e90006193401280d90b2e132c2a780b905fe20ea012c0f5000a1ba4326800303f63fe4093811f0102003c00f802502aa08ac1a780c9020a3a4c7418e97101e3a220aac28d075637ca08dc081073d042e5098875129223144d2829b13b904162db9397063903d6371808101cf0a4c2b78561157d038e0408f108197174488985c31f150256001854f0172032c04a91ae819700d4265854f01724d849a8408b81160ca41c340c59c520d746b840c1ab2e3be204cceab0ac23c62048ca390ac6301a040d3d1010100960488e0308a60092048c24f019e0bb2033c0670061020604086f5012225cc19c820d01220264b168519067600c403380af8a8204ba053c27501910266007809106ee0d7a048c0810de6003c04080912c5a0b5c19c81fb014e0ddc04c8784814f58b41bb86710e81027e701802481230204379809081331bf45fe88330fda20d43ac409181020ce40fd82d7001e024433882d701320ddc34a40998dfa2ff441987ed106a3d2c2af8efc8123024427a873281232a7c2af810a811f170c2f6408b89c200541e44081801e01ae2c7805d0ce258b426840658ae6557202ec00f08f5016ea4a874a808f3e0c7638f7f1f0e201c7a3402989c200a2021d05125ee10b4988403f85fa00fc822842725dd00fe2198419208d00a642d8824804f009c0ad814f21d9009e880814b227d00960df81e10b8100860b38157227d00564f3954b0c721042008c46b0b6e07b2002c02500ca004433680050cf21c7c3368339070e19dc0688457061a02f419d81970cea54f41c8962d001e163c1f3844b00ba192c368827702ca17042de85190a9a140c1c081d91d0500160088677001e019401280110cda0ce410c8213042e3b34010809b004e005432581f10676046c0239331041a061c00f80050102016a002c3e708b216cc6e383e7061e07ec087809100520f248c186d904e6027c108809d000a1c2401cc43308724bca014c3e708ae0d24068824b0e120d2c0b040158b1e0052013c3390432084c01280110042026c3368ecd001e163c372801590a600540928e1307e601ca010c0110cee003c03286e7004a0044336858f225e3c4200ac3e70042153413d80f48023004400a8339041a0cec0128391001e0194adf82191ff2009c1c3871f02f202f4068844b077e1b9c20885a10d0216f41b5846f016207b426b86ab00520b6c6e983a5064500a601f808b0e0a388a013c015067600941c880652b7e009c014801f03d900a60138025002a0cec19c8391001e56fc10c962d00221b9c32680210ce20f9c014941d018100a619c821907ce091410b828d2cb600a2013c025002a0cec19c838900b60044007806504323fe4b168385054e009c01c8671003e199c1f3804300d5022e1d283a71fe2480c20d920080d71cd419287a70791010e0328025002a0cec00f83912b7e1bfc03b403f807e058c035403fa44248ac20d90028073005419d8025072256fc19c82192c5a004432680030a9a09ec4314027802a009419d833900220e4400780652b7e08647fc962d0dce19340108003007219c401340299ff2003c39a8325017e03f421781e6804f1b9c064941d003a))))) (q (q (q (ReplayFast.packedGroup 6 0x94b16833903f6085c08d8191042619dc3de411b823619dc3de82190ad60dcc6fc402584121ba400185c9041e085c13c86e9002a06dc0358003004a0ce40fd86790237084411b814d042a1c3408d8e32804b1ba400a81b700d6000c2e4821d067201543199435295e530433b8025042a194c3ec8ed31dae1154138421d8c9e019c190820c842f1ba400182170ce6083c10481b70dd201ac00180150b920ce40fd866d042208740a6cb35172e05345c6421d8cda0c843278055295e02bc3ec421986e6379a109c60f0425085e2e48278842b0dcc716421386e638a2108ce3106e62e4a106c6ab0419046e08d8e28841f0cec0db420d846e4bb2104c00f036d075e2b68c88836f075c0db80150dd2000c4e781e7a0de29442b18ca6836f0db400186e9139e00540db906f1456158c5bc41d78dd200540db81d70aba0db465341d786da32ca0dbc6e9000600541e6408186e602020c0c67f1d31058633c865082371884345811b103e1b0c130816082e705cc598416386e6058a0b9c36915f5058e1b68c4a829b047441a40f58aba2bd206cc0f51fda054c89d40b981720362080d1f304b63fb207ac14f02c63f2206cc59309f2401205cc26104a2099c80b40ad820209ba048c685012102861e98224800703640f380b90dd2005437a874320de039c33b86f30dde172483780a1000605cc32682370d560e8c1268341036e03d40eb814d015a47c4796801c81eb1bcc2e4906f0dde1aac0db80a1000605cc3268237074609341a0818123e20ec4056c2f51e9a1b0c96a881f06fe530c3fd8dc31b2e02b46d840b98dde1ba406c8015041203d437a854f179602e42cb86f30cee1aac1074209802a576a06cc6ef03ce036437480150ce2082206cc0150dd21bd437985c90cda1934001854f0172165c06c9358841341bc0734099840a02620f3c6e903cd07a662a83691b91079e37a81e68133183404c41e78dde005400286f31db6005400281e717f607a420095690b0208a41fa964c840f0f4c12b837c83d332641b48e0483cf38a41b48cc4823b1fac3f69369103a04720c9c20504c904ce09984a682b715e4114411d8d1604720aad425093504ceb2f8192823b1dd4a6d40f59ef615747ae4015823a003c099811d002a41bc37a83710a5a03d200ac11d02660dc400a906f02aa28b42b18ba282ab047409986ef06e241bc0aa82d70dfa20cc40483a3097a079c116815b0cee197a0adc53302b5079e33884bc82ab0dc4ac94133823a003c377813306e214fcb1e413382660dc40aa855d03530de457b415586f22bd20a8cca1221a3292099c13306e204740a884ed03ce15740aa95751961055616b81a902a9079e276811d03ce55d465241e785ae06a48a8415182660dc416b811d0c564dacaba815119621a2c0aac6f31959054616b86fd10624da42ae8ca502a24542099c3712b89047e1b89622810302042ae855f16bd04761bb811f000a0de40998155023904ce08f80052c5a0ddc1bc85ab164d047e37a8377023e182c2af8334823f1be408f86ef02650786379925682670ddc00a86bf05ae1bf441981e718861be40f0887110621f549b48bfb139e0cd433084d92bfa13f40998351048219c44ef41e785ae077a0f0c3770ac20cd20efc7ed02e23aec87c41c5ac8a56aa0c1c663164d03d664685631489005607a80150676060c16b80af0dea1be42a6827b052d03d633f8015001e58b407a41bf800a15bc08e40f5800a06fa00ac1c5002a41bc07a41ab8766077c03e4015838a14bc0f08311035619cc17182d70dde32bc75f86f5002903d60f0867f059603d20f0c3b1038907662b48a4a839f013414586010aa5071637986792826150492b86f90806549c41987ed06fa19fc43841bf823a15bc09741ad9bea0dd45b241ab86f20dc457f41838de61be42e486790c990546b3581a8824f0ddc093410b847653ca04dc00f0d4a0174837810b01360dc42b38150813701740c1906f0135060eaba80b6813719c40c1809b0e1e0b8c1d68ebe830719c41d882f50dd61bb46ef82e30e1e1bf441c87212a3a1a140c141a98dfa20e439087fd10661fb42e18835235a57e49e9868b0bda17ac14e941905090626b47967083070dc4ae34167947605962b68c2482ab158c595405d80ba0d941b8815482c30954407415b8dfa20e4390883310122ff43438ee7035a1b04130821482b315a45104157a60617a493d4155814e28ea0a8c36518450506196873c825f0ddc1bc8b24824f0dc4623411f8a82593208ec3770aa9046e2e187ef0ff654b441a410d800a3bca085c3712c6d04162e195e8819713942fb826909c502be00287ca813f1a2c8554023813e1bcc05783390df221c492b86750cde504c201854100461a1417140c38a82504a00ad62506de0052057c0c30a320ec405786750196027c37a8dde81974f24065958c815f02bc061c09f0dde19f407a81050cde027c31181190de61bf441988091d72579438a8d9d0d22171c93a80c2820b41bc07ac33901db0dc425e40cb81fa114a050c6f5070a1cfc136409f8672028404f83710195027e0508339013d038e58985671615035e615856518490286050866f20de163a065cc230ace30aa061cba50ace15745f040b786f21a82053c5631851028619c85e706b212f204fc3592c45026e1b8954680cf019c212406b8dde) (ReplayFast.packedGroup 6 0x1c0437281d1262e19cc0958679171d08760c4806b0dba0642100cadd15be0d4c5704181830201ea0c4c07b039206241358267030249320e4c6e529c506260c486e5048e092400c9476831340fc130901103031b94a70406b8dc601aa095c68b0d0e2e22048c47300161e02040c12d0256015419c405b8b6e13a40e4403b810206041598aa91d32003c0c486710cee19ec01e95ef0bfe016c3928205040200ec37284650c120242100c35900061dda0e2c2f90402188411c418183021862040c1c50102000c1a98776810306240028080843714744c340c58436000c062421b8436000c1ab8d708437003c66240478006011a10cc5f116f5085e0018b0306ae2c7210ad16d10cd084e002807a841f14ac9e641fd86c20d5c579416d83fa083c0b691aa841f106420f919283fb467c8cc842b231d077e02f81df1f96178c7ef41df887210cc8c9418b81da31bc207954b005a050c0c54147828e31843048c5e828f187c3098cb68233187c3068cc281870064a9c4045898e0ea201ac66f037d0036006803506e2000c1ab8d12806b00340fe800f000630841b28c66801b1b940fe800f0006046400681e1006a02145774035801e181c324803518be003c1078c610d16000c610808f10361b0c17a87eb09360f2ca7b86e7038e04e40228c5d283e28fc2b694e918ad0116022800f18c21a2c36085c311a6149c0a3963f0aca15e4b35815b07b61f4c42483f90ce21e9426d87fb0e26030a052c00306da029208cc00d03fa0784007800306da0d5c58486e50c92343401a8d0b1a2a1d0c08c8264801b000c0f086e5001a084c423835703be07c414c41df80060d5cb378d090ace340433f867b175e1ee40ef8d0a842700340fe81e10dce071c37286e300060d5c68a8d0d2cd6342483781f10a6100360fe800f03c2003462f81fd001e19ec770400d801e000c610836115de1b8c63486e518c21a2c304808f0fd6206ca7b86c303f60bd41478a1d287600341678b9c83fb07f4109800304220d5c674408f8d164da43fb94db068a023a109cc3d0423000c2ac420f8dc631a20fec003000a07f40e68b0883fb0d740018005039a2c8a0f0c1e118ca00140078b4906e637620f0c00306ae34420e3c1e1038e31620f0c00306ae34120e3c003000a2cf40078dcd06b634120bdc83f24b210dc20e900c827f14ac70b4119984208145d740c181e61a8a049c0031841022658d8357160101ae035858480f7000c04940518006071c0289435004d01660d1819f0212517a028c07d00f602ec00b813e8097046433b8675037e015402881a3037e01540258059003607f406085b50b6613ac0f0866d02f61dcc04480d1108905ee3368ecd02f60a820f0c1bf00b2015406085b309d616d402890cb0096006c0fe81e104f6163433688450112083c2bf40c18cda0302106c00313b503060df805100aa432c02c81fd03c23b34106851902f613a4060820f8006163a106c6d10b7107f60f081f7023219d40df801b00b2012c02a80510c2219b439f877329e2034417785b7219607f2104c003072107f67a281fd067659320fec3bd290a111208cc66d02323b320f0c67503ee06fc02581e10442192c336830a82e705cc20c84331fed07869cc81bf83ee089c00294c082ab0554a8941b788e213a20d6d4e70b7906a60018eb2808701a41c34039808600e4825842b208906465828b2082e7486c2138ff482df10e420f904682c70014370415f82c618b40af86271ef9058e0af816f171504be03e80f71229046e5838139165103b6208840f017e0a7a04fc0ad081d000e37a800280cf1b8c03540038de6027c03380ed0cea000a033c067013e046c374962d01da04bc1bb84fa825f000c0a6800505ae58b437e88390e4219ec097816306f215ac0d68b6715c62c9c2898b6282c719bc0014067813e03b40018675013e001437480ed0dde000c0a680668237027c007811b02c61ba40028173025e003c0df4173800a003c035814d0cea019e32a832100ce0844337820d0f7e1d520b1c67b0235053610d83388237027c0768003800a000c37485f3170e0dcc71040ed801e027a00ac015045d039e2bc8150818717b42f783f52901027e37780e701da000c16a867501ce03b437c811b10e22fec16b80c30dfa20e4390840328260b5c04f81e08237039c00180ed0cf60b52076c11b20de039c076867b01ce046c837800306e229242b18c9e824f058c0b9411fa88a544a073c11f0dd2039c33d8df6823f000c07386e905a1039e08d906f023e1ba433d80e6823f046c83780030dd2110a08dc11b024e047c1b88c5c82371bbc08d8675024e047c0a686f3024e0b5c08f819118ca3184345853f221a16949b5419186e2049a0a6c37118d1049e08f86e91cf2047c3748588823f05340c8811f06e206a208fc191029a049caba8191029a047c1b88cb08323064433a814d023e15741b88ca48323053400183710aba327a0a8d59920d655e20a6c0030dd2047c23186752ba900de01b8da2823f054408f814d02a219ec0018ec282a3053437480031eca19ecaed41338c2604ca0a6c6ef023612cc37486f30aba0534a8c853b19521adc0a8414d8dd20dc42b3855d0cf63ada08dc0031d8a1ba41b880032ba9040634594a6804b040412882671fdd005612881fc80071bcc37481b700d6000c00a85c90412)) (q (ReplayFast.packedGroup 6 0x7c4372800f025a007401c8a5914ca297c52e8a3b07ea045c1b6802f14464484309957514d100e600e81f1000600e42b68d2a8073000c37281f1003a00e42b68d328073000c00c86e5001e001c0f8812d003a00e401f80452aea0fd401791210c262362017c00318de03b4aa58411081e460c06880cf005e051412580e903be054c091842b1f75011600181f10032003c00e803f0dca00e4003812d008a30bc6138aeb0c360fd4037912101da3f12022c00306da0602020c00315be0db45cc403f822a044c6124039801e000c00680852aea2c2201bc56d1495007600381f10032003c1ab877e8033001c03d81f10032001400e835d06c2060a00ec019000a000c0c483730e510066008800300260da40b3401380061ca2008c35706ba28f42b68c40800f000c8378007039a021c0028052800f41bc03d8011017a006490e86e7000603340a280070dca104438080130b6216dc37180c9016200740028041006e00e41b98b170c2606cc3648b1880732c1c30d8cf6806f0d741b08b310c2606cc3648b32803b0074001802d06ba1984629402d984e30dc2c08c28803b000c1ab836919de33fc2c08cf0803341bc03d86e7000600440668145017a001c00987010b6e1b9419c80190fa2049c03e80610c36032200cd06f00f60ce40038701002616dc0f88019006e0a3a00cd06f00f60ce43738003002203340a280bd000e1b942088701002616c42db86e3061a4e04174800d099e013433885dd0032011400e81c903d60e7438281568033000c025806a8023000c003906f00f61c0400986e50b6216dc008808d003202ec07e80f7033a1cd4016810902420ce402c81848033000c003906f00f6004c38085b70022392404686e703e21b9420885b101a6002c0bc80190346507401c800d063e0c9433d873502be032201cc07b0dc6000c36a809d0e6a1ab43ec8087032200fa00cd43b032e11cc19d84cf0daa00b2008c19f034e03c40484007a0de006400384c101a2033c05f800300f61b8c37381450dca00e419382490fb200b419c833b00aa004402cc385058e53040fb866f055500460018191002100e6003807b0dca000c38085b70032130406780bf01a21cd419282c5059a0e144324019800e02fca1d8841295a058c865807b0e0207c402d8058800f02fc0688003010641bc3728007070a02d401c939500fa00645fb82c502ea0aaa01cc00301061b9483780d1000e0e1405a80bf007205d487a8799051500e601c800301061b9483780d1000e0e1405a86e7017e2fdc3ec802d010e0cec04b95bf110d00e600180830dca41bc0688007070a02d40f880bf01c22fdc016833910560b1c2ed94c0800f020c372906f019e000c37381450dc602fc068800700ea1ab439a87d90322021c06e8c6f0071021e0018301164501d6372906f03e21b9c37180ed10820fcc0578075010d00b600186ad0e6a1f7a00dc14b1f79001e04180d120de033c00385bd2942001437280030dce05140f886e3017e021c0708075081e03b4017802d2a7e04dc18482cb003619d4a6e4075a0de025c90e88410bba01d2070c0bf01a20274192867d07dd027633b867507cd021e00686770cea0f9c079400781061b9483787010a32033c00186e7028a07c437185b3093a001c002803701c1001e05f8006810741bc03dc213041900dea1d8058802701ec38081f103a61b9c371800320de00dc1c48387070a05e405a85a10b7a004c0ed808705ce0cec5fb87de806f1b9c001803701de06b201bd06f00f61c040f881d30dce10443718003006e03a4039817d0e6e04441fa882d12d63ef201bc6e30dce07c4380851903a6104403d80e103aa076c41b906f030e000c0878199020600dc00681cd0cda19dc33a950107ce03cc04e8005167100de2c18003006e0374041873681bb070c0b792fd084e412a041c097079603ac001817d027613541fa84df0f9a1f5427f8153026a31447d2842320c23f94309808301ba0c549f7903b096a40b2070d06f000616f40cd81ed0ae6043c0be87370276044426a821b0e3a025a03dc1f1287601eca089435000a016203dc70103e2074c070807b0dc103ce001855903d204441ec8dd30eae45fa03ac00302da05a40a5873705a6183403a40e1a876068c9cb8017061101eea1d8003034606840dd80f307ee09143ae828880eb449c890841507e6446a025c60d0232187c02583531c4d01ae1ff861310e5012e306861f1add010e8aa82bb22f5006e017801b044d0026004806b0086064403a904d009601ac00480430322038403ac06b0012010c0c8940900a2484a025c76d02a6461a021c043025605ac03d804906420b2c19c40498da61c02021c049296e04ac08394090402095403a4009870a0ce419d83870212010c00482c301760c84025817e80870cec095804325ba49bc1a281c1160e2dd4a04876d207e054c8bc41c1808604ac19d816b2812041c03ad209029e45e2021c33b0256010c0e0807502d609540798107040347e40a7916283830cec1d28b7528121db423540438676070412a807500862dd203ac12b160e0e4403a41c186760ce402a8387025649dc1d2807b038204ac03a8b0727ea05aa0e0c1c10dce4faa0e8ccfb0d1633da0e4cd7b1ae61a146bb4189944606062b68b0c8257060419c818100f607240c4940b00d61d4410e8dd70402) (q (ReplayFast.packedGroup 6 0x35c087833b09ca0d5c1b08af080fb045c26e803b00fa043c19d86e309ba41bc3bd407d81ae02dc08b807d06c241bc087833b0ada288203ec117022202dc837810f06761c049988649022a293c51f8a4907aa01f2088c117016e41bc087833b0dce04545224103a9c60ec206bc0d7022e044408586e902050446085810da0de00ea085c10f09c9035e08784e50dd2043c19d8c250ada035a081c10314b9035e19d86e9147641bc06b41078c8a19dc6108c2d01d6308a081c6e9021e0cec01f40ad815a102a080cd6f07ea351207fc0ff04aa096c7e640ff9f9609ac8ac40818212065404040fd8c9203f204dc09b1ac21b946ad80ff1abe09943718d6281ff19dc3b040fd86da2c4a07bc61f0162536a079c4d90b02047c107408d82e60232078c3450bdd03b600187d081d71834103408580060212074c00303990386001960681bb000cb0a40d38a3200641b283570e02005a027c04f0989033e036883c819b184c5ee40c5818a2ccc1ae80cc818b0314066c003163103161ab800f15fd02fe31e85dc810f021c00780a515dd02f605a80bd049a029205ec357000600345848647003102de26e803a816b02dc05a8c5e816f000c6858005001e2d0c1ad8dd2816b000c1ab8d0a8163170c34588471092212c3f687fb0e42126ca2984150d81014e0588af7000602dc65980310c9202dc659803118ba32ac37f80bd195a30ac05a8cb1016e32cc37186e7196a323c03e83f5007614ac09c83cb0316014c8cd40b1800602c205ec0b70dca32ca05ac0b7196602d43258030816b000c05a40bb8c1e53943b8875a816f000cb1b40b595ee02c61b08c2a814f06a400b40a389c600ea04ed36d2795024641186c280bf58543e8805f06c2307a046d229243e106c8004089879601f2041c61f0d160414b2f86c080fb187c1b3404380861be403d40758ce208b2035c1ff15d62b7c1028b1480bf0dcc3e8401780f6017c00b406180f6005e007801680bf0014a9b800503ce01ea02ec1a52a6a129a02dd397282204f2029d36d09d101369b6817680630064000803106ae0d941b08cb3000a2e02018c01906ae00c4000801906ba311c1b08af72aea00043718031196a00641ae8c470dca32b4658868b0dce323c09c8003001a0fd430981bd233e460c8db4031800a0064000835d06c2003c59640198002000c00c80311ac2014cb038cf318560dcc0028b128063000c1b8804d0061014e00c800100061b8c3728d631ab61b9c69f800f1a1230ac02d8d590b86014c5db852f0cfe357c68e868b24d9016e33d876080a7000c102809904ca1a446af866d1ab901360028c2a80972c640028c32808f000c67683731619011600180851611010e001809b1de500e60018c3706da085a017c00319d60da41b98c23000a2c2a00cc019000619ecb0540298966040200cc0010076159c2b4855d0032007437380030dca00a468f8d411aca342c33b86711ad204cc6b340298dca1b9c37180030052159c6808d291a3234842bc860d07ea05440ad8d230cda3492014c6e50dce157400186770ce200346a98d4f1a7a04cc6a8401d8aba000c6aa401980061be41b8807b0072026c00c810d008d006600184ef1851001e259861f0549000602580010dce000c02295b300021b9c025804500f6005c00383b10dce006418285ac8033000c2c681f9035d005e00180b71d82000c05b8088800300640078045003a0064026835706c22c040008743174d00060268045003a0d5c003803903ae0acc0268045003a0d5c64c813906c22c0401780070072014c33d8cbd002e19dc66780290002319c15980030c3e08fc02d917b00860adc27b917080534ffc146810b051d005e0038019003a01341ab80451932017433d8cbd02720d84580800306320c6c66780292ba64ffc05181b7002e0f9463381430c3e017a02ec52b0af500a600e804d06ae011400c836116020c6c667867b197a326409c8003000200a43a68bf9235d00a600e804d06ae011400c836116020c6c6678319197a326409c80070072000c633861f00b600a487b815d1fba09fcac081ce8053001c014884100be16dc064405b9c9203bc9b6818c80030134022801d06ae326409c800318ce187c85793b726da3eac0ae800080b31d348564053803a01140268357000e56dc01c404d808a001c00e801f8072000c00f4045800e000c02e402f800e007401c8003008a0134002802f06e2029a017c04d000a0114003801d0072000c61a811300a604b4001839b1a8e0314689854d07ea00bc88f4053800e007401c804d000a000c0228c350226351c06280191a26027c1fa80532242184caba8d7880a7007406280450006351c68983f50a56001c0268005013e00649b6805309c20164aba80971af216dc30980c880b3013400c85cb1081014e8cd8153029e418ca089226809b011400e8003009602dc7578b1a8097003c00c4045803a00641ab836506c201140078b00808b00741b28357000a319c1ab8365003a001464c8139018a001c00c80030a560fd4022809f009601340ae957501fe58c48cf93b720cd012e0038003000a031464c83f5008a027c9b6804b233d0136062800519320fd4890804baaea58c466740458a9a0b7c096818b223d00e601c835706ca0d845288005145500e60018a6b06e20de451d80051445007600c80070006) (ReplayFast.packedGroup 6 0x1b404340598e02019400786450c9600dc374807f00a619e402c822106c230840ff813e80ff1c04032800f006e00ac3748361020d01960078039006e00ac38086070dc61b9c374807f184e30dc3458065185a19246108aeb013a544c0a8884b045a1c84b3b86731731027601b86e70dd21b8c0164065807200dc37186e900fe30dc01586e7184e02740298c2107ea020c0328228813b00dc37186e9186e00ac3738c272bce308203fc037005601f437286e30dce1ba403f8c9b00da31a203fc6e90dce1b9403e802b007201fc04e806d00190276015868b0b8600dc38086070dce23740e380f724da02c41cb8c6b0e0e30ec1b58573070a0e1c1d883b305ce06ecac282c10b7101fe01b802b00fa1b9438086e70dd201fc3248c9100da02d203fc00d03fa01b609c806c8073003c01c8037005601f437286e70dd230cc09c81e100db0fd4295818b23364db488f4049801e334201cc0370dce003c64b40378072138c01b806d0dce1ba4024835700fd012601b806d0e0201240f0864900720ccc03e86e9013a41bc09680a306ae35a204ec03700da01f437286e30dce1ba404e40a3a2320f5448d409d83c20ccc06a8597225254fc1ab840f02024ce2024c06d006e012203fcd450a4234da036c0390dce027403684e3041501b604e806d00fe080c38086450c9600e4199807d20de138c33c8059025a08848838fb30862029204ec06d00fe080c38086450c9600e4199807d014641bc2718679025a0884885407f8072028c380864b0dce01f401c808700fe0d5c32283330dd241bc2718679025a0884035910a80ff14dc29584e316b501b638086450c961ba41b68357162900e6380806d0c8a00e405a86e70dca31bc374864b005619e4199807f03fa350203fc33307ea0d5c110806b0a56496a036c357007200dc38086e91ad219240244039879600dc015807d0e02181c37286e30dce1ba41d185c306ae00e46bd806d177e05c410290f9047a1fe43fa8791066e0cbc024860721f21fd43be82051a8a170c12681e102020264abc85ef0d3208c43b1942f28421e0c15182bf057a036c183406d8e8600dc01c804986da031201cc6790dce1b943808c6f0dd2192c03f83570b920ccc110806b0206012405c80870da205ea01bc357007200dc1e5802b00da02740aa806504490276373803900561ba405e809d1a8203cc6a6409d806e1754380406d80da172401c802b0e021ba405b809c80db00e401b83cb00561c0430386e70dd201b205bc0bd2bce03f46ac409d8dce00ac37481c71a7e00a42bb8d3c80db1a2c02b89b90935015e05e8d412bce356201cc35700ae1b8c3808649066600e202bc02b0dc61ba46b585c3006e0f2c38086070b9a1fac3fb86e71a9234541fa85ef04561adc9c787f30f6e01b402b84a50a5610f2036c02b0dce1b8c3748d4907ea1c04303806d0a5610fa02bc6e30dd235ac02b81fb040a0a1c1888bc280af1ba43718d150dce1b946378701233a05ea01bc6e30dd20d5c02b80371ac641bc271876680af1adc006802b06ae1ba402b95e7013a02dc37480a309c641bc33d8716816f356483784e30d35027601583f50d160d5c35b87010dd2172404c8229271e16043a18bb480af0d5c35b802b0e021b9c3748057271e35043a1805b83262eca02bc3570e021b9c374864906da2c3a01bc5a3014500ae01580a3006e1c0437286e900ae016c32580b70e02016c322864b079600dc03e86070dca1ba404e836d006d02de5dd835515cd027658b809d1705016e38086e503e6015c1e5802b006e01f438086070dca1b8c37386e90c9202dc02d855d1e81016e02d90f90aba300202dc05b040a042a02dc7f50f221fcc3f387eb26d2156c19b81f5065600344908d431ae635bc259943f0af215f4ab680e500b502de6ad8f5f181a0276195820524f9015e3a1805680b7148c06f40578cfa1c04027c6e502c100ae01b833320de013c015867f0cfa032a015c09d009e098c271805720de00dc19987010dca1b9c374812900561f5c05b864918de032c1d9805b018204241ab8d6482130424085c35717750426102817b001903060278701016e41bc01b83330c92032c23784e2816f013c2718701013a1b940f9409d809e41bc01b83330e02191433b80ca80b31c0432581aa809f41bc37280590dca41bc02740598ada157c55c404f955e158c76f4037801e00dc3728c8300b2013c63040598dce1ba43a6404f8dca027405b80c10dd230bc01b8c8304c6138c02b906f14961b9c09480cb027214ac084867f2266013c0c78058813b030401b86e51906098c3748c2f016e1c04373864918c22bec097809c81831b9400780530182159c63840d78ace014a060c00f00a602dc37186e5198e15e401b8c8307c6318465b86710cee08b40038cc2816f1b9437386e91a86324c002836116d900de00786e5006e41bcac5407d821601f4087833b0dca04340d8407d81ae043c19d87010dce01f405b80c10c96042c5ad835518f5030637380b700fa035c087833b0e021b9437184e5022101fe03f80c1076d044663d8ed9022219241aa8b5a82233b543288ed10e86064c5f340b780fa043c38080b726621924088800d06761b9437186e707ea044c13184e700a6165c1e08c6f0a464ce2089c3f51916321c64095e70452020c032805282230d5c06b40b780fa)))) (q (q (ReplayFast.packedGroup 6 0x1a3c003c01100260d5c1b280170dca001c37186e70cf60054006801d0046579c00f8c708047008c337822c803f159c008401d8ace31aa00ac01100260d5cb17400780260d5c1b280170dc60034008801306ae0d9400b86e5000e330c0248015192e32ec30680eb01ce01d463a400780260d5c1b280170dca00440038cb7003a32fc00680290aee327a00ec01306ae0d943718016800f004c1ab8365002e1b8c00f8007001a0044009835706ca005c37284b30dce00746638c9b004603ac116867118f1007637281d900371a2c0479672800f007c009835706ca005c3728011003a08b400686e70046006c00385791925008e66381331935007e009835706ca005c3728146803b004c1ab8365002e19c437280110b460034b1f84cb003a1b9c6498c9b014231aa00ec01306ae0d9400b86710dca00442d1800309da04e4026801d23320fd406b8c70803b2754b1591a88017004c1ab800b01ea004200ac01306ae0d9437380168023004c1ab801100160d9400b805300be01642a38af10abe2bd2008c0310c0e004c1ab8365002e014c373835d0006192c3248643001a005400e8c49188614ac1fa8139003e3104008856b0a2230fc198836b1871007e2a3874d0316466a00ec01306ae0d9400b80590dfe00c200dc08f10360ec417a8090802b00c4009835706ca005c321835d18961bfc01540138016000c00c80130036005400e8b130c86356a00ec01b00260064001855d00461574005800316210056009801b002a0da400f800b000600640158547003a157c5888003003200ac2a3801d0abe008e3218d4e803f006400180dd0c8633da00ecb0d0c8634ca009c01506d2006c00f801d030e006401180130dce006400185470dc6016467f80dd19de192c32484e3001a33ec0448cf4803f005400e80250ad2038200ec0150036007400f802d0006002c511803d01c500b600c80230032192c006864906d2000c0708a5719ea00b43738cee805b03ac01e802e803f007400d801506d2006400186e7003e192c324800d004a295c67d8cf519de0dac2958ceb07a60df460280cc804b006400d80230029007e00580030049007600d80150016000c00e801f004b017c8378a22803f007c1b48003004a1b8c67f40258032008e37f8036803f0064325800d0c921b9c1b486070006008c2e1801f19f600e40a08d450a8e1ea469b4023800633d48378a62803f1a2c373800301ee02c438381b9003e335447d88ff19de0e6408280990106281c245401f8dce000c3a1906f145e026452f401d803600541b480190006007c324801d19e6356404d8743079d007600c801b003e192c0068649003a177c00a83690006008c67d8cf519fe074425995e700f233bc0f7803a8047006432586490c0e1d0c001800d004615743738d530006579c02d8056804735ec6738bc300ba35dc2b386711a51007e005800300662c4a00ec6e3003700541b8801f002a0dc403d906f003a029a00ac01b00f600643038003183e002c57582110c96012c3218c2f0c9230b437180148037006400d86ff00b1006e005800315d6006400b80430cf6467401140158b86000c61b811d0162544c2e683cb07aa3094afd802c8017093402f800b296202cc1db400b849a0d84022836d049a017c005801b03ba014c03080590a320d8400c8607000601bc00a8025184600fc616825307a61714489822d0ce6010201fc24d000618f432285d70206132c0544025849a017c005801b03ba0d841b68003007a307433d8c2d06da0934338822d06c2000c33b867f18660714020401b8766017a00ac4b3095a30cc33b8c228017017c1d98361008a002c1b0836d00c2017c02c800300de01ac9d88053002a151401f801b2a4230cc2598fc08037000c1b0806100be0164005836d003201bc03593b1002a151401f81e30c7e09240328fb5062e09547db401580de0d8400c836d00c2017c00180ef184e009400a863f062e040c617841101fe0fd400d406b80d628ea032c36100060db451d806100be0164032806b8a8e0592032c06f0016000c1b6836111960064030805f00b2078c9d880250a8a00fc7da825104aa3ecc7db8221046a191400a402580de0d8400c836d00c2000c0778c27002a18fc3228c2f00d608841fa8411201900561b6805306c2000ca9084a91865002e1b0801900c2017c02c8003018604b427080250dce151c00581e32762021410f8243015a02e400a86d7018d017e001805e801719e4006812d00c2151c00181e32762030c121867d103219e433f84cb0a8a02b42709409002a018409685450a8e4ec405684e12812000c3b6867f0cf2132c067800b00c90096a1a80c30a8e01b4012807d010d0096001837306da0d840298a3b183e072c1da83b70596009203ec06d286a1514001936d0a8e138433f8679099602ac1eb809e80db1514001936d286a13840618547043e0364036800306da0d840298a3b00d6072c05f8247004901b600185470d260d5c0ac8052801703b49d893b3015a1b8c10b800b0cd21b4c36a809680171b8c07c93b103c619cc18b867f00161ac4062837b20f21a1c35e4065876203b201fc03f14ba045c51d405980561c04032800f006e191437380591922192c57986e9184e1b8c64d8679174202ec336822c80b31c04032800f0c9600dc015807d0dca1b9c374805915d6) (ReplayFast.packedGroup 4 0x1b9420880d1070a0b1c009402384120cec001800f006a002419c8055000a02bc03b802300560e1c01980292c5a06ec2ec8031037e00ba01ac6ff001900ce006800f005658b4a7481e4806319f40068547006200342a3867f019500c600680050e020534027402f81160e14098401f8dce003200ec017244a48cc00d8ffa802f007400f8017200100767fb801d2451005e20f801680130014004402d811a005a015c33b01020e1a014c00b16260d74596400d801a0182012c00b0321008e29e8016803f108400b401d8872005a00dc427002f002c0068086802b175c000400b86c20054005800f01d10056005836d0125002e003824d00c20054005824d002e151c007855f008d005e00780030dce006c126801709ca14ac0044017801e1b9c00d824d0006011c28e80090675002e00580150aba005a00dc00306e633ba00bc00306e633ca00ac00b00060dcc1b08cf0802700d43b94011858e06fa006c005000d002e0078007801a001caba800a801b002c009835706ca005c003864b01a61b8c37386e500220d746258c4318a604e42bc8c3d07ea159c2808c3f0fb61f7433d87fd109a3124385860d0b8603c2003c00d002a0044009835706ba001c6278365002e19ec624801b0dc6314a00dc61f0966006c3728c4a802b0044009835706ba)) (q (ReplayFast.packedGroup 3 0x45b40134001801a0ce400286e70292050c0008008802706d4822815322fd000600686ff00010026002800908d6502401040118022003c0018067000a0092008c005067650d419d800f002e00441c380fb00d10046009800d002200ac011867b003607c433f8094803700ac005800f000a0c4a009c0110026008c016846f003900460088017805e00ac00580130046003c0018005072202bc0f283130192005c7fd801b244900be011800080230034015802306720cec02a801103e201c2008c33906760154265867500220e12015c00d0dce02bc00183912c5a008c01580770002152a009c00d0dce003419c833b00aa) (q (ReplayFast.packedGroup 2 0x14014800902360d745878b1d00321594a1f8607008e211c2b487ed1446018c277821880130044002800900a2085489f400980220004007846b00e607b40f281250a950006008800f00060ce400a833b001a0004373800526da00242a380af0cfe0fbc00580128003003419c86e7000a05240a1800100e6) (ReplayFast.packedGroup 0 0xe000c00f8383001e002c008800100ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34303 : (runProg 6 (evenMask 217) (s34303,get4 s34303 0) p34303).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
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
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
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
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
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
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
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
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h46 h64 h76 h94 h95 h100 h109 h123 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u123 (R u121 Z2949 121) 123)
  have u125 := (R u123 (R u121 Z2954 121) 123)
  have u113 := (R u123 (R u121 Z2955 121) 123)
  have u105 := (R u123 (R u121 Z2956 121) 123)
  have u89 := (R u123 (R u121 Z2957 121) 123)
  have u59 := (R u123 Z3018 123)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u118 := (R (R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126) u128 128)
  have good : Claims4 f s34303 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3795,Z6791,(R u1 Z5 1)⟩,⟨Z877,Z4698,Z7436,Z877⟩,⟨Z1790,(R Z5287 u109 109),Z1790,Z1790⟩,⟨Z2658,Z5621,Z2658,Z2658⟩⟩,⟨⟨Z194,Z4132,Z6881,Z194⟩,⟨Z1009,Z4981,Z7606,Z1009⟩,⟨(R u7 Z1987 7),Z5376,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u118 Z2821 118),(R Z5695 u100 100),(R u118 Z2821 118),(R u118 Z2821 118)⟩⟩,⟨⟨(R u1 Z389 1),Z4320,(R Z7073 u95 95),(R u1 Z389 1)⟩,⟨Z1203,Z5086,(R Z7779 u95 95),Z1203⟩,⟨(R Z2214 u59 59),(R Z5443 u100 100),(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),Z5781,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R Z649 u109 109),(R Z4494 u100 100),(R Z7258 u95 95),(R Z649 u109 109)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5176,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2413,Z5510,Z2413,Z2413⟩,⟨Z3546,Z5857,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3829,Z6813,(R u65 Z26 65)⟩,⟨Z912,Z4905,Z7467,Z912⟩,⟨Z1825,(R Z5315 u100 100),Z1825,Z1825⟩,⟨Z2679,Z5641,Z2679,Z2679⟩⟩,⟨⟨Z271,Z4177,Z6898,Z271⟩,⟨Z1047,Z5006,Z7627,Z1047⟩,⟨(R u71 Z2023 71),(R Z5392 u109 109),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2853,Z5714,Z2853,Z2853⟩⟩,⟨⟨Z483,Z4349,Z7156,Z483⟩,⟨Z1230,Z5114,Z7801,Z1230⟩,⟨(R u12 Z2246 12),Z5459,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3335,Z5799,Z3335,Z3335⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4544,Z7277,(R (R Z703 u94 94) u110 110)⟩,⟨Z1579,Z5199,Z1579,Z1579⟩,⟨(R Z2453 u109 109),Z5541,(R Z2453 u109 109),(R Z2453 u109 109)⟩,⟨Z3619,(R Z6722 u95 95),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3875,Z6837,(R u1 Z42 1)⟩,⟨Z952,Z4941,Z7496,Z952⟩,⟨Z1844,Z5342,Z1844,Z1844⟩,⟨Z2699,(R Z5659 u100 100),Z2699,Z2699⟩⟩,⟨⟨(R u71 Z324 71),Z4240,(R Z6973 u95 95),(R u71 Z324 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5035 u109 109),Z7665,(R (R Z1102 u30 30) u54 54)⟩,⟨Z2064,Z5408,Z2064,Z2064⟩,⟨(R (R Z2899 u54 54) u64 64),Z5735,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R Z541 u76 76),Z4400,Z7194,(R Z541 u76 76)⟩,⟨Z1341,(R Z5131 u100 100),Z7831,Z1341⟩,⟨(R u12 Z2262 12),Z5475,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3390,(R Z5823 u109 109),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z742 71),Z4602,Z7320,(R u71 Z742 71)⟩,⟨(R u1 Z1675 1),Z5220,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2506 u110 110) u128 128),Z5578,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3670,Z6743,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4076 u100 100),Z6864,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 Z981 28),(R Z4958 u109 109),(R Z7569 u95 95),(R u28 Z981 28)⟩,⟨Z1928,(R Z5358 u100 100),Z1928,Z1928⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z5676 u100 100),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4284 u109 109),Z7030,(R u7 Z340 7)⟩,⟨(R u7 Z1146 7),Z5060,Z7710,(R u7 Z1146 7)⟩,⟨Z2177,Z5427,Z2177,Z2177⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61),(R Z5764 u109 109),(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61),(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨(R u28 (R u12 Z562 12) 28),Z4456,Z7221,(R u28 (R u12 Z562 12) 28)⟩,⟨(R u28 (R u12 Z1402 12) 28),Z5151,(R u28 (R u12 Z1402 12) 28),(R u28 (R u12 Z1402 12) 28)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z5492,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3498,Z5839,Z3498,Z3498⟩⟩,⟨⟨(R Z805 u76 76),(R Z4648 u109 109),Z7377,(R Z805 u76 76)⟩,⟨Z1746,(R Z5260 u109 109),Z1746,Z1746⟩,⟨Z2619,(R Z5600 u109 109),Z2619,Z2619⟩,⟨Z3742,Z6766,Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3803,(R Z6797 u95 95),(R u1 Z13 1)⟩,⟨Z887,Z4703,Z7440,Z887⟩,⟨Z1808,(R Z5291 u109 109),Z1808,Z1808⟩,⟨Z2667,(R Z5625 u109 109),Z2667,Z2667⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4143 u100 100),Z6885,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1018 u92 92),Z4986,Z7612,(R Z1018 u92 92)⟩,⟨(R u7 Z1995 7),Z5380,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2829,(R Z5700 u100 100),Z2829,Z2829⟩⟩,⟨⟨(R u65 Z418 65),Z4326,Z7089,(R u65 Z418 65)⟩,⟨Z1210,(R Z5090 u100 100),(R Z7784 u95 95),Z1210⟩,⟨(R u123 Z2223 123),(R Z5447 u100 100),(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨(R (R (R Z3233 u59 59) u61 61) u64 64),Z5785,(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨Z653,(R Z4500 u100 100),(R Z7262 u95 95),Z653⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),Z5183,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨Z2425,Z5516,Z2425,Z2425⟩,⟨Z3551,Z5863,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3837,Z6817,(R u65 Z30 65)⟩,⟨Z916,Z4914,Z7472,Z916⟩,⟨Z1829,(R Z5319 u109 109),Z1829,Z1829⟩,⟨Z2683,Z5645,Z2683,Z2683⟩⟩,⟨⟨Z297,Z4182,Z6911,Z297⟩,⟨Z1070,(R Z5013 u109 109),Z7632,Z1070⟩,⟨Z2036,(R Z5396 u109 109),Z2036,Z2036⟩,⟨Z2864,Z5718,Z2864,Z2864⟩⟩,⟨⟨(R Z487 u76 76),Z4356,Z7167,(R Z487 u76 76)⟩,⟨Z1234,Z5118,Z7810,Z1234⟩,⟨Z2250,Z5463,Z2250,Z2250⟩,⟨Z3353,Z5809,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z710 7),Z4562,Z7284,(R u7 Z710 7)⟩,⟨Z1614,Z5207,Z1614,Z1614⟩,⟨Z2463,Z5545,Z2463,Z2463⟩,⟨Z3635,Z6726,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3883,(R Z6850 u95 95),(R u65 Z63 65)⟩,⟨Z968,Z4946,Z7510,Z968⟩,⟨Z1894,Z5346,Z1894,Z1894⟩,⟨Z2707,(R Z5663 u100 100),Z2707,Z2707⟩⟩,⟨⟨(R u71 Z328 71),Z4254,Z6986,(R u71 Z328 71)⟩,⟨Z1114,Z5039,Z7674,Z1114⟩,⟨Z2076,Z5412,Z2076,Z2076⟩,⟨(R u118 Z2907 118),Z5748,(R u118 Z2907 118),(R u118 Z2907 118)⟩⟩,⟨⟨(R u12 Z548 12),Z4416,Z7199,(R u12 Z548 12)⟩,⟨(R u28 Z1349 28),(R Z5135 u100 100),Z7840,(R u28 Z1349 28)⟩,⟨(R Z2289 u100 100),Z5480,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3428,(R Z5827 u109 109),Z3428,Z3428⟩⟩,⟨⟨(R u12 Z770 12),Z4614,Z7329,(R u12 Z770 12)⟩,⟨(R (R Z1706 u105 105) u113 113),Z5234,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨Z2560,(R Z5587 u100 100),Z2560,Z2560⟩,⟨Z3694,Z6750,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4092 u109 109),Z6868,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z985 28),Z4963,Z7576,(R u28 Z985 28)⟩,⟨(R u118 Z1953 118),(R Z5362 u100 100),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2761,(R (R Z5681 u100 100) u109 109),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z344 7),Z4295,Z7038,(R u7 Z344 7)⟩,⟨(R u71 Z1161 71),Z5071,Z7723,(R u71 Z1161 71)⟩,⟨(R (R (R Z2187 u105 105) u110 110) u122 122),(R Z5431 u100 100),(R (R (R Z2187 u105 105) u110 110) u122 122),(R (R (R Z2187 u105 105) u110 110) u122 122)⟩,⟨(R u123 (R u121 Z3048 121) 123),Z5768,(R u123 (R u121 Z3048 121) 123),(R u123 (R u121 Z3048 121) 123)⟩⟩,⟨⟨(R u28 (R u12 Z566 12) 28),Z4468,Z7226,(R u28 (R u12 Z566 12) 28)⟩,⟨(R u28 (R u12 Z1406 12) 28),Z5155,(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5496,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3505,Z5843,Z3505,Z3505⟩⟩,⟨⟨(R Z809 u76 76),Z4662,Z7385,(R Z809 u76 76)⟩,⟨(R Z1760 u100 100),(R Z5269 u109 109),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2632,Z5607,Z2632,Z2632⟩,⟨Z3763,Z6774,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3818,Z6802,(R u1 Z18 1)⟩,⟨Z899,Z4712,(R Z7456 u95 95),Z899⟩,⟨(R Z1816 u100 100),Z5296,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2671,(R Z5630 u109 109),Z2671,Z2671⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4154,Z6889,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1023,(R Z4992 u100 100),Z7619,Z1023⟩,⟨(R u71 Z2010 71),Z5384,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2836,(R Z5704 u100 100),Z2836,Z2836⟩⟩,⟨⟨(R u12 Z441 12),Z4334,Z7122,(R u12 Z441 12)⟩,⟨Z1219,(R Z5094 u109 109),(R Z7789 u95 95),Z1219⟩,⟨Z2233,(R Z5451 u100 100),Z2233,Z2233⟩,⟨(R (R (R Z3261 u95 95) u125 125) u128 128),(R Z5790 u109 109),(R (R (R Z3261 u95 95) u125 125) u128 128),(R (R (R Z3261 u95 95) u125 125) u128 128)⟩⟩,⟨⟨Z663,(R Z4508 u100 100),Z7266,Z663⟩,⟨Z1559,Z5188,Z1559,Z1559⟩,⟨Z2434,(R Z5522 u100 100),Z2434,Z2434⟩,⟨Z3570,Z5869,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3858,Z6824,(R u65 Z34 65)⟩,⟨Z938,(R Z4925 u100 100),Z7476,Z938⟩,⟨Z1833,Z5323,Z1833,Z1833⟩,⟨Z2687,Z5650,Z2687,Z2687⟩⟩,⟨⟨(R u7 Z306 7),Z4194,Z6920,(R u7 Z306 7)⟩,⟨Z1075,Z5018,Z7642,Z1075⟩,⟨Z2044,Z5400,Z2044,Z2044⟩,⟨Z2875,(R Z5727 u109 109),Z2875,Z2875⟩⟩,⟨⟨(R Z492 u76 76),Z4364,Z7182,(R Z492 u76 76)⟩,⟨(R u57 Z1248 57),Z5122,Z7822,(R u57 Z1248 57)⟩,⟨Z2254,Z5467,Z2254,Z2254⟩,⟨Z3375,Z5815,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z719 7),Z4578,Z7289,(R u7 Z719 7)⟩,⟨(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),Z5212,(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128)⟩,⟨Z2485,Z5557,Z2485,Z2485⟩,⟨Z3647,Z6733,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3915,(R Z6854 u95 95),(R u65 Z67 65)⟩,⟨(R u28 Z972 28),Z4950,Z7521,(R u28 Z972 28)⟩,⟨Z1909,Z5350,Z1909,Z1909⟩,⟨(R Z2715 u100 100),(R Z5668 u100 100),(R Z2715 u100 100),(R Z2715 u100 100)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4266 u100 100),(R Z7001 u95 95),(R u71 Z332 71)⟩,⟨Z1129,Z5045,Z7680,Z1129⟩,⟨(R Z2081 u100 100),Z5416,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u118 Z2916 118),Z5755,(R u118 Z2916 118),(R u118 Z2916 118)⟩⟩,⟨⟨(R u12 Z553 12),Z4434,Z7208,(R u12 Z553 12)⟩,⟨(R (R (R Z1388 u89 89) u92 92) u95 95),Z5141,Z7844,(R (R (R Z1388 u89 89) u92 92) u95 95)⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z5484 u109 109),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3445,(R Z5831 u109 109),Z3445,Z3445⟩⟩,⟨⟨(R u12 Z777 12),(R Z4624 u109 109),Z7342,(R u12 Z777 12)⟩,⟨Z1723,Z5238,Z1723,Z1723⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5591 u100 100),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3712,Z6756,Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z164,Z4108,Z6872,Z164⟩,⟨(R u28 Z990 28),Z4968,Z7586,(R u28 Z990 28)⟩,⟨Z1963,Z5368,Z1963,Z1963⟩,⟨(R u126 (R u118 Z2806 118) 126),(R (R Z5685 u100 100) u109 109),(R u126 (R u118 Z2806 118) 126),(R u126 (R u118 Z2806 118) 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4306,Z7047,(R u71 Z364 71)⟩,⟨(R u71 Z1174 71),Z5078,(R Z7770 u95 95),(R u71 Z1174 71)⟩,⟨Z2196,(R Z5435 u109 109),Z2196,Z2196⟩,⟨(R u123 (R u121 Z3058 121) 123),Z5772,(R u123 (R u121 Z3058 121) 123),(R u123 (R u121 Z3058 121) 123)⟩⟩,⟨⟨Z621,(R Z4478 u100 100),Z7236,Z621⟩,⟨(R u28 (R u12 Z1410 12) 28),(R Z5165 u109 109),(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,⟨(R u46 Z2370 46),Z5501,(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3521,Z5847,Z3521,Z3521⟩⟩,⟨⟨(R u1 Z817 1),Z4672,Z7397,(R u1 Z817 1)⟩,⟨Z1765,Z5274,Z1765,Z1765⟩,⟨(R Z2638 u59 59),Z5611,(R Z2638 u59 59),(R Z2638 u59 59)⟩,⟨Z3780,Z6782,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3824,(R Z6809 u95 95),(R u65 Z22 65)⟩,⟨Z905,Z4724,(R Z7460 u95 95),Z905⟩,⟨Z1821,Z5310,Z1821,Z1821⟩,⟨Z2675,Z5637,Z2675,Z2675⟩⟩,⟨⟨Z267,Z4166,Z6894,Z267⟩,⟨Z1038,(R Z5000 u100 100),Z7623,Z1038⟩,⟨(R u71 Z2018 71),Z5388,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2843,(R Z5709 u109 109),Z2843,Z2843⟩⟩,⟨⟨Z465,Z4342,Z7148,Z465⟩,⟨Z1225,Z5099,(R Z7795 u95 95),Z1225⟩,⟨Z2242,Z5455,Z2242,Z2242⟩,⟨Z3321,(R Z5794 u109 109),Z3321,Z3321⟩⟩,⟨⟨Z689,(R Z4524 u109 109),Z7273,Z689⟩,⟨Z1568,Z5193,Z1568,Z1568⟩,⟨(R Z2449 u109 109),(R Z5531 u100 100),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3609,Z6714,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3862,(R Z6830 u95 95),(R u1 Z38 1)⟩,⟨Z943,Z4935,Z7486,Z943⟩,⟨Z1837,Z5327,Z1837,Z1837⟩,⟨Z2691,(R (R Z5655 u100 100) u109 109),Z2691,Z2691⟩⟩,⟨⟨(R u71 Z319 71),(R Z4208 u100 100),(R Z6950 u95 95),(R u71 Z319 71)⟩,⟨Z1082,(R Z5031 u109 109),(R Z7656 u95 95),Z1082⟩,⟨Z2053,Z5404,Z2053,Z2053⟩,⟨Z2884,(R Z5731 u109 109),Z2884,Z2884⟩⟩,⟨⟨(R u12 Z503 12),(R Z4376 u100 100),Z7187,(R u12 Z503 12)⟩,⟨(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),(R Z5127 u100 100),Z7827,(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122)⟩,⟨(R u12 Z2258 12),Z5471,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3384,(R Z5819 u109 109),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z725 7),(R Z4592 u109 109),Z7295,(R u7 Z725 7)⟩,⟨Z1659,Z5216,Z1659,Z1659⟩,⟨(R (R Z2501 u110 110) u128 128),Z5566,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3661,(R Z6739 u95 95),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4062,Z6858,(R u65 Z71 65)⟩,⟨Z977,(R Z4954 u100 100),Z7547,Z977⟩,⟨(R Z1922 u109 109),(R Z5354 u100 100),(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨Z2719,(R (R Z5672 u100 100) u109 109),Z2719,Z2719⟩⟩,⟨⟨(R u7 Z336 7),Z4274,Z7014,(R u7 Z336 7)⟩,⟨(R u7 Z1139 7),Z5054,(R Z7698 u95 95),(R u7 Z1139 7)⟩,⟨(R u57 Z2095 57),Z5421,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2929 u128 128),Z5760,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u12 Z557 12),Z4442,Z7216,(R u12 Z557 12)⟩,⟨(R u28 Z1398 28),Z5146,Z7849,(R u28 Z1398 28)⟩,⟨Z2310,Z5488,Z2310,Z2310⟩,⟨Z3472,(R Z5835 u109 109),Z3472,Z3472⟩⟩,⟨⟨Z798,(R Z4640 u109 109),(R Z7364 u95 95),Z798⟩,⟨Z1729,Z5246,Z1729,Z1729⟩,⟨Z2602,(R Z5595 u100 100),Z2602,Z2602⟩,⟨Z3719,Z6760,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4124,Z6877,(R Z190 u100 100)⟩,⟨Z1002,Z4976,(R Z7602 u95 95),Z1002⟩,⟨Z1977,Z5372,Z1977,Z1977⟩,⟨(R u126 (R u118 Z2813 118) 126),(R Z5691 u100 100),(R u126 (R u118 Z2813 118) 126),(R u126 (R u118 Z2813 118) 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4316,Z7052,(R u71 Z368 71)⟩,⟨Z1195,Z5082,(R Z7775 u95 95),Z1195⟩,⟨Z2207,Z5439,Z2207,Z2207⟩,⟨Z3071,Z5777,Z3071,Z3071⟩⟩,⟨⟨Z628,(R Z4486 u100 100),Z7244,Z628⟩,⟨(R u28 (R u12 Z1414 12) 28),(R Z5170 u109 109),(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,⟨Z2407,Z5506,Z2407,Z2407⟩,⟨Z3528,Z5851,Z3528,Z3528⟩⟩,⟨⟨(R u65 Z849 65),Z4686,Z7419,(R u65 Z849 65)⟩,⟨Z1779,Z5278,Z1779,Z1779⟩,⟨(R u123 Z2647 123),Z5615,(R u123 Z2647 123),(R u123 Z2647 123)⟩,⟨Z3786,Z6787,Z3786,Z3786⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3799,Z6792,(R u1 Z6 1)⟩,⟨Z879,Z4699,Z7437,Z879⟩,⟨Z1791,(R Z5288 u109 109),Z1791,Z1791⟩,⟨(R u123 Z2659 123),Z5622,(R u123 Z2659 123),(R u123 Z2659 123)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4136,Z6882,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1012,(R Z4983 u109 109),Z7607,Z1012⟩,⟨(R u7 Z1990 7),Z5377,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2825,(R Z5696 u100 100),Z2825,Z2825⟩⟩,⟨⟨(R u1 Z392 1),(R Z4322 u100 100),Z7076,(R u1 Z392 1)⟩,⟨Z1204,Z5087,(R Z7780 u95 95),Z1204⟩,⟨Z2220,(R Z5444 u100 100),Z2220,Z2220⟩,⟨Z3211,Z5782,Z3211,Z3211⟩⟩,⟨⟨(R Z650 u109 109),(R Z4495 u100 100),(R Z7259 u95 95),(R Z650 u109 109)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5178,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2415,Z5511,Z2415,Z2415⟩,⟨Z3547,Z5858,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3830,Z6814,(R u65 Z27 65)⟩,⟨Z913,Z4906,Z7468,Z913⟩,⟨Z1826,Z5316,Z1826,Z1826⟩,⟨Z2680,Z5642,Z2680,Z2680⟩⟩,⟨⟨Z294,Z4178,Z6899,Z294⟩,⟨Z1049,Z5009,Z7628,Z1049⟩,⟨Z2024,(R Z5393 u109 109),Z2024,Z2024⟩,⟨Z2856,Z5715,Z2856,Z2856⟩⟩,⟨⟨Z484,Z4350,Z7158,Z484⟩,⟨Z1231,(R Z5115 u100 100),Z7803,Z1231⟩,⟨Z2247,Z5460,Z2247,Z2247⟩,⟨Z3337,Z5800,Z3337,Z3337⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4546,Z7278,(R (R Z704 u94 94) u110 110)⟩,⟨Z1606,(R Z5200 u109 109),Z1606,Z1606⟩,⟨Z2454,Z5542,Z2454,Z2454⟩,⟨Z3620,Z6723,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3880,Z6838,(R u1 Z43 1)⟩,⟨Z964,Z4942,Z7499,Z964⟩,⟨Z1871,Z5343,Z1871,Z1871⟩,⟨Z2701,(R Z5660 u100 100),Z2701,Z2701⟩⟩,⟨⟨(R u71 Z325 71),Z4244,Z6976,(R u71 Z325 71)⟩,⟨Z1103,Z5036,Z7667,Z1103⟩,⟨Z2070,Z5409,Z2070,Z2070⟩,⟨(R (R Z2900 u54 54) u64 64),Z5736,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R Z543 u76 76),Z4404,Z7195,(R Z543 u76 76)⟩,⟨(R u28 Z1343 28),(R Z5132 u100 100),Z7832,(R u28 Z1343 28)⟩,⟨Z2269,Z5476,Z2269,Z2269⟩,⟨Z3415,(R Z5824 u109 109),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z746 71),Z4603,(R Z7323 u95 95),(R u71 Z746 71)⟩,⟨(R u65 Z1689 65),Z5221,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2509 57),Z5579,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3689,Z6744,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4080,Z6865,(R u7 (R u1 Z101 1) 7)⟩,⟨Z982,Z4960,Z7571,Z982⟩,⟨Z1931,(R Z5359 u100 100),Z1931,Z1931⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z5678 u100 100),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z341 7),Z4286,Z7032,(R u7 Z341 7)⟩,⟨(R u7 Z1148 7),Z5063,Z7714,(R u7 Z1148 7)⟩,⟨(R (R (R Z2183 u105 105) u110 110) u122 122),Z5428,(R (R (R Z2183 u105 105) u110 110) u122 122),(R (R (R Z2183 u105 105) u110 110) u122 122)⟩,⟨(R u123 (R u121 Z3045 121) 123),(R Z5765 u109 109),(R u123 (R u121 Z3045 121) 123),(R u123 (R u121 Z3045 121) 123)⟩⟩,⟨⟨(R u28 (R u12 Z563 12) 28),Z4460,Z7223,(R u28 (R u12 Z563 12) 28)⟩,⟨(R u28 Z1403 28),Z5152,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z5493,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3500,Z5840,Z3500,Z3500⟩⟩,⟨⟨(R Z806 u76 76),Z4650,Z7380,(R Z806 u76 76)⟩,⟨Z1755,Z5261,Z1755,Z1755⟩,⟨Z2620,Z5601,Z2620,Z2620⟩,⟨Z3754,(R Z6770 u95 95),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3805,Z6798,(R u1 Z14 1)⟩,⟨Z888,Z4704,Z7443,Z888⟩,⟨(R Z1813 u100 100),Z5292,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2668,(R Z5626 u109 109),Z2668,Z2668⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4144 u100 100),Z6886,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1020 u92 92),Z4989,Z7613,(R Z1020 u92 92)⟩,⟨(R u7 Z1996 7),Z5381,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2830,(R Z5701 u100 100),Z2830,Z2830⟩⟩,⟨⟨(R u65 Z424 65),Z4328,Z7091,(R u65 Z424 65)⟩,⟨Z1213,Z5091,(R Z7785 u95 95),Z1213⟩,⟨Z2224,(R Z5448 u100 100),Z2224,Z2224⟩,⟨(R (R (R Z3234 u59 59) u61 61) u64 64),Z5786,(R (R (R Z3234 u59 59) u61 61) u64 64),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨Z654,(R Z4502 u100 100),(R Z7263 u95 95),Z654⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),Z5184,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,⟨Z2426,Z5517,Z2426,Z2426⟩,⟨Z3564,Z5864,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3839,(R Z6820 u95 95),(R u65 Z31 65)⟩,⟨Z917,Z4919,Z7473,Z917⟩,⟨Z1830,Z5320,Z1830,Z1830⟩,⟨Z2684,Z5646,Z2684,Z2684⟩⟩,⟨⟨Z298,Z4184,Z6912,Z298⟩,⟨Z1072,Z5014,(R Z7634 u95 95),Z1072⟩,⟨Z2038,Z5397,Z2038,Z2038⟩,⟨Z2872,Z5723,Z2872,Z2872⟩⟩,⟨⟨(R Z488 u76 76),Z4358,Z7175,(R Z488 u76 76)⟩,⟨(R u57 Z1239 57),(R Z5119 u109 109),Z7813,(R u57 Z1239 57)⟩,⟨(R u12 Z2251 12),Z5464,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3357,Z5810,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z713 7),Z4564,Z7285,(R u7 Z713 7)⟩,⟨(R u28 Z1623 28),Z5208,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R u46 Z2469 46),Z5548,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3642,Z6729,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3884,(R Z6851 u95 95),(R u65 Z64 65)⟩,⟨Z969,Z4947,(R Z7513 u95 95),Z969⟩,⟨Z1897,Z5347,Z1897,Z1897⟩,⟨Z2710,(R (R Z5664 u100 100) u109 109),Z2710,Z2710⟩⟩,⟨⟨(R u71 Z329 71),Z4256,Z6987,(R u71 Z329 71)⟩,⟨(R u118 Z1115 118),Z5040,Z7675,(R u118 Z1115 118)⟩,⟨(R Z2077 u100 100),Z5413,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u118 Z2908 118),Z5750,(R u118 Z2908 118),(R u118 Z2908 118)⟩⟩,⟨⟨(R u28 (R u12 Z549 12) 28),Z4420,Z7200,(R u28 (R u12 Z549 12) 28)⟩,⟨Z1355,(R Z5136 u100 100),Z7841,Z1355⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z5481 u109 109),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3437,(R Z5828 u109 109),Z3437,Z3437⟩⟩,⟨⟨(R u12 Z771 12),Z4616,Z7330,(R u12 Z771 12)⟩,⟨Z1712,(R Z5235 u100 100),Z1712,Z1712⟩,⟨Z2576,(R Z5588 u100 100),Z2576,Z2576⟩,⟨Z3696,Z6751,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4100,Z6869,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u28 Z987 28),Z4964,Z7577,(R u28 Z987 28)⟩,⟨(R u118 Z1956 118),Z5364,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R (R Z2771 u113 113) u125 125),(R (R Z5682 u100 100) u109 109),(R (R Z2771 u113 113) u125 125),(R (R Z2771 u113 113) u125 125)⟩⟩,⟨⟨(R u71 Z361 71),Z4296,Z7040,(R u71 Z361 71)⟩,⟨(R u71 Z1165 71),Z5073,Z7725,(R u71 Z1165 71)⟩,⟨(R (R Z2188 u110 110) u122 122),Z5432,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u123 (R u121 Z3055 121) 123),Z5769,(R u123 (R u121 Z3055 121) 123),(R u123 (R u121 Z3055 121) 123)⟩⟩,⟨⟨(R u12 Z568 12),(R Z4470 u100 100),(R Z7229 u95 95),(R u12 Z568 12)⟩,⟨(R u28 Z1407 28),Z5158,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z5498,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3506,Z5844,Z3506,Z3506⟩⟩,⟨⟨(R Z810 u76 76),Z4666,Z7386,(R Z810 u76 76)⟩,⟨(R Z1761 u100 100),Z5270,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2634 u59 59),Z5608,(R Z2634 u59 59),(R Z2634 u59 59)⟩,⟨Z3775,Z6777,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3821,Z6804,(R u65 Z19 65)⟩,⟨Z901,Z4716,(R Z7457 u95 95),Z901⟩,⟨Z1817,Z5297,Z1817,Z1817⟩,⟨Z2672,(R Z5631 u109 109),Z2672,Z2672⟩⟩,⟨⟨Z247,Z4156,Z6890,Z247⟩,⟨Z1025,(R (R Z4994 u100 100) u109 109),Z7620,Z1025⟩,⟨(R u71 Z2012 71),Z5385,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2837,(R Z5705 u100 100),Z2837,Z2837⟩⟩,⟨⟨(R u12 Z452 12),Z4336,(R Z7139 u95 95),(R u12 Z452 12)⟩,⟨Z1221,Z5095,(R Z7791 u95 95),Z1221⟩,⟨(R u123 Z2234 123),(R Z5452 u100 100),(R u123 Z2234 123),(R u123 Z2234 123)⟩,⟨Z3317,(R Z5791 u109 109),Z3317,Z3317⟩⟩,⟨⟨(R u46 Z667 46),(R Z4510 u100 100),Z7267,(R u46 Z667 46)⟩,⟨Z1560,Z5190,Z1560,Z1560⟩,⟨Z2435,(R Z5527 u100 100),Z2435,Z2435⟩,⟨Z3583,Z5871,Z3583,Z3583⟩⟩⟩,⟨⟨⟨Z35,Z3859,Z6825,Z35⟩,⟨Z940,Z4926,Z7481,Z940⟩,⟨Z1834,Z5324,Z1834,Z1834⟩,⟨Z2688,Z5652,Z2688,Z2688⟩⟩,⟨⟨(R u7 Z309 7),Z4196,Z6926,(R u7 Z309 7)⟩,⟨Z1076,Z5019,(R Z7652 u95 95),Z1076⟩,⟨Z2047,Z5401,Z2047,Z2047⟩,⟨Z2876,(R Z5728 u109 109),Z2876,Z2876⟩⟩,⟨⟨Z493,Z4366,Z7184,Z493⟩,⟨Z1288,Z5124,Z7823,Z1288⟩,⟨(R u12 Z2255 12),Z5468,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3376,Z5816,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z720 7),Z4580,Z7290,(R u7 Z720 7)⟩,⟨(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),Z5213,(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128)⟩,⟨Z2487,Z5558,Z2487,Z2487⟩,⟨Z3649,Z6734,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3966,(R Z6855 u95 95),(R u65 Z68 65)⟩,⟨Z974,Z4951,(R Z7532 u95 95),Z974⟩,⟨(R Z1919 u109 109),Z5351,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R Z2716 u100 100),(R Z5669 u100 100),(R Z2716 u100 100),(R Z2716 u100 100)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4267 u100 100),(R Z7003 u95 95),(R u71 Z333 71)⟩,⟨(R u7 Z1132 7),Z5047,Z7683,(R u7 Z1132 7)⟩,⟨(R Z2082 u100 100),Z5417,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u118 Z2917 118),Z5757,(R u118 Z2917 118),(R u118 Z2917 118)⟩⟩,⟨⟨(R u28 (R u12 Z554 12) 28),Z4436,Z7209,(R u28 (R u12 Z554 12) 28)⟩,⟨(R u28 Z1395 28),Z5142,Z7846,(R u28 Z1395 28)⟩,⟨(R u46 Z2297 46),(R Z5485 u109 109),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3446,(R Z5832 u109 109),Z3446,Z3446⟩⟩,⟨⟨Z782,(R Z4628 u109 109),(R Z7344 u95 95),Z782⟩,⟨Z1724,(R Z5239 u109 109),Z1724,Z1724⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z5592 u100 100),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3713,Z6757,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z179,Z4112,Z6874,Z179⟩,⟨Z997,Z4969,(R Z7598 u95 95),Z997⟩,⟨(R u118 Z1966 118),Z5369,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u126 (R u118 Z2807 118) 126),(R (R Z5686 u100 100) u109 109),(R u126 (R u118 Z2807 118) 126),(R u126 (R u118 Z2807 118) 126)⟩⟩,⟨⟨(R u71 Z365 71),Z4308,Z7048,(R u71 Z365 71)⟩,⟨(R Z1177 u95 95),Z5079,(R Z7771 u95 95),(R Z1177 u95 95)⟩,⟨Z2198,Z5436,Z2198,Z2198⟩,⟨(R u123 (R u121 Z3059 121) 123),Z5773,(R u123 (R u121 Z3059 121) 123),(R u123 (R u121 Z3059 121) 123)⟩⟩,⟨⟨Z623,(R Z4480 u100 100),Z7237,Z623⟩,⟨(R u28 (R u12 Z1411 12) 28),(R Z5166 u109 109),(R u28 (R u12 Z1411 12) 28),(R u28 (R u12 Z1411 12) 28)⟩,⟨Z2401,Z5502,Z2401,Z2401⟩,⟨Z3522,Z5848,Z3522,Z3522⟩⟩,⟨⟨(R u1 Z823 1),Z4675,Z7398,(R u1 Z823 1)⟩,⟨Z1768,Z5275,Z1768,Z1768⟩,⟨(R u123 Z2644 123),Z5612,(R u123 Z2644 123),(R u123 Z2644 123)⟩,⟨Z3782,(R Z6784 u95 95),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3826,Z6810,(R u65 Z23 65)⟩,⟨Z908,Z4728,Z7461,Z908⟩,⟨Z1822,Z5312,Z1822,Z1822⟩,⟨Z2676,Z5638,Z2676,Z2676⟩⟩,⟨⟨Z268,Z4168,Z6895,Z268⟩,⟨Z1041,Z5002,Z7624,Z1041⟩,⟨(R u71 Z2019 71),Z5389,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2848,Z5710,Z2848,Z2848⟩⟩,⟨⟨Z472,Z4344,Z7150,Z472⟩,⟨Z1226,Z5100,(R Z7796 u95 95),Z1226⟩,⟨Z2243,(R Z5456 u109 109),Z2243,Z2243⟩,⟨Z3325,(R Z5795 u109 109),Z3325,Z3325⟩⟩,⟨⟨(R Z699 u94 94),Z4535,Z7274,(R Z699 u94 94)⟩,⟨Z1574,Z5195,Z1574,Z1574⟩,⟨(R Z2450 u109 109),(R Z5534 u109 109),(R Z2450 u109 109),(R Z2450 u109 109)⟩,⟨Z3610,Z6715,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3863,Z6832,(R u1 Z39 1)⟩,⟨Z947,Z4937,Z7488,Z947⟩,⟨Z1838,Z5331,Z1838,Z1838⟩,⟨Z2692,(R Z5656 u100 100),Z2692,Z2692⟩⟩,⟨⟨(R u71 Z320 71),(R Z4224 u109 109),Z6953,(R u71 Z320 71)⟩,⟨Z1088,(R Z5032 u109 109),(R Z7658 u95 95),Z1088⟩,⟨Z2054,Z5405,Z2054,Z2054⟩,⟨Z2885,Z5732,Z2885,Z2885⟩⟩,⟨⟨Z519,Z4380,Z7188,Z519⟩,⟨(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),(R Z5128 u100 100),Z7828,(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122)⟩,⟨Z2259,Z5472,Z2259,Z2259⟩,⟨Z3385,(R Z5820 u109 109),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z733 71),Z4594,Z7301,(R u71 Z733 71)⟩,⟨(R u1 Z1663 1),Z5217,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2503 u110 110) u128 128),Z5569,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3663,Z6740,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z88,Z4064,Z6859,Z88⟩,⟨(R u28 Z978 28),Z4955,Z7548,(R u28 Z978 28)⟩,⟨(R Z1923 u109 109),(R (R Z5355 u100 100) u109 109),(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨Z2735,(R Z5673 u100 100),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z337 7),Z4278,Z7022,(R u7 Z337 7)⟩,⟨(R u7 Z1141 7),Z5055,(R Z7699 u95 95),(R u7 Z1141 7)⟩,⟨(R u57 Z2099 57),Z5422,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2945 57),(R Z5761 u109 109),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u28 (R u12 Z558 12) 28),Z4448,(R Z7218 u95 95),(R u28 (R u12 Z558 12) 28)⟩,⟨(R u28 Z1399 28),Z5148,Z7850,(R u28 Z1399 28)⟩,⟨(R Z2321 u61 61),Z5489,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3489,(R Z5836 u109 109),Z3489,Z3489⟩⟩,⟨⟨Z799,(R Z4642 u109 109),(R Z7367 u95 95),Z799⟩,⟨Z1734,(R Z5248 u100 100),Z1734,Z1734⟩,⟨(R u118 Z2605 118),(R Z5596 u100 100),(R u118 Z2605 118),(R u118 Z2605 118)⟩,⟨Z3721,Z6761,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4126,Z6878,(R (R Z191 u76 76) u100 100)⟩,⟨Z1003,Z4978,(R Z7603 u95 95),Z1003⟩,⟨(R u7 Z1981 7),Z5373,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u118 Z2815 118) 126),(R Z5692 u100 100),(R u126 (R u118 Z2815 118) 126),(R u126 (R u118 Z2815 118) 126)⟩⟩,⟨⟨(R u71 Z369 71),Z4317,Z7056,(R u71 Z369 71)⟩,⟨Z1197,Z5083,(R Z7776 u95 95),Z1197⟩,⟨(R Z2210 u59 59),Z5440,(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨(R u28 Z3091 28),Z5778,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z631,(R Z4487 u100 100),Z7246,Z631⟩,⟨(R u28 Z1416 28),Z5172,(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨Z2408,Z5507,Z2408,Z2408⟩,⟨Z3530,Z5852,Z3530,Z3530⟩⟩,⟨⟨Z864,Z4688,Z7421,Z864⟩,⟨Z1787,Z5283,Z1787,Z1787⟩,⟨Z2649,Z5616,Z2649,Z2649⟩,⟨Z3787,Z6788,Z3787,Z3787⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3800,Z6793,(R u1 Z7 1)⟩,⟨Z882,Z4700,Z7438,Z882⟩,⟨Z1803,(R Z5289 u109 109),Z1803,Z1803⟩,⟨(R Z2662 u113 113),Z5623,(R Z2662 u113 113),(R Z2662 u113 113)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4140,Z6883,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1015,Z4984,Z7608,Z1015⟩,⟨(R u7 Z1992 7),Z5378,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2826,(R Z5698 u100 100),Z2826,Z2826⟩⟩,⟨⟨(R u1 Z398 1),(R Z4323 u100 100),Z7080,(R u1 Z398 1)⟩,⟨Z1205,Z5088,(R Z7782 u95 95),Z1205⟩,⟨(R u123 Z2221 123),(R Z5445 u100 100),(R u123 Z2221 123),(R u123 Z2221 123)⟩,⟨Z3231,Z5783,Z3231,Z3231⟩⟩,⟨⟨(R Z651 u109 109),(R Z4496 u100 100),(R Z7260 u95 95),(R Z651 u109 109)⟩,⟨(R (R (R (R Z1495 u89 89) u94 94) u95 95) u125 125),Z5180,(R (R (R (R Z1495 u89 89) u94 94) u95 95) u125 125),(R (R (R (R Z1495 u89 89) u94 94) u95 95) u125 125)⟩,⟨Z2418,Z5512,Z2418,Z2418⟩,⟨Z3548,Z5860,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3833,Z6815,(R u65 Z28 65)⟩,⟨Z914,Z4908,Z7469,Z914⟩,⟨Z1827,Z5317,Z1827,Z1827⟩,⟨Z2681,Z5643,Z2681,Z2681⟩⟩,⟨⟨Z295,Z4179,Z6900,Z295⟩,⟨Z1060,Z5010,Z7630,Z1060⟩,⟨Z2030,(R Z5394 u109 109),Z2030,Z2030⟩,⟨Z2862,Z5716,Z2862,Z2862⟩⟩,⟨⟨Z485,Z4352,Z7162,Z485⟩,⟨Z1232,Z5116,Z7806,Z1232⟩,⟨Z2248,Z5461,Z2248,Z2248⟩,⟨Z3351,Z5805,Z3351,Z3351⟩⟩,⟨⟨Z705,Z4548,Z7280,Z705⟩,⟨(R u28 Z1611 28),Z5201,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u46 Z2456 46),(R Z5543 u109 109),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3632,Z6724,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3881,(R Z6848 u95 95),(R u1 Z45 1)⟩,⟨Z966,Z4943,(R Z7503 u95 95),Z966⟩,⟨Z1879,(R Z5344 u109 109),Z1879,Z1879⟩,⟨Z2703,(R Z5661 u100 100),Z2703,Z2703⟩⟩,⟨⟨(R u71 Z326 71),Z4248,Z6980,(R u71 Z326 71)⟩,⟨(R u118 Z1106 118),Z5037,Z7672,(R u118 Z1106 118)⟩,⟨Z2071,Z5410,Z2071,Z2071⟩,⟨(R (R Z2902 u54 54) u64 64),Z5737,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R Z544 u76 76),Z4408,Z7197,(R Z544 u76 76)⟩,⟨(R u28 Z1346 28),(R Z5133 u100 100),Z7835,(R u28 Z1346 28)⟩,⟨Z2271,Z5478,Z2271,Z2271⟩,⟨Z3425,(R Z5825 u109 109),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z749 71),Z4608,Z7325,(R u71 Z749 71)⟩,⟨(R u65 Z1692 65),Z5222,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2512 57),Z5580,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3690,Z6746,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4082,Z6866,(R u71 (R u65 Z115 65) 71)⟩,⟨Z983,Z4961,Z7572,Z983⟩,⟨(R u46 Z1933 46),(R Z5360 u100 100),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u118 Z2748 118),(R Z5679 u100 100),(R u118 Z2748 118),(R u118 Z2748 118)⟩⟩,⟨⟨(R u7 Z342 7),Z4292,Z7036,(R u7 Z342 7)⟩,⟨(R u7 Z1149 7),Z5066,Z7716,(R u7 Z1149 7)⟩,⟨(R (R (R Z2185 u105 105) u110 110) u122 122),Z5429,(R (R (R Z2185 u105 105) u110 110) u122 122),(R (R (R Z2185 u105 105) u110 110) u122 122)⟩,⟨(R u123 (R u121 Z3046 121) 123),(R Z5766 u109 109),(R u123 (R u121 Z3046 121) 123),(R u123 (R u121 Z3046 121) 123)⟩⟩,⟨⟨(R u12 Z564 12),Z4462,Z7224,(R u12 Z564 12)⟩,⟨(R u28 (R u12 Z1404 12) 28),Z5153,(R u28 (R u12 Z1404 12) 28),(R u28 (R u12 Z1404 12) 28)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z5494,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3501,Z5841,Z3501,Z3501⟩⟩,⟨⟨(R Z807 u76 76),Z4654,Z7383,(R Z807 u76 76)⟩,⟨Z1756,Z5266,Z1756,Z1756⟩,⟨Z2623,Z5604,Z2623,Z2623⟩,⟨Z3756,Z6772,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3806,Z6799,(R u1 Z15 1)⟩,⟨Z892,Z4707,(R Z7453 u95 95),Z892⟩,⟨(R Z1814 u100 100),Z5293,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2669,(R Z5628 u109 109),Z2669,Z2669⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4146,Z6887,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1021 u92 92),Z4990,Z7615,(R Z1021 u92 92)⟩,⟨(R u7 Z1997 7),(R Z5382 u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2831,(R Z5702 u100 100),Z2831,Z2831⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4330,Z7101,(R (R Z436 u89 89) u105 105)⟩,⟨Z1215,Z5092,(R Z7786 u95 95),Z1215⟩,⟨(R u123 Z2225 123),(R Z5449 u100 100),(R u123 Z2225 123),(R u123 Z2225 123)⟩,⟨(R (R Z3235 u61 61) u64 64),Z5787,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z657,(R Z4504 u100 100),(R Z7264 u95 95),Z657⟩,⟨Z1554,Z5185,Z1554,Z1554⟩,⟨Z2432,Z5519,Z2432,Z2432⟩,⟨Z3566,Z5866,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3840,Z6822,(R u65 Z32 65)⟩,⟨Z926,Z4921,Z7474,Z926⟩,⟨Z1831,Z5321,Z1831,Z1831⟩,⟨Z2685,Z5648,Z2685,Z2685⟩⟩,⟨⟨(R u7 Z304 7),Z4188,Z6913,(R u7 Z304 7)⟩,⟨Z1073,Z5015,Z7637,Z1073⟩,⟨Z2041,Z5398,Z2041,Z2041⟩,⟨Z2873,(R Z5725 u109 109),Z2873,Z2873⟩⟩,⟨⟨(R Z489 u76 76),Z4360,Z7176,(R Z489 u76 76)⟩,⟨(R u57 Z1242 57),Z5120,Z7817,(R u57 Z1242 57)⟩,⟨(R u12 Z2252 12),(R Z5465 u109 109),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3359,Z5812,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z714 7),Z4568,Z7287,(R u7 Z714 7)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5209,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2472,Z5549,Z2472,Z2472⟩,⟨Z3644,Z6731,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3885,(R Z6852 u95 95),(R u65 Z65 65)⟩,⟨Z970,Z4948,Z7518,Z970⟩,⟨Z1898,Z5348,Z1898,Z1898⟩,⟨(R Z2713 u100 100),(R Z5665 u100 100),(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨(R u71 Z330 71),Z4260,Z6990,(R u71 Z330 71)⟩,⟨(R u118 Z1118 118),Z5041,Z7676,(R u118 Z1118 118)⟩,⟨(R Z2078 u100 100),Z5414,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z2910,(R Z5753 u109 109),Z2910,Z2910⟩⟩,⟨⟨(R u12 Z551 12),(R Z4422 u100 100),Z7201,(R u12 Z551 12)⟩,⟨Z1358,(R Z5137 u100 100),Z7842,Z1358⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z5482 u109 109),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3441,(R Z5829 u109 109),Z3441,Z3441⟩⟩,⟨⟨Z773,Z4618,(R Z7334 u95 95),Z773⟩,⟨Z1715,Z5236,Z1715,Z1715⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z5589 u100 100),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3707,Z6753,Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z141,Z4103,Z6870,Z141⟩,⟨(R u28 Z988 28),Z4965,Z7582,(R u28 Z988 28)⟩,⟨(R u118 Z1960 118),(R Z5365 u109 109),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u126 (R u118 Z2800 118) 126),(R (R Z5683 u100 100) u109 109),(R u126 (R u118 Z2800 118) 126),(R u126 (R u118 Z2800 118) 126)⟩⟩,⟨⟨(R u71 Z362 71),Z4300,(R Z7044 u95 95),(R u71 Z362 71)⟩,⟨(R u71 Z1167 71),Z5075,Z7732,(R u71 Z1167 71)⟩,⟨Z2189,Z5433,Z2189,Z2189⟩,⟨(R u123 (R u121 Z3056 121) 123),Z5770,(R u123 (R u121 Z3056 121) 123),(R u123 (R u121 Z3056 121) 123)⟩⟩,⟨⟨Z609,(R Z4472 u100 100),Z7232,Z609⟩,⟨(R u28 (R u12 Z1408 12) 28),Z5160,(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z5499,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3517,Z5845,Z3517,Z3517⟩⟩,⟨⟨Z811,Z4668,Z7392,Z811⟩,⟨(R Z1762 u100 100),Z5271,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2635 u59 59),(R Z5609 u109 109),(R Z2635 u59 59),(R Z2635 u59 59)⟩,⟨Z3776,Z6779,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3822,Z6806,(R u65 Z20 65)⟩,⟨Z903,Z4720,(R Z7458 u95 95),Z903⟩,⟨Z1819,Z5304,Z1819,Z1819⟩,⟨Z2673,Z5634,Z2673,Z2673⟩⟩,⟨⟨Z263,(R Z4160 u109 109),(R Z6892 u95 95),Z263⟩,⟨Z1028,(R Z4995 u100 100),Z7621,Z1028⟩,⟨(R u71 Z2013 71),Z5386,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2839,(R Z5706 u100 100),Z2839,Z2839⟩⟩,⟨⟨(R u12 Z453 12),(R Z4338 u109 109),Z7145,(R u12 Z453 12)⟩,⟨Z1222,Z5096,(R Z7792 u95 95),Z1222⟩,⟨(R u123 Z2235 123),(R Z5453 u100 100),(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨Z3318,(R Z5792 u109 109),Z3318,Z3318⟩⟩,⟨⟨Z679,Z4514,Z7268,Z679⟩,⟨Z1565,Z5191,Z1565,Z1565⟩,⟨Z2437,(R Z5529 u100 100),Z2437,Z2437⟩,⟨Z3591,Z5872,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3860,Z6827,(R u1 Z36 1)⟩,⟨Z941,(R Z4929 u109 109),Z7482,Z941⟩,⟨Z1835,Z5325,Z1835,Z1835⟩,⟨Z2689,(R Z5653 u100 100),Z2689,Z2689⟩⟩,⟨⟨(R u7 Z317 7),Z4201,Z6934,(R u7 Z317 7)⟩,⟨Z1077,Z5020,(R Z7653 u95 95),Z1077⟩,⟨Z2049,Z5402,Z2049,Z2049⟩,⟨Z2877,(R Z5729 u109 109),Z2877,Z2877⟩⟩,⟨⟨(R u12 Z497 12),Z4368,Z7185,(R u12 Z497 12)⟩,⟨(R u28 Z1302 28),Z5125,Z7824,(R u28 Z1302 28)⟩,⟨Z2256,Z5469,Z2256,Z2256⟩,⟨Z3378,(R Z5817 u109 109),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z722 7),Z4582,Z7291,(R u7 Z722 7)⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),(R Z5214 u109 109),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨Z2489,(R Z5559 u109 109),Z2489,Z2489⟩,⟨Z3651,Z6735,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4052,Z6856,(R u65 Z69 65)⟩,⟨(R u28 Z975 28),Z4952,(R Z7533 u95 95),(R u28 Z975 28)⟩,⟨Z1920,(R Z5352 u100 100),Z1920,Z1920⟩,⟨(R Z2717 u100 100),(R Z5670 u100 100),(R Z2717 u100 100),(R Z2717 u100 100)⟩⟩,⟨⟨Z334,(R Z4268 u100 100),(R Z7007 u95 95),Z334⟩,⟨(R u7 Z1135 7),Z5051,Z7687,(R u7 Z1135 7)⟩,⟨(R u57 Z2086 57),Z5418,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u118 Z2920 118),Z5758,(R u118 Z2920 118),(R u118 Z2920 118)⟩⟩,⟨⟨(R u12 Z555 12),(R Z4440 u109 109),Z7213,(R u12 Z555 12)⟩,⟨(R u28 Z1396 28),Z5144,Z7847,(R u28 Z1396 28)⟩,⟨(R u46 Z2299 46),(R Z5486 u109 109),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3447,(R Z5833 u109 109),Z3447,Z3447⟩⟩,⟨⟨Z788,(R Z4631 u109 109),Z7347,Z788⟩,⟨Z1726,Z5242,Z1726,Z1726⟩,⟨(R u118 Z2598 118),(R Z5593 u100 100),(R u118 Z2598 118),(R u118 Z2598 118)⟩,⟨Z3716,Z6758,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4116,Z6875,(R Z188 u76 76)⟩,⟨Z999,(R Z4971 u109 109),(R Z7599 u95 95),Z999⟩,⟨(R u118 Z1969 118),Z5370,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u126 (R u118 Z2809 118) 126),(R Z5688 u100 100),(R u126 (R u118 Z2809 118) 126),(R u126 (R u118 Z2809 118) 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4310,Z7049,(R u71 Z366 71)⟩,⟨Z1182,(R Z5080 u109 109),(R Z7772 u95 95),Z1182⟩,⟨Z2200,Z5437,Z2200,Z2200⟩,⟨(R u123 (R u121 Z3060 121) 123),Z5775,(R u123 (R u121 Z3060 121) 123),(R u123 (R u121 Z3060 121) 123)⟩⟩,⟨⟨Z625,(R (R Z4482 u100 100) u109 109),(R Z7239 u95 95),Z625⟩,⟨(R u28 Z1412 28),(R Z5167 u109 109),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2402,Z5504,Z2402,Z2402⟩,⟨Z3524,Z5849,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z840 65),Z4682,Z7405,(R u65 Z840 65)⟩,⟨Z1773,Z5276,Z1773,Z1773⟩,⟨Z2645,Z5613,Z2645,Z2645⟩,⟨Z3783,Z6785,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3827,Z6811,(R u65 Z24 65)⟩,⟨Z910,Z4730,Z7462,Z910⟩,⟨Z1823,Z5313,Z1823,Z1823⟩,⟨Z2677,Z5639,Z2677,Z2677⟩⟩,⟨⟨Z269,Z4172,Z6896,Z269⟩,⟨Z1044,(R Z5004 u109 109),Z7625,Z1044⟩,⟨(R u71 Z2021 71),(R Z5390 u109 109),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2850,Z5711,Z2850,Z2850⟩⟩,⟨⟨Z473,Z4346,Z7153,Z473⟩,⟨Z1228,Z5101,Z7798,Z1228⟩,⟨Z2244,Z5457,Z2244,Z2244⟩,⟨Z3326,Z5796,Z3326,Z3326⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4536,Z7275,(R (R Z701 u94 94) u110 110)⟩,⟨Z1577,(R Z5196 u100 100),Z1577,Z1577⟩,⟨(R Z2451 u109 109),Z5535,(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3611,Z6718,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3866,Z6833,(R u1 Z40 1)⟩,⟨Z948,Z4939,Z7490,Z948⟩,⟨Z1839,(R Z5340 u100 100),Z1839,Z1839⟩,⟨Z2694,(R Z5657 u100 100),Z2694,Z2694⟩⟩,⟨⟨(R u71 Z321 71),Z4235,Z6957,(R u71 Z321 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5033 u109 109),(R Z7659 u95 95),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2055,Z5406,Z2055,Z2055⟩,⟨Z2888,Z5733,Z2888,Z2888⟩⟩,⟨⟨Z535,(R Z4392 u109 109),Z7189,Z535⟩,⟨(R (R (R Z1339 u89 89) u94 94) u122 122),(R Z5129 u100 100),Z7829,(R (R (R Z1339 u89 89) u94 94) u122 122)⟩,⟨(R u12 Z2260 12),(R Z5473 u109 109),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3386,(R Z5821 u109 109),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z736 71),Z4596,Z7305,(R u71 Z736 71)⟩,⟨(R u1 Z1666 1),Z5218,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2504 u110 110) u128 128),Z5575,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3665,Z6741,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4068,Z6861,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u28 Z979 28),Z4956,Z7552,(R u28 Z979 28)⟩,⟨Z1924,(R Z5356 u100 100),Z1924,Z1924⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z5674 u100 100),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z338 7),Z4280,Z7023,(R u7 Z338 7)⟩,⟨(R u7 Z1143 7),Z5057,(R Z7701 u95 95),(R u7 Z1143 7)⟩,⟨Z2136,Z5425,Z2136,Z2136⟩,⟨(R u57 Z2946 57),(R Z5762 u109 109),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u28 (R u12 Z560 12) 28),Z4450,Z7219,(R u28 (R u12 Z560 12) 28)⟩,⟨(R u28 (R u12 Z1400 12) 28),(R Z5149 u109 109),Z7851,(R u28 (R u12 Z1400 12) 28)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5490,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3491,(R Z5837 u109 109),Z3491,Z3491⟩⟩,⟨⟨Z800,(R Z4644 u109 109),(R Z7369 u95 95),Z800⟩,⟨Z1735,(R Z5249 u100 100),Z1735,Z1735⟩,⟨(R (R Z2610 u113 113) u122 122),(R Z5597 u100 100),(R (R Z2610 u113 113) u122 122),(R (R Z2610 u113 113) u122 122)⟩,⟨Z3722,Z6762,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4128,Z6879,(R (R Z192 u76 76) u100 100)⟩,⟨Z1006,(R Z4979 u100 100),(R Z7604 u95 95),Z1006⟩,⟨(R u7 Z1984 7),(R Z5374 u109 109),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u118 Z2816 118) 126),(R Z5693 u100 100),(R u126 (R u118 Z2816 118) 126),(R u126 (R u118 Z2816 118) 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4318,Z7062,(R u71 Z370 71)⟩,⟨Z1198,Z5084,(R Z7777 u95 95),Z1198⟩,⟨(R Z2212 u59 59),Z5441,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R (R (R Z3092 u58 58) u59 59) u64 64),Z5779,(R (R (R Z3092 u58 58) u59 59) u64 64),(R (R (R Z3092 u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z646,(R Z4490 u100 100),Z7247,Z646⟩,⟨Z1447,Z5174,Z1447,Z1447⟩,⟨Z2409,Z5508,Z2409,Z2409⟩,⟨Z3534,Z5854,Z3534,Z3534⟩⟩,⟨⟨Z871,Z4695,Z7423,Z871⟩,⟨Z1788,(R Z5285 u109 109),Z1788,Z1788⟩,⟨(R u123 Z2656 123),(R Z5617 u109 109),(R u123 Z2656 123),(R u123 Z2656 123)⟩,⟨Z3789,Z6789,Z3789,Z3789⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3801,Z6795,(R u1 Z12 1)⟩,⟨Z885,Z4702,Z7439,Z885⟩,⟨Z1805,(R Z5290 u109 109),Z1805,Z1805⟩,⟨Z2666,Z5624,Z2666,Z2666⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4142 u100 100),Z6884,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1017 u92 92),Z4985,Z7609,(R Z1017 u92 92)⟩,⟨(R u7 Z1993 7),Z5379,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2827,(R Z5699 u100 100),Z2827,Z2827⟩⟩,⟨⟨(R u65 Z415 65),(R Z4324 u100 100),Z7087,(R u65 Z415 65)⟩,⟨Z1207,Z5089,(R Z7783 u95 95),Z1207⟩,⟨Z2222,(R (R Z5446 u100 100) u109 109),Z2222,Z2222⟩,⟨(R (R (R Z3232 u59 59) u61 61) u64 64),Z5784,(R (R (R Z3232 u59 59) u61 61) u64 64),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨Z652,(R Z4498 u100 100),(R Z7261 u95 95),Z652⟩,⟨(R (R (R (R Z1496 u89 89) u94 94) u95 95) u125 125),Z5181,(R (R (R (R Z1496 u89 89) u94 94) u95 95) u125 125),(R (R (R (R Z1496 u89 89) u94 94) u95 95) u125 125)⟩,⟨Z2423,Z5515,Z2423,Z2423⟩,⟨Z3550,Z5862,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3835,Z6816,(R u65 Z29 65)⟩,⟨Z915,(R Z4909 u100 100),Z7470,Z915⟩,⟨Z1828,Z5318,Z1828,Z1828⟩,⟨Z2682,Z5644,Z2682,Z2682⟩⟩,⟨⟨Z296,Z4180,Z6909,Z296⟩,⟨Z1064,Z5011,Z7631,Z1064⟩,⟨Z2033,(R Z5395 u109 109),Z2033,Z2033⟩,⟨Z2863,(R Z5717 u109 109),Z2863,Z2863⟩⟩,⟨⟨Z486,Z4354,Z7165,Z486⟩,⟨Z1233,Z5117,Z7808,Z1233⟩,⟨(R u12 Z2249 12),Z5462,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3352,Z5806,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z707 7),(R Z4560 u109 109),Z7283,(R u7 Z707 7)⟩,⟨(R u28 Z1612 28),Z5206,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2459,Z5544,Z2459,Z2459⟩,⟨Z3633,Z6725,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3882,(R Z6849 u95 95),(R u65 Z62 65)⟩,⟨Z967,(R Z4944 u109 109),Z7506,Z967⟩,⟨Z1893,Z5345,Z1893,Z1893⟩,⟨Z2705,(R Z5662 u100 100),Z2705,Z2705⟩⟩,⟨⟨(R u71 Z327 71),Z4252,(R Z6983 u95 95),(R u71 Z327 71)⟩,⟨(R u118 Z1109 118),Z5038,Z7673,(R u118 Z1109 118)⟩,⟨Z2072,Z5411,Z2072,Z2072⟩,⟨(R (R Z2904 u54 54) u64 64),Z5741,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z545,Z4412,Z7198,Z545⟩,⟨(R u28 Z1347 28),(R Z5134 u100 100),Z7838,(R u28 Z1347 28)⟩,⟨Z2280,Z5479,Z2280,Z2280⟩,⟨Z3427,(R Z5826 u109 109),Z3427,Z3427⟩⟩,⟨⟨Z758,Z4610,Z7326,Z758⟩,⟨(R u65 Z1698 65),(R Z5223 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2518 57),Z5586,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3691,Z6749,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4088,Z6867,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u28 Z984 28),Z4962,Z7575,(R u28 Z984 28)⟩,⟨Z1937,(R Z5361 u100 100),Z1937,Z1937⟩,⟨(R u118 Z2755 118),(R (R Z5680 u100 100) u109 109),(R u118 Z2755 118),(R u118 Z2755 118)⟩⟩,⟨⟨(R u7 Z343 7),Z4294,Z7037,(R u7 Z343 7)⟩,⟨(R u71 Z1158 71),Z5068,Z7720,(R u71 Z1158 71)⟩,⟨(R (R Z2186 u105 105) u122 122),Z5430,(R (R Z2186 u105 105) u122 122),(R (R Z2186 u105 105) u122 122)⟩,⟨(R u123 (R u121 Z3047 121) 123),(R Z5767 u109 109),(R u123 (R u121 Z3047 121) 123),(R u123 (R u121 Z3047 121) 123)⟩⟩,⟨⟨(R u28 (R u12 Z565 12) 28),Z4464,Z7225,(R u28 (R u12 Z565 12) 28)⟩,⟨(R u28 Z1405 28),Z5154,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5495,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3503,Z5842,Z3503,Z3503⟩⟩,⟨⟨Z808,Z4655,Z7384,Z808⟩,⟨(R Z1759 u100 100),Z5268,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2629,Z5606,Z2629,Z2629⟩,⟨Z3762,Z6773,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3809,Z6801,(R u1 Z17 1)⟩,⟨Z895,Z4708,(R Z7455 u95 95),Z895⟩,⟨(R Z1815 u100 100),Z5295,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2670,(R Z5629 u109 109),Z2670,Z2670⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4150,Z6888,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1022 u92 92),(R Z4991 u100 100),Z7618,(R Z1022 u92 92)⟩,⟨(R u71 Z2007 71),Z5383,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2833,(R Z5703 u100 100),Z2833,Z2833⟩⟩,⟨⟨Z440,Z4332,Z7112,Z440⟩,⟨Z1217,Z5093,(R Z7787 u95 95),Z1217⟩,⟨(R u123 Z2232 123),(R Z5450 u100 100),(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨(R u123 Z3254 123),Z5788,(R u123 Z3254 123),(R u123 Z3254 123)⟩⟩,⟨⟨(R u46 Z661 46),(R Z4506 u100 100),Z7265,(R u46 Z661 46)⟩,⟨Z1557,Z5187,Z1557,Z1557⟩,⟨Z2433,(R Z5521 u100 100),Z2433,Z2433⟩,⟨Z3568,Z5868,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3854,Z6823,(R u65 Z33 65)⟩,⟨Z928,Z4922,Z7475,Z928⟩,⟨Z1832,Z5322,Z1832,Z1832⟩,⟨Z2686,Z5649,Z2686,Z2686⟩⟩,⟨⟨(R u7 Z305 7),Z4192,Z6915,(R u7 Z305 7)⟩,⟨Z1074,Z5016,Z7641,Z1074⟩,⟨Z2042,Z5399,Z2042,Z2042⟩,⟨Z2874,(R Z5726 u109 109),Z2874,Z2874⟩⟩,⟨⟨(R Z490 u76 76),Z4362,(R Z7179 u95 95),(R Z490 u76 76)⟩,⟨(R u57 Z1244 57),Z5121,Z7821,(R u57 Z1244 57)⟩,⟨Z2253,Z5466,Z2253,Z2253⟩,⟨Z3373,Z5814,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z716 7),Z4571,Z7288,(R u7 Z716 7)⟩,⟨(R (R (R Z1653 u92 92) u94 94) u95 95),(R Z5210 u100 100),(R (R (R Z1653 u92 92) u94 94) u95 95),(R (R (R Z1653 u92 92) u94 94) u95 95)⟩,⟨(R Z2479 u64 64),Z5550,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3645,Z6732,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3886,(R Z6853 u95 95),(R u65 Z66 65)⟩,⟨Z971,Z4949,Z7520,Z971⟩,⟨Z1903,Z5349,Z1903,Z1903⟩,⟨Z2714,(R Z5666 u100 100),Z2714,Z2714⟩⟩,⟨⟨(R u71 Z331 71),Z4264,Z6991,(R u71 Z331 71)⟩,⟨(R Z1123 u94 94),Z5043,Z7677,(R Z1123 u94 94)⟩,⟨(R Z2079 u100 100),Z5415,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z2911,Z5754,Z2911,Z2911⟩⟩,⟨⟨(R u28 (R u12 Z552 12) 28),(R Z4423 u100 100),Z7202,(R u28 (R u12 Z552 12) 28)⟩,⟨(R u123 Z1387 123),Z5138,Z7843,(R u123 Z1387 123)⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z5483 u109 109),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3443,(R Z5830 u109 109),Z3443,Z3443⟩⟩,⟨⟨(R u12 Z775 12),Z4620,Z7337,(R u12 Z775 12)⟩,⟨Z1720,Z5237,Z1720,Z1720⟩,⟨(R (R Z2582 u54 54) u58 58),(R (R Z5590 u100 100) u109 109),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3708,(R Z6755 u95 95),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4104,Z6871,(R u12 Z161 12)⟩,⟨Z989,Z4966,Z7584,Z989⟩,⟨(R u118 Z1962 118),Z5366,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u126 (R u118 Z2803 118) 126),(R (R Z5684 u100 100) u109 109),(R u126 (R u118 Z2803 118) 126),(R u126 (R u118 Z2803 118) 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4304,Z7046,(R u71 Z363 71)⟩,⟨(R u71 Z1171 71),(R Z5076 u100 100),(R Z7769 u95 95),(R u71 Z1171 71)⟩,⟨Z2194,Z5434,Z2194,Z2194⟩,⟨(R u123 (R u121 Z3057 121) 123),Z5771,(R u123 (R u121 Z3057 121) 123),(R u123 (R u121 Z3057 121) 123)⟩⟩,⟨⟨Z620,(R Z4474 u100 100),Z7235,Z620⟩,⟨(R u28 Z1409 28),Z5163,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z5500,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3519,Z5846,Z3519,Z3519⟩⟩,⟨⟨(R u1 Z814 1),Z4670,Z7393,(R u1 Z814 1)⟩,⟨(R Z1764 u100 100),Z5273,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R Z2637 u59 59),Z5610,(R Z2637 u59 59),(R Z2637 u59 59)⟩,⟨Z3778,Z6780,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,Z6807,(R u65 Z21 65)⟩,⟨Z904,Z4722,(R Z7459 u95 95),Z904⟩,⟨Z1820,Z5308,Z1820,Z1820⟩,⟨Z2674,Z5635,Z2674,Z2674⟩⟩,⟨⟨Z265,Z4162,Z6893,Z265⟩,⟨Z1032,(R Z4998 u100 100),Z7622,Z1032⟩,⟨(R u71 Z2016 71),Z5387,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2842,(R Z5707 u100 100),Z2842,Z2842⟩⟩,⟨⟨(R u12 Z456 12),(R Z4340 u109 109),Z7147,(R u12 Z456 12)⟩,⟨Z1223,Z5097,(R Z7793 u95 95),Z1223⟩,⟨(R Z2237 u105 105),Z5454,(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨Z3319,(R Z5793 u109 109),Z3319,Z3319⟩⟩,⟨⟨Z683,Z4516,Z7270,Z683⟩,⟨Z1566,Z5192,Z1566,Z1566⟩,⟨(R Z2448 u109 109),(R Z5530 u100 100),(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3608,Z6713,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3861,Z6828,(R u1 Z37 1)⟩,⟨Z942,Z4934,Z7484,Z942⟩,⟨Z1836,Z5326,Z1836,Z1836⟩,⟨Z2690,(R Z5654 u100 100),Z2690,Z2690⟩⟩,⟨⟨(R u71 Z318 71),Z4204,Z6940,(R u71 Z318 71)⟩,⟨Z1079,(R Z5029 u109 109),(R Z7654 u95 95),Z1079⟩,⟨Z2052,Z5403,Z2052,Z2052⟩,⟨Z2878,(R Z5730 u109 109),Z2878,Z2878⟩⟩,⟨⟨(R u12 Z500 12),Z4372,Z7186,(R u12 Z500 12)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5126,Z7825,(R (R Z1313 u30 30) u58 58)⟩,⟨(R u12 Z2257 12),Z5470,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3382,(R Z5818 u109 109),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z723 7),(R Z4590 u109 109),Z7292,(R u7 Z723 7)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5215,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2498,(R Z5564 u109 109),Z2498,Z2498⟩,⟨Z3658,Z6737,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4058,Z6857,(R u65 Z70 65)⟩,⟨Z976,Z4953,(R Z7535 u95 95),Z976⟩,⟨(R Z1921 u109 109),(R Z5353 u100 100),(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨(R Z2718 u100 100),(R Z5671 u100 100),(R Z2718 u100 100),(R Z2718 u100 100)⟩⟩,⟨⟨(R u7 Z335 7),Z4272,Z7011,(R u7 Z335 7)⟩,⟨(R u7 Z1137 7),Z5053,(R Z7697 u95 95),(R u7 Z1137 7)⟩,⟨(R u57 Z2089 57),(R Z5419 u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2923,Z5759,Z2923,Z2923⟩⟩,⟨⟨(R u28 (R u12 Z556 12) 28),Z4441,Z7215,(R u28 (R u12 Z556 12) 28)⟩,⟨(R u28 (R u12 Z1397 12) 28),Z5145,Z7848,(R u28 (R u12 Z1397 12) 28)⟩,⟨(R u46 Z2304 46),(R Z5487 u109 109),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3449,(R Z5834 u109 109),Z3449,Z3449⟩⟩,⟨⟨Z794,(R Z4636 u109 109),(R Z7363 u95 95),Z794⟩,⟨Z1728,Z5245,Z1728,Z1728⟩,⟨(R u118 Z2599 118),(R Z5594 u100 100),(R u118 Z2599 118),(R u118 Z2599 118)⟩,⟨Z3718,Z6759,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4120,Z6876,(R (R Z189 u76 76) u100 100)⟩,⟨Z1000,Z4972,(R Z7601 u95 95),Z1000⟩,⟨(R Z1972 u110 110),Z5371,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u126 (R u118 Z2812 118) 126),(R Z5690 u100 100),(R u126 (R u118 Z2812 118) 126),(R u126 (R u118 Z2812 118) 126)⟩⟩,⟨⟨(R u71 Z367 71),Z4312,Z7051,(R u71 Z367 71)⟩,⟨Z1193,Z5081,(R Z7774 u95 95),Z1193⟩,⟨Z2204,Z5438,Z2204,Z2204⟩,⟨(R u123 Z3069 123),Z5776,(R u123 Z3069 123),(R u123 Z3069 123)⟩⟩,⟨⟨Z626,(R (R Z4484 u100 100) u109 109),Z7242,Z626⟩,⟨(R u28 (R u12 Z1413 12) 28),(R Z5168 u109 109),(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,⟨Z2404,Z5505,Z2404,Z2404⟩,⟨Z3527,Z5850,Z3527,Z3527⟩⟩,⟨⟨(R u65 Z843 65),Z4684,Z7417,(R u65 Z843 65)⟩,⟨Z1776,(R Z5277 u109 109),Z1776,Z1776⟩,⟨Z2646,Z5614,Z2646,Z2646⟩,⟨Z3784,Z6786,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3828,Z6812,(R u65 Z25 65)⟩,⟨Z911,Z4732,Z7466,Z911⟩,⟨Z1824,Z5314,Z1824,Z1824⟩,⟨Z2678,Z5640,Z2678,Z2678⟩⟩,⟨⟨Z270,Z4176,Z6897,Z270⟩,⟨Z1046,Z5005,Z7626,Z1046⟩,⟨(R u71 Z2022 71),(R Z5391 u109 109),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2851,Z5712,Z2851,Z2851⟩⟩,⟨⟨Z476,Z4348,Z7154,Z476⟩,⟨Z1229,Z5102,Z7799,Z1229⟩,⟨Z2245,Z5458,Z2245,Z2245⟩,⟨Z3328,Z5797,Z3328,Z3328⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4541,Z7276,(R (R Z702 u94 94) u110 110)⟩,⟨Z1578,Z5198,Z1578,Z1578⟩,⟨Z2452,Z5540,Z2452,Z2452⟩,⟨Z3613,Z6719,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3868,Z6835,(R u1 Z41 1)⟩,⟨Z950,(R Z4940 u100 100),Z7495,Z950⟩,⟨Z1842,Z5341,Z1842,Z1842⟩,⟨Z2697,(R Z5658 u100 100),Z2697,Z2697⟩⟩,⟨⟨(R u71 Z322 71),Z4236,Z6965,(R u71 Z322 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5034 u109 109),Z7661,(R (R Z1101 u30 30) u54 54)⟩,⟨Z2058,Z5407,Z2058,Z2058⟩,⟨Z2897,Z5734,Z2897,Z2897⟩⟩,⟨⟨(R Z540 u76 76),Z4396,(R Z7193 u95 95),(R Z540 u76 76)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R Z5130 u100 100) u109 109),Z7830,(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R u12 Z2261 12),Z5474,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3388,(R Z5822 u109 109),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z740 71),Z4598,Z7314,(R u71 Z740 71)⟩,⟨(R u1 Z1672 1),Z5219,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2505 u128 128),Z5576,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3666,Z6742,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4074 u100 100),Z6863,(R u7 (R u1 Z99 1) 7)⟩,⟨Z980,Z4957,Z7557,Z980⟩,⟨Z1925,(R Z5357 u100 100),Z1925,Z1925⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z5675 u100 100),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4282 u109 109),Z7029,(R u7 Z339 7)⟩,⟨(R u7 Z1145 7),Z5058,(R Z7703 u95 95),(R u7 Z1145 7)⟩,⟨(R Z2160 u58 58),Z5426,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u57 Z2947 57),(R Z5763 u109 109),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u12 Z561 12),Z4452,Z7220,(R u12 Z561 12)⟩,⟨(R u28 Z1401 28),Z5150,Z7852,(R u28 Z1401 28)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z5491,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3495,Z5838,Z3495,Z3495⟩⟩,⟨⟨Z804,(R Z4646 u109 109),Z7371,Z804⟩,⟨Z1743,(R Z5256 u100 100),Z1743,Z1743⟩,⟨Z2613,Z5598,Z2613,Z2613⟩,⟨Z3735,Z6763,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4130,Z6880,(R (R Z193 u76 76) u100 100)⟩,⟨Z1008,Z4980,Z7605,Z1008⟩,⟨(R u7 Z1986 7),Z5375,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u118 Z2818 118) 126),(R Z5694 u100 100),(R u126 (R u118 Z2818 118) 126),(R u126 (R u118 Z2818 118) 126)⟩⟩,⟨⟨Z387,Z4319,Z7070,Z387⟩,⟨Z1200,Z5085,(R Z7778 u95 95),Z1200⟩,⟨(R Z2213 u59 59),Z5442,(R Z2213 u59 59),(R Z2213 u59 59)⟩,⟨(R u123 Z3105 123),Z5780,(R u123 Z3105 123),(R u123 Z3105 123)⟩⟩,⟨⟨(R Z647 u109 109),(R Z4492 u100 100),(R Z7257 u95 95),(R Z647 u109 109)⟩,⟨Z1461,Z5175,Z1461,Z1461⟩,⟨Z2412,(R Z5509 u100 100),Z2412,Z2412⟩,⟨Z3545,Z5855,Z3545,Z3545⟩⟩,⟨⟨Z875,Z4696,Z7428,Z875⟩,⟨Z1789,(R Z5286 u109 109),Z1789,Z1789⟩,⟨(R u123 Z2657 123),Z5618,(R u123 Z2657 123),(R u123 Z2657 123)⟩,⟨Z3793,Z6790,Z3793,Z3793⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34303 ok34303)
