import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s43845 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309887) (lf 7969849211738563002400) (lf 90117)) (node (lf 106113677893777) (lf 116557293158484) (lf 106113677893777) (lf 106113677893777)) (node (lf 9371810785588751548590) (lf 7896071253637961613364) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 12986944728738332016672) (lf 1035951067114553440) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 756683911430455428) (lf 3441009) (lf 8560199068592405823526) (lf 756683911430455428)) (node (lf 22542605918217) (lf 8264961085922410414108) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933166964745) (lf 963870381587365942) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129454243881) (lf 8191093033839028895752) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 11879587985) (lf 963862688294420520) (lf 8781695123058330501190) (lf 11879587985)) (node (lf 11879702695) (lf 7896017203845363302440) (lf 11879702695) (lf 11879702695)) (node (lf 123159329751184) (lf 1008911876090298432) (lf 123159329751184) (lf 123159329751184)) (node (lf 1859763) (lf 6493920523659648335884) (lf 1859763) (lf 1859763))) (node (node (lf 87970997764232) (lf 1144014369970962486) (lf 87970997764232) (lf 87970997764232)) (node (lf 135801968320663) (lf 9371954888128416448552) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526426865737) (lf 126450951569480) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211535) (lf 7305604289999667413014) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1138823) (lf 3162443) (lf 7969741127546529169444) (lf 1138823)) (node (lf 12013838499) (lf 1117015861950873696) (lf 12013838499) (lf 12013838499)) (node (lf 12953452704) (lf 963869282075770932) (lf 12953452704) (lf 12953452704)) (node (lf 15504007363) (lf 5534653800828964536328) (lf 15504007363) (lf 15504007363))) (node (node (lf 79174300680324) (lf 3219847) (lf 8191246174918057443370) (lf 79174300680324)) (node (lf 57727649128457) (lf 864776897878818844) (lf 57727649128457) (lf 57727649128457)) (node (lf 99740291179273090748661770) (lf 954863184077553718) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16712016041) (lf 7453250292487068925960) (lf 16712016041) (lf 16712016041))) (node (node (lf 14161240211) (lf 98965375057964) (lf 14161240211) (lf 14161240211)) (node (lf 62125695672337) (lf 819747498674798632) (lf 62125695672337) (lf 62125695672337)) (node (lf 5704818709) (lf 954868681233039424) (lf 5704818709) (lf 5704818709)) (node (lf 16712130775) (lf 6125039685380314759180) (lf 16712130775) (lf 16712130775))) (node (node (lf 2214830107) (lf 954868683447631936) (lf 2214830107) (lf 2214830107)) (node (lf 8120705065) (lf 1116991671687872556) (lf 8120705065) (lf 8120705065)) (node (lf 14967005339) (lf 1035945568885194828) (lf 14967005339) (lf 14967005339)) (node (lf 3293467) (lf 8781397859094644441110) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1409392645) (lf 3277145) (lf 7969930278730879074340) (lf 1409392645)) (node (lf 12148056227) (lf 1144050654123114616) (lf 12148056227) (lf 12148056227)) (node (lf 1613893) (lf 963869283820683316) (lf 1613893) (lf 1613893)) (node (lf 61029942616103) (lf 6051207670890045292552) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1302673) (lf 810733703893778460) (lf 8781541988576371720240) (lf 1302673)) (node (lf 1044931881915941000) (lf 8265096193911231774748) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 5302214727) (lf 1116992771199942710) (lf 5302214727) (lf 5302214727)) (node (lf 69826438324303) (lf 8560145008904202862600) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 99516339626117) (lf 864790093561856052) (lf 99516339626117) (lf 99516339626117)) (node (lf 3959873587) (lf 9150449844055423057960) (lf 3959873587) (lf 3959873587)) (node (lf 52232641372183) (lf 9150620994035402981440) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712007896) (lf 7969759128750899150860) (lf 16712007896) (lf 16712007896))) (node (node (lf 2080595991) (lf 116557561364552) (lf 2080595991) (lf 2080595991)) (node (lf 104466155454618) (lf 136347495497772) (lf 104466155454618) (lf 104466155454618)) (node (lf 53332690001951) (lf 139646433361996) (lf 53332690001951) (lf 53332690001951)) (node (lf 3162411) (lf 7969885235038023893014) (lf 3162411) (lf 3162411)))) (node (node (node (lf 73735) (lf 3228009) (lf 8781442903887011250214) (lf 73735)) (node (lf 96218610196643) (lf 810733699665920028) (lf 96218610196643) (lf 96218610196643)) (node (lf 127007486173379) (lf 7822257256844736544822) (lf 127007486173379) (lf 127007486173379)) (node (lf 131407143526599) (lf 7969687068957837836296) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 3288473613) (lf 85771235967004) (lf 8560181070686570725444) (lf 3288473613)) (node (lf 1351106279510458404) (lf 1116978477548830748) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1712209) (lf 102261695545402) (lf 1712209) (lf 1712209)) (node (lf 62129856913489) (lf 8560199052099731406856) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14429708439) (lf 1144013270459334708) (lf 14429708439) (lf 14429708439)) (node (lf 99517749035156) (lf 1144006672785178664) (lf 99517749035156) (lf 99517749035156)) (node (lf 135804116066455) (lf 1008922871206674504) (lf 135804116066455) (lf 135804116066455)) (node (lf 3187075) (lf 7010456383720266088468) (lf 3187075) (lf 3187075))) (node (node (lf 1318945) (lf 126452897726540) (lf 1318945) (lf 1318945)) (node (lf 96114251522628260181950494) (lf 819754093328646196) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 140202833862815) (lf 9371981933915436531796) (lf 140202833862815) (lf 140202833862815)) (node (lf 3391797) (lf 7674593216869081333786) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 155659) (lf 3547567) (lf 7969885240535582031904) (lf 155659)) (node (lf 15100813457) (lf 1144030862645379156) (lf 15100813457) (lf 15100813457)) (node (lf 9371806279240076607646) (lf 864790092018352180) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 123709622460577) (lf 1117015860944126048) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 614411) (lf 3359091) (lf 8191327237512327004198) (lf 614411)) (node (lf 57727649128487) (lf 9150404801462079504412) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535120437257) (lf 1116992771199664182) (lf 44535120437257) (lf 44535120437257)) (node (lf 66528037642313) (lf 6494001586253917896712) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1204243) (lf 1035920282332479528) (lf 8781650092559614853200) (lf 1204243)) (node (lf 12819226795) (lf 810740299420041256) (lf 12819226795) (lf 12819226795)) (node (lf 5839167571) (lf 1144019866924679232) (lf 5839167571) (lf 5839167571)) (node (lf 8523817079) (lf 7453151215494289850380) (lf 8523817079) (lf 8523817079))) (node (node (lf 118757994430600) (lf 954865384912748602) (lf 118757994430600) (lf 118757994430600)) (node (lf 1107986125593821334) (lf 9371981909726180720680) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123709622509781) (lf 7517061192) (lf 123709622509781) (lf 123709622509781)) (node (lf 3326223) (lf 7305631311597431685142) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1204363) (lf 3342667) (lf 7969759141945038684196) (lf 1204363)) (node (lf 15235080355) (lf 126452897808486) (lf 15235080355) (lf 15235080355)) (node (lf 5033746499) (lf 98963563315252) (lf 5033746499) (lf 5033746499)) (node (lf 15638225061) (lf 6124949611188743929864) (lf 15638225061) (lf 15638225061))) (node (node (lf 253969) (lf 3408255) (lf 8781587021274110623786) (lf 253969)) (node (lf 128104447402149) (lf 954848888547246108) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535388921925) (lf 963870383332311094) (lf 44535388921925) (lf 44535388921925)) (node (lf 1630363545429098570) (lf 7010555456314998652936) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 10182836931262867980292) (lf 116557292929068) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 91882494649641645491159056) (lf 8264979106917989695528) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 118761551708308) (lf 8265105220901695832128) (lf 118761551708308) (lf 118761551708308)) (node (lf 17114783927) (lf 7674566187574735667212) (lf 17114783927) (lf 17114783927))) (node (node (lf 86322065875085) (lf 1008911878707740736) (lf 86322065875085) (lf 86322065875085)) (node (lf 1405189058732671016) (lf 954863182198259756) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 14899888282) (lf 123152416637004) (lf 14899888282) (lf 14899888282)) (node (lf 3277089) (lf 7969786155846221561878) (lf 3277089) (lf 3277089)))) (node (node (node (lf 9463472261) (lf 3244383) (lf 8781695104366632828964) (lf 9463472261)) (node (lf 12148056197) (lf 7084306414808068325404) (lf 12148056197) (lf 12148056197)) (node (lf 14295801989) (lf 1008905279691817012) (lf 14295801989) (lf 14295801989)) (node (lf 108203214782563847118798918) (lf 7010438362724686807048) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1433739) (lf 864776899422322716) (lf 8560262124484747264048) (lf 1433739)) (node (lf 90067113590792198824411146) (lf 9150539909450900865052) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731143) (lf 864793388137316410) (lf 7449731143) (lf 7449731143)) (node (lf 110620845065368920025317422) (lf 7674728314962298044424) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7822230220957683957892) (lf 954862086109429812) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12148170899) (lf 963862685005971496) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748167) (lf 1116998268758130752) (lf 119311441748167) (lf 119311441748167)) (node (lf 1720444884563640382) (lf 7674728317161321299980) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 6375596055) (lf 123151745351691) (lf 6375596055) (lf 6375596055)) (node (lf 1564735) (lf 139646433067052) (lf 1564735) (lf 1564735)) (node (lf 12913153249393488019486) (lf 963886875604074580) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3309867) (lf 8191291199919214952470) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1122439) (lf 3391851) (lf 7969849215037097885734) (lf 1122439)) (node (lf 127005338443943) (lf 8264952078723155656732) (lf 127005338443943) (lf 127005338443943)) (node (lf 1035941177349128326) (lf 864791188845625398) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 135805726941351) (lf 7231844327605877866504) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 5435957257) (lf 1144000076319801372) (lf 8560226106682844512324) (lf 5435957257)) (node (lf 1433647) (lf 864783491727196200) (lf 1433647) (lf 1433647)) (node (lf 53331750395977) (lf 8265096210403906191418) (lf 53331750395977) (lf 53331750395977)) (node (lf 1657386792662138960) (lf 8781587002582412951560) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 118209782210711) (lf 100064618446902) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228309031) (lf 954855487496159272) (lf 4228309031) (lf 4228309031)) (node (lf 9076770979996205891734) (lf 1117009263874179144) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3350935) (lf 7010483405318030360596) (lf 3350935) (lf 3350935))) (node (node (lf 10625756950164884652048) (lf 9329049676) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 106115691372719) (lf 8486322028001467220020) (lf 106115691372719) (lf 106115691372719)) (node (lf 17114587343) (lf 1117009263874408532) (lf 17114587343) (lf 17114587343)) (node (lf 3178809) (lf 7969930273233320935450) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 548883) (lf 3162439) (lf 7969930276531855818784) (lf 548883)) (node (lf 1335331) (lf 1035945568885194763) (lf 1335331) (lf 1335331)) (node (lf 35738356162593) (lf 954862082686779444) (lf 35738356162593) (lf 35738356162593)) (node (lf 1013431976446263456) (lf 9372063005305799114848) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 1663115) (lf 3375481) (lf 8781695105466144456742) (lf 1663115)) (node (lf 3288670245) (lf 9371783744745506291740) (lf 3288670245) (lf 3288670245)) (node (lf 57730333810761) (lf 100062672289846) (lf 57730333810761) (lf 57730333810761)) (node (lf 13282196226605860044872) (lf 7453232278088559411208) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 10134659219) (lf 92366493253639) (lf 10134659219) (lf 10134659219)) (node (lf 16040583343) (lf 7084369471799921393704) (lf 16040583343) (lf 16040583343)) (node (lf 14295916691) (lf 1035933474257207360) (lf 14295916691) (lf 14295916691)) (node (lf 8523800679) (lf 8559955859918876213260) (lf 8523800679) (lf 8523800679))) (node (node (lf 10671595675) (lf 1035930175722176523) (lf 10671595675) (lf 10671595675)) (node (lf 3691421737) (lf 1116985074618597416) (lf 3691421737) (lf 3691421737)) (node (lf 15101272279) (lf 1144050653250650184) (lf 15101272279) (lf 15101272279)) (node (lf 3211543) (lf 7674584207470803320854) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597587) (lf 3260753) (lf 8560081973902582349860) (lf 1597587)) (node (lf 1351717) (lf 1117019160754192486) (lf 1351717) (lf 1351717)) (node (lf 14161584323) (lf 8265096207105371308084) (lf 14161584323) (lf 14161584323)) (node (lf 1908933) (lf 8559919828922833928200) (lf 1908933) (lf 1908933))) (node (node (lf 385035) (lf 3539327) (lf 8191210149419573297200) (lf 385035)) (node (lf 97318121808009) (lf 954848888547278876) (lf 97318121808009) (lf 97318121808009)) (node (lf 42336231399437) (lf 1008906379606097974) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856929895) (lf 7674638242969750470664) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 99516339626131) (lf 126450682658827) (lf 99516339626131) (lf 99516339626131)) (node (lf 105564995961000) (lf 864783492264230952) (lf 105564995961000) (lf 105564995961000)) (node (lf 1761367) (lf 9371909865326282195008) (lf 1761367) (lf 1761367)) (node (lf 9372063017957162926262) (lf 6272640659568023879692) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 87971467575436) (lf 1035933474257109003) (lf 87971467575436) (lf 87971467575436)) (node (lf 1414164371814629418) (lf 105558217064492) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 794709) (lf 126450951569484) (lf 794709) (lf 794709)) (node (lf 3260709) (lf 7305766419586253045782) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10000375941) (lf 3342687) (lf 7010555472807673069606) (lf 10000375941)) (node (lf 56628003282983) (lf 8264898035527627112476) (lf 56628003282983) (lf 56628003282983)) (node (lf 56630151028807) (lf 1035926877858742324) (lf 56630151028807) (lf 56630151028807)) (node (lf 128108608643271) (lf 8191029983444245594120) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1695879) (lf 954848892238331932) (lf 7969876249829001691198) (lf 1695879)) (node (lf 837765199679471754) (lf 8486511165991677591580) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14966989007) (lf 8486367067296275890234) (lf 14966989007) (lf 14966989007)) (node (lf 140203773452495) (lf 8781532959386884407304) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10256777031044682629126) (lf 1008905281906409524) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12550824099) (lf 92366493515816) (lf 12550824099) (lf 12550824099)) (node (lf 135804250415303) (lf 117653516157000) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204310388927) (lf 7674737324360576057356) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 12819112095) (lf 9329000520) (lf 12819112095) (lf 12819112095)) (node (lf 69823350956087) (lf 1144030862041055276) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101321431) (lf 8486511196778003169364) (lf 15101321431) (lf 15101321431)) (node (lf 3522861) (lf 8560262110191096102934) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1122313) (lf 3162479) (lf 7305793449980110340134) (lf 1122313)) (node (lf 6715398561535624495238) (lf 9150395794262824747036) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535120453701) (lf 8265006136212335362102) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870068535266394278) (lf 8560009900915381501960) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 82209907429036952849055752) (lf 810740301231980584) (lf 8191291226307494019142) (lf 82209907429036952849055752)) (node (lf 7449485359) (lf 1008898681950535720) (lf 7449485359) (lf 7449485359)) (node (lf 62127843385361) (lf 9150593969139103825978) (lf 62127843385361) (lf 62127843385361)) (node (lf 1657386792259289136) (lf 8560289124092278980616) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 14563860629) (lf 1008906381149601846) (lf 14563860629) (lf 14563860629)) (node (lf 34638307581975) (lf 8486466136592473571368) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348821) (lf 117655261069384) (lf 53332287348821) (lf 53332287348821)) (node (lf 3178761) (lf 8560036929110215540756) (lf 3178761) (lf 3178761))) (node (node (lf 10805829789) (lf 963886877818667092) (lf 10805829789) (lf 10805829789)) (node (lf 140200686117023) (lf 9371765743541136310324) (lf 140200686117023) (lf 140200686117023)) (node (lf 1843297) (lf 1008923971792142422) (lf 1843297) (lf 1843297)) (node (lf 3359035) (lf 6272640670563140157472) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138821) (lf 3293511) (lf 6494001601647080685604) (lf 1138821)) (node (lf 3422904355) (lf 1144031962157006934) (lf 3422904355) (lf 3422904355)) (node (lf 106115624206496) (lf 98963563282484) (lf 106115624206496) (lf 106115624206496)) (node (lf 6913024035) (lf 136347495825514) (lf 6913024035) (lf 6913024035))) (node (node (lf 42334217805837) (lf 3473785) (lf 8781505956480817807402) (lf 42334217805837)) (node (lf 7046766629) (lf 7896071240443822080028) (lf 7046766629) (lf 7046766629)) (node (lf 99135754527527676485877828) (lf 7896161326730020814902) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 13282196226605859799080) (lf 8560036922513145774088) (lf 13282196226605859799080) (lf 13282196226605859799080))) (node (node (lf 10403111059) (lf 1116985075625295912) (lf 10403111059) (lf 10403111059)) (node (lf 62125695688745) (lf 7896026211044618059816) (lf 62125695688745) (lf 62125695688745)) (node (lf 1728707) (lf 1144019866924712000) (lf 1728707) (lf 1728707)) (node (lf 7986798647) (lf 7305586270103599759372) (lf 7986798647) (lf 7986798647))) (node (node (lf 6862900449933387776138) (lf 1144016568994218042) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8120623145) (lf 864790088797028396) (lf 8120623145) (lf 8120623145)) (node (lf 16711885013) (lf 116555749425228) (lf 16711885013) (lf 16711885013)) (node (lf 3326231) (lf 7674593214670058078230) (lf 3326231) (lf 3326231)))) (node (node (node (lf 872488965) (lf 3359063) (lf 7305793448880598712356) (lf 872488965)) (node (lf 10773132748219717271556) (lf 136348770959466) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 15235342531) (lf 9150539922645040398388) (lf 15235342531) (lf 15235342531)) (node (lf 127558517031076) (lf 7305577260705321746440) (lf 127558517031076) (lf 127558517031076))) (node (node (lf 647215) (lf 123154362793995) (lf 7969876242132420296752) (lf 647215)) (node (lf 792726454291169416) (lf 85769423781916) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 5436465227) (lf 1035927977370370102) (lf 5436465227) (lf 5436465227)) (node (lf 69826572574799) (lf 7231979435594699227144) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14295474325) (lf 136348770959404) (lf 14295474325) (lf 14295474325)) (node (lf 105564995911824) (lf 8265006128515753967656) (lf 105564995911824) (lf 105564995911824)) (node (lf 48934106488855) (lf 9150593972437638709312) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905775456473) (lf 7969741114352389636108) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 2214846491) (lf 1116998269764829248) (lf 2214846491) (lf 2214846491)) (node (lf 105015911276715) (lf 1116998268757737516) (lf 105015911276715) (lf 105015911276715)) (node (lf 696349) (lf 7517061196) (lf 696349) (lf 696349)) (node (lf 3227943) (lf 8560145016600784257046) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221666949) (lf 3408231) (lf 7674638259462424887334) (lf 13221666949)) (node (lf 88859811084653856798556166) (lf 9371702679952213475356) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217785703672605851654) (lf 1144013269855240244) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407277777063) (lf 6051225685288554807304) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7600842271574581133446) (lf 1008892084880637963) (lf 7969930293024530235454) (lf 7600842271574581133446)) (node (lf 26941055131685) (lf 9371954881531346681884) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714443) (lf 1144016568389795898) (lf 16040714443) (lf 16040714443)) (node (lf 131407076245678) (lf 8191246156226359771144) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 10671546515) (lf 98965107064884) (lf 10671546515) (lf 10671546515)) (node (lf 1387137825643986964) (lf 1008898681950797864) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 118211661586583) (lf 7516815432) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204243271870) (lf 8560262104693537964044) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 14966579355) (lf 139647037456456) (lf 14966579355) (lf 14966579355)) (node (lf 96111964126363120197550110) (lf 1144037459110920236) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123710025162959) (lf 9371954912317672259668) (lf 123710025162959) (lf 123710025162959)) (node (lf 3260721) (lf 6272613645666841002010) (lf 3260721) (lf 3260721)))) (node (node (node (lf 9740205152082650513412) (lf 3309935) (lf 7969885243834116915238) (lf 9740205152082650513412)) (node (lf 8486322024707295297670) (lf 819740898920677404) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852103) (lf 9150449851752004452406) (lf 48933703852103) (lf 48933703852103)) (node (lf 9076870067985174806694) (lf 7231862342004387381256) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14026940557) (lf 864783496760524840) (lf 8560262136579375169606) (lf 14026940557)) (node (lf 4228243495) (lf 7084360464600666636328) (lf 4228243495) (lf 4228243495)) (node (lf 101553901350691461298454544) (lf 9372062984415078187066) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2023651) (lf 5903624713299868942348) (lf 2023651) (lf 2023651))) (node (node (lf 10805747849) (lf 100064618741814) (lf 10805747849) (lf 10805747849)) (node (lf 100617327796375) (lf 8486511172588747358248) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769431) (lf 123152416637000) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293449) (lf 7674755343157132083220) (lf 3293449) (lf 3293449))) (node (node (lf 15100813471) (lf 1008922874092453972) (lf 15100813471) (lf 15100813471)) (node (lf 140200551866543) (lf 9150422829054728552500) (lf 140200551866543) (lf 140200551866543)) (node (lf 53332689952801) (lf 9371981935014948159574) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522875) (lf 8560036935707285307424) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 155653) (lf 3326271) (lf 7305793446681575456800) (lf 155653)) (node (lf 123705863938193) (lf 116557561593940) (lf 123705863938193) (lf 123705863938193)) (node (lf 9371810785588751548574) (lf 8265006135112823734324) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 123710025179345) (lf 9150621011627589025888) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 106507) (lf 3457393) (lf 7969930279830390702118) (lf 106507)) (node (lf 57727112241189) (lf 8486322014807327686684) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259986953) (lf 1008906378532159542) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500755017) (lf 8560027915313891016712) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 14027071633) (lf 963862688562855976) (lf 8191327260602071187536) (lf 14027071633)) (node (lf 12819243183) (lf 8264952085320225423400) (lf 12819243183) (lf 12819243183)) (node (lf 123159329751184) (lf 1035933474257174592) (lf 123159329751184) (lf 123159329751184)) (node (lf 1728691) (lf 7010429357724455305228) (lf 1728691) (lf 1728691))) (node (node (lf 118757994446996) (lf 864793392096739386) (lf 118757994446996) (lf 118757994446996)) (node (lf 855784546461073558) (lf 1035920280386322472) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 66526963769417) (lf 126451354222664) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244303) (lf 6051252714582900473878) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1204359) (lf 3195211) (lf 8191102056431446442020) (lf 1204359)) (node (lf 15235063971) (lf 1117015862219309152) (lf 15235063971) (lf 15235063971)) (node (lf 1597507) (lf 1008905279020564532) (lf 1597507) (lf 1597507)) (node (lf 15504007331) (lf 5682227753418909384712) (lf 15504007331) (lf 15504007331))) (node (node (lf 85771571798154) (lf 3416479) (lf 8560181056392919564330) (lf 85771571798154)) (node (lf 7046766601) (lf 9150449837458353291292) (lf 7046766601) (lf 7046766601)) (node (lf 12175328513094792527882) (lf 9150539923744552026166) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 136355080093864) (lf 7674611221371986198536) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 7748434236364146507923) (lf 100064886702124) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62126769446953) (lf 9150404808059149271080) (lf 62126769446953) (lf 62126769446953)) (node (lf 12544182333624451366932) (lf 954868681635692608) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16712130743) (lf 6272613637970259607564) (lf 16712130743) (lf 16712130743))) (node (node (lf 15944730714125) (lf 963875882433953856) (lf 15944730714125) (lf 15944730714125)) (node (lf 1405158271735988264) (lf 1144013269854748716) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 14966939803) (lf 117655261069388) (lf 14966939803) (lf 14966939803)) (node (lf 3178785) (lf 7010528442413815775254) (lf 3178785) (lf 3178785)))) (node (node (node (lf 2483134469) (lf 3342681) (lf 8560226089090658467876) (lf 2483134469)) (node (lf 99517145063557) (lf 6641584557038233780252) (lf 99517145063557) (lf 99517145063557)) (node (lf 46734412161093) (lf 9150548929844295155764) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731273252903) (lf 6124994647185017716744) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1433745) (lf 819740903148535836) (lf 7969930285327948841008) (lf 1433745)) (node (lf 1400875) (lf 8486457122796149047324) (lf 1400875) (lf 1400875)) (node (lf 6375989323) (lf 1116992771199991862) (lf 6375989323) (lf 6375989323)) (node (lf 69826438291535) (lf 8781505937789120135176) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 117108525670533) (lf 864790093830291508) (lf 117108525670533) (lf 117108525670533)) (node (lf 12282405043) (lf 9371810772940340330536) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215151174) (lf 9371981922920320254016) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2089087) (lf 7674638245168773726220) (lf 2089087) (lf 2089087))) (node (node (lf 4228112411) (lf 117656804573256) (lf 4228112411) (lf 4228112411)) (node (lf 104466155389082) (lf 116553870311468) (lf 104466155389082) (lf 104466155389082)) (node (lf 69825498701855) (lf 1144050653250650188) (lf 69825498701855) (lf 69825498701855)) (node (lf 3195179) (lf 8191246163922941165590) (lf 3195179) (lf 3195179)))) (node (node (node (lf 188423) (lf 3309929) (lf 7231979452087373643814) (lf 188423)) (node (lf 100616656707747) (lf 810733699934355484) (lf 100616656707747) (lf 100616656707747)) (node (lf 127008023044291) (lf 8264979114614571089974) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407143526567) (lf 8559982879317617229832) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 5435957261) (lf 85771236016156) (lf 8781541999571487998020) (lf 5435957261)) (node (lf 1351106279510458380) (lf 9372062967922403770396) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 53331750412361) (lf 1116994970222952506) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856913457) (lf 7969930263337716285448) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14429905047) (lf 864791193073483830) (lf 14429905047) (lf 14429905047)) (node (lf 12148048020) (lf 7896161319033439420456) (lf 12148048020) (lf 12148048020)) (node (lf 9076798002144061571270) (lf 1035944469373550664) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3195139) (lf 8781343814799604269076) (lf 3195139) (lf 3195139))) (node (node (lf 53328528777233) (lf 126450682920971) (lf 53328528777233) (lf 53328528777233)) (node (lf 106115691405495) (lf 7822239241346715402292) (lf 106115691405495) (lf 106115691405495)) (node (lf 14967038159) (lf 116555749605460) (lf 14967038159) (lf 14967038159)) (node (lf 3424565) (lf 7969741122048971030554) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 286731) (lf 3178821) (lf 8191246169420499304480) (lf 286731)) (node (lf 15101075617) (lf 1144030862913814612) (lf 15101075617) (lf 15101075617)) (node (lf 1581121) (lf 9150449850652492824628) (lf 1581121) (lf 1581121)) (node (lf 123709958062288) (lf 1144037459111002208) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 1155211) (lf 3391859) (lf 8560262118987189125158) (lf 1155211)) (node (lf 2751782921) (lf 9371765730346996776988) (lf 2751782921) (lf 2751782921)) (node (lf 57730333745221) (lf 1144014369366540342) (lf 57730333745221) (lf 57730333745221)) (node (lf 66528037642281) (lf 7010510420318724866056) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1543675923) (lf 1035920280117379083) (lf 8781650096957661364312) (lf 1543675923)) (node (lf 16040452267) (lf 9150395800859894513704) (lf 16040452267) (lf 16040452267)) (node (lf 14430150867) (lf 954868679756578880) (lf 14430150867) (lf 14430150867)) (node (lf 8121147495) (lf 7674512144379207122956) (lf 8121147495) (lf 8121147495))) (node (node (lf 1269787) (lf 1008908580172857402) (lf 1269787) (lf 1269787)) (node (lf 1107989974220062870) (lf 92366493794344) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 136903762043093) (lf 139646433312840) (lf 136903762043093) (lf 136903762043093)) (node (lf 3522833) (lf 6125057705276382412822) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1335435) (lf 3178833) (lf 7305703376888051138596) (lf 1335435)) (node (lf 12013887651) (lf 126451354222603) (lf 12013887651) (lf 12013887651)) (node (lf 5570650179) (lf 1116991671688069172) (lf 5570650179) (lf 5570650179)) (node (lf 1859781) (lf 7231754255613330292744) (lf 1859781) (lf 1859781))) (node (node (lf 385041) (lf 3441023) (lf 8560262121186212380714) (lf 385041)) (node (lf 97318121824393) (lf 1008892084880998428) (lf 97318121824393) (lf 97318121824393)) (node (lf 5436448843) (lf 9150548930943806783542) (lf 5436448843) (lf 5436448843)) (node (lf 1630363545429098538) (lf 7231916385199915925512) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 10537312403) (lf 116557561364524) (lf 10537312403) (lf 10537312403)) (node (lf 106114751783081) (lf 837761897184313384) (lf 106114751783081) (lf 106114751783081)) (node (lf 972894631594852500) (lf 8486466149786613104704) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16577781975) (lf 6125057699778824273932) (lf 16577781975) (lf 16577781975))) (node (node (lf 88521223348365) (lf 1008911876090232843) (lf 88521223348365) (lf 88521223348365)) (node (lf 1531963) (lf 100063074762796) (lf 1531963) (lf 1531963)) (node (lf 14899822746) (lf 123152819290188) (lf 14899822746) (lf 14899822746)) (node (lf 3293473) (lf 8560081966206000955414) (lf 3293473) (lf 3293473)))) (node (node (node (lf 10000343173) (lf 3277151) (lf 6494019617145101828134) (lf 10000343173)) (node (lf 810740302977712260) (lf 756690504405811228) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 116561454579844) (lf 1008905280094470196) (lf 116561454579844) (lf 116561454579844)) (node (lf 108203214782563847118798886) (lf 7305586267904576503816) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1695883) (lf 85770967253020) (lf 8781623053369664536624) (lf 1695883)) (node (lf 90068884478223274941366282) (lf 9371900838335818137628) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449862223) (lf 7822284280641524072506) (lf 7449862223) (lf 7449862223)) (node (lf 110621361578709332567638062) (lf 7969876220142187741192) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1237015) (lf 954862086377865268) (lf 1237015) (lf 1237015)) (node (lf 12550856883) (lf 1008898681950765096) (lf 12550856883) (lf 12550856883)) (node (lf 119311441748119) (lf 1144019866925006912) (lf 119311441748119) (lf 119311441748119)) (node (lf 1720444884563509310) (lf 7969876222341210996748) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 6375858207) (lf 126452897726536) (lf 6375858207) (lf 6375858207)) (node (lf 35738356244535) (lf 963886874261880876) (lf 35738356244535) (lf 35738356244535)) (node (lf 12913288357932668928030) (lf 963886876006727764) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3375405) (lf 8560226081394077073430) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1237127) (lf 3441003) (lf 8191210143922015158310) (lf 1237127)) (node (lf 127005875314855) (lf 8486313007608072929308) (lf 127005875314855) (lf 127005875314855)) (node (lf 1035945575395639430) (lf 864791189114060854) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131407143297191) (lf 7305631303900850290696) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 3288604689) (lf 1144000076588236828) (lf 8560262135479863541828) (lf 3288604689)) (node (lf 3288719403) (lf 92363808931880) (lf 3288719403) (lf 3288719403)) (node (lf 62127843418185) (lf 9150539925943575281722) (lf 62127843418185) (lf 62127843418185)) (node (lf 1657386792662138928) (lf 8191327221019652587528) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 7896026205551422750854) (lf 954863185621057590) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4228309015) (lf 9150539916047970631720) (lf 4228309015) (lf 4228309015)) (node (lf 9076798002144061472918) (lf 1144030862041055304) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3449251) (lf 8781370836397368541204) (lf 3449251) (lf 3449251))) (node (node (lf 10625756967207516225564) (lf 136348502523980) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115691372703) (lf 819754095341912116) (lf 106115691372703) (lf 106115691372703)) (node (lf 140202699579599) (lf 1144030862041284692) (lf 140202699579599) (lf 140202699579599)) (node (lf 3227961) (lf 8191327230915257237530) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 548899) (lf 3211591) (lf 8560226086891635212320) (lf 548899)) (node (lf 2617548835) (lf 117657073172566) (lf 2617548835) (lf 2617548835)) (node (lf 4362477601) (lf 963869282075738164) (lf 4362477601) (lf 4362477601)) (node (lf 123709555343520) (lf 1117019159479009382) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 1155085) (lf 3408249) (lf 7010555475006696325162) (lf 1155085)) (node (lf 26940786647049) (lf 864776895194464284) (lf 26940786647049) (lf 26940786647049)) (node (lf 48933703852041) (lf 100063074943030) (lf 48933703852041) (lf 48933703852041)) (node (lf 13282160193960348811304) (lf 7674593206973476683784) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 10403094675) (lf 92368037347368) (lf 10403094675) (lf 10403094675)) (node (lf 8781505959783715651750) (lf 819747495990444072) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1761491) (lf 105560230428736) (lf 1761491) (lf 1761491)) (node (lf 8523800663) (lf 8781316788803793485836) (lf 8523800663) (lf 8523800663))) (node (node (lf 10537361555) (lf 102263910432826) (lf 10537361555) (lf 10537361555)) (node (lf 8120623157) (lf 1144006672785473576) (lf 8120623157) (lf 8120623157)) (node (lf 16711885015) (lf 1008922871206674508) (lf 16711885015) (lf 16711885015)) (node (lf 3227927) (lf 6494001593950499291158) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597603) (lf 3293521) (lf 7674701308757696561188) (lf 1597603)) (node (lf 29140078370853) (lf 1144040758250029158) (lf 29140078370853) (lf 29140078370853)) (node (lf 15235326147) (lf 8486457135990288580660) (lf 15235326147) (lf 15235326147)) (node (lf 1908901) (lf 8781280757807751200776) (lf 1908901) (lf 1908901))) (node (node (lf 647179) (lf 98965106622475) (lf 8560145030894435418160) (lf 647179)) (node (lf 128104984289445) (lf 1008892084881031196) (lf 128104984289445) (lf 128104984289445)) (node (lf 5167996941) (lf 9150593966940080570422) (lf 5167996941) (lf 5167996941)) (node (lf 69826572574827) (lf 7969786148149640167432) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 117110136283283) (lf 126453166161964) (lf 117110136283283) (lf 117110136283283)) (node (lf 97318457376912) (lf 864783492532666408) (lf 97318457376912) (lf 97318457376912)) (node (lf 52232775721043) (lf 8486511185782886891584) (lf 52232775721043) (lf 52232775721043)) (node (lf 2039929) (lf 7010510422517748121612) (lf 2039929) (lf 2039929))) (node (node (lf 86321998758028) (lf 105562176831552) (lf 86321998758028) (lf 86321998758028)) (node (lf 1414164371814629402) (lf 954868679756480556) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 794701) (lf 126451354222668) (lf 794701) (lf 794701)) (node (lf 3309861) (lf 7674701301061115166742) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074117765) (lf 3490145) (lf 7231916401692590342182) (lf 11074117765)) (node (lf 56628540153895) (lf 8486258964412544385052) (lf 56628540153895) (lf 56628540153895)) (node (lf 56630687899719) (lf 9150620987438333214772) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108608643239) (lf 8559964864919107715080) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1433759) (lf 963856091493089308) (lf 8781532989073698357310) (lf 1433759)) (node (lf 95668988559498) (lf 1008892085552283676) (lf 95668988559498) (lf 95668988559498)) (node (lf 16040730831) (lf 9150449853951027707962) (lf 16040730831) (lf 16040730831)) (node (lf 140203773452463) (lf 7453376393276635529224) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10256777044238822162438) (lf 1035926879402246196) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12550824083) (lf 1116985074618269736) (lf 12550824083) (lf 12550824083)) (node (lf 119311441649815) (lf 123151745384520) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204310257855) (lf 7969885229540465754124) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 14966595743) (lf 9060614216) (lf 14966595743) (lf 14966595743)) (node (lf 69823350956063) (lf 1117010363385823276) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101321423) (lf 1008922871877861460) (lf 15101321423) (lf 15101321423)) (node (lf 3178801) (lf 8781623039076013375510) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9740061023700435124228) (lf 3244399) (lf 7674728331454972461094) (lf 9740061023700435124228)) (node (lf 8486285992611741450374) (lf 9371756723147742019612) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 48933166964805) (lf 8486367065097252634678) (lf 48933166964805) (lf 48933166964805)) (node (lf 8781695141208057757862) (lf 6125057697579801018376) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 9731940489) (lf 819747500218302504) (lf 8560226107782356140102) (lf 9731940489)) (node (lf 3154468903) (lf 1116985074618040360) (lf 3154468903) (lf 3154468903)) (node (lf 101553310987325458780586000) (lf 9371954898024021098554) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974947) (lf 8781695088973470040072) (lf 974947) (lf 974947))) (node (node (lf 10805764233) (lf 1008906381418037302) (lf 10805764233) (lf 10805764233)) (node (lf 93696104730988573316399126) (lf 963862686750916648) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 48934106603593) (lf 1117010363385823304) (lf 48934106603593) (lf 48934106603593)) (node (lf 3211529) (lf 7010555462912068419604) (lf 3211529) (lf 3211529))) (node (node (lf 106113677910173) (lf 1008922871206674439) (lf 106113677910173) (lf 106113677910173)) (node (lf 105015911309487) (lf 7084387492795500675124) (lf 105015911309487) (lf 105015911309487)) (node (lf 6510338137) (lf 9150593984532266614870) (lf 6510338137) (lf 6510338137)) (node (lf 3391803) (lf 7010510433512864399392) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204357) (lf 3342663) (lf 7010510435711887654948) (lf 1204357)) (node (lf 6644129827) (lf 1035951068658057312) (lf 6644129827) (lf 6644129827)) (node (lf 12953567408) (lf 1116991671688036404) (lf 12953567408) (lf 12953567408)) (node (lf 1892579) (lf 1144050653250650218) (lf 1892579) (lf 1892579))) (node (node (lf 80999653353768227677749252) (lf 3506553) (lf 7305793452179133595690) (lf 80999653353768227677749252)) (node (lf 57727112224777) (lf 8265006121918684200988) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527523827993837576) (lf 8265096208204882935862) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16712016103) (lf 8781397851398063046664) (lf 16712016103) (lf 16712016103))) (node (node (lf 12013723795) (lf 1116985075893731368) (lf 12013723795) (lf 12013723795)) (node (lf 35737416605737) (lf 8264961092519480180776) (lf 35737416605737) (lf 35737416605737)) (node (lf 1728659) (lf 7896161332227578953792) (lf 1728659) (lf 1728659)) (node (lf 7986667575) (lf 6125012663782550487052) (lf 7986667575) (lf 7986667575))) (node (node (lf 1286173) (lf 105562176553024) (lf 1286173) (lf 1286173)) (node (lf 4362510377) (lf 98961147199532) (lf 4362510377) (lf 4362510377)) (node (lf 16711950553) (lf 1117009263874179148) (lf 16711950553) (lf 16711950553)) (node (lf 3195163) (lf 7969741119849947774998) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1409359877) (lf 3408215) (lf 7969876235535350530084) (lf 1409359877)) (node (lf 10773132750418941878276) (lf 136348502524016) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 14161633475) (lf 9371900851529957670964) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 8559955857719852957704) (lf 1892455) (lf 1892455))) (node (node (lf 81605370723245044590002182) (lf 756690508365234204) (lf 7674737344151785357360) (lf 81605370723245044590002182)) (node (lf 1044931881915957412) (lf 1116978477548535836) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 5436465223) (lf 9150620988537844842550) (lf 5436465223) (lf 5436465223)) (node (lf 69826572574767) (lf 7305766411889671651336) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12147925125) (lf 139647305891884) (lf 12147925125) (lf 12147925125)) (node (lf 1466419) (lf 8486367057400671240232) (lf 1466419) (lf 1466419)) (node (lf 52232641470535) (lf 9371954901322555981888) (lf 52232641470535) (lf 52232641470535)) (node (lf 16712122600) (lf 8560036924712169029644) (lf 16712122600) (lf 16712122600))) (node (node (lf 2214846487) (lf 1116998270033264704) (lf 2214846487) (lf 2214846487)) (node (lf 105015911276699) (lf 1144019866924613676) (lf 105015911276699) (lf 105015911276699)) (node (lf 630813) (lf 136347495776332) (lf 630813) (lf 630813)) (node (lf 3260711) (lf 8781505945485701529622) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221798021) (lf 3424615) (lf 7969786164642314584102) (lf 13221798021)) (node (lf 88859811120682653817520134) (lf 1008892084880769052) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217821732469624815622) (lf 9372062981116543303732) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 135805324288199) (lf 6125012661583527231496) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1187857) (lf 1008892087766876188) (lf 8560262132181328658494) (lf 1187857)) (node (lf 26941055131661) (lf 1035913683719208988) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972615) (lf 954865381221695546) (lf 14966972615) (lf 14966972615)) (node (lf 139654017433774) (lf 8560181037701221892104) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 12282159251) (lf 98965107114036) (lf 12282159251) (lf 12282159251)) (node (lf 99517816152213) (lf 1035920280117674024) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804653068487) (lf 136347495530568) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204243140798) (lf 7305586274501646270484) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 12819095703) (lf 116557292929100) (lf 12819095703) (lf 12819095703)) (node (lf 96114251527134608856891438) (lf 136347495825452) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 140202833862871) (lf 1035944469642133588) (lf 140202833862871) (lf 140202833862871)) (node (lf 3309873) (lf 7010483408616565243930) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9740205152083120300038) (lf 3342703) (lf 8191246172719034187814) (lf 9740205152083120300038)) (node (lf 1384489) (lf 819740899189112860) (lf 1384489) (lf 1384489)) (node (lf 57729796874311) (lf 9371810780636921724982) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908841) (lf 7305649318299359805448) (lf 1908841) (lf 1908841))) (node (node (lf 10805715081) (lf 92368037019688) (lf 8781623065464292442182) (lf 10805715081)) (node (lf 7449468967) (lf 810740296735686696) (lf 7449468967) (lf 7449468967)) (node (lf 15034097870) (lf 105558217130048) (lf 15034097870) (lf 15034097870)) (node (lf 2023635) (lf 6051198665889813790732) (lf 2023635) (lf 2023635))) (node (node (lf 14563942549) (lf 100064887177270) (lf 14563942549) (lf 14563942549)) (node (lf 105015642742935) (lf 1008898682622050344) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426882121) (lf 123152819290184) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326217) (lf 7969930269934786052116) (lf 3326217) (lf 3326217))) (node (node (lf 10805813393) (lf 1035944471588290644) (lf 10805813393) (lf 10805813393)) (node (lf 140200551833775) (lf 864790089333997620) (lf 140200551833775) (lf 140200551833775)) (node (lf 6510288977) (lf 1117010363386036310) (lf 6510288977) (lf 6510288977)) (node (lf 3162431) (lf 7305703374689027883040) (lf 3162431) (lf 3162431)))))) (node (node (node (node (node (lf 286725) (lf 3350935) (lf 7674728328156437577760) (lf 286725)) (node (lf 123708011454621) (lf 1117009264881107028) (lf 123708011454621) (lf 123708011454621)) (node (lf 9371810785588751483038) (lf 8486367063997741006900) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 123710025179297) (lf 9371981940512506298464) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 221195) (lf 3482023) (lf 8191291208715307974694) (lf 221195)) (node (lf 3288670247) (lf 819740901202378780) (lf 3288670247) (lf 3288670247)) (node (lf 48933703852101) (lf 1035927976699035702) (lf 48933703852101) (lf 48933703852101)) (node (lf 66527500754985) (lf 8781388844198808289288) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 14027202705) (lf 1008898684568207400) (lf 8560262142076933308496) (lf 14027202705)) (node (lf 16040468655) (lf 8486313014205142695976) (lf 16040468655) (lf 16040468655)) (node (lf 15034097808) (lf 105560633049152) (lf 15034097808) (lf 15034097808)) (node (lf 135255098540210) (lf 7231790286609372577804) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 118757323341960) (lf 102263641669690) (lf 118757323341960) (lf 118757323341960)) (node (lf 1107989974220161190) (lf 1035920280788975656) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 12691792317210438565960) (lf 1117019159478976584) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3260687) (lf 6125039690877872898070) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335431) (lf 3244363) (lf 8560036937906308562980) (lf 1335431)) (node (lf 11476983971) (lf 1144037459715145824) (lf 11476983971) (lf 11476983971)) (node (lf 4765294659) (lf 1035926877187440692) (lf 4765294659) (lf 4765294659)) (node (lf 1908963) (lf 5903588682303826657288) (lf 1908963) (lf 1908963))) (node (node (lf 85771370446980) (lf 3359103) (lf 8781541985277836836906) (lf 85771370446980)) (node (lf 97318121824421) (lf 9371810766343270563868) (lf 97318121824421) (lf 97318121824421)) (node (lf 13893198019) (lf 9371900852629469298742) (lf 13893198019) (lf 13893198019)) (node (lf 61030076604459) (lf 7969759126551875895304) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1220629) (lf 105557411594247) (lf 1220629) (lf 1220629)) (node (lf 91880723694654925561987088) (lf 9371765736944066543656) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 119311307530437) (lf 9150539929242110165056) (lf 119311307530437) (lf 119311307530437)) (node (lf 17114783975) (lf 7010483400919983849484) (lf 17114783975) (lf 17114783975))) (node (node (lf 18143888187405) (lf 963875882702389312) (lf 18143888187405) (lf 18143888187405)) (node (lf 1405189058732671028) (lf 864791188308672556) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 14161633435) (lf 1117010363385823308) (lf 14161633435) (lf 14161633435)) (node (lf 3211553) (lf 7305676347593705472022) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4630618117) (lf 3162463) (lf 8560262117887677497380) (lf 4630618117)) (node (lf 12148088997) (lf 6715371533333206204444) (lf 12148088997) (lf 12148088997)) (node (lf 11953832472922519257092) (lf 9371909858729212428340) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 56631493189671) (lf 6272568599774962565128) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1695889) (lf 819740903416971292) (lf 8560226095687728234544) (lf 1695889)) (node (lf 58826892337187) (lf 954848890023739420) (lf 58826892337187) (lf 58826892337187)) (node (lf 7449731147) (lf 9372062982216054931510) (lf 7449731147) (lf 7449731147)) (node (lf 69826438291503) (lf 7305793433487435923464) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 117110136348821) (lf 98965106786356) (lf 117110136348821) (lf 117110136348821)) (node (lf 12550840499) (lf 92364077596712) (lf 12550840499) (lf 12550840499)) (node (lf 103367511432038939215151126) (lf 105560633327680) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69826438225983) (lf 7969786150348663422988) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 6375596059) (lf 123151745351687) (lf 6375596059) (lf 6375596059)) (node (lf 102816283967642) (lf 123151745384492) (lf 102816283967642) (lf 102816283967642)) (node (lf 69825364418639) (lf 8265105231896812109908) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244331) (lf 8560181045397803286550) (lf 3244331) (lf 3244331)))) (node (node (node (lf 319495) (lf 3342697) (lf 7305766428382346068006) (lf 319495)) (node (lf 127004935774371) (lf 7822230220953321111580) (lf 127004935774371) (lf 127004935774371)) (node (lf 127008023109831) (lf 8486340043499488362550) (lf 127008023109831) (lf 127008023109831)) (node (lf 127008828350631) (lf 6051252706886319079432) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 2214731785) (lf 1116978478555529244) (lf 7969903274725300846660) (lf 2214731785)) (node (lf 1351104630041640972) (lf 810740295393443880) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 62127843434569) (lf 1144016568389828666) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856716849) (lf 8191291192222633558024) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 100615985488019) (lf 864791188308672523) (lf 100615985488019) (lf 100615985488019)) (node (lf 1499191) (lf 8265096200508301541416) (lf 1499191) (lf 1499191)) (node (lf 8191327264458147414166) (lf 116555346772040) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3252619) (lf 6125039689778361270292) (lf 3252619) (lf 3252619))) (node (node (lf 53330676293661) (lf 9060565068) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691405471) (lf 7896026217641687826484) (lf 106115691405471) (lf 106115691405471)) (node (lf 17114587351) (lf 1117009263874359380) (lf 17114587351) (lf 17114587351)) (node (lf 3522869) (lf 8560036932408750424090) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 548875) (lf 3195205) (lf 8560181050895361425440) (lf 548875)) (node (lf 123708011454609) (lf 1008923973335646294) (lf 123708011454609) (lf 123708011454609)) (node (lf 4362592305) (lf 9371810779537410097204) (lf 4362592305) (lf 4362592305)) (node (lf 123709958062240) (lf 1117015860944175200) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 1269899) (lf 3424627) (lf 8560289140584953397286) (lf 1269899)) (node (lf 7046766631) (lf 7084387479601361141788) (lf 7046766631) (lf 7046766631)) (node (lf 48933166948361) (lf 954863182198439990) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129453998121) (lf 7231871349203642138632) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1812111379) (lf 1035920282600914984) (lf 8781695132953935151192) (lf 1812111379)) (node (lf 12819226791) (lf 9371756729744811786280) (lf 12819226791) (lf 12819226791)) (node (lf 1745107) (lf 963875879145537600) (lf 1745107) (lf 1745107)) (node (lf 8121147479) (lf 7969660049559096819724) (lf 8121147479) (lf 8121147479))) (node (node (lf 10404098780955983101962) (lf 1008908580441292858) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 9076653868811560468630) (lf 1116985074618548264) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564384981) (lf 136347495825480) (lf 14564384981) (lf 14564384981)) (node (lf 3195157) (lf 7010501420816051503126) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597579) (lf 3211601) (lf 7674638258362913259556) (lf 1597579)) (node (lf 15235113123) (lf 1117019160485757030) (lf 15235113123) (lf 15235113123)) (node (lf 13356277955) (lf 1144013269854945332) (lf 13356277955) (lf 13356277955)) (node (lf 1859749) (lf 7453115184498247565320) (lf 1859749) (lf 1859749))) (node (node (lf 647185) (lf 3473791) (lf 7231979457584931782704) (lf 647185)) (node (lf 128104984289447) (lf 1035913683047874588) (lf 128104984289447) (lf 128104984289447)) (node (lf 44535388921869) (lf 9371909859828724056118) (lf 44535388921869) (lf 44535388921869)) (node (lf 1630363545428901930) (lf 7305703361494888349704) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 12147925139) (lf 117657073008684) (lf 12147925139) (lf 12147925139)) (node (lf 106114751733905) (lf 9150422822457658785832) (lf 106114751733905) (lf 106114751733905)) (node (lf 117112082825364) (lf 963875880890449984) (lf 117112082825364) (lf 117112082825364)) (node (lf 16577781943) (lf 6272631652368769122316) (lf 16577781943) (lf 16577781943))) (node (node (lf 720662262378037388) (lf 1008911878976176192) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 34638576115755) (lf 102259682132012) (lf 34638576115755) (lf 34638576115755)) (node (lf 14094516378) (lf 1117015860944044108) (lf 14094516378) (lf 14094516378)) (node (lf 3326241) (lf 8781442895090918227990) (lf 3326241) (lf 3326241)))) (node (node (node (lf 11074084997) (lf 3293535) (lf 7010528451209908797478) (lf 11074084997)) (node (lf 1368103) (lf 7822176177757792567324) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 9150593965840568942644) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118569510) (lf 7453160220494521352200) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 1302663) (lf 85771235721244) (lf 8560289146082511536176) (lf 1302663)) (node (lf 90068884532267569981440010) (lf 8265105201110486532124) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027448523) (lf 7896071256936496496698) (lf 14027448523) (lf 14027448523)) (node (lf 110621361578709332299202606) (lf 8191237149027105013768) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 47830836371475) (lf 963869285364187188) (lf 47830836371475) (lf 47830836371475)) (node (lf 12282388643) (lf 1035920280117641256) (lf 12282388643) (lf 12282388643)) (node (lf 122610110881991) (lf 9372062987713613070400) (lf 122610110881991) (lf 122610110881991)) (node (lf 1720444884026638398) (lf 8560172032700990390284) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 10805829787) (lf 126450682888203) (lf 10805829787) (lf 10805829787)) (node (lf 35738356244511) (lf 1008922871206674476) (lf 35738356244511) (lf 35738356244511)) (node (lf 105785658228184424395685918) (lf 9150548947436481200212) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3391789) (lf 8781587010278994346006) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1368199) (lf 3457387) (lf 8560145025396877279270) (lf 1368199)) (node (lf 127005875298467) (lf 810733701947621404) (lf 127005875298467) (lf 127005875298467)) (node (lf 1035945575865442438) (lf 7822284278442500816950) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 135805189808295) (lf 7674566185375712411656) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 5436088337) (lf 92368305225768) (lf 8781623064364780814404) (lf 5436088337)) (node (lf 3288719399) (lf 954855485616783400) (lf 3288719399) (lf 3288719399)) (node (lf 62128917192781) (lf 9150548933142830039098) (lf 62128917192781) (lf 62128917192781)) (node (lf 1657386792661942320) (lf 8560262102494514708488) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 10805764245) (lf 954863185889493046) (lf 10805764245) (lf 10805764245)) (node (lf 3691307031) (lf 9371900844932887904296) (lf 3691307031) (lf 3691307031)) (node (lf 9076798001593970114710) (lf 1008923970718318664) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3482023) (lf 7010510426915794632724) (lf 3482023) (lf 3482023))) (node (node (lf 10625756967207516225552) (lf 136348770959436) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 140200686117047) (lf 819754095744565300) (lf 140200686117047) (lf 140200686117047)) (node (lf 140202699579551) (lf 9372062998708729348180) (lf 140202699579551) (lf 140202699579551)) (node (lf 3277113) (lf 8560262112390119358490) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227975) (lf 8560262115688654241824) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 1117010364392734806) (lf 2885984291) (lf 2885984291)) (node (lf 1441187619047604256) (lf 1008905279020531764) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1859683) (lf 1117019159479058534) (lf 1859683) (lf 1859683))) (node (node (lf 24740957921293) (lf 3424633) (lf 7969786166841337839658) (lf 24740957921293)) (node (lf 57727649128485) (lf 864776895462899740) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729796874249) (lf 1116992771199696950) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282196222757367775272) (lf 7969741112153366380552) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 12013707411) (lf 92366493253643) (lf 12013707411) (lf 12013707411)) (node (lf 1450033) (lf 819747496258879528) (lf 1450033) (lf 1450033)) (node (lf 14430134467) (lf 105560633081920) (lf 14430134467) (lf 14430134467)) (node (lf 8523800631) (lf 6051207673089068548108) (lf 8523800631) (lf 8523800631))) (node (node (lf 12550643867) (lf 1116994971229945914) (lf 12550643867) (lf 12550643867)) (node (lf 4362526761) (lf 9372062974519473537064) (lf 4362526761) (lf 4362526761)) (node (lf 136904298930389) (lf 1035944469373550668) (lf 136904298930389) (lf 136904298930389)) (node (lf 3277079) (lf 7010510428015306260502) (lf 3277079) (lf 3277079)))) (node (node (node (lf 7158066364012550996100) (lf 3342673) (lf 7969849213937586257956) (lf 7158066364012550996100)) (node (lf 88253503491431971867082756) (lf 1144040757645852683) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13624729795) (lf 954862084163272756) (lf 13624729795) (lf 13624729795)) (node (lf 15637979301) (lf 5682263782215928414216) (lf 15637979301) (lf 15637979301))) (node (node (lf 385055) (lf 9060286475) (lf 7305793455477668479024) (lf 385055)) (node (lf 128104447385737) (lf 1035913683047907356) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535388872717) (lf 9371954895824997842998) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856929871) (lf 8560081958509419560968) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10537312389) (lf 9329000492) (lf 10537312389) (lf 10537312389)) (node (lf 105564995960976) (lf 7822284270745919422504) (lf 105564995960976) (lf 105564995960976)) (node (lf 52232775721031) (lf 1008911876761583680) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121032793) (lf 7231871351402665394188) (lf 8121032793) (lf 8121032793))) (node (node (lf 87971467526284) (lf 105560632983559) (lf 87971467526284) (lf 87971467526284)) (node (lf 1414164371814563866) (lf 1008911876090232876) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 794653) (lf 1117019159478976588) (lf 794653) (lf 794653)) (node (lf 3162407) (lf 7969849206241004863510) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221601413) (lf 3514795) (lf 7305703377987562766374) (lf 13221601413)) (node (lf 56628540203047) (lf 756690506821730332) (lf 56628540203047) (lf 56628540203047)) (node (lf 56630687883331) (lf 1116991671688314932) (lf 56630687883331) (lf 56630687883331)) (node (lf 135805726957799) (lf 8781325793804024987656) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1695903) (lf 1008892084880637959) (lf 7674737351848366751806) (lf 1695903)) (node (lf 102266259726474) (lf 1008892085954936860) (lf 102266259726474) (lf 102266259726474)) (node (lf 13893198023) (lf 954865381221662778) (lf 13893198023) (lf 13893198023)) (node (lf 139654017630414) (lf 7674737322161552801800) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 10256777044239291965446) (lf 1035926877187244043) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1482805) (lf 1144006672785145896) (lf 1482805) (lf 1482805)) (node (lf 122609976631495) (lf 126450682921032) (lf 122609976631495) (lf 122609976631495)) (node (lf 140203773386943) (lf 8560226075896518934540) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10671579287) (lf 136348502523976) (lf 10671579287) (lf 10671579287)) (node (lf 69823216705591) (lf 123152819290156) (lf 69823216705591) (lf 69823216705591)) (node (lf 17114603743) (lf 1008922872280514644) (lf 17114603743) (lf 17114603743)) (node (lf 3211569) (lf 8781650060673777647638) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9740205138888510980100) (lf 3260783) (lf 7969876236634862157862) (lf 9740205138888510980100)) (node (lf 8486322021408760414342) (lf 6863008536317934354460) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729259987013) (lf 864791191127326774) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076843046387410583718) (lf 6272631650169745866760) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10805715085) (lf 837761898996252712) (lf 8781587036667273412678) (lf 10805715085)) (node (lf 4228243499) (lf 1144006672784916520) (lf 4228243499) (lf 4228243499)) (node (lf 101553901283135817486237712) (lf 9371981919621785370682) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 811091) (lf 5534689831825006821388) (lf 811091) (lf 811091))) (node (node (lf 14563942551) (lf 1035927978913873974) (lf 14563942551) (lf 14563942551)) (node (lf 105015642841255) (lf 9150548923247225389096) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526426882133) (lf 1144031961552699464) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227913) (lf 7305793440084505690132) (lf 3227913) (lf 3227913))) (node (node (lf 123705863954589) (lf 1008922873824018516) (lf 123705863954589) (lf 123705863954589)) (node (lf 105015911309471) (lf 7896044232040197341236) (lf 105015911309471) (lf 105015911309471)) (node (lf 53332690018385) (lf 9371954913417183887446) (lf 53332690018385) (lf 53332690018385)) (node (lf 3440955) (lf 7674593220167616217120) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1335429) (lf 3424585) (lf 7305658340891777351716) (lf 1335429)) (node (lf 11208532131) (lf 1035951066443415563) (lf 11208532131) (lf 11208532131)) (node (lf 12953567392) (lf 1144013269854912564) (lf 12953567392) (lf 12953567392)) (node (lf 1859779) (lf 1144050653250650224) (lf 1859779) (lf 1859779))) (node (node (lf 81000833945388945089052676) (lf 3539321) (lf 7969876238833885413418) (lf 81000833945388945089052676)) (node (lf 3288670217) (lf 8486367050803601473564) (lf 3288670217) (lf 3288670217)) (node (lf 1663051) (lf 8486457137089800208438) (lf 1663051) (lf 1663051)) (node (lf 15638257833) (lf 6494019600652427411464) (lf 15638257833) (lf 15638257833))) (node (node (lf 14161207443) (lf 1144006673389568040) (lf 14161207443) (lf 14161207443)) (node (lf 62125695672361) (lf 8486322021404397453352) (lf 62125695672361) (lf 62125695672361)) (node (lf 1744981) (lf 8265096213702441074752) (lf 1744981) (lf 1744981)) (node (lf 17114800375) (lf 6272586616372495335436) (lf 17114800375) (lf 17114800375))) (node (node (lf 18143888236565) (lf 105562445021248) (lf 18143888236565) (lf 18143888236565)) (node (lf 8120705077) (lf 954862082686615596) (lf 8120705077) (lf 8120705077)) (node (lf 1117015867454570708) (lf 1144030862041055308) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3244315) (lf 8191102048734865047574) (lf 3244315) (lf 3244315)))) (node (node (node (lf 2483101701) (lf 3424599) (lf 7969885242734605287460) (lf 2483101701)) (node (lf 99517145063587) (lf 136348770959472) (lf 99517145063587) (lf 99517145063587)) (node (lf 15235375299) (lf 8265105214304626065460) (lf 15235375299) (lf 15235375299)) (node (lf 57731273482311) (lf 5682272789415183171592) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 1187979) (lf 756690508633669660) (lf 7969885249331675054128) (lf 1187979)) (node (lf 1044928033423917192) (lf 1144000075715411996) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 6376005711) (lf 9371981917422762115126) (lf 6376005711) (lf 6376005711)) (node (lf 69826438324327) (lf 7674701293364533772296) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14295408773) (lf 819754097288069172) (lf 14295408773) (lf 14295408773)) (node (lf 3691421747) (lf 864783494545932328) (lf 3691421747) (lf 3691421747)) (node (lf 47834326425623) (lf 1035933474525855808) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712122584) (lf 7010528436916257636364) (lf 16712122584) (lf 16712122584))) (node (node (lf 4228128799) (lf 1144019867529101376) (lf 4228128799) (lf 4228128799)) (node (lf 105015911211163) (lf 116553870278700) (lf 105015911211163) (lf 105015911211163)) (node (lf 1826911) (lf 139646433312844) (lf 1826911) (lf 1826911)) (node (lf 3309863) (lf 8781532967083465801750) (lf 3309863) (lf 3309863)))) (node (node (node (lf 7231862348606289805445) (lf 3457383) (lf 8191147093527231856678) (lf 7231862348606289805445)) (node (lf 88859811120685952419553286) (lf 6715425576528734748700) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 98531217821735768226848774) (lf 7084387493895012302902) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805324288167) (lf 6272586614173472079880) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1140957193) (lf 1035913685262712860) (lf 7674737355146901635140) (lf 1140957193)) (node (lf 24741897609229) (lf 9150620974244193681436) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714439) (lf 1008908577555447866) (lf 16040714439) (lf 16040714439)) (node (lf 1144045712428351662) (lf 8781541966586139164680) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 14429642899) (lf 1116991672695062580) (lf 14429642899) (lf 14429642899)) (node (lf 12148162724) (lf 92366493548584) (lf 12148162724) (lf 12148162724)) (node (lf 122609976533143) (lf 139646433067080) (lf 122609976533143) (lf 122609976533143)) (node (lf 140203706269886) (lf 6125012668180596998164) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 14966579351) (lf 116557561364556) (lf 14966579351) (lf 14966579351)) (node (lf 96114251527134608856891422) (lf 7084369478396991160372) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 123710025162911) (lf 1035944470044786772) (lf 123710025162911) (lf 123710025162911)) (node (lf 3326257) (lf 6125057707475405668378) (lf 3326257) (lf 3326257)))) (node (node (node (lf 11342520453) (lf 3375473) (lf 8560181054193896308774) (lf 11342520453)) (node (lf 26940786663461) (lf 7822239228152575868956) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535120453641) (lf 100060658991158) (lf 44535120453641) (lf 44535120453641)) (node (lf 66528037642343) (lf 7674584199774221926408) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11879456905) (lf 92368305455144) (lf 8560289158177139441734) (lf 11879456905)) (node (lf 7449600047) (lf 810740297004122152) (lf 7449600047) (lf 7449600047)) (node (lf 123159329751184) (lf 954868679756546112) (lf 123159329751184) (lf 123159329751184)) (node (lf 2023603) (lf 6124985642184786214924) (lf 2023603) (lf 2023603))) (node (node (lf 14563844233) (lf 1116992772206690358) (lf 14563844233) (lf 14563844233)) (node (lf 135802505322663) (lf 1008898683024703528) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287332425) (lf 1117015860944044104) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195149) (lf 6051225692985136201750) (lf 3195149) (lf 3195149))) (node (node (lf 12953329821) (lf 1035944469373550603) (lf 12953329821) (lf 12953329821)) (node (lf 140200551833759) (lf 864790089602433076) (lf 140200551833759) (lf 140200551833759)) (node (lf 6510223393) (lf 1144031961552912470) (lf 6510223393) (lf 6510223393)) (node (lf 3244351) (lf 7969786161343779700768) (lf 3244351) (lf 3244351)))))) (node (node (node (node (node (lf 548869) (lf 3522881) (lf 7674737335355692335136) (lf 548869)) (node (lf 12953329809) (lf 1117009265149542484) (lf 12953329809) (lf 12953329809)) (node (lf 9371810785588483047582) (lf 864790091615698996) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 123710025113761) (lf 123152819372128) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 352267) (lf 3539313) (lf 8560226090190170095654) (lf 352267)) (node (lf 26940786663433) (lf 819740901605031964) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729796874309) (lf 100063074910262) (lf 57729796874309) (lf 57729796874309)) (node (lf 57731273269289) (lf 6272640657369000624136) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 7674638256168252833928) (lf 1008898684836642856) (lf 8781623070961850581072) (lf 7674638256168252833928)) (node (lf 11745452199) (lf 810740299017388072) (lf 11745452199) (lf 11745452199)) (node (lf 1728595) (lf 1116998268757803072) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 7305577262904345001996) (lf 2023543) (lf 2023543))) (node (node (lf 118757994446984) (lf 954865384644313146) (lf 118757994446984) (lf 118757994446984)) (node (lf 1107989974220161174) (lf 9150620980841263448104) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 12691900407449987498056) (lf 1144040757645852744) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3293455) (lf 7010483406417541988374) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597575) (lf 3260747) (lf 8781397866791225835556) (lf 1597575)) (node (lf 12013854883) (lf 126450951569419) (lf 12013854883) (lf 12013854883)) (node (lf 5033730115) (lf 98963160662068) (lf 5033730115) (lf 5033730115)) (node (lf 15638225093) (lf 6051162634893771505672) (lf 15638225093) (lf 15638225093))) (node (node (lf 139275) (lf 3383707) (lf 7969930282029413957674) (lf 139275)) (node (lf 92919941079177) (lf 85767007830044) (lf 92919941079177) (lf 92919941079177)) (node (lf 113263322349706) (lf 8486466144289054965814) (lf 113263322349706) (lf 113263322349706)) (node (lf 58830516477995) (lf 8560054936911655288840) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 46732801187861) (lf 105562176487468) (lf 46732801187861) (lf 46732801187861)) (node (lf 91882494582086001678942224) (lf 7084387486198430908456) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 118761551708356) (lf 9371900858127027437632) (lf 118761551708356) (lf 118761551708356)) (node (lf 17114783959) (lf 7305631306099873546252) (lf 17114783959) (lf 17114783959))) (node (node (lf 88521223397525) (lf 1008911876090232839) (lf 88521223397525) (lf 88521223397525)) (node (lf 1405189058061565992) (lf 100060390408236) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 14899888330) (lf 1035951066443415628) (lf 14899888330) (lf 14899888330)) (node (lf 3244321) (lf 7305703369191469744150) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4630814725) (lf 3211615) (lf 8560289139485441769508) (lf 4630814725)) (node (lf 11342749829) (lf 6862945485923151052828) (lf 11342749829) (lf 11342749829)) (node (lf 14295802051) (lf 8486511179185817124916) (lf 14295802051) (lf 14295802051)) (node (lf 61029808136231) (lf 6493929528659879837704) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1302667) (lf 837755301926486044) (lf 8781587024572645507120) (lf 1302667)) (node (lf 58827831877675) (lf 954848890426392604) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989319) (lf 864793387868880954) (lf 6375989319) (lf 6375989319)) (node (lf 110621361578709332567834670) (lf 7453367386077380771848) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 117110136283269) (lf 98965375254580) (lf 117110136283269) (lf 117110136283269)) (node (lf 12148170915) (lf 954855485617012776) (lf 12148170915) (lf 12148170915)) (node (lf 103367511405016791359471638) (lf 1116998268758081600) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1720444884563640414) (lf 7969849200743446724620) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 4228112407) (lf 123154362794056) (lf 4228112407) (lf 4228112407)) (node (lf 855786745484361882) (lf 136347495530540) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 69825364418591) (lf 8486466160781729382484) (lf 69825364418591) (lf 69825364418591)) (node (lf 3260715) (lf 7969930271034297679894) (lf 3260715) (lf 3260715)))) (node (node (node (lf 581639) (lf 3359083) (lf 7674701309857208188966) (lf 581639)) (node (lf 100617059377319) (lf 7896017197248293535772) (lf 100617059377319) (lf 100617059377319)) (node (lf 963883583311200390) (lf 9150422830154240180278) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 135805726941383) (lf 6125039683181291503624) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 3288473609) (lf 1116978478823964700) (lf 7969930296323065118788) (lf 3288473609)) (node (lf 1351106279510409228) (lf 819747494782402600) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 62128917192783) (lf 7896161328929044070458) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129454063665) (lf 8560226073697495678984) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 118209782145171) (lf 100064618414134) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228309043) (lf 8486457129393218813992) (lf 4228309043) (lf 4228309043)) (node (lf 9076798002144061571222) (lf 116555749425224) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3318163) (lf 6272613642368306118676) (lf 3318163) (lf 3318163))) (node (node (lf 10625612834976808796176) (lf 9060614220) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 140200686117051) (lf 8264961099116549947444) (lf 140200686117051) (lf 140200686117051)) (node (lf 14967038111) (lf 1144030862041235540) (lf 14967038111) (lf 14967038111)) (node (lf 3424567) (lf 7969849208440028119066) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 286739) (lf 3227973) (lf 8781541979780278698016) (lf 286739)) (node (lf 8265006124671624773776) (lf 1008923973604081750) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 4362592289) (lf 98961147363380) (lf 4362592289) (lf 4362592289)) (node (lf 123709957996704) (lf 1144037459111051360) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 1400971) (lf 3252619) (lf 8781650069469870669862) (lf 1400971)) (node (lf 57727112241161) (lf 8264979100320919928860) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259970569) (lf 1008906378532192310) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500509225) (lf 7305658325498614562824) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1812127763) (lf 92368305733672) (lf 8781695136252470034526) (lf 1812127763)) (node (lf 16040452263) (lf 6863008542915004121128) (lf 16040452263) (lf 16040452263)) (node (lf 14295916739) (lf 1008911876090331200) (lf 14295916739) (lf 14295916739)) (node (lf 8121147447) (lf 8191020978444014092300) (lf 8121147447) (lf 8121147447))) (node (node (lf 10404224882845061103626) (lf 1035930177937129530) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 4362526773) (lf 1144006672785424424) (lf 4362526773) (lf 4362526773)) (node (lf 136904298930391) (lf 139646433361992) (lf 136904298930391) (lf 136904298930391)) (node (lf 3162391) (lf 7305649325995941199894) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335443) (lf 3244369) (lf 7969786163542802956324) (lf 1335443)) (node (lf 8338730055520019054755) (lf 1117019159478976523) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624713411) (lf 7896161325630509187124) (lf 13624713411) (lf 13624713411)) (node (lf 15235326117) (lf 7674476113383164837896) (lf 15235326117) (lf 15235326117))) (node (node (lf 253963) (lf 3506559) (lf 7969849220534656024624) (lf 253963)) (node (lf 128104447402121) (lf 85769423749148) (lf 128104447402121) (lf 128104447402121)) (node (lf 5167996997) (lf 8486511180285328752694) (lf 5167996997) (lf 5167996997)) (node (lf 1957999) (lf 7453277314084833198088) (lf 1957999) (lf 1957999))) (node (node (lf 14295408787) (lf 123154631229484) (lf 14295408787) (lf 14295408787)) (node (lf 864788446912512144) (lf 9371783751342576058408) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 118761551593620) (lf 9150548936441364922432) (lf 118761551593620) (lf 118761551593620)) (node (lf 16577650871) (lf 7969732107153134878732) (lf 16577650871) (lf 16577650871))) (node (node (lf 87971467575444) (lf 1035933476472012864) (lf 87971467575444) (lf 87971467575444)) (node (lf 34638576050203) (lf 105557948629036) (lf 34638576050203) (lf 34638576050203)) (node (lf 122059885199514) (lf 1144037459110920268) (lf 122059885199514) (lf 122059885199514)) (node (lf 3195173) (lf 7231979443291280621590) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221568645) (lf 3318163) (lf 8560054953404329705510) (lf 13221568645)) (node (lf 30239724216359) (lf 7895963154052764991516) (lf 30239724216359) (lf 30239724216359)) (node (lf 47834058006599) (lf 9371954894725486215220) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407277777123) (lf 7674521149379438624776) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1433735) (lf 954848891969896476) (lf 7305793463174249873470) (lf 1433735)) (node (lf 102816082649251) (lf 9150548916650155622428) (lf 102816082649251) (lf 102816082649251)) (node (lf 14027448519) (lf 8265006138411358617658) (lf 14027448519) (lf 14027448519)) (node (lf 110621361574202983892762670) (lf 8560172030501967134728) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 10256632915856606773254) (lf 1008905281637974068) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12282388627) (lf 92366090862632) (lf 12282388627) (lf 12282388627)) (node (lf 122610110881943) (lf 116553870311496) (lf 122610110881943) (lf 122610110881943)) (node (lf 140204310388959) (lf 8781532961585907662860) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10805829783) (lf 126453166161992) (lf 10805829783) (lf 10805829783)) (node (lf 69823350956091) (lf 1117009263874179116) (lf 69823350956091) (lf 69823350956091)) (node (lf 12913288357382309134366) (lf 9371909876321398472788) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3440941) (lf 8191327228716233981974) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1630343) (lf 3539307) (lf 8781505954281794551846) (lf 1630343)) (node (lf 127005875364007) (lf 810733702350274588) (lf 127005875364007) (lf 127005875364007)) (node (lf 8486466157489704943750) (lf 7896071254737473241142) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870068535266394310) (lf 7969714090555602108424) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 5436219409) (lf 810740300963545128) (lf 7969930297422576746566) (lf 5436219409)) (node (lf 4228259887) (lf 963862685005742120) (lf 4228259887) (lf 4228259887)) (node (lf 62128917192777) (lf 1008908578629353530) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312605488242360368) (lf 8781623031379431981064) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10134659209) (lf 963870384875814966) (lf 10134659209) (lf 10134659209)) (node (lf 30239992635415) (lf 8265105207707556298792) (lf 30239992635415) (lf 30239992635415)) (node (lf 1777753) (lf 117654858416200) (lf 1777753) (lf 1777753)) (node (lf 3383707) (lf 7305658332095684329492) (lf 3383707) (lf 3383707))) (node (node (lf 10625756967207516209168) (lf 963886877550231636) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 140200686117039) (lf 9150404814656219037748) (lf 140200686117039) (lf 140200686117039)) (node (lf 9371954918370892693662) (lf 8486511197877514797142) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3309881) (lf 6125057710773940551712) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1106053) (lf 3260743) (lf 8781623044573571514400) (lf 1106053)) (node (lf 2886000675) (lf 1117010364661170262) (lf 2886000675) (lf 2886000675)) (node (lf 106115691323553) (lf 1035926877187407924) (lf 106115691323553) (lf 106115691323553)) (node (lf 7181492323) (lf 9372063008604333998182) (lf 7181492323) (lf 7181492323))) (node (node (lf 24740957888517) (lf 3449251) (lf 7969849217236121141290) (lf 24740957888517)) (node (lf 2751766537) (lf 7822284264148849655836) (lf 2751766537) (lf 2751766537)) (node (lf 57730333745161) (lf 1144014369366573110) (lf 57730333745161) (lf 57730333745161)) (node (lf 108807751488355205487591464) (lf 8191102041038283653128) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 14161191059) (lf 92368305782824) (lf 14161191059) (lf 14161191059)) (node (lf 62125695688749) (lf 7822239234749645635624) (lf 62125695688749) (lf 62125695688749)) (node (lf 14430134419) (lf 1116998268757835840) (lf 14430134419) (lf 14430134419)) (node (lf 7986798679) (lf 6272568601973985820684) (lf 7986798679) (lf 7986798679))) (node (node (lf 12550627475) (lf 1116994971498381370) (lf 12550627475) (lf 12550627475)) (node (lf 8120705079) (lf 819754091852234796) (lf 8120705079) (lf 8120705079)) (node (lf 15101272277) (lf 116555346772044) (lf 15101272277) (lf 15101272277)) (node (lf 3293463) (lf 7305658333195195957270) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1089541) (lf 3375445) (lf 8560145024297365651492) (lf 1089541)) (node (lf 10773096719422698307588) (lf 9329049706) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14161600707) (lf 954862084565925940) (lf 14161600707) (lf 14161600707)) (node (lf 1613989) (lf 5903624711100845686792) (lf 1613989) (lf 1613989))) (node (node (lf 647199) (lf 116557292929035) (lf 7674728336952530599984) (lf 647199)) (node (lf 128104984289417) (lf 85769021128732) (lf 128104984289417) (lf 128104984289417)) (node (lf 1695823) (lf 1035927976967716918) (lf 1695823) (lf 1695823)) (node (lf 69826572574823) (lf 8781442887394336833544) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 12147990677) (lf 9329049644) (lf 12147990677) (lf 12147990677)) (node (lf 864788446912512144) (lf 7896071247040891846696) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 52232775720983) (lf 1008911877164236864) (lf 52232775720983) (lf 52232775720983)) (node (lf 1693419988264484952) (lf 7674593209172499939340) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1302559) (lf 105562176880704) (lf 1302559) (lf 1302559)) (node (lf 1414162721943142426) (lf 1035933474257109036) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 696397) (lf 1144040757645852748) (lf 696397) (lf 696397)) (node (lf 3211559) (lf 8191210135125922136086) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074183301) (lf 3359079) (lf 7453277330577507614758) (lf 11074183301)) (node (lf 88858040197222780681601030) (lf 9150341751067296202780) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98530627489893313900199942) (lf 1116991671688364084) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407277777095) (lf 5903651732698609958920) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1695919) (lf 1008892087498440732) (lf 7969885257028256448574) (lf 1695919)) (node (lf 102266058326154) (lf 9150593952646429409308) (lf 102266058326154) (lf 102266058326154)) (node (lf 14966972619) (lf 963872580610621498) (lf 14966972619) (lf 14966972619)) (node (lf 139654017630382) (lf 7969885227341442498568) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 84023517546408279781031942) (lf 1035926879670681652) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3557072917) (lf 954855485617045544) (lf 3557072917) (lf 3557072917)) (node (lf 122609976631447) (lf 7114162248) (lf 122609976631447) (lf 122609976631447)) (node (lf 140204243271902) (lf 8191327223218675843084) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 12819095707) (lf 136348770959432) (lf 12819095707) (lf 12819095707)) (node (lf 69823216672799) (lf 1117015860944044076) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101321375) (lf 9150593983432754987092) (lf 15101321375) (lf 15101321375)) (node (lf 3244337) (lf 6125039693076896153626) (lf 3244337) (lf 3244337)))) (node (node (node (lf 79791760605864921497911300) (lf 3285391) (lf 7674737338654227218470) (lf 79791760605864921497911300)) (node (lf 8486322024707362447494) (lf 7084369465202851627036) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 40136939708425) (lf 864791191529979958) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266164902) (lf 6493992579054663139336) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11879456909) (lf 864783496492089384) (lf 8191327255104513048646) (lf 11879456909)) (node (lf 7449468971) (lf 6715425583125804515368) (lf 7449468971) (lf 7449468971)) (node (lf 101553901350691461298487312) (lf 1116994970223247418) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1666396739890462770) (lf 5682263784414951669772) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14563860617) (lf 1035927976698888203) (lf 14563860617) (lf 14563860617)) (node (lf 105015642841239) (lf 9371909852132142661672) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287348809) (lf 1035951066443415624) (lf 53332287348809) (lf 53332287348809)) (node (lf 3260681) (lf 7969885233938512265236) (lf 3260681) (lf 3260681))) (node (node (lf 12953329823) (lf 1008922871206674443) (lf 12953329823) (lf 12953329823)) (node (lf 140200551866551) (lf 8264979113515059462196) (lf 140200551866551) (lf 140200551866551)) (node (lf 53332690018337) (lf 9150621006130030886998) (lf 53332690018337) (lf 53332690018337)) (node (lf 3473723) (lf 7969741125347505913888) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1597573) (lf 3457353) (lf 7674593222366639472676) (lf 1597573)) (node (lf 11476967587) (lf 123154362925152) (lf 11476967587) (lf 11476967587)) (node (lf 106115624206496) (lf 954862082686812212) (lf 106115624206496) (lf 106115624206496)) (node (lf 1859747) (lf 5460866824533992112136) (lf 1859747) (lf 1859747))) (node (node (lf 702640716170477700) (lf 3187075) (lf 7969885246033140170794) (lf 702640716170477700)) (node (lf 7046832169) (lf 864776897476165660) (lf 7046832169) (lf 7046832169)) (node (lf 12175202411205714526218) (lf 954863183674900534) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 136904835915945) (lf 7305676339897124077576) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 12013756563) (lf 1144006673658003496) (lf 12013756563) (lf 12013756563)) (node (lf 62126769446957) (lf 819747498272145448) (lf 62126769446957) (lf 62126769446957)) (node (lf 48933972254741) (lf 8486457142587358347328) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130791) (lf 7010456379322219577356) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143888236557) (lf 954868683179196480) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120606761) (lf 1008905279020367916) (lf 8120606761) (lf 8120606761)) (node (lf 14967005387) (lf 1008923970718318668) (lf 14967005387) (lf 14967005387)) (node (lf 3277083) (lf 8560036930209727168534) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4630585349) (lf 3490135) (lf 8560181053094384680996) (lf 4630585349)) (node (lf 11342749859) (lf 1144050653854679160) (lf 11342749859) (lf 11342749859)) (node (lf 8338874188302428700867) (lf 8486466143189543338036) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029942616135) (lf 5903633718300100444168) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1187975) (lf 85771235459100) (lf 8560181059691454447664) (lf 1187975)) (node (lf 1044931881915957384) (lf 7896161312436369653788) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 7449747535) (lf 100063075188790) (lf 7449747535) (lf 7449747535)) (node (lf 61030076833871) (lf 7969849198544423469064) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 14295670933) (lf 837768495797583924) (lf 14295670933) (lf 14295670933)) (node (lf 3959857203) (lf 864783494948585512) (lf 3959857203) (lf 3959857203)) (node (lf 65427317907527) (lf 1035933474928508992) (lf 65427317907527) (lf 65427317907527)) (node (lf 136905708339416) (lf 7674611223571009454092) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 6375612447) (lf 116557292929096) (lf 6375612447) (lf 6375612447)) (node (lf 104466155454634) (lf 117653516124204) (lf 104466155454634) (lf 104466155454634)) (node (lf 69825498701911) (lf 136347495825484) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326247) (lf 7674737329858134196246) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1105927) (lf 3178857) (lf 8560081975002093977638) (lf 1105927)) (node (lf 88859811120685952352403462) (lf 7084360458003596869660) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821735768159698950) (lf 837769591081353270) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108608413863) (lf 7674539163777948139528) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 2214731789) (lf 1035913683047514123) (lf 7969885260326791331908) (lf 2214731789)) (node (lf 26941055082509) (lf 1116978477548781596) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040845519) (lf 1035930175722324026) (lf 16040845519) (lf 16040845519)) (node (lf 1144045712428351662) (lf 7674755336560062316552) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 12282224791) (lf 1116991672963498036) (lf 12282224791) (lf 12282224791)) (node (lf 12148162708) (lf 1116985074618302504) (lf 12148162708) (lf 12148162708)) (node (lf 135804653068439) (lf 963886874261880904) (lf 135804653068439) (lf 135804653068439)) (node (lf 1148553160883421374) (lf 6272586620770541846548) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 14966841503) (lf 123154631229516) (lf 14966841503) (lf 14966841503)) (node (lf 96114251527134608588390430) (lf 819754093060210740) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 140202833862863) (lf 9150621005030519259220) (lf 140202833862863) (lf 140202833862863)) (node (lf 3375413) (lf 6272640667264605274138) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11342585993) (lf 3408241) (lf 8781541983078813581350) (lf 11342585993)) (node (lf 2751782949) (lf 7896026204447548293148) (lf 2751782949) (lf 2751782949)) (node (lf 57730333745223) (lf 954863182198407222) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129454243913) (lf 7969732104954111623176) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 14026940553) (lf 954855489039663144) (lf 8781650087062056714310) (lf 14026940553)) (node (lf 11879702699) (lf 7822230227550390878248) (lf 11879702699) (lf 11879702699)) (node (lf 14027440272) (lf 963875879145504832) (lf 14027440272) (lf 14027440272)) (node (lf 1859795) (lf 6272559594774731063308) (lf 1859795) (lf 1859795))) (node (node (lf 14563942537) (lf 1116992772475125814) (lf 14563942537) (lf 14563942537)) (node (lf 135802505322647) (lf 9150593959243499175976) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526963769429) (lf 1144037459110920264) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162383) (lf 6125012669280108625942) (lf 3162383) (lf 3162383))) (node (node (lf 15100813469) (lf 116557561544788) (lf 15100813469) (lf 15100813469)) (node (lf 7084410014100092207262) (lf 7822284277342989189172) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 53332287299617) (lf 9372062999808240975958) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277119) (lf 7674701306558673305632) (lf 3277119) (lf 3277119)))))))
set_option maxRecDepth 524288 in
private def p43845 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x339435e8cdea54b01b418080d8a547082c20f52a180f648e40f6529d8386021494e529f86e21ef294ec10f25370dc491b52998d62362a942c0e709824a1294ac4b900c210a494a529780c24a5623e8458a5234a4405d5293905613d2948c7830eea01da3c4c78901754a3e3a283e0a51b01840a8528b8d4a128a944c5f922814a1e3ba882ea50b0a84241876580c21d92941c2d906494a063bf80baa4ff02ec3bf889f24fb1f4c93dc413065147568ea82589117228c44586f6a4f3039c3de4b0f879e2c3a93bc061050200f40395275875e0f62939c7750fad49c68e5807aa4df039414382ed0f7949b62088328a4d717e427c51e3836e0304069874507be102c19b47bd80c2485442787bd04ae003c00291e2a42b01843bc87972429481e903825ca4d31d141ef47ff90ee1ffa8f2c0bb23ca07b23e4c84f0f91203e447880e9037201440d5267843e092a3c0c7810175450605d84f922821dfa932d23903cd498e02b9261843a092a92fc0c1065d053e087814e85930ebc16448af80da22ba92ec0870591496e45487f391461fca92cc06101ca06ec0f3814f24af482c3d3525590ee1f1a929c069009603f4040522b811603dc915525183fa06ba927c20b0c251d9e3b38834a49b0c0413851c582da1072457c3012389225644b88948f0f1e1c05d483f907e21544575169867e0eca3e0c7c122d20c92925c205083d492638985bf0e95491e0eb8408a48b07f40da51c981ea4722452c8a7114a46a2921c4d301b11ed607987b4a483227c3e0523f88160ca291ec2170c8e097a91dc88f0f7148e63d38775911e1dd28fac065050e47d291bc063017648240ab52358fa60ca2919c0ef01751fc645387f0a4630354204522f8f86484c193477d91421df2916d1cd064d48ae029809ea43b021c0328217243a0b2c3db922991421f0a903d2070f71489e1028420a407019490e47b58116012404f476990361d9e05d87690f111d863da87bd0ec21d9c3b88819240548963c180ba8ecb02ec3bf87830ec21d943b888152407480c03b5223884a02ec22c87832443223c40a521f8f7a213c40c521d842e096290dc4290a82117a90cc03901ba47fa902c0632409485e03180e7053a02ec3bf87830ec21d943b88793242b01cc001814ea28b01348a2521391421f52908c091241f133406c520da41202ea902d2050175482e4478792a4131e4c903c88f0f0548163c29161029d1f6e3b387daa407001c22c51c9811606ac8e4478f913e1e3a900c063007a03948ffc073239702ec8e58770a3fb21dc3cf51fb83fa10828fcc27b04e20d940a7478d8f1a1ed28fbc1c1029d47d601d8072a3e7104c19251f1913e1ed23cdc8a10f35204644f8810a3df105c20251ed8ec21e8c0f451eb80ca0a14209825703ce1ed444f87a2a3d3079c8f3c0bb23cb472c3d147958f2a21dc3dd51e3829e01cc8f0c78f0f1b227c3b8412983ce04a43d288a10f19474e04791d2a3bf018c0a751dd8ece1ef28edc2050c1d47664548869914621a28ebc0ed03cd47563de80bb0ece1e1a8e9c30905a9474610b8256a39f0c948e6c0bb0fa6472e44f877ea393014404f51c780da0c348e2c21d04e145e68bc8748a38701b4186821d04e5220e45686eb0edb1db444151c18b7a183a8dfc7090e92448e8918736a37b007c019824a8edf013c89a476b914a22ac3b7876b10fa216c37582850c9546ee07e8332880709141ae44018806034c20051b9841610828dbc72f02c60d341c3458b8b161cf28dac22704521c128d9c71d2363166439e51af80fe061a8d6c163071146ae38586830e6d46a6384874aa34f07ec0da47e191461f828d2c1372341468e38b84530a8546861a1835ea33f035c2f7519d8e461cf28cdc2230069466639091978b261cf28cac13723270d141af51918a1616348c7c1390a5146361a2918b827e0d7a446c88d0ded462638e8758a30f04041975185840a184a41bc8371073229c41c518387820f0c1a882d28fc7225c3f15181845a0c2c169517f86120b428bec30705a545ee3a391798dd2141645288a710f913ee27d80c50a0945de00d803108950886110821f078945d61e083c522e7023c10f830905a545c62ae8555024540468b8900908f640428b8c49108fe401a8b7d16f1dc611ec76b516fa2ce3b9c23f8ed4a2db0c9c8b5c7b522d3227c3e947fb913e1fea8b3c49108f23b6a8b2c06f08d21cac2335163902e458643b8794a2bf11a432dc6510cb61c128aec34506b9456e06580d10069088e11082230e091596395856500de1354234515980de1354233515789be03628aac6f90dfe159a8a9c71f0e7d211644f8844a2a302fc066820ea29f1c7439e514d8c0e452e2688502a2930cdc069820ea28f01a407e82b10101451603482b50101450e4089141913e20aa89fc3050db915ae2b586fb0ac944f62b385650e5644ee267913980de10b42345137899e140a89ac06901fe0202899c069099e11a2898c4cf08cd44be28a85170e060d74896c249048200d2895c30b05a944a611282d0a24f1c0c37d826b071144963359118a2472244890c8a71149447e88f8dd50aea37c288fc5790afe372a88ec50f0a2200d288dc31f0de14466112830704f1445e88b85790af6340288bccff0b0634a288ac5790af6320a889c39707422c82888c4eb09de36b224cc4530931) (q (ReplayFast.packedGroup 6 0x10e621c84370e094d7e40d8456a6bb1e3412c414f86e2053c3ca8256a6b720342e6535985164ad29abc4cf08d14d562858526a6a70adc0405351881e49929a7c21324ee1e3412b534d89ba11a29a5c34306b94d260828336a68f136c237534580d6076c06c5343a3e24ce29a0c77b106a13e299fc01901014bfe1798217010e0194912878724761f2497f533d860a0cca99dc27b01014ce61b492b4a5ab01ac96a5337801e063a99ac607041d4cce202840706960f12998c30303be47e28abc1df22ad4cbe088816aa5bf076c03592dea65b18ec234532b8efa1e92994c04d01014c9e01c819f24c94c9612c801308b14c8e26f9314a64310b4233531f86fe0ddc382531d85da190437186c8a2af0c448ab531789b64c5a98dc36d23ee4c663ca825ca50f4a1c27953178aba11b2979d2f325694c563aa9302a6270db48fb5311867e0ec2987c55d08cd4c36216854d08cd4c2e216844aa60f21543c4877110364c1a984c49300f54c1e03b800708ad45b617686410dc645b412c53058a82055a949c85525254c0e18886dca5ef4bdc1ff5301885a11ba97fc257059a0d941d583fea5fb14c497dc63b08dd4be63ba8076a5ef0c443ab52f5884a1162979c7bb0f5e0e8a978c31125df137406c522f85d648bc16552ed8eaa4bae1888406a5d30db4973d2b50f2a47da966c78f23ed4aee0798080a56f0eac20583fea5431dd403d529d81f2028294bc4bb10a91f0604382d9042a1f02946c0f5013d10ce21984310e094a2e03991e123ed47ae17691eaa50b47743bc8072a503040c27e526f850a095a936c17307070e0c37e838aa4d7097491ed21f08b1487639a83a88f8f1f1c3ff83d88f0701b43c151eb81d647aa90dc06125411f0617587c0a3ab01948ea520780ca481a8afc06f22bd480607292b6a3db0224942476989821da23b0c0670ec145be0dd92008acb15942b3516780ca47b2164c0870591452625e926a914f0bbc93648a381124a2a450c0892575173e26585ce913f0be494e489780ce48f2447c4c32435223633d916e911304048a4479380de1e4a442c06f259921ee0dd928c90f306ec937487789764a5a438c2f3243921b6249916680ef018403b407380c201ca03cc06100f101d6030807484af019412b42cb810e0b2a0c6c0850319063e042818e88b7019c22d445980ce116204dc0830135128604484a088af019c22b445f80ce117a22ec06708b9096e032825a84bf019412f425980ca096212ec06504b9055e031815682a3018c0a8415380c6054a0aac06302a9127e044849e813b020c04e42cd810e0b32251c0890945219e44b888c90b7225c42d483d912e20f240ec89710391f9e44b87e68f9b228c3e64861911e21823f5c88f0fd5215644f92809043227c4384809913e2082078c80901e1201e40488068ff320243fc47e590121f923e8c8090fa1214e42a885290cb2214436485d910a217240fc885103d1bde45386f690c7229c4334857914e215a402c80510f521464028864909f20144284843900a210a41ac8051069212e42788789083213c43147ef909e1fba3d9c84f0f65203643b884a8fdb21dc42047af90ee1fb23d4c8770f51005645080148f172284406476391421eba37bc8890ded03c63c580f0802b1d8c00a526581ca018493252e5875e070c17a83d8a56b019495a51f7821e018c8fb524d80da49322c5c7210b1546060479180a2fb023c8be517f811e45fa898c06f22614b8e07f9136a29b040c8a640a581160292050c08b01414496036912484e301b413844a78122129a13cc06d04f109d6036827484e701b4139427780da09da168c08f05a10b4e04782d285ab023c16a5129811e44a216bc08f05ad11a6037846882d701ac0b5409f8116027a051c08b01450666046819888d701bc235446d80de11b2233c06f08cd456621a9158a5c303fc8a2511980da446296fc31124851f063e082caa4cb499403952a18bfe124c95051f581ce47d296ec2ef01d61044192521386d21ee23e1d2130f85053e0e1806506e2053a96dc023006211a23cfc0850f3d11be037846ea4f30a1c93c5275a4161ff23cfc18f0f3e0b3292ac5ef23a3144c2d6479fa4aa1e7a400c84f10011ee617c8065038649d43dc91d09d5f0a1475752d9838248ce1b687bca3db0be40e183af23a20f843dcc7b9111e1ff2757c28b1d5d20a640288288eff03ac04492330bfe47b43bf52d7811a07648fc408180d202028a3c04d228d4b560e780d8a5a7137c95252d181fa0aac180841d066d44ae047912aa59f17c40f647858cfe45ea05dc785017548ce25c9232a59b0414965c4cf01b147e60828a8d89a2036253aca7507a22a323c9c2b701011e0e03080bb00c21dfc3c1889f111e1dc43c991f900e54b2637284f4a58f03e40da52c590221dc23b4c06101121da494a52c38c924b064458858a57f13e495ec5b309e9495e92b81eca57710a494552b980c24ae203dc06100f54ae63b8807aa56f01841458073000a095a903d20701754ad617991d0a56717e40f652b1820a4ab2957c8131047228441152ad811e0bfc06c52ab85164aa603080bb0efe227c3b88077000a47522e7c7450b9d4a9e03092a6a41302ec9048150902b02ec3bf8783113e223c3b88815254f01d4003845699c30dec2044b938b22184a5c5cb8517161af45c94cdf99c2) (ReplayFast.packedGroup 6 0x3c8c2dc8a0aa09b25cc7b480c9018e023ca318fa3a09a0db47d148c5925e515c46688c51272239c4f6809928ca0b1c51c54659ed20324063808b011e3c5c1b58f3d28c73c8c2045461944616c4503545d8b7a16aaa2dc4eb0dd14c9e048808d0b5524be491892ea0d706e49934973819200ac13c89731e7f1c7c39d49c19f6e0db48354973819200ac138869f04f124bea248973125e16c44954973819602f4045808f09fa25cc46889f913ba270404c84e91e7e0b1c4ff49738b6216e446d48cd919a25cca24945a919b2314466897e92db1c74490c59b0e79163e2c793cc919b032c06480c7012202349b98f230b5616b420486fb0e7a50e420e48c59246233446294490b7225b2466d4491242517449188cd0192031ca3085b913f23c8c2048a0b07aa282c06580c9011e280c36d9098a8c327fc49185b91199517e8908748919b23442db88cca8bb16d4a2489230b622342a2dc5b112d9248e045808d289d24864919449125624842dc88be9243022c0468393124207f409b81aca8af022c0469456a8b316244f14f67858e3c72791c091011a17542d54f1d811e3c74791819f03463d9a791cf1d0116023c77f819d1e45515e10281b0a8ab0b1c35554498122023428685ac9fb300e4039464f8c9e1c121dbc2c7076e1aac7afc8650fed3c76045808f011a3c747ec81a51ebd4e6e260939a9fb71db43764f258122023428985e50b5d3c7e7928f1e9ed3031c01491d102d53c96a248f6903463c9278fcf1f1fb5514e8a38420a8a33f9c800819f1e8d4746048808d23a1513e0fe81b0a89b07f420e544b92fe26ec1c7895e9ec3022c046817102ea06b278fcf61034a3c7aa24c19d033e3c0aa23c307044a09caa22d1e123bd510e08082a506020ccaa20c301043a0a94139543f80aa0282a1ec1630a16149c2b3856909b644e2116c22b045a1c12a1dc08705d61e1a957c21d055209ca251c4c10852117c95784a2a87318142f75437898a10a4323845ea86b191c22e5433821e4822a18c08909862152a17c2f903964892a16c5f50b9950ae0eb83bd033150a63888748a84f0404a12c1d101b1508e080942183a60362a0fc4dd08d9507626784fea8370bfca0cc21f05a13ad6a0c8eb50516417aa0cc29f050a0a7474c48a5914a2242a06c06b2819505e28993b6a82b4ffc06c808d0789504e25684a91e095046375940f8eda22629c3d38708ad5036037856aa81713743ab5409820603d47855397897611f49cb845ca80f1a94917540588fa1172a01c66b04f1500635286caa7ff023c18480d8a7fb042c0878ef6a413018c90453fb80b600d29fcc62127ef1cb438253f5818a030c3aa86da8f870bac19287c324b90b2e175821505b20b2a9f9c4c90c7e11629f8c0d7018a4fbe13993ed803a02029f5c6e506514fa60ea811902d54f9e2a693e589b611b29eac4d527a948360dd920d02a94f8e0eb83bd06120ffa9f0c3bd22fd4f7e18082ab06650ce607b80a086630ce40618330a1330b1c3599098a7bb0f8c1a583bea7b713fc30753d986061022517ca2f08414f5e35b93d389de45ea9ddc59b0e8128d610593d2945f4cc43094a2b86d63e6a513c59b0c1926c609b835e92631bf41af490b8a2616a246fc113033121be35987488fa30c2420343b594560ed451a8083010e4eec498886f10ca289c3e888ad0d660b8c1da8a3511be28bc18a831f063a26c448586a108361cec1e487070e914f5621a8468a7a7184c3068421266210729e8c50d0a4d4f3e29386fb0e794f36390873ca797143429453c9868a0f129e3c50d0a59237e46f889310d24eee1da8a350112021c9dd8a2aa78b058c9e1c72f0ad928461a193be93fb1cbc1c349cd848a0d8a46fc3b5146a1c244e688df0e6e1a2451548df91be15bc2c0857b13fa28444f1c50b0a51237e46f89fd0b6e278a46fc13911be16ec4f153c18b2e149a9dfc72f02c60e1a9dec5bd0b514eee51386b30d594ee6102841ca76f06542d453b5861210129d9c61f0c3a00d29d5c50d0b4d287604480870d59264630781f5840607d406c4977863e0b8a1daca27076a278a4aac6fb0b4d0ed69d58a1d010a021c2db85bb13fa237c2ea850d0b5206544c88955076a0edc1e483410eb61ca44bb49558112021c3fb88650d5a1abc3ab86fd0e521c744bb8a2f0732242c1c9840312a94ec61a283bea75f0cfc1db53ad843e0b4a9d5c5b313c54ea60a2836290d7225443553a783c2107a9d2c7530781491e18483bd248d4e8e03288192442477491293a1801609629cfc089098a2152995c01b04954b06960864a8137079c995809aa73b0ebc1f0533582064cd27a1c0e901ba039c7a1539b8852120c9ccc459272f4b1403b539583a6040c546539380c61504447916302ad4e46177841107b14e3e01f80e70542123c03b538d85de10449c5c78710020f629c4c03f08ee11649c3d2c500e942d69c390bd091a42d29c3c477090242e29c2c3052707134c36c53818bc64dfe28985a6a6fb075408c8198a6f7031406186daa6f30dac8ef5377823e0d140cc535381fa013c9a95375838e0dc48ef53738a2617442d3537182d6153c0c4536f822607340d38198a6db124439a8696a6d7066409085a6a45f0b6410a922ea6d30ccc9b3c0d709fd4d9629b81568ccf14c42e646618cc2199c382536386060cd29b0c7290ead))) (q (ReplayFast.packedGroup 6 0x4832711c3cf2351148e0e0943287170e2c71b8e1f033e38d21c5c38b1c4a068c72b438b834a0674711403b8a461a847b78eeb00760e2c2cc90591fc2423c7b7838b073643f4887d4c112e143f67b7838b2952253c277895aa11f3bac2cc8f6f00760e2c82c83951fc326a427789b69edf52ec7754ecd802600149cc45238a4600ec77580d1019e0334036806b119652dc20389d912ce266c1e885930bde2702465c71d0e7500ee77585990075148e1c5873b221e43f201dc38b00761cec38f871d221e43f484789ca807752ac34d803b024a3bac1c585931d9a148c4fa84ef1401148e775856f0716232c27785229d9b3bac1c585930912531241bc5092345148e5068a1b0a12468c41b8522807700ec775838b29561a8434d85931d9a13bc4658a009d9b01bc0368069141a241450d84531ede0a2c71c48cb8b62287a01dc40b0716232c01d94ab071601bc036847d091218c4838403b807603a4399828b00e61ddc3d783a906ca3f82465c0cd00d601a476689bf030207f44658127128a52a41af9377298602fc0368069002e396c0d1809f1c51530e7f0838a9d9b3bac1c580d1019a01b403486310b26531476694c31d1953161c580d1019a01bc036806908e23b6474794c38bde52747f054c189de25e2a52c5b1137d3f863508fe12982241287ec06f00d2529487e84951db1529623e847b1de1442e390873a9dd7442c1c5806f00da01ac03494a51dd63f3c84490f706da11f48ce8966a98323ec2778912a2170e2ca52873d00d601bc2b580d1019e1c7c391871d0dba5304878910b0926274c4e586b713b153064b789c308f252e2a5fc187030a04dc8a854a98e463eca7f0c69b1fc252a4277897904a628a29c4c42527113f8634d8fe0a97b258c1918978a94f0344066806f00d6529c2f754b580de01ac2858568a95325c41298a1aa21f03440668721221d52864b88a1b04a62412878c06f00d601a47758e510a723b621c5c38b21e21cf2885c06f00d6442c87f85391fa943c61c594a501a202fc38f87230e3a140c87894a112e9529e2898568a94b0344066873d279a443e38e85eea213097c3ca8156a11f0344067806f00da18ec36e9109211a41ec31f908ea213442487e864121fd44263218647221d0e2e2c994a50716034406685ef21e318ec06880cf017e01bc03685030dba4214878864722115296a53838b01a2033405f806d00d2164c2f785031dca421414594a4a94301b403594a0a94f1664a5b94b5019a0e2c06885930bde52e42cc873b0e3e529ca5d8453295152ee2cc94aaa97301bc036806b1f860db483d54b78e461ceaa51c06d00d60fdc1a5838c9fc3259c12989ca9f6701b4035834307110e2e38e85990b261cec1c5875b2946527c7d983ed0d4201b47f09084a96b25c4a59c5b112d552c6037806d295f186c33a438b81a202fc281838aa95b01b4a56829d052e4062a56c06d00d23a241488e729e6f0a2c75b490185163ab21c5c71d0e7601b4035838b23123cdc7d983ed07120d0c48086a11fc152ae4df85b1138d52a650d85b113f5529e50694798b6227ba7f0cfe120b324147fac5b111fd3f8606780bf00d20a2ca3c49018d42240447d899b07362512480c06d00d23a4c037890120ed3cde8c4871d0e7601bc0368069294e41dc74986a11e6e240623b90730c6a407c14b890108a6529279bc06d00d23a4c066806b11f60e541c8829d052e266c4a29059203e0f9c20b81811fea04dc46f922b11963f840cf8f36a94f01bc035806906da393c7df8fcd0516191ca52c69b0d4224227d9c96712de529ca52806f00d23b5414586a111e50e2e38e873b00da01ac3aa838b1f6625bca5386a11f6602fc03488f3050a0a2c99e8eb0a94f259c037806d20ee5296229869b12e93ece0368fb306d60db48334fb380da01ac7cc83691f65528e036806b293e5286842836d1f91527e06880bf0a055276036806b07da0e0aa4dc01d04e14a9e3bb881708fa4a9a9c8c1bd2721526620682850651525e8f08154a92b198c382549385da47523b0c76104b15246168948f86960f02a46c42508e6115aa45c21329130bec12c548789e64be697c882e8a57007c013802d00664474295480f901e2092a42d15b08d1520e32f92aea2fb08948be4ce1861a3382a40c5e5081147a60de840f23d151fe3948758a8fb46d4138547b881a0a7c194547984f60a1419b8eb0a51f072c17e928ea8ef07040878156a8eb018c0e48786a8e710f4382547185e6097aa37c11d0ab205aaa36c1c702ad51ae26c843d094d51a61ce8c40a8cf01b4139802b01b151963928756a8c71c2c39b535d8a16413639787049f47058c3978fa2a0371ca41f6875a9f47144c2d393d50ad93da60e893fe94171c2439b498d836206bc02880a093130d24099836092e71ac430b86a8926b165c9e54933862a1baa463c5070b5922fe45f8935131a515c46385b9126524ee9ae8076926b16c4499d449131124be352906092570dac80d48eb90721512466c20b083923167dd83691f4122fe466892f28ae23144b988eb117e1cf44998934917f22fc2ca85b9125524ce7b480cb0192031c38f871d12661b7c204893b0d7a0f547dd89ff86da41ba475c97328ae3da406480c7011e27fc47082c70b361cf438e840911d60f547d149ff9416413416394490b7227fa505c3d52892) (q (ReplayFast.packedGroup 6 0x3dae1cd8b5e9ec73d8c7b5819f1e2557ee1ce8d10abf30e7c59955f787422bf2afac51b032e16a2af9c3e3083557c626684a6abdf0fdc394875a9adf15d42c08d6eabdb10d4af5c4d5094d57a61c78ca2abcf0e6c5bf4b0b96160e545f75549aa921d6aaf2c39b14ad578e3938704abc31c7c33c55df899a182aaeec97310d6570aaedc393073e2c82aecc39f163d565606a8406ab2756546a35567aace564caebc9b90726258aaeac1d70809574e1d08afeaba30e741cf8b42ab9f0e741c98c6cab9b0e5c60255cb97fe0e5c5f155b5ab6a300a0f8c1f101b1158e3958562ab9316442b155c78afe16046bf55c58afe16046bc55c38cfa518aae0c39d1a7d56fe2bf85811af556f63448736ab77186c34e866eab731adc33e91beab6f0e7468f55b5872e2f9aabcc3e72af1351634d861b1a8956ce434887f0dd156c634d8f3e9bc71c4435b87469bb7376c6f14d458e3e19ba69ecd450d6e34f26edc6b71bb556bead7839b071e2c82ad7cb3f072231daad6c39b071e2c92ad5c6b30d7a360aad4c1f70839569e17c9232ab4b1acc35e8e00ab471acc35e8ddcab431acc35e8c50ab3f15e42c18d5eab3b00d41a9888d8a2e1c12436c88d10d9566e1cc8be6ab33145c0b393c2ab2f03bc949559587360e745c64b3d87322cf2a90d521030d564e1ce9591871e25f2ab2d565128137863588de0ab1f15ec8df558d88a61922a89ca0b0e6e1c346224d89aa263622ac5c56f0e79562635991beaad70e74ab555878712101aac2c3a11611560e35b9428ab03073406c557f873a347269ace09073a34d2906c063241955f63219122aaf70e7c59e55798eba1d6c392951eaaef030c06082d1005e0662abac57d0afe15c46b9557398122fb41cb8c56aae31424960556f839a083aab6ca05072625aa92dd25b0e9155ae1c98c74aad30c2c36d556792822574ab2c3971279558e1cb8bf0aac315f42bf8c1aaabf2f7c1cb8c1aa90f03a4a43537183ba4dc296cc28b25b1486e074921aa9a31c44a6852a781d24a9aa4cc2ef293148ce1459232a8f70bbca3d53eb81de4faaa17c065285d50b625e942ca72f03a49cb555d8b1a50f28f9c0eb23e54e4e0e49392a73b0bd49ce414f85f2053a8b6c28922d949e617692788ed303a43b4529989c24a629ccc4832731556e0e2818ea6cb07249b24a2783fe289aa1ac4c928695566082941ca84f0c0ca13543983a650e29bcc1c726f10b2617a82c8a29303b48a448a781d6229a451c4c51145228626088a08b9f072c2e7489785ee225a447c067111d49861539260aa0312e4a804ce183b633829efc0fd27bd500e1879402a5db077c976533583a64cd23c9c0fd0f2553ce32994f2a577012495d5129860e44a2aa5d54b2aaa0282aabc4a7006610ec9db82d6aaab007400f955385a6035c25355518c8e1d82aa7c1950b5555360ca85a90e060f12aa5c0c3018a0b4c01984a6a61b136c98655498dfa0efaaa3c315083d55160ca950aaa870d2c1c25541862a1082a9fc6fb0e7d54f634f8f3eaa7719ec39d55398d36232aa9bc3ed28fd54d61808276902b2054000800d270d54ce10e8274aa630db4a8e4ecd9d9a096aa97c7010ce954b60738760a50b4a1412e552b86da259aa94d1e100e9549e3818388a4c301349305525868a0f02457c2a5115d548e212845aaa434cbc0c452dd85b24b72a8fc4d906161b623b0cecd0ec15476109827f04ad51c610b9470aa371794485551980ae0522a8bc7170e1a1c4c70b5515820a0404308529988fa43826c3d5132532361aa89c6b70d663602a65c72d0c3619ba87cd0f90cfa1a2c5a650f996a61a046c2488da1f22232436d0f91dce21b477650f9a99643e2a88c0b9016e095ca87c79502a9543610982f904ad542e28685a8aa13076446f55078e0a10cca82c6230069448e38491230e8d540e2169130aa03109c254849e813702d4055819f05ba010c04d54ff878a1022a7ec657269953ee17c8369240d53e60728072808f011c2438444a6c310149b083fea6a306f49a854f7812201ac1c08379236a1c1421e8034a9eb076c20346d7843a09e236ac6d501ae1b5aa79c6f90dfe0ab48da94f1860209ca8a0c2ef01de1b9c8a054ef803e119aa76d4ed13ea15e44f754ed8afe15d450654898c8e5222a60c2132981009e0688027094d53ae2298a1aa9d306ec0759208a9cf49743e4943aa9cb0d949f154e381be026aa70d16308bd537e298887aa9bb25342298952a9b70724a6cc54102a1535e9e5844aa1c34384244848f21e5438686e849521c139a67348e6d08e239aa9ccc47b27315356a0786e8a9a7008c00b859702911d9e1b8887889ef1d9c27b54d18d6e1922a67c7030dfa15b2a66c0e7050e0bb442a92090ee2000c03954cb890211f42419104a993085c8ea520385e6480a9a7c281269d50f6397943ca98f1d8c3ea54c588e63ab2a61c01108bd530613e9492a9773b7c2588e2ea91f0654a4754a38e52528aa55c0d1017e13fa802c027002e112a801d00308fa401287cd4ab0926125487c54aba1de125c8795433902e48848b09225001205429ccc4751d91468e3a185310bdd43f637f86f90ad1079647281e51371423e06780bf0665416641187b68cef0be494f46738cee1be43394fe183763bd27b7c1bb1fad3bae006845e9c6f1e3c8ef4e358e121d1a712c37105f2) (ReplayFast.packedGroup 6 0x462446584df0d36376636c83050835364eb1888c711965514350869b2d1213ec198867b2e1a0654319951b2d1a364c2db8bcd1a3a58b46b0831f09d640b26c9cd93191e2d646d38d9f067a094c38c86170d6255c2463d5451b5e5514b1881951bb23f6cb44963d045616f479f90c70b6e374464d87110c2e1d1cb29833d11521274463888aa18f589c6d3485790ae21f27edd6310d361a846ec963d2a8a5c3411585bd2d12431c2db8bcd1ba22d9418e8fdaa18f323c1c88b589bb355148638daf9bb216dc6d750c7832a5c2486396a0ae1f45d4b3995fd0c715a86b189545045616f4b86970f0b6e5a84b13d653093a589c2d6570f8b7a55145e68d931a3a0c7c7ed8f3f1ba13f6e35987472ca622b42558fdaae1b3754b85c5b71b55431eaa296310d421a6c36a95a5218e19ec11585bd0b6e2f146d58da72ca2220c3a350c789f60cc45e68d931baa3584b2884eb218d5c26aa29689ad12374ab83c6b11c095ade69d839b1701594618f831d167158c6b1895452afe552e2d89650a3075a4c0d8898d0116030c06291832666552c92a56518b66307ab18d5452afe58466188c238b6e308aabfd5452afe366e6cd9650aaff55fcb1881952c1a55142d885b32c2159ae1f396b6ac6358c40ca957f2c1a16dcb355631832a55fcb0695452c6155feabf97072a8a366e2d885b31b355c1eabf95452ca3375c2db8dacac1f135c253557faafe16c4b07422b832a08ac2d5560faafe16dcb28557faa8a55fc2d9960eaaff5514abf5705ad36503cae15703913221743255701871e34bab7fc21f2d755bf630d863881eb59cc00e81af036603d405056fb8d661ba2afec01d0066112a9fbc61b27ed2f766a785b31ac12bde57b83972bf92bde57b83a117b95be61cf8b4aadef37642c18d6aadeb0d441df56f387262c6a89ec16d22795bc6380861f2ce55bbeb778d1cac5b2d941198bccaac3558460d8c4d0afa30e2ab0d6f12ac258b2b78cc150b0230c2b77c58319f95bb6b7596bdad7a0e3c1c88b40add70e741cf839316215a4e0639692adcf0e741cf8b34adbf135c2f756db80d201ac0c3559f811a00841e15575adbe55d4acf96daadcb009411782cf01b15b7eb7396e52dbd5ba60d793e903055b9e6e28dd70af63582b72c5750b0235b2b71c4670ce55b86035806903095b7e6be85731be55b761c98970adb737342bb8d68adb31c24387870b19795ae62cc9681ad0214a2aa2d6b90a1a55140ca85ad2daf135cb5756d58af2304ab69c6170d621aaab68c6750cde09a436d54d589d653529e9c6b30e2a4f4a585cb0b18155b3eb6786890d162beab67cb090d1e3062b66c689182d5b2e60a86891895593eb278c0cad931acc89143c387820f0c0478352ad8f023404783c2ad8b0314a1f435386a20d4c01a56c3811a022c0d956c18c3e08bab5bc3c30782023c37e96b6ad7f13bc88d56bd96460e6c63c56bb85fe0b4ab5cc50d2cdd5ade1f3918307860c2c3ac56b587ce1d6ab59c39313015ac62d98dbaad5f10bc25356ad8d6638d2b55c3510c3e1c12b54c5990e815a9e33d8f3ead4b1a6c8a95245827249127a7c72d04d6186c34e8670895f12cc2578f4ead470f8caa156a19e7e369ab4fc4d30a055a761f1944cad371adc33e86e8ad33580c1c9839d18e15a5e33a86712d2b1374233569381a6077c8c156918446092ab47c69f22a55a361a583f707815a2e1a583f7077d5a262db8da8ad0f1a8439f422b84565532b3fc4ef0e221adc33f85bf22f52ade55b967ead0b0f8c20e568382f61072b40c6fb2361591626c8756aaf355e4b224ab78b6a16cc55b567f9b5216ec5694cb5996a0e3c69d567d8e5a59ee3118704ac07580c69c567980a259de07b809eaceb0e845805673878a0f04b38c30905a5558eab18c0cacdf04e4296566d86964d7251ac597146959ae1c98c8eacd316d44725667827a00d2b32c72b0e09598e62696618b6a29c255dd65f157616cc56b565f8b7616d46d6565d952a343c2dd8a9a952b16cc2da8a94acb7596c6d785bb15b1596e2d985b515795966b2c8c230b7629a2b2cc5b30b6a298ab2bc50d00b6015c29651d98d7a554c8ec9428acab0d2c3918704aca7554c8ec87478d7a1c443a35651873a343ab05c26b2c15593e1d08b0cac9b1c84382564b8a823c3ab24c5b71575591e2db8bc6ac8b0f9caa456438b6e2adab20c59b2b0d58fe4208818ac7b0d2c9ee83e30e4645f41c2563b803a4932b1cc5bf0e8d58de1ce8a88ac6b226442e8648ac67185c35e958cac630e4c64d562f8b6a30c2b16c583182158ae2da8dd8ac530e3c54556278df61ceab12c34b2c471cb41c456218b4a1c12b0fc5b115ad58762d88a68ac371cbc0b18566ac330c2c1df56178e3a1d5ab0ac5bb183d584e2db8a94ac230e4c646560f873a342aac3c20b0c19555e37e873aa8e710eca3955558e5a19baaa9c6170d7a1aa2115d5532aaa552c8be80912aae06540d880d701aa12948ad85a90366460c11586fb02da07f4ac3560d86960f8c1e0560b8e5a550ab04c6fb0b51554e01780312aa52ac6b039609156216cc56056098b6a16ec6c956078b6e16c42dc8ab2ac0b2b242dd8d9aabd3342c2dd8a96ab9f572c61c95e91a49572eae795caac070e3c6595601873e2ce2af3c39d2bcd34c63868d30abff0e3c64a55fd87322be2abdc39d2af5)))) (q (q (ReplayFast.packedGroup 6 0x1c246fb57c78cd21c12be2c20503695f0e2d385ad2702076406c4bdd97ba16c42db8d52af831cb433a57bf84021082babc4492ead47468e8977b00695e26bc48d4caf7b0d2cb294d578e5e355a6fcd5171bf104c61248130af77069ca9281d10fa15ee668385731a5d3dae7b58c2aa38313848e055f9abf22ff2a2ac61728a95ede12597b5843a594ab73d6e72bcd5ece1a193f8af630b1c170572dae5a15d42c08cfeaf5f174448557ad95f6160c58157078a165c1abd5c13912695e5e2298dfe8933207424c574d888e143c29651a7811a023c1e24dafae9a36ba84ac0912f2d40a609b91a69e8316c45b64f2f9e5e42547a282dd205d3cbe79782d905be3d02797cf2f05b640a2bd4d76120995e9e5d985b117695e9626885eeaf4702f4064832eaf4302fc067832ead7b064cb5e579f85fe0b52826c51320995b8eb9596e2af33035cbcc579d85fe0b42bcdc2c70761546e060951aa4bf034c92f5799818a0cba20fc1fd083d0b5e10f82d6a65700bc9955797885e00d2bcac39f168d200e4028802af270544004885498ab31545d054a7828a14b4381835ea7af5e0444693d6887f1c0c380843e9bef545c6fb540da94e5032bc8c1632ca627f4bc7c30d04e55b7eb6f85acaf1b136c234578b8a82148abc4ccf907963312bc3c3992f0b2cd42d88b38af072c5c2d88b1aaf030d0c826577f87420e5c59250bb9d6242dc23b90baaef7146c0c9977b2efb583c2d6577b8b4e16a4253819322b55de60c885a8aeef16c45a54131a25a5d9c09857458e5a5d843825737ae8a5cda62fc3cf18bd5dd61cd8b52aee7218c355575d885a5d9a597cb25165e0f2c5a14b0faeba2c3c58856e78b62574ab3ad67518020e7c59b55d3adce574c5ff5771a15e40d416c9096aedf0474382576d818603042024c5597f20b1c62a413182620d7a446c72f11195dae572839d15d15da62bf8bbcaecf0d1c1a48034aeaf111cbab5761869a5d82bb2c06d019e5baa5e0cbc117ae15f45e7576383ba061abb0c34f00695d7e75685411c8d5d761e883d5164d5d6e1878272aeb342ac86d83af1fd9533603294ccaceb0e74b3a5757828a2622b9bccd307aa31e24c4c98906c20d1c01a55e7abce5cdaba6c5b10b663672b27ca090ae22862ae8d64f2ba22e541cd8d4cadef1cbc28b834f0e095bbeab0839d2ddd571eba695c72ded5d560b1961b0ad614542345747ae8e3492ba9c16307055d4609b8362ae9f1c0c1c256efadde341c692857d1a715bbeb7785810afe3402ba6cd911bda15f4708574b83fe184266bc58119ad5d2627584989ffb10342078ffc902b019c40a574796d60e6c61c574587a20f3c63347e78fce22aa75aceb505460a7c1468e88ae2b1c24b8a57438d361c7c33a41f183f607c2ba0c68d1a0d5cfe68b85b71a49593eb278c5aab5b43e45a88d830d0a3632586cb0d2b5a2d0ab9ecbf107322c32b9dc33f067a318ab9cc113036158061cf8b3eabcf579cb008d38ae6f313458183a118055cd61e79582add701ac066840507055af628d85a89bf31c2c6fc4b0b8d1a306a57bcaf72d7a2c2ab44d6891a4d2bdeb758af6ae675acc4b0573180a60282b97c519094d5c7eb8f8d229b9337242c08575177d37265e5857b177935be6b78d650af63722b96ccfd0af6346ab95c72b0ce15ca61c98c7c9a63282c39b839d1a6137f6384870d1bf95c9e9f481ae9bef1c446fb5725818603042035593ab263152b91c1ff0c255c8637e873c887f10fc1a9556b885a11aa5f5d56b072e0e745f5556baad6301ab8fc39d186d5c7611e835ca8231acca088a0aae37348c1cb8ca0ae3317549db558d8d625632b8bcd2718760e3c65254178ba2505ab88d71112b95c56389871519555506aa086eaae27166c3095711ab2226e2b87c6e72459494609c9250aa0b1884a82570dacfa00d2b84cc3d0af630522a2c83f0a895c1e3959506ade320d43d648eb82960e0a121c8eb112108f611e824300695a8659a8397162d5a4e58683931649558eab18393073a31eab44c39d187559ae62d8d4d071e3312affd5ff1a2d594e39791acac07580c62655ffabfe30aaa73c2eb29cd58c607786e505e248b2b16c2c305c1517ea2f887cac4f1c0c97741b38e3a06cc0d8817b0e795696ad297071c1d578e2d88de6aa8b16c461d52ef8272166429451958c2e1c6435882530c95439603792ee9e9710e42374c918886439c87284ad1e95308e1c78b3881eb551407a8195184646546488c30a32b03d4aa291952a95308e2d8919501ea308aabfc71b0a8955c606285eeaa37035427e53d78a2a44b29e9c3971961465e1d08b14a30709148ae51758a2a578a816c31d1416503c3784fdb848a18e26d8c31d0dd5355e28a870499230d148ba915c84570504124836081eb55141aa957f01ea065411548c78b7e378a115d5571fb503d6b1880f52c7a231caa2867b0d360654b35822b0b7a16cc6488d570b622f746ce93d31919355e2d88d98992336f46ab8db11b72324438a93d681eb58c407a88cb2c62551446386a10c6613ec19885b30b622f745ab8d0b1b322f0c2778233063640b2863c5bd0ad93f6eb78970e81eb58c40ca822b01ea5a4c3e887030dfa16b426b91970bdd1f461e287d10781364e18f86ea81eb0654115963106961c8c8c1873d02f603d2463d631118e1c746c983e72d6a) (q (ReplayFast.packedGroup 6 0x1ac034957d12a61cb449e94eb0a7a3944ac796dd89062512ac7c93d1f122292abec6472af953ae7c491a906da1512a58c5bf12c152863a9906586d641928fac0e503ce48e403a51cb88ee43a27ddc9c30b7e27627cac06f00da01ac7dd8f950c8e3ec287fc7f307653e9e20b82be804f1f9437d8fa701a203342f78026a0ff28fc2df8a149f4f15b438e87250e5228544ea8a2d12fa114c7d294b90ea65134b344fa58df616f4013c0270b4d3e764b785bf13013e26036806b144b0dac1b48f9c8fcb15b439087e5144a4644b344a258fca1cbc512856d072646447adc5b5118528962b69191144316d446049058046005c4824a1f872625d250dc1fd030d1f96390856d0fca28362d88a048fcb1f944e3c56d129f16c44a447e58ada1cbc3efc393296515b6a758a210fbe28343f2894f0ada1cbcb6e456da9d628842b687e5129e1c0c036806b07125b72482c187030a07f40a4456da9d6288450f890514361f7c506806f00d615a42b6856f0b7a570c44891211bc628944b8c72700de01ac2898970935316f445249718bca15b2482d07f120a1a743ef8a0d0e5652c23efd07f120a25c44a7806d00d222e43ef8a1b20fe1a7448249718fbe286ca758a2100de01b40358f5b12e21cb41ce838313ea26a41e497c10cf2527433d86af144a563c4e34f5ba9d60e4c51049f580da01ac4c5c7010df20e223efc7e50fbe253a3f2c7e53015235e122934a8fbf1f944b8806d00d60e0c1e487df29d6288429880d1019a0e744d4949d144a17bc50f863b01a2033c03786b72b721b7429b853921fd1f963f294eb14420e4c4a7975113ea0d8a3f2d4eb144241fc4828393048a253a3efd81329d62884036806b0fca235c4a78393073a25c44d4838307da0f8c1e48a2513160cfc3ef867b0c86286c39694b08fbf1f7c2b7981329d62884386806f00da1cdc45291bf112214ec35786470dee286c30a980c91af1f7c83f890511ae05ec4e648d78fbe53ac298806b00d2060409f859c9173091415e47e58fbe53ac510806b00d21f941c98397129e26a445c8fa5030122e606680bf00de01ac011801702f607f47ad919311ae06647c0809f03463c623f2c06f00d601a472598130a6253ac51088b901a20334036805f12e20e0c3f281811eb646844a7839d13520fb420b8a250bde3e9c7e180e705da47d42e285c723951f96036806b12e20e0c3ef94eb144201bc0bd8f890fca0e744a78fa5826e27d609f980e8fcb01bc03580691c9603944b898130a6241fc45c80d1019a017c4d483ed07c628942f78fc3037e17140f687a70f461dd491d885524ee4ad41768f8f1f4a506c7d347dfa9d62884037806b0fbe3f042bd89c68fbf01ac0348187030a1f7c4fa87e5026e52823f2d4eb1442008c00b894f02920e740fe89a88fbf01ac0348185024a061ca758a21027e04e44a791512dba53ac510870d20fe2414036806b00d20e0c1f683e30792105c512898b057e0ae419f867b04620d643ef87e5224222743a585351415604e035806f00da3e5c0348e4301a202fc4e3847d0a063e62a75c03b0b7a01bc03589c729d6605450687210a2615b2a75d4eb00de01b403580691c863e5c24198131f3d60564e394eb007641fc482806f00da1504ba186a11436605483e54eba0fe2414a758971302f1a84a5b54eb86da605c06880bf0a06271cc09806f00d221b42c98a0d2e8653aac0bd07f120a604c037806b1f8a54f44e38a1b302b19fc50f5813a0fe1a84482580b92e20d0c8d2918b301d41fe83f894f30160e7cba18a20b0231cb47d9507fb01641fcba18a21302219541cc8fb312e16046c0597431442186c037806d2f820e644b857438c3601bc0369742b01741fcaf0c0d1019e1b6283fca1f00da01acc05907f14420e7c1cc894f12e20d0c8c58383293a594c7d994ed0792289439695b9143541fe037806d00d641fcaf0871f0e021cf41c489710722253c2cc89b1301f27d4a50c5b911ad41fe01d85bd2c2e2894037806d00d6286c35b94a11f4241fc2a091991419528601d85bd04f601bc036806b00d2528414587230712395476e87030a824f0c506580bb01626a2c06c72d0cf1602e1d0839b072a28844a794a912e1602629894ed140a15c45105807861608b4a4858058cd65d6a953c4bb254d4fae17893eaa73b070c9ce527986da49e2c01c7231241478e17e91e29c4b0194712538d837a4e32c00c305066950ce0319432aa1b0da4a8657ff85de1e1c3ed947aa47b191c91e9488affb122401f8074a70f1eec3bb8073000a096243dd2a708fa458443d801100064e1a291c0850a455fee026919aaff304142104c9f88324e143ae4a85950a16e464f57f780b2112abfac10324855fce10697e6afe3165c29457ef89b25fb69b585aaafd75f9c3ac875b083a106cbf4c30528455f9e1f883ef01b15f962cb9586afc7175430757e186561062befcd6f0ba25716ae28d650b06374a452c8a514155f7606980d50db55f6e04680910b595f660b385692f1a159abebd761111949560468091018e4954993561b82c627f6b0d870313f95f563e682e6afa71bec37e8122ab3f023404780c701924cccacf57d18c365f3e396826b2d2d03ce07980a0af9b5d94ab357b982fe06d2800d7b91a493ff67fe90af08264002b4cd6992b695f2e4368bdcaf931c0437c83869bef) (ReplayFast.packedGroup 6 0x34406685ef004e15b4067806d00d60dbc46e839d07261bdc1cf856d00da01ac03488e9070625640c081fd10cd25661e4856d0ade16fc452867b00da01ac034818103fa105c15f893d8b6a22ea474c39300d601a40c081fd1eb52376036806b00d225842df8959114a19ec46e88e913ea24f41cc89c111de3e9c0c048dd80da01ac46e436f8fca14f40d580d1019a17bc013856d06de25842df895913a523764a088dd072e0e2449e49d392c215bc2df88a512d32514344895a92b301b40358f8891d316fc037806d24922294455867b112a19d44a991ab12892376067806d12820e5c49e834b2dd51bde4b186f72dd50dbe2b6836f1db204e4433c5b511d10dbe1c9836f296604e47ad436f8b7e15bc037806d00d60e0c4fa83c924922294455867b112a19d44338a2923560dba433c56f0d120dba3f2c53d0356009c4a6873301a203342f7806d00d616741ce8393134625bc1c488670e0616a229ec53d142a15b40d5859928f114f62b6853d0fca00ec2d88a05027259a23f2c1ab0ada16fc83f85991ca114f6013856d00d601a40c0853d0fca07f4b3447e580da01acb8897cd0def0d2c1c4453d835615b401d85990b7e39420d5c06b00d2061429e81ab1432009c2b686f70af246c451f46f78a7a06ac4b080d1019a17bc013806d00d61bdc01d90891f9e28fc1b6839d130226f41c496a30e06256237bc0d1019a17bc28685a90ada02fc036806b00d2008c09c81870332083c8d896a3147e0e4c7ce453d9db206ae06880cd0bde15b401180170a7a052437b85bf21e200ecc04806b1f9e01b48448069030e0a2c1b681a703563fac7ab80dd00724a2a37bc023002e14f40a4856d004e253446e87e500d601a437b48dd80d601a401d8a150def0e7450d89a28a7b034406685ef12d21bdc01d850d0b5215b429e8fc3007615b40cd88dd0aee275246ec03b00da01ac8448fcf019a02fc035806906da061c4be8867041d14f6389806f00da01ac2bc90f721123f3c29e94eb0b6a01b4844806f21ee55f428685a9019a01ac011918f03322374b1288c28def00ec50a850d129a1bdc2d44999873a268a4b4c50d01a203342f785a90ada009c2df894d2362285437bc39d0dee268a3f2c73d20fd009e37d899913a64bbc4cc87210e3a00ec2b687231f3a1f94013873312d2593c2df8ee493a7009c4e94999804e26644e9d1510fca15bcb6d49998ada1f944cc857f004e1bec7d289d32322267a7d2c56f231e53b24e9c56d0fca26642bf872f072e46444b54999804e1f942b7806b00d226648a8818693331f9437d89d30ade463cc0449878dfa1bec0ca93a5276d1f963f2898700762574013896913323e9429887e5130e00ec7e4859d1faa009c3f289871f4a034429880cd0bde00ec2b6806f00d601a483d900b0fbe079283dc98701a23e9429880cd0bde009c01d86fb017e083c9db97cc9fab009c3f289871f4a00ecb8889d50e5a114c5164fc9807615b437d85b1140a16d47e1d18f11c93e963f289870076274a4c3c0270fca25a42b6898713a61c7439187211f3a3b961c7894c93a7009c4b4895d142a1cbcac84987804e1f944b4856d0a62261c4ae907f13331ca4ac849878ada16fc01387e512d21c743918961071e26024b4c56d137200ec38e8721137a16fc4d147e5804e25a44a087e50ada1ccc4c389a30b7e26f439495d6930f1cbcaeb4969873a1f942b680272aca1cbc39494b112991f96013806d00d61f941ce8397127a1cb4394838312a625841e488a50d0625123f2c06d00d625041c989630e5a1ca41c189af137a0f244528683133518f6264821324790dbe4e595b913a5009e1b7856d004e1f947e1863d0af253b437bc8670ded18f67e1896906de009c31e898710ce5aca4c3c0d10fca03344b485ef1f4a0dbc01387330e0e261c398839312ce266477288a4933301bc0368967133219cc35791231dcb1a244bc499992ce034405f806d00d601a433d873712f2140c88788991f924214772876d038e49e437849878c7a3f0c433c0cd00d601a40118fb707c606643fac1fd0fbf04e40c0463d9f86062c3f289691f4a0dbc2b680270e0e18f43ef8fb707920f8c3a588a90fe645a42d889868c7b2864504863d1f6e5aca31ec5090e0e0f24b59872d07c628cc4cc833f22d21fd444a883d10ce1cdc31e85429f8703443f280cd12d217bcb044fb780da01ac1c149698ada009c4b4836e919f16c42da88ce92d31ca41c985b312d1287e37d95790b4d19163228a1e9db315b4728c5b1141125660358069030a061c9b785a88def0e4c4b74645a3560e4c4b3436f8ada009c3f286fb129a15e4728872512a60dbc2de85a7093a256caee895886df3944394893d004e15b43f2806f00da01ac1b7864520f652847cb46458fca394439294dd12890dbe394893d0e4a254c4a685790e0e01ac76c86470c861cdc448836f06da3f543a883691f6d0dbe39289530c8a1ca449e87071f8614f41b786f69f871d4c3a7872512a6191c394893d00da01ac4624ed98e5224f4037806b29721d4c1b683691f6139462b687e5129a034406685ef12c216fc728806d00de41ec0348ed900d63f0c205802506da0a2c49e92f3070642841f1917e9ca315b43f2894d12c216fc06880cd0bde009c2bc806d00d601a47288e972dba22947c4c3c91f120e0c49e4e518e0e))) (q (ReplayFast.packedGroup 6 0x406ca9b841d08365ace26f97e8ab1b19fcac656af80c2018c0338e4aa98f07040dc8e3e846b039c1758215007a0b641498325298e08d2948d20f05264a42b56c50b2d371cbc0b185688e97585c99891888a8b1c4c2a2874aa493142438992490b7e15c42a2480f884e12844078444ac9f0124079561ba8b21624b05c0590a4d581e1ea83410761577eb1083c4abbb137c9d341178226045c2d455b386d2548aac8c08f06165fd2ac7c1a5033a3c6aa91c2f904b9487e12e921f2a4555f637d974eaaf3190c569526b8c860be49354cd19a8633441ea8c72aacb0c34138555189925542aa0c6d50db2137c3ad552d86160b4282fc4cf08d940c6818829f05320a3480c5031a06209fc148905ea06340c41429024a9db09ac15d54ebafce1d6aa5cc60b020618327aecf5d1df952ce15590889b93372449c54a181fe44c4016801f01b202041f497e09ecb1324a504f5d9eba067c7b254b19e0a3bf478384c9042652862128473247951e60269690a8531a944e8520f807a483a9dec2a100f54ede01e8074a74f0c4436d53a58f521f629c5c287270d1146033845110a94dfe240905aa6b308b416853058cb209ca964c2db05d60c92948d2730649495e91c8072a41f0a4c03951ef8f5207b28ecc10509fd473e1e493a6a39b00e403a51c58182035427f517f823a05aa8a8c4cd2d5d443e24e85a6a1e307640cc50a180b6111c01a508986f61062842c2f1239a4faa3e1c21505b21f0a83fc0fd084141ee0dd925723bd419604382eb05b2473a805c2eb06513fae10982589f170da47c54fd5808602727e7c36d20c93f26026824a9f870e541c88c029f4f089418382709f4b03f418083369f3b135421a846e9f130d0c02b835e95a74e8c22c8ac1801a004c8ea4ab389961b3a547c5d50b5129a61878276943b174caef85a691b32364635839d17c123661cb839317f923560b18186910f1eb4bb0965289eb12e427a4849848a555c1ae484784d203623e3d767006a04b41af47ad8c42118c33a44af8e5212ba324c3432f6a5e42257c34323420fb48e28386887b1bfc2d485ad087a583a052ca5115360294257864915ae2b545598ad315a21eb418a86b70d4252dc39d874115021bf4255942907920f5420e8a8f02fe0efc88c82bc895722a445688690eda25cc25586ec8f5b1084350874102fe0b02324c4af15a22a6c56a8ad31566192418a841b0792560c8ec88ad0eda12acb4d46498c2e19f435b87110dd6504443f888110fa21a442d912112e619246f1849d0a6a16f49bf8acc896704fc1b144af94a22a6ca9e8ad70e86029430d869d06422a041c98a6906c604fcb038ac088571bf41ae432184d61cb419040a595361d0c1228a69014a54f456b8393150209ac396869d0c5a0c86be0867109ba1b6c18283e90835029656a8ad10e861adc19083c92b0622a4123863710d22b4c36a8ab3014a12bc4b943218d6e2a6c1228a6908360c5452d842b15ae0c8433e8a8f09660b1c569442b88360cac159842b0e762a3c37e83bf047e0b4a299c1f7083110aea9e8ad10d6e0c5415994b715020f54ac188ad15561db433f86ea86432a6c1d5839315020f8c9ee834b05862b54b058ad10d6e19f49df8acd096619f435b88d911aa296c18b83210a665a6c21595b92246072c25e938a8ed7447429345339502236446a888110fa225489095c32b06378c2b785bd0396586c1ec8acd0ffe171405d44b384621bac43f87cd05c2296a215c57b15550c660fb83eb0831086642e88ac81e3185c359870907421dac7c4886f2d5a0864375887f1102221c434885b143a25cc35586490c960a2c17a81cb0a6a10a403384c30be617244248847101a213c910882301761eb4460849f09e216ec25981eb01e1086638486b30c2e1dac43796ad03963e241d08399063a0c64142864b10b2216c434888112e61aacb4d84c30bea086496085330856172442388230956127a10cc3ad04321f1c92e4f898c2e1acc38494110e6e0a14b814f5b8d661c2420e83c910de22b43b695408d5356cc3544f5780b64252772c2ed2a592c365868ee507220e6c63d4ee5981a0e545f84c53997635041c78c529db307340468103241d39460e68198951b03bc9644a2983a247ba510c0612521286e32f9138941b0a9c4e9c21d04e1011e2548046938f0db49ac49b3a232491c33687569333131ca46495b897614e4a46494f81fe01a40ef8a8c91d3023c18380d891831304214845690cf072498247f581fe180c8a5453d8a7a1fd42b685b313d514f60d5853d0fea219c460856d00da01ac2bc870d073a0e4c474896329460e0c4c183c9133626dcade88930fe6253c98849598eaa16a24a7c927058e26ca474d49d0fca3d6a433ca1510ce0e4ca4e896e91831fd429e856d00d601a401180170b3a061c0c2814903fa230446ec5b1133d23061ce8a0c90cf266450a47f58ada06ac29e914f0b3216c4465886712d652744cf839b0fe9219e1c887f58d4223fa29ec1ab0fbe25248d9856d0fbe252429e956714421f9603580690fe91f7e2d8856c8def094c326453d8ada06ac29e895b128a25344ae870d0ada15e40d594a3127e009c036806b07120cec3818383079201a4ade84ef1126226c3f988530766062c4e393bd0b6a180446081e10fbd14f68a78599129d0dbe073807683571f9429e81ab0ade) (q (ReplayFast.packedGroup 6 0x4e544a78ef91c3e49ec03b825d0ef20d943ed923f080d5f7e21a8f0f0dc6190414482ed04b21efc428869722625ed42aa8f0d0a525f7a93dd23b0fae49eac37c641051261b404380851dfe3bdc1de91d2b0db0bb48ea96718422085cb388efeb0d73be40dc81bf30cf617c787493b8002002c49d547b8c76074c26d806f0cd6195c77e8f1105da0a24010947b272a036478580fb1c3e1254c3498671e1161a604484b92551619e26d81d300de195c788802128f6036407d8e1f0cd63bf48ac855d30cb49e477a547b8cae3c443358efd051218ec188830b1e063bfc901923b0fae453478586e728f5618e077914d1e154a7e94f8ef4b0c306e4c2fc5a31ded617625d985d10e6488422c84232c1d617626b809100da06dc17886e509761b343a185a31dee070c0dc81c11e063be477a830d06f6036410394f4a347191ca1a91a30d9961463a185eea527003417886e501de12ec0338789252620d4c28585b853e1b94077847b0976616cc29c82f30a5616e372863f08f6218434958599e021b9413d80ef08fa6154788985910321de49f9800700ed616631f985790821a4ac2ac2f101de09ec23e95511dfa1b9425d82a91df600f403b877b106a614e54698518b6613e231ec2f10dca09ec07782af056a3bf477d86470c7a522c23c923b1e1a1f5c0bf86278652104c77c4451810a076c03586271c3e05dc0b98f0d1df211e4239847f03723c2c7828f1101fe4b843b784d126a64ffc77d827b055e3c0477f82d91dfa0bb407591f3240611443e9462783b601c4240847708fa120c7868f051e163c440ba854f09a2180c9b885ef023604743a986270e09613e2198034b09b451cc25c27f1df5612617e84bf08ce11a4298855d0aa618ec7878f0d0e8a072cc23c6cd285a203443a584582e63be2c21c0210dc21b8c7858f0106062212c20c647084a132422f4655897e03a414e86e5268201ea327c6550c9d60fe09c88deb07b14a48c788de99eb33d4765847d21cd33d623884771dc533466688cf5079632f2632ccd107a20f3c632583b8aa2152438257898aaa156c8da4f799ef209dab9bd7372f1160e607281e69ef31b5c160416982d21cbc2b344b1b06e3de42588f0ab06f12d42548f08a5f303a497c84f4af631374c02866b006611babd7c1bb2ee714e40aa56c7897617fc23c84f8ad87007c23456a7a3e21dc493b5401895213d4352882d10461282812c28b00f53d8e02c814889eb12a427a4f1d8426053a62fc04f01012896265916e941f0bdca004a03a41250cc008845693f327e481282a31ce527e614b82991d31270651289c093e30f140eb83be93d30a0c1478e8493bf16c42da8a4c93bb495406c49cf823e06624d6c3d118bd267623e84711d9d252e2dc85bb1b2923c61ce88f0928f251c1ce899c91db23b44a549a1828a5b0a49bc6db2995236e1ce89ac804300844f494490b6e280a010d4490042236c4fc85b313b9236e2d885b713bd234e46985750afe283a469c9f10af227e2010c0210cfa1a2406580c90122023433d8f232f5e1b6c2d6843d0df6032c01689cf08ce19ba468d44911a202342ba857f11a65ebc46d48ed873a2682093c1271ec522f6045808d035a22f44768f67121d238e045808d035a238c49b8f1ca7930324063840927910086a248020a8c3032c016846680435b1c0109460a4ab032c92a4021804200b4014801900565a9ca4256d191961b6aacfc02d0032567ab63c021019600b4233808d2f5d555e51b88beaa771bf4380866ea8975ec416397730f95438613582be92ff19ec24190e089570fb420d40218956008433d94b7146228f433f89d68347068c79044ab804219ec30d97c104d652dc48d8a3d0d1a275a1e1c91b12be0e6c4dd40218cf60084255953b2896186c06580c9018e023c015808d2d8e0f9c1e194ff12fe4932a9dc8bf2897032405e8334895712ac01049ed819202f419944ab819202f433d8335062a023c04693c9306e22fc1e483c52aae28e45208a31147a1af4ac184ab13d9008606480c7011e0234010983528960f9ca7f87032fb5512e33d9835146e032406384071196512a4bfc6fd2da10f0e06480c7011e0234a57952f0e4a53fa010d53b147225fc010802d0032023c04693c9137624e451e83c3063e265c1e582c7212560de1f388beb06b032406388bf07fd54be37e952eb0671d040be89310e7554ee048808d2a761bec2d65831817a4cfa8d3c34b234d59ee74386a51d35587e9108458a7935b1c45f4a37811e02349e44993921e23b416388f4926f24dc51b82c7132543c6392967a959316b487885a6952f34742da8a968bf7587c56445f38be617ec8bd5257a4ae07bac17c5d30c1d60b653185b714c960ae1568678b05317e40df81ec9baf16d46eb582797fe16c46015825988213bc6095823871e3222acdc39f2b356086109828104b5607e07c84cd09fd6076102860cad474fa4b51937c814b029456c581b856e1082c0ccc11073a33f2c0ac77100e5604e962807890172044405580f81d25ff2c06d64f0311602e0fc81df0c19602656b81271bad5fa62e8860cafc316045a4508581de42121c6c72d07195f5e33c974f06ea1c12be6c271044e0d72bdac54d22b15d3e186947cae23143429495098b5a54242d35703845a0b4ab75c34706b942e624490b8adbb5f5c01a56db87da) (ReplayFast.packedGroup 6 0x455cb255863843a0a9c13954c38522530aa88c4c730c63c3aa61d4c31dfa6264a8882e9015602d405c82eb05de0bc40aa8eff1e063c4c8b082250eee483c70f94d71e1611e4460845d1e1218ec26c827926060fdc8945899902e206c8b0877b28ee5ebc0a981551dee3be400180a9038e072404680731e063c3c70f830d15de253c78898978d223c2aa88d4c31dfa544470f80e70902483c3b8878f02a6055400880b708ad5446a8884bb08f203bc22b800d241a3be457784551e2154460368f0b29ae02dc26484c1098e05547898f091e1e1e5c187809130c620043ed87ef272a3c0c77c840d07be229c1d4921d0e1245eaa6bc56f291a3c14027876f055e3c4423f84570846535aa61c2ed06da530c109951d1e2654443dd87bf23e2458440d877128ee5ebc0a981551dee3be400880030152071c0e4808d08ae01cc7818f0f30aa387c188894f1e15624e5778efd01f605fc62f8f0d1e0a0bb4142836d31263bec9708f0b12b6205c40c916123ba054c0078256b1270db4109951d2a221efc40d948c95df60dc78980fb00d211341878659055e511c1398277255e05fc77f802b069a3bec786817305b23bd4148853915de15ac8ab93beb06f62240b98ef531263c04a618efd055e62240b98ef531263c04a618efd02fe3c3426480fb18be3c14239948d102e48848b0882f306e0d941b58f03061a526ac4ac3ab081160de034815302aa4ff40db81c7039202347818f0f061a253c06c8f0b09ae60dc54654c385e21324c3c864706da09743dd87bf22c2206ca618152b127622426493531e0a05fc786948d102e20648b091dd31263bf417d864706da097c0078152b1270adc07d989306ca58eac49c155038e3c0c20b8fa4b1234a94c47cefd309a52c2c45c8c1311361cc29c9292b0bb03ec03492d501b23bd40e9964aa28303a403b4691a526115601080fb30aa01a425d80670d2200342148f09311e617426c98890c86115477e830f01b206dc0e981d11e1e3c0c2fa91411e02622c3cc87351086161ac44d85509766222c47d85509763c4c31f988f3113622422e588fb0b63c04370863f0d22004440b881922c221049b6828d053205cc77e8efb1dea22bc29c988d86ca054a348d855311a3c4c31f93f30dc2206442087350d216236c2a84bb30ba115cc44c53930e5617601080fb30aa01a425d8817103248848b091dd105e6224c458f0130ba621ac45c0fb00d20c14b59942701b24b547878f03039a3bd49fe836b10cd622640b87ed30aa137c78785350bea1cd42c3588781de1b9c27c585d8bea3c3c0e980d905d20c2c1878eff1dfa085c321828904b1615623e84791c3e4a4e0bf8f0c8c7b18f4c2a8e1e84fb0b6413e83268b8311f42648877252a11749498f090b826174787549ba9360202c42c63f1e0a11d49f9963f0d2558ee155963b0101620e1518078904b18fc21486a51142128c41285410a6a488477a8f0d27e6120c0bb8e1eb1034564783587fa3ee3bda2d2c365082e3be42d281bb27fa477aaeac42718be3c1293dd4c91dfe023c93d8e1f0816104c780830301fa575477b8085240e47541b682131dea3bec9a282b12f31575607e830329923bfc034824d011a075c06c83bd27c657541b2920701120ed478486d109aa19cc15b8336a993021ca64527b80ca49ecc3d8873010e021420583651dfe4f8c77b584f80b606dc0df81bd037606e47878f031dea3bdc26886030a9e01ac04681190bde4fa43a985a106ee088cc27587ba70e1ea491981e71dea066c43983691e0649ec04380851dfe3bdc08c942aa4f721548ea8771000a53e291ec08701123bfc78484cd27fd21ce12e920723e20004c0a4313b0f20bec32384c90d5e093422692e11e2219cc1da831308fe3c340bf81771df23bd407581bb06da481a189d2e11e221b8cc3c864709920c4c0758ef902fe3c3439a869710be20448f8987a86274b8478886e305f61324323987930fa21cc36687d701fe01a418a8ad3065206dc1e98f0324f659c4787923d09a210a49ff83131e1161e6144827d050e3c4477d8e1f30a64b847855853850a1b9407784c930f2614cc3ec6470992488491d987b88b2004ca445879b0b63c44c378e1f05f6191c23c91451e1a03ec0bb8ef91dea104c1b693eb22d60972c37c0ef05f60a1c8d1c47d2aa10c4e7808eff05e60c4c70f80e72aa211dc8a88f04862713347808eff05e6085c323825924761f5c3df880509921abc126809100d203fc9708f110dc61b348d18f030626229c3a280d91df2074c78751a39036191c26491a31e1e611477c817f1e1a14d423f845cb08b03ac0df986ea3471b8c26682f303be61148d198611df1468e402881b0992181c0bf91a308fe3c32438c27d05b221c2c3bc4d130eb03fc27f5863898212ec7848f0b0122253ac22c6430512021cc2d84c930da3c2c07584d11df2181c940523fa47e61bc07598631df148fe371864105120bb4c228ef70372070491f587382e63bd2c22d8451dfe480c3df88050d921a94c38c5a31e11611626d81df00d20c249ff83bd01f6168477c81bb1dea15749f4837f26b11b1e05486410512480c3df88050d8e5f7e35295ed1e1149ee265986f039206fc91fd8451de91b1e371864105120084176931d0d8e132425f84cb098a1d0c7838f0b1e1e3c2403781df2fbe001410b8eff0612))))) (q (q (q (ReplayFast.packedGroup 6 0x6fcc6a847708fa120c8448f051e163c442f881051e0218d42098efb03da48e490758d59e1e2b3429a8f0d02ea3be40df91f120020d9403080db31aa3c0c1bd8efd051601ec3bb877b0f5220d4c6c88550016095ac6cc1bf01b6031406080bf25623c2c2fc81e90b7613cac6ac1bf0ff640040ad836500c2036c060840f23ea631442a8f0105f20bf40828efd1e263c2ca3d85f91e1207b4a8087a731aa4a828fac0850162000477b83d923ea635e1d592a783360662566cf0f20022b3478788450be2082477c81bf0b912b36566908988fa13ec7854acd82c640045668ef9037e036c06280c1017e20549538f0b020a4ac47808efd0826422467f52a78bf235b2566d40903f608240ba847d1e1a17d429a8acd254e1fb42dc8584b1ab0a8c14b98bfb17e3c42c66c0db017e01ec9db807505163bec01b8efd043a4252c64c071020206048008163020a3c2c06d80c52a024c847838429252a11f4a48881b1e221dec9db98beaa03041478580db1e0a5ff43b888092a0163160de82ef10a9588678080db241e62faa48c48305461164962d2c500f551ee1bd8f03061e0de41c0900102b6057c03583650122136406c80db28f63c340ba8ef9318a3bfc112951f2922198cb1058c5881e06f404382f5017647a43ff819b25ca0f6477b83ab0331620604382f5244951ee06d84d9012201c4187856f03120404780829d081a63043bb87af243a3c44900c6590db140060af806b06ca12dc3dc8e1f24023c34c6490011e0e130426498c51e123c4c77e8091061e0362800c163096e11b403581630f7248040c4947b1e163c3470f80ad02be0d948008f13098a132c7848f0f012262049ca826f1df9400631d95910cd6195c77f8efd1e2251c41458497200151ee05680b7097612e425e84bf1e0e3c247878f1301223e74b59947b1e0148063dc8e1f015a02e425b816306ca480478584bb097212fc7838f091e264c847ce8f050c7619acbfe8efd0ee20a2c8f8825ca4031ee470f80ad017212dc0b1815f250a3c1c26384c109923c3c7848f130c0648042f78efd0e52167c1bc946b0e094a161b2932120be119c782863b0e5a10e401f83791dfa0a2c94247b982ee1ee2c40c16331aa3c3cc40920180e202dc05c84b709c2058c0af8365319a3c0cc6b8ef90312103c30185ef0e860f7c3fe877524764802c6bc06b02ea5024c628f0cb1ab131cc4052b185da0bcc78092b11dfd634e31d86d8b19f134c3aa86030bdd63360b1815f00d612dc26084c709923c247878f1301221d548ab85ef0c0663223dcc16302e6633478587b91e060ddc1bf98cf1e0e1324c68d51106223c4ac67c439226163360b198ccb193058cc64818901fe3c2cc66c4bb09723c1cc65d1591e11632605680b72812040425d84b9097a12fc7808f071e123c3c789947b1f391ee63dc98c781fe06223dcc7b90311631605680b9096e120426084c91e123c4c04880d906160c1477f8f01042e0a1ca50c25720031e3403d47b99df2058c0af806b06ca12dc786840f0a563c1c26084c709923c247878f1301220364187830b060a3bf477f8f01050a1ee4c2f452ba94244c4a81905f003e14ac040972d2d1e4002c61c43522614fee21993fab18301b490780731df600dc10e803f006a10cc782463d80ce12e404480ed0c7a11c423c8f051e1a4d4c7809305317a21543d187d3316213bc2098329052262fe31a8efab17b06eca78c1771de918f607680670972022403494f11e024c1431e882f244a06f40df81bb03723c0c7878ef51dee62f4b6398acb17b02343728f1327ea455ac5dc37b1df953c69a98f05085212e4a788459102662e64119500a9e34d4ca0980fd056e18ec8a28081168a3bec00e827f29e23bf231ed221118218f4c57d8af1e1d18f625c84292442116431d88c10a6218f40de81bb03723c0c77a8ef727d20dec77e8647316f4c8c789463da60a12e4214922108b218ec0768067011221543c087a30fa6208c31e8efb228a62c4061841330c63bf4142849f09da0ca231ec067011212e407683150852488422c863b2476078431e8413052242145988f132646106231ec27b055e18f477e8f132a1a5304781863b264562d6044847b1e2211c478293531e024c14c2a8ef901da12ec03381bf10aa62d2982c2e905d60bb41788eff1dfa3c4c11282af260962d6c2a8ef90bf206fc2388f0508f63c449a98f0101da62cac45c2ed0976019c07784df09b23c3c784808931163be40df85f910aa62ce3d198b1882607b2c57c5410a6a3bd4c56c1771e19622e04484bb00ce6154c459221244a0724c3958a3b0aa019c78080ef052600f403b8771102247c4c518efd05da084cc3782571e260d9426f84d91e1e3c24a1888c1039207142988ef527d23bdac51d8551e0203bc149803d00ee1dec41a87790fb61dc440898a30c76629c78984df09b23c3c78488c10a8262ae29a8ef5315305d478658a79e020a4c07782f130b21b94a238327314b0b6477f58a3896e03bc94a8f0909b23c4c37285c18b8213e2c50c03d2735627e0b58ef4b13b087477d93ed313700740198229044e626c06280fb01fe03f478082251dfe0b647868f0b1df217fc019846708d25e2432f86111e220a54578589bb076119c0628080b1333bd40318eff061a544404080db01f603f477c8f01082606ec1489064ac97) (q (ReplayFast.packedGroup 6 0x133c78584dd1e261b8426d8f0f096e645c780829f01de4a4c39a84910bea13e434cc82f10c21a62c8bc0fb061a105c155832eb22b105c1819915230d4c6698c8154b1d763ac11b59158606074407e806904f60ac415b8efb1e22084c01092f104b6509c44287bf09ba3c2c4288f1326db1b849b65913a7aa3c22c88c48f321f11a42168f048d73071c177840d02fe387c0739233053a3bf490a88010fb60f7c1ec83290e860eac8948eff010e485c25b86b91e260c3c33586dcb1e70bac0db81d303a207340e78f0f1e063bdc77a840d075e0dac9fe83d90ffa482c9b2559189ba03ec034808f1ed20c2c78180d925aa0be40db81d3039a3bd4787837127fa4d943cb880123ba547477d95911e020a14206825d07be617631d87430db9564615881f7230d4d969b29292925b03ec8a28efb04f6543491d87d70f7620348b082b71e0210341b482f9306e3c4c4968eff011e0c2cac880d5039a073cc2e98f31ded5646185808f01f601a4ac88f0b31160362496d8371e2603ec8a28efb05b20c9405480ad01de622478584d30a0645342f885c91e1d08de07d91451df6084c126806903a23da477f82f3046e09ec15b8f01321e0b6412b87b70f7648a48b0925d0756644478398371e260c4406c9889011a60d44968ef702c663cac88c06901f63da477f91451df608dc15b8f0105e6084c13d824d03a2643c12b87b724520b2cc888f130d4a3c248ac85130a624f5431d843502e63bd49db8ef70b4605fc2b2423780d203ec7b48eff05e6451477d8213010205cc00c80371dea509c1b6827f1e02095c16c87b70ec608dac75d8eb1dfa0abc32f93f0b1d7135478484cf1e16136c25b806901f60744c888f1332263c043c99353056e637cc75591385f603ec8a28f0901123c3c785828501de3bec109824d02e6643c77a825723ba51d2c88c31129fa137401680d8a5e3008432186411e0e4bc4789590f9dfa0db4c395849875e063aacbcf130dca12fc077863b05d2035c29898491dea018c0e3990d1dfa0c1c77f943b10961b2436686a50e8a3c24acb8f0eb21b071c03183712212489491b923b001e097a884c00900164422c24c4633091642e04382172982524c77d827b050e4ca470f559788c6583a9dbc25f0f2a51da91fc6e52b2d452e78980c3097e132c7858f0f0ba2452a438c63b0a623bf410b8ef5276e3c0c188872b03923c3c36386ff0aaa19e2363cef503923c3c0e08ef7016e18ec29882171e1a4edc78183031e020c44789872b01ae033c064856908c6168c78486a510e23bec1118035023e457c788923f0d8e125c70f53b785d2071c1b8950f04bd3fae31d8f0d05d2013c02d8e1f1df603a424993b70ee247c4c858eff060e3bf41408feab2173bec31d99031dfa0c041348f0105b20a4c57559098a063c2ac83c1bb037a641677a92cf86f63c0a349c0870cd63c1c03386591e22036c06280c1018602f43498e1f01fe03ecc6a8f0b1df23c0425d86e705d60b6414a922d064e1f7441a98bd2d8e3c32349c2150cd63c1c32c8f1101b600f4241829b00ee1dc43b986930ec63c0416c82368d2704147858693097612fc783866b1e251a4e0808ef9020a3c2c06d80c501821e3c408803d0c76021c3498f0708fa4e5c43b91410a6200443bb87a9320a02d417a82f71e063c4c33186692ede3bd42a091df1e1e0d943aa92ed0bde102c967576f86f605ac08d976eb20b01848b788551dea06e40de8ef71e060dec9f44693820a3c2c01e865f1e2212548a0863b0ee21de48f8884132063bf4335865f1e263c4414d84950dc21a4ac81c21505e60a0412c5901820a3c2c25c84bb097a12fc7848f071e1e3c4c21a855d2d2963f63c68076a92f03f470f803d02023be40828f0b01b6030c0dd98fd1dfa640425c84bb31fe3c24783827304f23e7413d83650a62525c039590181b603f470f81011df263f477e81bb007a021c06280c332063c1cc80827304f209ec1b2807322de1dc417a878f1e0605541ba837d0a623d2ac81c1011df203f470f81bb010e01840828f0b01b611f443d8541276e3c3c3b8877510aa620417b98b71e05640601980c508d163fe25c84bb097a3c247838f0f2f123e72c7ec1bb05e648ca95bc2eb05b24a4495b925cb13f14c42a0989eab3307240df8ef51df205ccc518e1e911b0c34017811f2b321c14446872b04f15666018802f061a198c13c934d26465662c7dc30d044a0ef416858f990221e3cc7b836506f6055477a58f7a24a4464783863b0cb21174c7ac4831e2163cea3b8ef4b1e315747875289897a4a22c77c4bf1e151dfe1de806f03be136c9ff80db0efe3c0407e8e1f225255de9198efc8eff61c41de84db03be4ffc184877f1e1a1534233803305a11dfe03183bd0efe066cabb58ed9e123c2c07780ed1e023be49a982b731d705fc78294131e1a63a62428b44aa6314c417d98e731ca190478892e12a623beac73c7bb22c20db40aa58e585f60db412e58e38022004c0a8879504b1638640b881922c247740a8800f04b1612e13d80ff2652612ac6fc04d30955e4e417882b24165e4ac6ec27b228a020477d801f31b609fc77e58db8cbe4fc423458d98c761b72c6ac06901fa036291cc36506f647dc77a43dd8e860d941d583f71e06103c1ee508988fa120478586031e192b3606d8f0f159a14d478681751df2) (ReplayFast.packedGroup 6 0x3c041538efb0d2e3c1c3488f0302fe3c340b98ef506d6115629c94c2846f08dc78886971e0e1d7c0bf8f0d08fe03bc3488f0308aa05cc77a836b1625115611b8f1102fe3c3434b8f0708aa3c2c3b78f0501de1a44781802100d20d944018efb30e6071c29c977329861e64780881b060226649ca8f0e90070d9434b8f07046e3c443af817f1e1a1154785876f1e0a109423f80ef0d223c0c10e81731dea071cbb987970f32210440d926d27e618ecbad8f128d2f1a5c3afc27b046e3c4407d82990d734ca477d469782e603bc3488f03046e3c4401080fb1dea1a5c78781d302fe136c78692a51e021ae41b591148d7303bc03480fb03a608dc788802101b20c3c78992a51e020ba43488f030fd61f5c3f4878f0ff6074c0e3836b081a0f7c9f581550e863c2c29886070bdd1a5e07786911e063bd40e386971e260bf43a2875f05561ae478087e906d610343fd83de8ebf3bd434b88030c7603bc3488f031e261d142de81c701f605fc78685370ebe217c426942d1e162186577913290bf03bca238eff0d2e3c4c26586911e061d1411b8f111096217c26784d51e163c243708a0e90bf212c40080ef288e3bfc04386971e26132c3488f030e8a0bf40e38063046e3c4401080fb313a4a9413a8f0106ca1b8c94786cb141e0b1c7849631086a44cc785469781de1a5c3cb87ef0d726274c0246b981de1a4478182371e220aac780836b081a1ae490e8f0c900703bc3488f031dea071c11b8f111e260bf43a284cb10be0aac780836b081a1b8c1ef88030d99217e78984cb01de1a44781874505fa16f477a81c7046e3c440bf8f0d0a6e1d7c42f84cf1e161b84c23485f899603bc3488f030e8a0bf411b8f11004203ec9528f010dc61b3443a880d285a173478585f1226d1d7e0bf80ef0d22034cc4e827304e219b43af89fd16ed1a5e07786911e0608dc788802101f601a418784dd01b207349fe836b26c903be949869710c209ec77e82371e22008407d806910be3c1424580ef1e16134c4388f07084a361477f8f6906163c0c9ca92d51e1e3bd4263837124d5361677e82371e221a5c0778f0b09a6218413d802101f601a46c28305243e3c026c2cefd042e0bcc26997f5272a4b546c240ef8d2e218413d8efd046e3c4401080fb00d2115478384dd2b223bfc179821701de036496a81d31b0b07440e68ef51e1e3c0c77b853706e24edcc2e916681df1a5c430827b1dfa08dc7888311060a3c0c78080ef0dce0da4a4c916b256921c6c398efd0d2e564477f84dd10c209ec11b8f110042487c78092e9060a3bdc0e698d490bf15bc34b88611dfa08dc78881731dea0db439a885f1e1611542488f0709ba56442168eff269a5a5490f968f1e023224c8a975290bf08dc78887351dfa05cc77a836d0ade1d0442f8f070c8611fc29c8d85191235cca97965290bf1a5c26981731dea2184027856f04f63bf411b8f110042564489d95031dfe18ec298921f2406639c78081b710e2221234bc86104f63bf411b8f11004201a4789864110be05fc0278f0d02e63bd41b6869731ca124423f87bb1e163c1c8b0913b2a06133c216872b2dc614c437f870102a60424a834697846e3c440bf8f0d0e6a3bf44308f130c8209ec34b8efb29161efc42886948d2f05fc78682371e223bf4789864105f6218413d82b11e021b8c34b485f846e3c4477e8f130c820bec430827b1e0a4db40bf8f0d09161a5e39a869710be47c4ad982592ce23c0a9b6cf05046e3c4477e864110c209ec3718f0105623beca4587bf10a24a4c936c48b125b1cd434a48619dfa218478982371e22190417d817f02e63c3477a828d0e6a0db412e87bf10a224b43b7936d1e1524b63208f0509161a52430cefd10c23c040bf8f0d125a3c1c26e95911dfe487e10b82ed046e3c44144802101f601a40b98ef506da63cc12b80d90f760c443d78f03222b103490e492d846e3c44144817f1e1a0bb422a864308fe3c2c3b78f0502e63bd429c836d243d21860bf8efd10c224b420b926c925b0c1407d833690c308dc18280fb066e3c347888741082e3c0c1b4828d0e6a2c8a11bc0fb125a3c1cc1b82371e263c0c4308f01056e4cf2496c0fb125a3bf415798db15df007c040492d81f6451477d824d31d63c0c17c892d04f60adc78083692a1a10343dd923b22c21ebc3eb91151e265644a7e8eff086a0b640bf832502e63c34c768aef1de9445607d91451df624b413d98eb1e06543491d87d70f761ebc8b082b71e0210341b4824d27d63c2c0b98ef50d723c34577cf030296071c1c183a902aa14dc88a86071e1d24b6c758f03049a03ec0bf8c5f01023c347828173003e637c77a838329fa0dc40e38f13162612147859531226121865778efd125a6224b1f4237b06e3c4c3488efd10c20adc780823709a6622c7854861b06e3c4cc4480fb10c23c04b1fd89330e521861888417066d1a4607d991701020c340e880fb00d209ec15582af1e023c44010886101b23c1c34884d3312d1a4601080691e261a4431f86e31e164e540bf84cd1e1e3c34784873508fe14d4460963f0d2d645e18681d100d200640278f05322e09ec15582af1e023c444308f07084a1a4478597f51e261b8cc425917803a0c3413999171e22197c32c8f07306e3c4ac8bc30d003a09cc027804d0cf65bf2430c06901f60744010830d01b2))) (q (ReplayFast.packedGroup 6 0x74c77b81ad1df24edc90f8f010632104c0d08a48ac7f034c138815f1dea3c441b282730c7606dc0aa879922c2206c3bb963f1c3e120c03c800708b558fe06982711e22030411b921f1df23c0418c841318be2cc423a8f04a9c30f2478680d303aa3bdc0af8a0d04ee09c47d38efb0cb2089c77f83c71e22454c1d782990e6a2cb24ccc53513321734a61c80d102d4e7626484cb098a3c1c98ecf0f2f6a3c228f1d1e31e01167e2a0845c814f09ec05381d10b3e3be2053c27b036e3c0c17e80a7046e0abc1558ef91e223c0420886e301d60dac19487d70fa6482c3fd91f707be3bdc3a294e0814f3c0c13d8e1f263a000400480a700e64d963b8878f26f14c7670f8f0305fa4edc77c81cd03a63bdc78784cb263a00f477d82a5021e039c780531d83a63c3c3a284cb039a4ff477b82fd04f6018c0db91ff01ce3c041b593790f2e20049ce928f1dfe0eac112979c8b3f075c0ef8ef71e1e0214b188e1f26ca4c742cf94c2ac63132c15782ab1e223c0417886e301d6104ca3a87db06514c760ef8f0f0996075c77b808527fa06dc06a80d31c3e03949b2978b263a3c1aad9c36b1e0556460db82fd0992541c2a08f0f03b23bdc9fe9581810a4812a83d433241a021c0068eff08be18eca2354e183b23c3aa61c21d1df5521e3718328a76f07849b6c14b0301043e0878085036e0dac902536581aa030406682f705fa3bfc7818f6903b6060298ec0850a461e0c298803f25ab4c8478252d3a3aa43c642a800530292896037802101b24ffc174830d06063bfc77e8f01042e4bc412c87bf100a5f7c98e45c385f60a3c25b84db099e13543668f0f1e163c2424a80e930d2170c27c47698c7e120cc09845c8b3f07440ef8ef9144a3c3a00ac2251dfe021c10e8efb04ca3bd4959830d0a823c3c0ef82110c7601c49688f1309921da42cf8f09002a3c2ca0481051df23c04149916e8b3f09b41128227061a077c2cf90f10b4653fa3b4cefb1dea150478782110056009400e80d909a2135c7858f09002a05360408e1e802b10a4033803d252a1da4409814d00294b461128eff043a3bec015802525a219ac349964b1e0d4b461128eff043a3bec29880330056009495f8f070a8214e47878f0d09be455c3aa81df292e50e4c678106a567089477f821d1df614c4019802b004a0bdc78992b322ae3c3c2a08f070cd64afe26e846ea5670bdc78982eb1e021a4ca4b5293a2ae3c3a93dc1db02d549b6010926d1dfe02e405582e90cf60414952888509a613347838f131e1218fc214927b2922387a93dc225243d49b617582f71e023c4c08284d3254949ae788847b004212ec77a836524d6387c07481810546040403d877110221e3c8fb8ef724da073477d92a5288218ec94a845d1e12150426b8f0ea4db387c14d8301004201b40c081e92b0149ae15580fd27da487e07e82ab060209cc040804d009e5bf28b3c37b046e4b4289bc2971df544ce08092d483d312ec01e849522821dec41a80e903d23c4c37092be83d312ec01e849522821dc440884d909be3c2478788c10a6a15047868ef5007a12548a087770f5203a40ba8ef9037e17e40f485bb290d127e0c685bb093d3e9607498289e8709ec27082af055a0aa432c8e1f1e023d0c77d803d1f4a3c1c23e91410eee1ea489998a309be3be478781bf08264aca899c30f0db13e9632c8fa4a22b1b843728f11055a3c027d2c30f09ba1b62438cf05084a6212418c2ab055e3c04c2d8f108bfb053c78184bb15de3bf4186863b0bfa20c4789863f1e220abc9f748318c7612ec5778efd029620c478082ab2eb6511c00e9898906312ec2fe863b15de3bf411b8ef901da06ec0338069082641944388eff1062023ca239157055e3c3c78885f908f6621a2fec63b15de3bf411b8ef901da06ec03380fd1e02104c83288711dfe20c4a2382af1e2211ec2fe988695df08dc77c806915de18ec32386431e263c4431e8f091f4a03f478082ed0826547443887ba9f4b1364048831101b2075c77b92e71b0b547c77f4aef842608dc77c80ed037601a412d87bb22c221c40aa91df24f6104c2a093fd05f63c04787808d1e2603f48ab4875861a03fc11b8ef9037660c43b78081129e3c1400e8f0f084a09cc2a0863b10e927f60a78f03046e3be40dd827b053209fc14898311e223bf47809353061a03f4b1d80811e0a54441b2801d084a09cc31d85a51e16253c787854110eb53840aa45a5a9e60df41ba870526a63c14212830d2a2208dc77c863d08e23c2422c881722c216947d2414f829e3c2c42fc067046e3be40dd84bb01da213477e836b081e21c443a920b0f4e217a43ac2371df206ec033815523be150400493fd1e1e02ec04681d905de0bf47808f1301fa4b4a438c2371df203b40dd87a910bf17f40f6484d86d6084c13f82f904ae200e3dd923b22c248943afc00923bd053e1b582371df2103c0dd86971dfa084c13f82f904ae053c3dd8ef722c21ffc0aa83df0a6215043a18f0f03b2180cbd2469781fe08dc77c86971e0a1dbc155875f1e01079e0f685b503cd1d7e075827b081e06ec033917d1dfe13fc25b90648d2f03fc1b582371df2103c1e4814b0d2e5f243af82af25a23c0420c829115d245f4c52475f888208c431c4697846e58ec780841905222c4463482af08ea3c42348c36b1de908de07782370556) (q (ReplayFast.packedGroup 6 0x7647818ef727fa0be41b8958085a7471478581cd1df203b425d82d31e06075c77b8523014e3bf41768f0105a63c0c8e28f0b039a3be425d80ed10f6387c0538efd228e3bec13f836d15dd0b4e8e28f0b039a3be425d80ed10f6387c1698f0d014e3bf406082f9321a190c7889145029e3bea0e6d1c51e1612ec0538efd01de07340e981d11c3e3bdc7878f0301d2150444f42d3a38a3c2c25d80a71dfa14e41698ef901de07340e88e1f1dee3c0c074889e85a714e48e28f0b08f212ec07685ff05a61e6441a884309e616dc2c242d3814e3bf4bd7949b05a54b468a38efaa50708dc0a58182a277131c78384cb098626667898f09086a53f243ad1e100f50b4e1b88f02821f0b441d5818e814f043c0db94870f1e0b4c78082ab1c3e029cb38913b1e063c3c3bb87a910ea3be4072840f03da3e942f8951b1e1521d60e7869113310b4e16987d981d6039c0d0cef9046e387a053d4870f1e068408781b703b6075ca4d8ef527fa3c1c05381511e264b44a0142d385a6104c2068ef903a23c0a169d4870f1e043c0db82d30fae1f643ba87a92276387c11b82a71df23bec0f6928310ea3c1a941d49b1e064fb49418f0ea7db07740ec8ef527fa4de2941c2371df217dc786814f29e121d62f8810f055e3c44a438821034221d431d866b27da3c4c0538ef503b607747818f0f0e8a132c17886cc90eb03540698279006611a2169c3150342043c43a94d905a63c1ca708efb0582197c88c8eff05d64a0aa70c21d0552500c78892291e250b4ea6c8e1f22761dd403094870f1e06840878875036e034ca4d8f0305de0c9416982a90dae3c4431d96711e1e131c912800d29210b4e0698efb05b20b4aa6cc10f10ea034c11b82a71df23bec8f982d39dfe0894169549b836e076c0eb81df1dea4ff4a6c8f0ea90f06840878875036e1dc43d187d32276387c11b82ab054e3be47808efb082603ac0f685f1290e446477f91f385d60b648f9548790ea043c1578f1105563c0411b8ef9082603ac069826527da402c9f7c2d31dfd4fb606a80c10dce6422914c2f1290d44ee087913b1e220ab41548f011df6039c907513b821e21d489d8f01054a3bec01e93ef29f201e477c8483039e3c1c77a866b014e3c4a89dc1a1021e035406980e7271e4ef49078f05092e120c77d8f0d1e0e1b5c33593211e26154c0538ef48343043c13581a11c3e4fb415282a91e023c4407392290ee24e3c9de8f05092a120c89d8f0aa7db068470f810f04d621d477d803d27da3c041568f1127de48a43b853ef80e601e4074848f09063c2c9dbcf05227744ec783522983420d943c789991df24edc9144999839e07344cc53ed8342387c01e836510ea06dc07380730ee21fec3c791e30d2e3c0a8f1c1db03ae2666c3f8ef48d2f039c20682ef25220f6416c86968343043c1358365036e08dc15582a702be3be477d8ef5014e3c4c0c181a10f2e47dc0aa8ef70a62075ca0f8f03029e3c1a0d0c10f014e3c4c7808efb04d60d9443a88010fb60684781939125ba1a5e77f83ab2251068606a83fd260505962368f06821f043c0b28e1f02be26620b2c165021e073c77c80e503b63c0c43a80c101a601cc3bc87db034209c47d3821d1dfe3bec96e97de8343057c0874165821e034c06680c7007a00fc77d8f05043a09cc138872d06f205949fd410f821e1a5c0d091e31e0d0686788899906ca08dc77c81a11e263bd443a81b7313a487c78080eb05e21b8ca4d841302aa0ca43ed8796a3c71a5c4cc8365046e3be40d08f131dea06dc26491e3243e3c0407582f12936541a8f1c0c127d91a5e4cc81a11e263bd406080d323c63c1c34b863b27dd478e069989d148f197c13941a190ea0684060801d0102043e77a8e1f021e4edc77a410f9df2074478181d31e1e073477b887501a6291c13881a106ca3c4c8fb84cb05fa1e5c087880101ce478a523cef903a23c0c0e68ef710ea035406980cd018e089c1128eff078e0ebc0fc81f1165216d4523549b83c2052c0c18999029614c443a80c101a644dc78385411e1e077c78197c9029e3bec10e9863228a0684aaa513781aa0304a77808093330304069949a90eb06dc06080d304f621d477a81db03ba073c7818f0f1df244dcac88277141a3bec0bb8f0d29c20a642fb8f131e22132c3a28c5f0cbe3c144cc8f06ab2321d4914c15f1de921d613d922910ea44da914c27b01a609c400e80c1010244da43ad2290c7609ecbce86590cbe3c4c78386978992030462f8f0506ca08dc77c95911e164b8477d88750d2e3c0aac8c4c9084a03b4238959108b23c0c40b81d703be45849fe88671e1d5e761368f11243e5dce14f8f00a45309ec06080d327dd44de0698e1f2ee63c4491492af226d48a6bb98f111c3e01840db80c101a618ec32c865f0cba3c4c78384c92f3a3bd40ed81d503ba073c7818ef71e1e3be417e8745010a03949c487810f0e3c14914884b0d9a5e941388fa704223bfc164831d2fbf0ccc78057a5819a031c136829706f205949fd8efaaf3b5dcc78886591e26197c78384c92f4a5e7478781d32c7d5e9670f80d304e2087489b579d9e0e150431d81b701aa0d940aa87991036223c22f8f090846129abb9c2a31c3d068606982730cb260140d08f06ace307740e9964b9dea58fe9db8ef88343034c138815f1dea58fc2a08f0f03b2) (ReplayFast.packedGroup 6 0x132417d864700ca08dc77c984108be1174782800d0022013c23f8f0f30ee3c2c07484790f0e62f4786447f846e3be40df94db244a3bd406d80eb02ee02047808f0d056e11fc7884f65846e3be408282b730ee3c3c0df80a700d260c49418f130996020400f93531e0a4b8477d863b27be3bf410982fb1eca3c1c44284cf25c6119cc6f83030be214c412c8f030f761d149ad4f65b0ee3c3cc258f6529123c343df817710363bd42a09840a5070c149215235b1023bfa911c0e500e9479e3df91f110361dc422c800700f1478e15b82ab0ce544de78881e91df538960748067046e4d4c77c8f05037e11c49114aef881603a420b8ef9037e479c7d2484791423bfa3fac7f51dfa20b618082ad06651fd631d86471e26137c3bfc3050db1194617c806b1dea071c9194585814e08dc15b8ef9306218f478484d7254a635477e83050c8e3c4a141c28309c70a4477d4283a28a030c95782851df9073604382d9245906de11b8ef900d2029c26d81b70062007c0e68f110f263c0412a80ff0fea060c78684130aba14ac0b54255803e1e4c78082371df203ac21a8f09011210b47828f0b096212e412a8f0d0bfe121427998b91059095698282371df203ac9f398bd0cae197c7898efd0dca019442a8413050a48d20e6c1b7086a3c242168f05003e00b426d82371df201a405381cd1e1612c407484b9090e09549f398bd0c760a0c07e92a531aa4ab40408efd05d23bfc13d94c885073c2c78086e71ab109567858487046e3be478685ff0c26354a0e6c1b7086e00c426d82371df201a405380ff0fea3c340e68ef5262e15740b5852b27f2103c1bb8f02839b1fd494141b789b608dc77c8069014e5e3423385310a9a15747868ef5036e3bf4335865f1e263c4401081d9039a3c2c07f884704a9073625f81cc83b3029c17482f103b1095607f876f26525bf20e6c1bb00c603a42ff86e109225e4c27c41b789b6119c2ae8ef50aaa14c4bc6863b046e3be403480a730ee3c2c0db80e904aa3c44328865722be3c4c17d8523321a073477b8f0304f6637c04683bb01025d14061948084ab06dcc3b8f0b09b608dc77c80a7004203bc0e682e905da0766c6a8f00839b5e3431d84db08ce14c42ae8ef50376058478180e92992148c77f877f1ded06dec3b8f0b046e3be426d84670aba3bd40dd85312f1a18ec05c84bf1e2653f478880ef06da4c620b0c3712a1e548a077c28305123bec8a38f00816308dc77c8ef50376612ca9840a7836e029c77e91c51e1603a405881611c3e08dc77c81cd1e1e07740ef81d91dea3c0c77b93fd05f20dc4042920509c603ba0e6d1c51e16058470f82371df217e425e80e9014e3bf403281b7039a3bd40ed81d51e063bdc17c808501761ea443a41cda38a3c2c25e81611c3e08dc77c80e9039a3c1c0538efd01aa09540eb8f0305f20dc42c2863b08da4f542988f090112483212ac0a71dfa058470f825505da3c048a38efb04263bdc8e28f0b046e3be42fc84bd039a3c1c0db80d506da4c4c13f87970f324774427825b0c7611b444fc5310b91095677b808527fa471478584bd01d2029c77e81b706da48120b0c0b1238a3c2c07481cd1e0e029c77e80d50926122424a8f0d1e0a3c4489c9321261a18ec32b85310aa63c3c7898ef522760becc8685231e06075c77b40b1a38a3c2c05884b91e1212f478781cd1e0e0584bda8f0c82c3029c77e91c51e1602c425e8f0f03be3c0c0ee8ef506e2074c77c81d927fa03a42ff80ef881e41ea058d1c51e1603a40b080ef1df2095470f80b11e06076c77a81df1e1e17e40eb93fd1dee029c77e836d262641ec3cb841323ba3c048a38efb042609fc12d40b1a38a3c2c074816104aa387c05880ef1df2029c77e8065036e0be405d87a90b0a3bd40ee8f0f0bf221d620781ec8b0b029c77e91c51e1603a405881b705f207347838371321a481c298827b226d02c68e28f0b01d2073478380a71dfa0354044808501623c2477b843503aa075c77a8f03321a0b4e298846684ab471478580e9014e3bf412a80850002002477b81d503ae3bd4781952926e909568e28f0b01d205840538efd036e0954788828f25520be478181db03ae3bd477b807b0ee21e3c989425581de3be48e28f0b01d2073478380a71dfa035412a8f130cae44e478282d305f20bcc7818eff03be547c78797fd096217e494342d3a38a3c2c0748161014e3bf40db92aa84ab471478580e902c2029c77e8065036e0bec91292a90eea0a04bfe82519df6068631a8f0481df471478580e9014e3bf40db80ef039e074470f8ef52b4e3c0a074c0e901da06820b0c63b04a2387c11b8ef9039a3c1c0538efd01aa11a423693d5086e14c4784808902c23bd47128f0303ae077c2d742518c76073478380a71dfa06dc06a825108d24f542168f091e0a022401f828b144109460538efd05f209541288f0310ea478a0e6c0a71dfa073477a81db1e060be48e28f0b039e3be407682d31c3e11f425d88430c8e1614789484385161d822c2d1c51e16073477a81cf1df203b425d81d51dee02140db80a71dfa01940ed8f0305f2077478785f90176203406a80d30c761b743a185ca85a7073477a8177238a3c2c0e68ef5039e3be40ee8f0f0bf23c3430884790a6a05846b641cda38a3c2c25d80a71dfa06dc0e68ef901da0b4c2a08f0f03be)))) (q (q (ReplayFast.packedGroup 6 0x19860538289051e3c04c6a8e1e8b9f157495f418d831a172c08c8ef70386204c77e8065010a047408d8693006202ec2e78f0f104e12ec25c8f071e1215743308f9c904f00c408d811d031a046477b81c3010a1a4c4098efd00ca172c05d80290046029c25b80d90b9e3c3c3dd83c9005e3c2c8fc80ff1e02387c14386d90c76480c0f145cf898e3c1c330934c8b97008c01480a701b603a406c84d31e15063608c8ef703860f244098efd023604240118029005e029c789949b01b603a406c8f0b099e13442668f071e1e3c243a285cf0a6a3c340c688271142078e9f68efe831b03a478584d11e1e02b48fe880d031a172c0f194b182ea3be22e7d4372986173aa4dcf1302323bdc0e183c910263bf4032808502361a4c084802f27da3bfc1d79171290f521c05d51718236046401884cb097e13247878f0b1e0e45c48985487a3fa063a9f6c3c105a1204e0ad8812904b132413d88311c3e616423e82ad0eca18fc7884813823a046c017827910263c1c332c6650cda1c12409c11d023600bc13c93ef1e2618ec13881191dee1a4c226948723c6387c409949b038a3c3c26b84d11e123c2c9f6985890271324084802f01d2039c7858f01099a13441568f091e1e3c44214848308b220944098eff0f36556c1d582d0a9374fbc8f18e1f1e261324033827b0c760214a4d51e39e261324033844d04f6021411b91e3055e3be47808f110372104c07587870fb648a2a43c11d023600bc13c93ef1e2609c40118029014e0364a438e1f106203fc78554878052008c05380d901b6047408d802f04f24fbc78984c900ce09c413d863b02323bdc0428693290e526e3b291ff090600f4788949585523beaa43c0290046029c06c81c503723c3c77c940928466162a3ac0a729b6054478785310a7217bc786860526d94fe6785810501fe3c0470f848327794fb6783827904e222bc31d827b23c60ab477d8e1f31423c42965c023005203fc9654693a7da1a4c78982f722fa3bfa8b1d16302ad1a4e9f682e9021200bc34984d309ba137c26c8f0b1e0e3c3c78493f904f20d94a4094751dea15044339163a2c62302a3ac02f27da0ba49fc8279023204741c0837b1e06601ca3a548188fa62d470f53f98d26137478384d91e1210a426f8f0f09a63c2c9f680b9021200c400d8023005218ec32c8f1108f61164409879b27f20eac1a9955b27de048477b53f98d261b4431d84d91e12137c78784dd1e0e4fb41748109005e029c1688eff05ea3c0c2048ce106ca4a2e9c98ef48d274fb405c80ab05d200c400d8023005200bc05380d927f20b4477f82eb05ea3c0478198d51c3e1b6431d86590cc619ac3498f111e0e3bec45783652e8a0deca4882a302423bd4003928b1ded4fe601482e900464fb4018801b06a6146c36c93ef8cc65f1a9f6c2e9005e3bf417993ee8d930bec78980a709a64ac2114c6c92f123c3c113822930763c341128033003a11a47898eff018a135478486a527da387c1578080a7db17d424993731af11b26019846a8b87190417d828f04b21efc41a88050b8508b6311863b0d5e00cc017801d014e03a43648ef502d651bc232872b045a088c8da96e31dfe3bec77e87931c3e5a9cc8146c9897e03a431d803300c64fb49fc8efd044a197c77f8f11010e0bdc370878710961b2435295eb1e114fe69f680e9042200ac05382fb27f2021c0448eff1e120bfc10f84d51df6635470f82812d4e09629fcc2fb00c612fc0748211244a48ec1b6825ea7db00ac01281c90376071c7878ef91e06136ca13537580c60194c5d8ef4a43712fc26484c51e163c1c784809111091d3e01e827b01d201c405382ad1e22008424a937500ee4a943b8877702020cb43fd88450f52592c77c80e900e2029c9f68f03037a103c7d2921b03da3c3c78685f10a9e17bc3a1874f27f20d941ee83df225251d617a8efea7f30c3c9b8802f02360474a4a8278a7db0c3c053837b25da5c9478787430ea212f40df85f90b9a14c4bb782290cc609e29bac4dd03d23c1a9a8c7770f52071c207935126b716d40f64799838e018c074879908661dc43ba88110f1e05548ef85310012004417e8f132f623c1c25d8877310218ec98bd4471dfd10ce07497fd1e0a10cc03a847d092a124c7838f111e1a53cc32f983b08d51e660e3806301d200040038003007a477c77d87992416510440d863b10ee3c1c3358f1305fb12fc17e9224a5c70194074828b06d24ad491d9881037a071c77c8ef502ea4aae9848f0c86df0a1c1b752a981d2138478484b1097213ca44fc2371df23c342ff84e10f163c042de81bf0c2212f4074889f086a4f54a7e863b0cd63c4477e84911392530244fc4dd1e12227c77e866b08d210b47829413090a354a44fc089097a03a403282ed298250c431d882b08d210b47829413090a13ca3c5c4dd014e0c14c6a801900421e4c788475f80423c42023c2ed01d606ec10982590f6e1eec8ee878b101a011c78784bd28ea17e40448f09113e4562023c4dd0a9a4f9cbda930d08ce195c7848f050846011c788447f9dfa084c78394890f761efc91d91dd22c2206c23f98af1dfa3c1c10994890f76458491d84c905f6019411b8ef930ee3c2c07492871e1a05dcc5e8ef5244a0db43af528781d23bf4783821329121efc41a82371df252c4b6386e50dc23c049a98f1088ff) (q (ReplayFast.packedGroup 6 0x1a42367c6cf00ed1e56143836f0d9f001412b4153821e3bd4084853102a51b06147893b240d0b260878ef5021200c4164830106060bfc77e8f031dfe119c23485310c7651b41f0c79528e10b260878ef50d26042401880230052029c06c888531aa036c0808f0b1c3e3be40dd91df240a458404280010eee3bdc03a811f024212548af8f1083c7021c0878ef50d26042405381c703c63c041648efd06020f8422892050d23486c789866b0db11146087869087c3078c78082c91dfa0c040878ef5038e021c0318693005e12dc26d84d509ba02ec3c38f0f1e123c4c3ff884b0d4a4a3c3a283650d9e18ec13c42c9821e3bd40e3808700c61a4c1b882c9096e136c26e80bb1e1e3c4c3ff928e8593043c77a8371042e078c78081c7010e018c3498109006200a416487c50ffa489416683e10e861b0478983050f161b7c70f86571e2219843de41e3821e3bd40e3808700c61a4c084803103c63bdc2288f090f3a3bf41b887a105921ff491283d9272212e4261840b1df23c2c787819326691e8625b84db09ba50ec78787a11e251e760f18ef70242047c0878ef5038e018c01786650f3a035c25b84db09ba09e4a1d8f0f1e260d943d0c801251d1e760f18ef7023e048433292da88a3078c77b8121023e00c426a84511dfa1994234445189aa078c77b810f1dea071c04380630d260424018821706e20b243e287fd244a49741ec83e10636168c95a8f0f0f7617148b0946c8593482c91d815725fa51c20f1c10f1dea071c084818f021e3bd40e3808700c61a4c3ce91fd241602ec0a68efd03c60c3c25b80312296119a0f1c4b7021e3bd40848031004600a401780a701b206343358f13097e3c2ca0492cb1df2119ca6f8e1e831b09e423783650a6251da0a6c7a110021f243ce923b042e0dc4164825706364b92087c10f029a3c4c1828f01061e3bf414283111e060c2c77f9339021e053478981191dee0c44781830b1dfe0ebc0f1810902cf059c3db414d821e0534780830305fe0c047818eff1dfa06343db84510c760da4a384451831a1edc087814d1e020c0477e83031e060bfc77f84511e0e0da444b4451821e035c96d418d82323bdc087814d1e020c0c78182ff1dfe0ebc0f1810902cf1e6c0c7414d821e035c08e811b006200bc0a68efd031a3c1c228866508de059c13a4451831a3c1c0a68efd021e035c018826908d1063608481191dee043c0a68efd061a3c0c1838eff075e078c3ec80850d26063470f80610992521a0c6c1191dee043c0a68efd061a3c0c1838eff075e046c1e380c300364cec78182371df210443ec83150f863bec1538419164d053608780c30036063413d8287029906363ec81e3021e035c08c8ef7010a1a4c018818d1e1e132c2288e1f0cb63c1c99687d929923bfc18494fb1e05196e3ec864729823becc2983131e1511460f1806502323bdc04286930f0e47742288f0721e25222228c10f01ae1142327c4971e19127e01f990e88a300c40ae8466831b00c40c684bf09923c2c9f68f06831b01943ec81e3021e046477b8085023a046c34980310f0e47740c68f0303c6046477b8085021e035c018930f1e0e191ca7d418d81ae030c1848eff042e52240c68f0683c7043c06b80c302323bdc08e811b0d2600c40118029015202dc0e281b903863c3c77c8f0322ae08dca13830d1e26387c7808efd050e06347839551090262a20c6c0a7144a1574788865b08dd043e08c8ef70062078c2288f07021e07149878f0e821f00a401180a703c603640878ef92812193c78991331e0212fc24f80db031a3c0c4098efd02323bdc042895930d9043e3278f1322e2043a9f6c55d2261043e08c8ef70372256424f80290046029c0f180d901b6204c77e8065010a1a4c084802f017647f4a64810f1dfd25662288f0703c600c499648a386ca2562228c64f1e26127c0148023014e078c06c80db031a3c0c4098efd02323bdc08e86930c8e13244518ef9037211442d44959b12a063a451c0db046e5024413d8552aa2387a327c64f03c61b6a228c065010a481c3c38ad306ca4774228464f831a3c0c08c811d12b1127e01481e310263bf408e811b00621984788849f22be3c1a24fc029014e078c4098efd093e3c4cc3c8f0131aa530a24fc119023604740f1802910263bf43308f110c9e063478189590db9078e4098efd00ca046477b80850d26042425b949b03c6209c78393ed093d209e0f1827b10263bf4a4d88271dfe12dc062806502323bdc042869309b6135426e8f0f1e123c4c0e287891052228caea94c38516387a0f1c119023a078c78384db09aa16ba0f1d4c31e16204c77e949b104e3bfc25b806502323bdc04286930212078c24fcf1309be13647878f09038a10a405d878923fa20a424f41e3842e12dc08c8ef70d26522432387bf2992206c0e281e31e1e10a426b8f08a987526c4138eff096e03140c68f0310263bf408c8ef70d2600a426792df09a23c1c7898f0f0c8e0714a64549b823204740748f0b09a213342d753edb0f23c04145984d1c3d209e25b88131dfa046477b8693104e07140dc8f0f1df2137c26d84d1046e3c4c7838f0b1c3e191cc2a8842904f12dc4098efd00ca046477b80850d2602ec8fe8109005e043a0f1c4b708b221dc23c98ad1c3d06360c691fd02323bdc1e4811b005e078c0e181093091) (ReplayFast.packedGroup 6 0x5444a048e1f1df221e41b2956905a519b60b38f13031e3c0c3aa865b1e02053405387d9021e3bd40e0808500c61a4c08487810f36228c32d8f010fb219b20c7c65b1e0202ec77e810f1dea0dc40c7465b82ce3c4c05d8efd021e3bd40e086930052029c18285cb069e63549198e1e869f059c789810f1dea070404281511e0e018c34984b709b2137c26987891e123c3c785881b08521504a40845685a710241a994fe83c74c8c787418f829a1f6405d8efd0cda0544783810f1dea008c01480a7096e12ec06c8f0b01fe502470f87671df105360b38f1301763bf40878ef503821a4c084831106163c0c77f83af029a063a0b3c0bb1dfa043c77a81c1010a054478386930c8e13240f181671e021f6432d88131c3e0dc41698f0282cf078c0a88f0701763bf40878ef50382042417f83031dfe3c0c1d7837102ce225a0f1c1511e0e02ec77e8647021e3bd40f1836d02a5078e0878ef501763bf41b6881282a70544783810f1dea04240118029014e036c07480d91e1613442668f0f27263c2205dc1511e0e043c77a8109004600a401780a702a602ec06d80e90fb23c2c7808301254a4a0c8fc827904e613347898f0f06ca0ab47848f110c7e4e4a05dc18b02a60d3c0878ef503c60c3405d8f0283c7043c0c58153005e078a1a7c1511e0e043c01784c91e260c3c0f1c34f04f1054e0c5810f005e078c186815304e20d3e1a781238a36048a0a9c9591e02062c0f1830d1276043c77a81c1010a054478380630d262094789815323c613241548e1f10aa3bec3b8920e904b2094785818b03c60c3449d810f1dea070404281511e0e018c3498109004600a4053865909a63c4406c93f901fe1dc43c78855098e51d43aa8f0e904b09ac13d89591e02062c0f1830d127618ec0878ef5038202140a88f0700c61a4c25d88250f0e1e2478987db10361964788847b0dce167c1948f0f08164bb24acc18b03c60c3449d810f1dea070404281511e0e1a4c01789591e162c9c92688af104a0aac77d8f130e9e387a593c085021e3bd40e086930316078c186893b02a23c1c4ac8f0b09760424512c365240925660c581e3061a24ec04281511e0e043c77a8693004600a405381052662036478784b72f1524ee31d81511e0e043c77a8109004600a401780a701b603a43ec85cb01b23c2c780815309a21334156924d1e1e3c241b2939283c7043c0c597d3005e078c788893b0fb23c04156924d069e0e1a49dcf0303c63c4432c8f1308a2204e0a88f07099219b60878ef5010a0704291c1090d2648120f1cf0303160544783810f1dea008c01480a70cf6054c18781e3096e12ec06c8f0b281203fcb1f41e3821e05440c5867b02a60c3c2e58ef50177070404280630d26042405d916108a2477a0a9d7d32a7619bc37f812282a3054c0a884511e0505460878ef500c6054429188131dfa24ec77b81c10d26021432f8f110cd63c4c0f182690cda18ec0a983650062006c0118029014e610c4ac83530a3619924d9c4cf1e15256620487430eae1b3426d880501b2036c3c4493b823e0484332464f821e0db477a41e382a6043c77a81e305910b4e18183091e023bfc3ec82872991078e1698e1f02a2148c0a98365021e3bd4031802f0cd6197c9268fa704e23c4c7888f011dfe0c3437187d905423c0c0e381e328760f2c3ed900a85a7054c0878ef52b66043c77a82371df206ec0a8852302a60d940318693014e0b4c13d864f25963c2c07488131dfa19ac15382ab1e263bec7809115082606dc0e690851dfe02144d98ef69027043c77a836d02a5193e31d80c3060609a41848f011dfa3bfc3ec990a85a7054c1b2810f1dea006c0178081018609c4164415182a6043c77a95b302a2387c25b8031004600a405382d301b20c448a58f13226263ba169c0ff036e3c2c25e8f0e82a3054425b852302a60d94014802f014e0b4c061864f1e220a841478f01254a3bf2327c65f05163bf2169c27b014e09c477e828f050e3c44780865724363c4a0a8c2d3015a02dc25b85230c76043c77a8693021200c403d84670a6205448b093871dfa19ac32f8f131e224e7432742d3806212dc08480b7021e3bd43b8878f05a605423e2c10f1dea008c01480a70f89148e018852308d11f1699881051e064a941b88efc8f871b94c5b47a1807e4be4c384691877a3bfa291c15306ca043c77a802f01ae09e4164c36d1df9054e0a984db1e1e043c77a84b70392133c78580e902121a4c26a8f09011248120a9c10f1dea1a4c018801b014e119c23485310c761a4478581531c3e08dc96580ff1df202040dd827b04d24c6477e415385923c0401884670a2e14c4234810f1dea04240a9854d1e1e07240ab91610fb218ec0878ef50d264e2c77e86650cd6047c7898ef70996148a0a9c2c91e021f6401884690c76119c3498f0d02a645843bb938b1dfa197c788849727790b263488f0b0062119c0118029014e0b2408288852506452a348c03108d218ec233869301d21e84787854d1e1a06dc70f87c302a6124c780879722c21a448ee87771dfa01d4002825e8f8700c423387a11e1e1534786869302a61e5c8b091dd09261ddc3ce87951df91e86074803108d218ec23385170a62043c77a86930212072425e9237010a442477b8efd023e19923cec7d92ffa4ef47828a1b1e211a4605382c90602))) (q (q (ReplayFast.packedGroup 6 0xc347808f131e061f6415086e3098a4e7c91483d3141d043e0829282821302ec0158019005a02440108f091e2213047838657290902ee0a88f0701763bdc08484c7098261c4787410981763bdc0878ef50d2604240118029014e054c78783e10242055c78982d309be036408f8f0b28124b5c77c94e91e01047e09081531e1e0b4c0c783e1021e3bd43498109023e0fbc77c411f82a23c1c08f8efd30aa00a401181571e26054c78796b31e02128c11b8e1f1dca18ec0878ef50d26018c1f08121031e0b4c98381c726463c0a251c1571e26047c77e81531e1e008c01484a31df208dcb598e1f050e3c02251c12105a6054c787818f07c2043c77a869302120fbe0dd920882af054c7878121031e0f8405d8ef702a23c1c0878ef50d2604240118029014e055c78092d71e160fbc77c81bb10f6387cc6a84d71e12022490443ef87de09ec09081531e1e008c0ab8f0107c2043c77a811f1dfa063c34981511e0e191cc868f030052508c20b979887df04840a98f0f004602ec77b81571e024b5c78581511e0e047c77e8647031e0f840878ef50d26059c0dd8ef9046e209a0abc1511e0e047c77e864702a63c3c090818f07c2043c77a8693004600a4c3c816703763be411b93951c3e61bc785412187c2047c77e81531e1e02ec77b810f1dea1a4c08485a31e12022409081571e260c4478181c72535055e09080bb1dee054c78785a31e120f8408f8efd02a23c1c0878ef50d26191cc8684a31e061a941848efe8243035c1f081531e1e043c77a8109015203a43ec8f0b1e021f1418282ff02ae3c4c77f8791104604821f0c11f1dfa054c78781511e0e0f8407487d9031e3c2c78080d70f8a0c1417f8f131dfe191ca38905902410f860a88f07021e3bd429c8f0d0a62047c77e81531e1e02ec77b8693004600a41f081bb038e3be478182370f06387c78983ef272a3c2cc2a828b2aa10fbe30280c301ae50e41f781932add0f860878ef5023e3bf41b681531e1e02ec77b83e1021e148c77a411f82a63c3c08f83071dfe0c3c78980870d260c0478087d9021e3bd4031830d1e06071c3c48829024302ec77b81511e0e168c4508f08823f054c78780bb1dee048408f810f1dea1a4c0848023005200bc053818f0ece19b478993ef05a6137c13c80d906ca48dc0dd81c71df23c0c3aa888d0bde065c10684048cdb1d9c33681531e1e063c0a88f07021e3bd4084802f0ed2387c43d847d1df2204c31d845d102e206c8b0877b10ce6234138486782a23c1c23e882584f601ea409c7691c3e05447838023005200bc139827b30b25104156913728451d9e33681531e1e063c05d8ef70242047c0878ef50d26042401787671c3e08dc77c81bb0ed23c4c9f782d3144a09e23b4c0bb1dee04840a88f070062006c0118029005e20c413882732e8a194c788921f30b63c023b3c1511e0e043c77a85391e1a14c433681531e1e063c05d8ef70242047c3498109005e029c3b487670376071c77c8f030b463c243c18813104a065c2048a2906fa628c382862d1df5209678981531e1e19b405d8ef70242047c0a88f07021e00bc3a98705104a09e41399859055a49aa412c1511e0e10a40a98f0f031e18ec32994911e21204e29881511e0e043c77a85391e1a1e0c78980bb1dee048408f8023005200bca1194391e0261643a9985b04e61c143298f108f07137c3aa94388ed3054c78780bb07c23bda3b3c063240a1e243c183651036001c13c863b10ed19b60a98f0f031e02ec77b81511e0e043c77a80630d2604240118029005e029c785939509a23be406c81bb01fe387c2d18f09011221543c18771007e00f49fc98bf1e09193e31a8f1087c30224c38418f804600a405380db01d203642688f0a82a702ec77b8121023e0544783810f1dea00bc2a0818f1dfa0f84186815306ca09e413893ef04f63c4c32787d91e0222bc15682ab1df63c4470f803d0ed1193e05d8ef70b7a0f840a98365005e063c77e830d04f2048408f93ef0b963bfc043810f1dea07240a88f070a821a4c08492088b9751949234153831e3bf41f0830d021e3bd40e481511e0e150405d8ef70d2604240a99237010e1146c7d8efe82a70544783802f0fb2172c0a98f010c9e3c4a1f0c18f1dfa05447838023005200bc0538f0308a20f8406d80e90fb23c2c780928306023c4c0a9864f8c7e18ec78882ad04e50f8678181511e0e04240878ef508a2219c905818f1dfa07242a080630d2648dcc408eff060e0b4a1a7c63b1dd5063e327818f1e020544783834f1e26191c1f0810f1dea07242a086930212054c884923687c30544783810f1dea042417f83031dfe3c0c1b883e110cd0d3e0c78f01021e3bd40e481511e0e15043498109060a172c90482d381763bdc017808705a63bfa0c7c10f1dea07240a88f070a821a4c08487d9031e387c11b8ef90cda3c4c904802f010e3bfc1a7952c8cdb1f640878ef50392054478385410d26196e323987902cd0d3e05d8ef702a23c1c0878ef502120eac1de8f0306e2219c93a9390831f1f640c742d3832e0b420c7c10f1dea1a4c0e4923282cf4e8c560845e81770544783810f1dea1a4c042865b1e021f6405d8f0f029b131cbc540bb831e3c0c014865b1e02053401180a70fb20d3c06c81671e2602ec77e810f031605447838ef50062006c3aa866d0976) (ReplayFast.packedGroup 6 0x387a1f0c1bf03923be477a823707c2387c96288c08a770bb418a84d91e12137c7879481011203a425b988b1c3e00f4c518a21075b06fc77c41cd862a3c4c26c8f0909be3c3ca4084290112084403380e9096e02ec053824d043a089477d8eff05d60b64acc81cd0f0e4894a7386e70f924884165845708b21a9cc4f853f0a7615049608ef5075a4b3a3afcf010dce1f6426e84d51e263c243af821d044a3bec77f8295280d1d7e26a8f090112136c78784dd1e261b9c25b87d9017609e4139827b0d2a128c70f82371df258c42098ef5210a52cc4da44a3892a128a34ac1c903966412251c06101120bc425b923f1442504c01b842d22b511be0c68f0f097a03a4a208efb007a11bc26e84d51e263c242518f11092a0a6c370807725f21dc43bd8f050f1e20d421684f90bea3c3423585310aa615242a88ef5236a072413c836502a9128e1568229148d11be3a780a708dd063605384db031a0c043a7846f9146128c3af418da7ce3c3424984db00da01840538f010d2a11bc298855d2f123bd43ce87710eea1e3c496827b127609e40c683651dee055404681c701b23c0c43387c31e221e8450d8f04927703a41868307061e3c0c77f8f13038e021c17e492d84ea09cc1b2830d02aa071c7814695a7ce3c3424980e90066108c21684351e0a3c2425c869504f6511cbad8eff1e261b94a004695885a3c1401f84351e124f9c786849309b603a403b92f90dca3c4c18786949147029c3a792a491430a8c14b8f111df61964a20489787564e4243cd2af1e211d3ea208efb007a040477c81051e1601c406d80bb10f254d488c827b055a1d3c77f80731e223c4ca4b877b092a445477a8835229222369b88f0e90f3510477d803d02023be40828f0b00c2036c061990710f20a5c7888073055a1dd4139944731fe3bfcc409497320921e60828f0b02023be4c83836528823bec03080db0176029c14d849500f61dc43ba87fb10f23bd41bd8f03081e47d417e8f1320021d3cc40931690f3036c0828f0b092a510477d829b00f61dc43c781011df20d9401e949723ee3bfc77b9351044a4f84781487784224adc77f48679e020a8443387770f5e19ec038856f01863de41b2921d081a3c0c1bd818490cf036c4208efb28824ef47804851818a030c36c4841807a036c91180771df20a4c0808f009053089c1bc8278904f02ec05385310a723bd41bd816a90270a1c3ec92a08f8b10b43ec988709f23c4437294fd1e251e4678886571e251da6782803f09260a1c3e192f932251b5e77a81c7253d1a563bd8835097244e4a098a8d0db23c4a349c481091a4eda058c0b11df919b601e82f10fb2554403b8efd0ee201b492080a705e20b2caa88eff11d23bf2291ceff28563bda1eec30f0cb2519a0d0c5231e023c4426984e1014e19b405e80bf0186502407f8ef91c3e1a4c77e86950dae3bd40d08eff0ece0f740df81bd1e1e3c0c2a798ce87bb0a7420987d907ba3c1401f94f924ca1ddc3d4935a87bb0bb43ec8365269e3bec10f829d00c202ec02d9095006a3c2421680891e0e130443987870c76200436e83dd05a11d9e7808ef91c3e3bf436b8ef505da0a7403084130fb202ec053937102d63c3c29885530b2644ec0df8f0730f6205431d84770d463c140f3c635057106862918f0109c23c4433694091df203fc70f84d30d263bf436b8ef50d2a0bb414e806108261f6405d808703ce0d949b88f0f227606fc83291ff1df600fc0d041e78a463c04176829d08261f6495a934f0f7647c477d87a90ee201cc01f8f05309e079a36bc36d10f11a5633684e12812631a349c0c3240119b626984fe8b3f619470f452389a64762251c2ad28cd0fbe781840b24d10b4e03580710fb23c040748f0b01b6029c01082f5250622141698f131e0e206431f848310820fbc78682a312590fbe07294b087c314d4c5440ad80421f6478080e91e16029c03882f5110a3c1c24180ad01563bd41f085411e1e47e403682a31dfa190c1b691e704b90f8677a80210fb23c040748f0b014e01c417a88851e0e120c05680a901560f8478791f909a201b477e86610c86638cc70845887c33bd401087d91e0203a478580a700e20bd44428f07090602b41f082d30b3e01b43218efc87c3120c40b881b22c21deca6d800331050bd670f87d91e0202b4182830105fe3c4c77e8eff0c820a3c90182f51e0e120c8f342f59c3e1f6478083011dfa0a3c1828f130c820bfc77f92030f7e21440728ef905ea3bd43ec8f0106023bf414783051e26190417f8eff240647c43b887bb22c20c0c78180e91e1602a40b093790a62000c03c848f2a063c1217ac1751e1a1cd424b869485a7029c06d80e91e1600843ec8f0125063c4c44280d91e0e133409084291e11063e03091190dae3bfc77d808705ea00f48ff41578602055c78382730c76029c212818f1e26486c9c480e901ca3c2c77c84172691063e31d806d014e1964788818f0042043c785418f81d212eca484157860209c41ba82730e5a18ec03680bb014e601452384391e263c4490f80213086387c442803505463c2c01b84950866054ec2b877882a3490435780a7061a45f477f86a502a23c1c32f94831df60b2c78082ad04e600ac11488851e15054640488a08243120c9f9411f814e01b44748eff0ef21f6c3b8882100c2008406c92a5061e)) (q (ReplayFast.packedGroup 6 0x4c14209836d2a3a1eec91d91dd22c21ea43eb91df0d9e0ca400484e70f0d00460588f0b01d208dc77c843b1dea06ec031852b1e024c141418f1300223c1c32b94fd27aa09547848f0f286217e4c59401181623c2c11b8ef90c7a3c2421d8ef500221504787853f010a617a29fc52b1e024c1421d8ef500c608dc77c81bb01623c2c07484bb244a482c42a87a300221504787853105063c4c31e8f0909b2029cc5885f10bde168c3aa93fd26f23c0a008c2371df210ec77a80b11e1603a42958f01260a12ec0dd94330a7e280ca74920d08e200441b28f0508be317c31d80c304ee0b2229fc52b1e024c1421d8ef501623c2c25d82371df206ec074943305063c4c31e8f0909b2021c0068eff08be0c2cc6942838a563c0498280b11e1603a411b8ef908763bd40dd8063097e1b942c38f0705063c34b6385392f250a0e78380b11e160a0c77e98790a7d161e0588f0b097e14ac780930501d208dc77c843b1dea06ec0318413036e3c3c2fc86cf0f561e8c3ed885527d6021c00482851dfe41ec77e83651f4d14ae11b8ef9306202c478580e908763bd40dd806301fa14ac78984bf228e020477d801f0306161c78398db1dfa0db417d88032a39161e0588f0b08763bd4226828313fa11fa295c0b11e1608dc77c80a70f1614d4783863d1e1102c621d8237030610ec77a98771e1e02c478087931e0e150415b983100d219ec0d08f650d461d2c78992e11df6164c4fe8b7716e21adc5b940b18cf60684789843b1dea08dc77c80ff30ee3c3c26592e11df606ec0318069014e1f64982852b01620abc77e836d2a3a213491d8f03247a4892058c67b03423c4c21d80ff0102007c89898db016114ae98287d90cf60684789843b1dea08dc77c98771e1e132c0dd8f070bfe150400e804f28663c14c2084251dfa117c157863b2a0e0d9413a443bb15a19ec21d8f0b03423c4c29580ff30ee3c3c26585fd25c23bec29882371df201a405385f70b0e133c3c98f0105221b3c3d587a30fb621148f985cd1dfe1d149ff8f028f27133c7b296c30f25161e11b8ef90a5610ec78598771e1e17dc33d81a11e26132c2fe85311e0e17fc0278f05291a11cc40b87a90fda1b3c2c38f010e660adc7b286a28d9f1f64c5845ff8cf6068478992e11df603fc040827b055e11fa2fec2371df206fc2c2d8771e1d10ee29582371df210ec0df8f0f0aba3c1c31e98611e1110ee29580a708763c0415b935301fa60c42fe85350b0a3c4c787854f09ae1574786989125a117f629582371df23c2431e8f070aa617f478645858b7a10ec78093531e0a08dc15b983109c6138429580a70a6a3c4c2c285530f2610d4786861131b612145a598df1df9161625e85bd08763c049a98f0509c603a4270852b0a6208dc7838471084a115c40b9221101a20bc2e684f90d6e1aec71281770c22272229ac4d9060a6352295c23702ee3c3429585ff1e0e3c2c27184790b0a3c3c30885351ad9161605d80a702d617fc78582370a563c1c77c863d1e1261ac21d8f0122ce3bf49a98f0501fa024407487b90b0a135c353984d31aa0ba49d145ff8a563c1c05d80a702d61ee40bb8f0d0cf608dc77c92e103423bec78998771e1e06fc2fb85350bfe3c043ec8413052207b423f87a72442535a2ffc67b03423c4c9708efb26a6459cc47452b8176029c0b581771e1a08dc77c8069036e456478781bf0bfa3c2c07f84cf0a56417c2098f651e0117f6784843b1e020adc9a980fd1e0a504cc6e98e88877138c9828315046e3be407484e10176029c21d8f07082605dc0db81ed1e1e18443d184bd0bfa45640b58f0928624dd420c89a68bfb08dc77c841303da1e8c42281b71e1e4c1418a853102c615842ac85cd0e8617f442a8065134e3bf420c82af2e9d17f6043808513563bfc77b9247083110ee21d8479315910ee11b8ef9082612ec03384e3260a03a421d800d23c9138e11b8ef90bfe62b221dc2371df2104c31e8f090176138c7828069009e425410884bb260a029c2fe92212476115c298816b06ca05dc21d926f1df917f607487a703d9138e0bb8471046e3be431e8f090976019c98280e91e1a17fc20984e303da3bf43d387a3050a61f442a8ad31e26021c31d8d848b4b066477b44e3846e3be431e8f0908e210ee11b8ef908260c54157809100d202ec27182911df608748a2804d006a030c21d8a0d29ee060a271c42116610a0e11b8ef90c7a3c2422681771dea169491085fd1e02138c78286a70c760a0c29f44e380d202ec0279095043a138c29f46a7897611c497a45fd89764d4c07e91472c763c1477d836508e210944fe85fd08b116960bb8ef5106208dc77c863d1e12024403380a712761a9c78098d501fa451cb1d93f11df618ec0a785a51e051a9e3d382371df205dc77a81bb0976019c07482f1316248942fc808530cd14fe78382371df21a9c77e98530c8e3beca45923b0fae14fa353c2371df21b9417884bb00ce03a441886a70fb605dc77a81bb122a1e1a353c2370d4d14ee11b8ef90976136426f8f091e1e18f4c5a85f9310e3c421f0cf071dfa0f8477d82130a763c4cc3794891c3e48ec11b87d70d4f3be429fc41327d50f86176806701d212dc06280bb014e614c78984d909be3c247878089085252041f08ad30f0e2154912864323ba1dc49108f1108ae627c1b286cf228a) (ReplayFast.packedGroup 6 0x2acbb980ab00223c4401080a701fa4a940778efc815700447888021014e02ac77e80b11e0203f495240b1808e02ac77e989d046e3be40588f0f02c23c0c0de841130ee3c2c25f80111e221b8c0238f0b122a2444842416180223c443718047004208dc77c830d129e09c4785990726ea12fc0b040b180223c44371802103b2011c11b8ef900d2029c26581bf01623c0c18680d904e203fc9ba8f0b02c3245420990848163132c3a288a70d9a20843e940ab80223c4401081d9046e3be40db8f0f037e02c478181611e021f6437180ab114d05860db8f0f01623c0c3a282371df206fc26580111e2200840ec8069014e03f49568eff240653243dd87bf01d220344028f0b15661a942818f090be2199cc6140b1899600447888021046e3be405398451e020c0cc6a40ab80ca0044788802100d202ec3eb87d324764e7c12c948b1e12084477d8435009a00d2023c0111e22008411b8ef900d2029c13d80471e020ac41558efb1dfa02c405580a901d23c2c0878f130c82522c3dd87ff02c222141818f0306d2103c1ef87450b09058613d80471e020ac477d82ab014e0044788802100d202c40748f0b021e11fc78940b1808e3c041588efb05563bf410980fd04f600447888021046e3be403480bb014e02c4c6a84b702c202d436482fb05f23c2c7898f030f1614d426f92f11e0e3c24787847b085217e422c8817103220348ee825b06ca627c2e4416180223c4401080a7008e3c0405898d5096e0aac77e827b046e3be403481611e26043c3c584df1e163c1c787847b0c8606fc569416180223c4401080a7008e3c0405898d5096e0aac77e806505623bec13d82371df21904a45923b02c248940df8f0f09a262f426d8f0b250e3c320b0cf111dfa19043578089076a3c2426a86728163011c78082ab1dfa09ec0088f11046e3be4174830506060bfc7898f031dfe19040de94c9097e132c2c28f0a808f09ec0088f11004208dc77c8069014e1f640238f0b01fe02c426780d905d205847898255054e3bf40328641082617f40db92291e1e1f5c3ed84cb24764e843c3425580223c440b08f130dc6008403480471e1603fc05380b1099e036417487d9062a09ec11b8ef91df6095477e88e9061a09a420c8eff082617f404382d9245e249491686bf176d09560088f110dc60ba43ec82371df21904109825922da48ec16c87d71dfe229c1848f0282c308dc77c80111e22008403480471e1603fc05380b1099e03641888f03037a10441878efd06163bfc10b82e904f602ec1b4921304ae47ac77b87bb03361ffc0a7c897033102c60238f0b01fe1f6413d80111e22008411b8ef900d2029c783814f01623c4c26980d9061e0c2c1888efd1dfe3c0c0438217082206f4a4984c1098e3c2478785a324263bda058c0b1008e3c2c13d80111e2208dc77c86e305e261dc78781bf01664e9436740b1808e3c2c783814f0be202c20a7c0ff00223c440108069014e190c31f8efd1e260c3c92140b19e0e02c477a80471e1603fc13d80111e22008403480a702c2053c0438089076a3bfc78484cd01b223a4185867282c3131c2c2414f846e3be40a78f030822019c07f87d900223c44c6287d324525a7c789414f80ce03fc3ec80111e22008411b8ef900d2029c91e92df1e261b8c17884c901661f543e9882310aa06fc0dc8f0f1dee13442d193ff108e3c22058c7d9062a08dc77c841301623c0c20c836b02c20a9c77d814f08aa3c320b0cf0306d608dc77c81bb029609ec0088f111dfa0e0c321896529f605842278c68816308dc77c81bb008e3c2c07f87d9062a09ec0088f1100d2029c91e80b11dfa0aec364864306da0c4cc6892068163029c03480ff247a09ec0088f11004208dc77c830d129e036478784d32c623c4a023c7d904f600447888021046e3be403480471dfa0a9c77d841304aa3bd40dd80b11e0e616c42f82831e263c0c2fc807f252502c60088f110dce1f6411b8ef9016207b43d387ab24161f6c80588a724523bfc7818f13044a44949f092391ded02c611b8ef90bf202c2141c47b097607b4b78988684ab138c11b8ef9008e3bf420982a71df6004478886e70fb209ec0bb8f0d09221cd412a8f070d325b1a12ac0111e223c3424884e1046e3be40db8f0f0c2212f40df889f139227148428f12808f004478886e704f608dc77c80bb014e0bb40238ef509c6018c78380b30fba20d40bb8f0d0922621c8a48f0f0aba1ee40b540b38fb208dc313406385da12ec23d8643310e20bc910923b2649011e17687d904f6004478882371df206ec0238f07097611ecabc404780c608dc77c81bb05da01940088f110dce1f6413d804701663c3493f84b9097a4c72059c047046e3be40dd82ed00ca004478886e70fb2124494480b1836e3c3a023c2371df206ec17680650fb2004478880890166002c784843509aa011c7868491310e20bcbc9923b0a624bec12c404781123c2426a8435010a3bdc0438eff016608dc77c81bb05da1f640088f11004201a405d97b522b24f548b285310a9218ecbfd9109321a3bec1b28f03008e172a031c2371df217e4787806301120214c2f8f0880c708dc77c85f91e1e06ec176806500223c4437387d904f6104c0db83291e0e4a5c3e94011846e3be421d8ef500c606ec0588f0b01d2004413d82b7055e0ad47808efd1df6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x120c0a98f0b099a13449368f091e1e10a4090881b0ef602b44578efb007a01e2056c0111c3e10a409088170ffe0224241830106ca09ac34a876501ca02b477c837b07de461a0a9c0111c3e120c01080bb01d207a477d88af043a1cb49fd8f050d4e00fc40d877b228103be18080210176029c44284611e1603bc01b915b04da08b2077c0111c3e0c0401080a7110a3c2c24a86e102a64502033c0210022387c05380ef1dfa228c18094411df6019c0f48f07110a11bc7854237a36a09ca0f4c0111c3e00f49cd8f09099a05860f48f0a81df018c78980210022387c05382fb01664ab406c8eff05ea480c8f8877101de3c1c26480b081df004470f99110022387c24f807681670bec01080111c3e029c06b84b700ce02c4783888509b613547858f0f1e121b8424a98690b8607140e582171dee3c0c77f83bd2836084c77d40b189061d82033c0111c3e0b4c05640638042004470f80a7021e0c1478580d901d2125426e84d91e0e3c2494a881b0ef6019c055939b007a3beca2080631df902ae0088e1f051e0a6c77e94411df5019e0538021021e3c2c0088e1f09b23c2426e8f07252a206c3bd84df1e1e125407480631dfa19a403388a100ed019e0088e1f0176000c01f803d1e0a3bec457821d27f60d941bc928a80c7004470f828f00f5011e20b8ef8802302cc31d8063002205847804011816618ec0588f07008e0044788806701de3c2a033c063016618ec0588f0701563c4c0088f11004201a405384bb08f61b9c13e830f01b2136429d8f09105e10a4b0f406380223c4407e8f01053e02cc0558f1300c63bf4334866300223c4407e8f0101fe3c2c37380b11e0e11ec25d863b046e3be405380671dea138cc43882f106648843ed845d114e14c40ecd76f1e05019e0318efd00223c4407e8f0101fe3c2c37380b11e0e11ec25d80db016618ec03382371df201a405d81bb03b2621c4178833105648843ed84590d4e1174453800d08523c1478188551e12013c959909483b302cc0558f1300c63bf433180ff1e1603f478080db018a18ec0588f07008e004478882371df2029c2f885f91e1e076417582ef1dfe3c0c7d3875506ea41342f741d9837611ec25d806703b2204442a800d08b10766373927c80c702c478380111e2203fc785847b097603f478080db018a030c059863b004208dc77c866105da0a0c03140b381623c1c0088f11004208dc77c80b31dfa190c0ec80c3018a036c07e80ff0cc23c04785806305da12ec23d828389c63f8456941d981623c1c0088f1101663bf432180ab1e26008411b8ef900d2029c0ec827d1e02043c18285351e16036478484bb08f6137c2148f0f08b2450c8a4427d9dfa02c40558f1300223c440108069014e0a2413e80d909a60f84785427d80223c4414480b11e0e190c0558f13046e3be418583111dfe3c0c901916b114d07660588f0700223c440598efd0c8602ac7898047004208dc77c8069014e058478086e705123c2c26980d906223c0c2088419167505860588f0701563c4c02380111e22008411b8ef900d2029c08783050a6a0cdc78580d91e12102c07484bb08f6137c2148f0f08b206fc2fc91ef102d02ce0558f13008e08dc77c830f14d2511cbad9863320e3bfc00e8efb0102021c0588f0700ce004478880db01fa03fc7808f0b05d60b6414a84bb2e1d02c60558f13008e02c40b080b31df6076477e989b2eb507660088f1101563c4c3c58f01016203fc78586e701663bec14a82371df2076441987db114e3c0c417923b02c2030c3ec84dd014e0bb4109827d0652095c77f840b06ca4604b9283ff08da11a41dc9174816705840088f1101563c4c3c58f01016203fc78586e70186618c77e82ed0512076441987db016507660b080111e2202ac789878b1e0202c407f8f0b0dce1f6426e81d908d10956c788ef482c3004478880ab1e261e2c78080b101fe3c2c37387d9004201a405d863b0cd63bf4176828902c21f5c3ee923b106a096410882131df6013401a81d9885a10d47828f09090e13d20b0c0ab1e261e2c78080111e2219ac77e828905da02c407f8f0b0dce02ca058c0ab1e261e2c78084dd008e00447888021046e3be403480a701b20ba4187830b06223bf477f8f030512085c058863b04b248ec3eb92dd0d7102c611b8ef901563c4c1888f03037a0c2c77f80870f163c040088f11061e3bf4144806505d21f6402380b11e161b9c45387d70fa648ec42a92b5097212f41b88f091e1e3bd421a85ce8157011c0088f11015618ec320863f1dfa3c1c0ec8efb30c6030c0b041d980223c44055863f1e0e190477e863b008e0764061989b04e507660088f11008e02ac31d863f1e0e19040b08efc836f0b64193416181024fc4b6140b181fe2182055c0b11e16004478880ab1e0e011c077c76f1e0a11d4023876f01fe004478893291df60a64b7e8b4c816302ac78380111e22616c78080fd0dc2011c8a38c5f1df60a6443840ab808e004405580c501623c040b080ab00223c440588f01036e011c07793f11df906de11b8ef909b63c3c2678f0b0bf2011c0db860f16f106de0628047002205868a38c5f2df902c605584d51e12022411b8ef909b63c3c0df84cf1e1617e40088f110dc203a425b80c5008e0bc4058891109ee317ca0940b1818a011c0088f11052a1ae2055c0111e22) (q (ReplayFast.packedGroup 6 0x8b478440ab808e0c3c789802500ce3c2c372830d1e060c1c77f82e90fb2004470f8f11054212545a8807704d23bec9ea80aa81d302b43bc840d0fb64faa03bc08700c200f414982d9042a01dc3b8877924821f6c165925d00c60c941e686b510a902ae10e80250022387c1508047060e3bfc1878f1305d2035c064806d01763c24352811f271e3c1402d8035085a3c1c241863f169e09a46c04067a6ce011e03680250022387c05380471e16484478480ab1e0e0a7403340ab808e3c2c03680a7099e036401680211e22197c9ab4067808e3c2c03680a700ce3c3c26888e901b23bfc01081a11e261a9401081a11e263c4426880250022387c28190890cda525447e4067808e3c2c01280111c3e019c24184811e2206847868f13015606fc0e48ef902ea3bd2055c2f10852130404487d90022387c03080bb014e48943c39221100202ac447845f1dea627c1bd83651e06103493440ab85e21f640088e1f00c24e7c3b8863b255e483c77d4067898202240238f0b00da00943ec80111c3e019c78881a11e260bc40558765144218ec01e92af1df502ae0088e1f03963c0c0a892b880cf10a401287d90022387c053802101b2134c78980670241011e03680250fb20c540088e1f00c2029c0238f1100420a84373849501b212dc055875f1e0e616c78981cd09be136413c8f0f1e120d9434a808901d23bd41bd97ff1e0503a62a091631182000c40d877b015902ae0088e1f1e22125401286e705421f6405d80a701563c1c33584db09aa11947898f0f1e122d44135826502d603a425140ab8c76004470f8495004a1f64c2d8f1309b23c2494a806790361dec9de4047804a004470f80471e0e019c31d86591e2602ac14e80111c3e02b401f803d04a102ae37284bb0022387c23e87d90ee21dec40888350b81019e0238f07004a0c540088e1f014e4abc77d803d052602b43bc87db314e019c13981cd28cd019e0238f07004a0c549578efb0022387c149803d015a1de43ed98a71e863c4a031c2eb036d011e01287d90022387c030865f2906063477d8f0f007a0a4c25e80471e2608a417882790d2a4f54784808923fd011e32f80a709ba02aa012c0111c3e3c040318f11004a019c78580471dfa0c0432f846e81d3072477a40478022387c14580671e163c04012806f008e004470f80a705123bfc90191f10ee20a540748f090122036418283031e263c0c25f92e281d30a2477f8f01008e480c8f88771052a03a40338f0b004a01bc0318f110022387c05384b925c63c0c18180d9121a195c78986a5121d0a56179808701d2019c7858f01004a004470f806101ae12dc26d92e31e1e3c0c577832e851303a40b08f0081d3019c7858f01004a01bc02380631e22004470f80a704f60acc1568efb1dfa03a43b891f13206522c77f8f1309ba4ab2074c0111c3e03a493b40679e025564012c06709fe00920a9c27b066100960338f07008e029c78580251e12054c77f808f254a3bf40088e1f252a206c3bd847d01d240920a9c0251e123c1c0088e1f1e1611f403380631e22029c0a98efd055a0f7495294291e25054e02380111c3e4a5440c91dd0516480a012cf071e1612ec0088e1f08fa03a40338047014e02449528efd004a054c1448efe82a70bfc19a402580ce029c04892a51dfa3c1c07480470022387c0a98f13060a036401282951dfe55a416883e70ca23c0a14ac4bb0022387c23e80e905130bcc421416185fe0cca0a9c0111c3e0bec14580111c3e03a48d140b38022530a033cf0700c6011c03380d70665019e06b80d101963c440088e1f014e09ec15982ad1df63bf401e80671e26522c3df91f110361dc4a7c8ef9015a3c2c8fc84cd1e1e3c2444798ab286d02b623e914080cf004470f803d0176029c0d084df1e163c3c074939708fa627c1b280ac808f019c77e80b31e0e191c02398011e2502ce0b080111c3e018c788815305663bec01e827b0c7602cc25b84d509ba3c2478982831e0a10b49c0846a8507138424484b125f2109c8a086b10ee2202425040b38022387c0318f1102a60acc77d803d00ce3bf413d863b014e44e4782848922821dc48f8950d1e060c0c055404780c6019c77e8153065602cc785840b0022387c78882b31df600f413d847d0fea450478787710eee47c43d4950d1f4a011c781427d892617d49a09140845b1a9427084c5007e1224258880e83d30c1419b415380ce3bf431d80631e224cf41998f1301ae0c0c17f86471dfe3c1c89c8f050d4611a49ea918908463c240a98161aab23c2a0a9c4c50022387c07484891b0e5002077c7b30ef102ae03780ab01b102ce31d80a703423c4c3238f07099e2214055c02d08d1019e031882d1e21018e0088e1f014e0084031863b0156019c77e806d1146510477d80b31e0e18fc789810f02c102ce18080111c3e11bc4d9406780c6008405386410c863c4c783830521c9018e03180111c3e01bc78384831396018c037806d00d619eca97962300cd02b6c10803d31f9019e031806f00da004470f8f0709063bf4035952b1de9018e0088e1f0546018c78980210cf6004470f80a700ce02b477e867301664ab406c8eff05ea0c0c04392031e0648ec8f8877100f6004470f848f092e3c14786930d273a50bc78740ad80ce018c78980210cf6004470f80a7254a12dc0778f072a76) (ReplayFast.packedGroup 6 0x41ca8098ca80ef02ec053816b004a036c06280bf0022387c08292851e0244c482f92b105de188439681d91df9011e0128011008e019ea048188808f0094008804700ce3c02023c0471e26004470f8f0d0926138405d80a702d640041b2802501b6031418a81070412081c14e807b0eee1dec3d7883500ee17d478785ef27961d54781840d075215e42bf8d1a80ef621c3e28f111e0a195c7ce92a8808f3c3403b8f0105e2011a03bc011004a019e0808188808f004470f849309c202ec053816b2002009406d80c5062a1b940838209053a195403d85f50ee21de478788210fb617bc9f587430e5210343668f030c760ddc7a540258022387c01280671e0e02ac7858109008e136c26e8f0f1e2606fc0e48ef91dea05d478684930bea1952023c0671e0e004470f80471dfa042403b8ef5038e3c0c053806f27fe3bfc0d0877123e2271a03bc15101563c2c03b80671e0e01bc01280471dfa0bb40088e1f050e02ec053816b06ca06843b891f1256a095c12e8eff000a18ec0478f9d260203647848f0506160a0c78941a182a202ac78580671e0e004470f8025008e3bf4143812125a905460558f0b00ce3c1c03780111c3e00940238efd050e1f6405381511e064ffc77f81a10c76480c8f88771036e154c95541b78022387c01280471dfa0a1c0558f0b014e019c783806f02a23c0c9ff8eff034218ec90191f10ee2048478281091dea07040e48ef71e1e02342aa854d01b23fac36341a182a23c0c08480ab1e16019c78380111c3e00940238efd03423bd40e48f0f0a9a3c3489c8768834302ac785807700ce3c1c0238efd004a1f640088e1f0aa615747868f0f092617d49ea88131e1220bc27987c52825054608480671e0e071c0e58254821302ac785807700ce3c1c0378025008e3bf417680111c3e0a1c3ec80a702a23bfc0848f05007e12240908a210ee2022400591f11e12095c26a93ff06d23c0a084c1511dfe023c0558f0b00ee019c783806f004a011c77e82ed0022387c3ec8061014e10b4084922501123c2426a93ff01b23c0c18581a12b2e45620d0c0671e0e022478484d5227104260a88eff011e02ac78580671e0e01bc01280a7021211a49ff80d908ce3c0c1859596821348ec0338f0709aa3c2404481a108d618ec08441a18022387c03080250fb201dc0238efd05da019c78384d51e1202243c0879b050e136c78794310fa602ac78584dd1e261b94194840b01ae054477f80a703423c0c0db8743080e4ed41b283ab077a095c99b8ef6836f14c401280471dfa0bb43ec80111c3e018403b80671e0e135478480890f12213c0558f0b09b63c3c06b81511dfe50b478685490aa25c0a0d0c025008e3bf417687d90022387c03080671e0e135478484db1e1e50c43e980ab1e16137478986e5293105460558f0b00ee019c7838025008e3bf417680111c3e0a1c3ec8061014e021c10b94c92876489431d87c910961dd40908f05085a4f549a684691e123c4c06b86a50dca421416686cb08160f3c97f8f02824300fc2449140823f06ec77c410980ee00940238efd05da004470f82870fb2018496940ab80ce5074783407780ee0424785407781563c3c01280471dfa0bb43ec80111c3e0a1c03b86d71e06019c783806f097e12e47898f090122455a084c0a700ce3c1c03781091e261314784921122964562084c0ab1e1e00940238efd05da1f640088e1f050e01dc36b8f0300ce3c1c037810922ad02ae01280471dfa0bb43ec80111c3e0a1c03b86d71e06019c783806f014e12f426584c31e163c4c7848311242101de0338f0700de004470f8025008e3bf414387d90176029c800816b0aa615747868f0f097a132c2618f0b1e263c240d081092422125c9de92df06161dc478193431dfd019e05d80a700ce02dc03b80ab0a6240040b54067808e3bf40338f0b01d2009417680111c3e0a1c3ec80bb014e1d842408f0d023e04841b281511dea05ac2a78175075a3c3a0a8c121008e0b22090c0471dfa019c78580e90022387c012828705da047c3ec876108ee3c142408f0d269e3becc278ef902ea3bd40e4914d1e1d047e0238efd00ce3c2c074802505da004470f82870fb202ec0538077015614c40b5836510e503a632380e8815701dc035811f0982131c78480ab1e1d047e0338f0b004a011c77e82ed0022387c14387d902ce196c074c64303423c4a055c0671e1613440088e1f014e4844055908909f902ae0338f0b004a011c77e82ed0022387c14387d92aa23c4c0d0830b0c863bfc90187bf23e2206c3b8845b000e0dba03bc025008e3bf4008859e80cf113401280471dfa0bb40088e1f050e1f64053986f07c211f425d8f130ec218ec0338eff011e0c2c06c806b1dea02ac45a80768157071c0748f0280cf011c77e80111c3e009414382ed09761f6423e87610c7661bc789844d07c2019c7818311015603a477a9345011a3bdc0e293151e1d03a60e481e28157011c77e80870976004470f847d004a0bb414387d900ef01849384067808e3bf410b80111c3e11f401280471dfa0bb414387d92942011c1b48efc808f004470f80250fb2011c174830f1e260c1c77f830d1e06019c78580ab1e0e11f403b8efb30b63c4431a8f05007e0a7400880e91c3d02ae0338f0b008e0c1c77f830f1e26035c0088e1f0156286c32f8f0527aa))) (q (ReplayFast.packedGroup 6 0x387c030802501b6004c8ff40678022387c01f80668027002c78180071dea021c00080091dfe004c77d821f00ea4d940334075804a030c0088e1f04f60a1c1388efc80cf009406d801100e6387a009cf030022387c00480071dea071c01280db06d601da005cf0300163bf400980671e0a02ec0438eff044a02247848025017e3d5c77d800906ca001c77a81c701b6004470f80751e0201de8ef91e1241d01d60038025002204040c04067802600240008365000e3bd40e3802501b6004470f80671e0204147858489288a01d2033c013010a3bdc0048365000e3bd40e380250022387c05d80a700ce502477c841123be49643cb819b1002053a033c365000e3bd471b80111c3e1dc414e812080270d940038ef5038e009406d80111c3e018442a92250f46482c00980071dea071c01280db0022387c03080bb014e3c2ca0481051df23c048fb8411271a3bdcc6b98388027001c77a81c70022387c1b28013242e3c02023c21d27f5004e01280db0022387c03080071dea071c912920b06ca02ec05381010e9e3be4396826b23ee1e6477b834b254e47a2006c00d10aa489490287712476000c00797fd00ea097c782847d0c7644e4783400d804a041478580071dea036c0088e1f0012477c31a91611e0a1ddcbfe400b800e09341c140078016058c003800b004a004470f800d1dfa1d3c3958046801b0094003810100160044009800d1022009400381011df20414785800b0a62036c0088e1f017611f425d9435118211747898f090c76547c77f82f3102a06fc4464047801a20440128007020a3c2c00585310186004470f874f115e18ec77d803d008e51f42ac8f0732025012023c0250022387c003874f0c7604147858101001614c413d9397002706242a98f06801b009400381051e16002c06d80111c3e1dc40068efd0e9e1cac0098f0d0aa6152c78391b508fa011c412924c808f009400381051e16040477c800b00263c342a78f0f0bf2003477e87a301b60decc8388751e05004e00580250022387c003800d1dfa1d3c3958771020a3c2c06d80bf017a02ec24988412ffa3bec78288af043a0de49fd400d8ee2004470f828b004a001c0828f0b0016036c0088e1f26123c342a98f0708fa01ea003c00b000e3c1c2a98f0d1e02011c77e82ed0022387c143802501b6004c2498f0b001a1a4c3d4863b270d004e00580071e0e157478785531e1a004470f8f01008e3bf401280db10261e9c417800d1e1612f42fa84f309f21f14c4394130dca2664788400d8016001c783855d1e1e154c7868f01004a040c77c81bf0bee1b3a003cf01008e3bf417680111c3e0a1c0058531000e1dc440891f1001a019c07482590026116a033c00d1e02011c77e82ed0022387c01280db050e55447898f0b09763b9431d8850801b001c3b88f01008e3bf4176800b0a62004470f847d09023c2c78680e90a9e003478740078022387c78080471dfa0a1c01280db000e01ec23e84830902502478887671e19001e0088e1f1e02011c77e8287001614c401280db06ca001c787854f1e1a120403d400785da004470f8287004a131c03381bf1df25024c2a80ad0f2a001c9af87be80cf009406d80111c3e01840b380e91e1611f498380010159011e780800b004a036c06180bf017a004470f80bb02c6011c78385530ab215842ae8f0d236a51f47878279280609ec231865f1e2600d478884cb006e1b8c13e8066808f002c0b18f01004a036c06180111c3e011c3b8920f1df60874138827b055263d403d40479022002c0b18f010a62004470f80471e1e131c03b82f105d63c4cc7b8efe80ef004470f8f01053a490401280db0186029c03b8f03001a18ec7bc92af223209e443b8efa801b131c408802501b6004470f806108ba117c23e800d28120eb442a4077898e204401280db0186004470f8061039621541a7818e808f002c29880250186004405d85570abe4dc48da940930aa09e425d863b08b9002e01280db018602fc05e80111c3e02ec053816b06ca40040238f0700ee3c040058efd06f60e041bc8f0305de103414e98c10ee21ddc3bc87fb159a1ebc3ed83a9064a0ca40558efb043a4fec78293890c7619f443c40ab881a0bbc1b28025018a030c0088e1f014e0b6434b8eff320e08941688ef907560824c2883da801701dc78080471e0e02ec053816b20020d9401280db018a004470f8061049a0a1c17680ab0c8e03a47898f0b020e11f410481fb00f6204c3b891f1159a095c2f7800b0eaa1ca49128f032a86070c2d240ab80ee3c0417680111c3e0a1c0238f070176029c0b5900106ca009406d938904ba02c478291f11e221dc4b104077808e3c1c05d80a702d640041b2802501b6004470f81051e1611f403b8f0306f63bf4145807b0ee247c45668ecd004a031406186471e261d54c6c4077804a040477c81051e16011c78380bb014e05ac800836501b6004470f8061037a01dc77e82f9269e3bec055863b0c8e190c7898f110c6a3c14a8097fd1e121dd4a8f92348157009406d80111c3e0be49a78efb02023be40de81051e1611f49c486c10c9e3c1203bc02502023be40de80471e0e004470f81051e1611f405d80a702d640041b280db00c21d3c31d840f271263247828f09319a51ec3b887751e261fec8fa82fc808f009406280111c3e011c0ba932100ee) (q (ReplayFast.packedGroup 6 0x46645df429b85125da414d42a187c60d2c9df40ab82c646f405597612f6d0a6e2f88bc0852b17947d1429385122ef2147c64926950a262be85f10b062f042bb919917950486005867082130484084428799ca13ac66c428391061d32140c7552bb909f60ca840884bf06ec93242598cb229a212ac7250bbe1b443ab4251883a106cb598758847b01bcbae422d9d9212b476342298872119a111c0fb1ed1087e392875a842f4bdc3ad42159fde3c8416e8ff084233c6c7ef82dd1fb908061e583d51a11078e0d88051035d076605e80c7041d073616396d28393081c8d741c584ce0fa4ba941c38bb21844267856a836f15ec22996352355068609f85290e06143c288823d06c1063e3558f5f076106361a197b32e19059e21c846a82cb146c28c912c82af1cac13591ad2ea6058cbde87030e02159c2b4976d09b6077c23180d92e8a0c0c03e80ab05710546b4c9602829f609461e4121851a27e208fcd0719120e3c60d410993f20a2c13f8e82820f175cbbc40e9a76618e205dc4ed0dd102e605c909120920a0477940b993d23a6c14d9026816f39c42fc8ef08167142c28797ce816318e43808360815f3e249a540ad8c42118c33740ab80ae01340c240a787da1072043c09109ae508203dc6fb0e060e1a03bc4530c9901d667a84891dad019e2c689e280c71ac433f86e8808f4fa41e04037858e581a012d7270301005637e89b08027077c2f74011acd215b2006c5fb0b72375a005c7010df20e12004c6b10c2e512a003c53d004e5032002c311284900060038ef500224db400080b9004a004470f81011e020bb41778efd1e0600240058293000a3bea004c001004a040478082ef1e060bac77f82f11e260bb477e80b9016a001c77a80111c3e0024783800d0ee263e429888270a823c343c18f0e801b0094a0480111c3e040478080091e0e11f406d807a801300041778f0305d63bfc1788f1305da3bf405c80b5004a036c06280bd0022387c05d866b224a0dd41be8f4b0a626304c7c87708003001c77a802501b6004470f8001016e00340049408801b001c77a80112c7d0026abb80091e0e004470f84bd097e3c3c789866b031900260038ef5004a004425d94092c7d001601280c3043a09ec139872d017e02f40088e1f01760dd49fd829d1e0a055c7804001804a02fc05e80111c3e02ec00480011dfa001413d800b06ea0df414e82971e023bec10e804702ae3c12005c27b000e3bd401280db0186004470f827104ee471c77d829305363c0478881050202197c7858ef91e0e005443d4005800e3bd4006811f001a01d43bc87db0ee220440038ef503923c3c0e08ef70012000477e800500163c04012940900260dd41be80371e0e019c77d8451004a036c03186e527ea3c4a033c0252812001c77a80c3017e02f40088e1f017608740238f0509121a9c212895b0c76115c78682730a6261643c18f12806f0094a0480071dea072478781c11dee004470f818d0b421992009c0252812003403a877b106a1dc492080071dea070477b800900023bf4002800b1e02036c06180111c3e02ec05380371dfe004c77d91c705523c443738495257a621a01bd42b04024f8a009c215256d003600480011dfa00140058f01000e3bd401280db0022387c03091ff006e000c01f803d240a3c1477d83650155001604380851dfe63ec77b4001800e3bd405980051df6084c000877123e20db412b40058012001c77a802501b6004470f800d081600043b8877700261ea477c81bb26b660e2000c0b3004a036c0088e1f00e601d40008004802747c43c780071dea00940088e1f017608044e393130a4500360068f01016600240038ef5004a030c0088e1f014e004c00281c1039206ec77b8f0f1df2502403a877123e2019c783986f1e264bb43aa8365080a4ad43484067804a001c77a81bb1df250240e48f0f03823bdc0598009018a02fc05e80111c3e02ec2d0806700ee3c143d086e70dca1e443e1407780b610b401a8211044609642ad863b2601019e01280071dea06ec77c940903923c3c0088e1f0912124c0338f0480eb00940038ef503763be4a0481c91e1e036c0088e1f2ffa01ec782985509263c1c033d30d1e1900160068f010166001c77a802501b603140088e1f00c2215491291ff299a1dc491d80050a6201ec12c84530c760592009c0071dea009406d80111c3e021c04280af1dfe3bdca7287bc801b001c77a802501b6004470f81011df206ec919400b800e3bd401281011df206ec0828f0b01b603140088e1f00c221548ff8771000600fc03d92091e0a11f429893211e0d00260038ef5004a036c06280111c3e018478181c700263c040828f0b00123bf41b88677051e4d3c788800d1df500260038ef50022387c01280131e02040477c800b1e06036c4578efb007a019c8b7807300124d92033c0111c3e22bc77d803d004a1d3c0038ef5020a3c2c0e380db00c209ec14d924d1f4e3c441138eff0cba62043ba84328027002c0088e1f00260a4c14380751df6087477e4013804a036c0088e1f000e3bd478181c7002619dc77e40138016001c77a8f03038e004470f8061004a036c00988550ee2019c7828077006e00f477d80ab843a009406180bf017a004470f80bb04f209c431d8035212a10b478482a91e0e47b47884077800e3bd478181c70022) (ReplayFast.packedGroup 6 0x4f142ed97648ec31b5c4a095d700de15b429e846f11b91c6e3a786d70d3e1d8438d8963135e266c4db80d1019e0334037806d00d625b42c789bd080e1b744d186b708a63f3c46247618dae1d7e06780cd00da01ac3918383086a27d4b2a8405229e166c037806b0a7a431c01d474f8dae250447b839f072226e44b198030e37466429e46d7933626dc06880cf017e01bc036806b00d21b5c47b83370e361d3c3af876112c60e644dc85930b36268c2b68503007613bcbaf82851d251d86a5498110d451d7e36b871b019e02fc19b88f7133601bc036828b053a4154a5684770c6a414a3a7c0cf017e1b5c19b88f7133601bc036874f05160a749bf90548e9f1b5c38d80cf017e0cdc47b899b136e01bc034874d0c6a249c18e8eab298a3aca3a6c069295a09fc3a5c2851ced1b5e122975109661b5a39ac36b11891c6e06780bf00da01a447b83371d691bde036806b0dcf0dac1b48f9e8dc7185c0c746e180da01ac2e7c5cf20d91b5e4cf85b911911b3e8b486cd83162a3a365cfcf1f620da47cb46c98d621ba2363ca790726298235fc58d0a791ae6386870f12dd1a9e19686be86931ae48c583490e061a9c09f83630a5a016cba68034893f127c77391cb21e51b06827828b1d4d1afe10384208d7304fc8d0918d117d1ad609f918b0e0614a2260c3090981127e94c849f1db50ac69f482b08d4f0d1c8c546998b261c84b43469781f605fc62f852e8d2b5aacace46938dc21b9c86546918726321a331c74521b1194e70695bf1ba9175e3ab8408854f013410e82a70102175c06198630ca61cb405e80691f920d0c21c80ae8ca7087402682a70bae020406198630e5a02f403486530cc61a42222d1470aae1082212c42517f62cc41cf8d06884b10941ce9774884b306c1d08afa808b12d40228471084a1a9c40584448ca701a4026821d054e02040619863017a175ca6586530e5a1a4693083430cb119e60638a37080919de1cb8ae6829b1cbc2b490fd0e060532336c31b06462f6a335d11d0a5905366ab96dc810b02140a646698cd219ac6978399166d19ae1cb839516e919a658c8cab074231ba333cc6d07422c5a332c6b1171d1986396838786860e1a32dc4f71b751966382851b8a36146401a46558caa196453b8399154519661ca83a1151119565228a57072e29222c2c58514e119467b58d168c9f15d42bf8b6e86e71f9c1b9464b97222bcc18f8b408c930a5ca7c46418202105c19a41d38c26074c30541038eb61834081860a8c7f1c8c8d8463d8b6616ec05246218c423412313c0c1018617549b0875c8c4336341ce8c188bff17fc0dc81c11f0917fe7b78f7e8bfb531c72b81bb1c7917eead28e068a5744a48e983848a0b141455c85b51b550eee0eb83bb139d13e629584f9152117deae1886b2da517d61b6892a8a9b15348aa45d78102030c13845cf86da3ee22e6c5bb0b6e2aa22e5c5130acd1726b0285b92c91170e88386e321850d4e20083530fa117060ed81cf083a497a2d2c1050a050bf618382fc8b3f106cbf984208b0f1bf438086708b0b579455145658e5217543ad4561845219e22afc39118d9019e28580670b1a11bc1b7855b885a149a2acc9ad19b1155e07d93288aab074410b4551891a11cc71c41698bba05a22a7c031003e05222a6d78d21f9152e63d83991685152613797528a7f58dc52e452b94ea13e627c852b154914ee8bb8f628a6b0324202452b87aa29da291c0dd1fb114162d985bb15a913f6b158aca89f30f3c1e58a8a89ef1acc14144f5952e16e42d88a9a89e757e41ce95f689ab4dcc2e884d489cf2364aff44e3804e52d226ac51312164df42b244cb8dfa15a2264c39d1a6d1316a3585a689870f3c8b444c18dfa1c0c9ac44bb97ce160c5ef44b9823649ea258c58d22b2119c26d93aa89475c5438d8cc486df04bcb33410382060dba17ac71105e912863899638893f11ec4ce40e181c24b2222ac02f08a9088e0348222815b1cac056447f820a600223ac0dd239911be2c696ac88d31cac3d6445f8e8637da228c73308a11176285961a88b71a84424445980d25fea1a8c3512dc9115e28997c288ab006cbbd44518e1237e2227c34d2cf910ee02b919a86170c2c9d644358df6549a03ac07519ea120423c84731d9101d603a8435091a121476a4435a1ba124c762407580ea437a219c5950c1510a61868276884f1664a9f92ee87bf1a1c1ef4423865a5efa208c6b722f10fbe30d94af0cde0c3c1c043e184da08ba1efc71b08a61bda1eec1ff2e250f6e2ca8528879b45fc9978528876b28bc9dc43ad89fe184a121c2430e6d099e133826b0db10e0626f86da86fb1d2428286ec86b30d646134379a7a245449d5437183fe183a1b7c4d300090bce179852686b316ec2d985b714da3124bd58c34869f165c309407580ea43ba197c69b296d0ca6a5c84ff0c150c9eac9957b160e0e846034313aae60c4c63b839d19850c4e1c783931a910c1e1838e150d7a3862183c6b30d6e384a17fd5632cd50bf670b8e1d0d62386a030c08300c24862057c0af0f8d0bd630b86bd0c950bce305913d0c190bc630d966485d31a048ca42d3867e0d62168c1952ce508de1c38389061a08da166c30d04f10b2eb90835c85931adc1414251a0360fb412842b1ac9e060214dc2510eb50a4e1a193d685130a2414d82930ae2)))) (q (q (ReplayFast.packedGroup 6 0x3442b7806d11321db4265878103ca0c5401389bf14021bc427589da80db001c35c8a0b0e6e52743868a18804f22643b685b70cf60c5434e89e713c21bac35889e480471b8404b856d0022005c33d80070fbe008c4a484e32ada3edca4e8027079226a45044023812e15b404a88ce80231dec18580110b2e1afa008c00700d601a40c380d103fa004200bc1ef000e01b403580690046005c0668919057a09142c681872dc203440fe875e8b1b0334003858d0fca1dea2c6c1ef019a24640368069057a091400894d30e350c2e04a88e500d601a41858181027e1b32185c00704160042066c0cd0ed2033435a809501a21d32066c0cd012a0c2c2c8858d0e990c2e066809503de01b4034830b03ca22e402f430b83de167409f8764819b15bc003806f00da52ac2bf871b03ca082c2c8812529a6183c9dc85bd0792175406689f507c65f04802830b2352229445489690fc218e411882d3130a1a0c4c7430b80de01a44ec8a330d06127a066c3c9099603349ec9733235222ac44a819503de01bc03680690d7225a432283930ce654bc47983c506160af22bfc57f0ece15b23c0d08f09951da6068800700d601a42bf89048ecf16cc2d889da8ebf05242bfc0970a79138e2c1857f137d132e26584e3293d132e26581e50996025c3af84cb03de1d9600387e50ada14f44e6893c8ebf132c04b84cb0e9f04fc29e44cb83de01bc03680690996138c2b6859d294a01d4436863505723fd2271d1b9000d132e3a781ef00da01a43af84cb11f6091415c44cb8e9e1d7c037806b00d2138c03a886d0c6a0d7438184ca89c7001c271874e8ebf001c011801723f605223a7c00700d201ac0c081fd0e361d36467856c8e37001c035806904160602271c17b084107be036806909c63ad431981ee8dc3164406840978b1a025c9e546b98d721cda36bc007019a06ac9a5915d0d9f4f6420e46c5852e0a2c81146c380de01aca6744e384f6423a0f7c74d051652b20f5c1ef015207aa20ac477200d0256003806b00d207f404a420f8b3603420f2c59701a3001c03580690416061a067c6b11b25025e09f84e2812b04dc0c0402780de01b403584352785001e3678027072e025400383a111e60914ba888c309661052013c6cf0dae0254013800701a2033c06680bf12fa27541ca8919012e0ffc4ca83cb0ece1d3c241847708fa1b8436186c508a628542c886350ada5d440f28503041e3ffa362c69d14591b0e036806b0e363eba04bc345231a26c43af40958d9e1b5c0038fb30e525d9404a91a5231a1d7a04ad15d074246948c6824500bf22ec2dc88fe804f001c36b86cf004e3ecc3949765232645740358069030e46948c6875f00d601b421a89f52f020e84361805f012a16042bd89ee812b270c2ba89be80bf01ac036843513ea5e0404a805f0b7226fa04ac5b913dd017e7d9872900d601b41c183c9302201bc034805f0b7228244fd88b70d06114c49491c9114a46fc76b8f53012e02542e385c50d8a47fa361c2451175009e0358069030e009c003806b00d206140ff813f0d9e1b0c36b875f91ca1b362dc8a048d870e5c46184158b7225aa013c00700d601a4a5f40078dae1b3c037806d00d61d7cab384350d9a001c20a853d004e15a220ac06900d61b5c4ae818703c2061436788b300da0e0c1e4836500de1d944a6857b0ed25d944b0962512a6537434191ab1dae3f048df88a5113a1b1436185c7100e485c20a476980d601b421a94a303cd001e366806b00da1b5cab3843500d206140c3800729461da40f3d36f151d001e03486cd00d61b5c367839d030e07840c2839b123201b4ab38383079210d401180172eca001c51f962503fe28b40a485270f0e01b403488b1100e105418a81e7057d1b36035806d0dae559c1c183c90d9e1d7c36697652c4a0d2c1c480270f060e743c04787ab0628ea3c1c56f12c225744a98683237e1af41ac46cd8d9e1b5c3af878312ba0e843b486d712ba528c49f806d00d61ca41c4833b07060f2421a856f0eca253438687870cf61cdc44987f30d9a0eca3c3c8ef127e01ac0368383079227d41b2806f00d25f0415e82bf12a65374a0d86832356428c7e2907d11264b9c87f47838d9e1b5c1ce87690f03165c3bdca050b6e27aa3bcc7290ee317543ab476992e214f23afc9d5073a251236bc6d729521d7a3b3c06f00da01ac3b0471b86da418a36bc769019e03343b884070dae1b3c06886a12e861d9c36e871b07a201b41ca89090d6e27fc7ca4769819e1dc436b86cf01a202fc036806913021a84ba188f3066e1d9c4ba86dd0ed11dc636b869b0e3a453caf087570b7a166c01d47698d6e52f479b90608ecf25e41ca89128e370e5448e46f79f5a430429c90ca8daf033c06688cb080e1b3c037806d00d61b5c38d86f70dc21d3c24187619f9e3ec23a7c06d00d601a4745836d1c911bde037806d00d601a437b836b06d2390c2418f968e3701b4034871b11e65e8475a471b9196116c3a0910b0b3606aa36bc967071e0e544a2845b11f51b3e06780bf00da01a43a786cf066a0afa367c6d71282266c036806b0cf61c6c4dc95d7070610d41e487610eca268c386857b0e6e224c3f9876729461b3c4c147679372266c36b89412bae1d843b289a30af601ac0368383079226dc4de97652b7258944d7476580d601b421a806f2f7a) (q (ReplayFast.packedGroup 6 0x2ac20f8c5490cf607c430d872d237a5a5c136824b2cae0a4a422c5eb0d121412258cb310d163412149c5490cf607c414980c526521cb430d91bd2d2e498c06b83330e6616740c2837b08362112149c72d0f0e46f4107884c83e3152431b861b004219ec14991bd0962213c0f844b188de12c49aa41f18c3619ec0f8972b04df4e9cba941f18a92186c136826f00420a4c12582a702c607c22a4c4fb0e6619ecb7e8549018a317c428884b088e10b42ce97ca9097008433d96fd0e5a214430d969704da204c2a480c518be035c9a5884a9027186c224881290975fdc399859d030a06241bd884b1089214633d8549109f1194a6584d92701152633d96fd0e5a15243c3842d109b532ca57826f0db5152633d96fd0e5a1524218842d07de4f123c3c61b0e5a5a5c233826f126d152633d96fd0c360084b7b854908961d943c34549909a4e9c2a486da909b19ecb7e804f0892186c0b1872d0ce209bc0f8c02103e22ac2425c41b040e0cca329c5830ca5133e26784d329952126361836f2fe1211e5fb83cf1805211639996e6828f0fac0a3482387d6208a421c72f2fb121061ce9658907f2a742da8d328a4b149438248358b622d1a057c241015d20ce30f836e8a9b18742a647d3ad2e09b440943fd8e520ff43e948318b6e2ad2417c5b10b663652416c39d187d20aea8584d7104107ce0f981911319209e0c18187009644d2412c597249d208e0f9841c90431434a84481b8b6216dc5ac4819818255c202ac0550369205e2868704902b30b42d98c4e90271b0c3cc455b96c615e45b2414782be0e0a099c1470265143e39696972f82143c2ad41f183e204d40c04811ac1614a2407c5b92c39150e80d84df2a6d13262648c4a889b51a4696400b8a1216fc2bc872d089a1c0400583890792052c924444d8e121cb4be08671089a1abc2a1883f1c6900161048004901b1cbc2c881630fe9040e2ed8102826704cc01a480b865a1062404c3e904de1064090c72d06060c1409044a58ba6169c8ed84a52be1048e0c98122900f1b4c36880d8900b20146348399166120161cb83a11625200e54985bb19f51ffe3ff8a78900316c463f420d841a0cb421045f58bea1732322c8010b721912400c58d15511ffe2dd8c7c8343165c0d042f38a160bca3fdc58926a90bcea2c858905e51fd62e885ca8fdb31fc2d88c828ab331f42d98c82879704fc49a41e583ca31fa1dac20528ae0ed4c0e4201879631a41e58201198d0f2e2ac83cb135a322a3f3c1d72a151f961c987be8bcb1c9c2f2875a8fbf0cb419580d88fbb175480d47db8e4a1f1a3ecd5410eb1040e08187568d7f04fc8d045eb8bd616ec2da8d528bd72aac2d98aa6896b4714307411f8d7e047a254c5eb01b1004600894bb095212d471647d587da60d43c845e18bc21b643ae47d38bc21d6a3e4c105244d1f1e12a80cc8d7f1afc634839317f51f163b283888f8733ec2d98d008f7f30543dcc5b3181d02ce37f80b28ac31bfc38185608f571eac0fa92c701b115b606380d30ad91ece06184fe80df1754037466b81ee028a2e6c5cd1a9d001e003866a829b001c0a647ad800e5faa32cc0070cb1146e003851a8207001c0814695800e1a521a4c0070691019e00380668877001c21d436f800e0dba1a9c00706a502ae00380aa815f001c05743b5800e0ed214dc0070535068600381a081d3001c0744165800e0592043c007010d1eae00389908f43001ca824157800e055a3cec007110d0636003818c8f37001c908410f800e043a002c00700091e6600397448f2f001c9d94795800e27723c9c00721411dae003876a8f23001cbf3478f800e3b623c5c0070f8d1e2600391d083e3001c0f8443f800e10fa22bc00708ad1e1e00397068f07001c84a4781800e5ea2098c00702610a4e00382928ef7001cbb34769800e5d5a3b3c00713111d9600397608ebf001ca0a474f800e28d20fac00703e91d3600393948e37001c8ab46e1800e4cc236bc00722591b36003912e81b3001c06c4035800e00d2361c00722391afe1ce955e8d7321a442c46b58baa2a3cb9785aa8c8b16d46b045f58b7216dc553459f92aa1dc22c6c5b90b622aaa2bfc5b11ad915b600380d5238a264229ec5b11af5138ebca8c1089975be460a43798a0e169a185c5b71ab106ae0d58cfa84a316dc6ad422d800e1c9412a94ea841f0d0c11441ef800e09420f2c393182106ae1ce8c0e81a3001cb6d40cd800e5fac196859e817f17542cb83790c15025e00385d51e46040c3b84095800e5c72037ca1f2d6901b61f6944c80d31754306403bab7a1a24a6a4011845a38aa003c007041e0042003c011007616f403480070afe0d74361806f08421b5c22d806c80df00442bf8069059605ec1b1406d802200ec2de80bf267a585a034c011041e4664034853c80d711dc83940698022083c2b6809500d2166446740698022083c8cc914f0e82004401d856d00de01a4a4f863500ea3eea02fc6172b19009e378940f0e6d008e2fa8f8b1f19005e3928770802307bc003806b00d2009c2b68017002207f40c081391fe900460088027004607bc00b800700da017c09f88ef03560e4ca4e88f280db009c01181ef00d601a43b2859d0309005e0138023002e132c159806d012e0d8c29e40978ada1d3c467406d804e008c04a853c804f005c33d80110046) (ReplayFast.packedGroup 6 0x1d3a13ec7d10d12002c13e87d1019a1a2434780210f86212c40982450ed202c2425c6890fa21ccc00583128f87002c3e14845848a5d42409c6890016204c1cb8d150b762a82409c5b31925202601080b1139a100c223834702651f46066868900161414158d191027207f40da82b1035d1a2e4bf93991d8a121c76a411382261f422e6c3932cb10c2e46c85bb14bd07962dd8c8e819b03341858d670d162d1c0f282452ea2033418585cc83cb0334185800b03c90c2e066868f0d122da418582452ea21a243c0cd990b762b1a185c0cd0d12002c6508393186d033600580cd0f020c2c409824510090c2e3c080cd06161a2c4048813048a5ddc12293b9244e0c0c19980f72051204e4049751019920263c085f486171e0418547c78322175410b47c3967e0e5c59047818f020334344868f2ea209142db8b5c819b033408f80cd00161ccc344831284fb4f4c69b40cd84fa1c9401080cd2d9e1f1c2d896ca819b1f0c13e872500160084404868b102609541c980cd1625204e1c987ec90131f0c00586908feb16441da47c38d12002c3c483930b6e324a13ec27d0f8616dc60747c384fa002c2db972884fb1a3c3448781001609f43c4c5b7185109f61c98b2103fa1a9c210841d03e62634195827c8f031a24338c5b90b6e2ae2317c5b90b622942315c0d72dc514fe2dc85b115b114b629f8a76823f002c399811e86df081407a42738f4219c20f7cc030b662ff2057c21d04e5002e05781ef001600842968247047e1b0c1b784470a4e59bc2cb884486df091c11f86c30e521d941b7452d815e07bc0058729004214b422484470eca18ac38286c304c608bc1c283f70a550dbe1b787050c5e4f1a292c62f0a4907be05788d703dd131637f85d5098a1dc2137d2bf268e1d5a0f7c78100161dac394802103de09ba3c0c0af11ae002c0578f4f0da61b44010878107fa036433d872904d652bc104807f21c22214bf147818042002c39481ef0f020e74aa596ca8f031f0c344850e815f1524057834327ee00840b2934a8d7f014c02b81b48a2f186ca57842d2d2d02be05796ce8963203cb178a64846f1c0411b43ef8a2e210a137c355073a09bc33e86891a0507c62238812815f0084005839d073e0344258400b8d7e002c057867b11ae1dac0f897d1088e0fba3b5c7810cfa5b32058c24501611afe3c486bf0d1219f400580af0cf61dac22397d11aaa1fd4344867d0b665eac6bb47f58d1219f42dd8aac8ed702bc00586bf0cfa1a243c4802107de35542d9852d1aee091c11f85970ed50fbe33d80210e5a186c1358f4f01665f3c29394af26f65f74227801f08c20364003830507dd1e2600580af03e2557230fd04d0c3e1e2235fc6bf06aa1fd43418d5904de1a0c00580210e9e16cc6bd47f58d7e002c1aa826f1b6600843a785b31c0118762dd8db28a5b008433d86390dfe187430f836f0a591afe00580af004219ec396861b04d63d3c0f880b3295e4decbee97cf09ba036422383050a5a149c1f7c17d21c1002e057800b07de1afc33e86890fe91afe057800b0d7e0fbe00583ef015e19ec396826b1e9e52bc26e820f101230dc3448c10901302bc7a7937b0cf61cb413594af09ba0084bee80d9060a4e9c42580af1e9e19ec396826b295e137430d83ef2f9e10b427f801f0142083c8ac800b0e66306461488090b021674648400b90e6002c344867d1096358a439c00b109619f434485b71aa9212e0578f4f0cf61cb413594af09ba4dec01097dd01b20c149d3868910122f72005c00b109621cc341830a90e716dc6d9484d86960b42425cddd0d06359a417c51b0b4d002e05780210cf61cb41358f4f295e4decbee84dd01b24e9c182800b10133d3c33d872d04d652bc26e8383075b43840bb81730759002e0578f4f060a19ec1f7911f00160e7420d8d22801709ac1c190e102ee05cc4048ffd1a5a34dc0058d4a8feb235c60b478198a21a0c60c46bf8d7e1a0c46b8c188d7f235c6284621905e369c2db8dd08a1f143c6ea85b31b31143e2d8970a87df058c39783ef0b221fd21f7c0af03e20fbc33e86891aee16c46b143ef909a1a0c6bd85b11acd0536216814c84df1ccc3108683109500d6123823f006907c633d872f04d652bc232826f1e9d02be2a480af07de1e0435f85970c3619ec0f8850f0c6e498c29747818042142c2c4845d0a92149c30d84470f0121c62de910e87df152430d872d07de4d2c12083430042092432c486b8b722da21f7c3ef0d1e1a2c60c839f07dd219e0c4876f0c25218610591b90f0f107430686e10c250fbe1f785488ac30fa41c143ef87de46f4b6780af0cf61584105842110120ccc062810517261e1a42fcb570b762932267c5b714950fbe33d861b2dfa02bcb6783ef099e15861ce84b0899f082c4048421083a0ccc062937b01fa1cb442f8181263e0dec2b044b189621a2459f43efadfa1cb429d97f703fe10b4a6583ef26f6183c26793da90bf16440b188d5030a07fc29d40af815e152242ac6390dfe149a058c0210cf618e4058861d0c3e04ca428c0d3109f0304199484d9bba16c4700484bab8231423e9cb790b622d9a327cb7d0ab716c45b445498a921ccc87c8b510d0a360a2a4c68f0d121a0c5c242938c9e156a0f8c61b0e5a008433d96fd0892111c3e940af804215240f882410492469405797b30d86))) (q (ReplayFast.packedGroup 6 0xbac079856311b20f2c542456385d603cc63a8beb0742211458f452d881a1baa179c6b30d7a32e2079c2eb0ffe03cc2c8852d0162133c3b481ff0ba24dcca0b82f300d25d2c24e84cd08025b643b584e109fe04147fe85630d661aa48bc861710e5158e6508581190d0bce2e893730a26158a079c52d05d602c439988d901e60bcc33385b9110e195453c873704d2226442e87d48ccf2364179852d05d632845d489090cce31fcade82692306224c64e8c6110d20732012d2bb0049242664c857b18fd03ce46c87ff03fe03ca46cc52d0e66573c2db88d88a5b1ffc1e587ff12120bac399852d0b76139a484d191121123fe65285b915151ffe175876703ca512409c84552e9a23fc48a42f38e1a1ccc334826905e50bae3ff82eb072e344c2dd85b7153e5eac69047ff85d62adc1cb82eb0ffe211459e48dd91ba16dc2d88da8913b0f54ac1485fa8b214423ffc2eb17d50c2e9bb87fe85d70c2c48e82eb10be07fc09b81b50b224dcc2e8981f2e950bae1cb82eb123a2494185485f913a217a493c399166524960ff85912fd1158eaf68562923b0e5cb2e830b2322247442297869233246468585b31a39247618591912b9624662d885b71a1d245639981510b662362185c3970615244648885810af630ba488cc130aea3042485ccd50af6339a482cdcb0af6359a464c5b71b811e2e2db8bc48e1f2e742d88b9e8bef16cc66d430b8e662324482830b07960e64485870f1192241418583cb048a4574b96826901621cdc44c885d0f1617dc2dc891115251a16359945a86172324175c39306150b6617582d90d09244e30b81b692232a8402f8a9c92171954433c5b9166914462cb852f0a221a5c43345118b2e14a40c481850a2207e40b54905acba232648281ff121603ce09b9751036a06bc35f93e901e606022fbc8c92e3617dc68f490b920a1ccc1cc88d9121216dc485490983fe04e42cb96e8920b1ccc4828399121216c4485d5cf108a2cd2484c73302a2211459c4905872623cc0f748ff8dae4ea247dc50d2efa542a47bd15d276208c4b1648f3a94e2684223813091df111c3bd48e9a38e3e9c9d848e58b6a29da46ecd970b66374a467cbb31a46347c0e68cca8d9313bc36448c999960b1c5d945ed858e17da254c5ed09512316180827891872a642dd8d0c9183046c1af47d5950e29fc02f8a828f3b11ac21b85268e4f165c1da454d8c361532090c3010241040e39381028c930f9c3ea44a38e1a128a099c6fd026519061818640898300f43244455806211521dcc3b9098112e61bb84b88d071cbc3ce41b78d0606da45dc0e524ad0d46015835090271434c1e468581ce4a420a0c81318a503c634280f080bf1c5c02f413182620502415c4eb22351eb634e96fc8857208425380d511be20aa099c70302662a3a134c69d0c3609147ed88d7108a12cc8ae842b06c65fdc016842d2b7652bc134885f0d4e1b44bee8409119a2ac2368c6d10f5922e655285bb1a31194e39986528cf3032433c48b7916e35d42ba8d6a916f15ec2c08dce916b578c70548b3a1564bcc845478b9a3616e454c45558aaa1d6a04ac77b01291a4e1cc878a8b871a4c2e148a7840a5ce4be248a383fa00920f9c0c103e5228640d8b650b662d5a44fcc470b6230ca3c5d5db17d902563c5802f0129227609f9458912f077c9ec489584162334447d52103b6061a446c725012d221e53e857514fd212e42585b10b722b42425cdd10b6a2b0a418c84b129620c2442d82d0b7258523c0c7812c862b123c0c5b90b76365a338c6710f01220e105818890f7134426985d690f321e456385b51ba921e62d885b915a921de0c48111030d21d626986da90e7319466842bf9ef20afa1dbc617076d068e7ae958f03463f5a179c70b05e5217e3178397099d212e4a58ac28b9b17340f2481390260e4cae6481398e60e745f4480983be10723ffc8df06bd1f961c987c3aa9658423b5cc970b6e32923b4cc6d0b6e31aa3b3c767191e16dc64d47678b6616c464646c79a7616c4693414186ba0d8c0a0877a8ad7077c0ed856a8c3b0e7463741e58c3a16d40f2467d8cfa2b2c2db8abc8cfb16e42dd8d9c8c5f57a42dc96128c5729dc2dc8c6c8a975dfc2a5461d94f616cc5404549899e152430e839314c918762dd8393183d15262dc85b70726298a267c4cf191a16ec53e44cf8b7216dc53d41a190be16e426740cd8c5e277c5b240b1816206842a488450c5619f430e8d590c3a06840588549101216dc066462b81621874363862a8c3b02c40d08549108a1a2434180b10c3a2b6a363c5bb1aa90bce386870f194d09962e882f2834302c43b58265016206843b5462b955a19f455744c58df21312132c0b10726002c642867d190d06861c986830d1202c40058cb8823f16e454140cd9ac619f46b340b1823e09940d0800b019a20148c680b0823f047c132c0cd0692033431597ab04c918ae0d087e5019a09940d0800b2f561562132c0cd0692099216acc0f0b762982132c1a1001609941c986c704fb16ec60742658342002c3ff411f8342047a099c5d5102502c630d80210cf609140588449088e1d9c3bd813304ca08bc895862b05a90686066800b0d121da434787c304fa00840d087330625117630d872b0a16162422e9355088e1a52409c3bb0eb51f4661485bb14dd1da6066827d0042) (q (ReplayFast.packedGroup 6 0xc2e09b805a85af077c2b6421184220b5c24384891dd90b5e771848f22090b166c68d5b09da35f20e0c05b03fa04dc0e042b58f22327a02dc34900b5038e035828501c63ab485d84711d5509c6494888684d33a3c2398e8c847708ec749848d20e508ee24984851d1908e6778828b211908d613f8e96842b05e41b14211a1d6439c24a8eca83db42e486141c1928a1072077c0ef1d2906f617b80e081df41d4244908281c3037c8f240b5850a0a2c49e40a98d160a74497409f813e0a141458eb2813f3a5414e905a80f301e474a409b81360db41b48fb4813728ac8344095888a2562035c06b0135021656f85b51c11016e02d878080f341d423b907880b7247402d8079010a0d749a58363068e04ec0bc907f010209a404a8419059a0aea04ac08506c604ec9a5915d02f241fc040827b02fa05bc058873308160d54155832b2f3e25a4aba88cd124a602c204408581621ccc2058355009a451c15391b92aea167484590c9050a11140429557012a00c404f841921b605e41b4919305ae22ca04fd08b22e649ec459836d1fa10216153840b06aa0d948d088b302de45cc1c1407980b601e41b1813b02f241fcc0d808080f3016c15a844480b7247404f835d26960d1c02d807904d20b0415e832b04f101e602d809f06c60d741a3915d26962474058873306aa021403c924d02120682042c40b041605ec9b7816d2aea3fb47e88eed208a070414b8085219208d493c90ab1f4e422a042c417249a436c78e908a80f346e420c859d111d016e02d807384162ac202dc91d013e0d8c09d835d0dfa45749a5840b06aa02d42f891b9119a225418184b907720eecb3b80e104f609a4156820d037a09c41f886490bbe175ca0f805b0bfa01cc03c808506da38f471f8e211c8a067c02182dd29c502161d192f30fd239149668e5c80f3396473a92e91c8101ce0428e7280b7016c03980a9007a084c03c80ef047102a6162836d1f063df48358f1480e717fc039803d00f21dcc3bb87630f5208ec0f6821480e73fbc7ee906b1e55016e108830b007a084c11c876300b61dcc054807286170b141b68f9108fa3e3a162c3a325e61ebc79687770a4508462ff894b007a016c11c823b058a0854108906b1e61016e3d887630f521dcc0f6805a84e3102448981df27b506f61818603238a4e142eb40e1813e45749a5891d016a225442789492fc502d69a5873312b5027e48e80b10e66102c1aa8245048209241858633037a07dc103820b013e55d477680b501c2436c19290c9053a2584138877721161ebc1b483a2864b0d54a218161211642ac145836925e503867ac840b082e45cc8e390c921563ad4070927312c102d648e80b10492081c04f8733041655d47ac84af234205b427d80b512ca0e0c36a94410b8621e205ac41722e6432485582db016906f612281bd237224dc92741bd848a0c942578877030e02c412482410e66102c1aa95751dda405427d910506f6106486d922b0d8206f47ac94410daa422c886828b05f212fc030437b86ca45cc1bd908b051622ca192c88f0b821062185c637048a2474399859d237223341818333018a0904124856f041648ac4a2917306b604b408280bd0dae1e5c3198325115e10b4236830a885b02c406083c912a61c94a7f937b12c6183c2d1842d0b7a24fc35288a516aa2bd45b08a5901322502192c91d0e66167410588cd128a04b412291b906060ccc3198249020a0314120896708da18dc185c49f0be909c68e38fa711d209c418580d7061e5d6494085c3165502d6073829d08160d541b291a1074605b43f587ef1fa21f5c90a80b5064925a67e8908b06da22ca4b3c4af0d8125968d0816d0cc11b0639681210d820ccc9bd94ca92c719cc43a82810c1d254e4a9867492c33bb42918f5884a309446b4495da3923cba4adc59d111e10724acc363009605e483f8080923b24742e449538872456c11446c18686083c21c915a8b83061c2e095208d4b1a9449f828d0d151a96151828b0d8242443529080929f0a2c848494d853a0a5c1459018929324dc3048420923b247455840459cf63a147138e731cfa39e43238044813725247494085810a396c7438e290136399a4a5d01d08fa407a4a4ce8d08e23a3a4a2c35f0972060249eceaf1d6e1a9474e40e3851601ae035848908fa41c2035c06b20ed02167148e9301c60212497d04b125e415a042ce431cb63a3c0428e969253361c494468bacf63a420f6c0e503d9127e345849e80b7148c49e405980b2016c1b149419282122424a8f4c92833d542478f48927f3b8475386a51de524f6794847d1e4d24ee268860c926f04149b446e58d6645e22e1c5c3221a43243729104925b4f94a0f961692571c4cb194929ab56363a492d1b9119a0c0c10584af07e222548a380fd06ba0d8c37e813b0102555c3ed98d50bbe18449c28756923b46e4c01859b0596451c44a491589d236fa489c0d7246124266b285b11af123ee0bc945291b32b7c2dc8de4910f36246c5484f884210749ec8303109d194eadf86531acd21c63cb876526b9050e2248143278d1ffe45c88030ffe16ec54c963315391ffe68c8d0d19f658cc688476b87fa1ca43b585d50ee25fb426c84a70d6a1f5601881988ed70fdc2b247698a1a23ec21785ac8d531c2c3868d2a8ccf554c438874685d71c3448940f38ffe) (ReplayFast.packedGroup 6 0xadc0bb898b0c710176415807308620ad4105841d01e20af41e4979f0cd60c54058818100ba4df41bb96c10c4a4c7c28d809111c616ac2de867d059220c2459c82b04160e8a218c4311561213e1f687292a6e0c14aa0443184160ad4121853b109e01cc20e83ed0c6221ec03e843090f70af46708180909f20ac15a83470efe54dc0784073856a01ccb42482ba3f60ad425580b12372106c1e48505156e5624b2d48138d3a53b23f2c1a1073e22121f0c34d07c10e36396834b07c64f74b06917d209a5a8c1c647db8b2e5c422e0c17d0b811dbe00e802f2bfa03a236bd1b91561112e0b185910a9910c68bb95fd08961e0c2188ac88ac7082c2c88163030515262bd8df48673204c20142b58a92158c15a87670a920ce42b1c2b10ac50ce612187e5056b15242b193b9244e0c0c102945706721dbc1f885d50dae5f8c10687db056a1e6c4aa887a86730ce42b1476f840a11c6238884e867303d410281950362078c19c92268daf0814bf18937244d192e608864b186d1a4e5a3857b16c519b6349866c8d0b566cb798b02897712ec1cf83930d0912eebd6839909751b061cc8be08d0b2c6c2c18b128a5f1a1441285970416209c3b7816f0a5d1a16bf2859704160994366466d96420e4c584464b8d0a30ea2a4c64b04861522325c64b04861732325c0f328921d3a300c883095f0adc8dc4497939e100a248d7090b065b5220cc6490831104eb96839d1221073e0c48185039e05aa1c2c6fd0e061802121d751048502e636a856d01722db218dcd271bd62f446ce882b1ad5033e5e48d191b6e033c6de429399922eb466f8d9282bf09b41f096232afa057c9da4243a696090a147c6a30c71090e00f8733048509261ca8d4c8487090c122821d8caa16e410e4243869203ca10ed6a107420e6463640f1906219f40d0867101e21e0202dc31b2125002602d91a50011065e57885b115d9059624b864a8013016c3948245001228dc1fb968d22ba464cb459543032e087409d8165288d063638682428013016c00487290d821dac55841658a360632004c05b048a0a3c004805b06861ca4122866d238602bc12483870192056c36b87970a321c12004c05b0e520d0c1c4849102da05bc0b8813f070a0fec2578365048a0d5419881650cda08c4a0c88d71d6a0a4c00480b1116643242099014917b1e5c32c47c7917a23d2336d34b00b512468d0805b803e016a110c4d309a21d7202dc05b068a12441ae819504420b4224bc66d1a9219b4477400986623ad4004405b892e016c3e388fb01e6366a3e3c7c7092d244e2d985b11785014e0298338920b0e5465d48fb91e6125a477c31d17711b0609f93c72892186c36088168d7325cc35c82e88f0f091413a95332dd5125e00f8491892204cc24b41e780d2079c04b4497803e0d7c09f849682cb3c8c034878726de059454748e991d22a8a004c009172119de33b8ae885270a4c5bf8b750ae22daa474c5bb1a2d00265c68b8715e62cb432580088bc3034c06a83f10bc1235e12286a28f8f1f1c4d845958b2a4672469d7971b21233e2dc8d248dc71ac437148c5a6c61d7244ac5b71929091646b8244910f06c4b278339057121b657085bb1b7d2116a8484a72c1e035446f85a88fdf370c2dd8ae28f8f1c0c37e87c7151d1fa62ed85912ea91f5e48285750b0235c229fc6b71b2513f629f84fc8207164408147b1919e34823c3c13300d2025c1b081e78df6079a244c5b719d110567349003091210523b1d3ad0d9d041e08380d88a3f42b428f8f728d9f0efc4f884068d4b36942db8dcc84f3035c13c448b8d9e1a9424546cfa19e3ae424090d08d9b5d8ca9046c1889223ba352c48d08e63aea345c16b0301180e7c3836d1fe518062e895c88bff035caca45158a2a59322facdb50b66380a2b6c56d2b46376a2efc2192b05170e06180c50db91706b2797b8848b2114122456d9bd637846f344938ada11e42498edc8adb3ba424090f4898f01fc1048186897f074444744bd8b360b2a22dcde90d6637b2122c2450796007c22d849689730b0446282bc848b091455844b392720b1c4cb42c5a2220b12122c2450965125e07985c8892303cc55d448fae420d7a245cebf08ee435a243c8d3140e288c2b88a1688e308349dc9227040a4f640eb898c888b370c2db8dec88231c442084403adbe16a211dcdb50b762b7204acab70a0a2aeca08965a80b3012c1b1401f803e01649a588fb2341016e00f81fd28a65d4202cc01f012a007c02d9557080609144e686cd0dfa1c040bc817d02de15a402c981b0c7104c68628285210d007e00f91a50475007e11d81fd0842555c11d8131003e04dc19c81b4887713bc300423b8476082c21d823b00b6164446a443b847646e4aab843b082e08ec02d85910f0d10ee466823a885b504433e40b58d9e1082054c0b501510eee72885a887730d1c2d2438b8a2610ea11ec23d052e0a2c80f41a387160a2c0d1423d9cfa09fc749423b86922ac202cc059047903be11d80ee83db07b4142823a83db07b41dc848d092642da1dcceb1090a3aaa0f6c1ed1d650e8e309860d06f7041426884fe868f035c0628332864b04340944211a02611f480641c190da4c2c0e08211092e122c2488ec88617131c25e8ed4838308440e0848d090a3b9a0e0cecf092643a202dc30b0382016c1b1914723f5))))) (q (q (q (ReplayFast.packedGroup 6 0x1f54af842378db2550426c84df12a907c6b048756820f515c252810683871adca2d40738b22561a036c90b0aea335a01dc24300da0ad401d8073009e13cc39985b32bce165c074d4490a1a4f4422781f080e70ad4036803b009e090cae985b709e5013e34e881304d63d3c15e80fd300100ee027828702724f1c0278287232201b4121803b2f560fda01dc441048601b4027828723220ad405897ab01ea00ec394837a8077099c39b88990eda21744498869059e099c39b8899103e16cc039839d1a7634dc699803b1a0101ce2d987bf188e312cba48c3c809f01cc027828700da0ad41218733082608dc074844b051d01ce036824307c601cc14382b503fe03a416a824300da02c40e182670e6e22643b6885d112621a416785b70f620e743258358859f099c16880cf06960a4e1ce833a838701b43998287059e0ad2074c1ff02c6164426381c309fe5c8a039c24300da013c15a87332ba61a8c1f5828f0ede1c04bc896750a120f8c3998287048601b41f586a3056a0a3c37c807302b603a409a81ff036a1c04bc8967502961bfc058818d0b7a0dc4c0f85a6809f090c0368287056a02c402783e280ab56dc619404f80aa104c0ff804e80ab01540a6c1ff05a901561f995fd22ee07fc0278267029a16f499380550f0620ba0a6c73711321db40a685b70ada448c18d414d8e6e224489088990eda21741688293019e388cb648d12809f57f42c8816311aa060c02797f7005a05321f9d5fd10990f8e48c839d0f850dee223844928921d9422a8797102d0d2e6898cc91762073468843278eae4e0c30742d58ef21594bf183fb27050b466d18dc11b723564b198db280ab04d402a42cf8696523c0ca82d107ea0fcc999843d003a57f48be828f03fe221a01dc6b700750ae649d8612850f01b4121842b050e165c1d982b507c601b412182b5050e557415c82d5073a200c2bd88c2857301b415a834b04860a1caae82670b2e02c439b88930f9a21a419394490a1a24d49e887691022111c42482632d820b0c16783bd0706052c0b782b9066a54542de842f073a0d64216818d0dea1aacad0837a885f1cdc44c885d11721ffc69e9122864f1ccc13387371132217436a83270d46574488695a1073a1ffa16ac42d0af60b521bdc37b18b110b661085bb14cd10ae420965c87ef445c1ce849087d70fac1d088f087d7250c1cf88f887c71ca41a583f728fe58643ec43e1942615ec4e8438d8e0a20cc294437b974630b4539809912ed0cee5cd8c290a7e309219cd60118110a1e121806d03e5099e386870b105a1aa211bc7332ddd07ce317839d110902561cf8b9880e71bfc11b406d856a01cc03682b500e6150ca9b872907da01742b78733012a099c0f985432a6e1dfc30d838d0765099e2b7957502c646dcba9807b0ad2099cc0241f3856a12ac0394095856a1f74039c05d0ade025403981f301620cec39986532b8a571c0fe8f5a83e746141bd981c8173142c22388430892111c438407380ba01cc19c80950ade0ad405c8287287a07cc1d9d71127964f44217842a83e707cc36a84fb0ade0f8c9ee96bb22fa00cc1c1846b279605bc2828ab70bd61acc2494143888e149a05cc05d00e60ce404a856f056a214405c83b30c361cb41c681428767017403982b50ade0ce404a885101721ccc1a386a310aa03c622380f08173058c05c854d2cd901ce19c807301290ce6558805d04860ad42b78095067222dc6b7820b01623d6c3eb433984160aac225856311aa14ec15b8638812b025419c805d0ade0cee09c81fd301a491219cc09500ba15bc15a8319237257cc05c82c98a1a0ce20f9c1f30af2160c6ba41f38a9235fa0a1c50d092e205a05cc46f2bda5c4204ad1fb0dad017615a882b00ba0fb43949537012a0c142189540812b0ad402e82c91055017602e80b9012a20ac15a81f3065a050a143c72d050d050e0a180a1248907ce4f6834703e60cec2868377888e59ba19dc1430eca187c07840b9885a025641582b5012a1cb405c82878d3a09ac3d683770a2d02e64158315016202e415a80950c3620ac02e872d126e5a74bcf83e123b616f410289ed062a090c05882ab289a0f241f488a5066603dc22a81b5036204d40c588bd06761e0414387372a261c341cf8b76850f224c44c87f30eda0ecc14386f0812b01744158315056a090c0588095065a0cac05c945727720fac06c88450316174c2ec91db099a115a2e9d3b907920814b4284510e6e224c44c87f30eda18942e94845840a26322e9c5d323b613843788781919237aa312c8a5237e16f42b691db0b6e138466f86f122d230a204ac82b062a02c404a80b98a1e2374a088dae812b20ac399805d126e476c2de82050c2627b4351876f016251342e083c92f1e229408480b90b6e2d8202ec82b00ba0ad404a83ed059210c6396869d04d61eb4ba98516859327b4068409590560c540588733012a0b24216c07310550b26415831501620b221bbc72d0d3a09ac7a7832b295e119436d42c98f0210b433842ab8416058c2b1859124a6061a02ec82b056a213c415805d00e60c540588733012903c62f784a7275501cebf2837b1049017655882b5041610741f682b5105610c4105841d07d601cc078805d05560ab431c887b11be10f202ec073048622cc4158431056a03c4164805d0a9e05c421a88448593) (q (ReplayFast.packedGroup 6 0x595cb48419781a2011406685b316be160c00585b109de065c2168b63141616fc44c84b10469065e02280cd0b662d7c2c184ef0a1a00ec5b0965704965c142278b5a819b065c0668321092f0f8c397843b807610ac11f8247000d0c8606683210e5200ec215823f048e0f8c003c1390d865d3400385290eca1492190c0cd0b06002c2d984ef080a22643b686e90d5e3d3c255970506425afc68c40cd808a03346cd91911575033602280cd0e5210ec2d980450bea1a4c6d284418cfe1892066c567019a1cb421dc69d0c3609ac28b97c12f9e10dc6cd966f15750c865dd839d1745065e06885b3015e01140cb82e11b6e160c00591ab11320c843b686c886430b842d98dbc85c3160c00585b309de282cb8288990eda1bc418a82350b7a16fc7d18da0846b160c505889b10a622948e7843a832f159c05780cd0bea13bc388864b00d503362d984ef08be033403585f4819b16fc6d240af8d3a186c19040ab941622643b695b90d6e0f24aa386ee808b0114c0b80ab236602bc17088350b621e2a057d817008a02bc0cb80af015646cc02280cd015e02ac8d998170c9d02be0558045233246ccc0b8441092e02bc1cd87c2815f0114c0b80ab236646648a7844111961a6c496849706621c8c6018d33176a34a42299651046640ac8de8235238602bc1879188846b415411a8900892f206c3bf4441919619ec34d88a10b621f643c18625092d058e22084988157605c02280ab02c60b863df8b4a82c702acc0b80450b62058c31f878a82c71c8c5a38599071902aec0b80450156058c0cbc78116f9058e0559817008a18fc32780cd8b621dba055d817008a02ac3ea832f0c7e058c0cb91990efe03343ee868d073630f444f87170d6e19441e4948f108d03363e980cd0eae19fc35b865107920f3ca478b2882c71dfcbc28c031a665e9c27a831d0d1a08cc38886b71b6221fc440887d0f9a1f8440e885b22420b846f182c30b7a55347d18ccf1a520b4c229857300ee1484145849a81571c8cac584ef302e011419887230c7e02ac0cb831f0d82164c0b190c3104e45342e546c18b6216d40229817065e1b1c3d887d90dae1b02363c5b10b6a1f4c5b687110d81065e387839b032d02ae2d885b506625e14bd386c717fe0c7411987850b2602ac8174785865e1b5c3608d1e871b14349e88811088e1d941c646d1858e4292360c4ef0cfe1adc20886e922f60f2443e85bf22422afc68d9735291e339a035c6b70f090116197806b008908d602681770f8901ae31994b6808b0344a5b867b0e46605c3608823233246c40fe91fb289a0d1c1dc913f07920fa423685ef0666635407b863111421b44362823d046a01142fc806b1aee24246bd85df1afd1b46126850f1b5e18842ef88dc808b09fc14580448d8b1b4413f82971ccd1b0639191b1156108d636086c50469200e14290cc8fff16ec15a431990a20c623f4d1fb2cc51f7627a839b101d1f66619839b1a3d125e690839b06b10e1e39e81710686125c1c347d5ad6e313a3dfcc15073634023bfc77f16c91ec661d839b1a4d1e2e608839b19f91e0e617839b1a351e0669b839b18951dfe618839b1a391dbe61b839b1a451d5e388871316e11d565e685b914b51d4e285844f00cd1d2e2da8a988e0316c467e46ff8b6a2952263c3c9098d1b5e38887131b8d1b063628e808d531aa436046d19fde0a2c73246c1929a1d2c73946a9852209fc14b8e888bbf177c17a4697882e60bc3ef4693ad623822337ce0d0b6636fa21ed22708460cac21e452d90fe22a4296407b8b22058ca4287e900f65a6a232c2450b220ed403e414784d6051c39681630b2207142324651a8be364a2a4c26b028e54dc1f68549100d189631286c88c9716f47d1452d8d6e14b2312c85700bd14b629695828c3f244c3c58bcc8c3b170cc0045db8f761ebc1d442c5858a383448a8d8c8ba7234c70b45758b325a3a2b6cda508a636d20adc50d0805048e0ad81228ad315a47068d39058a446a2b4c5b31ab636fcb5f8d168acf38442d98dc28ac716c4476454d91b6254215ec911073e0af22a1c3ed0a860ff43ef92a288cb449c232454b838a152a0e4c72f02c607142e581c90bc6179c06c454b87da406c2548549840e202a29dc105066510b6216839f1e822e0229ac1392795025604a8ae8885b5514627434d869a10b2298c3a1057b1a4c2ba97e080ab0e7402a9689173a14fcb8f42bb85760af40b7807f26c60e0a26fc39d07422c24b5f8ae4894316cc2508dc0898f093447544b1862a1db437844ababf63092251c5b70569125e8e1838882d303341cf84b082af09ac397859102c65d4cbde91270ace05a42ed853502ad11960e4856908ca0362249cc0f0b6e3042202cd312a2501ee202807a88df0e4c3b344578ea61d5426d982b0cdd112e233913109b6476a043c0872c8910f6286810685ff1ccc2a5824505fd10c61ac83932bb20d62039c5d100e510be2178397124d10be8cb8c6a885b098cb2941a18c5e0e840d043fb87f60e4c30e43fb98020e5c5f243ef87de0e7c1c98b1487ef5a4c1cf973c87eb369c2da8ab485570aac8dc437b8d6e06da03ec20b0b22158c46a837b00fa05221f9d8750d990fbe3608afc86f700c41f7434b8a62128a19dd1b300110c6e4b68008859f1c9436842b589e61942147c1790d2d06de38681b6850f) (ReplayFast.packedGroup 6 0x168c2d091d30f2e011439693f7089e5f5c1ba824b264209cc33d805d0d8a08f40f587a70eea070c066801109d60a2cc0784751e69033632d8dc280bb2e545c884f7171901162de805d08be4f9417e80cd008a0df414184eb2b59048600381ab024502ce9ef98d502ee158203fc007101a001c0b180b30e5a09ac34e8f4f295e137405f83fd100e082403f90e108fe5f8a05fc26b274e1b6c9bd838302420eb2059c0bf000e053405998170b9102fe059800702c6605c05f81c39bd216dc6df40bfb02e02fc0528dde817f605c05f8bd31bfe35cc6978dcd08be1adc33f85b90ca22b3c1e483cf291e33b205fd817017e17240ff973f04a2545c229867f0392070c22241c9a7ca3e7423584370b4d070e18f86b70ca2103c807861d1ff504be2dc8aa2817f605cb238bce8167001c05f872d04d61a7428b80b3278102fe00380bf02c6001c2ca85972f5621b42868935071a4f44408812f0dfa1be422380351092098c11782bb0cf623a411d87ef058614b443496d3036f36ec2dd8ade8357600c0034163800e058c0578197aaba11920b1c007302e02bc0b180d1040a489c9dc88232d0a0c543ef83c9087a1a9425286972a2e1bec38184e120be4e14295805d05fa0df40224163800e605c091c74f0b9103366158ce31b6a2f1c6dd833f076d02962db8db480bb0bf470e8d9118b637fc70b8ded19f2386c2e995170cfe142419f86172585013e33f81c2808b36345ed8dfb1c2a33dc70c84530da1001e0528045000e1094027805d099616c40db84e2809f001c052805d009e132a029cb55073e3072027c0d100ba001c05280cd0af216c402984e3014a013a029c5b1000e029402e805303de05a40cb842c819b2d241cf8c12814b029402e8007008a35ec60a839d1a0202bc6bb80cd0a9655746bf8d610b1a058c2b781c8819b02bc6bb8d7b01a235fc066856f2aea14d42f540cd82c617aa052c00700ba029406885b303550296066805d000e16c40529818819b048c00380cd04ae16c4aae8d6a84af048c066805d000e16c412b955d1acd095e2d8955d0c8a065e0cb8d62824701740038122832f1c2400586b70be6058a091c1230b663572091c0af0b66354400585790b7e09c4891405d800e011402e8d7c819b02bc0cb405d800e01142d98d5a800f033402e8123000e2df41cf8c4a8247048c066805d000e1322091c05d019a001c06880af1c022f54005812305425574677865328c6224c4348e070bf65152091ce0f015e3804385800b1be215eca31889910ba58cc703405d808a017409185b3056908d619c839d2b09017606680070246017439485b108765c7a091c0d100b9025604a83a12ed501760668007024601740db81ee8247033402e8123000e16c411a91912e3d08d600385048247048c02e80072322143a091c00700ba048c43c405d819a001c11a805d03df16c4327839f186d017600380cd046a07bc00585831bfa1cdc44c876d09be013c19c40538632056c01d932b00ba595c93393dd05920664c1f85c103fa49140c0805306fe107a11ac0cd0016160c0038dfd0e6e224489081ef1e9e02bc35784a1089907be00380cd0b06002c6fe8737113221742d982d0838b1c4c0e241cb84da146a0e2c747043258ca066c045000e19ba05cc46d21ed024e34e97d0800f0114003827b01260e7c06695e7173e02e40e280d1189d071618e839f0d1a03a6a088358817315bc248956127a203a405c40cd800e024c1cf83a1019a03440f740cd8b0613bc1cf83a10d1a09ec0e280cd03dd07161cf827b0e1e40b421640cd8b06013c17088148127001c346827b008a0334af38c4d17ae08cc6cd831d008a0b1455d86f1248a21fc04997d4819b01146cd8045000e1a3427785b3178e0c74378887f0f9a30ac1cd8d17063a08cc1738093248a2aea02ec50d0469001e02280cd000e579c450805d16de06de3a9955c80bb2dfc386857b2b7a226442e804f16f2017c5bd404f8a1a1cb402e4007800e013c24b80d1019a001c02780af001606dc0e282a103923e8c2b785bd0bc6179c3ca820710160f244528bd91c0a33cc2f688b482c7002c505940f02c506de0278123815e5572027c007009e0f8c052c03b0856091c09c974d006a1d94091404f81a2033400380af0816002c0228365009e55d40528621064256f444c876d02c636ba052c3212b7a224489088990eda21743aa84fd1096029435b97052b72378c2dc86eb09e213940e589f713e6371418b9225036e01dc91d861904ad058e00586b72b721bac1e48315083d013e057840b000e0334286803b047e013cb3784550f25013eb2d863d07ea367c35b82eb156d001e0668045189a0ea400381970931001e5eb8df3000e380c24d867f1b361ca41628abb0ad20e3428688810ade058cb3740078e5a013c11f82471b36001c55d449b9be6384469c8bd71c0619fc35b8d931102216c02f8d34875301141d480af093355746cd43a9819a01140578e031be6114c0688045015e380c20583651c221adc1d487eb0f4e12642b795750a6a2aea24cc0af081612642ce800d033607f40f59009283e405a24cc0af0a1a102c16284fb2cbe2aec0f581fd2cde55ac80343218e1a1c2c6f740af8a9202ba0cbc69d009e09ac1238682819b011406685b3056a011406685b316be160c0cb88a10e5e142c02ec05d046b))) (q (ReplayFast.packedGroup 6 0x166441a40c9a0a20a2c75440bf815e2ebc05f8d01000e09144028d070192166438040c9800e09144028d071662453c68487152d4a340c35b86811a120914598831d000e36c443f887d0f9a44843a483c911ee080205fc007048a2014683858f0b361cf437e89b1152616e467e813f0a2102be00380bf190e3064057801f1a0902fe0598d8d000e1a42059c007190e02bc682801f18320e445a886a12d521d046b3859b0a7902be057838f183102be122801f16a234140038395190d02ae05780ab182502be00380af19022d241c98d730d421d04b54859b0afe357a01bc03707aa496a057c00707223202055c007048a2d2400f8cff072a3202054c0fb18bd029e0038bde812b30ac1c88c948127001c57b408f851a0a8c745407f96020e3c58c407d9dae14dc725407b80122bda03bc00701e501b63e688f680bb255404b405b8a16111c2248694805b0e4465940298cae507a010cb0f165d006630283ba801b09147d386cf061a4ec2005d4732be1001e003800b001a00648cc8a11001219e200cc007001609140068a3700320c6cc018679005a016c1a180210122023403f8029015619849fb814b0a0e51740c6405b934a0e84481402daf46023c48d89bb1482265c49c807d079e016a014c00b048a001c05e800d00320c6c33c80cb0192031c048808d28ce025200cc00d001646940038a370686091406580c9018e02f4048808b0032023c04681d900520024394914f1196020434d83370db2519c1c481710f8e068c05488e08053002c0038245001a00a48d297a30cf2076403f84870b3a3ff4317402980521cb4003800b0196032410780768053001c06580c70bde002c0068679048a032405e8091011a519cabe85ae801b007c005c00d00160174003919900da055c06580c9018e00b401480190056469c03d405d800e466403680cb019201747a78f250db5017614a9255000d002e003800d00ba600c036802d0126001c006805d1e4601fc003980300da09ec1b280a7234e002a053c8ed0b6e251a005ca3d12be26ec5188a1713ae29044cb8a070ae6002a03ec4b314710176006800701960324016805d00da119c03e8d450d365b4203ec0070196003402e806d0192031c05e8091011a519c03e914f014e3d8421a85ac814f029c558407d800e0034acf8007001a017405e807c814f001c31f806d87d60f0a02ec007005a024c03f8007302e01742b1854c80bb28c451c8a17147a288c22089d6801b003410580a7000e01b402e800d28ae02bc105832f0fca032c06486db005200640a4808b011a257c51c8a3d11ce290450386b3024d02be06580bd09fe2092006c00701160234a27805d065e01fc036800c80bb01b400380cb0192031c05e946700ba0aacba983ed0f290256abe85ac80ff5124003405d800e0234b06806d0196032404886d92a6e01fcc01820b28ae1f6c05782bd00b901fe00380c901961b64a9b806d017a0234b06807d8032020403f406d80da09ac00380cb1e9e01f4ba983ed274d01f6036826b0e5a1a74a579461000d01b6003809500fa065c036407d8196032403e406d800e0234b06809528ae082cc0b80910fb6515c05780290032052402e8dc911a20f847b3806c80bb515c010805c815f00a400c81490196032436f808b011a257c5208a07060e049c4734095800e032c064807d24a901fe05e80cb0a06032436c80c728ce0064047802b00fe243c4868917123e241c47e89930d7a13bc854407f8666092c354407d8db254da003c095000e01f4a9c800880fb02543968007068601fc03e93f7015e186c09d8658815f186c1a1824122ba057a04ac007234a001c122801f015e068405780950b9102be003813f00fd02ae298972c812b001c03f82450e460e1c9a5407fa342001a03ec01f000d01de36d8d44801b05a400640558b7a45ea029c03b1b3501162df81c48017142422986b70cfe1c4cb9a83cf115222ac3f9883d10b6130c988854725ce01da003c007101a01140298055012a08d4b3a870d00161ccc00384250af656f444c876d09e613ac2db86f12236574c18e97ab0b76292202ac00700fa07fc02980550ef25f8c23f84d330ea0b5434e90e080ab011401d823f048e014c003807d2f56104c005840511262264448886910ba1db4890851b00fe099c02a85b705a202ac14980ce8157344468c86671a2501fe396826b0d3a3d3c30d87990cea118405f407d80a60114003803b048e08fc0f980678b2e2124361814280ab104c005840511321db4b8f80552d12347c67e8d1b06f61bd4386857b2b7a224441c889910ba002c22995b90d6e151c263864c80a7001c03382ab00ce001c022800b063201f41da9227277203442b7834707920fa4059853b23b616f401d88a5237a18cc31b80530896127a03ec00700ce01143a787e480bb114402e4067800e01fc3fa834d028e019c03e407f800e011403f922708460cac01d8247047e146c083407f800e150c022874f0416002c03f88b70fae3d6c6b7407f8416150c05784510e9e002c02ec7371122448433e88310ce202ac8e08de2808b01fc022800730060174bd584a32e8d017603f8045000e600c3ff8584808b01fc00385f1081606ac090819b040a0ed491393b901a2208cb42831507920fa429d860f0b7a17442cb8347066602cc07b81b5114e06c414081350316) (q (ReplayFast.packedGroup 6 0xb45bf40ad8d6e1acc5c1408d86b65462045c08b123202b44508ab1011a1f0c8d283950ecd02b612287c3011b022c48c8007071e1d9a045c00701a209143e1846f019e2ac404580f50159022e045833f0c3e143c6d788dd058e02341ea80be81170cfc5588d9b0116187c46e82c70e3a143cad8829b0c420f24371408d8d660ec40c787f90de622c4437408b811a022c0d940d1800e1d9c4508391019f007c3e140cd871e2bfa05fc0070ecd02b6056848919b902b62d885f6814b15cc41b409d814a001c0a0809d048a2e1a04ec0a5013a3502052c23b0bea02943938dde806f1c5401b409d800e2412048c2450aae0852044c0072b9d00e601c80411c75014e1cf8be480870e441cc8c42807f2dd41c98b00807b001c1fd8c432e0232aa008c261044e1b3a001c011056e07f449180bb065a02fc06680030c621052008c011065a07f405d80bf0006248c06690110b8200f4241847b1cd900f680384951cd5004619681fd017602fc0018923019a4034809821108f239c42e090148007000c15b914700221d041da964f248a014a008c5c10005003e37385ce8007000c49180cc800751340ef832b065a001c49187df0006033c25485d901ea4f62001d44d03be001c49187df096e0cb438d81fd017602fc048819b04f6102c0c081270376003c12f8003007a00e401f925906da0044021849501120484457907c81130acc156901c80873d44a1f90dc802311f42418011115e0acc843401188fa09ec09182ad203d003e20581fd012202ec19680bf289a001c491871b03be1f7c25b8181024e06ec09c813502565abc0c3827b001e3ba476a8edf0112004473e80431d260ab424f95fd0972456ca9e87a1015a167422b85f127b250fc0d883bd1c5e06f475140438376084c17d864723aa4c6c06f80d11cbd004676a8ee9000e09ec45782b31d263b9c339864306da0bec65c825d0d12176a007c40b03fa024405d832d017e513400389230e36077c3ef84b70302049c0dd96af033609ec07691d70f4e1e8c905923b0022010c23d800f013a0a941568e82801f0db40aa91df08a6003c12d409d9ce60acc74c40439dba3b4c73d939f05f622bc74740118816066c0fe809101760cb405f944d12461c6c0ef87df096e060409381bb23ae1e8c07696af00223b74769939f05f60bdc747917d1d3d0046205819b03fa024405d832d017e5134491871b03be1f7c25b8181024e06ec8eb87a7241604e409a96af08f6050c0218011289d010e001804323be38c41b6809c82870cb4050409d855a38a2008c19b23ae1e8c07681a9002238b47188e33055a4e7c17d8e288023475c3d2877d01da0274a7184ad00220b74afe93e11d41049e0cd827b024e39547268e4f1c960224076847b1ca60acc1568e411c86084c17d94890c8e47543db87bb0bfa1df43d481a903d638842748fd4824f066c13d80e5028611f4093803d0982499445d8773037213a43be8f81013a06a478c414384f63f347df84831f960acc1568f911f321304109878d2911049e23e84951f1e0acc7e24123a4ca120c01e90428243475c3d38775092a130481f40bf89a202fc9dc85a4817f1b84a2b80be81a306a471740cd83fa136c06640cfa65e228a048c1fd0122135c066c8090fbd02fe06585008177001c03680bf01760e4c63e85bb14f20ac42db8c7e817702ec6ad89d700da16cc6be874f04a102fe03680bf000e007c53082b1092502fe036801f04f902eead8806d003e001c05d8bdf017e19ec0578c170d422bec0668c1512da307435b80cf126646e2067c01f019e2202066c06d003e02ec00380bf0d422bec8cc80ab17be03448d980cc81a302bc00f8c17183a231c45580cf90b60ba41ac40bb8176466405540bb817654f4b52859b0b3203442d880ce81a3001c6418391169502ee057806d017e03441c880bb024202fc2cd86a11695048606883910b621a842cc8b46817702bc03680bf01a20e4433d914f02421a845aa8b4d118e1adc456876d01762d12090c06d015e02fc068812100da0e4405f80070d4214bc5a54121815e01b405f80d1072204843508b46824302bc03680bf01a20e442db86a11689034633d8007190a048464586b701a222b43b686a1162636c45d34121a36625b43f640d19bc6231c2de96411905033e0038c7f07222d1a05fd3bb2d522f72036c06d024202fc06880cf277634042da8a930b62109c67e4121817e03440678007071e4eec2ac40d1800e03441ce982281a3001c63483931a0d033e05f8007019e31a41c886a11661033e003838f07361a8458940cd8b62304205fcbfb000e2f7c1cb8c1b072a2bec35087b927763052036c007017e0334641806d19160cec400406d800e02fc0668c83048a2c4c0578805191201b434080ce80db001c05f80cd190631a4057824516260c8c4028c89174e01b4067cc852d4a1664400406d800e1adc388806c819b001c05f8c69015e09145898323100a32244b6859b1242322c3a087070e3e19ec64286b7174e01b6328852d079201b44d640bf800e091440280af017e0e545a980cd169625b42cd892116aa1d04383871f07a219ec5a686b7019d033612280bf072a03345aa833b1069033605f8395048a03345a68719015e0f4435b8aeb063e0df42768b44819f194457540cd848a001c40280bf072a2d4c38f873d048a) (ReplayFast.packedGroup 6 0x24a005c019111a05ecbf180070e4a01a4381800a80d325b400480190baa087c446872500de2a3c0eb82172e32021a02ec1cb0869006600c97e3238a3c8c00c97e30206017403485d5015a1bec3948a8f27d2027a056cf2300325f8c081805d00d201bc2ea875b019e036407f800707fe57d4345409f830203fc9ed409781fe0602034c5d5099a134c2cf405d80ba0064bf180690ee2134c04b4069afc601a42ea86fb0e3a169c0048087810e57c204bc0cf0db21dc2043c5970a9d017600c97e300de175402e86fb130e169c26680870c4e13fa043c0192fc6175437d85a7099a1d443d9823680bb006406785d5064d006679185d500ba006410181a7151e16ac37d80cf010e034200cc5d500ba045c037809f012e15540f386fb0031025e2ea80970df6169c54780ad0c161e3c1fc875d2a3e5522056c17b00b9025e02e817b012d027e2b287790baa57bc1fe8f2303fe5fbc002405d800e01bc2ea805d02026004462405d80de175404f93ab26e601742d386090df61464067826f01e6166c18d817f013a0c4c57b80bb09ce022401e82bf088613ac229863121b9027e03785d5013e585c079893503fe172204fc4d90db2136406786fb151e1754188951f094e00c4aa481ff1ca101be10585d500de5f8c04f80ad03e21d741f88146815b027cbf180ad00de175408780c1028e1ad2087c10f015a1062087d7e30baa3c8c082810f045a178204fd7e30baa0554925875b0eba0c14082809e82ab5f8c05687c90c9102b62ea901b00de035c06280d504165f8c266822109a602b4bf6414d8bd213649d5414989b6502a0a3c28726d503ae0038b8d028e0d6201ac035012503960728e6b01d63ab2072c0e701ca3fea03bc01f00ed025604a8b5e828f0e446604143800e139a0a0c2c1012504b63a3821905e904ae0038bef000e32540838ca311e616ec5444107800e2252076c5b914d503760d881e3253902b62eb809f8df6041a024c0490f1230da03dc0070cd901263e887330092013600382b08093001c189401d826e0074091807b009a027c01080491d7e05e40b780dd0136291409680ad24be0662056c7b528a1012600e812300f6013404f802120d2012485780ed1ffa292409f88668093027c00e8123015a05b404d8a45027e0122056c071003a01ec026809f004259e405687330caa061c9be9450815b027c03d804d004200741aa81232cf23d1c29187770f5e02b404d83a6815b4df405693cd24be4cba076c0e705da05b49b78fb525b23f9a06ec01d024605e40b78ffd01362c4204fc01d024604ac0a1809f01da05b40a0409f824600740a180dd0256013403d813703c2027c27c81471d2a0a5c810922b030e3ce49be819f1fc5051e13f83690516317473f941b1d4a0ebc730937d030d050e095801d024605bc0a0c09b026e04fc315412b803a048c198809f02f23ff2076cff7051639ba06ed06905163afa056c01d00f61954b9b9450809b00749d8915d2dfe464c8ae8057003a0d14091807b009a42bc82d836905f202b45888b251ffa0f4c0bc816d2f763acc7d487bd01ba4a347a240ad803a0134857812320b60da48c98345013e05e47fe918d136218aa026c01d23260d14091807b015a0a140768ffd02da5eec04d918d009903b68c9801d2a4a048c588809b03aa4cbc07993cd168102b68c9801d2a4a0eac1aa812320d2103417780ad0e6603b400e812320d2026c7cd81c707b21ff43f583a481db07549e6932e815b464c00e8123015a2d0463c809f02de026a056d18d068a26c410e406d950e1adc54140518492331200ec07b080200748c9918d2e4a457402b85ff265201b427f86330381013652280498b722c5a015c0ad1715007603d97250126007401593cd0102006c025927b030500be5828b3b071e2c72015c01d00f65c942ff822303a2101c181808100920134797815500560e6c076402b97320e445d2401d8126048c09583090606027c00e8051005e050400d802a828301ec09583090606048c04f801d2e4a092c0aa80a11e5d00be017824b12ba0552028c12b01a60504049402f80ae01440af402ba79a073a00ec02f003a048c09580d300f6024c20097250bfe05049e681cf0e7a1d0437d86f906a200ac0a486350a4d00ae019802b003a069c1a94141a79a5482095c07b080e53d40e88186824701ec0a3812b2e4a10a4ab2830d080e454c32f801d0ad60204091412b828e04ac165812b028e050c0a08fa7029a5dc40aa414d828201ec01081570299057e797815482af3e9cb7a415595ca2b9c1c78ae8829b051cb528274825704ac0a3c07b02823e9c57b8127276200840a688af215e274c0619097028e0b6cb988f46829b2bdc03d81411f4e049c9d88021029a5dc40a3c67715e505060a08af7028e22bc0a6d6eb2499051e7d3807b02822bdc09393b1029a055c148814715ee01ec0aa9034828f3e9c03d814115ee049c9d882a7028e3afa0abcfa700f62bdc09393b11d6642bc153815584865cda0a6cfa700f6050457b812727620a74857814781e65cda0a0c14302820a7414b812b205d050eb52953482830504b52827504ee0074061808082833acc1488e7f02575a94a9941278802471c8ae407ba29e01ea091c007097d048618f831d15f103b60038395172d03460fa80cf8baa1dc4188875a817f21fc6d8402d989a)))) (q (q (ReplayFast.packedGroup 6 0x1c04a403f80a6010c01f4053800e014c58c40eb800a022c00491b32892024c14d91b30012024c39280eb029a3762075c0092366024c2f28725039203bc08f81f7040e0a3ca248005000e1d742f492810176127c09292a50c6e00ec08480eb013a00b40a28b23088200fa092c0090836024a08fc1f7040e512408f87250d45047e3ac88070d4503be002808b001246cc20e809281db166c04540e7832a06c4c0f85aa81cb2b8456f86b315c502be002808a8157166c01840a5802e00c2022cc33048a2d9a006c345001900ceb8a834b1bfd00c600f803101da1d0433d914f279a46740198be517e22f7c02281c506b1011601893cd233a2f948a7804517e101be2de860a808b00c42de85bf2c8202b2019c031008a03b43a0867b0e7a1c1c37e93cd00661adc03780ab015e2fd405283c9077e233420d82c3029e0c54377887f10d25b4c1ac40a58d6e02943a440afa79a01bc055803300620114076889d014b22b43b6804f184101be01980bb008a03b435b80312cfe02b40729641023e16f46f188ab107a216c0cb80a507be2bfa019c031008a03b48a793cd188a3074019844106b1011600f803106b2453c62c806f01da1d0433d80af008a00ce01980ac816717c4045406f80624f3400f8c40806300c4059816300de065c07240b3806246744bd886100df063403787410d4200c40b1406f80625a943a093cd233a32a45d586a10c6a02ccab5807b02aa08cc81e857700de32c2072d3cd233a590410586cc8063057c018406f8e824f348ce96410416063c366403180621cf437d919d00de149c1da84ce80671d04350816880631cf437d80310be201ba018c73d0df601bc1aa83910062082c0cb801a806302ec07681252d4a1d048a793cd233a03bc01986b70d620394235846d006203540b581850332061a072c0bb0066067c072807906d2191c245927b02223dd42a88f7681cb102c88c8b8f05520ab407381a11cf63ab474f8e390f8205b407241a188a637d444192a3022249ea073c2ad0552068485a848108ee039c84e87c12075068615482ad216a039c0d0848d21361f0481c41a1a13e1f0481e419f817601d40c3820b09f501e603c8269091a120483840efad4a453c36a4033806603bc87d90ed08ee3bba077c0ef21c6120476840ef88e6123476e403388d6417c236803300620354077816b06da3ef47e984851f9906660fe93cf0a9d00ce235846d006609e20cbc4af0e81063639e86fb00dd03b639e86fb01da01bc0afc6310e8103b6076811f82be082c4128187057261d2076c3b501da1d04b52919d0d42047c0cb8c9c823f047c2dc819881db007c076415f8e7a1bec1ed93cd233a4cbc0ee964081db5a940af80ed1866255c3a7415fad4a007c05685b3184903b600f96a501da0ed42d880ac824b057c04581250416063400d41998722294a0cbc39116cd063e9a980a908410636300874082d3082c00d4163872201ea0afc1252d010456122811480130c6c0044157ab62007c1228331015e01ec2c9815702be114c1ca8d2c82bf56c400f824502be01ea0abc24500f6007c0ab825302bf0e5469f4157803e4154148829d203a3a3c8a2817702fa030c06086cb23260ffa0aaccb908a632a2004c097001105460a882850516391a0a8ce43053a3e4a0a3cfa105163952029c00700a632aa068c5b30015033e003855e80f7033c5be86ff00f6033c5be81390ab501ee03d80d11721051603d8b9081a35ae40a3407b80f6034452a80cf0b6a2df2068c0d11722051c0a2962706bd051e067808a81a3034400f8b3e8267001c2174117800e0fda08ac0070cd103e60038b0c814703e4051408d822a0232087c00705fd040e00396ec81c3012462b40838106038206cc56f03d9033e06c8a55019e2c241e5886a819f001c06795ae81b307fc00d8b91019e2cfc068c0072225033e10580cf003746642cd98030c2618343669135104e006c0ee816a819f007c03d8b90811f023c760828b20d902fe0038150815b02fc05695b1189902fe0688b9f1896033c5818359188e1a0406c800b039a21a405f40d99896033c5818c470d0202b462680d9180603441ac8b9f2c7a2f9c174885b110236c206cc0cf0816021a068cc4b06b202b462686b30d62313ca9c8c46819f02b4626953d18960d640568c4d0d42232c34c86d5187a313c62386b1182a19fc22981c5220216f49ea93ab011502b6b2c80072b6a0ac4045409f800e1a1204bc017229d021e03480071636308c5814069800e3f0c638839b17cd01765c5802b0cc90066994915c8017001c0058cf1010e002c678824500d1002e003800b0d420062005cb2900ba333c00f8bf7002e4674005405d800e0172034c00700d1021e594839918c50066631824517ee0e4c00c8cf080df149c045406997ee0e4c631405d98c60e5459440198e82005e2cc808a80170e44631400580ba002c2ea8019043e223400b86d304aa1c940378f230d6a1dac0eb80d9042e57d4034937324f600143048096800b3c8c00c8255002e1754002821e80d3006412a85d50d6a087c392805d0ed601bc0eb821727c6131409995de800b0014bf1405d8032002c00b86d30baa087c12a8f230d6a075c3d5400b92da002400c85d5043e2234392806f1e46045c00593ab0b56169c0eb80692a9e085c0b8813500b901a67b195190f5a) (q (ReplayFast.packedGroup 6 0x19402981750839014e01380250732003c13d80eb00a601948cc841b00e2257c62d80e1017601d430d8513015a0ee4277807920ce420c1ea956117f2016c9e84079804a09ec145827f06d240cca3c8ebc80e34664035c27b0d45019602980250732009c1ca91991815014e0128027009209ec0758399072a001c0b581dd10a214cc5cc8c0b181230346008121124202b42df90b106d24172024c025004e044408d804906c2057408c814b04f603ac0078399072a0f040328039007e024c62d805307aa233405685b5249229c49288c3880cb046408d811100920d840ae8159023a09ec07584030097248404b40498222046408e811b0296003c1e0835f02b2057402486290e090126012802704f603ac1ca8039012623340ad808a80731c1c39c871f006230246028c0d17e6094c00ac89d06820f541b9401384f60cc407580250732001cb9b81650191003e012800f051a0a1413f836900260054047914721650056007828d04fe00941b4801306da0a1413d80151d6a3eac0b7803911824caa01cc00f051a009400a827f06d2004c75a827b26520054007828d1d6a03fc09880bd050a00941b68fab03b609fc1b4801304a60e64003927b02ee442c05d90c9013a11e43958469217e51bc22c4015801e0a3413f802506d2004c1b6825305160e6413d800706060cc4428834713da190419998d501b603dc0828e531c6200540888171265e00c404e872b08d20e2a00ac00f05160a347388025072a009c71d8039034a005473181b906490056007828d05163b9c738802506da394c1278065072a001c9f4811926e2062411c80b70aa606fc1858082802709ec8188109206e0c0c8dd400f802a0a8c0388eb504f6012c7fc810102c2413c0128013001e03ac1cc802706660c144a7804902ea1d0462a82fd0b0e0efa024c01f0091012e00981e1083a0122009c049002a01c475a82a3004e09ec181804b00d61cec03c80130a76421a009c721082e3fe41a3801280f34eec00f80ac802717c42fc8013211901ae024801f009600941cc802701c2316c025801500e23ad418182a3004e09ec199835926f61acc4a7404b802a0a8c0388eb5009227e40128399004e002446583e7283631548274049802a01c40a98eb4802b00941ca802704f6001c0358e990092005404988cb22164eec6068c01015a16fc8468019001e05bc0bb908b279615c45ff40198bfe004a00ac04900d63a64012827b000e002400c8015001201240358e99004a0e64003816f27d2464c88584012e6e41b200ac009009201ac74c80250732001c7f2804b02e605bc7fc91931ee210040ce906d2e6e13e40bb80150e7d012e004804900d63a64012827b000e006600784012e4a0062024c01f00d63a640128395004e09ec95d8f3b009200c40bb817f02fa3e7c7fc8f71008306ec08580df034a0104094404980d63a64024820720fd0126035827b1d324aec79d8025004e0e6499480810092012c7fc81b51ee20694538406b804a0e64013809100d601e4035801f004a0e641ca97411a9101ae0128395004e01ac053806b11960a640128007019e4574200802302de0d8a067c06b119600941ca827b22164eec05d93290d1a20646968d4b1a6e16fc09240919d6a02440358152814f30243468bfa812309ec75a8331003e00941cc802700f32c2c070406b804e3cfc05d801f0d0e1a34628406380f20da42454051820e047a024c1092062009420b8173001e0a640114025804e014409583a1004a001c634801f00910146024827b020e001c0458063099d012601280a7004f0e7c0674025800e009c2f880510e860244012858f00d64eec490859b0cf61c7c0248be880c707fc00d404997ca0d6449581c510b616f4440860b09c2018c5f6402581220144013827b000e00940498bef0d1e14bc5f18049172e160418e80e88123001c1aa801f012203cc0954091804e166c1658633277501a6048801a80a3009c13d800700d2002400f810f00a2163c490859b020e32b437e8ca50ae600741af406984f6001c0348bf1022e033a034c005004f01a401380a5820e022a013c0690e66033c013800717d901a60138025025601a4012812b000e0e840138c7680d3007c024402784f6001c0348027003e053c012812b0b660fba012c39f0049009e034868d04f6001c08180930256002408783a10e1231c45d284ef0b060c740134069800e1ccc06780a5011616648d981072d4a2fc40348be92cfe162c5f24107a36204fc49840cf804a0254067806b0be20292067c06b07220e6c00385b1019e1664286918f11c901ae1c8839b06aa09ec0038145010e31ec2cd89210df61c1c38f8c7318d2287463b8c6b065213ac2de806a804b09ec0818107004a022a083c0070722041c0128ca2820f001c1c8814d000e0e443938107194505562cc8030804b0e4413d800702aa2a248c881fd248a04e40124155869209ec003852f0b6a00b203ac7f5041602ecac385dd0bb20554441818710ee157403a84ff04165fe203ac34f1ec601d20aac20b083a108418180fd267e63520a7c007013e32ca0a6c5b9151104960a6828d04fe0494823414da11a0a64151829f20463a5c8a3905c828b00c400bc59b002d049611c908d228e200a08fc921011503be9dd808a812f2334049409592da025a029c00718ce2fe41c88b2c8087) (ReplayFast.packedGroup 6 0x504427783c9062a4a8c04f403f8e6601dc04980bb0af612ec034803e80eb1ccc0a1824502650086005802080e71acc1ac40718cfe02ea035c4eb017501a62c8807480c719fc344809c80b7120405d4053891a02ea028c47d0175012e24a80ba8093120c05d404783be101a021c45b1bc901061b5957e8073223ca924033804e03ca018c00323f5009e002808b007600c4319802680630f9c31b93c72d064f42013c00509f600ec013850d076600c49e3817d2a1257b424f80ba806318dc01d40278a1a18dcb374025818e032c2f740238d424eea00ac025002a34ac1228023187d00560a28015187e09140124015802a0272012c00b16e1008e003838f194d00560038393194d004e0058b35048a022435080ee801f082cbf28597104a13441f9400b8026007c0128399001e0e54013802300160c3c003801304f63e9c09393b10029009e009800b04f6001c4e997cc8047001c00580130f0e1c7c02840159a923534b9b8cd3177242646a34013806209ec0128399004e008c0498015015a004c20e81fd2cc1004e019800b0602003c00980070812225c3f34033801609ec003924d044e00941cc8027004600547d383c5032a598a018c0250732009c011827b012600543f44023804e00540568013004a002c1ca827b000e05542cc8123279a30042bb8bfa802b004c0128027001e002c1ca827b000e165c00a80310b1e4eec490801b18123034600825910be1bec32e81f9265e05e429395352a663014ab586b70dee0a4414e8e84802b004c13d80070a5e024a009c013004a009c13d83990116082c00d8c390b6e010a009c025004e0e641ca8c0b0176004c0138025072a3024346800f181a1c54005824d180a0d6417485df0c2e1ae4096885906ce12742de83791115004e38f89210029003e13d80eb0016001c21495650e4a089c3118817015d002e013802304f6004c0128007001614bc0568155073216cc021400b8116004c03980270046022c1ac8025004e008c009820b00160f24007867b073209ec00380050036316c01980e110de1acc4568ba10eda36c2011c01f0027004c0058007001210048ae8633001d004e0138025072a0e646058017004a0e540138013180a094c60483991816002c1e4800f0cf6453c60685df06b1004e0138025072a0e64605871f124246c400a400b804a0e641ca802704f6012400580131816011c011817900b600e4602871f1242005409c888880730124005827b008e008c0bc805b020207a40758025072a009c0098c0d181200e40314023809209ec0758025072a009c0098c0d18120e64605800b0072061407d802303d25a940208c04804700941cc802700920e540098c0b2d4a002c13d804901d600941ca8027002630346048039180a094c35b855700460a4436a90608027004c023848f0016012413d81790095011e13d8049001605fc0254013804a0e64024839504f603ac0238d25001600e400380130136014c0bc80a923265cdc19881650a3d014e024827b00970cc402d4013801601240bd817f2326004a005c06b009200941ca839900162a8c13d8093008e233a005c049007209ec075800f004a0e54013800b0b32041c0c181871812303409e80810d3630142e1804184a61adc39a906e802b00941ca8027304d002e05d80490072003c0128395004e1a6c0058bff00961ce4390809b0ae63002005c00f0d3602ec024803904f603ac0128395000e0cc402d8069001634dc6a58d230afa026c2c98d2d02ae16fc9f389c0801709ec0758049001e1a6c01283950016350c1298070801709ec0758049001e1a6c198805b017600e40128395001604ec34d827b02fa01a4040809b01fa170c029831d002a094c35b9060802b347c2be8d32801701ac024803904f600941ca818103064aec0348593107e464c01287150176012401c8395004e094c00583d5002a180c7b680411e65002e005967f199901c6024803904f603ac012839506622eec18e8f9306d64142035c00f00720094024806b072a009c0388187030216642cd8137304d01c605d800f04f603ac01c8025009201ac1ca8027257601e40c185930b32166c03893292ea2609a03cc139026e04d40be8bff226a026c1ee857d015901c640c89c12052303460085bf015901ae13d80930c665d42031c2530d6e051c1b5906e80b700e4012815106da0dac02d4049803e0514466944d004a0e640139662807300e400f804880b73a2c14e905080a70a245da404984f60cc401c805b06c600e413d833100b6014c1af86fd1242014c024827b0662003c34d8635233202ec13d800702d6030406a951b265211b4071405b80a6003c05d869b0072041c024827b004a001c0b7813b02e204dc00e86a9011a18d4314824100c60364a42851520bd014e007806b0072007c01c8047011600941cc8039008e0e546928053026e04ba029c02507320e544dd8039000e0d8c1af805303fe1afc0d7877b27d2118c1c24053804a0e541cc8aa30072464c9be827b01d6001cb9b801302e61ed478f4047879600941cc8349072a34e44798a948073014c37e86fb0092052c13d80eb001e00941ca8027000e016c39080470071016e13d800701261a8c178805a80cb43641b4908280b756a40b5404b804a09ec0758395004e303402580ad017630241cc8c0b180a59fc8cc8c0080a7))) (q (q (ReplayFast.packedGroup 6 0x2007c245001e03fc013400f848a4aec007975120524ca2007c245001e009e99480590101003e0009199000203ec0048245001e006c40c400f8002003c07d81070c22022a007c00101f60304061800f00121ce40be859b1032009c1af80010b3605f4003824502ee041c95d801f00120034200870326ee51f40108f1f005a27043b0800b149e29345288a590a824922016c007048a002c5224021801a007c0038009048a0082013c0010012206439c80c501824564114870326ee16ba007d8330001003600080272216000401a8027000e464c01b800f001a05f43a0400fa32605c4016400d8002041c0188027003e001c0068039007a00fc0078fc500a23f2a01fd08700a241f201ec027003e001c0068e99001e394a01cc001020e007c003800d007200f40488e93001e393a01ec031003e001c0068e8f001e392a01cc001020e00c400f8007001a012402590771f7e003e1b6800e806f000401393ba806b000401393bb09f500c60008027221600041a2835d2326015c013801f000e003451b800900621c7c23680d70ec500c621c816704525a5406a811304e500b68c9816f02da4fa401c4027868a18cc1ae400f8016001c12297828007454c000c02d001e00d40c88003006e009c09c800100064f1c0da96c50079009e0018027000200dc01a81910062069c9e593c70c6205fc0fd803d01ae0cd40a0403d8006027c0784037af56000a01ac0030a1a542c03385ac8063000c286837700061434000809f00624f2c01a81932d7a16b426b9439035a5cc4bd58818806b000c28697db004e00d2018c139000500b600788f30005009e00780070562000a002c0d3233d000e016804f001e02bc0138005011608148dc88cd00621a9c1b883150656000c1e484e105ae26343cd818b007a1bb443f87f322d2553c01b403d808616dc06e4005801e001c0024037812e16dc04d4005800a0d540448037071e16dc07240378b6e037a002c005006e023c0644037800a02ec02780f5068a0d741158763026e07fc06180a103690016002802d848a009e005802700d100161d5808b000a00dc04140278b6e0212000c027000201340074001800216cc05b4027816600060008005015100060048001000a02fa000c005001202ec1d58007117e00f4056802d01b602c4b9d80a7058e0274049944d019e026400082e50f9e1f2c3f187f110c60b4c9d786ad004e062c01f4001813200f416383ab04620d5c20d83152f3e19ac1718f3d00021f2c1b4836b10c63cc478b86ad0d560ab49be81110c2a18e401f8f62813b00f405d83c92f361fdc43281cd013a1c9435382cf0f220524add40938d5e1ac404987588177001405d80f5001d02ee04d800501a102de0048142816b004c04fc58b2322003a049c7250139023e122808e80cf5b5cb37403780ce00da048c47b0175023623b80ba80f311cc05d407788a602ea03ac577017501ce2be80ba803b091400e4011844a0042031c007024500b6003802c801b0024006401184c6004202ec63b00b900ae3a1802a80bf001c65a404f81c216dc05e4037807a03240498037000e031a007c00700be16ec031804f01ce03a4007814280c7017c2dd807680bf02d403c804f01d2039c0038073071e003c048404f81d2039c3fd8589009e111c26a944908b9013e07480e704ca023404e80e7013e1adc05d8063009e03ac071805f29a2217442d88ad1102560c375853f07920c5495180de80bf027430b803c809f027c05d809d011a16ec03a804f1102216c02f803c816b091400580d880ef091403b409f819616ec06e408d81ce001404685bb013d023e005808e807f1274410803e80ef002c042403d800e02d401e80b700160e3c03b824506b1009e0139808805b009c016409d804e0272075c0270ad903a601385c881cf009c55d40e5804e3252071c027178d03860138c2a81bf009c68b40dd804e36fa06dc0271b5903660138a56819f009c56b40cb804e2b82064c02717f1031e0138bee817b009c61c40b7804e351a05ac027198102c60138bd68153009c70640a7804e32ca04fc0271b85026e0138ce2812f009c6754093804e316a048c0271545023e0138b2c811b009c5714085804e2d7a041c027174101e60138a7080ef009c5c64075804e2b3a039c027151101a60138b6a8087009c6f4403d808600f40348073040a001c2384073804e1a4a034c027036d010e005802700862b7c1b78b8d032a1a9c4c64043804e010c7048a3903361d3c46c4043804e17c407a8084807b009c00286928007009c045804305fa1abc7a7820b0b720394001803d01ce476a033c02718b601cc0704027800e009a01fc769278d00f60ff803d000a02d201ed3b903be075c06e91da807715cc05d40338066002c59b80231a5200cc2d880130b3214348c7874a8067045401e402780ee03cc01d8069004e00cc07a85cc806718dc3fd800e804f01a4013803b047e091c01980f32792019c03b803f00d3022c013803b047e091c01980f30e6618dc3168633041a082c46691b906560e8c8a382a50b2201a41f2807510ea13fc3cd95590ce6032c21f87310cb101d605d860f093e0e0426d93e50b0e1d7a034c0b5112e12d201fc5cd05621ccc05f85b300e9009e01f80770e66024c01381170e12002c05d80b10e6e2264448876d224210c403d96fb10de) (ReplayFast.packedGroup 5 0x4c0c87a82f3197d00560088043071e00a400380171972027c00f86e5196d0036000800f002200a400b809f002a16640138007195e003403a910300324362021c00100520044004803f002e166429a8041805629aa01fc001005200242088c37013e16640188c4100ee43bc03a80ad07ba1f42014c001004e0044004851d00520e3c04585b927760f74490867b14e61c7c1e88a6b082229ba014c00b000e00a4000851d011616e41ee8a4480530004a9e80010a3a03b400080070a3a00a4013803f0cf6022c2dc83dd1242182c47f806d0e0e015201fc0010a3a03ba014c0070002147404585b907ba2a1a013c0950001008e00580070051005e0058007004d0046000801700025a9400780010046001c008809f006200cc877807718e60104841803f0e81010604f800706d20db486c8fc703b60f32008c001001e004c9e68010807f00fc011800722320abc15482ad214e3b8c82082d921850046000800f008600fc011914f000e0024019804521de01dc6028c73067a011c00891070dba4c0c18780648023003c0038c731a7e00cc28486bb0d66010486c801121060db4924854500de34ca008c00f080200441664041803e001c3a283d706d60da41ea804122063f1c841883b27d20774997911911163fa47bd90a7043604343cf4047801e001c06b85ff21b221cc1b583691f8e420c9f4882922320f1a022c00f283e4f942369107220617fc33140438002003c01f8023229e350c6a580710d42441201fc001001e008c8a7800b000e002459d8b1101f201ec03186b72106441c1b683691f8e43640ed92ea80470004007800900461c7cb478921010e01d403980b50065008e0009199001e0004004803300ea00ec00980310086008c0438d371a661a8403890f280470004007914f0016001c011843310be074c588932f007e3efa021c00f000200cc01d801300ea001c02d80770a7234cc490834f03a61bec1e6852902f2393a01fc00f000e0db41b5907721aa0c34023403d802e000201cc02b14e5007606a80c501ae134400e4037801e002407c40358012003c02f80ac8063027cab5879c805700ac00585bb15f900ae00080232cb100a60668b16804f32741c780448043003c00480072e2d007e38887130029003e007808b0156000200ec79b2755003e0aa80008013000400480a4801b005465785bf197900260108001003e001c013858f0012166c49093bb0dfa1c7c006800f0802002c31a803100520d7c015801d1d86014c8694031806200d475d805321ad00d603c808d1d7d00c68688eb900b6433a015c009048a00ac02e8b88805b002c03e8e4b1d1e0db458c4027897a)) (q (ReplayFast.packedGroup 4 0x2c00b8011003200ec00994b9003a13fa00cc00b008641e485e82ed21ee17142e385a901464fa47a9806105be00b4970903c8003003400a860700010016008800f00ee002c82f801b00ea16fc021801921ae41e487b8369000a0094015853b0e9a3ff2006c009002a001c005800d00f601ac0058022801f002c0074023804e002c57e838f1629004e0118012802f001c00b8ae5071e2b9a010c015007200da00cc03f003202e200ac0150061000e010800280230044014400f801e00ba00cc00f0031006e00780868003006c0004043801e018a020c921000100fe00785fe8073453c0004035944e0002019d3cd000100c63a080008057003c5884029801e00ca009c00f0025009e0078b3280431a6c000401f801e0cc200bc00f15d10046005800700fd003600080290022002400680230b3214d40058009002e0e3c0158a42802f002c0038a450b762c52006c0010052009c00880070012003401080152776109c01a80390b6a58a200ac6a10001003600086a10002004400683d1000e4eec045842703c900360008011001200549dd808b0aea109c00b800d071e010200bc0012776022c2138011000e00240f2838f007e00ac0388a6e802b003c0008029004e0044003867b0d3e010c1c780150822328404f8599006232a403b90d50bfe) (ReplayFast.packedGroup 1 0xf400680030066417c0038021002a00e40048011001e01dc002803100821bec000801f006a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43845 : (runProg 6 (evenMask 217) (s43845,get4 s43845 0) p43845).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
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
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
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
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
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
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h46 h64 h76 h94 h100 h109 h114 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have u118 := (R (R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126) u128 128)
  have u117 := (R u126 (R u118 (R u114 Z2803 114) 118) 126)
  have u120 := (R u126 (R u118 (R u114 Z2809 114) 118) 126)
  have u102 := (R u126 (R u118 (R u114 Z2815 114) 118) 126)
  have u86 := (R u126 (R u118 (R u114 Z2816 114) 118) 126)
  have good : Claims4 f s43845 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3611,Z7457,(R u1 Z4 1)⟩,⟨Z798,(R Z4578 u120 120),Z798,Z798⟩,⟨Z1601,Z5343,Z1601,Z1601⟩,⟨(R Z2479 u64 64),(R Z5844 u120 120),(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R Z190 u100 100),Z3828,Z7621,(R Z190 u100 100)⟩,⟨Z973,Z4959,Z973,Z973⟩,⟨Z1827,(R Z5445 u100 100),Z1827,Z1827⟩,⟨Z2673,Z6803,Z2673,Z2673⟩⟩,⟨⟨(R u71 Z368 71),Z4154,Z7832,(R u71 Z368 71)⟩,⟨(R u71 Z1161 71),Z5079,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2080 u102 102) u120 120),(R Z5591 u100 100),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u121 Z2962 121),Z6890,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z4366,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨Z1387,Z5177,Z1387,Z1387⟩,⟨Z2256,(R (R Z5698 u100 100) u117 117),Z2256,Z2256⟩,⟨Z3384,Z7181,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3661,Z7497,(R u65 Z24 65)⟩,⟨(R u65 Z845 65),Z4666,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z5364 u102 102),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u121 Z2547 121),Z6714,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3868,Z7670,(R (R Z296 u86 86) u102 102)⟩,⟨Z989,(R Z4988 u120 120),Z989,Z989⟩,⟨Z1894,(R Z5470 u120 120),Z1894,Z1894⟩,⟨(R u114 Z2707 114),Z6823,(R u114 Z2707 114),(R u114 Z2707 114)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4192 u86 86),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1198,(R Z5099 u120 120),Z1198,Z1198⟩,⟨(R u46 Z2154 46),(R Z5613 u117 117),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u121 Z3047 121),Z6933,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u46 Z656 46),Z4432,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u28 Z1412 28),(R Z5206 u86 86),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u109 Z2334 109),(R Z5720 u102 102),(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3447,Z7226,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3729,Z7557,(R u1 Z40 1)⟩,⟨(R u114 Z899 114),Z4732,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1712,(R Z5387 u120 120),Z1712,Z1712⟩,⟨Z2620,Z6750,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z320 71),Z4058,Z7717,(R u71 Z320 71)⟩,⟨(R Z1022 u92 92),Z5014,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u7 Z1990 7),(R Z5504 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2839,Z6854,Z2839,Z2839⟩⟩,⟨⟨Z483,Z4262,Z483,Z483⟩,⟨(R u57 Z1248 57),Z5125,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2207,Z5645,Z2207,Z2207⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),Z6978,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4476 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5256 u86 86) u100 100),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2408,(R (R Z5751 u102 102) u120 120),Z2408,Z2408⟩,⟨Z3517,Z7274,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3795,Z7587,(R u7 (R u1 Z89 1) 7)⟩,⟨Z944,(R Z4940 u100 100),Z944,Z944⟩,⟨Z1803,Z5421,Z1803,Z1803⟩,⟨Z2651,Z6775,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z337 7),(R Z4108 u117 117),Z7801,(R u7 Z337 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5054 u120 120),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2030,(R (R Z5538 u102 102) u117 117),Z2030,Z2030⟩,⟨Z2884,Z6872,Z2884,Z2884⟩⟩,⟨⟨(R u76 Z526 76),Z4310,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5147 u102 102),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2235,(R Z5665 u100 100),Z2235,Z2235⟩,⟨Z3318,Z7059,Z3318,Z3318⟩⟩,⟨⟨Z758,(R Z4534 u102 102),Z758,Z758⟩,⟨Z1579,(R Z5316 u102 102),Z1579,Z1579⟩,⟨Z2437,Z5782,Z2437,Z2437⟩,⟨Z3564,Z7327,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3620,Z7470,(R u1 Z12 1)⟩,⟨(R u76 Z802 76),Z4586,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1605,(R Z5349 u120 120),Z1605,Z1605⟩,⟨Z2498,(R Z5848 u117 117),Z2498,Z2498⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3833,Z7627,(R u7 (R u1 Z207 1) 7)⟩,⟨Z977,Z4964,Z977,Z977⟩,⟨Z1831,(R Z5452 u100 100),Z1831,Z1831⟩,⟨Z2683,Z6807,Z2683,Z2683⟩⟩,⟨⟨Z387,Z4170,Z7847,Z387⟩,⟨(R u71 Z1169 71),(R Z5085 u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2086 57),(R Z5597 u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3019 57),Z6895,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z4384,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R Z1391 u92 92),Z5186,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2269,(R (R (R Z5702 u100 100) u117 117) u120 120),Z2269,Z2269⟩,⟨Z3390,Z7195,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3670,Z7508,(R u65 Z28 65)⟩,⟨(R u65 Z853 65),(R Z4698 u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1672 1),(R (R Z5370 u102 102) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u114 Z2590 114),Z6718,(R u114 Z2590 114),(R u114 Z2590 114)⟩⟩,⟨⟨(R u7 Z304 7),Z3882,Z7681,(R u7 Z304 7)⟩,⟨Z1000,(R Z4992 u100 100),Z1000,Z1000⟩,⟨Z1925,(R Z5478 u120 120),Z1925,Z1925⟩,⟨(R (R Z2740 u54 54) u61 61),Z6830,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4214 u86 86),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1207,Z5108,Z1207,Z1207⟩,⟨(R (R Z2185 u110 110) u122 122),Z5618,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R u121 Z3057 121),Z6941,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z683,Z4442,Z683,Z683⟩,⟨(R u28 (R Z1419 u12 12) 28),(R Z5212 u86 86),(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R Z5734 u102 102) u117 117),(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,⟨Z3472,Z7244,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3753,Z7566,(R u65 Z62 65)⟩,⟨(R u114 Z910 114),Z4908,(R u114 Z910 114),(R u114 Z910 114)⟩,⟨(R u114 Z1758 114),(R Z5399 u117 117),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2634,Z6755,Z2634,Z2634⟩⟩,⟨⟨(R u71 Z325 71),Z4070,Z7728,(R u71 Z325 71)⟩,⟨Z1044,Z5019,Z1044,Z1044⟩,⟨(R u7 Z1996 7),(R Z5510 u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2848,Z6858,Z2848,Z2848⟩⟩,⟨⟨Z491,Z4274,Z491,Z491⟩,⟨(R u121 Z1271 121),(R Z5129 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2217,(R Z5650 u120 120),Z2217,Z2217⟩,⟨(R (R Z3233 u61 61) u64 64),Z7011,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4487 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1553,(R (R Z5267 u86 86) u102 102),Z1553,Z1553⟩,⟨(R Z2423 u45 45),(R Z5757 u117 117),(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3524,Z7284,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3803,Z7601,(R u71 (R u65 Z115 65) 71)⟩,⟨Z950,Z4945,Z950,Z950⟩,⟨(R Z1814 u100 100),(R Z5431 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2657,Z6785,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z341 7),Z4118,Z7810,(R u7 Z341 7)⟩,⟨Z1129,(R Z5060 u86 86),Z1129,Z1129⟩,⟨Z2041,Z5544,Z2041,Z2041⟩,⟨(R (R Z2899 u54 54) u64 64),Z6877,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z538,(R Z4326 u102 102),Z538,Z538⟩,⟨(R u28 Z1346 28),(R Z5154 u120 120),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2239,(R Z5670 u100 100),Z2239,Z2239⟩,⟨Z3328,Z7073,Z3328,Z3328⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4544 u102 102) u120 120),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1584,Z5322,Z1584,Z1584⟩,⟨(R u109 Z2441 109),(R Z5786 u120 120),(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨Z3581,Z7388,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3642,Z7479,(R u1 Z16 1)⟩,⟨Z811,Z4603,Z811,Z811⟩,⟨Z1614,(R Z5353 u100 100),Z1614,Z1614⟩,⟨(R Z2505 u128 128),Z5852,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3858,Z7632,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u28 Z981 28),Z4978,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1835,(R (R Z5460 u102 102) u117 117),Z1835,Z1835⟩,⟨(R Z2687 u50 50),Z6812,(R Z2687 u50 50),(R Z2687 u50 50)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4177 u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1175 71),Z5089,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2119 121),(R Z5603 u102 102),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3029 57),Z6899,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u109 Z629 109),Z4403,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u28 Z1396 28),(R Z5190 u120 120),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u76 Z2275 76),(R Z5707 u100 100),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3424,Z7210,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3692,Z7520,(R u65 Z32 65)⟩,⟨Z864,Z4704,Z864,Z864⟩,⟨(R u65 Z1694 65),Z5375,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u118 (R u114 Z2598 114) 118),Z6729,(R u118 (R u114 Z2598 114) 118),(R u118 (R u114 Z2598 114) 118)⟩⟩,⟨⟨(R u7 Z309 7),Z3886,Z7702,(R u7 Z309 7)⟩,⟨Z1008,(R Z5002 u102 102),Z1008,Z1008⟩,⟨Z1931,(R Z5491 u120 120),Z1931,Z1931⟩,⟨Z2826,Z6834,Z2826,Z2826⟩⟩,⟨⟨Z472,(R Z4235 u86 86),Z472,Z472⟩,⟨(R (R Z1230 u86 86) u120 120),(R Z5115 u100 100),(R (R Z1230 u86 86) u120 120),(R (R Z1230 u86 86) u120 120)⟩,⟨Z2189,Z5624,Z2189,Z2189⟩,⟨Z3069,Z6959,Z3069,Z3069⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4451,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5236 u86 86) u102 102),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R (R Z5743 u102 102) u117 117),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3493,Z7258,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3757,Z7579,(R u65 Z66 65)⟩,⟨Z924,Z4914,Z924,Z924⟩,⟨Z1771,(R Z5409 u120 120),Z1771,Z1771⟩,⟨Z2642,Z6761,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z329 71),Z4084,Z7772,(R u71 Z329 71)⟩,⟨(R Z1070 u86 86),Z5037,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u71 Z2012 71),Z5516,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2868,Z6862,Z2868,Z2868⟩⟩,⟨⟨(R Z515 u12 12),Z4288,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u121 Z1279 121),(R (R Z5135 u100 100) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2223,(R (R Z5654 u100 100) u102 102),Z2223,Z2223⟩,⟨Z3255,Z7017,Z3255,Z3255⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4500 u100 100) u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1560,(R Z5276 u86 86),Z1560,Z1560⟩,⟨(R u109 Z2428 109),Z5769,(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3534,Z7288,Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z141,Z3818,Z7605,Z141⟩,⟨Z964,Z4950,Z964,Z964⟩,⟨Z1819,Z5436,Z1819,Z1819⟩,⟨Z2661,Z6791,Z2661,Z2661⟩⟩,⟨⟨Z360,Z4128,Z7824,Z360⟩,⟨(R u7 Z1139 7),(R Z5066 u86 86),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2049,Z5570,Z2049,Z2049⟩,⟨(R (R Z2904 u54 54) u64 64),Z6881,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u76 Z576 76),Z4342,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1358,Z5160,Z1358,Z1358⟩,⟨Z2243,(R (R Z5677 u100 100) u120 120),Z2243,Z2243⟩,⟨Z3351,Z7105,Z3351,Z3351⟩⟩,⟨⟨(R u76 Z785 76),Z4556,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1589,Z5326,Z1589,Z1589⟩,⟨Z2454,(R Z5799 u120 120),Z2454,Z2454⟩,⟨Z3589,Z7411,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3649,Z7490,(R u65 Z20 65)⟩,⟨(R u1 Z828 1),Z4618,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R Z1653 u92 92) u94 94),(R (R Z5360 u100 100) u120 120),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R u57 Z2522 57),(R (R Z5869 u117 117) u120 120),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z267,Z3862,Z7659,Z267⟩,⟨(R u28 Z985 28),Z4982,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1839,Z5464,Z1839,Z1839⟩,⟨(R Z2692 u50 50),Z6816,(R Z2692 u50 50),(R Z2692 u50 50)⟩⟩,⟨⟨(R u65 Z424 65),Z4182,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1189,Z5093,Z1189,Z1189⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z5607 u102 102),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 Z3033 57),Z6910,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z646,Z4418,Z646,Z646⟩,⟨(R u28 Z1403 28),(R Z5195 u86 86),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u76 Z2284 76),(R (R Z5714 u102 102) u120 120),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3430,Z7222,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3716,Z7539,(R u1 Z36 1)⟩,⟨(R Z888 u50 50),(R Z4716 u117 117),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u65 Z1701 65),Z5380,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R u114 Z2610 114) u122 122),Z6741,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩⟩,⟨⟨(R u7 Z316 7),Z3947,Z7708,(R u7 Z316 7)⟩,⟨(R Z1017 u92 92),(R (R Z5009 u102 102) u120 120),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u7 Z1981 7),(R Z5500 u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2833,Z6848,Z2833,Z2833⟩⟩,⟨⟨(R u76 Z479 76),(R Z4248 u86 86),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R Z1234 u86 86) u120 120),Z5120,(R (R Z1234 u86 86) u120 120),(R (R Z1234 u86 86) u120 120)⟩,⟨Z2198,Z5636,Z2198,Z2198⟩,⟨Z3105,Z6967,Z3105,Z3105⟩⟩,⟨⟨(R u7 Z707 7),Z4462,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1484,(R Z5245 u86 86),Z1484,Z1484⟩,⟨(R u62 (R u46 Z2367 46) 62),(R (R (R Z5747 u102 102) u117 117) u120 120),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3501,Z7263,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3786,Z7583,(R u65 Z70 65)⟩,⟨Z940,Z4920,Z940,Z940⟩,⟨Z1788,(R Z5416 u120 120),Z1788,Z1788⟩,⟨Z2646,Z6765,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z333 71),Z4095,Z7787,(R u71 Z333 71)⟩,⟨Z1077,Z5041,Z1077,Z1077⟩,⟨(R u71 Z2019 71),(R Z5531 u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2874 u117 117) u120 120),Z6866,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u76 Z520 76),(R Z4298 u117 117),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5141 u102 102),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2230,(R (R (R Z5660 u100 100) u102 102) u120 120),Z2230,Z2230⟩,⟨(R (R Z3259 u125 125) u128 128),Z7032,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4510 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1574,(R Z5297 u86 86),Z1574,Z1574⟩,⟨Z2432,Z5773,Z2432,Z2432⟩,⟨Z3548,Z7295,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3824,Z7614,(R Z165 u12 12)⟩,⟨Z969,(R Z4954 u100 100),Z969,Z969⟩,⟨Z1823,Z5441,Z1823,Z1823⟩,⟨Z2665,Z6798,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z364 71),Z4140,Z7828,(R u71 Z364 71)⟩,⟨(R u7 Z1146 7),Z5075,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2055,Z5586,Z2055,Z2055⟩,⟨(R u121 Z2955 121),Z6886,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4358 u120 120),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1381,Z5173,Z1381,Z1381⟩,⟨Z2248,(R (R Z5689 u100 100) u117 117),Z2248,Z2248⟩,⟨Z3357,Z7158,Z3357,Z3357⟩⟩,⟨⟨(R u76 Z791 76),Z4564,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1594,Z5338,Z1594,Z1594⟩,⟨Z2463,Z5810,Z2463,Z2463⟩,⟨Z3596,Z7421,Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3612,Z7461,(R u1 Z5 1)⟩,⟨Z799,(R Z4580 u120 120),Z799,Z799⟩,⟨Z1602,Z5345,Z1602,Z1602⟩,⟨Z2485,Z5845,Z2485,Z2485⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3829,Z7623,(R u7 (R u1 Z195 1) 7)⟩,⟨Z974,Z4961,Z974,Z974⟩,⟨Z1828,(R Z5447 u100 100),Z1828,Z1828⟩,⟨Z2674,Z6804,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z369 71),Z4156,Z7843,(R u71 Z369 71)⟩,⟨(R u71 Z1163 71),Z5081,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z5593 u100 100),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u121 Z2963 121),Z6892,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z4370,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R Z1388 u92 92),(R Z5183 u117 117),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2259,(R (R Z5699 u100 100) u120 120),Z2259,Z2259⟩,⟨Z3385,Z7188,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3663,Z7498,(R u65 Z25 65)⟩,⟨(R u65 Z847 65),Z4668,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1659,(R Z5366 u102 102),Z1659,Z1659⟩,⟨(R u121 Z2548 121),Z6715,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3875,Z7671,(R (R Z297 u86 86) u102 102)⟩,⟨(R u28 Z990 28),Z4989,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R Z1897 u45 45),Z5471,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R (R Z2717 u100 100) u120 120),Z6824,(R (R Z2717 u100 100) u120 120),(R (R Z2717 u100 100) u120 120)⟩⟩,⟨⟨Z436,(R Z4196 u86 86),Z436,Z436⟩,⟨Z1200,Z5100,Z1200,Z1200⟩,⟨(R Z2160 u58 58),(R Z5614 u120 120),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z3048 121),Z6934,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z657,Z4434,Z657,Z657⟩,⟨(R u28 (R Z1415 u12 12) 28),(R Z5207 u86 86),(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨(R u109 Z2336 109),(R (R Z5722 u102 102) u120 120),(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3469,Z7229,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3732,Z7559,(R u1 Z41 1)⟩,⟨Z904,Z4905,Z904,Z904⟩,⟨Z1723,Z5388,Z1723,Z1723⟩,⟨Z2623,Z6751,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z321 71),Z4062,Z7723,(R u71 Z321 71)⟩,⟨Z1023,Z5016,Z1023,Z1023⟩,⟨(R u7 Z1992 7),(R Z5506 u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2842,Z6855,Z2842,Z2842⟩⟩,⟨⟨Z484,Z4264,Z484,Z484⟩,⟨(R u121 Z1265 121),Z5126,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2210,Z5646,Z2210,Z2210⟩,⟨Z3211,Z6987,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z719 7),(R Z4478 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5258 u86 86) u102 102),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2411,(R Z5752 u102 102),Z2411,Z2411⟩,⟨Z3519,Z7275,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3799,Z7597,(R u7 (R u1 Z99 1) 7)⟩,⟨Z945,(R Z4941 u102 102),Z945,Z945⟩,⟨Z1805,Z5424,Z1805,Z1805⟩,⟨Z2652,Z6777,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z338 7),(R Z4112 u120 120),Z7802,(R u7 Z338 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5056,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2035,(R Z5540 u102 102),Z2035,Z2035⟩,⟨Z2885,Z6874,Z2885,Z2885⟩⟩,⟨⟨(R u76 Z529 76),Z4318,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5148,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2236,(R Z5667 u100 100),Z2236,Z2236⟩,⟨Z3319,Z7067,Z3319,Z3319⟩⟩,⟨⟨Z773,(R Z4535 u102 102),Z773,Z773⟩,⟨Z1580,Z5317,Z1580,Z1580⟩,⟨(R u109 Z2438 109),(R (R Z5783 u117 117) u120 120),(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3566,Z7328,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3632,Z7471,(R u1 Z13 1)⟩,⟨(R u76 Z803 76),Z4588,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1606,Z5350,Z1606,Z1606⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z5849 u117 117),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3835,Z7628,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u28 Z978 28),Z4965,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1832,(R Z5453 u100 100),Z1832,Z1832⟩,⟨Z2684,Z6809,Z2684,Z2684⟩⟩,⟨⟨(R u1 Z389 1),Z4171,Z7850,(R u1 Z389 1)⟩,⟨(R u71 Z1171 71),Z5086,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2112 121),(R Z5598 u102 102),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3020 57),Z6896,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z599,Z4394,Z599,Z599⟩,⟨(R Z1392 u92 92),(R (R Z5187 u117 117) u120 120),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2271,(R (R Z5704 u100 100) u117 117),Z2271,Z2271⟩,⟨Z3399,Z7202,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3689,Z7515,(R u65 Z29 65)⟩,⟨(R u65 Z854 65),(R Z4699 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1677 1),(R Z5371 u102 102),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u118 (R u114 Z2592 114) 118),Z6723,(R u118 (R u114 Z2592 114) 118),(R u118 (R u114 Z2592 114) 118)⟩⟩,⟨⟨(R u7 Z305 7),Z3883,Z7683,(R u7 Z305 7)⟩,⟨Z1002,(R Z4995 u100 100),Z1002,Z1002⟩,⟨(R u46 Z1926 46),Z5479,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6831,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4216 u86 86),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1213,(R Z5112 u120 120),Z1213,Z1213⟩,⟨(R Z2186 u122 122),Z5620,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u121 Z3058 121),Z6946,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z689,Z4443,Z689,Z689⟩,⟨Z1447,(R (R Z5219 u86 86) u120 120),Z1447,Z1447⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R Z5735 u102 102) u120 120),(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,⟨Z3473,Z7246,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3754,Z7567,(R u65 Z63 65)⟩,⟨(R Z911 u86 86),(R Z4910 u102 102),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5400 u120 120),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2635,Z6757,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z326 71),(R Z4074 u100 100),Z7729,(R u71 Z326 71)⟩,⟨Z1046,Z5020,Z1046,Z1046⟩,⟨(R u7 Z1997 7),Z5511,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2849,Z6859,Z2849,Z2849⟩⟩,⟨⟨Z493,Z4276,Z493,Z493⟩,⟨(R u121 Z1274 121),(R Z5131 u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2219,(R Z5651 u120 120),Z2219,Z2219⟩,⟨(R (R Z3234 u61 61) u64 64),Z7012,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4494 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1554,(R Z5268 u86 86),Z1554,Z1554⟩,⟨(R Z2425 u45 45),(R Z5758 u120 120),(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨Z3527,Z7285,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3805,Z7602,(R u71 (R u65 Z125 65) 71)⟩,⟨Z952,Z4947,Z952,Z952⟩,⟨(R Z1815 u100 100),(R Z5432 u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2658,Z6786,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z342 7),Z4120,Z7813,(R u7 Z342 7)⟩,⟨(R u7 Z1132 7),(R (R Z5061 u86 86) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2042,Z5549,Z2042,Z2042⟩,⟨(R (R Z2900 u54 54) u64 64),Z6878,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z545,Z4330,Z545,Z545⟩,⟨(R u28 Z1347 28),Z5155,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2240,(R Z5671 u100 100),Z2240,Z2240⟩,⟨Z3333,Z7081,Z3333,Z3333⟩⟩,⟨⟨(R Z781 u12 12),(R Z4546 u102 102),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1585,(R Z5323 u117 117),Z1585,Z1585⟩,⟨Z2444,(R Z5787 u120 120),Z2444,Z2444⟩,⟨Z3583,Z7392,Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3644,Z7481,(R u1 Z17 1)⟩,⟨(R u1 Z814 1),(R Z4608 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u28 Z1623 28),(R Z5354 u100 100),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z5864 u117 117),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩⟩,⟨⟨Z247,Z3859,Z7634,Z247⟩,⟨Z982,(R Z4979 u100 100),Z982,Z982⟩,⟨Z1836,(R (R Z5461 u102 102) u120 120),Z1836,Z1836⟩,⟨(R Z2689 u50 50),Z6813,(R Z2689 u50 50),(R Z2689 u50 50)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4178 u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1177,(R Z5090 u100 100),Z1177,Z1177⟩,⟨(R u121 (R u109 Z2121 109) 121),(R (R Z5604 u102 102) u117 117),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u57 Z3030 57),Z6900,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u109 Z632 109),(R Z4412 u120 120),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u28 Z1398 28),(R Z5191 u120 120),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u76 Z2278 76),(R Z5710 u102 102),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3425,Z7216,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3694,Z7534,(R u65 Z33 65)⟩,⟨Z875,Z4706,Z875,Z875⟩,⟨(R u65 Z1695 65),Z5377,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u118 (R u114 Z2599 114) 118),Z6730,(R u118 (R u114 Z2599 114) 118),(R u118 (R u114 Z2599 114) 118)⟩⟩,⟨⟨(R u7 Z310 7),Z3911,Z7703,(R u7 Z310 7)⟩,⟨Z1009,(R Z5005 u102 102),Z1009,Z1009⟩,⟨(R u46 Z1933 46),Z5492,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z2827,Z6835,Z2827,Z2827⟩⟩,⟨⟨Z476,(R Z4236 u86 86),Z476,Z476⟩,⟨(R (R Z1231 u86 86) u120 120),(R Z5116 u102 102),(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨Z2190,Z5633,Z2190,Z2190⟩,⟨Z3071,Z6962,Z3071,Z3071⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4454 u117 117),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5237 u86 86),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R (R Z5744 u102 102) u120 120),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3495,Z7260,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3762,Z7580,(R u65 Z67 65)⟩,⟨Z926,Z4916,Z926,Z926⟩,⟨Z1773,Z5410,Z1773,Z1773⟩,⟨Z2643,Z6762,Z2643,Z2643⟩⟩,⟨⟨(R u71 Z330 71),Z4088,Z7775,(R u71 Z330 71)⟩,⟨(R (R Z1072 u86 86) u117 117),(R Z5038 u117 117),(R (R Z1072 u86 86) u117 117),(R (R Z1072 u86 86) u117 117)⟩,⟨(R u71 Z2013 71),Z5519,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2869,Z6863,Z2869,Z2869⟩⟩,⟨⟨(R Z517 u12 12),Z4294,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u121 Z1280 121),(R Z5136 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2224,(R (R Z5656 u100 100) u102 102),Z2224,Z2224⟩,⟨Z3256,Z7018,Z3256,Z3256⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4502 u100 100) u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1563,(R Z5283 u86 86),Z1563,Z1563⟩,⟨(R u109 Z2429 109),(R Z5770 u117 117),(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3545,Z7289,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3821,Z7607,(R Z162 u12 12)⟩,⟨Z966,Z4951,Z966,Z966⟩,⟨Z1820,Z5438,Z1820,Z1820⟩,⟨Z2662,Z6793,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z361 71),Z4130,Z7825,(R u71 Z361 71)⟩,⟨(R u7 Z1141 7),(R Z5071 u86 86),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2052,Z5571,Z2052,Z2052⟩,⟨(R u57 Z2939 57),Z6883,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z577 76),Z4344,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1367,(R Z5162 u120 120),Z1367,Z1367⟩,⟨Z2244,(R Z5678 u100 100),Z2244,Z2244⟩,⟨Z3352,Z7119,Z3352,Z3352⟩⟩,⟨⟨Z787,Z4561,Z787,Z787⟩,⟨Z1590,Z5327,Z1590,Z1590⟩,⟨(R u46 Z2455 46),Z5800,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3591,Z7414,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3651,Z7492,(R u65 Z21 65)⟩,⟨(R u1 Z830 1),Z4654,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5361 u100 100),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u121 (R u114 Z2535 114) 121),(R Z5871 u117 117),(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩⟩,⟨⟨Z268,Z3863,Z7660,Z268⟩,⟨Z986,Z4984,Z986,Z986⟩,⟨Z1842,Z5466,Z1842,Z1842⟩,⟨(R u114 Z2694 114),Z6817,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R u65 Z427 65),Z4184,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1193,Z5095,Z1193,Z1193⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5608,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 Z3034 57),Z6919,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z652,(R Z4422 u100 100),Z652,Z652⟩,⟨(R u28 Z1405 28),(R (R Z5197 u86 86) u102 102),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u76 Z2287 76),(R Z5715 u102 102),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3443,Z7223,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3718,Z7542,(R u1 Z37 1)⟩,⟨(R Z890 u50 50),(R Z4722 u120 120),(R Z890 u50 50),(R Z890 u50 50)⟩,⟨(R u65 Z1703 65),Z5381,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,Z6746,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z317 7),Z4050,Z7713,(R u7 Z317 7)⟩,⟨(R Z1018 u92 92),(R Z5010 u102 102),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u7 Z1984 7),Z5501,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2834,Z6849,Z2834,Z2834⟩⟩,⟨⟨(R u76 Z480 76),(R Z4252 u86 86),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1235,Z5122,Z1235,Z1235⟩,⟨Z2200,Z5637,Z2200,Z2200⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),Z6969,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z710 7),Z4464,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1485,(R Z5246 u86 86),Z1485,Z1485⟩,⟨(R u62 (R u46 Z2368 46) 62),(R (R Z5748 u102 102) u117 117),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3503,Z7264,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3787,Z7584,(R u65 Z71 65)⟩,⟨Z941,(R Z4930 u86 86),Z941,Z941⟩,⟨Z1789,Z5417,Z1789,Z1789⟩,⟨Z2647,Z6766,Z2647,Z2647⟩⟩,⟨⟨Z334,Z4096,Z7792,Z334⟩,⟨Z1079,(R Z5048 u120 120),Z1079,Z1079⟩,⟨(R u71 Z2021 71),(R Z5532 u102 102),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2875 u117 117) u120 120),Z6867,(R (R Z2875 u117 117) u120 120),(R (R Z2875 u117 117) u120 120)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4302 u120 120),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1322,(R Z5143 u102 102),Z1322,Z1322⟩,⟨Z2232,(R (R Z5661 u100 100) u102 102),Z2232,Z2232⟩,⟨(R (R Z3260 u125 125) u128 128),Z7046,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4514 u102 102),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1575,(R (R Z5310 u86 86) u120 120),Z1575,Z1575⟩,⟨Z2433,(R Z5779 u117 117),Z2433,Z2433⟩,⟨Z3550,Z7298,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3825,Z7615,(R Z166 u12 12)⟩,⟨Z970,(R Z4955 u102 102),Z970,Z970⟩,⟨Z1824,Z5442,Z1824,Z1824⟩,⟨Z2666,Z6799,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z365 71),(R Z4142 u100 100),Z7829,(R u71 Z365 71)⟩,⟨(R u7 Z1148 7),(R Z5076 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R Z5587 u100 100) u102 102),(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,⟨(R u121 Z2956 121),Z6887,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4360 u120 120),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1384,(R Z5174 u117 117),Z1384,Z1384⟩,⟨Z2250,(R (R Z5690 u100 100) u120 120),Z2250,Z2250⟩,⟨Z3359,Z7163,Z3359,Z3359⟩⟩,⟨⟨(R u76 Z795 76),Z4570,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1597,(R Z5340 u100 100),Z1597,Z1597⟩,⟨(R u46 Z2465 46),(R Z5814 u120 120),(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3606,Z7437,Z3606,Z3606⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3613,Z7463,(R u1 Z6 1)⟩,⟨Z800,Z4582,Z800,Z800⟩,⟨Z1603,Z5347,Z1603,Z1603⟩,⟨Z2487,Z5846,Z2487,Z2487⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3830,Z7624,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z975 28),(R Z4962 u117 117),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1829,(R Z5449 u100 100),Z1829,Z1829⟩,⟨Z2675,Z6805,Z2675,Z2675⟩⟩,⟨⟨(R u71 Z370 71),Z4162,Z7844,(R u71 Z370 71)⟩,⟨(R u71 Z1165 71),Z5083,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R Z5595 u100 100) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6893,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z4374 u100 100),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R Z1389 u92 92),(R Z5184 u120 120),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2264 u12 12),(R Z5700 u100 100),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3386,Z7189,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3665,Z7499,(R u65 Z26 65)⟩,⟨(R u65 Z849 65),Z4670,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1663 1),(R Z5368 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u118 (R u114 Z2587 114) 118),Z6716,(R u118 (R u114 Z2587 114) 118),(R u118 (R u114 Z2587 114) 118)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3880,Z7672,(R (R Z298 u86 86) u102 102)⟩,⟨Z997,Z4990,Z997,Z997⟩,⟨(R u109 Z1908 109),Z5472,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨Z2735,Z6825,Z2735,Z2735⟩⟩,⟨⟨Z440,(R Z4201 u86 86),Z440,Z440⟩,⟨Z1203,Z5101,Z1203,Z1203⟩,⟨Z2164,Z5615,Z2164,Z2164⟩,⟨(R u121 Z3055 121),Z6937,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z663,Z4436,Z663,Z663⟩,⟨(R u28 (R Z1417 u12 12) 28),(R Z5209 u86 86),(R u28 (R Z1417 u12 12) 28),(R u28 (R Z1417 u12 12) 28)⟩,⟨(R u109 Z2339 109),(R Z5723 u102 102),(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3470,Z7231,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3750,Z7562,(R u1 Z42 1)⟩,⟨(R u114 Z905 114),Z4906,(R u114 Z905 114),(R u114 Z905 114)⟩,⟨(R Z1735 u50 50),Z5389,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2629,Z6752,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z322 71),Z4064,Z7725,(R u71 Z322 71)⟩,⟨Z1030,(R Z5017 u117 117),Z1030,Z1030⟩,⟨(R u7 Z1993 7),Z5508,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2843,Z6856,Z2843,Z2843⟩⟩,⟨⟨Z485,(R Z4266 u100 100),Z485,Z485⟩,⟨(R u121 Z1268 121),(R (R Z5127 u100 100) u102 102),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2212,(R (R Z5647 u117 117) u120 120),Z2212,Z2212⟩,⟨Z3231,Z6988,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z720 7),(R Z4485 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5261 u86 86) u102 102),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2418,Z5754,Z2418,Z2418⟩,⟨Z3521,Z7276,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3800,Z7598,(R u7 (R u1 Z100 1) 7)⟩,⟨Z947,Z4942,Z947,Z947⟩,⟨Z1808,Z5426,Z1808,Z1808⟩,⟨Z2655,Z6779,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z339 7),Z4114,Z7804,(R u7 Z339 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5057 u86 86),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2036,(R Z5541 u102 102),Z2036,Z2036⟩,⟨Z2888,Z6875,Z2888,Z2888⟩⟩,⟨⟨Z531,Z4319,Z531,Z531⟩,⟨Z1341,Z5150,Z1341,Z1341⟩,⟨Z2237,(R (R Z5668 u100 100) u117 117),Z2237,Z2237⟩,⟨Z3322,Z7069,Z3322,Z3322⟩⟩,⟨⟨Z774,(R (R Z4538 u102 102) u117 117),Z774,Z774⟩,⟨Z1582,Z5318,Z1582,Z1582⟩,⟨(R u109 Z2439 109),(R Z5784 u117 117),(R u109 Z2439 109),(R u109 Z2439 109)⟩,⟨Z3570,Z7330,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3633,Z7472,(R u1 Z14 1)⟩,⟨Z804,Z4594,Z804,Z804⟩,⟨(R u28 Z1611 28),Z5351,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z5850 u120 120),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3837,Z7630,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u28 Z979 28),Z4966,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1833,(R Z5454 u102 102),Z1833,Z1833⟩,⟨Z2685,Z6810,Z2685,Z2685⟩⟩,⟨⟨(R u1 Z392 1),Z4172,Z7851,(R u1 Z392 1)⟩,⟨(R u71 Z1172 71),Z5087,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z5599 u102 102),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u57 Z3021 57),Z6897,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z621 u45 45),Z4396,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1393,(R Z5188 u117 117),Z1393,Z1393⟩,⟨(R u76 Z2272 76),(R (R Z5705 u100 100) u120 120),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3413,Z7206,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3690,Z7517,(R u65 Z30 65)⟩,⟨(R u65 Z856 65),Z4702,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1689 65),(R Z5372 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u118 (R u114 Z2593 114) 118),Z6725,(R u118 (R u114 Z2593 114) 118),(R u118 (R u114 Z2593 114) 118)⟩⟩,⟨⟨(R u7 Z306 7),Z3884,Z7697,(R u7 Z306 7)⟩,⟨Z1003,(R Z4997 u100 100),Z1003,Z1003⟩,⟨Z1928,Z5480,Z1928,Z1928⟩,⟨(R (R Z2743 u54 54) u61 61),Z6832,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u76 Z469 76),(R Z4220 u86 86),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1225,Z5113,Z1225,Z1225⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5622 u120 120),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u121 Z3059 121),Z6947,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z699 u94 94),Z4444,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1458,(R (R Z5224 u86 86) u102 102),Z1458,Z1458⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),(R Z5736 u102 102),(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,⟨Z3475,Z7247,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3755,Z7569,(R u65 Z64 65)⟩,⟨Z917,Z4911,Z917,Z917⟩,⟨Z1765,Z5401,Z1765,Z1765⟩,⟨Z2638,Z6758,Z2638,Z2638⟩⟩,⟨⟨(R u71 Z327 71),(R Z4080 u102 102),Z7730,(R u71 Z327 71)⟩,⟨Z1049,Z5022,Z1049,Z1049⟩,⟨(R u71 Z2007 71),Z5512,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2850,Z6860,Z2850,Z2850⟩⟩,⟨⟨Z506,Z4278,Z506,Z506⟩,⟨(R u121 Z1276 121),(R Z5133 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2220,Z5652,Z2220,Z2220⟩,⟨(R (R Z3235 u61 61) u64 64),Z7014,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4495 u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1556,(R Z5270 u86 86),Z1556,Z1556⟩,⟨Z2426,Z5759,Z2426,Z2426⟩,⟨Z3528,Z7286,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3806,Z7603,(R u71 (R u65 Z126 65) 71)⟩,⟨Z958,(R Z4948 u117 117),Z958,Z958⟩,⟨(R Z1816 u100 100),Z5433,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2659,Z6788,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z343 7),(R Z4124 u86 86),Z7814,(R u7 Z343 7)⟩,⟨(R u7 Z1135 7),(R Z5063 u86 86),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2044,Z5557,Z2044,Z2044⟩,⟨(R (R Z2902 u54 54) u64 64),Z6879,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u76 Z573 76),Z4332,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u28 Z1349 28),Z5156,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2241,(R Z5673 u100 100),Z2241,Z2241⟩,⟨Z3335,Z7098,Z3335,Z3335⟩⟩,⟨⟨(R Z783 u12 12),(R Z4548 u102 102),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1586,(R Z5324 u120 120),Z1586,Z1586⟩,⟨Z2446,Z5788,Z2446,Z2446⟩,⟨Z3585,Z7393,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3645,Z7484,(R u1 Z18 1)⟩,⟨(R u1 Z817 1),Z4614,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5356 u100 100),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2507,(R Z5866 u120 120),Z2507,Z2507⟩⟩,⟨⟨Z261,Z3860,Z7639,Z261⟩,⟨Z983,(R Z4980 u102 102),Z983,Z983⟩,⟨Z1837,(R Z5462 u102 102),Z1837,Z1837⟩,⟨(R Z2690 u50 50),Z6814,(R Z2690 u50 50),(R Z2690 u50 50)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4179 u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1182,(R Z5091 u102 102),Z1182,Z1182⟩,⟨(R u121 Z2123 121),(R (R Z5605 u102 102) u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3031 57),Z6903,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u109 Z635 109),Z4414,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u28 Z1399 28),Z5192,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2280,(R Z5712 u102 102),Z2280,Z2280⟩,⟨Z3427,Z7218,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3696,Z7535,(R u65 Z34 65)⟩,⟨Z885,Z4707,Z885,Z885⟩,⟨(R u65 Z1698 65),(R Z5378 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u114 Z2602 114),Z6732,(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨(R u7 Z314 7),(R Z3927 u100 100),Z7705,(R u7 Z314 7)⟩,⟨Z1012,(R Z5007 u102 102),Z1012,Z1012⟩,⟨Z1937,Z5493,Z1937,Z1937⟩,⟨Z2828,Z6837,Z2828,Z2828⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4240 u86 86) u117 117),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R Z1232 u86 86) u120 120),Z5117,(R (R Z1232 u86 86) u120 120),(R (R Z1232 u86 86) u120 120)⟩,⟨Z2194,(R Z5634 u117 117),Z2194,Z2194⟩,⟨(R u28 Z3091 28),Z6963,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z4457 u120 120),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5240 u86 86),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5745 u102 102),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3498,Z7261,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3763,Z7581,(R u65 Z68 65)⟩,⟨Z935,(R Z4918 u120 120),Z935,Z935⟩,⟨Z1779,(R Z5413 u117 117),Z1779,Z1779⟩,⟨Z2644,Z6763,Z2644,Z2644⟩⟩,⟨⟨(R u71 Z331 71),Z4093,Z7777,(R u71 Z331 71)⟩,⟨(R (R Z1073 u86 86) u117 117),(R Z5039 u120 120),(R (R Z1073 u86 86) u117 117),(R (R Z1073 u86 86) u117 117)⟩,⟨(R u71 Z2016 71),(R Z5522 u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2872 u117 117) u120 120),Z6864,(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩⟩,⟨⟨(R Z518 u12 12),Z4295,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1288,(R Z5137 u100 100),Z1288,Z1288⟩,⟨Z2226,(R (R Z5658 u100 100) u102 102),Z2226,Z2226⟩,⟨Z3257,Z7029,Z3257,Z3257⟩⟩,⟨⟨(R u71 Z742 71),(R Z4506 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1566,(R (R Z5295 u86 86) u120 120),Z1566,Z1566⟩,⟨(R u109 Z2430 109),(R Z5771 u120 120),(R u109 Z2430 109),(R u109 Z2430 109)⟩,⟨Z3546,Z7291,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3822,Z7608,(R Z163 u12 12)⟩,⟨Z967,Z4952,Z967,Z967⟩,⟨Z1821,(R Z5439 u117 117),Z1821,Z1821⟩,⟨Z2663,Z6794,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z362 71),Z4136,Z7826,(R u71 Z362 71)⟩,⟨(R u7 Z1143 7),(R Z5072 u86 86),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2053,Z5580,Z2053,Z2053⟩,⟨(R u57 Z2945 57),Z6884,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z579 76),Z4350,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1378,Z5163,Z1378,Z1378⟩,⟨Z2245,(R Z5679 u100 100),Z2245,Z2245⟩,⟨Z3353,Z7145,Z3353,Z3353⟩⟩,⟨⟨Z788,Z4562,Z788,Z788⟩,⟨Z1591,Z5331,Z1591,Z1591⟩,⟨Z2459,Z5801,Z2459,Z2459⟩,⟨Z3593,Z7418,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3654,Z7494,(R u65 Z22 65)⟩,⟨(R u65 Z840 65),Z4655,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z5362 u100 100),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R u121 (R u114 Z2541 114) 121),(R Z5872 u120 120),(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩⟩,⟨⟨Z269,Z3864,Z7663,Z269⟩,⟨(R u28 Z987 28),Z4986,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1871,Z5468,Z1871,Z1871⟩,⟨(R u114 Z2696 114),Z6818,(R u114 Z2696 114),(R u114 Z2696 114)⟩⟩,⟨⟨(R u65 Z428 65),Z4186,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1195,Z5097,Z1195,Z1195⟩,⟨Z2136,Z5610,Z2136,Z2136⟩,⟨(R u121 Z3045 121),Z6920,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z653,(R Z4428 u102 102),Z653,Z653⟩,⟨(R u28 Z1407 28),(R Z5198 u86 86),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R Z2289 u100 100),(R Z5716 u102 102),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3445,Z7224,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3719,Z7548,(R u1 Z38 1)⟩,⟨Z892,(R Z4724 u120 120),Z892,Z892⟩,⟨(R u65 Z1704 65),Z5383,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2616,Z6748,Z2616,Z2616⟩⟩,⟨⟨(R u71 Z318 71),Z4052,Z7714,(R u71 Z318 71)⟩,⟨(R Z1020 u92 92),(R Z5011 u102 102),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u7 Z1986 7),Z5502,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2836,Z6851,Z2836,Z2836⟩⟩,⟨⟨(R u76 Z481 76),Z4254,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u57 Z1239 57),(R Z5123 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2204,(R Z5643 u117 117),Z2204,Z2204⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z6973,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z713 7),Z4466,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1487,(R (R Z5248 u86 86) u100 100),Z1487,Z1487⟩,⟨Z2401,(R (R Z5749 u102 102) u117 117),Z2401,Z2401⟩,⟨Z3505,Z7271,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z87,Z3789,Z7585,Z87⟩,⟨Z942,Z4937,Z942,Z942⟩,⟨Z1790,Z5418,Z1790,Z1790⟩,⟨Z2648,Z6767,Z2648,Z2648⟩⟩,⟨⟨(R u7 Z335 7),Z4102,Z7798,(R u7 Z335 7)⟩,⟨Z1082,Z5049,Z1082,Z1082⟩,⟨(R u71 Z2022 71),(R Z5535 u102 102),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2876 u120 120),Z6868,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u76 Z523 76),Z4306,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R Z5145 u102 102) u120 120),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2233,(R (R Z5662 u100 100) u102 102),Z2233,Z2233⟩,⟨(R (R Z3261 u125 125) u128 128),Z7055,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4516 u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1576,Z5314,Z1576,Z1576⟩,⟨Z2434,(R Z5780 u120 120),Z2434,Z2434⟩,⟨Z3551,Z7307,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3826,Z7616,(R u76 Z181 76)⟩,⟨Z971,Z4956,Z971,Z971⟩,⟨Z1825,(R (R Z5443 u100 100) u102 102),Z1825,Z1825⟩,⟨Z2671,Z6801,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z366 71),(R Z4144 u100 100),Z7830,(R u71 Z366 71)⟩,⟨(R u7 Z1149 7),(R Z5077 u102 102),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z5588 u100 100),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u121 Z2957 121),Z6888,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z587 76),Z4362,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1385,(R Z5175 u120 120),Z1385,Z1385⟩,⟨Z2253,(R Z5691 u100 100),Z2253,Z2253⟩,⟨Z3373,Z7174,Z3373,Z3373⟩⟩,⟨⟨(R u76 Z796 76),Z4571,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1598,(R Z5341 u102 102),Z1598,Z1598⟩,⟨(R u46 Z2469 46),(R Z5815 u120 120),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3609,Z7440,Z3609,Z3609⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3619,Z7469,(R u1 Z7 1)⟩,⟨(R u76 Z801 76),Z4584,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1604,(R Z5348 u117 117),Z1604,Z1604⟩,⟨Z2489,(R (R Z5847 u117 117) u120 120),Z2489,Z2489⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3832,Z7625,(R u7 (R u1 Z206 1) 7)⟩,⟨Z976,(R Z4963 u120 120),Z976,Z976⟩,⟨Z1830,(R (R Z5451 u100 100) u120 120),Z1830,Z1830⟩,⟨Z2676,Z6806,Z2676,Z2676⟩⟩,⟨⟨Z386,Z4164,Z7845,Z386⟩,⟨(R u71 Z1167 71),(R Z5084 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2083,(R Z5596 u100 100),Z2083,Z2083⟩,⟨Z3018,Z6894,Z3018,Z3018⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z4382,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R Z1390 u92 92),Z5185,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2267 u12 12),(R Z5701 u100 100),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3388,Z7193,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3666,Z7500,(R u65 Z27 65)⟩,⟨(R u65 Z851 65),(R Z4695 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1666 1),(R (R Z5369 u102 102) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u114 Z2589 114),Z6717,(R u114 Z2589 114),(R u114 Z2589 114)⟩⟩,⟨⟨(R u7 Z302 7),Z3881,Z7678,(R u7 Z302 7)⟩,⟨Z999,(R (R Z4991 u100 100) u102 102),Z999,Z999⟩,⟨(R (R Z1920 u102 102) u117 117),Z5476,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨Z2738,Z6827,Z2738,Z2738⟩⟩,⟨⟨Z459,(R Z4202 u86 86),Z459,Z459⟩,⟨Z1205,Z5102,Z1205,Z1205⟩,⟨(R (R Z2183 u110 110) u122 122),Z5616,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u121 Z3056 121),Z6939,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z679,Z4441,Z679,Z679⟩,⟨(R u28 (R Z1418 u12 12) 28),(R (R Z5210 u86 86) u100 100),(R u28 (R Z1418 u12 12) 28),(R u28 (R Z1418 u12 12) 28)⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),(R Z5733 u102 102),(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,⟨Z3471,Z7241,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3752,Z7564,(R u1 Z45 1)⟩,⟨(R u114 Z906 114),Z4907,(R u114 Z906 114),(R u114 Z906 114)⟩,⟨(R u114 Z1746 114),Z5398,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2632,Z6753,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z324 71),Z4068,Z7726,(R u71 Z324 71)⟩,⟨Z1032,(R Z5018 u120 120),Z1032,Z1032⟩,⟨(R u7 Z1995 7),(R Z5509 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2847,Z6857,Z2847,Z2847⟩⟩,⟨⟨Z486,(R Z4272 u102 102),Z486,Z486⟩,⟨(R u121 Z1270 121),(R Z5128 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2213,(R Z5648 u117 117),Z2213,Z2213⟩,⟨(R (R Z3232 u61 61) u64 64),Z7005,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4486 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1499 u125 125),(R (R Z5266 u86 86) u102 102),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2420,Z5756,Z2420,Z2420⟩,⟨Z3522,Z7283,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3801,Z7600,(R u7 (R u1 Z101 1) 7)⟩,⟨Z948,Z4943,Z948,Z948⟩,⟨(R Z1813 u100 100),Z5429,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2656,Z6780,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z340 7),Z4116,Z7808,(R u7 Z340 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5058 u86 86),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2038,Z5542,Z2038,Z2038⟩,⟨Z2897,Z6876,Z2897,Z2897⟩⟩,⟨⟨Z535,(R Z4322 u100 100),Z535,Z535⟩,⟨(R u28 Z1342 28),Z5152,(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2238,(R (R Z5669 u100 100) u120 120),Z2238,Z2238⟩,⟨Z3326,Z7070,Z3326,Z3326⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4542 u102 102) u120 120),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1583,Z5320,Z1583,Z1583⟩,⟨(R u109 Z2440 109),(R Z5785 u117 117),(R u109 Z2440 109),(R u109 Z2440 109)⟩,⟨Z3575,Z7366,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3635,Z7473,(R u1 Z15 1)⟩,⟨Z808,Z4596,Z808,Z808⟩,⟨(R u28 Z1612 28),(R (R Z5352 u100 100) u102 102),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z5851 u120 120),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3854,Z7631,(R u71 (R u65 Z232 65) 71)⟩,⟨Z980,Z4972,Z980,Z980⟩,⟨Z1834,(R Z5457 u102 102),Z1834,Z1834⟩,⟨Z2686,Z6811,Z2686,Z2686⟩⟩,⟨⟨(R u1 Z398 1),(R Z4176 u117 117),Z7852,(R u1 Z398 1)⟩,⟨(R u71 Z1174 71),Z5088,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2117 121),(R Z5601 u102 102),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3022 57),Z6898,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z625 u45 45),Z4402,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u28 Z1395 28),(R Z5189 u117 117),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2274,(R (R Z5706 u100 100) u120 120),Z2274,Z2274⟩,⟨Z3422,Z7208,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3691,Z7518,(R u65 Z31 65)⟩,⟨Z859,Z4703,Z859,Z859⟩,⟨(R u65 Z1692 65),Z5373,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u114 Z2596 114),Z6726,(R u114 Z2596 114),(R u114 Z2596 114)⟩⟩,⟨⟨(R u7 Z308 7),Z3885,Z7701,(R u7 Z308 7)⟩,⟨Z1006,(R (R Z4999 u100 100) u120 120),Z1006,Z1006⟩,⟨(R u46 Z1929 46),Z5489,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z2825,Z6833,Z2825,Z2825⟩⟩,⟨⟨(R u76 Z470 76),(R Z4228 u86 86),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1229 u86 86),Z5114,(R Z1229 u86 86),(R Z1229 u86 86)⟩,⟨(R (R Z2188 u110 110) u122 122),Z5623,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u121 Z3060 121),Z6955,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4450,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1461,(R (R Z5235 u86 86) u100 100),Z1461,Z1461⟩,⟨(R (R u109 Z2347 109) u125 125),(R Z5737 u102 102),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3489,Z7257,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3756,Z7576,(R u65 Z65 65)⟩,⟨Z922,Z4912,Z922,Z922⟩,⟨Z1770,Z5402,Z1770,Z1770⟩,⟨Z2640,Z6759,Z2640,Z2640⟩⟩,⟨⟨(R u71 Z328 71),Z4082,Z7769,(R u71 Z328 71)⟩,⟨Z1060,Z5027,Z1060,Z1060⟩,⟨(R u71 Z2010 71),Z5514,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2851,Z6861,Z2851,Z2851⟩⟩,⟨⟨(R Z514 u12 12),Z4286,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u121 Z1277 121),(R (R Z5134 u100 100) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2222,(R (R Z5653 u100 100) u102 102),Z2222,Z2222⟩,⟨Z3254,Z7015,Z3254,Z3254⟩⟩,⟨⟨(R u71 Z736 71),(R Z4496 u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1557,(R Z5275 u86 86),Z1557,Z1557⟩,⟨(R Z2427 u45 45),Z5760,(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨Z3530,Z7287,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3809,Z7604,(R u71 (R u65 Z127 65) 71)⟩,⟨Z961,(R Z4949 u120 120),Z961,Z961⟩,⟨Z1817,Z5434,Z1817,Z1817⟩,⟨Z2660,Z6789,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z344 7),Z4126,Z7823,(R u7 Z344 7)⟩,⟨(R u7 Z1137 7),(R Z5064 u86 86),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2047,(R Z5569 u120 120),Z2047,Z2047⟩,⟨(R Z2903 u64 64),Z6880,(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨(R u76 Z574 76),Z4334,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1355,Z5158,Z1355,Z1355⟩,⟨Z2242,(R (R Z5676 u100 100) u117 117),Z2242,Z2242⟩,⟨Z3341,Z7100,Z3341,Z3341⟩⟩,⟨⟨(R Z784 u12 12),Z4554,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1588,Z5325,Z1588,Z1588⟩,⟨Z2452,Z5797,Z2452,Z2452⟩,⟨Z3586,Z7398,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3647,Z7485,(R u65 Z19 65)⟩,⟨(R u1 Z823 1),Z4616,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1640,(R Z5358 u100 100),Z1640,Z1640⟩,⟨(R u57 Z2518 57),Z5868,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z264,Z3861,Z7656,Z264⟩,⟨(R u28 Z984 28),Z4981,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1838,(R Z5463 u102 102),Z1838,Z1838⟩,⟨Z2691,Z6815,Z2691,Z2691⟩⟩,⟨⟨(R u65 Z422 65),(R Z4180 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1186,Z5092,Z1186,Z1186⟩,⟨(R u121 Z2125 121),(R Z5606 u102 102),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3032 57),Z6905,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u109 Z644 109),Z4416,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u28 Z1401 28),(R Z5193 u86 86),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u76 Z2281 76),(R (R Z5713 u102 102) u117 117),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3428,Z7220,Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z35,Z3707,Z7537,Z35⟩,⟨(R Z887 u50 50),(R (R Z4712 u117 117) u120 120),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u65 Z1700 65),(R Z5379 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u118 (R u114 Z2605 114) 118),Z6733,(R u118 (R u114 Z2605 114) 118),(R u118 (R u114 Z2605 114) 118)⟩⟩,⟨⟨(R u7 Z315 7),Z3935,Z7707,(R u7 Z315 7)⟩,⟨Z1015,(R (R Z5008 u102 102) u117 117),Z1015,Z1015⟩,⟨Z1977,(R Z5499 u117 117),Z1977,Z1977⟩,⟨Z2830,Z6838,Z2830,Z2830⟩⟩,⟨⟨(R u76 Z478 76),(R (R Z4244 u86 86) u120 120),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R Z1233 u120 120),Z5118,(R Z1233 u120 120),(R Z1233 u120 120)⟩,⟨Z2196,(R Z5635 u120 120),Z2196,Z2196⟩,⟨(R (R Z3092 u58 58) u64 64),Z6966,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z705,(R Z4458 u120 120),Z705,Z705⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5242 u86 86),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z5746 u102 102),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3500,Z7262,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3784,Z7582,(R u65 Z69 65)⟩,⟨Z938,Z4919,Z938,Z938⟩,⟨Z1787,(R Z5415 u120 120),Z1787,Z1787⟩,⟨Z2645,Z6764,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z332 71),Z4094,Z7778,(R u71 Z332 71)⟩,⟨(R (R Z1074 u86 86) u117 117),Z5040,(R (R Z1074 u86 86) u117 117),(R (R Z1074 u86 86) u117 117)⟩,⟨(R u71 Z2018 71),(R Z5523 u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2873 u117 117) u120 120),Z6865,(R (R Z2873 u117 117) u120 120),(R (R Z2873 u117 117) u120 120)⟩⟩,⟨⟨Z519,Z4296,Z519,Z519⟩,⟨(R u28 Z1302 28),(R Z5138 u102 102),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2228,(R (R (R Z5659 u100 100) u102 102) u117 117),Z2228,Z2228⟩,⟨(R (R Z3258 u125 125) u128 128),Z7031,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4508 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1572,(R Z5296 u86 86),Z1572,Z1572⟩,⟨(R u109 Z2431 109),Z5772,(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3547,Z7294,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z164,Z3823,Z7613,Z164⟩,⟨Z968,Z4953,Z968,Z968⟩,⟨Z1822,(R Z5440 u120 120),Z1822,Z1822⟩,⟨Z2664,Z6795,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z363 71),Z4138,Z7827,(R u71 Z363 71)⟩,⟨(R u7 Z1145 7),Z5073,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2054,(R Z5584 u120 120),Z2054,Z2054⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6885,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u76 Z581 76),Z4351,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1379,Z5164,Z1379,Z1379⟩,⟨Z2247,(R Z5688 u100 100),Z2247,Z2247⟩,⟨Z3355,Z7154,Z3355,Z3355⟩⟩,⟨⟨(R u76 Z790 76),Z4563,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1592,Z5333,Z1592,Z1592⟩,⟨Z2461,Z5809,Z2461,Z2461⟩,⟨Z3594,Z7419,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3656,Z7496,(R u65 Z23 65)⟩,⟨(R u65 Z843 65),(R Z4662 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5363 u102 102),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6713,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩⟩,⟨⟨(R Z294 u86 86),Z3866,Z7669,(R Z294 u86 86)⟩,⟨(R u28 Z988 28),(R Z4987 u117 117),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R Z1893 u45 45),(R Z5469 u117 117),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2701,Z6822,Z2701,Z2701⟩⟩,⟨⟨(R u65 Z430 65),Z4188,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1197,(R Z5098 u117 117),Z1197,Z1197⟩,⟨Z2151,Z5612,Z2151,Z2151⟩,⟨(R u121 Z3046 121),Z6923,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z654,Z4430,Z654,Z654⟩,⟨(R u28 Z1409 28),(R Z5201 u86 86),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u109 Z2332 109),(R Z5718 u102 102),(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3446,Z7225,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3722,Z7550,(R u1 Z39 1)⟩,⟨(R u114 Z894 114),Z4730,(R u114 Z894 114),(R u114 Z894 114)⟩,⟨Z1706,Z5385,Z1706,Z1706⟩,⟨Z2619,Z6749,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z319 71),(R Z4056 u86 86),Z7716,(R u71 Z319 71)⟩,⟨(R Z1021 u92 92),Z5012,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u7 Z1987 7),(R (R Z5503 u117 117) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2837,Z6852,Z2837,Z2837⟩⟩,⟨⟨(R u76 Z482 76),Z4258,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u57 Z1242 57),(R Z5124 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2206,(R Z5644 u120 120),Z2206,Z2206⟩,⟨(R (R Z3121 u92 92) u122 122),Z6977,(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4474 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5249 u86 86) u100 100),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2407,(R (R Z5750 u102 102) u120 120),Z2407,Z2407⟩,⟨Z3506,Z7273,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z88,Z3793,Z7586,Z88⟩,⟨Z943,Z4939,Z943,Z943⟩,⟨Z1791,(R Z5419 u100 100),Z1791,Z1791⟩,⟨Z2649,Z6774,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z336 7),Z4103,Z7799,(R u7 Z336 7)⟩,⟨Z1088,(R Z5052 u117 117),Z1088,Z1088⟩,⟨(R u71 Z2023 71),(R Z5537 u102 102),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2877 u117 117),Z6869,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u76 Z525 76),Z4308,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z5146 u102 102),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2234,(R Z5663 u100 100),Z2234,Z2234⟩,⟨(R Z3263 u125 125),Z7056,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4528 u102 102),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1578,(R Z5315 u100 100),Z1578,Z1578⟩,⟨Z2435,Z5781,Z2435,Z2435⟩,⟨Z3563,Z7320,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3827,Z7617,(R u76 Z184 76)⟩,⟨(R u28 Z972 28),Z4957,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1826,(R Z5444 u100 100),Z1826,Z1826⟩,⟨Z2672,Z6802,Z2672,Z2672⟩⟩,⟨⟨(R u71 Z367 71),Z4150,Z7831,(R u71 Z367 71)⟩,⟨(R u71 Z1158 71),Z5078,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),(R Z5589 u100 100),(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,⟨(R u121 Z2961 121),Z6889,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z590 76),Z4364,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1386,Z5176,Z1386,Z1386⟩,⟨Z2254,(R Z5692 u100 100),Z2254,Z2254⟩,⟨Z3382,Z7175,Z3382,Z3382⟩⟩,⟨⟨(R u76 Z797 76),(R Z4576 u117 117),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1600,Z5342,Z1600,Z1600⟩,⟨Z2472,Z5816,Z2472,Z2472⟩,⟨Z3610,Z7456,Z3610,Z3610⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43845 ok43845)
