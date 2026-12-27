import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s43933 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309873) (lf 891817185730150462) (lf 57349)) (node (lf 10805829789) (lf 1035937872303685656) (lf 10805829789) (lf 10805829789)) (node (lf 117111747289221) (lf 981896876469731404) (lf 117111747289221) (lf 117111747289221)) (node (lf 106993846205060452603936802) (lf 7305658325498614562824) (lf 106993846205060452603936802) (lf 106993846205060452603936802))) (node (node (lf 352267) (lf 3277145) (lf 352267) (lf 352267)) (node (lf 15637717129) (lf 918820093944234012) (lf 15637717129) (lf 15637717129)) (node (lf 936859236700815496) (lf 1053965465624068192) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 57731273498697) (lf 720652912099065868) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1543675923) (lf 116553869885451) (lf 1543675923) (lf 1543675923)) (node (lf 12819243183) (lf 102262634922036) (lf 12819243183) (lf 12819243183)) (node (lf 13893198023) (lf 134700241453078) (lf 13893198023) (lf 13893198023)) (node (lf 7584161873) (lf 7010456384819777716246) (lf 7584161873) (lf 7584161873))) (node (node (lf 85231410240267290920763402) (lf 119854284357643) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1548445) (lf 128650914381878) (lf 1548445) (lf 1548445)) (node (lf 12618104419557713690646) (lf 134706147213400) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3293449) (lf 7674611234566125731872) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1204359) (lf 3506491) (lf 909835982286176326) (lf 1204359)) (node (lf 15235063971) (lf 1053959967663112216) (lf 15235063971) (lf 15235063971)) (node (lf 98531217821732469624815622) (lf 963886876543598676) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1603338648727339044) (lf 7305793433487435923464) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 112711552966797) (lf 3539301) (lf 112711552966797) (lf 112711552966797)) (node (lf 102816082649251) (lf 1035913683719208988) (lf 102816082649251) (lf 102816082649251)) (node (lf 99740291233317385788735498) (lf 1103472077786349576) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1925227) (lf 882782498684698636) (lf 1925227) (lf 1925227))) (node (node (lf 46731190542357) (lf 1008892087498440732) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702701) (lf 1035945568885194804) (lf 11879702701) (lf 11879702701)) (node (lf 114912858317001) (lf 1103489671851704356) (lf 114912858317001) (lf 114912858317001)) (node (lf 2023635) (lf 7674593214670058078230) (lf 2023635) (lf 2023635))) (node (node (lf 18143888236565) (lf 126451891093515) (lf 18143888236565) (lf 18143888236565)) (node (lf 1564861) (lf 8265105217603160948794) (lf 1564861) (lf 1564861)) (node (lf 66526963769429) (lf 5903624711100845686792) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277077) (lf 7305703376888051138596) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630814725) (lf 3293511) (lf 4630814725) (lf 4630814725)) (node (lf 11611185315) (lf 128650377510936) (lf 11611185315) (lf 11611185315)) (node (lf 48933166964805) (lf 116556286525524) (lf 48933166964805) (lf 48933166964805)) (node (lf 61029942616135) (lf 1071931485487562760) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1433745) (lf 3285391) (lf 1433745) (lf 1433745)) (node (lf 1351104630041640972) (lf 837764096744439852) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 42336231399437) (lf 1103475376589717516) (lf 42336231399437) (lf 42336231399437)) (node (lf 1071985919098699946) (lf 8559964871516177481748) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 30238650343447) (lf 9060614196) (lf 30238650343447) (lf 30238650343447)) (node (lf 169328347856916) (lf 1008908577555300406) (lf 169328347856916) (lf 169328347856916)) (node (lf 5704933443) (lf 1103478677137915946) (lf 5704933443) (lf 5704933443)) (node (lf 2023639) (lf 8560181045397803286550) (lf 2023639) (lf 2023639))) (node (node (lf 103914386137229) (lf 85769423388696) (lf 103914386137229) (lf 103914386137229)) (node (lf 14161584323) (lf 102262635364410) (lf 14161584323) (lf 14161584323)) (node (lf 1558295504352788506) (lf 6272568599774962565128) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3440925) (lf 8560172046994641551398) (lf 3440925) (lf 3440925)))) (node (node (node (lf 581639) (lf 3178833) (lf 581639) (lf 581639)) (node (lf 1035923583015338118) (lf 954848888547098652) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933703852041) (lf 117655798153302) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407143526599) (lf 5682272791614206427148) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 5435957257) (lf 3539321) (lf 5435957257) (lf 5435957257)) (node (lf 8707709976289488486540) (lf 1008900882047959084) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1062963875027697860) (lf 1103478675661520916) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 13503521126143398363182) (lf 8560054943508725055508) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 48929945346069) (lf 112157702848523) (lf 48929945346069) (lf 48929945346069)) (node (lf 1414162721943142426) (lf 1026938369496236086) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 46734814781461) (lf 134703328460868) (lf 46734814781461) (lf 46734814781461)) (node (lf 925793) (lf 792718202718519322) (lf 925793) (lf 925793))) (node (node (lf 1319071) (lf 128649974415384) (lf 1319071) (lf 1319071)) (node (lf 55530505150469) (lf 1008916275210747976) (lf 55530505150469) (lf 55530505150469)) (node (lf 1761487) (lf 7305604282303086018568) (lf 1761487) (lf 1761487)) (node (lf 3326247) (lf 8560226092389193351210) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 548869) (lf 3424565) (lf 1044939574134636606) (lf 548869)) (node (lf 123705863938193) (lf 112157702848536) (lf 123705863938193) (lf 123705863938193)) (node (lf 7822338331541218279556) (lf 8486529206778466173004) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369789603) (lf 6494019600652427411464) (lf 15369789603) (lf 15369789603))) (node (node (lf 42334217805837) (lf 3473755) (lf 42334217805837) (lf 42334217805837)) (node (lf 1044931881714614408) (lf 954848890426392604) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1044949476249731208) (lf 1035953266674679908) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 66528037642341) (lf 7305658327697637818380) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10403094675) (lf 125351036649479) (lf 10403094675) (lf 10403094675)) (node (lf 16040452267) (lf 109958679560244) (lf 16040452267) (lf 16040452267)) (node (lf 16040714439) (lf 1103472079396962336) (lf 16040714439) (lf 16040714439)) (node (lf 974947) (lf 6051252714582900473878) (lf 974947) (lf 974947))) (node (node (lf 102815008792731) (lf 1053965465221333003) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638576148511) (lf 8043681238323460374586) (lf 34638576148511) (lf 34638576148511)) (node (lf 1108003719927611542) (lf 5682227753418909384712) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3244301) (lf 7305793446681575456800) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597587) (lf 3277119) (lf 1071965570348023878) (lf 1597587)) (node (lf 12013887651) (lf 119854821228568) (lf 12013887651) (lf 12013887651)) (node (lf 127007083520195) (lf 8412724220483030745172) (lf 127007083520195) (lf 127007083520195)) (node (lf 130307497681061) (lf 8560172030501967134728) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 918828892453732493) (lf 3211625) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1053937981860438178) (lf 85769960947740) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 129206375243971) (lf 1103486371437723656) (lf 129206375243971) (lf 129206375243971)) (node (lf 1630363545428901930) (lf 8560181039900245147660) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 83417800140907063963435012) (lf 85770967646236) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879686289) (lf 119854821228596) (lf 11879686289) (lf 11879686289)) (node (lf 114912724066449) (lf 134701180977188) (lf 114912724066449) (lf 114912724066449)) (node (lf 1728691) (lf 7453250300183650320406) (lf 1728691) (lf 1728691))) (node (node (lf 1279039888305635348) (lf 9060679792) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12819243169) (lf 981886980865081402) (lf 12819243169) (lf 12819243169)) (node (lf 66526426865689) (lf 7010429355525432049672) (lf 66526426865689) (lf 66526426865689)) (node (lf 3277079) (lf 7453376408669798318116) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221568645) (lf 3424585) (lf 13221568645) (lf 13221568645)) (node (lf 15369347237) (lf 7379472334386467536924) (lf 15369347237) (lf 15369347237)) (node (lf 57729796874311) (lf 8412724221582542372950) (lf 57729796874311) (lf 57729796874311)) (node (lf 56631493189671) (lf 6051198665889813790732) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1695879) (lf 3359091) (lf 1695879) (lf 1695879)) (node (lf 103915460059301) (lf 918828889500385324) (lf 103915460059301) (lf 103915460059301)) (node (lf 1495237412451287052) (lf 1103490769752735756) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 15906676941) (lf 720657310145576980) (lf 15906676941) (lf 15906676941))) (node (node (lf 47832447049751) (lf 8053489675) (lf 47832447049751) (lf 47832447049751)) (node (lf 30239992635415) (lf 918844280247222326) (lf 30239992635415) (lf 30239992635415)) (node (lf 6107586627) (lf 1103489672657010736) (lf 6107586627) (lf 6107586627)) (node (lf 1693419988264484952) (lf 936831191771381782) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 846763051944411276) (lf 954857684640038936) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 15235342531) (lf 7896161336625625464904) (lf 15235342531) (lf 15235342531)) (node (lf 120410617757850) (lf 7305586267904576503816) (lf 120410617757850) (lf 120410617757850)) (node (lf 3178785) (lf 936839987864404006) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1630343) (lf 3375445) (lf 1630343) (lf 1630343)) (node (lf 15637733541) (lf 85769960472604) (lf 15637733541) (lf 15637733541)) (node (lf 99135754527527676485877768) (lf 1026940569324912730) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 135805726941351) (lf 7305586270103599759372) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 9731940489) (lf 3383707) (lf 9731940489) (lf 9731940489)) (node (lf 3288719403) (lf 1035922479812231212) (lf 3288719403) (lf 3288719403)) (node (lf 1062963875027648652) (lf 1103492969312894996) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 131407411994799) (lf 855765298966937620) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 18143619751945) (lf 1008922871206674443) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015911276715) (lf 119854284357686) (lf 105015911276715) (lf 105015911276715)) (node (lf 12544182333624451366932) (lf 1103496271203270726) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3195139) (lf 8560172040397571784730) (lf 3195139) (lf 3195139))) (node (node (lf 12819095703) (lf 7516635160) (lf 12819095703) (lf 12819095703)) (node (lf 117111478853827) (lf 1026930673720262728) (lf 117111478853827) (lf 117111478853827)) (node (lf 53332287299617) (lf 7305631303900850290696) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260715) (lf 7453367408067613327408) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 286739) (lf 3359031) (lf 7674755369545411149892) (lf 286739)) (node (lf 1335331) (lf 1026937269984591896) (lf 1335331) (lf 1335331)) (node (lf 8412670172896167501956) (lf 1035940072535146572) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15772442819) (lf 8560054936911655288840) (lf 15772442819) (lf 15772442819))) (node (node (lf 81000834017453136196747268) (lf 3490145) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 58827831894059) (lf 981870488190664732) (lf 58827831894059) (lf 58827831894059)) (node (lf 50032947060803) (lf 1053968764158951526) (lf 50032947060803) (lf 50032947060803)) (node (lf 13282160193960349040712) (lf 765688908372852748) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 12013723795) (lf 9060614168) (lf 12013723795) (lf 12013723795)) (node (lf 8781505959783715651750) (lf 963886874261880884) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53331750395977) (lf 1103492970118201376) (lf 53331750395977) (lf 53331750395977)) (node (lf 811059) (lf 6125057705276382412822) (lf 811059) (lf 811059))) (node (node (lf 102815008776339) (lf 123154362990688) (lf 102815008776339) (lf 102815008776339)) (node (lf 11732412989545260630046) (lf 8633977048683239768122) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 48934106603545) (lf 6493884492663606050824) (lf 48934106603545) (lf 48934106603545)) (node (lf 3162383) (lf 7674737335355692335136) (lf 3162383) (lf 3162383)))) (node (node (node (lf 872488965) (lf 3457347) (lf 1071971067906162768) (lf 872488965)) (node (lf 29140078338083) (lf 123152819290136) (lf 29140078338083) (lf 29140078338083)) (node (lf 127008023044291) (lf 1008922872817385556) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108474179749) (lf 8560181037701221892104) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 647185) (lf 3359083) (lf 647185) (lf 647185)) (node (lf 1417261) (lf 94566053478444) (lf 1417261) (lf 1417261)) (node (lf 981897982156300482) (lf 1103496267042521096) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 130307900137643) (lf 8560226075896518934540) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 117108525670533) (lf 981879282806915083) (lf 117108525670533) (lf 117108525670533)) (node (lf 3959857203) (lf 1035953265466703924) (lf 3959857203) (lf 3959857203)) (node (lf 8265082710607389065360) (lf 1103478676869480486) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2023543) (lf 792716003695263766) (lf 2023543) (lf 2023543))) (node (node (lf 88521223397525) (lf 837755296490422296) (lf 88521223397525) (lf 88521223397525)) (node (lf 104466222547104) (lf 1008908579166224442) (lf 104466222547104) (lf 104466222547104)) (node (lf 66526426767385) (lf 7674512142180183867400) (lf 66526426767385) (lf 66526426767385)) (node (lf 3490073) (lf 8781587017975575740452) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11074183301) (lf 3244363) (lf 11074183301) (lf 11074183301)) (node (lf 1368103) (lf 774704905868115996) (lf 1368103) (lf 1368103)) (node (lf 57729259986953) (lf 8486529212276024311894) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407277777123) (lf 7010429357724455305228) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 927837191354318982) (lf 3506547) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 97318390243469) (lf 954857686519414828) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082829) (lf 1103509461450686476) (lf 114912724082829) (lf 114912724082829)) (node (lf 1957999) (lf 7453223277486374420500) (lf 1957999) (lf 1957999))) (node (node (lf 84023517546408279848181766) (lf 9060679734) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11437512784544503578646) (lf 112157702848566) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14295916691) (lf 134701986283568) (lf 14295916691) (lf 14295916691)) (node (lf 16376496316) (lf 7305631313796454940698) (lf 16376496316) (lf 16376496316))) (node (node (lf 2214846487) (lf 94565516541976) (lf 2214846487) (lf 2214846487)) (node (lf 1613893) (lf 954873080219074632) (lf 1613893) (lf 1613893)) (node (lf 15101255887) (lf 8559964864919107715080) (lf 15101255887) (lf 15101255887)) (node (lf 3293473) (lf 792726998811541546) (lf 3293473) (lf 3293473)))) (node (node (node (lf 79791760533807327459983364) (lf 3490133) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1368201) (lf 7527172387765978988572) (lf 1368201) (lf 1368201)) (node (lf 128107132035271) (lf 1053962167089184858) (lf 128107132035271) (lf 128107132035271)) (node (lf 9076870068535266394278) (lf 8781325796003048243212) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10805715081) (lf 85770966892568) (lf 10805715081) (lf 10805715081)) (node (lf 3154468903) (lf 94566053969964) (lf 3154468903) (lf 3154468903)) (node (lf 7449747535) (lf 1103512760522489876) (lf 7449747535) (lf 7449747535)) (node (lf 16040911023) (lf 882786896731209748) (lf 16040911023) (lf 16040911023))) (node (node (lf 10330573015638421454868) (lf 1008923973335646294) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 855787295844221082) (lf 123153356161078) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 134154714497220) (lf 1103496271471706186) (lf 134154714497220) (lf 134154714497220)) (node (lf 3293443) (lf 8560181047596826542106) (lf 3293443) (lf 3293443))) (node (node (lf 18144022470681) (lf 1026922976333217816) (lf 18144022470681) (lf 18144022470681)) (node (lf 125908377182403) (lf 1035937873511891016) (lf 125908377182403) (lf 125908377182403)) (node (lf 15101206689) (lf 6493992579054663139336) (lf 15101206689) (lf 15101206689)) (node (lf 3440941) (lf 8560181059691454447664) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1106053) (lf 3359035) (lf 936856480538820676) (lf 1106053)) (node (lf 6644097059) (lf 116556286296088) (lf 6644097059) (lf 6644097059)) (node (lf 56630151028807) (lf 8265105231896812109908) (lf 56630151028807) (lf 56630151028807)) (node (lf 57731139264581) (lf 7674638242969750470664) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 112711552868493) (lf 3391845) (lf 112711552868493) (lf 112711552868493)) (node (lf 102816082665643) (lf 1008892086491807772) (lf 102816082665643) (lf 102816082665643)) (node (lf 58829174300739) (lf 1103458883646619656) (lf 58829174300739) (lf 58829174300739)) (node (lf 15638257893) (lf 792710506137124876) (lf 15638257893) (lf 15638257893))) (node (node (lf 7748434236364146507923) (lf 774704906874748956) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11216124826914795126800) (lf 1053958868151468084) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 101553310987325458780586000) (lf 1103473179177041956) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007267) (lf 7674584207470803320854) (lf 2007267) (lf 2007267))) (node (node (lf 981886983952629915) (lf 125352379449355) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1564847) (lf 918836586618650682) (lf 1564847) (lf 1564847)) (node (lf 66526426882121) (lf 630578720528236552) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293455) (lf 1044923081460219936) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1409392645) (lf 3162439) (lf 1409392645) (lf 1409392645)) (node (lf 55528357404677) (lf 125352379449368) (lf 55528357404677) (lf 55528357404677)) (node (lf 8486466157489772093574) (lf 1035944470044786772) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9003056068993060733092) (lf 8560199052099731406856) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 647215) (lf 3506539) (lf 647215) (lf 647215)) (node (lf 26941055082509) (lf 94566053494828) (lf 26941055082509) (lf 26941055082509)) (node (lf 1053962173398212802) (lf 1103463281961631756) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 129207851638955) (lf 5903633724897170210836) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 116558232961156) (lf 94565516541963) (lf 116558232961156) (lf 116558232961156)) (node (lf 12550824099) (lf 126451891093556) (lf 12550824099) (lf 12550824099)) (node (lf 1008921229187940496) (lf 1103496269055787046) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7986798679) (lf 882787996242837526) (lf 7986798679) (lf 7986798679))) (node (node (lf 103914386186381) (lf 1008892084880637976) (lf 103914386186381) (lf 103914386186381)) (node (lf 5033746499) (lf 1035930176393625658) (lf 5033746499) (lf 5033746499)) (node (lf 50033349713947) (lf 5682272789415183171592) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277083) (lf 7305703377987562766374) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1105927) (lf 3440973) (lf 1105927) (lf 1105927)) (node (lf 88859811120685952352403462) (lf 1053928081825628188) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57730333745221) (lf 1035945569556414550) (lf 57730333745221) (lf 57730333745221)) (node (lf 131407277777095) (lf 7674512144379207122956) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 3288473613) (lf 3408249) (lf 3288473613) (lf 3288473613)) (node (lf 130303739076749) (lf 963864886311043116) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323589) (lf 1103469879568367636) (lf 130306155323589) (lf 130306155323589)) (node (lf 13503521126143666995278) (lf 6494019607249497178132) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 117657878806662) (lf 102262634921995) (lf 117657878806662) (lf 117657878806662)) (node (lf 34638576050203) (lf 1035944469373550646) (lf 34638576050203) (lf 34638576050203)) (node (lf 14698569923) (lf 134702925807678) (lf 14698569923) (lf 14698569923)) (node (lf 1958079) (lf 747682206444732442) (lf 1958079) (lf 1958079))) (node (node (lf 4228112407) (lf 117653515960344) (lf 4228112407) (lf 4228112407)) (node (lf 46734412161093) (lf 981894677446475848) (lf 46734412161093) (lf 46734412161093)) (node (lf 1843359) (lf 6125012661583527231496) (lf 1843359) (lf 1843359)) (node (lf 3211559) (lf 8560172049193664806954) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13490069641) (lf 3424599) (lf 13490069641) (lf 13490069641)) (node (lf 11879620745) (lf 8633977032190565351452) (lf 11879620745) (lf 11879620745)) (node (lf 114912455598217) (lf 1026943867859796064) (lf 114912455598217) (lf 114912455598217)) (node (lf 9076870067985174806694) (lf 693631314334793740) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14027071633) (lf 102263641554968) (lf 14027071633) (lf 14027071633)) (node (lf 7449468967) (lf 7516635188) (lf 7449468967) (lf 7449468967)) (node (lf 14027448523) (lf 1103478675795738646) (lf 14027448523) (lf 14027448523)) (node (lf 62129856913457) (lf 7674755343157132083220) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 32437673631771) (lf 1008926169741606923) (lf 32437673631771) (lf 32437673631771)) (node (lf 1548475) (lf 1053968763756265526) (lf 1548475) (lf 1548475)) (node (lf 1761367) (lf 134704133767248) (lf 1761367) (lf 1761367)) (node (lf 3178761) (lf 7305649331493499338784) (lf 3178761) (lf 3178761))) (node (node (lf 87046200935750735069642768) (lf 954873077803057176) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125908377215173) (lf 954875278705459276) (lf 125908377215173) (lf 125908377215173)) (node (lf 7181475939) (lf 7674584199774221926408) (lf 7181475939) (lf 7181475939)) (node (lf 3178801) (lf 1071953475720118320) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 90117) (lf 3326257) (lf 8560181067388035842110) (lf 90117)) (node (lf 123705863954589) (lf 109958679560216) (lf 123705863954589) (lf 123705863954589)) (node (lf 125907840311429) (lf 981896877006602316) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504023779) (lf 7674593206973476683784) (lf 15504023779) (lf 15504023779))) (node (node (lf 614411) (lf 3359067) (lf 614411) (lf 614411)) (node (lf 1450121) (lf 8412670146501176623132) (lf 1450121) (lf 1450121)) (node (lf 8560226109437932765320) (lf 1053965466160939104) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66528037642343) (lf 7453223273088327909388) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1812111379) (lf 117656804573208) (lf 1812111379) (lf 1812111379)) (node (lf 16040468655) (lf 954873077803057204) (lf 16040468655) (lf 16040468655)) (node (lf 1695947) (lf 1103509462121775126) (lf 1695947) (lf 1695947)) (node (lf 7584161841) (lf 7305604289999667413014) (lf 7584161841) (lf 7584161841))) (node (node (lf 85232590831888008332066826) (lf 119855828107354) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12684992669) (lf 8053981238) (lf 12684992669) (lf 12684992669)) (node (lf 14430134471) (lf 1103512766159634536) (lf 14430134471) (lf 14430134471)) (node (lf 3326217) (lf 7305703374689027883040) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335431) (lf 3522875) (lf 936857580050448454) (lf 1335431)) (node (lf 11476983971) (lf 117655261069336) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821735768226848774) (lf 8265123246295321624660) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1603336999258325028) (lf 7453367386077380771848) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 774704907479523460) (lf 3359079) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 129205167055019) (lf 1035913684256079900) (lf 129205167055019) (lf 129205167055019)) (node (lf 113813212455107) (lf 1103473177297993736) (lf 113813212455107) (lf 113813212455107)) (node (lf 61030076604459) (lf 7453376395475658784780) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 29138736029701) (lf 1053928081825431563) (lf 29138736029701) (lf 29138736029701)) (node (lf 1450159) (lf 117655261069364) (lf 1450159) (lf 1450159)) (node (lf 123709085573325) (lf 1103490771363348516) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023603) (lf 747680007421476886) (lf 2023603) (lf 2023603))) (node (node (lf 18143888236557) (lf 128650377510923) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819341473) (lf 8412679170193105797178) (lf 12819341473) (lf 12819341473)) (node (lf 53332287332377) (lf 6051198663690790535176) (lf 53332287332377) (lf 53332287332377)) (node (lf 3162391) (lf 792723700276658212) (lf 3162391) (lf 3162391)))) (node (node (node (lf 9463472261) (lf 3342663) (lf 9463472261) (lf 9463472261)) (node (lf 15369281699) (lf 128650914381848) (lf 15369281699) (lf 15369281699)) (node (lf 57729259987013) (lf 8265123247394833252438) (lf 57729259987013) (lf 57729259987013)) (node (lf 61029942616103) (lf 5534689831825006821388) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1695889) (lf 3309935) (lf 1695889) (lf 1695889)) (node (lf 1351106279510409228) (lf 7822320301741961707564) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 44535388872717) (lf 1103478675124649996) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726117) (lf 7305604288900155785236) (lf 15906726117) (lf 15906726117))) (node (node (lf 47830836387863) (lf 7516618763) (lf 47830836387863) (lf 47830836387863)) (node (lf 1387137825643986964) (lf 1026922976333217846) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6107619411) (lf 1103496269324222506) (lf 6107619411) (lf 6107619411)) (node (lf 16577781975) (lf 7674755344256643710998) (lf 16577781975) (lf 16577781975))) (node (node (lf 720662262378037388) (lf 85769960259608) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15235326147) (lf 7896125307828606435400) (lf 15235326147) (lf 15235326147)) (node (lf 14698569931) (lf 6493929528659879837704) (lf 14698569931) (lf 14698569931)) (node (lf 3473693) (lf 7674737338654227218470) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1122439) (lf 3244369) (lf 1122439) (lf 1122439)) (node (lf 11879637157) (lf 963856087936057372) (lf 11879637157) (lf 11879637157)) (node (lf 57729796874249) (lf 1008926170815397978) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407143526567) (lf 6051207673089068548108) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 3288604689) (lf 3187075) (lf 3288604689) (lf 3288604689)) (node (lf 8707709974640019669132) (lf 1008900882584829996) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 936861435992506508) (lf 1103486372243030036) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 13503516619794991923246) (lf 7231916391796985692180) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 18143619768329) (lf 112159246712908) (lf 18143619768329) (lf 18143619768329)) (node (lf 105016045559979) (lf 1035945568885194806) (lf 105016045559979) (lf 105016045559979)) (node (lf 48933972254741) (lf 1103509465208782916) (lf 48933972254741) (lf 48933972254741)) (node (lf 211114286514272) (lf 7305766421785276301338) (lf 211114286514272) (lf 211114286514272))) (node (node (lf 10671579287) (lf 7516618776) (lf 10671579287) (lf 10671579287)) (node (lf 55531042021381) (lf 1008916275747618888) (lf 55531042021381) (lf 55531042021381)) (node (lf 1761439) (lf 693629115311538184) (lf 1761439) (lf 1761439)) (node (lf 3162411) (lf 1044928579018358826) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 155659) (lf 3473717) (lf 7674737355146901635140) (lf 155659)) (node (lf 15100813469) (lf 112158239719448) (lf 15100813469) (lf 15100813469)) (node (lf 8412634141899923931268) (lf 1026932872743518284) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15772475619) (lf 7305676339897124077576) (lf 15772475619) (lf 15772475619))) (node (node (lf 80999653353768227677749252) (lf 3490139) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1400875) (lf 954848890963263516) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 1053967664647323748) (lf 1663051) (lf 1663051)) (node (lf 62129454227529) (lf 747674509863337996) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 12013707411) (lf 125353386082328) (lf 12013707411) (lf 12013707411)) (node (lf 12819226791) (lf 109959216431156) (lf 12819226791) (lf 12819226791)) (node (lf 1958095) (lf 1103473178908606496) (lf 1958095) (lf 1958095)) (node (lf 974931) (lf 7305631311597431685142) (lf 974931) (lf 974931))) (node (node (lf 102814874558611) (lf 123154362925152) (lf 102814874558611) (lf 102814874558611)) (node (lf 11732412989545260630046) (lf 8265042167208377647162) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332287348821) (lf 5903588682303826657288) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260685) (lf 7674728328156437577760) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597603) (lf 3309887) (lf 936859779073704010) (lf 1597603)) (node (lf 15235113123) (lf 1026943867054456856) (lf 15235113123) (lf 15235113123)) (node (lf 118211393167559) (lf 8486511196778003169364) (lf 118211393167559) (lf 118211393167559)) (node (lf 125909316706469) (lf 7453376393276635529224) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 918828892453707908) (lf 3228009) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1053944579064430763) (lf 954857684640104492) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 129207314784459) (lf 1103489669972656136) (lf 129207314784459) (lf 129207314784459)) (node (lf 1630361895557480490) (lf 909804096448970764) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 83418980732527781374738436) (lf 85769960259595) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1450129) (lf 1026943867054456884) (lf 1450129) (lf 1450129)) (node (lf 123709085556881) (lf 1103509463061299236) (lf 123709085556881) (lf 123709085556881)) (node (lf 1108019663920054450) (lf 765694405930991638) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1279039888305635340) (lf 8053981195) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1548465) (lf 981886981401952314) (lf 1548465) (lf 1548465)) (node (lf 66526963769417) (lf 7231790284410349322248) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293463) (lf 7674737337554715590692) (lf 3293463) (lf 3293463)))) (node (node (node (lf 10000375941) (lf 3457353) (lf 10000375941) (lf 10000375941)) (node (lf 15369281669) (lf 7822194192156302082076) (lf 15369281669) (lf 15369281669)) (node (lf 44535120453641) (lf 8634085150467459645526) (lf 44535120453641) (lf 44535120453641)) (node (lf 65428391780423) (lf 6124985642184786214924) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1433759) (lf 3391859) (lf 1433759) (lf 1433759)) (node (lf 95119232770189) (lf 918828890037256236) (lf 95119232770189) (lf 95119232770189)) (node (lf 1495239061920055308) (lf 1103492968776024076) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 15906676909) (lf 8560009907512451268628) (lf 15906676909) (lf 15906676909))) (node (node (lf 84022336846697872777953286) (lf 123154362794038) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638307581975) (lf 1035937872303685686) (lf 34638307581975) (lf 34638307581975)) (node (lf 14430150867) (lf 1103490772168654896) (lf 14430150867) (lf 14430150867)) (node (lf 2007277) (lf 8560226081394077073430) (lf 2007277) (lf 2007277))) (node (node (lf 846764701413179532) (lf 963864884028997656) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 14161633475) (lf 8265096218100487585864) (lf 14161633475) (lf 14161633475)) (node (lf 15101288663) (lf 7453160220494521352200) (lf 15101288663) (lf 15101288663)) (node (lf 3211553) (lf 8560226090190170095654) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1122313) (lf 3391829) (lf 1122313) (lf 1122313)) (node (lf 1450151) (lf 7379535384781250838556) (lf 1450151) (lf 1450151)) (node (lf 114912455614661) (lf 1026940569861783642) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407143297191) (lf 7674521151578461880332) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10805715085) (lf 3277185) (lf 10805715085) (lf 10805715085)) (node (lf 3288719399) (lf 1035922480349102124) (lf 3288719399) (lf 3288719399)) (node (lf 1695823) (lf 1103496267847827476) (lf 1695823) (lf 1695823)) (node (lf 16040943823) (lf 7305793440084505690132) (lf 16040943823) (lf 16040943823))) (node (node (lf 48930482233365) (lf 116555749425163) (lf 48930482233365) (lf 48930482233365)) (node (lf 105015911211163) (lf 119854821228598) (lf 105015911211163) (lf 105015911211163)) (node (lf 1531270608053633044) (lf 134703462678598) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3227907) (lf 7453376403172240179226) (lf 3227907) (lf 3227907))) (node (node (lf 1302679) (lf 8053506072) (lf 1302679) (lf 1302679)) (node (lf 125907571876035) (lf 1026930674257133640) (lf 125907571876035) (lf 125907571876035)) (node (lf 6510288929) (lf 720650713075810312) (lf 6510288929) (lf 6510288929)) (node (lf 3309867) (lf 882802289893998640) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 548883) (lf 3408183) (lf 909834882774548548) (lf 548883)) (node (lf 2617548835) (lf 1035944469373550616) (lf 2617548835) (lf 2617548835)) (node (lf 1630279) (lf 1053954470507790412) (lf 1630279) (lf 1630279)) (node (lf 15772442787) (lf 7231916385199915925512) (lf 15772442787) (lf 15772442787))) (node (node (lf 86321394720901) (lf 3514795) (lf 86321394720901) (lf 86321394720901)) (node (lf 90067113590792198824411146) (lf 981870488727535644) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 58829040083011) (lf 1053968764695822438) (lf 58829040083011) (lf 58829040083011)) (node (lf 13282196222757368004680) (lf 8560054939110678544396) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 14161207443) (lf 8053260295) (lf 14161207443) (lf 14161207443)) (node (lf 1450033) (lf 1008922871206674484) (lf 1450033) (lf 1450033)) (node (lf 62127843418185) (lf 1103496268653133856) (lf 62127843418185) (lf 62127843418185)) (node (lf 679987) (lf 6272631657866327261206) (lf 679987) (lf 679987))) (node (node (lf 120409073868947) (lf 123153356161035) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819325103) (lf 900822187572265018) (lf 12819325103) (lf 12819325103)) (node (lf 53332287348809) (lf 7231754255613330292744) (lf 53332287348809) (lf 53332287348809)) (node (lf 3211535) (lf 891800693055733792) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1409359877) (lf 3195205) (lf 1071984262045827160) (lf 1409359877)) (node (lf 55528357404707) (lf 123153356161048) (lf 55528357404707) (lf 55528357404707)) (node (lf 7896134315035445444742) (lf 8486529211176512684116) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 130307497435301) (lf 8781541966586139164680) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 647179) (lf 3391851) (lf 647179) (lf 647179)) (node (lf 26941055131685) (lf 963864884029079596) (lf 26941055131685) (lf 26941055131685)) (node (lf 1053955576194228418) (lf 134699301928968) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 131407411962059) (lf 1044912086343942156) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 85771907383428) (lf 1008900883591462956) (lf 85771907383428) (lf 85771907383428)) (node (lf 3557187619) (lf 125351842578484) (lf 3557187619) (lf 3557187619)) (node (lf 941365585509941392) (lf 1103486373450989606) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8121147495) (lf 7674701301061115166742) (lf 8121147495) (lf 8121147495))) (node (node (lf 88521223397517) (lf 900805692213133336) (lf 88521223397517) (lf 88521223397517)) (node (lf 1597507) (lf 8486529196882861523002) (lf 1597507) (lf 1597507)) (node (lf 103971162662587912732344344) (lf 666607517547266056) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3162395) (lf 1044925280483475492) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13221666949) (lf 3342667) (lf 13221666949) (lf 13221666949)) (node (lf 10846928735012479320070) (lf 900805692213329948) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933703852101) (lf 1026938370301657174) (lf 48933703852101) (lf 48933703852101)) (node (lf 128108608643271) (lf 7231790286609372577804) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1187857) (lf 3539315) (lf 1187857) (lf 1187857)) (node (lf 130304007577765) (lf 954857687056285740) (lf 130304007577765) (lf 130304007577765)) (node (lf 130305886871749) (lf 1103512759985618956) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856929895) (lf 7674584206371291693076) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 84023517546408279781031942) (lf 8053506059) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11437512780695877238806) (lf 112158239719478) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14698602707) (lf 1103509463866605616) (lf 14698602707) (lf 14698602707)) (node (lf 2023663) (lf 720660608680460314) (lf 2023663) (lf 2023663))) (node (node (lf 4228128799) (lf 94566053412888) (lf 4228128799) (lf 4228128799)) (node (lf 46734143692867) (lf 8265105225299742343240) (lf 46734143692867) (lf 46734143692867)) (node (lf 1843415) (lf 8781325793804024987656) (lf 1843415) (lf 1843415)) (node (lf 3195173) (lf 8560081977201117233194) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9740205138888510980100) (lf 3539285) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1908903) (lf 7822320292945868685340) (lf 1908903) (lf 1908903)) (node (lf 114912455614601) (lf 1053962167626055770) (lf 114912455614601) (lf 114912455614601)) (node (lf 8781695141208057757862) (lf 6272586616372495335436) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 11879456905) (lf 94567060045848) (lf 11879456905) (lf 11879456905)) (node (lf 4228243499) (lf 117653515976756) (lf 4228243499) (lf 4228243499)) (node (lf 5302214727) (lf 1103469879702585366) (lf 5302214727) (lf 5302214727)) (node (lf 1076488969238724782) (lf 7453376399873705295892) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10330573011789929414664) (lf 117656804786262) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 855787295844155546) (lf 1035953265466703926) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 134154714497172) (lf 134703731114058) (lf 134154714497172) (lf 134154714497172)) (node (lf 3318163) (lf 8560199061995336056858) (lf 3318163) (lf 3318163))) (node (node (lf 18143888220177) (lf 102262098051096) (lf 18143888220177) (lf 18143888220177)) (node (lf 117111747322053) (lf 1053952271484534856) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101198496) (lf 7231862342004387381256) (lf 15101198496) (lf 15101198496)) (node (lf 3457325) (lf 936845485422542896) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 8560226106682844512324) (lf 1204357)) (node (lf 11208532131) (lf 1008923970718318616) (lf 11208532131) (lf 11208532131)) (node (lf 56630687899719) (lf 8412679184486756958292) (lf 56630687899719) (lf 56630687899719)) (node (lf 55531981545509) (lf 792708307113869320) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 95118293049477) (lf 3424613) (lf 95118293049477) (lf 95118293049477)) (node (lf 129204361732267) (lf 8486529180390187106332) (lf 129204361732267) (lf 129204361732267)) (node (lf 99739700883462732043010058) (lf 1103463281693196296) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15638257865) (lf 8560081960708442816524) (lf 15638257865) (lf 15638257865))) (node (node (lf 1220629) (lf 85770967089180) (lf 1220629) (lf 1220629)) (node (lf 11216124826914795126800) (lf 116555749425204) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 101553901283135817486237712) (lf 1103475378200330276) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007251) (lf 738672808166719510) (lf 2007251) (lf 2007251))) (node (node (lf 981886983818403986) (lf 126452897808486) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1564831) (lf 8265096210403906191418) (lf 1564831) (lf 1564831)) (node (lf 48934106505241) (lf 8781280757807751200776) (lf 48934106505241) (lf 48934106505241)) (node (lf 3326223) (lf 7305676355290286866468) (lf 3326223) (lf 3326223)))) (node (node (node (lf 2483134469) (lf 3211591) (lf 2483134469) (lf 2483134469)) (node (lf 10773132750418740527108) (lf 1053968763756265496) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8486466157489704943750) (lf 1035944470581657684) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9003074083391570215076) (lf 936823495189987336) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 81605370723245044590002182) (lf 3539307) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11068262641749675245580) (lf 8486340038001930223660) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1679437) (lf 1103464381473275916) (lf 1679437) (lf 1679437)) (node (lf 1071986469458690250) (lf 7010438369321756573716) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 954848892909928580) (lf 94566053412875) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12550824083) (lf 128650377510964) (lf 12550824083) (lf 12550824083)) (node (lf 1728595) (lf 134701315194918) (lf 1728595) (lf 1728595)) (node (lf 7986798647) (lf 7453376400973216923670) (lf 7986798647) (lf 7986798647))) (node (node (lf 88521223348365) (lf 1026906483658555416) (lf 88521223348365) (lf 88521223348365)) (node (lf 97322144410151951708749891) (lf 1035930176930496570) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 190221619183690) (lf 5903633718300100444168) (lf 190221619183690) (lf 190221619183690)) (node (lf 3293467) (lf 792724799788285990) (lf 3293467) (lf 3293467)))) (node (node (node (lf 73735) (lf 3457357) (lf 73735) (lf 73735)) (node (lf 11745419427) (lf 85769423585308) (lf 11745419427) (lf 11745419427)) (node (lf 48933166948361) (lf 1035945570093285462) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407277777063) (lf 666609716570521612) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 5435957261) (lf 3424633) (lf 5435957261) (lf 5435957261)) (node (lf 6936768500368374268044) (lf 981879284283686956) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724033677) (lf 1103472078591655956) (lf 114912724033677) (lf 114912724033677)) (node (lf 13503521126143666995246) (lf 7305676346494193844244) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 117658348609670) (lf 963880280480464968) (lf 117658348609670) (lf 117658348609670)) (node (lf 32439015923739) (lf 116555749425206) (lf 32439015923739) (lf 32439015923739)) (node (lf 14698569875) (lf 1103509464806129726) (lf 14698569875) (lf 14698569875)) (node (lf 16510730430) (lf 7305676349792728727578) (lf 16510730430) (lf 16510730430))) (node (node (lf 10805829787) (lf 123151745187864) (lf 10805829787) (lf 10805829787)) (node (lf 55530505183301) (lf 981894677983346760) (lf 55530505183301) (lf 55530505183301)) (node (lf 1794263) (lf 6272586614173472079880) (lf 1794263) (lf 1794263)) (node (lf 3227943) (lf 7674737340853250474026) (lf 3227943) (lf 3227943)))) (node (node (node (lf 900799099506311300) (lf 3473751) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 15637815461) (lf 900805694897848348) (lf 15637815461) (lf 15637815461)) (node (lf 128106595131529) (lf 1026943868396666976) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908841) (lf 8559982881516640485388) (lf 1908841) (lf 1908841))) (node (node (lf 14027202705) (lf 109960223064088) (lf 14027202705) (lf 14027202705)) (node (lf 7449600047) (lf 8053506100) (lf 7449600047) (lf 7449600047)) (node (lf 14027448519) (lf 1103489670912180246) (lf 14027448519) (lf 14027448519)) (node (lf 7584211025) (lf 936830092259754004) (lf 7584211025) (lf 7584211025))) (node (node (lf 32437539397651) (lf 1026940568519524363) (lf 32437539397651) (lf 32437539397651)) (node (lf 12685107373) (lf 126451354222646) (lf 12685107373) (lf 12685107373)) (node (lf 48934106488855) (lf 1103509466014089296) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211529) (lf 7305658338692754096160) (lf 3211529) (lf 3211529))) (node (node (lf 10625756950164884652048) (lf 963880277192015896) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 117111478853765) (lf 954875279242330188) (lf 117111478853765) (lf 117111478853765)) (node (lf 7181492323) (lf 738665111585325064) (lf 7181492323) (lf 7181492323)) (node (lf 3211569) (lf 7305793463174249873470) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 155653) (lf 3375413) (lf 936853182003937342) (lf 155653)) (node (lf 15100813471) (lf 109959216431128) (lf 15100813471) (lf 15100813471)) (node (lf 125908377182341) (lf 1008918474234003532) (lf 125908377182341) (lf 125908377182341)) (node (lf 15772459235) (lf 747672310840082440) (lf 15772459235) (lf 15772459235))) (node (node (lf 1155085) (lf 3391835) (lf 1155085) (lf 1155085)) (node (lf 1908913) (lf 8486457122796149047324) (lf 1908913) (lf 1908913)) (node (lf 1044945627757707400) (lf 123153356292192) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 62129454243913) (lf 738667310608580620) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1812127763) (lf 119855827861528) (lf 1812127763) (lf 1812127763)) (node (lf 11745452199) (lf 1008916274136809524) (lf 11745452199) (lf 11745452199)) (node (lf 16040714443) (lf 1103496268250480666) (lf 16040714443) (lf 16040714443)) (node (lf 62129454063665) (lf 693636811892932630) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 85232590957989897410068490) (lf 119854821228555) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1564735) (lf 7822320309438543102010) (lf 1564735) (lf 1564735)) (node (lf 16577650887) (lf 5460866824533992112136) (lf 16577650887) (lf 16577650887)) (node (lf 3178765) (lf 792721501253402656) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597575) (lf 3162431) (lf 8560226107782356140102) (lf 1597575)) (node (lf 12013854883) (lf 117655797940248) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821735768159698950) (lf 981901274516242516) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1603338648727093284) (lf 7674728314962298044424) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 918820095555379332) (lf 3408231) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 129205167022243) (lf 1053928082228723740) (lf 129205167022243) (lf 129205167022243)) (node (lf 120410416455883) (lf 1103475376321282056) (lf 120410416455883) (lf 120410416455883)) (node (lf 1630363545429098570) (lf 7674737324360576057356) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 46732801155093) (lf 85770967580700) (lf 46732801155093) (lf 46732801155093)) (node (lf 1450157) (lf 117655797940276) (lf 1450157) (lf 1450157)) (node (lf 123709085573321) (lf 1103492970386636836) (lf 123709085573321) (lf 123709085573321)) (node (lf 1859795) (lf 6494019608349008805910) (lf 1859795) (lf 1859795))) (node (node (lf 15944730714125) (lf 128651921129578) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564849) (lf 963872582355566650) (lf 1564849) (lf 1564849)) (node (lf 66526426865737) (lf 6124985639985762959368) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211543) (lf 8560081973902582349860) (lf 3211543) (lf 3211543)))) (node (node (node (lf 10000343173) (lf 3375433) (lf 10000343173) (lf 10000343173)) (node (lf 125905692565667) (lf 8053981208) (lf 125905692565667) (lf 125905692565667)) (node (lf 40136939708425) (lf 981902374027870294) (lf 40136939708425) (lf 40136939708425)) (node (lf 57731273252903) (lf 5682263784414951669772) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1302663) (lf 3342703) (lf 1302663) (lf 1302663)) (node (lf 97318390292645) (lf 900814490990870572) (lf 97318390292645) (lf 97318390292645)) (node (lf 1495239061920104516) (lf 1103486371706159116) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 15906726093) (lf 693635712381304852) (lf 15906726093) (lf 15906726093))) (node (node (lf 47832447000599) (lf 8053489671) (lf 47832447000599) (lf 47832447000599)) (node (lf 169328347742228) (lf 102262098051126) (lf 169328347742228) (lf 169328347742228)) (node (lf 5839151171) (lf 134701583630378) (lf 5839151171) (lf 5839151171)) (node (lf 8121147497) (lf 909809594007109654) (lf 8121147497) (lf 8121147497))) (node (node (lf 846764701413228692) (lf 94561490010136) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 13624729795) (lf 918844282663174216) (lf 13624729795) (lf 13624729795)) (node (lf 14698569883) (lf 7010438362724686807048) (lf 14698569883) (lf 14698569883)) (node (lf 3490077) (lf 891803991590617126) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1237127) (lf 3293521) (lf 1237127) (lf 1237127)) (node (lf 1368229) (lf 1035913683047727132) (lf 1368229) (lf 1368229)) (node (lf 57730333745161) (lf 1008926171352268890) (lf 57730333745161) (lf 57730333745161)) (node (lf 127008828350631) (lf 6272568601973985820684) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 5436088337) (lf 3219847) (lf 5436088337) (lf 5436088337)) (node (lf 8707709976289488437388) (lf 1026915280557473836) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062963875027697804) (lf 1103489670777962516) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16040943847) (lf 7453277320681902964756) (lf 16040943847) (lf 16040943847))) (node (node (lf 48930482233367) (lf 112158239719435) (lf 48930482233367) (lf 48930482233367)) (node (lf 105016045559963) (lf 117655261069366) (lf 105016045559963) (lf 105016045559963)) (node (lf 1531272257522516036) (lf 1103512763743715396) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3162371) (lf 855768597501820954) (lf 3162371) (lf 3162371))) (node (node (lf 12819095707) (lf 8053489688) (lf 12819095707) (lf 12819095707)) (node (lf 97926090784102505085681668) (lf 8486529204579442917448) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1008926177661403294) (lf 8559982879317617229832) (lf 1008926177661403294) (lf 1008926177661403294)) (node (lf 3195179) (lf 7305766433879904206896) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 286731) (lf 3506485) (lf 891820484265033796) (lf 286731)) (node (lf 15100813457) (lf 963886874261880856) (lf 15100813457) (lf 15100813457)) (node (lf 8412670170696942895236) (lf 1026932873280389196) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15504007363) (lf 7674611221371986198536) (lf 15504007363) (lf 15504007363))) (node (node (lf 81000833945388945089052676) (lf 3539291) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 25841543503907) (lf 963856089681149980) (lf 25841543503907) (lf 25841543503907)) (node (lf 50033081294923) (lf 1053967665184194660) (lf 50033081294923) (lf 50033081294923)) (node (lf 66527500738633) (lf 7305676342096147333132) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14161191059) (lf 126452897726488) (lf 14161191059) (lf 14161191059)) (node (lf 16040452263) (lf 112157702848564) (lf 16040452263) (lf 16040452263)) (node (lf 1712209) (lf 1103478676466827296) (lf 1712209) (lf 1712209)) (node (lf 974899) (lf 720658409657204758) (lf 974899) (lf 974899))) (node (node (lf 120407060603027) (lf 123152819290123) (lf 120407060603027) (lf 120407060603027)) (node (lf 1432179320012783646) (lf 8412616119798322495546) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 48934106603593) (lf 6051162634893771505672) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293453) (lf 882793493800976416) (lf 3293453) (lf 3293453)))) (node (node (node (lf 873787397950718084) (lf 3350935) (lf 1044946171204403274) (lf 873787397950718084)) (node (lf 8338730055520019054755) (lf 1035951066443415576) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127007486189767) (lf 8634085149367948017748) (lf 127007486189767) (lf 127007486189767)) (node (lf 130307766132933) (lf 7674737322161552801800) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 253969) (lf 3309929) (lf 253969) (lf 253969)) (node (lf 1053944578930204834) (lf 1026915279751774252) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 129206509461699) (lf 1103490769484300296) (lf 129206509461699) (lf 129206509461699)) (node (lf 131407546245323) (lf 8560199054298754662412) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 83418980840614172431630340) (lf 94567060127788) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1466419) (lf 123152819290164) (lf 1466419) (lf 1466419)) (node (lf 123709085524113) (lf 1103512761596231716) (lf 123709085524113) (lf 123709085524113)) (node (lf 2007269) (lf 7305703369191469744150) (lf 2007269) (lf 2007269))) (node (node (lf 1279038238836817932) (lf 774704900767711256) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1548449) (lf 8486511182484352008250) (lf 1548449) (lf 1548449)) (node (lf 53332287234073) (lf 7305577260705321746440) (lf 53332287234073) (lf 53332287234073)) (node (lf 3326231) (lf 891802892078989348) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11074117765) (lf 3162443) (lf 11074117765) (lf 11074117765)) (node (lf 125905692565637) (lf 8264916049926136627228) (lf 125905692565637) (lf 125905692565637)) (node (lf 57730333745223) (lf 1008923971792142422) (lf 57730333745223) (lf 57730333745223)) (node (lf 61029808136231) (lf 6272559594774731063308) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1695903) (lf 3424627) (lf 1695903) (lf 1695903)) (node (lf 103915460059277) (lf 7896161321232462676012) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912724082885) (lf 1103496267310956556) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906480301) (lf 6272631656766815633428) (lf 15906480301) (lf 15906480301))) (node (node (lf 84023517438318590189256710) (lf 9060614198) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 65424633159703) (lf 109958679560246) (lf 65424633159703) (lf 65424633159703)) (node (lf 14698586323) (lf 1103492971191943216) (lf 14698586323) (lf 14698586323)) (node (lf 2007229) (lf 8781587010278994346006) (lf 2007229) (lf 2007229))) (node (node (lf 1302559) (lf 1008900880973791256) (lf 1302559) (lf 1302559)) (node (lf 15235375299) (lf 8486457146985404858440) (lf 15235375299) (lf 15235375299)) (node (lf 15101288655) (lf 7674521149379438624776) (lf 15101288655) (lf 15101288655)) (node (lf 3244321) (lf 1044926379995103270) (lf 3244321) (lf 3244321)))) (node (node (node (lf 40133852209157) (lf 3424597) (lf 40133852209157) (lf 40133852209157)) (node (lf 11879637129) (lf 837755300114546716) (lf 11879637129) (lf 11879637129)) (node (lf 128106595147973) (lf 1035947768579670106) (lf 128106595147973) (lf 128106595147973)) (node (lf 135805189808295) (lf 675616915825278988) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 11879456909) (lf 9059893259) (lf 11879456909) (lf 11879456909)) (node (lf 4228259887) (lf 1053936878321745964) (lf 4228259887) (lf 4228259887)) (node (lf 5436465227) (lf 134700107235348) (lf 5436465227) (lf 5436465227)) (node (lf 16040943791) (lf 7453367392674450538516) (lf 16040943791) (lf 16040943791))) (node (node (lf 48929945329673) (lf 116557293224020) (lf 48929945329673) (lf 48929945329673)) (node (lf 102816351084699) (lf 1026943867054456886) (lf 102816351084699) (lf 102816351084699)) (node (lf 1531272257522401300) (lf 1103509465343000646) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3252619) (lf 7674737332057157451802) (lf 3252619) (lf 3252619))) (node (node (lf 1564831) (lf 963872580610506776) (lf 1564831) (lf 1564831)) (node (lf 117111747289283) (lf 8634112164368642523208) (lf 117111747289283) (lf 117111747289283)) (node (lf 6510223393) (lf 8560009900915381501960) (lf 6510223393) (lf 6510223393)) (node (lf 3375405) (lf 7674737344151785357360) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 548899) (lf 3424567) (lf 8560199085085080240196) (lf 548899)) (node (lf 2885984291) (lf 1053958868151468056) (lf 2885984291) (lf 2885984291)) (node (lf 47833655337027) (lf 1053954471044661324) (lf 47833655337027) (lf 47833655337027)) (node (lf 8634112179769926238370) (lf 7305703361494888349704) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 95118293082253) (lf 3309923) (lf 95118293082253) (lf 95118293082253)) (node (lf 90068884478223274941366282) (lf 8412724189696705167388) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 58829979623499) (lf 126451891175526) (lf 58829979623499) (lf 58829979623499)) (node (lf 13282196226605860044872) (lf 7305703363693911605260) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 12013756563) (lf 9060679704) (lf 12013756563) (lf 12013756563)) (node (lf 62125695672337) (lf 1026937269984591924) (lf 62125695672337) (lf 62125695672337)) (node (lf 62128917192781) (lf 134700912541728) (lf 62128917192781) (lf 62128917192781)) (node (lf 1666396739890462770) (lf 6493992586751244533782) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 837756402579759250) (lf 125351842578443) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12819325087) (lf 900822188109135930) (lf 12819325087) (lf 12819325087)) (node (lf 66526963769431) (lf 7305541231908302716936) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244303) (lf 8560181050895361425440) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483101701) (lf 3227973) (lf 2483101701) (lf 2483101701)) (node (lf 29140078338053) (lf 1035953265466703896) (lf 29140078338053) (lf 29140078338053)) (node (lf 8486430125394151096454) (lf 1026937270790029396) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9003074085041039229124) (lf 7674755336560062316552) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 385055) (lf 3441003) (lf 385055) (lf 385055)) (node (lf 26941055131661) (lf 1008900880973873196) (lf 26941055131661) (lf 26941055131661)) (node (lf 1053962173398221003) (lf 1103509461182251016) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 131407411962027) (lf 1071933684510818316) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 954848892909928580) (lf 1008900880973791243) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3959873587) (lf 125352379449396) (lf 3959873587) (lf 3959873587)) (node (lf 1008921229322190992) (lf 1103489671985922086) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8121147479) (lf 855766398478565398) (lf 8121147479) (lf 8121147479))) (node (node (lf 103914654638235) (lf 963856087935844376) (lf 103914654638235) (lf 103914654638235)) (node (lf 4765294659) (lf 1026922977138868282) (lf 4765294659) (lf 4765294659)) (node (lf 103972048137830297449857048) (lf 8559955857719852957704) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3195163) (lf 7453250308979743342630) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13221798021) (lf 3375437) (lf 13221798021) (lf 13221798021)) (node (lf 10847144907794593103878) (lf 1026906483658752028) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729796874309) (lf 1026938370838528086) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108608643239) (lf 7305577262904345001996) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1140957193) (lf 3252619) (lf 1140957193) (lf 1140957193)) (node (lf 130304007577741) (lf 8265105209906579554348) (lf 130304007577741) (lf 130304007577741)) (node (lf 112713566560397) (lf 1103464382010146836) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856897103) (lf 738671708655091732) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 86871553228934) (lf 102262098051083) (lf 86871553228934) (lf 86871553228934)) (node (lf 1531963) (lf 1008922871206674486) (lf 1531963) (lf 1531963)) (node (lf 14430134467) (lf 1103512762401538096) (lf 14430134467) (lf 14430134467)) (node (lf 16577847487) (lf 7305649328194964455450) (lf 16577847487) (lf 16577847487))) (node (node (lf 2080595991) (lf 102258474123288) (lf 2080595991) (lf 2080595991)) (node (lf 55530505150531) (lf 963880278936961096) (lf 55530505150531) (lf 55530505150531)) (node (lf 15101255839) (lf 5903651732698609958920) (lf 15101255839) (lf 15101255839)) (node (lf 3227941) (lf 7453340383171314171946) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9740205143286557491204) (lf 3359063) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15637733513) (lf 8043681221830785957916) (lf 15637733513) (lf 15637733513)) (node (lf 128106595147913) (lf 119854821408858) (lf 128106595147913) (lf 128106595147913)) (node (lf 9076843046387410583718) (lf 7305604284502109274124) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14026940553) (lf 9060122648) (lf 14026940553) (lf 14026940553)) (node (lf 7449468971) (lf 123151745204276) (lf 7449468971) (lf 7449468971)) (node (lf 7449731147) (lf 1103472078725873686) (lf 7449731147) (lf 7449731147)) (node (lf 7584211049) (lf 7674737328758622568468) (lf 7584211049) (lf 7584211049))) (node (node (lf 10330573015638421438472) (lf 117656804851798) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 846779546229620890) (lf 125351842578486) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1098995421161226388) (lf 1103509465611436106) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3514795) (lf 8560226083593100328986) (lf 3514795) (lf 3514795))) (node (node (lf 53328528777241) (lf 102262634922008) (lf 53328528777241) (lf 53328528777241)) (node (lf 125907840344261) (lf 1053952272021405768) (lf 125907840344261) (lf 125907840344261)) (node (lf 1859683) (lf 7305649318299359805448) (lf 1859683) (lf 1859683)) (node (lf 3506477) (lf 8560226095687728234544) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1335429) (lf 3440955) (lf 1044942872669519940) (lf 1335429)) (node (lf 11476967587) (lf 1026938369496236056) (lf 11476967587) (lf 11476967587)) (node (lf 98530627489893313900199942) (lf 8486466160781729382484) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731139018789) (lf 7305766411889671651336) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 112710479093893) (lf 3457381) (lf 112710479093893) (lf 112710479093893)) (node (lf 129204227498147) (lf 1026906484464451612) (lf 129204227498147) (lf 129204227498147)) (node (lf 99740291179273090748661770) (lf 1103464381204840456) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15638241481) (lf 7305766414088694906892) (lf 15638241481) (lf 15638241481))) (node (node (lf 29138736029715) (lf 954848891969896476) (lf 29138736029715) (lf 29138736029715)) (node (lf 1369155862660497424) (lf 116556286296116) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 101553901350691461298454544) (lf 1103478676735262756) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2007219) (lf 6272640665065582018582) (lf 2007219) (lf 2007219))) (node (node (lf 981886983952621714) (lf 126451354222603) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12819325103) (lf 954865383100809274) (lf 12819325103) (lf 12819325103)) (node (lf 66526426882073) (lf 5534689829625983565832) (lf 66526426882073) (lf 66526426882073)) (node (lf 3195157) (lf 765702102512386084) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630618117) (lf 3227975) (lf 4630618117) (lf 4630618117)) (node (lf 10773348923200854310916) (lf 126451354222616) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1646665) (lf 1053958868554301524) (lf 1646665) (lf 1646665)) (node (lf 9003074085041038983332) (lf 8560226073697495678984) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1187975) (lf 3162479) (lf 1187975) (lf 1187975)) (node (lf 1351106279510458404) (lf 8633913990591875072044) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 44535388921925) (lf 1103472078054785036) (lf 44535388921925) (lf 44535388921925)) (node (lf 1071986469458690218) (lf 7305586274501646270484) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 116558702747780) (lf 116557292929076) (lf 116558702747780) (lf 116558702747780)) (node (lf 102266595197074) (lf 128650914381876) (lf 102266595197074) (lf 102266595197074)) (node (lf 5839167571) (lf 1103509463195516966) (lf 5839167571) (lf 5839167571)) (node (lf 7986667575) (lf 7674737329858134196246) (lf 7986667575) (lf 7986667575))) (node (node (lf 103914654638229) (lf 1035913683047514136) (lf 103914654638229) (lf 103914654638229)) (node (lf 13356277955) (lf 1053944574903140410) (lf 13356277955) (lf 13356277955)) (node (lf 190221619183642) (lf 6051207670890045292552) (lf 190221619183642) (lf 190221619183642)) (node (lf 3375389) (lf 7305793449980110340134) (lf 3375389) (lf 3375389)))) (node (node (node (lf 188423) (lf 3490125) (lf 188423) (lf 188423)) (node (lf 15503515811) (lf 85769960456220) (lf 15503515811) (lf 15503515811)) (node (lf 57729259970569) (lf 1053959968065929302) (lf 57729259970569) (lf 57729259970569)) (node (lf 135805324288199) (lf 8559955859918876213260) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 2214731785) (lf 3449251) (lf 2214731785) (lf 2214731785)) (node (lf 8707709976289488486564) (lf 981879284820557868) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306155323533) (lf 1103473178103300116) (lf 130306155323533) (lf 130306155323533)) (node (lf 110620845065368920025317422) (lf 7453250299084138692628) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 18143619768341) (lf 1008916276754251848) (lf 18143619768341) (lf 18143619768341)) (node (lf 1414164371814629418) (lf 116556286296118) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1744981) (lf 1103490773510832196) (lf 1744981) (lf 1744981)) (node (lf 991345) (lf 8560054946807259938842) (lf 991345) (lf 991345))) (node (node (lf 10805829783) (lf 125351036878872) (lf 10805829783) (lf 10805829783)) (node (lf 55531042054213) (lf 8412724213885960978504) (lf 55531042054213) (lf 55531042054213)) (node (lf 1794255) (lf 6493947543058389352456) (lf 1794255) (lf 1794255)) (node (lf 3260711) (lf 909820589123387434) (lf 3260711) (lf 3260711)))) (node (node (node (lf 106507) (lf 3490135) (lf 106507) (lf 106507)) (node (lf 1351817) (lf 900805695434719260) (lf 1351817) (lf 1351817)) (node (lf 128107132035209) (lf 1035951067114553440) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129454243941) (lf 7231844329804901122060) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7674638256168252833928) (lf 112159246352408) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11879702699) (lf 1035930175722176564) (lf 11879702699) (lf 11879702699)) (node (lf 1712335) (lf 1103490770423824406) (lf 1712335) (lf 1712335)) (node (lf 7584210993) (lf 1044916484390453268) (lf 7584210993) (lf 7584210993))) (node (node (lf 50031738724379) (lf 1053962166686400523) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107357) (lf 126451891093558) (lf 12685107357) (lf 12685107357)) (node (lf 12618104419557713788950) (lf 1103512764549021776) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3227913) (lf 747685504979615776) (lf 3227913) (lf 3227913))) (node (node (lf 10625756950164884619280) (lf 1008916274136809496) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 125907571875973) (lf 963882477960216652) (lf 125907571875973) (lf 125907571875973)) (node (lf 6913024067) (lf 6494001586253917896712) (lf 6913024067) (lf 6913024067)) (node (lf 3244337) (lf 8560172060188781084734) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 286725) (lf 3391797) (lf 8560226103384309628990) (lf 286725)) (node (lf 10805813393) (lf 1026932871938015256) (lf 10805813393) (lf 10805813393)) (node (lf 8412670172896167502018) (lf 1008918474770874444) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369789635) (lf 8781397851398063046664) (lf 15369789635) (lf 15369789635))) (node (node (lf 24740957888517) (lf 3440987) (lf 24740957888517) (lf 24740957888517)) (node (lf 1908873) (lf 8634031075386093895708) (lf 1908873) (lf 1908873)) (node (lf 1044949476249747592) (lf 1035953266137808996) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 66527500755017) (lf 8560027917512914272268) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10134659219) (lf 123154362794008) (lf 10134659219) (lf 10134659219)) (node (lf 12819226795) (lf 1035937872303685684) (lf 12819226795) (lf 12819226795)) (node (lf 1695943) (lf 1103509462390210586) (lf 1695943) (lf 1695943)) (node (lf 7583965233) (lf 8559982887014198624278) (lf 7583965233) (lf 7583965233))) (node (node (lf 87421711769747) (lf 1026943867054456843) (lf 87421711769747) (lf 87421711769747)) (node (lf 34638576148527) (lf 7896107285733515526202) (lf 34638576148527) (lf 34638576148527)) (node (lf 14430036119) (lf 5534653800828964536328) (lf 14430036119) (lf 14430036119)) (node (lf 3195149) (lf 7305766425083811184672) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335443) (lf 3244351) (lf 1044943972181147718) (lf 1335443)) (node (lf 15235080355) (lf 119854284357656) (lf 15235080355) (lf 15235080355)) (node (lf 118210990497987) (lf 981901275053113428) (lf 118210990497987) (lf 118210990497987)) (node (lf 130307497681093) (lf 882780299661443080) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 918828891648401540) (lf 3178857) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 837765199746654370) (lf 1053928082765594652) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 129206509478091) (lf 1103478674856214536) (lf 129206509478091) (lf 129206509478091)) (node (lf 1630363545429098538) (lf 891789697939456012) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 46732801187861) (lf 85769423388683) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879686289) (lf 119854284357684) (lf 11879686289) (lf 11879686289)) (node (lf 123709085556937) (lf 1103496268921569316) (lf 123709085556937) (lf 123709085556937)) (node (lf 1859763) (lf 7305676347593705472022) (lf 1859763) (lf 1859763))) (node (node (lf 18143888187405) (lf 128650914381835) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564833) (lf 963872582892437562) (lf 1564833) (lf 1564833)) (node (lf 48933972287513) (lf 6493920521460625080328) (lf 48933972287513) (lf 48933972287513)) (node (lf 3227927) (lf 7305766427282834440228) (lf 3227927) (lf 3227927)))) (node (node (node (lf 11074084997) (lf 3408201) (lf 11074084997) (lf 11074084997)) (node (lf 11611185285) (lf 774704901304713244) (lf 11611185285) (lf 11611185285)) (node (lf 48933703852103) (lf 981902374564741206) (lf 48933703852103) (lf 48933703852103)) (node (lf 61029808365607) (lf 5903624713299868942348) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1433735) (lf 3482023) (lf 1433735) (lf 1433735)) (node (lf 97318390292621) (lf 900814491527741484) (lf 97318390292621) (lf 97318390292621)) (node (lf 1495239061920104460) (lf 1103489670241091596) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 15906726061) (lf 7305631310497920057364) (lf 15906726061) (lf 15906726061))) (node (node (lf 47832446984211) (lf 9060679732) (lf 47832446984211) (lf 47832446984211)) (node (lf 34638307680295) (lf 102262634922038) (lf 34638307680295) (lf 34638307680295)) (node (lf 5839151123) (lf 1103509463463952426) (lf 5839151123) (lf 5839151123)) (node (lf 8121032793) (lf 8560199059796312801302) (lf 8121032793) (lf 8121032793))) (node (node (lf 846764701413228684) (lf 900814488306286616) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 14161600707) (lf 918844283200045128) (lf 14161600707) (lf 14161600707)) (node (lf 14698504347) (lf 7231799291609604079624) (lf 14698504347) (lf 14698504347)) (node (lf 3522845) (lf 8560181054193896308774) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1368199) (lf 3342673) (lf 1368199) (lf 1368199)) (node (lf 11208532105) (lf 85769423601692) (lf 11208532105) (lf 11208532105)) (node (lf 99135754527527676485877828) (lf 8486529214475047567450) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 135805726941383) (lf 6493929530858903093260) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 5436219409) (lf 3416479) (lf 5436219409) (lf 5436219409)) (node (lf 1433647) (lf 1026915281094344748) (lf 1433647) (lf 1433647)) (node (lf 1062962225558880396) (lf 1103490770289606676) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 131407411994831) (lf 792714904183635988) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 48929945346057) (lf 1008922873824018516) (lf 48929945346057) (lf 48929945346057)) (node (lf 103916399583387) (lf 117655797940278) (lf 103916399583387) (lf 103916399583387)) (node (lf 1531272257522515988) (lf 1103492972668338246) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3187075) (lf 7305793443383040573466) (lf 3187075) (lf 3187075))) (node (node (lf 1302683) (lf 109955995058200) (lf 1302683) (lf 1302683)) (node (lf 97926681079912863791333380) (lf 8634103157169387765832) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843297) (lf 7231844327605877866504) (lf 1843297) (lf 1843297)) (node (lf 3244331) (lf 7305793455477668479024) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 548875) (lf 3522869) (lf 8560181070686570725444) (lf 548875)) (node (lf 1008894837821505680) (lf 1008922871206674456) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 8412670172895966150788) (lf 1035940071998275660) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504007331) (lf 765686709349597192) (lf 15504007331) (lf 15504007331))) (node (node (lf 81000834017446539126980612) (lf 3318163) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 58827831877675) (lf 963856090218020892) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829174317131) (lf 125352379547748) (lf 58829174317131) (lf 58829174317131)) (node (lf 66528037642313) (lf 7453250294686092181516) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10403111059) (lf 7516389383) (lf 10403111059) (lf 10403111059)) (node (lf 16040583343) (lf 112158239719476) (lf 16040583343) (lf 16040583343)) (node (lf 62127843434569) (lf 1103489671583268896) (lf 62127843434569) (lf 62127843434569)) (node (lf 811091) (lf 8560009908611962896406) (lf 811091) (lf 811091))) (node (node (lf 120409073885339) (lf 123153356161031) (lf 120409073885339) (lf 120409073885339)) (node (lf 1432179319744348190) (lf 8486403096093294919738) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 66526426882133) (lf 6272523563778688778248) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326221) (lf 7453376406470775062560) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1089541) (lf 3547567) (lf 1044949469739286608) (lf 1089541)) (node (lf 1351717) (lf 1053965465221333016) (lf 1351717) (lf 1351717)) (node (lf 127008023060679) (lf 1008922872280514644) (lf 127008023060679) (lf 127008023060679)) (node (lf 130307766132901) (lf 891787498916200456) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 385041) (lf 3342697) (lf 385041) (lf 385041)) (node (lf 1053944579064422562) (lf 94565516607532) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 129207314768067) (lf 1103492968507588616) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407546245291) (lf 936825694213242892) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 117108525670547) (lf 963864887317676076) (lf 117108525670547) (lf 117108525670547)) (node (lf 3691421747) (lf 123153356161076) (lf 3691421747) (lf 3691421747)) (node (lf 1008921229322191048) (lf 1103475378334548006) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2007253) (lf 7674638250666331865110) (lf 2007253) (lf 2007253))) (node (node (lf 1279039888305586188) (lf 85765396856856) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1450145) (lf 1008908578629353530) (lf 1450145) (lf 1450145)) (node (lf 66526963769369) (lf 7453151213295266594824) (lf 66526963769369) (lf 66526963769369)) (node (lf 3408153) (lf 936838888352776228) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13221601413) (lf 3195211) (lf 13221601413) (lf 13221601413)) (node (lf 1026915284114751620) (lf 774704905331245084) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166964745) (lf 1008923972329013334) (lf 48933166964745) (lf 48933166964745)) (node (lf 108203214782563847118798918) (lf 6493920523659648335884) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1695919) (lf 3473779) (lf 1695919) (lf 1695919)) (node (lf 130303739125901) (lf 8265096202707324796972) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306155323595) (lf 134699570364428) (lf 130306155323595) (lf 130306155323595)) (node (lf 1067481769849749676) (lf 6493992585651732906004) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 84023517546404981246148614) (lf 7516635147) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11437512784544503578662) (lf 109959216431158) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14295916739) (lf 1103496269726875696) (lf 14295916739) (lf 14295916739)) (node (lf 1941693) (lf 1044917583902081046) (lf 1941693) (lf 1941693))) (node (node (lf 2214846491) (lf 1026915279751708696) (lf 2214846491) (lf 2214846491)) (node (lf 8338874188302428700867) (lf 954873079682203720) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1843419) (lf 675614716802023432) (lf 1843419) (lf 1843419)) (node (lf 3277089) (lf 7305703380186586021930) (lf 3277089) (lf 3277089)))) (node (node (node (lf 9739988966106397196292) (lf 3473749) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15637815463) (lf 837755300651417628) (lf 15637815463) (lf 15637815463)) (node (lf 110514274869385) (lf 1035947769116541018) (lf 110514274869385) (lf 110514274869385)) (node (lf 9076870068535266394310) (lf 8559964867118130970636) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14026940557) (lf 112159246352395) (lf 14026940557) (lf 14026940557)) (node (lf 7449485359) (lf 1053936878858616876) (lf 7449485359) (lf 7449485359)) (node (lf 5436465223) (lf 1103509461987557396) (lf 5436465223) (lf 5436465223)) (node (lf 16040911055) (lf 7674728321559367811092) (lf 16040911055) (lf 16040911055))) (node (node (lf 48930482233353) (lf 116556286296075) (lf 48930482233353) (lf 48930482233353)) (node (lf 855787295844221098) (lf 123152819290166) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 117112149942421) (lf 1103512763877933126) (lf 117112149942421) (lf 117112149942421)) (node (lf 3260675) (lf 891797394520850458) (lf 3260675) (lf 3260675))) (node (node (lf 1318945) (lf 1008908577555300376) (lf 1318945) (lf 1318945)) (node (lf 125907840311491) (lf 1035937872975020104) (lf 125907840311491) (lf 125907840311491)) (node (lf 1585320401054597152) (lf 6272631650169745866760) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3391789) (lf 891809489148756016) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506487) (lf 8781560013969997512772) (lf 77978150488493595035746308)) (node (lf 2886000675) (lf 116555749425176) (lf 2886000675) (lf 2886000675)) (node (lf 47834058006599) (lf 112158240014412) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876069) (lf 7453277314084833198088) (lf 1876069) (lf 1876069))) (node (node (lf 112710479126669) (lf 3375461) (lf 112710479126669) (lf 112710479126669)) (node (lf 90068884532267569981440010) (lf 1008892085954936860) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 50033081278531) (lf 128650914431082) (lf 50033081278531) (lf 50033081278531)) (node (lf 128108608659657) (lf 7674638245168773726220) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 14161240211) (lf 8053260299) (lf 14161240211) (lf 14161240211)) (node (lf 1369121227842879504) (lf 1035944469373550644) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 62128917192777) (lf 1103509462792863776) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023669) (lf 7305649325995941199894) (lf 2023669) (lf 2023669))) (node (node (lf 981871590655615122) (lf 125353386246244) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1564859) (lf 918836586081779770) (lf 1564859) (lf 1564859)) (node (lf 53332287348761) (lf 7674476113383164837896) (lf 53332287348761) (lf 53332287348761)) (node (lf 3260687) (lf 936836689329520672) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4630585349) (lf 3342661) (lf 4630585349) (lf 4630585349)) (node (lf 55528894341157) (lf 125351842578456) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486466154191170060422) (lf 1026937271326900308) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003074085041039229092) (lf 909801897425715208) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 647199) (lf 3457387) (lf 647199) (lf 647199)) (node (lf 24741897609229) (lf 94565516623916) (lf 24741897609229) (lf 24741897609229)) (node (lf 1053962173263995074) (lf 1103512759717183496) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 131407411765419) (lf 5682272796012252938260) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 116558702747794) (lf 1053936879865249836) (lf 116558702747794) (lf 116558702747794)) (node (lf 3691405347) (lf 126451354222644) (lf 3691405347) (lf 3691405347)) (node (lf 1008921229322158224) (lf 1103490771497566246) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8121147447) (lf 7305793441184017317910) (lf 8121147447) (lf 8121147447))) (node (node (lf 86322065875085) (lf 981870486713761816) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033730115) (lf 1026922977675739194) (lf 5033730115) (lf 5033730115)) (node (lf 1794139) (lf 8781316786604770230280) (lf 1794139) (lf 1794139)) (node (lf 3244315) (lf 765703202024013862) (lf 3244315) (lf 3244315)))) (node (node (node (lf 7231862348606289805445) (lf 3391821) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10847144912193109417990) (lf 1035913683047710748) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535120437257) (lf 8634112172065223917654) (lf 44535120437257) (lf 44535120437257)) (node (lf 135805726957799) (lf 7453151215494289850380) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 2214731789) (lf 3375481) (lf 2214731789) (lf 2214731789)) (node (lf 103915460010125) (lf 963864885774172204) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886871693) (lf 1103466581033435156) (lf 130305886871693) (lf 130305886871693)) (node (lf 61030076833839) (lf 747678907909849108) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 963857191810515078) (lf 102263642062906) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 34638576115739) (lf 1026937269984591926) (lf 34638576115739) (lf 34638576115739)) (node (lf 14430134419) (lf 1103496270666399806) (lf 14430134419) (lf 14430134419)) (node (lf 2023615) (lf 7305658335394219212826) (lf 2023615) (lf 2023615))) (node (node (lf 4228112411) (lf 109955995041816) (lf 4228112411) (lf 4228112411)) (node (lf 55531042021443) (lf 963880279473832008) (lf 55531042021443) (lf 55531042021443)) (node (lf 1843407) (lf 6051225685288554807304) (lf 1843407) (lf 1843407)) (node (lf 3162407) (lf 882798991359115306) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9740205143287027277830) (lf 3408215) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1450149) (lf 8486403079600620503068) (lf 1450149) (lf 1450149)) (node (lf 128107132035269) (lf 8486529217773582450784) (lf 128107132035269) (lf 128107132035269)) (node (lf 9076870068535266164902) (lf 7453178237092054122508) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11879587985) (lf 9060139032) (lf 11879587985) (lf 11879587985)) (node (lf 4228243495) (lf 126450682740788) (lf 4228243495) (lf 4228243495)) (node (lf 7449731143) (lf 1103473178237517846) (lf 7449731143) (lf 7449731143)) (node (lf 62129856913489) (lf 891794095985967124) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1269787) (lf 117655797940235) (lf 1269787) (lf 1269787)) (node (lf 855786745484361882) (lf 125352379449398) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 134154714382484) (lf 1103512764146368586) (lf 134154714382484) (lf 134154714382484)) (node (lf 3383707) (lf 1044919782925336602) (lf 3383707) (lf 3383707))) (node (node (lf 10625473221738958618640) (lf 918844280247222296) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 112713432342661) (lf 109959216758856) (lf 112713432342661) (lf 112713432342661)) (node (lf 6913040483) (lf 7453223270889304653832) (lf 6913040483) (lf 6913040483)) (node (lf 3522861) (lf 1044931877553242160) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1597573) (lf 3473723) (lf 8781695121958818873412) (lf 1597573)) (node (lf 12013838499) (lf 1035945568885194776) (lf 12013838499) (lf 12013838499)) (node (lf 98531217785703672605851654) (lf 963886876006727764) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1603338648727339076) (lf 855758701897170952) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 112711552835717) (lf 3506533) (lf 112711552835717) (lf 112711552835717)) (node (lf 129205167038635) (lf 1026906485001322524) (lf 129205167038635) (lf 129205167038635)) (node (lf 99740291233317385855918090) (lf 1103469878763061256) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 128108541542600) (lf 7305793435686459179020) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 29139004497941) (lf 954848888546885643) (lf 29139004497941) (lf 29139004497941)) (node (lf 1369155862660481040) (lf 1008923970718318644) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 101553901350691461164236816) (lf 1103486373316771876) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2023651) (lf 7305658333195195957270) (lf 2023651) (lf 2023651))) (node (node (lf 1286173) (lf 126452897874022) (lf 1286173) (lf 1286173)) (node (lf 12819325087) (lf 954865383637680186) (lf 12819325087) (lf 12819325087)) (node (lf 53332287332425) (lf 5682263782215928414216) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227925) (lf 8560054952304818077732) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4630683653) (lf 3260743) (lf 4630683653) (lf 4630683653)) (node (lf 10773348927598900822020) (lf 126451891093528) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 44535120453701) (lf 1053958869091172436) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892455) (lf 1044909887320686600) (lf 1892455) (lf 1892455))) (node (node (lf 1302673) (lf 3244399) (lf 1302673) (lf 1302673)) (node (lf 1351106279510458380) (lf 837764096207568940) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 44535388921869) (lf 1103473177566429196) (lf 44535388921869) (lf 44535388921869)) (node (lf 1062978719843958954) (lf 675621313871790100) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1237015) (lf 7516618759) (lf 1237015) (lf 1237015)) (node (lf 169328347856932) (lf 8053981236) (lf 169328347856932) (lf 169328347856932)) (node (lf 6107603027) (lf 1103512761730449446) (lf 6107603027) (lf 6107603027)) (node (lf 2023655) (lf 891795195497594902) (lf 2023655) (lf 2023655))) (node (node (lf 103914654638221) (lf 1053928081825431576) (lf 103914654638221) (lf 103914654638221)) (node (lf 13624713411) (lf 1053944575440011322) (lf 13624713411) (lf 13624713411)) (node (lf 190221619118106) (lf 6124994647185017716744) (lf 190221619118106) (lf 190221619118106)) (node (lf 3391773) (lf 882796792335859750) (lf 3391773) (lf 3391773)))) (node (node (node (lf 319495) (lf 3539277) (lf 319495) (lf 319495)) (node (lf 15503581351) (lf 900805692213346332) (lf 15503581351) (lf 15503581351)) (node (lf 57730333810761) (lf 1053959968602800214) (lf 57730333810761) (lf 57730333810761)) (node (lf 128108608413863) (lf 8781316788803793485836) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 3288473609) (lf 3473785) (lf 3288473609) (lf 3288473609)) (node (lf 8707655931444491223180) (lf 8634085127377715462188) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886822541) (lf 1103475377126588436) (lf 130305886822541) (lf 130305886822541)) (node (lf 13503521126143666798638) (lf 765693306419363860) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 13745439023113) (lf 109960223457352) (lf 13745439023113) (lf 13745439023113)) (node (lf 1414164371814629402) (lf 1008923970718318646) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 48933972369477) (lf 1103496271069052996) (lf 48933972369477) (lf 48933972369477)) (node (lf 991329) (lf 7305703371390492999706) (lf 991329) (lf 991329))) (node (node (lf 12819112095) (lf 126450682724376) (lf 12819112095) (lf 12819112095)) (node (lf 55531042086981) (lf 8486511190180933402696) (lf 55531042086981) (lf 55531042086981)) (node (lf 1794207) (lf 7010456377123196321800) (lf 1794207) (lf 1794207)) (node (lf 3309863) (lf 8560199070791429079082) (lf 3309863) (lf 3309863)))) (node (node (node (lf 221195) (lf 3227993) (lf 221195) (lf 221195)) (node (lf 1908901) (lf 918820093407363100) (lf 1908901) (lf 1908901)) (node (lf 1044949476249747652) (lf 1035951067651424352) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 66527500755045) (lf 7305631306099873546252) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1204243) (lf 116557292929048) (lf 1204243) (lf 1204243)) (node (lf 11879702695) (lf 102262098051124) (lf 11879702695) (lf 11879702695)) (node (lf 16040730831) (lf 1103496267982045206) (lf 16040730831) (lf 16040730831)) (node (lf 62129856716849) (lf 6272586621870053474326) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 50031738740763) (lf 119855828041818) (lf 50031738740763) (lf 50031738740763)) (node (lf 1548461) (lf 128650377510966) (lf 1548461) (lf 1548461)) (node (lf 103367511405016791359471638) (lf 134705744511064) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3260681) (lf 7305676353091263610912) (lf 3260681) (lf 3260681))) (node (node (lf 10625756950164750401552) (lf 1026930672914726936) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 125908377247941) (lf 963882478497087564) (lf 125908377247941) (lf 125908377247941)) (node (lf 7181459523) (lf 7231871349203642138632) (lf 7181459523) (lf 7181459523)) (node (lf 3260721) (lf 7674737351848366751806) (lf 3260721) (lf 3260721)))))))
set_option maxRecDepth 524288 in
private def p43933 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xac207514f885e1622875d14f052d41860249060817702ec37f90ea84ab017c12a47978f2e02ea8bec01722fa022a8d7c0fb235b13ec06851ab81f646a627e80d0a34f005c8bed17d0f1144c6898808ea34b0c8c06847a191821e828d1c6ff0a3546860409142a33f20e43bc519d8c9e232c4524a5994b207f28cdc3b922ed446688c80baa3330bc4878519781f6465241dc83b109f2394427519585fa03423c8c05b01761e44471877900e6001c87a511b81ee083a41ec0bb223605323cac0bb0f221e5447188d50ef220f403880090839463605d87910f2a238c46a8779107a463420e519380ce0bfc068407780ee46468a481fca31f016c8c6c00900e544061a59100a3170d2c8a1517fa2fe12e28c4c031011d1f9e8a387e6a30f037c2799172a30713b402d83b92305461602d91838896107a3bec77d11aa46063fe831ca2ff0094068479b8f3602ea8bec8d50ed545ee05d879111c61de4039517980b6058c0a651778d4612828bad14710c545ce228876d80b61db28b8c791017543ae875831ca1eb43d412a48cb91ce232c38a516980b645a28b7d1470ff945b60b180dd22d7016c03b5169806a01ba8b3c16301ba0bac880512780b600dc22e8070a203016c893888f0fbe094c00880072201449e02d87810f56449a88cd11904ad20a64608828a20f005c05d91070ed11fae44787ea906b235441a5165820e4542421c82d1085458e44787baa2c3437c8ab5131a26202ea3c9c793017541ae05d851d20d61e428afd14903ed45768a38788a27304140a5429386b20a4a58cc5430b792a1e04082929037239c40d4a598f4e1f3250ac7eb111e1e32168c0ed05a244e24f0ca1513c22c640908a58942b285408f8125150d285650a8127137d2216473888491b7237446d47998f3202ea435c8e710d5456e1988340a11b0cc41af47e38fc6423418b515984160ec28abc331067d439e07590e6a2ab13fc06847d781d21f5a8a9c17d2281454603281e902a945061989140a29f02ec88387e4a29b238c3f1514b91aa1f6a8a4c7cd228f23543be513d80be44f28a2c16303ed450e02e80bb2236054a8a0c33f21b60d7a40cc8e9103144fe3f2911f0631420e0229082a27b00cc037478791ca1e1a876d0ed063143e638a90f9112d44ee0779139809a028a89bc8e50fc9446688c87daa253017c8945135839e068c899c0bb011a44c63c888e30f09445606c82b906311f5e02180a28ee7010c02281c88ecf1f5c3ef87670ee61de44209114a25f1e5405d476d81761e443ca87670eda1de441e9115a22a01ca896c8d5107944ae3ef888f108144a610b8254a24f01bc002814aa24b022c891c31722431e1c88fc8e50ff5447627c80d0a22f445c05d47a791aa1e9a88dc7a7223323543ca51178f2e42040a548018ee6200288ac009083d439e0dd90e68f47238c3d1511380ba00d406e8163222301bc874c0bb21d21de23dcc8c10f71443e235840aa21b423c18b50fda1fa1f5a885c1d50295442647187d68f6b23943da483991c620e2883c8e50f25441634e847ea207041c0aa47a98f5223043ee5101829601bc87fc7a321fb238c3bc50fb8f961e76472879ca1f323a446450f78ee61f7a459c8e7116543d63ef80bb0ee61e62879c307055543c610b8252a1df043c0ce50ed817643ae3fc90e991c61e42873c04b0145439639783f30ae1436e86d8818a1c70894113872aa1730e0485c50e182fa06a286fc8d9100f239c40350dd844200b2408c8e91021436e4748804a1b314fc2b350d7828a0d42466c8cd0e2943563e0886d91ba21b2441c88311d21ef2869c1170f63045439547758eea1ec23bbc777110616ea868c5bd06be433e44588931041433643490cb91d2220a864c20b0be5431e2de8715110e237446650c590d221d64748874a1870dc41b98339055143061a090bf8f82202646e8808a17b009c0148614a17708ac18482a8a173081c04b81c6a16f1cf42cb81450af942d638c9056a1670c1c15350b1860a0aa2857c6c907fe138229cc6c509561382297c52f018614e2856c72d0ae142ae2c690a98a7a1592853c01b00521022852c3070551428e10e82c9054d42861cb8370a13f161c2c18118a13b042c0995067878a419a84dc501078a12e284cc107026530266049097a12e19f43448c10a12f305c33f8c0e9813303460586831811425684a8e3b089238ba84ad0871c7a11347165093800e0004175825521230c64847c7d7211b238c3fc482591c62092845c37f0ea1422606180cd041d421e22f84471c61421603484350e8610ca841c06301e201ea840c8c10f5141fe21a907d8ca619743954221843e0884395507b80d2140421950798a0612e283bc50b01a141d627e907383c21792838c741189d41be2f8906d89fa14da835c8e310c141a639f869ea0cf1404258505f877e417a832c4fb00d211ac1de8434a0c7018c27d84730869418603180f508f201ea82fc4cd09f212c282ec4fb08e610ca82dc3830ea1416638d905787021d4282ac6af20a70c24155505184460a9a827c4950d5122664738898a09b1c6c825c6cd0ea1412624a85c0a08f19ac81d5045821a045c0e250438a4a14b40685041822e065a81fd03f185e163c626503f8b2a168460f503d8a9e1544016503b84460c1413050398a8616ea81bc5130a2e301a81ac41b08cd) (q (ReplayFast.packedGroup 6 0x35406f8e96a4d30ee42289267883e49968cf8072a4c7141c0ed858324a2171410485e4a4c3078407c91a8a4bf00dc06f845d00e5497630586ba87170bb43cc882b0715496e01b8445083e49668cf80709fcf3fac7f7845b1fcd3fae222844f1fd5495e02180a4a4ab175c2e780d10042065a929c6cd09cd49462e29040a49f1d043ad5215811648540fc518783c605528a0c1d322bd15060ec834b029504b68c382f1042e016c0408033227a04043bc877b0eca44248a6879d233244a414b873b06920d2c2fe914106be04b440e8541116d493608481db03620652925c3bd0b0e48128e3c6c3238d49261598215227d491e3bc8072a48b00d403951d18c264742921c6610cce1caa920c3c9078e1caa875c08105e60d64875523fa1fa095289cc34b22721ea412952258696489291ec4fb086948ee2a58570a3c70b548f15239916e221c2dd5237842645a487e8252a46b472415e52338a0e10ea918c46d086948be1d58750a45b014484c522b83d60552914c6c50d7d489e3028634a44b04040a587ab21ee46628d9c0652365488e2fb8622a44300c4037521f8b6e061290ec39501a1486e18081ed235548360f6920ca433152c8725217820e055a90ac7870f95484e01881a322bd484612a8015083d483e17586430df21b721ddc3bb106148361879076a4171e7c3c452098dfe1b7a903d14903f148162838432a2f30adc8bc520386620d72900c4c3011947fe27d8432a23303ac88c51fd8c661d428fdc02b081547e6232916aa3ef11848b5509185d6190c37c909104a91e86013824e8edf1e843b751f58d7e1814309824ea3e70ef421d51f18af247be31f843aa3db088412751eba28e01ca8f4c509077a10d28c3c0df05d20acc8c351e78ee220128f2c4fb0875478e26e80a6a3c30c3c16fc50901a10b6e16f874f05b5477e08690e4a27f0ba489f8294a3bb0ef4236840ca3b70fd436490b50c694766318840ca37f21f444a51b5a28e01ba8d7c1cf034200cc8af519b81de136c0535189877a10328c3c215006a0a543f3806ea30b1b1c1705179807608540458a1505291f8e04082b3042a1f8a8bbc7e700e506fe0df8750a2e30f0c1e0872aa2cf2044402513585d644c606c803b0572421a895c607005944960b1910aa23347142995113809606ec8da50f5a256107a84ac05f237d01de02d80768fc70ba43f1508780fa449283fc07d226123ae02f90f491d3017c88c48e781ae44d2472c06920fd238e04191868ecf01843b348dd83a2444a1c8c05f07210a4e040829291ab0bb418e48d3810645da468c0832335233e33d9094919b01a48d748c983a245e2463c1d122cd23162779184918701f48c448bd88c2421a039c05b00e501be02d806e80eb016c03a407180b601c20c0c07f0301094e02f8252811f01f4047409180fa024214ac0810529060e03f8182830b01fc0c2442180c2108220fc061083d022e03e808a893b020c24e441d80c21072212c0610849108e030842284b3017c12c425780be095a0a9c05d02a5053602e814c829f01740a7415180ba05420a5c05d0295126e041849a893f020c24f408d80fa023214bc081052d128604184a0916f2374466487991ba21e2424c8dd1091205646e88149137237444d485791ce215a3f7c8e70fdd1efe47387be8ed723543b548ab91aa22aa43fc8d510fd1f5646a87d48f3f23543cf489391c645c23b2c8e30ec9213647188bc905f238c4264823905e208a407c82f101d1fde41787f68f8f20bc3e3489191262242445c893111521f6449887c90e3224c438485d912621723e2c8930f890eee46383ba9163231c45b485b918e216a425c8c710952276463889c8ee323a43b848af91d222c2451c8e9114520b641688c4911f20b44574867905a219a41bc82d106d180644786009183223c46148ad911e22b23b1c8c10ec5220646088808f9f23043e7476991ca1da2419c8e510651f4e47287d28ec723ac3b1471591a61c5244ac8d10e2920c646787148ee3232438a4601912a18021ddc8310775005e3b880168edf1dbc00b476b8ed6005a3b4c769002d1d963b28016a2bf037402d915ea333017c8cc510b820a017488551d780a204ca84ec05121394176034905ca0df03e483746378e5a18da823c067208d098603382608ae71cbc2b9443580d210d20aac06502a9056e032815a80f7018c03d415980ca05620abc06502ad18d639686348c7b1cb431e46398e5a18e231dc72d0c7515de39785768ae31cbc2b845758e5e15d221bc069086d10e60348438886701a4219507b878a41ea81dc06720751f8e3f18294a3ab05bc0fc43cf8c0e0f3a8afd15f00dd474e0ee910380ca440a03bc5e908c201da8e8c6110059473e26d8532a39b1b143a851cb8dda0c428e4c80b0fe7231c3f9513d81be44f28e3c6050d7d471626e8750a3871d44364824ea36b03ac05280a3236a1b341bf82dca3831b243a851b581d6029405186cd05ae1d428b1c0652369447e17680e3062d1f6e3ed88d5104e0e3a3f2d11f0fc944e60eb805f069644e283ac5f120e943c63b081fc887701a421d482b911e20aa3efd1630fbd0e4617b81d706b243c41c887db11aa209a429c82d10a51ece47187b2a37f43c4147910ca37b01f406c82b90076022a8ddc029081d46e60f391aaa36f019c8dac1dd02a946ce0ee80d0a363) (ReplayFast.packedGroup 6 0x64316840ca7c71b2c84553e18d961d4292dc3b524b545be034806700c6111c2308e00a00b479c19f4971a5664b224aed16f0631256e03480651e92408c1a5864d200a1d6481848fb91f625744b885ad12b525762cb859b12b923ee48388fb0b26240a9efc06900ca152c2c453dd8042006409c53db84b21ea40a953d9818a02f41c0820ea7af006401186c90d9a093a965c38325954f560c781c492370e5c47ac3790761224648d88f48bdf203444885eea7a704948ad880d10e24ce29e8d32f22b54f3e1a588f6a79b243447d841b12054f2e03480672793180c33a53c7819202f429b50c58a7a4f1c86290b6a78f049496353c58efe20fc225841d001201c29e1c6b70d7219ba9e0c2eb11d51d9e3b38254a77f1c94394822ca77b045408581c4a7770dec1b853b9876a110420e53b784264ed617c8254a767107c05c8254a3d747ac43153b1808603a403d53af803e009401593ada07a15d250ac50908691fae26a87bb877e12c2149c5c5033906061ac82b505260604002801114290a4e3dd87b90fd61e2c149800701154eae15882b5055238329d4c37d0ea128561748a14a74f07540828152a74b03ac0d980a2a7470f3439553a18b8e419a9cfc2f104b14e76029848708154e6e0ec8152a7331014028863aa72f0e0c9cac1c7039604240ce53938a0a1acc1e684b2a723413c9c7c8b111112c56457880494ab1cd439b875f0eba2952541c095038d29565b789dd8ba62d9249ec805101e1dc447086190e91247648e893d13760494541493d823e049c508491d93ba29540908b1491eb23c447f812711e9246e49e891b024a247249ec121023e24f29c6c06501a14e2e19a817d218d220e44181aaa7130de43a851e5890a479424453878ae615dc2a7840aa70b0f749c1c5f90c3d4e06385870d26654dfe1ed868d0c3d45663a79158a6fb077c973537b8e9e4de60e381c50096029a95fc605238e4afc35d53778956139a9b1c60326c54dd6262937390ba227a95ac6370c6a015495a44118bf2104435253718da617ec352536f87061b3405082e0a6db0fac1fe802ca377006c8dd536b809e02aa9b4c5f90c424ace95988a0a47f48fc039536782424ce29b2c60b0dca1b029b1c6970c694d861c2875aa6bf046c2b35213839e484a9aec5270be54d6e44a935990e215929abc87111294d560f781a8a6a71b443ad5351913a202a9a7c32f023e0d029a6c32f0681453e3a1914ea69713d49a4c6e111821e629a3c38507614d162fc8620a687125435253418bf20a3c353533f892a16ea99ec5a321b14cee75b8e4303463ae286bc73d21ad4ce629e85910acd3f5639e81450b2204842be90c50acd3ed614784951faa3ca41a58fb4a66f17e41479335892a1aaa999c56726630d04997c80f10e54cb62a685c8a657150c82446518ca21caa994c28f06c21a9c458881ea4d3227430f4f5d851e05f47ae460189e649a200bc601002d4c9e7a981a71cf146d68da87cc918700c4038915d11854c9639b833506824c8e8b38350a6430694740531f809e029a114c22904561caa98ec72b04560dd298dc08105d21e6241dd2b907060292250c4f30772109441d84a0a63303ec29a476580be084c3b25231877a48c298bc4f50772193421253158c9a108a989c10510794c4602580ed058e029a987c1e506d6065296fc0f725bd4c362698750a61703dc984c1e101a14c1e2848438a60b08741535303808e01ea980c68d0d122fba92cc6830d0e19fc5f4517d8bf2188a719d03b0511381e25f84bd1ca536de92c841c9b37017404186a31b3638cc7038db701b200e415a83b9042e04048be52ff9cb6059c72152fd8d821b1425852fb82be05b479852f981f203ac72c52f789de112c9328422a5eb1a8c9244a15856a2852979c051027128560458a15150d4bc63358260a5df0bc43519178a5db1a8c24e52eb83aa04140c052e9a2ba022a36fc6a30dbd4b9e18380d0a5cb1b1435e52e38202041472252e1822a067296fc1df01a120f602e883c8fcf1f9c54352dd856a4b6e10b8a86a5b3085415b8a86a5af0ca41bf86cd01320b823f2c2e9062e1f94543429585d208541598294a5ab13dc320841ea5a71bfc18e41e383c6043c0ab52d18a0e10e295dc50125754b3e1b590b2a59b0b5407680a6a59702840e552c98bee1882963c53d0b16159a09ec109032904de09e801b026d4b163928634a587153487252c18a9a15c295fc30921454af60778534a5770f1421a44118c3e226c45a4407880e007c20852b981de029a95bc04f09aa4ad61df8408a567203c19f52b191124abe42d84c8a55b15342b952ab90d6226430f870f0ac94aa62a68574a54f152c2ba52a587f215da951c8b10d554a862a58572a53f0ffc31d529da1b6456a94dc6050d754a66304802ca52f01fc04192770a7e221c4368566a52b04c42ba512b8c1244aa949c37b0ea10826104820301a14a4609381aca51f07bc0d549a18fee0b024cec9a113394a3614f86bca517181431b5289853e0dba943c85b11114a161988360a507020c03e927ea503020c0409278a4ff1454263527d83de0ec293dc75706e126863ae89a0a4f317e435552778a7e170293ac05f108244b487b912f001a0952939c08309ea224a938c0eb01a142e685c80d0a4df1d3c270526d809e0292935c4b509720efc2744e9781c2))) (q (ReplayFast.packedGroup 6 0x22644038285047e3fba79bc92f08ca116c6d785f1087a01a479b8f95201e35b47c587511f7a0e848014fbd80ca01a47a081d102c603740338f971f8d3e2e06480bd1f153cde497845b1b5e17c433b843d00d2500c7c48f37050a3f9a79bc06900ca3cdc0e8816301ba35740338fbd017a032429988c706963fec1d081fd0ea21f3426e914724423a7aa04c0311de9500e05e843d019214cca0488e6a7571b9492e4e2380420064a014e1980d2368c1428fed08c23fba6f3c1d9220124be6d788e7087a01a40318de7119e24bc7178dab1c5a38c42298e2100c601a413f8df500ca37246568e2d00b2009400c85f3037a4f743a8862d050a102c9e68e1509764c3426f86cd01ce0bac7158d9509da00ec6cbc2b9028641fa497c06900c6233c21e806700ca016401280191b2e32cc6e78e051c7638fc21f8e2704fe37ec10985f3037a4f743a8862d050a102c9e68e1b0976137c36680e705d6366401d82b91c46050e4798143125d365e0348063119e10f403284470882373471e8e250af6018c65880c7004a006401185f327ba06f43a8862d050a102c9e68e1909be1b34362892f2756365a0dec021003206f40994de7887a032405e8de70a6550166f093d786f60652939c7d30ff5485605e80c90a6537fe71884411c51379e6d788e70be210f4034806700ca018c02c8021003212eca0593d7281a379c7178dcf1c0a37ac6fd8e2703a201042218e3f050a386c0718dff0ea2448c6cc81c10265448e17582130572388e83f808f08321e24709d14b04a937fe03380631c0a0bac0348e2f0976031c02c8023099e1b3436284dd1c6e0aa46cc84f32809379e33b88e71b5e502ca0693d7097617c4063806900ce019403180231bce37247008de91bea38840b2804108b238c41428e1505d6038c6ff87510d9a1b1426e82a91b2a4f948914dff80c601a471882851c2a038c0328dc903a237cc0cf81c106fa36549f992149be7008400c81329bcf17c421e806500c611042268dc71bce37cc714857b03a20a1470980e31bfe1d4484580bd00c6006471182b924e6364a711c5d3125d37fe03180671bfe0bac6f984bb018e016401184cf0d9a1b1426e8e230552364c27993e5007641faa06c06900c632cc6568441195550169f2907ea7af01a4031827f27ae32d4659844d19594f5e9eb9404a817239c21e940989b245bca02c02100321d44a01c3810265448e01d9123011d4fee0b281d103f94fce063806300460ac415393e51b1a0acc6c753e5856a0ae46f753cf8dca1d6a9e6d3df0d3d473e15b8e08a2df009400c872f0e5a10327c5c4d90a653bd615a907e899f032405e84cf0a653bae0128019081a1b242044db19f12112c7c54daf8cee262e4c589909b5701a40338fc522de3f0a6d3cfad08c23eaa6d1cda308c2118c8134da3a0461194812498b8eba262a473c8e700d2018c6d68da31dea118477b4da380c601a44738dad00ca3af421e80c9017a36942f88ef702ce116c7758da71206163447f92ad1b56473c0348ec31b463b1a6d3c06300d236b40328ebd1dee059c2f88ec7004a006495085cb081236ac26d8ec31b47070c6d18e549b4b10f49e348e791ce11442278efd11ce10f46d293c7089e112c77d4da5887a239c222844f0896369477d806900ce01942f88ef11dae3afc7648163279a369c2b987210e4a19e43ac93cf1dd136ae06480c5017a00840ce819706fa473c0e54da7804a006434c840c9b4b4a842e58efb27f6019401280190be23bc475f8ec927ca10240b184db27e6396c0e18ec51b47068c47848e78cee369c0319405088e11342208db11b6a36ac6d288e7120e16c44c848e780c6326c21e8059004a00642e592a12806417c8ec93e5081236846d78da30976136c9f9808309e636144738d9ea80b018c6d94da780c610f46d388fb1b65369e03180651b3a500c6d094051b65369603180671b4a0bac1428da6a80f1d243b888d6a80b05942bd8902a80717c46d984471b6119de2f386769b17110c71246778cee10f406480bd0a6e362aa00c6030c6d239e01d88e6a7ff1c9438f85889b17145c0318d8b1c7508fe10982eb006a03740b188c700de0d243bc877b068244243e9823f27d209527cbc2f7220119dea00844f0cee4ffc28b843d019202f403385371f9209fc7d7803504260a147f980df05d63e5c03792370ef2256c88482549f2f019c7e482eb00ca3d2406280bd02c63e5c107819f037644c475754019b16145c21e9400a7bf1d0c9ef5401819202f40348537204519de28b843d00d219dca008465278e408a9ecd3d90ea150066c58069204d19de22784510a2e10f49e3902e8ce719dc38f8672a7ff145c21e80c9017a01a49ff85371de94ffe28b843d089e4f1c77d53fd8d9a422a9fdc02500321cbc396840d19c9362e2d5859f0b2625b46c58974a3b3009400c91d8a4e70704051520b85f249ca7a8c1a7241539d673a8f51034a39fa73ac1a7034239d29fcc1631d7d4fde03480651e16057c76353e789561aea28bc51727cd4fd610993c0a627075498953f3818a00840cb93a90339362e3a093de9b1336246c581a51ba936260d381a11b114fc611b8624a7df18b420553e78ebe26a2905c08d241604aa4a5d3e71295499e00a800724cd4f561be93d4a7db0f9c9f5c8330ef54fa62fb861ea7cf145c4a653e5804a) (q (ReplayFast.packedGroup 6 0x115c23183650342069c0b480dd006601a402c81b91d520a1474a8933227a231c88087790ef60d341a48e9d0f464c3c4648e8d010204b43b488930a8a12642ff83ba837306e41668091126e02f400c80a501461b3403484d51c321d4249bc0bd0032029405186cd087a3ef4270493380d2008417582f705e23f949878fce86cb06840cf816901ba01a405e806700ca016400c8e751eae3c0c7b38f71014a074426a8f6b050a020c2768f5f05af44f417590e883730b342f982cd037202440a1816900d20b5c8d78f6c85af02440a1816906c906e6048814302d201a40dc82d71d4a0d9628b890685af050c0d381b905ae0744048816901ba00cc062806900ce008449985171f860e040ca836706ca3f6c7ff82f1220124ce0e8892181ba464216bc14300d2019479e8e690a2e0b5a0dcc0c5017a008400c81b927ae028a16bc0c700d2019401181a712420df41c182a712663c9c15a82b71e5a09dc78b42cd887a032405e806900ca0b340e881cf1e060b5c80985cf0a6d0b5e16681d100ca01a467e8091028605a408d843d0ea20b5ca0181cb11e10b3621e80c9017a14dc048814302d2037401991b50bce02440a1816901ba0314034806700ca00840fc819f034e0b347448e751cd2065416b836506ce3a749128e8c85af01a40a18091059a069c21e82d71f163a7c22d8ea685af01a46648750859b067c034843d017a006405284db09a20b3416b8d5d28150b5e034845b1ad610f4a0542cd817a067c00c80a3034205a406e8033018a01a4033806500b2008416682d706f606547b58f551eb63d9c7ab8f03076e45a408087690ef502460348063028624dc0488e2e9b2b069c6ca47698102085c3b44d9581ae0232048c06300d210f470e855d0b3e158c71080911b2a018c03480651b92058406280211dea240c4838de10b96065a6caceeb00c601a465681b5875a1d42048c43d1c3a1574012801900d2018c2b18e21081212ec775859f00ca37240b081010236031c011819f1c56365401c8de9036a37840e481d506fa0e0c0a682a70f4a382c3c3808d01220364a044de980c601a46ca811b1bd2072c06b9404836b018c0348cad036a1d42715c43d004a0064204806700d2018c70080651b924adc26d80a11c5638b404188bd09da0a1470a82eb01ce20f40e881d51bd24e946f04ef580c601a40328dc902c237a40d088f09c3b018c03480651b92058408d88ff2542240a4b3c9670b5625b249bc14300c601a421e940f1ea238b471788bd08a638842f983ad126d366e01c81a5025524de033806900c638040328dc9195a046c06380c5017a00640118751050a3bac3168e150ae64e1c175904d0d8a4c3426f8ef5055238ac6ca81d903aa382c70e8de1056a1d6492a8937033e366a77ac06300d238b4656811b018e016400c80230ea20a14775862d1c2a15cc9c380e7209a12ec362930d09be0aa47158d951c1613b401c8ef4a80b018c03480651b92074408080671c0250140fc87cd0f4e15041d08e1ca80b01a403181a71b2a031405e806900c6008400c819f0342501405154158e4215ca7a8c14300c601a40328dc9281e17c46f4815d0202046c21e80c9017a14cc25d8e2f0b1a23fc2bb84db1b2a00e406b8f50a82718d4a08c7250ae9503e03180691c5e50362c985991321444e1d790e7059e444aa05d4030ea1502615b8e1504ee37d2a01c0c9017a137429953dd80d2019c3a186749b1711246c553cd833e4642903c34b118d46460b19129a40e01ba891c77900dd40a615c808ea043084c1295013818a00840ce837d032d3fee439880f06893f5e06f82eb112620f43bc800500dd3ef68b787509e6f113422c8e20925f01a403181bd119e24bc2238e3c9d433a848068465201d3a8622d845d204d388e2228451089e407270ccd6908ae35720dec44f037936be189806900c60a146d788bd1c4638647164e23889a113c71e4daf925e06f470c492f80d2018c4678e3e837b112c228902e828724bc0de844b08a2113c0a18daf050a40ba6d7c43d088a113c26784511b2e3e2c9174d97850a4072473c21711d5050e6d7892f037a050c71188e6933708dc1a2823fa6a218920a1c43d088a113c267823f0285133e8b78d60847f113c222843d0192031c05e806700ca016401187511f163ce47df8feb0be2133c06f82eb1f1a14cc80981d109761b3436284dd09e60aa475094091fad050e2278451088a112c21e806700ca01640128019205e3f246bc90191e923fcc3a8827f01be18b47758faf08164f3401a84bb0d9a137c75782b90286448a0dec8e71b5e24bc21e806900ca009400c823f1b46266c22d846120163cf46b4827f02ce17cc7d581bd0ea20a143168fed08161b3426f88f305723a924cdcdab00d2368c21e806500b2009400c8f3f204635ac22b80e1201a09fc2f98fad037a00d49ee87510c5a0a1420593cd1fde12ec98686cd09be0bac8108ea709da365a11fcdaf125e10f4034806700ca17c479b8f3f1f8a3e4c6b580dd02c6074411f902708ba40347c5875107563fbc175910120021d6433990290c861be44cd467785e244a211fc92f00ca01a479b8f3f1b5e17c47c9816301ba19dc11f900d006e01bc03280691e7e17c47c981d102c603748c8423f8cf601940348f371e7e36bc49785f11f26019c7e2850d07a209fc2338fad108e) (ReplayFast.packedGroup 6 0x3ce40968f8b1a0217c43a88f0d02d20f4a267c06500c610f46e78447088211346e68dc71ba23e2c09682851b0e370c6d2806500c6373c64e85f10ea236ec13f816b034e36f447882b9070623ca24cc7890faa08f220cc53f0ac90d963ec825486c716dc2f2434d850a17fa16bc5c7032d07e61b190a282930744071883c825b45bc0964025828602440338025089e112c0af8149125e3f241428ff301be44f41758779221209fc7d792370426256c12a414983f2050c012815f069a050c012815f01220d944768451088a113c0338059082e05247df8d971f1a3fac06e81d105ad05260488417083607e40a1802502be0d94476843d089e1114267845100ce01640968f8b0ea210647408f991efa03541428f85227a0bac3bc91091126052412b44198236179c0af80330832404c956849911f20df4448449983a20374062802106aa4f340ca44198236070c47881a1834e068473c43d38236031401093890702065447c88f111224ab4482817d264d0d962f881f983f200940a1815f122907e60a1802502be1d7c48340258286046c012836503f210f447d4365812200940a181610af60d362e9890283f34a844b3859f0b4a2642012c1430202024408d843d00c600941a68deb03a207e42778419082e13cc71d890d1206053471b93df0f4a387447f87871c4e0f6401f88fd1b2a13446cc41f9804a018c0a1811b069a23b46f58cb300ce3814048843d11ee0d2c70f836503f238fc2218e27025a36640d388f10742072a1b2c0631c76145c2f9890683f3074403380631c0a032405e8059050a386c17580e30f2e1f3c29b80c7018a02f403185e703f2067c0d092551bc50d36048834d0286040401280631c7613bc03380631c0a01641d783a71c36387c17580e7069607644769116869b10f406480bd0be214da012c0630122050c21e815d1bd60094713843f1c76046c6d893c6804b018c0a1815d1bd6019c702843d069a38ec01283a71c3e0d2c4a54025812210f40a1811b00c605746f5834d125e32cc0338e05018a0094010801900460ebc1d383ad0416386c70f875106963bac31692ad0ae6102c0cb8729209a137c85091c327e624b21a6c063196617c47c593d8837f0ee48d3412d9f1602f400c84db1bcd02460968091028610f406480bd00d201941d78499037e4bec7f7846108ca3fb47f8853300d237a474a80d5006612ec1a6877b00dd0d3606a806900ca3cb40338fb9006600843c3808d011e09fc0cf81a51f423d7c15b89331f9e48dc987834b1fc906fe21e849922de04b40a18091006601a405e80250032037c70c815f020236bc1e98de91b560bac89e877b0f021e743e9880104fe369c109834d09be0d942068617047a0ac40df80a286cb02f400c855d0256067c1b2434d817a009400c80a50812067c1a643d380d202f400c83d31b461f9c6f3c83b0ea136be70c810102be01a40338de71b5e11947e3913d0ef21e8c2a083a7200536be0af83a71b5d38760128019099a417c95684089bcf38640af80df006610f4034906f1b5644f43bc877b0f461e1c3e9827f1b4e379c75284611d4d379e10980250032379c15c84bb047a185c2054de780d2008c046808f034a40a415882b51bce3d549678f9a9c33037c0198069087a019479f846102da119479e806f1e821dec3c38de91cd2485425d808f057209fc78b4de9a2de032405e80192232136c41d4de780d2019478b8fa70202150224cc12d0122050c0348499023636946d8c577041622426d7c0df00d2019c0328f3f1f8a40041758de6926f24dc22b845d204924de8058463201d23be365840a8fcf10f40348da31f163a822ffc2770c6d126624c846108b6402a24cd00d08ae408a1e9cda309b63a82166c45d1ab904b60488069025a0b347c183d300d211947c943d3850a3e52166c14300d201940968f0b0202019c7bd811b01224fdc0628021227a0bac3bc914d0f4615047c382cd033e0f4c73f8e75261e06547bf835525b90f4e0a18091025a01a4166819f02364fdc0338f7b227a1e0440082eb01be02f400c836581460b461588316859b01a40328f0b0202046c9fb80671ef644f43bc87a30a823e1c3bd87d30f3a1e1c06f8033087a04ac2ae82cd1f220b447c4845d07b20f4c7ca808d1cfe09fc7bc8765010623bc2688f8e85a301a40128019081212ec26d808d1cfd0b3603380691ef6037c21e80c7017a009400c80230a1a115c2318db11f2a4764204840d1ef212ec30b8213011a08f473f82b10566028c7bf82a7259e0df40e2412d82860244034806700ca03740b482cd025a0b441b281d11e3e3cf47968517227a0eee3bf87cf03fd0d96048814302d20374019806900ce01941b28fc31e7a3fb4080913d0ef246443d185e71192503481143658122050c0b480dd0066145c894434d8aba04aa1a4c1d122bd0b461668dae825b0b34048814302d2037406280bd00d2019c03280210032067c0d381a1025a3f0c79e8ea51eda0744051819505620d541a482d1058e3eac7ed916904260bc43f34349804203140ca835500ca01a479e80671f863fb4499913d22021de47ff914d261e4b6c7ed412d8286069c0cf809102d2037403480bd00ce019400c845708c60d940968f1f1cd23d0405182b1050a3cb4499913d03731e044008316825b0b346d581d1028604040cf80210122)))) (q (q (ReplayFast.packedGroup 6 0x48061c28811069d478e391897a9eff049c7bf51d998f6162c62a51d587be42a28e1c7430cdd46be1e285010965435686a92c6a34f1d043954fed8182030c7f64b43a2b60d041978b42a0530dfc8145191a07a15c42b983bf025e00b28c3c6890d1a2c228b7c6890d1a29ea8a8c4b909f213a2498c02d026624c289ed13d17ba16c4515513d8b5616bc4ff51398d121a2c5fa512988024a5288cc109026543ae012895ea1d3433c1b050bba1761d843ae8c30a17730bc3af8c40a16300a400f8138a1434cbc2b2508782360d02835c385069d414629480d0a0530c941725013879a12e2801d0db24054006438889e9fff1cfc33c4ff1879a0efc31a4fed855e00ac25c4feb8b4216945f04fe587ea4d8a7edc6030d3219ba7eac22f0c753f3e46c880710d60d047e3c7130acd3ef607c85369f73092431e4fa7864a09241724f798e763de27cac8b51f2720241a24f918b2a16ac5e44f8f805a0cec45ec5570e5506f60de88bc9f1b14fc93b90cd0ac93e2e40488869f131c5c3a84f87a50a436c8ab464f8836193a7c2c8b7116a1aaa7c1c3f50c753dfe407934c849b093431d4f7d9552049c6204f7b90120d027bcc8b7116926e6092812713713dc63ae8c809edb167c2d08bea9ed73fec2b64f678d164e127adc223060a0aba7aac59f0b42162c5eb4f538b2a28327a8c32705c93ce60f793469e3f16842c58b249deb167c2d08b0a9dd716842d189e49d5319f44b8418185da0602750c1d721d501de07080769d3f0364843490781c2241a74ec0e127893a5607392d29d1b03748ea4e8981c24bda73fc1e724a939e617b91389267143449944cf8d8e133a6cdc1031b3539de01d90288ed3017c3b44d8b88a2362a711ce231d4139ce3a792be9cd313dc98a4e1d8cfe4c0270cc0db2401379e18092de9b8f14f47ea48d581c62352469c4f511a5234627988d085af079c16b42c781da0b1a6d5c1dd02ad263633e92c893130c34978483b81de20ea4c3c10f230d25f607791e292f70de485049698d864a6a149c1e7052507e618381f892c3079c928485d8d6a42ea3fbc30520a11f9e3fb87e70d8626546d5807d010602043638939046e0b043f690cb00fe217249ac4b509661534498c3bf0ae9248e3268766923f01fc04092848fef1f9c4d18dab0fce1fda480c50b10bf0c2406847f792c21fdc25d807f010624e4367885f111221762df885d1301217e041807d01021fcc42d88b105821324355822f07a217d42fd86390d32267242ec9ab0ebe173c4c647f780fe020c03e86cb132a4a0445c885d111613242df83d107be2604960896a8fcf36ac3f3897b00fe020c3fb85bf12fa1d844c347f792f6258403f808300fa2224446885b0f8e4a0c26389350a1a17cc0f7820b12451f9e6d5897b12c201fc041807d0fee16fc444885b0fcd1fde36186c71b5625ec03e80811202217c3fb8761126a173c6e38979126124066d5897b12c2020c03e87e7a506131c49a850d219236ac4b086c300fa020c264897b250624d4263850d0fce1b1c25d81370be608340548969123a0f7c48f811f12011f9e041807d12c2131c28684c907a225ec94189350d8e01fc04085f30aee15c40f090e70a9a1f9c73b86b11ce5261e2e78934924706ac4914979846e0b024b4c08300fa020472686b11cad24d64b0808300fa02044c486c70d8624d44c3823705821fb43fa90cb10ba13241e883df12d215c403f80830a7615342e089789b8f38744c3497b92c2371c03f808300fa02046f392810d521aac3878e190ec21bec4c384c70b9e21544bd90cb0b8138663658e189bcf2584041807d11722174263850d09920f443ae928311761f1c6e3807f1bce26644c983df12de15dc2f9811b041606b44954de78d9624ea6e3c08300fa02046f386a9117622e43fb885d1b8e0afa6f3c07d0102379c37e82be9bcf020c03e87f510ba1bec26349619bce1b2473489609bcf379c4ca875d133138762e7897a9bcf01f40408de71c3a258436289a3127226869408237134222ea70ec6cd12c1379e70e8de69cd31d744b24e1d80fa020411b82c10fe2202470e8e2b8e220cfa70ec08100fa08dc16087ed115e4a043f8889b0c421a244d386c512c938663ae893a9bd3049499c4de78eba24ec36689649b8f1c1c2634db18106020437e86a89b5736ac4a14daf872e1d6a6d5c75d12911e563ca8003001e36da6d3c6050d8618da6d2d2fd0d79368e0b18f969b2f0ed42104d9581de02a26c3c2b3223d2f9628283090d6e1bca3b3d2670ecd2ece10b939e9403014409d49918d121a0c5d9496787be45f20d0c1a126423d4a4adca3714120f7c50b494b8d161a143478c889267112c49b48cf940a1a0c50041bd837a233a45ec1bd1c7a22f471f41bd837a368a497cc3b07be3042496c67d0d161a245f8490d97d649645f24293822e0a4a483c4610bd21472482c7a902a1240e10982f704a523fe074925691fb079c09e48f98e5645c447bc60f005923ce1de91fe91e3196450a48ed81ea11f403d4891844642c23f3c1b120811f5602084550c3a0f9a3cec10f22a117fe362861109521aea28bc21b04c1133e14f82dc87a71c1483542c7858e050e02780a2825b16442cb859d1861024632693b4804b019421e814301220094267844f08963d249e38065004a02440a184cf089e10f42258f49088a) (q (ReplayFast.packedGroup 6 0x53be3678750a84b0d04a12857ca9230df4a4854ed8bea188aa75c73d23ce4b7aa74c771112e4d12a73c09d0395539646588770af9538e197812506814fde19794e10a764fdaa70c32f0e7a22daa6fc1770389126e3b584f510a2126aa6ec0510f41536e08d8170a9b30f4431154d78bf21a9a98ed31d2149535619794d3846e4da2a68c8070f5d533e0a2873d299b150c959cb19256615f2a65c50525ba12e2828c52120a1532693b94c7a71e1a9216fc06905bd53162b590012705526ea4d9476a65b063c99653a3892a13127c6c49507be10647c6886f02ee22c49d18374a847150ca118b18a987490421d54c187be4d62999c32f0a7e4ccaa5fc513098952f60e281c72977012c09c54b98e7214f49ad54b78b5a2f42a5ac41b204d52ce0678309295d52c60c4850b0bc952be92785e4a95b044c0ac54ab819a14d2a54c555234d529e9599038a94b140c25a54a389f212d2a50c48b07a21382a4fd0cb02ee51caa4ed0cb0b79526e443886d08315266a3a9497809e072285bc543216d52561328674a9270ff431c5321824a4c82a41c3d1290503261be80c92923063c8f1548f891e1a92a3dc50309651dbe1ec90aa819303243b7945fa8be2cba3b7c0c9066f1d7ca1f4129866e1dbc09440c9819251eca46cc6529131d8463a547b8ebe1d7463140c98192509ca3d94890ec2325c85d8c170a7e12542dd888710da291499ec125267952260648c31180e3bd46418b71092a0cbc2dd8a33110e04947bd547b8ebe1d74a3d9489291716a451854898ebe1d74640942728f614fc60284950b76221c4368567288b049451851e3a3c65112a3fc74328fd521e2178486a90b0874a235483845e18e2a40c6030c71470e21791c2a8ff10bc33a547d8ee222dc4028855116a0cfc26482b70d5551ee06490baa8f3216c43754778a7e16f2a3ac1c5039203ac05354738a7e4122a38c01d00561022a37c049051151b6125863c9f233e447aa546b8b4216942d489fc96b31cdc3998b58a8d30fd4a31c69d0c693e462d185a717c50d3e1978737069d3bd6632853f18612c165828b0b165e167c58e4b05960a3bd42d58b02960b2c142d28b129eab28cc502859f14312f4e5e98f551f22518aa32d44b06dd5156011822d054203425e9d46917a651927a2cf4528a951a660c8c310b322f2a5e9c58f0b4a2f4aa33c4330ce551965f1858d189d518e610859317a103260649461a8a21d7ca2fc761167d5146597943f8eba2cb29a9c5fb0da61a9a579c7370e6a2bca7a2c0c70551276e7a289db0b3a2c7a815c27707613d162d7859513b12c1e0ef81c491f71a3c58348f9960a1a3c59640c9a87e03242a6818f0bba50dc2e440c9a87e10141f8837d11f2152c3a0943328aa1d0439680c9072e493c3a8862d26a523e67a2943f07e20ffc25b837d07f214bc202872d072e51443a8812f0ade18b481588fb28b251740d8944b076223e41418437037a1d845fb545da8960dc29e5c9d30b2e2b62815c52f0ebe1d8463a8c97182e2fdc24a851120553d16a1f83f107fe12dc20283f906fa1cb41cb87510c5a189c7a2854b0e82469c927850b28964d4e06393cb0de53d16a28811b025e05649a994530eba3d129a9c39726a53d166408c0518c631345b78a31092a05147a25451872e15cc390875b28a2516e2859072a8b316bc2ca85ab13f5515e2a591a6a8ab0df4a25802d03164292a29d4530b3a16c45e9545393fa166450d545186fa072c0e2931f0312513e06185e4a89b2b7458c8ad8a8970ce419d802ca89318241165151a2a2139aa1fc37d287e15340c785dd0b92509c259802b214a1c8ca22543fa87e15c2a23c2fd05514d4e6328c83190a2dc46038495065e0d0440588051162432c9b885bb18fe1c3c39f93530d4950fe1be83970a9650faa22c39721860dcca21c3090eb5510639a873716bd50fe394872106e2079ca1ec5e52877142c3ad5439819e179242ec36f10ba1caaa1bc3ff286b0efc25954338e5a0ce4304872aa863081c1d850878a761c4c8438574a85f05dc824542d8cea19c4a15c509086550a606581ed21853f963648fe4a84f1cb436493a891f31cfc47c5425900e21daa11c88710f242daa10c3bf096d4ace43c888697cf4acc344868f17cd4ace645868d17e51c3638692b2a83f0224860541d87fe15c2a0dc1b70ae942961ba90a506e1506622f8459089a402aa0bc72706dd4fde404889b06864fdc31150c1865e047c86081aca81f15342b892ad077e014c205540d82364d32a05c609048618daa04c3d10ae150163a1872aa8074d8c8be53f787a2046c2ba53f382364ab29efc80925bd4d669c19359113d4f6629e8c46a7af230442053cd80aa10329e3c3df25554f1601382a8a76b03ac05153a58e2e1c6433753a3851649e2998d3310ad94e7e4568840a4ab049c92a917ca42b485444f5387865e1cec3b853858e662bda94cc63d0c6e100c94c5363a6a20d129aac12513654c9e3e29354a6434cc46f45315865e4c0611b833ea5fb13249b98622a5f74d449c152f790120cfa978c04d01554b7e197833ea5bb0f2c9d152db8b1e168462452d38112132295fc6d10cdd4ade38d8750a55f08dc04482c0a5370224957880aa52b0cbc1a15259809a029292bd3510685495644f88a1101e21c49128342a4a3092416e52258e2615aa90ac8710ad9) (ReplayFast.packedGroup 6 0x4dfe2fc937ea9d719fc3448b36a9b30fcc29390e50aee153c2f981bb288741e42714b3b8eba2ceaa20c18f0b914c063908570a46b1a7c1444f4595d608dc59c42a181920df41cf836f246a0a84184875b0e4215c489483ed1e8948d6a7594d8a18f0ef421b5001967e1a2c5854f8d8bf21a927b3c68119293c4624a8bfe80473d9c011944306fa478c0bb818f287e0cb4788853f0b7a221c404875d16764c045764f118eba31c2624c8d90e91008e7b3875d0bf203241be85d323c629540bb818f00460cb46249501218e5412624cad116b62c6c6128c1f046e3c42011c0c906fa082c1cb83b123c6063c0c485d31ece1d741b782fd0552008c01592352a0254147c6944129922d4483c8ab7189208dc1e89000a8830e5c1be836f0046082c1d882fd28822c32a82cb2729922da291acad116b62c6c19782372469540629f853d188953ae01182a8a99317e461154438eba30f2802c3df28853d9ea1f871d06fa53bc06485d30e460cb40648f67200a0324105837d0b9e478c1cb85d907621d6c368830329922694a2054c982ee17e4a75938f299216f4245888710da10649ae9500a9d72b746238b6b046e53aa802c0c9065a30845698c3f16ba08dc2fc873d0b9e309c9c790049ecf082c58e8b3d167e2c9457d85f90a7a1cf43b888971ece4d74585464f8da6193aa81caf1046e2cfa800d001083154061e883dd12be3122a7dc5d3019153c695c85f2a8530df40c49428a6bf14f439e814529f615f40bb8877038a21ac9af54e98bf208dc19794e8a87f0e7c064837d04160e5c1d8836f05fa0aa4011943ea9b3082ca205491a1f226321cfc37d073e06241b8544387ba2f1a9eec5d727b951061f185f2a87f0e5c1b783b105fa46ac2f953dd841217ca9c7c53f0a863082959c39d28860dba624c3e309c6025c2eb80d087c714ac29180d0825328ac2ce8c48819304a406483e3256631ea7b8d38f20913c5e2ca8f1687c71d7c1f14f178b5e2872388c59518350f8e09480c9128904a6a208f170e2204a4a2083e30e460cb43949491287e1d747b893dd0aea0f44a4d823715c1526ea78833ea87f1c44a20943e8e2351045978ae30e2204a2a20c75f28821d8464b5257846e495c8be53dd8e4e1c8c1be839723c61d6c0c481b10bc20ec418186f306560a149ee80d0a8831d7c2fc83e306fa04a4a20949b0ec20e5c8f1924f02ee1b4463a94d90d4a4e3c2df54d9892a305c19d83390e5244a44d4802d29630fb42b8549b8bb651061f194910e463dc61be839723c652c43ad471187c61ca4196823726390f8e1f187111e2f3dc4641471182521cbc1be8f170e214c76a80833e8e234c743ae83e30e222b82788c54307ad1c4698e83e328823c4411b875d0bf204a41be839712f60dbc145949b0e221fc415e8313076206c42b9549b8a760f5c5b7531d82521cbc1be8f171e220f8c571823702524c7463285f9189e150c5b8873d07ad1c363868620a9131d0c39588f78c1a23da611c7371845183e307825d0ce93c46788875d07c62cb2a26c3ed0ae93c4659783e38ebe0f8a58cc7130b790f8e09483e306fa1cbc78b4711913620241a2833f02361c44a6c857487c73c442db897b02ee52243b083e315de2ae456c944d0bf2150ca8243e382ee08dc6308b19110e20241f192df17010f8e2a185f907c5522657d8b25284627929fbc3d10aed3c46094872f06fa3c4478bc54b072e1d0442e924e9e2304a498e8c730bf2311c4c18add06fa522411b897b072e06240f1836f16d60a2c44894b3065e4fdc1549235116a087410386a71452034436881450eb63c44283873f1e2e1934637548982522ca498ec18f06fa0dc4397854d0eae4c72963cb1529ad48d6145836b07620c4c91a833e985b10bc23f4b5f87be48544b34129819204a45af8c2d25671d7463c4c2d8ebe2d7e09480c916ab31ec4a2c761191d04a61be81290bb62d544a290bb23c605dc7b885f90eba318c52a8b2d16de14fc19790c6928b04a42ed8b5506fa2b8c6328ef523c605dc59785bd046e25145b84b558ebe04a485d8b551562176c56e837d23c605dca3b888710da4cf44e94b55a17604a45af853f06fa478c0bb85bd110e20243b08b5496bf176ca444b55967e4c545c148b781ce1bfc17790ec82530df48f1818f02522d5445b9441185a312c56a8b1f16be310c2fc8237065e14fc8024c2d825222dc3ae8c8102522d5445b875d165a14f42c794410bf22dbc611c32f0ee24d6c49e88d7067e18743a448b786fa478c0c7812919062b8c6278ef516e217e439e88b7165d2d561be91e3031e04a46168c31159e30646118b550bf251042a18b13116f08dc1ebc32f200904a61be91e3031e05dc0cf875f0ec20f5c0948c6106fa478c0c78177116e2bbc6398b81046e2c644a2d3df110d22de29e85f918ea2c6444383e3a9c22e0a1ebc75f2a062d720a3c28b0da21a9a094cb25165225244a28b3d15f63c7c29e8b190bf21cf4a7d949b2566221c1eb83e3028e21b445b8129258d5416a708886943716a42c78a1aa9f71cf4a7d55039842309c50c812d299d5406405889d281245f2a7fd32f0ad55276a4e8804a9fb479c1a154fb828a4acaa7cc53b281153dea1880d0a9eb0f7c1ee8bc4a9e70cbc9905167a2ce0d02a78d35122f953ae29e94eaa00340048be44c5a50e13123bbc777112d))) (q (ReplayFast.packedGroup 6 0x68c0cf80d70266009c0839149010e271e0b781651b71021e2ae95fb138e275c2da83ff010e2204ae289ff0efe08dc0388dd6a293035c6f18f05006207440b1914903f957e6afc8572abff1d7450155fd817e033429955fb93ee02244e355f983de035caf192a1034e068c0cf80850bce15444b08d9f1d8a00c40b780710efe1f3c9fd81fd267607340ab55f789f250d2afac1ef0be557ce04489d2abcb006caf255f1866a0d7aaf7caaf22b62afaaf6c1e7032957ae0f5815aabd3200446a55e78c56571205dc2ef01751f8e10a82b30fc90d9617883648257393c72487e31c990406080812aabcb00a42055171805600a48b8412b83a205740d38039025607f28b8c33d22e129660e88a590295578e0f78836abc30ba418e4837a0c217ca3c7c8370f1d577e0228138abbb056c0ac80bf003601eaaedc501078a10eaaecc643276e1f844478690abaf49d420f95d5801e574e00a88ea879b0f342e48639077e51eaacec6c32b3956e630195b88ed3017402f835286cb1da41b255d1820e0562ae7c1e902b55736093934c8e1b1c2438655c9ab922b2a4aec0df12ba01caae5c0552362093aae4c75d1591571e276851aab8b015412755c384be0342ae0c46f05110f3639285c9079a51eaadfc5db2b7b140c2584acf959e27342d089c8aa0f2b4c57185a313a52b3e2d785a9159d2b365669506ab7740f42b855b98d3218daadbc5570b1156d63358484ab6701547eb52bd89a24af2867d0cf0b7956c61be83710e3a4ea436286cd218556be0ed80f92239468e07391a2a2f7016c8bd55ad8cbe48c2ad5c0e70632146cad4c8671005569e277857b2771569607a806303da46a2ad1c30501a1568627983b9083908ae15582a704561aea1d1c3a30ea1567e1da84410ac60f92945c6c30d3a4a2aacec6050d79211e4358846ab370fcc98f4f1b82c63c6aaccc0df00e5565e3bf8070ab2b05dc8465593a1020532ac8c18f0e520dc293dc723031e0df493d558f89ee084c87a558d8d421bcaac5c0dd03ee45268a48070ab13111480d558793161d844d4558582be05746f6558386621dc2923c0350eca491a8b3c32f22ce0d4aac0c0a505c94a261bd9288a6ef1b2ca08863aa6974a3414f9416a51b1b1c9464fa786fe3e9a889c74b22253a561778e94a4a70284929529f8d924a7a267c37b099d39de06c8e76a22f1b149bb4dab820e36aa851c0832695425602e91168717074c1c5429185224252164c2c9214654d4127830912d143d632690f5012155fe22b803700e155f63ee877f1d3b01bc00382549b6f058c74e844b2102232400980051b6d4c4e03f931286530ca419080d0aaf70e5c1d8832923c518363068432aaf3011403d55778e7e1bc43ad55758a8605f42de55738c6a502c9b65571824e456aab7c053081155b607c9154aad7438485f915aaad31d6c18492b306e604540cb5567841a5582ab2cb810eba2dfaab1c303261555861cd839901a1557e1cc875b06064562aaec2e505c60c84157555b812a3d42aacc6bd0fee19e27accde31eca3d647cb8f04a96f388c71394b71c7d555e39087230231555607480a6aaa7181c1f88634aaa30a3c901418181b20602aa7c63d0c6e181c204554d8cd21caaaa5c3812a93082c0e555478a7e15aaaa2c54d0aa20672aa1c1db033955060e581c702124bcaa9fc053027154f6016818b28b90af614782bca7974f2c57150fb962a1a9a095d0fb025554ee4078fd191c21d227d1c3f1275d22f63a188bc9f3b07b41b84e859d0a3f4474c82b71f450c4618880d09d0b3a1415982b91d213a1674282b51f39543617e82aaa8cf5434a33553985fa0a9aa9bc28f06b9386601e8e18aa6b0874156553383ca0672788cc471e22317a7ebc3bf00592e6e7eb8b8b0b4a2e6a7ebc5a11fad4fe67868ec927f236caa98c14d0016224a786cdeb1b9e05a47864deb82ba057c6f54f919f222ac2a97c3cb096154a62838434830f061c0e281dd023152de2218e2e831b156c0c69459a8f617229ecd38f27b2309aa29d5291dd1466ea2c94529faf16ac5c24f9196020a3c59e4bcb809e466a2cfcac715c6167c569453189fa14c24fec9fd13f216bc5e549fd8b5216844fe470b80be3f5a2b2c70b0ac93d567c88f55296e30c2621c565083214f4621552da07a00b40978572aa57028427255299e6a057c70f5527867a1caa3cac0610f295496085810d0e55548e0bb9422aa431b1c3a84b4186620cbc5a04ea1842e3a82a8cc5112a31547e10480d1012a4e5aa8ed3bd0e55546e1c186050d8e0a7c35e951b031e1d641b9551ba84e1814363829f0d7a1afc28284b1077e092431d551987b2167c80c521d87264872a8bc6c7211554561c1809506520b82a1fc0c9041650a42f985230a560324105837d072e50fc1d887230e4e464c3ad83030de623341428674aa272c8c2cc8b08aa17167450b5509aa1654242d3859117ad128e25184e4a4d73104522859118c1128e93584a320f15446a8885a50b52271aa88cac30b622722a87c5a50b622832566cacd0b1e16a44e54acd959a16744e454d9a5865362a86c7430ce1542e6108a190b362f42a84ca050b1a2892a83cad315b216444e942a1988e1644514402386fa008c397875105421b3a11fc23f067d0a8601180c90e5e0df43a8820b0be613642b88729072e0a82a82d22b0b11) (q (ReplayFast.packedGroup 6 0x31402983d11365000603e80010062224c6fa84f31bed26ce09989b1135e009c8ab82a7055a202c18489690d762274a7689ba8ecb009c09940c5a71200ec04684bb018a00ec04582b1237a01f475b8dad1366377470b8e150fee04141dc87651bf90c6e4ff85b303de0c6c01c4eb79e62370c2278f2c8c4f014c3198dde86371d3c39785f309fa0c6c1d884d900a61d5c75b80292a4a189c2054eb780a604ca6f2ca510eba293a4ffc5b303de00e42f984fd010a1cbc09783810f3e1d4418d9159121f079c2e783970339242e0f785f30b66174c4794909820a053243fc87f0b6657fa43fc5b3140916d63ae8a7a8b67378c2f3808701ae07fc3e691471b3e07bc01c85f300a6578c042807d087a0fa41fc847708d627fc2ae85e703fe1f3443f843d0b6607bc3e88801229644b43e485f31bca1e7c0f389091222243c51b952d208608441738ebd0b6a19fc12a8a3d063a097c1918dfc92130e042ae85e7087a16cc0f785f30a5a3adc48589092a5a410c1738ebd0b6a1a0c51a832304ba19cc90683b09d7b373c7178e3703a213cc4494eb78d1219f42da8e2f2c0638da6f2c9bb13821a244e145b39ba238fc2d98e309bc707bc2f985cf20bd375ea9281329b5b00ec0374d9f8072366e083922a936f0c0c8d549b3807646f48e7808a8f3f0e040e3428d84520a9a01cd5e303de0a3401c816b082e4fe2080d30d0a06171c3dd403981ae578c04380852a960a342ae85e7020200e40ff87cd0f3e366c6eb84171b7100e62f380d7051a00e4043816911df46d40ff428d83de0a342f943118a061eea146d5e3010a552c043828d062200c43b584171bae3afc75b816f039e562a3b5c1d102c6562a188d2a1082e36cc4778d9d02ca36b423589b2851b0214aa58dd7254210f447980d72bc60214aa5808700fa179c18881cf03f61f343e587c90f6a1e1c6cf8dad0062023404582b10976016c0e784fd082e15cc9568ef71d7a54bc0b792eb020a3bcc4db8355092212343b5889304220a3417382a71db5367e04395e325420214aa58d9f082e23ba6cfd5e325420c440e780870bce00c4227841712423afa477cdb31b3a05942bd89b4882f4a840f585730aa2055a188c43d11e6105a043c19f0346069cafa8087087a0c4495088f311de375c762844f1d8523be18895e3033e068c0d38dd71b3d0c46188839711dd378615a82e9062d23be18883a111dd376e31895c49bb308a485948ef833e23f439795f5010e10f406b95e303460c4402985e70ea213648b289c711de07440fe87cd228e174c47992211bc23764316840b07861a7c13987591ffd23be21e8f051b7223bc23283bd27de3c1a4e3c9c71bc6058c7824dd792c215ca188c087087a57d40d381a3033e578c18892a10ae623cc4b084179d86367c2278ec4862307bc39795f5010e10f40cf84fd11020ec41bc88fd033e07bc39795f5010e10f4af181a309fa22041d8805321320dfc3a785e7062237941f88f611bae04cc6ed8637082e180c8324ddb804e579ca928265210a37847818f5f1ec6481c7ab4dd78bce035caf1819f0346021cafa872f087a13f444083111bca3d8402990991e02375c0b2816f1bb53c066f18f6f1eca492cad681d31e0a058c7ac4dd7abea021c21e81a301ae578c2f38dd70f9a07f49fd81d31e01375e1f884fd228e375c84288f10eb53d8602984130266105e07f8107082d3796029843d1bbf102c0148132862315bc02981ef0e5e57d4043843d2bc6067c0d184fd11020ec41bc837f004a0fb42958311026537666ec844f089a37926eccde308a23dda188c43d0bce009c07f810702160c4420bc8ef082e058c0b28de2862313f4842906523fe1cac30585d50cc219941568310882f035c03e88ef00ba07440fe87cd0f9e451c3d3814d1bae15ec20b8f651ec20bb43cb4dd7a4423782477cdb91e0a113c781488187560c6e3a884d9018b03ec2994087810e1d3cafa81ef2bf2014c0d180d72bc6179c2ae8dd91bae03141d89165063636e478289ff0efe22042da88ef08ee1d1c78348ef89b21cbc3ab839722e223bcafd431babf2014c0cf9118818b179c06b95e32bf2014c6eb8dd92bea021c26c874f09fa068c0cf80fb0a660fa406289ff0efe44643e781fd03a60e9418d4dd7833e44646eb40c58bce0e946ef80c511fa376e84c8db8818b0d546ed80c503ce51726efcddf1b8a043c0994ddb81f613f48c981d303fa1f44415838d05ce0bdc8d580651b7d3766afa95f900a6067caf185e70aba44646ec45b38af616ca6ecc1d1027e014c0d180d71bae45240fe87cd228e21fc4ff85b30af215ec6f089e788d623ca043d5f52bf2014c0d1819f01ae578c2f3872f0aba4e2447e87511bae021c2358dd92292279c9fd87cd228e21fc4ff85b30af637826ecc19f2131279e6eb81a3033e035c6dc89ff0efe1f3c0fe81d313cd375e0d1819f0266041c4e39148810f035c0d195f9033e1cbc9c488fd0ea2014c2f3808713fe1dfc3e781fd03a607444f3c3a1063742647804087810e035caf181a32bf2067c397938911fa422c3a885e72c02074c0fe87d110020c6cb028ddd056a0ae46ed8dd70fee48b46ec8db90696279ab02c72f245d580e1dc84f3083d0c6e9178ddd05da1d7418d56018742377a043d5e32bf2067c397938911fa422c2f3808693ff00c4038408780a6) (ReplayFast.packedGroup 6 0x482e33c869ea3f719fc51e51cfa1fe053a7b6cf6d1ad946d62258d6c966353ac5988683166545e61ef8b0ea293038406f8d4ea263132c9b9862487770eec03850f9841607127dac32929ed3eae94385bc9b873eac7da812521f216846e1875d1445370e2e98dc2a1f343e4886c761148943e651285d31465426626880ef09f214ca842c0e7062d3ed67758fb5164a174c5974fb58b523e6a7d5cfab0e5e42ea7d5c72f0ba630843ae8c1e9f4317dc7ced0f90c3d3e6e4f2875d13c53dbe12882889edb358c02a8f009ecb116c2308d5e9ec7084c7b0c2eb04a93d7e5e7875d17a13d6613f8cb49eaf567c9f580749e6b135420740e9890a121c0748f3189b649b2796c5872bb53cae23584711ac53c6e2fb93869e0f1cb459a8127153d2c160938a7c8b3f1cbc582872d0b3e08dc61b8f6d18f53c0e02491889e031cb439791889def1d845f14eb78e5a1cbc61b8c410d162f42720c72d1c8216a475b8a351de71a0c51b4c2b985616bc5094edb93ca08dc51c4a2d8b4216a45164ec79516049452e4eb79c821a2433f8eb69d871684a454ebd986e310433e8c3a9d6f16a451e4e418e5a1cbc7208c338d061a246194e418e5a1cbc71bcc350cfe30e270fcaa30cfa2aa270bc7190e2e097c3788670941b16a450e49d9824a2912074c0ef01d2121a4dac9d9136a049c5064e15807e567a05dc0e7017538461988e0f851e0d82705c36d12c221726fec60b1bf31b9435e4df783da17926f1c72f20b50f2e1e585c30971378636893609bbb1b943374ddb9bf2113c7d54dd3803a47ea6e5c04b01553726518875d1465370e3ae8a309b7f092436586369b7b03c41074dad8a16558a6cfc50b0a06497254dc1e71f3929e639f86e50ce129d62a9952e8c9f1a143274a7180b601740308dc894d707540e78dba94bf037c38295e094930bb489849ff8e9e071a4e3c1b922d126fe3448a9a93671cbc3a84043808655524d8c04d257126be2a592a10ae2014c84c47778a7e17e41ef861f092a1dda491d2a11243014c2b849198a864cfa16bc6c7053e0dcc1b78727022a0b5c35f490f85720364886490b8d9218f247ec3092ad922063a681c490ff1b0ca3147d198b628fc2c88c3a8f170bdc12b46278c8a575a2d9c4f71245126601b83b709824fb4169c0d500e50b2628586f283ff0c2415741fb851605dc1ac8373173d040627d843881af0f6c30f408b81163952062ce5b1d8a068c764408b9d8e068c761408789ee084c1da844121e9016601d82b9093239da01cc03500e100062f395e3010e00e46cf80c5000204bc164831b00b20e943e885b280b3035caf180391b3e03140438001025e07bc39783810ea202143cf810105920c6c01d85f309b213f402985e70762220421e83e907f211dc23581ff00b20ac4045878b0f9e07ec0e981d11b8901660f384fd01f6464c06b86cf0d420b4c8dc805911fa1abc43f81651c3e189c70748fd91fa37446e48dc51b7e372c6e9864103a60bdc27995d691fb07440b281fb1c6e3904702920b0f9121fe6e28dc10c4f0bcc8bc41ff82c607fa169c0c706060bf4a9686130d810b260f780850f3e0e04487902a8003035caf180391b3e03140f785f300a6021c2f3872f00020ac41bf908b0d9a0b2418d82d30c4e16cc1d8813303da00840849043138e0b9c0e783170f9b07ec3e5c7cf0ffd0b2606b803b01161e143c5914d0f9e07ec0e680b503a6073c0e889c7021204f41aa92d9059205bc795836b1e690b266e2930f1b810006af18d9f018a0004164831a80031f2c0f785f30e5e1f342f380d72bc6021c01c81ef0be6367c06287cb007621fc15b80010ade014c03e872f21ca0fa41fc846b11fa01740e8816302ca07ec70787c9074a48bc70f86cf04d61ac470282f71d7923f60ff8dc1074a0eac099802700420424a2e953883ff05bc1d280731e6a1dfc0e981fe90ff035c48c808b24361e2c3e781fb03a607446e2816f1e691f2e0628d9f010e578c2f385b310fe0b2600080391b3e15bc02980870e5e04cc01381092b8a09941ff83f90c66297c53887cb14924e243a882c90b9229ac73983a114ea3ed453c400183de578c01c8d9f018a17cc27e856f010e1cbc3e588fd000216cc2f3843d077a42143e8890b063516ce2d9816f02c63cc22d9c5b31b85242e84e82212bce1caa47ec43d0f9b13f444047cb83de035caf180391b3e03142f98053010e179c82f85b70b8e271c0e781fb02661f2c07f87b5030500063e6843d03de17cc2f3800109b2189c43fc7d106370c6c0b78f1a8fa3035c8de91310f1602d40ffc7cf03f5000621e805301ae4e243a888fd0266271c0138029039e07ec3e587d10f921e1c40091bd000237840ff47cd9d6e058c2d9c1651c35000615382ad05920b9c184800112d2023425d840a83ff07fc018816f12423caa18dcdfb02ca36f20ffcdef1bb636b2062c1ef01ae578c04380391b3e179c0ff87cd0f961e1c6f185b310fe242c4ff831b0e5e17cc27e87c9228e4e2447e80c52c0a014c08d908b136604cc4d889ad135e009c1988ddd068647d46ed8805137e20641479285242636b26eec0851d0a37746f8844f1f41377615a93e5089e3e6a6d6ce0f1c16113470849b386361cbc84581ef01ae578c04380391b3e179c0ff87cd0f961e1c6f185b310fe242c4ff85f309fa1f248a3938911fa))))) (q (q (q (ReplayFast.packedGroup 6 0x361472d965d82de45aab2dc4f11cb159661b58293060e32e43ab828d04525956a8b82ae8f6301a43d8546b874a393a7f6c2651c911ec61b582930a0e07b49738cb928d6395c83d85c71fda16140ce86b90f6151ae28381ed25ce396c069805d09da020c3cb87cf02ca17a40fe50f58af20be407a90f51caa13eca3596550c86595e1438e5ca8d7018c3ec87dd226e1f4c8408151029a0d2c002810525c6394413e81e525ce39240688e4d060251ac7275655a76e564e13e8e488027004c00a814d0f52095287ac57921ea0be432684f7107e4c5ca8384251cae394c1d984cd00924a84204483f907e210484090f7029a54c60088254a1eb10f423984791caa394c1da84f72a0e43d441f80112b25218643188610f4e54c2b29c06301e60342b28c355033e0652b27c08105e644ba8cbc2eb05e2393c8cb8e4cac0b581472d564d8dfe5832b25c7591ca159261598e4cac8f03c497c8d852c2e591601a938cac8700d4300564182ae390ab1fc4f11cbd58ee0ee815aac6f15ec72d538d81c201ca007c0f100c658ec00780150772395cb1f96370a0a4e343228e4b061a4c229c6c0f12c2e018c27784230af215ec72181dd03c64e346d6920d1c8a0c347278e5103ae392c07393c0ac7758ecb1fce5f0ff258f61418e4eac7703c4b0b84ef2c6e107c20e86450af6392c721830d03ba142c9c6563781e2018c42090f70a1658dab1cc0e70e0a1472b1bc1e101a20b9c184830d1c9a392c10b864504a958d61598318a73f19047298e0908864b549cf86908797140c1e548e78102239ab19c64d09ee44b48a5841f2c630054048562f8ff23974b1682811b0958b607382f9089616cab15ce532bef1334afb562989de569472c50ed815a190c33b87e1105a1b7435086a31cae58a484d48b78df20bac02f8211001a005400382171c9a0c1c15482af05620dac18c8e450ffa44b48a392d500e639546c28069060e141c0f695a525ce396407884f1116e073c72346dd8df2190c17586da86d31be432182eb03f2020403f800d1c9a3914848825506d60c1c15887e1055620b435086dc83f30bac02f88eb0f324fd48768211042e230472482b11c9a1b740fc92cf21661a841b490a4a2eb190c91f9174ac53073405b96230a1a589c97c8e47039e58a2b13c50100d21be432182eb25ce393410b867721221f8488482b3105a1de472486dd0d4246bc2668e5324be09f46c25623816e39643fc8e552c46589ab14c5c71c89589e1e285010df2419c25c84bb0d42146c907962591822192b11ce590ff239540e685c71c8a075472196218b0e056ab0fc82d0dc1587672380fd03a64834728523f8006003491f561983b2390c2c381e2a203390c97f91008ff33a5432082ef0dfe13bc3fc884d0dc1463e72782ef0dfe13bc073844b2c323974b0e88410f02463c96a561d8c82586e46086e0ac330bbc073844b0b66392c37f82691c9200d43bec77d00e5585e2238e5a889b07a40aa801b1cb6111c227844d1cb236144768e5cac2b113c72d5611ac22391c8b1810f1c8a075cb09c3a71ca158460e7960f930e3912b06c7591cbd582e0488e54ac13161c21956078dee1be472c8e4f06022332a83c64d076a13dc212546b842a0acc11d8a870f9b4a748464657a23e074c3e646518cae19428a2c46d11e144fe1c1809503953d567aa8e27089640627aac43f088a38ea78acf5513fb27f4a3585b10b56283a75cc5a90b5e30a2731c5830b0a438a567c0e7227d2aae0b3816d02de3ae2525c0dd2289291e52382b70566399a523ce63056a3c524e4c0df01c23cba4e2cacf2a0d26b64d689c51496049452349c5823e048455549ad939226b409389c496bf08dc5af55c79c0e3bba261c4c31df2130472c44c3898612f472b51eb81c247acae355ff9a5233d469195ff19b5581627785e9088e1472780c4f11e0158066c18d6d0c9a34f2affc57b1b8557ee02a840e91870354461413b809604ea79ac04f0e5a1cbc79a55f980a604ea79ac3bf1e69571e25e95c6a3631cb4397801d236145d617c87909e030384230851d22ea01c26b7cf010c8619146b74f019a7e190469b4af59b86326a542c4d1235d295e0278f008dbf0bd436f49bd937a2a140928a56956b2bd455a823716d957d607a95789b1305b46c450d182fa4342af6c381026d579e225843f1c51578e22a9022abc34ad420353438bf64d0aa02c54b2809567e1308288aac705f499443d78e6e0f5aaaac53d0b1e159a0d0c53f0242159a062c1a1018955461fc923a9f4f1b2c7d354c7892a531c2dd4ecf856e0ad476755398d9a416a991c7230e4e19ba883c089099539d640c95509be31cf40a293229b2317ec6c7c543270d24de33d8451126d05ee0b68f0c82f305e40bd9106811739d40454d8d9b1e37c46c682b31b2137c615a82b71be153de1598e4e9c13392430e8e529bdf0de41b94d8f9b1e37bc15c8e089bbb1cfc3058ddca5331b2494c523da57648f427254ed805600a419e548b8d9218d2a08c543092a538445a86a4a7df0ffca08929ea7db57b42e44fb587063ed2126c6cb080a09329f5c29f06f6133c17193e581da02929b0c609048a4a7a986c69b20f54bae3af875d16dd46d665a91b51af5492e2f09560a4571d84519522189163e328bcd179163927663978b3f13b231027b6c44b08ae3db2909c4a70d75) (q (ReplayFast.packedGroup 6 0x161c72181d1120a394407088e7262639343d88e449b47054472c800f1c8e141c21985871c8607442bc95290c7e13c472f964b120b0d2c482878a82a3003c72385070866161c72181d10af254a431f806303d603d46d18e5f0eb239441a580d102a20c243d58e4d1cf343dc5d94da3801e391c72181d121e9296600789031c8d09ee2308e5a83d7396c8768e4b04f639640f68e5103d6390c1a581e11c8e079c97180e10bd2059452c490382ca396a070c0e101ca58ba13dc9031c9e09ec1418d849207240c72e827b1b0a003c72390ed1c96073417580e31b4610f423984791cb639547298645076a575cb3587e1108607ac210857b1c85368e06680bf2bfa43b472582eb1206397413d8d850196418403d93031c12242c00e801f005e39241098da304aa1f643e9823d05620acc72682a90d8a139c35b86b91cbe519c37c8c869b4718fc32290631ca9240e13d82871b0909eeb38827b03d6390a13dd60521da392c1a582f71b463974481910b1c8e0374903923704f5240e3d590f721da392c1a58da31cba07347cb890301be09ee724827b1c9d368e8768e4b1b46037472381dd03b6077c7218e451ca20d2cb02910b1cf21eac840800721ee1dfcb0d863f0f1559c60f68e50acdf43fc8b5517585f245d2b36c4cd0a65368e8768e4b039a07ac0f681e11c86368c728566b817243b4725864504ae07ac0f68e430696394290fc2af09720d5490f4da39b46391ab27d2ff1b0943b6a7b960521d9590e07180df2c5f391c0078d84a1db09c413990ed1cb920b6177882cac4f037c8b4561b80de01d4070845d08a2396472990651ca9442e0ee81db1c86442c72250ed83da07848768e46ac13365c72956059cb64bfc0b781dd1c8d53de1388d84a7b709ac72753c188ca396a907c2731cb943b613590ed1cbe032c72791e19b0a394417680dd04ca392401a89c705620acc7268223208e40ec1548e550c7e1adc3008e56a1db361406e8e5104d6393c37c88d50ffa09948a391691c9120b637c831c8a2f01a406892e705ce0c2c1808e4d1c96393c040821723c2095406f93c10fc243b44168463241e396435196271cad1076284843a8073114405c80af05ce019c1dc93db0c7e40ec13085171c9a009c72482e9006a393c0398779107210742bc81e91c8600e490641e983d2055a9edc0af0c0200d47f653a7815e0b9c07d9193119a13fc27c8e551cbe395c320826d1b0a098cb218e48a73f098c724534981ee46ca36cc4ef006a118c9c6878310ce1e044568779109a20e4070850b1cbe1bdc32092d50a361a448c183b50992215445786d90dc20bd493c5273861a142437943919ca60ed49cf42f184da09d472787f91cb9003e1388e5b274e018c0078e5905e23934184926085e3392c1438e5d0722395432293a7001e39649ed8e5308b203c403182f101960c3c72892730cee390c3f088431b2e15e40ad5273869646643f088430af6365a1c8c00f1cb211cca7b42f19c9613fc1c8956c801f4f6c9d38e4b050e39740788063001e395428493491c9a0bc40688391a366077c0ed8e431ca239141a5839085e34e9c72582871cba0c0c72780e70e0a09f410b82f11ca639247048041056658d4939823ca9ef392c9d393491c9a085c1438e5d27b603c4981807b1c92382400f802f142a18fc33b87d90fa608f414194f6a74f4e9c9edce5b00920a1c72e80f100f641842378e59001e39529d3c2871cba392c72f8e5327b6396c22c827d274d4f6e1438e5d0df258f29d3ce491c1257629a4c50901e2018c1849308a3c319143218e5523c2397a87ec3051c9a020417f8e4f061a397c02e82e701ce13c437f93489d13397c37f84f101ce18fc17380cf0af210bc7448e4300ba07640058e4b060a3934b0d931a8017076402e834b001644bc8a1914b00220962005c00b001a4f6a847c6ff01ce0b9c18583071c963934b178e490cee423cb1a4e8988625822483c081042e4f0246ec2e705fe0c047258e51042e0d2c12c87a9274d172e72f80cf018213c427b84f51cb2395472b8431085e23743058da50b9614da46ec5db21350bce3358e550cb6397406980c3017e03041798d8501ea03c4b298e591c8e393c38282e905660c6440188672c090bce10a822f0cd6395432d8e5d0c7e034c061803508a201cc30087790ef61e0472b914d05e61f4c4008e4f05d20acc14a823d06321a847048705077e396426684b285e703ec72c82f309de13c472a866b1cbd0bce07b8e4701f6396406980350c7e02044838e551d1215e446e82f32cd5237602d88dd1126390c0e781e31c89241e07b8e4701f6396401a865f1cba118c9c6863f0ef21e0c884886721fa392c335865f1cbe397437b89071cb543f610a82f104a9398e87e8072807303cc6c280f71c8e03ec72c80d3018259b472580392cde098201cc0d301e6361407d8e5901ee391cb368e4b018200e472a8e6304c100e607b8e4701e636140b181d10102016c07d8e5901a6112c01c8779228e224cb27966b85ea59aa731c0d301e6361407d8e5901ee391cb368e4b0056030c65c8e63087559be65c84ed09de395c72a8e632bb559b6040816303a20bc446e8f9709e259aeb068e50acd3058cb33c1551c85599617482b3138d598e8c78d84acc320e4823903b1caa18fc32d842308a23972b2fc43d01a6396497c80f51c8e) (ReplayFast.packedGroup 6 0x1ee446088e70dc63934350921ea137113472a88b71cae043c088863f213511363b68e5f004207ac35a80d101a619b4728826d1c96043c72280b50c9a13dc22648b78eda397c01081eb0d6a0344069866d1ca209b4725810f1c8a02d427a88b71caa1934226d5a71c8e073c22655a781a6003c97c91adac2e16cc6c248b78eda397c27a802103d61ad406880d30cda39441368e4b00be043c7228113022202d40148cb9235a10ec219863f0e7e10f4395860b0ca63974b0390a30dc2073c45f8e4722964d2412a88b71c9d46b60878111213d113622695d68edb19b4b2546b5a35a13ac1368e4b021e391405a86b5039e391c285850709fa003c72f8e551cb2361432696170ecd1ad6275826d1c96017c0878e4500fe02d43cc912f21ee44b42858e5f0d6a140427c8e551cb21934b1884eb2c2e107a35ac10f1c8a01fc05a84eb04da392c02f850b1cbe44bc896866d1ca2395c2838e550c9a0ee4226841e8cdb1db428595a70f721db49fd810f1c8a0e141368e4b022604440138cb90d6a18fc9218e551d4219b47264ea183ae02d407f8029042e0d644738677030a13cc3ec85b71cae44dc25c86a1052d19b6372866c8d6b00a43b693fb021e391405a81d704da392c08881132b86569c4148385004e1ad43368e4d06b20e3235ac05f19721a843a9872b0d6a3a8472655c39972574c72a95c309e6395aae9c5870839569e3b693fb021e39140eb826d1c96017c03f8113022202d465c87972b4e13bc2768e551cae161c92195daab4f00a408881130eda1dfc0878e4503ae01fc05a826d1c96017c9fd8797004207ac27580d10fba0e140138cb92b4e39542798e572b8618fc33b8e4d0d6e19b2ae1c6f30d671acc3a9872aab4f32e4921965f14294fee01081eb01a6038406884ff1cb11db601081eb0eda195606980e10caa03423b6ce5f021e39140eb826d1c96017c03f80b50eda4e9c897912d2bd615e42c38e550c9a574c21253a78222043c27b84f51caa395c84dd09f2bb51db639f863f1cbe043c72281d7070a09b4725805f0226044405a802719721cac305866d1c9a085c1ac876d052e1a8c72b88e70f2704440878029004207ac27584f109ee12cc72c8e5520a2427c8ff476d80fe02d407f87e9226e1ee43c9818509ee13d42db8e552136395a336c2af27760aa2332c4f705e236148c7844b04de1db43208e5c84db044c0888027197209841368e5508471994336872a84db044c088802704c2043c72280b5084609b48d6c0e10cab13f472c426d84e209b46c244239972044c088802704c2198c72f802103d603442118d8505e203d472c4423804207ac06880d3022604440138261021e391405a826d9972198c72f84f70c7e01fc0f5815b0e861cac32a8e5d08a258443b640b5804e32e417393fb235a397c13080b51c8604440898662816b0b9c01081eb04da46b472f802727f6098437380d10cb6397431f93a71caa02e405a80ff2b4e570c1388d8508a258140a281630846391c42182650f06591c7245605ac6e0532ae1d63702a5569e173802103d609b48d68e5f004e4fec13086e701a2196c72e863f274e395405c80af0f5a4204421877f2a9a1124b1b8422aa9b396497c80f51c8e36140b1845122d54e9e9fd939f235a397a9cfc027131146b69fd82ef27b50bce01080f5235909b69fd82e7004207ac1798e5f05ea0bbc7268e4f11220b14724826f064e09b472e80d11b0a4e9c72c86d906ef141c72a42f3a7f60b9c01382610dde4fec1738021004e07ac0688377055e39341748e4f0de60bcc9cf437785ce00849fd8029003632e4a2583770de6198e331954c86ef00a4010801b28964fec08b8759277622441bb53fb9c964ee617b8e5105f25832989c50b1cbd465e17c8e5f03d613fc8cb52e39cb605bc91bc3a71c8d442e0f581569e5b11c48ff4f0189e213dc72c88cd1ca9382672482691cb92b3e27882fb225d1616326841e80ef210c72980471caa13bcad393b91c8615e4af540479ca617a402384751c12361472f803702de1bfc7804047878a1404034843d0bd2038428681eb1cba122438296390a3e13c425d8e5f235e419c03b86a10d6e1ab491385c31c923934023841d0dd2442a023c0470e0a32e42c282211312093c72582b1042e2b3a704c5e903de0384286850900d20c4c23a865924623614729816f2afe1dfc3e7961d03f91466070850d1cae130c276851880ef01a4704847503de143418980769c1307bc28680690626382403bd61d00ed382672e822f087a01a42378e531c123cb4728807924193cb638285e901c2143446a87fd0ffe200c45587cf10ce1a449fd851f0c7e390c79684c280ef36140b78076a21701e406850f58a1207ac1819652a1db1914b2b50638606455241ac0dd02de01c23eac7e12212210c3bc841f001201d213cce5d0db239220a8d65702a20f1472b83bd1ca60ecc8318e5909c6130c2768e5908aa03840078e471cb617a428c8863106a1f5472482791c9e1c145e2506382a2007c6d1c0f500f50546283800f1c8e018c0f59529086615e42c38e5b1c860544725866b0cbe397c72e8da30f62396407a95c28f6313c43d84da383d60b9c17790628f63074402e80e10bd21bdc22f88610a3905466d181511cb2141c0078e4703d61ec417382eb20c7594c72747b1aa5218fc28384330af2))) (q (ReplayFast.packedGroup 6 0x43c72184751cb213c472f88b71c9614661a5964a88eb00a427580ff016e043c72187790f4605342bc843300e207ac2388e5b1cba096472784750a5a17949568dc90b16165450c44758f0220043bc9109016213ac12b84751c9619ac4168e5e88eb095c31f8071021e390c01081eb069619dc226ce5125ce393212cc10f1c8600840f5844c84af043c72180ff0052141c21d84350af2096472c84731b0a4bfc12b80b70162053487f88e484af096472c850700e2043c721802103d6095c727844da43603ec72891930696392a12bc0290a0e10d412c8e5908e636142388e5d021e390c01081eb2c86095c0e881d91c8e394497c920d0a2e397a12cc0290a0e10d421e810f1c86008428680e104b2361497f844d016e07440ec81d51c8e39447228de71c9e5964726847508da394cabf878310ce593428d84bb2742130a23acd8501c210f472e916b0f02200452f444d8052141c21d810f04b2361497f80e1086a10f42bc8e4301fe59bc0a642598052141c21d8e5b086a10f42bc810f1c8602d407f800f08ea11bc52c8e471cba394c0e885e90f62053472f87ad21ea219c72780470a31095e0148507086a10f421d8579021e390c05a80ff04ae053441e90810006565a12bc10f25fd053e2a08e4280e3141c00d825700e239640a78da31b09053e12c8e4f2c8600a412b84350c7e10cc08780b51cb64bfc0a790810efe55f4725865f23f2397212cc0711cb200a412b8435086600840f5844d01f6233483191950b9501c60148257086a18fc219810f1c8602d40708e5b0fbe36143d4814f25fe118472787ab21021ad487b877f1c9601c400382588fbf003c0a881651c8d1ea601482570866396c087814f21024bfc230877f1311095e087843d04ae42043bf87df1b0a1ea472586b51c9e4bfc4c4d64322d523b6ad68e5c91cb11c423592ff1cba449c72948b7804e13c44c48e5e8d6b07ac22682ff1e021ad23d4c7df1b0a095c840877f0f5643dc21e80b50f6e1ea472780b108991f7e12b87ad10ce10f4007847308de391c72c8e531cb617a428c80771c9e113487a963e8f5310f405a87a900e51edeacc87a9800e094a12bc10f1c8600a40f58cb90fbe39443d480b703a207547238e45001e045408b8d850f6e392c0a7843b04ae490c72c92f91cbe11c428b8e5c829f043c72180ff0af24bfc0a74257889a393c05a8029197210ec31f924304ae397c3f086ff2c3d1ede056830b0f6d1ea60878e4301fe1ea23efc10f1c8603fc0ec87a98296150652c964e889b043c721805d016a03fc01487df06060bfc18082fd1cbe392c7288e4d03b20204226912f01c239643d484711cba190c5d990f708e61eac6c292ff0a811ea621984350af218fc9cd87a917651f7e0878e43016a03fc014802103d632e406888cd2ca6034c07b8e591b0a391c0b181d102964254840807f00061dfc7228071022a045c21e846311ca39723dbc02103d603440878e4301fe00a465c81d103aa391c722800f24c604546c28423087610d42bc843d25fe473c8b547b584d6392a35ad39f1cbd11363d3914b02a647c45d9426da5fe45aa133c7b72296085c089c34b04a5043e01482671cbe044c08795d31ca9043e13682671cbe0c34725844d0612393410b80b50606393c12a86451cba0c3c728810f1c8a0d64b21827f0fc63922226c26d04ce397c1868e4b00be043c722830f1ca20c247268359042e0c0c72796430d6a033c03f80b501fe00a43ec914b226e1ed48978297030a13cc350844c822709b41338e5f061a392c1848e4d042e0c0c7279643061e3944067810f1c8a044c08880b5197218fc9218e551d421f7c12a426784da099c72782fd05fe393472588b70fb223b431f867691db22dc3ec826d04ce393c17f8e4b05fa393410b960b04da043c08880cf0052427c21d48b7821e391413682671c9e0c0472882fd1c9a0d6417f8e4b042e1ad406780b501fe00a489b87b5052e061435086a3089b16dc25c8e5684cf113472582671b0a016c0878e4504da0c2c72883051c9a0d64b2186b500fe02d412f93a70f322004b2187e3105a3822133c10f1c8a09b42268e4b061639441828e4d06b2590c3f182671c911ee6b21864d27ea564a3c9d3c11cb91db63c8917b22ea18fc01b8e5d2462394a226c1eb089a13dcb108e54889b017cb2186b504da043c722807f0226044405a802900361e6440090f7089a39443b68d85001e391c46a86f90dfe39744768e588edb1ad402f810f1c8a01fc05a912f04da033c014876d1caa5854b19476d8b0e10ec219863f087a1e42226d643019e030418383691c9a397410b8287012236142268e548d6b09b406780c1021e39140898111016a00a401080ad016e073c0eb8e471ca24834007830b1cbe3614725844d1caa19b6b0a85b2889b07ac65c85170b0e397483e843a84db044c0888029004207ac65c826d1c961ad406880d30eda397c45b8e57089a39543c98e4701f24d24727866d0b0e10ec219843d2c4641f472e466d804207ac35a80d10f26391c97c876d1cbe4d2472786ff09e2034c3368e5104da392c0878e4500fe426c0fc4793889a395445b8e570eda397c13680290f7213c49d387931cb2182c2c38f2d14f11ee60878e45039e426c45b8e570eda397c01081eb0d6a0344069826d1c96017c03f80b501fe00a401387970f32) (q (ReplayFast.packedGroup 6 0x53472c92f9237203d47238e4f1b0a058c0a4414d82a60544179814d1c9601c472a810f1c8602d41338e4703a236dc04890ed1b09099e0388e552c2e096472f800f1b0a043c72180b500ba0bcc0a9815103f209bc8c6425982a6008400a8e4504b2393c8dc8e5900e239540a68e4b0c9a0544179810f1c8602d404881d11c8e003c8d6425980e239540a68e4b0c9a054c0a882f3021e390c05a802101220744723800f24c23614b168e5882a70bcc0a68e4b00e239540878e43016a099c0a982791cbe19340058e5106020c1c7278e4d211e19dc72c87e110864c5ca838e5720be394a0a9c0cf05e6053472580711caa043c72180ff015a0384b218e591c9e096418182fd02a6397c72687ab0c9a39e213cc2f3029a392c0878e43016a03fc18783091ca239340ec834b2341099e179814d1c960054722810f1c8602d407f85c71cae020c13382791cbe0c3c72881d9231509e613380151c8a171c72b85b705e6053472580711caa043c72180b50c9a002c2508e510d460c1c7264267819e0bcc0878e4301fe02b407096431cb2393c12c830305fa054c72f8e4d0f4a213c13c414d84ce0c14726830d1cbe020405a82ff1c9e590c0878e4300ba0c2c72881d90f36214c13c88930f921e64415912f0f4e033c07f81eb029a391c17888c929ed0bc60ec85790bca179c0fe8145071d09e600a8e4500e239542db85c711a2395a0a6c10f1c8601c472a9637001e361413382ff1c9e590c0878e43061639440ec83051c9a020405a814c84cf00547228117022a009c65c82671cbe198c130426f83b2592a133c2f304ce05440388e55021e390c1788d851b6e391c1788d8500e23954010918f04c609bc13c930a85e701c472a810f2c6e390a178c07105e23952133c15100e239540878e43004207ac72c926109fa391c06881d101ea36140b19637002a39140388e55021e390c05a80ff107a1e5404184451cae394c2e3905e83f300547228029004e02040418e4d03f2395a12bc64d012107e628286b7055e064c25c414d81fe4bfc41e4091a4ea575421240158122005472f814d1c96043c72181d500fe01c472a80b501fe00840f5830327f607e4068965301ee03ec6c28e471cb2058c2778519212907e600a9312830b0e843a84091821e390c0a68e4b01220d2c72880152c1902467278091029a392c0388e55021e390c01081eb030a39440fc84eb09de58a406892f91b0a231c72341f99c9e590c0fc41858122590c0a68e4b03f201c472a810f1c8600840f584eb09de034472c80f525f236149038e468123590c00a8e5f029a392c0878e4303aa01c472a80b501fe00a4067830f06123944726834b06b2099c0fc818509e616dc72b86ed097100560a68e4b021e390c0ea80711caa02d432684f7002a0244727964304ae0d2c23a8e50812300540388e55029a392c326810f1c860bf4726963711b900560a880711caa13dc0a68e4b0c9a043c72181d500fe017405a87990f3643dc421825705e6393c3dc80911b0a00540038425028a4442179c10f1c86053472580711caa13dc0ea80b500fe01743cc90f70c9a09dc9db8e4884af01c472a84f7021e390c0ea80b500fe0534725864d11d1054601081eb0ca90536013814d02a2590c72782ff04c105460a68257021e390c0ea807f00e2395405a81511cbe09cc1388e5d1b0a19048b94151829a009c0a8425780e2395401384f71cbe05461868260829b05dc087807102a209cc0a6415185e639640bb81510616095c0878e4303aa01c472a80ff004207ac32d84ff2ada39740688e472a9a03d43bc8d850f46058cb0242f382ee05441858257021e390c0ea807f00e2395405a86652c19095e038810f2c864fec727826f029905460a8920e83f301c472a810f1c8601fc0ea80ff016a58dc8a1415182ee01c472a810f1c8600840f5867b029a0c340a884eb09de034472c92f901f603d47238e4f1b0a058c8f04151821e01c40bb867b029a0c349fd863f021e390c0ea807f00e2395405a827122e636120a6d557264619bc392811880e3043c721805d016a32e412b863f02a201c4725866b0cbe397c72e814d1c8a01fc0ea81f90f3223041358e4f0df21b820fcc25700e2392c12f802103d6034c07080d109f639620a6c115022e108a038c071021e390c1a5814d1ca2074491b414d821e390c038834b1ca251ac0878e4300e20d2c72882f31b0a054412b863f016a03fc014964303f214241d38e4702c655f4840814d0af210cc21e8369a47e1e420fcc0b52c86054412b863f11ce39340878e4300e20d2c72884751cbe0da472e81f904ae19743298e5f0052006c010802719721bfc72c8f2d0aae3e3cb2a8dd883f3590c0fc831d001a384c3fe447586020c1c7278e4d2c86239a179c071021e390c35a854103d6095c0a8810f1c86003c72381d108ea0bcc72c80e10c7e32e4141827d050e393c7248e5d27ea0da403f8e5f1c8a199c33090d288eb18fc180825f060e393c7258e4d2c86241a0a8c4751b0a01c40878e430a36054435ace51069615061388e4a82a311d46c284eb04ae00a401081eb02a20344973830f0b96397c82e965a82a301e40a8451b88ea36140078e47021e240c7214475821e4bfc23a80b1016e13ac12b863f021e390c05a80ff005245ac21e84330af20534840957d1c96197c3c9447580e2) (ReplayFast.packedGroup 6 0xac4448429185d258d2009c0131c9d098e23b966c829758543b340ad88964e32009c013015904aeb348e4680271ed400981eb0c86191472f8e5506060b7a059c0351cc5004e05983a5001e36140338e4b00ca004c72882f704b102ce0598e5f001e36140f5812b1c960a448ca80d11c9a052c33b91090ef20bfc00793c11b0904ae0078d85002a07ac8c985071caa098c724812b001e361401a86011cae13e436c8e5885ff45ac0a692fe85230be40078d8509d60a441bb84510ecd0a460078d85002a07ac095c155002502ce0f5830320ed011e2c38e42801f58f413e812b1cbe018c0238e5901ea07ac05984fb01a239242a082871cba1be41739643001e391c321821304aa42448a582b30ffa393446a83071ca104ae03180471cb203d40f580b309f60344b218313002a0c34184830f1c963934728827d1c9204ac3f1829101ff0d2cb3340b3808e396407a800f1c8e018c0f58e55016603fc72f84ff01a20c34184830f1c963934728867722961ff46c3959281ff39540238e59050e397437c827d20c20e42059c0f5050e397403181eb0c8a19047258e5f061a4552023c541050e397400a81eb008e390c17f80b301fe3952059c2eb09de1124322963910c644b48a59210808f0bacb2182871cba003c72381d1008e395427784490c4d011e17f8e5b0166003c72381d1050e3974382964300c6117c3ef807908de0c0427884ed1cbe395c90680471ca257a4432430185d6017c1e940b3801e391c0e882eb00be590c1438e5d010602cc0068e57078a140472d845f02ca58e44318861229615e48f7825485ff003c72385e91cb5099e72a8e4b0a16397cb1687f92cae3612113ce4f0e0a590c28485011cbe395c130821b0446392497a8e4c81c309ac72d84610a0e019c02d81eb1c9e089c21d85871c864bfc4c4914701c2099c06840e181c20c2c182830d1ca2393472f81d901022b3a113c3bd1ca600dc1e28e571cb6118428380e100e647ac38286ff1cba397c186822684cf00540f58e4f04ce099472480d320760bceb328e4c85e300540f585790af6590213cd643002a07ac8a3916b04cf055497f40779ca600dc230850d00d659348f58e5700ee122495d40778f06219c17596430a024aecaed923100ee391c2c3961304b3390c0ec9100844f1e0c4338779105e13b49188e531c0e0edc8d1849d2b1a397a10cc44f08b6395472984fb246107e6302863a82a3196491888f10de61a7c1e486c30c7502c672e80ad1c9e02c47239643050e09fc6c28e491cb605bc8b4877f0f9e0544b25415397ca395a0a8c16f03a617ac0fe40b19cb603e4b2184ff02a207e47268779229a054c725830d016107e60078d8509fe00540fc916b22c64bfa0fcc45b089e394c72a86592461054e00a91092332458c721834b2c2505460078d8501f213fc0f5830911fa46cc03480251c86395472d92ff0af645ac8cf95a11cae2f9435b863f2bee5822058c1eb00ce196cad182690de6393472486a1052902be1de9144815b0a1472e4013ac86393c0708e5903d601ac0a588cd1caa390cb1b92ff1c86590c72780e11cb207ac035814b119a395422880b1015a02bc8d580671c961914009883f083d052e6c296431c9e02c400a81eb06060bfc17e8e5f1c96393432186770fc2210c0a58e5508a239a43ea857902ae4bfa0a5cd850296053600a81eb02a9052e72192ff2c86393c17f8e4b060239441a583031cbe190c17e8e4d0cee44243bc87dd2102038472c80ad120a052c2bc800500ea10f422e88f31ca505260ce8e44822f114496a411583d6019cad18e4d0ef221340689193061a393c72f86f909ea1b7a02bc4711cba11ac7298d8500d200540f58e4b232e015c72f89b71c9e497c3bc91090eb2394408a8e4711fa39348cc834b22c6390a08ad643002a07ac0e9910101ff161c0ab405780ae395c04180691c96465c6c2846b1ca611c421e84fb0a1a07ac27a80ff01a2034c97c876d1c8e07440e7960f1c8503fe72e8e4b0c8613d41db80831b0a00dc0f580c10a2e394407f8e4d05fa393cb21876d021f0764b088e4281ff07ac10b86770d461f648849137109e1de414b88d300ea0d541ac85b725fe43bc722405780d2392c8cb8d8508d6394c238848b00ae397c07f810f0646393a087ce5d1c96190c6c283132c86497c37c82890ef21e041179109109a200433b82550632086416087ed115e1aac36d40ff88d6394c01b84711cba10f427d806903d60344466905101a6393c8d780730d421de442686dc80af0f14034919708e239742358e531b0a13ec00a81eb197226dc02b8e4f24be1de48a6910901fe414425891af27261a8435b8e4d042e19dc14b863f06aa10742a98741234e088419e40ff9b0a11c472e846b1ca607ac03489b71c9e497c3bc9109061e0c247288e4d0cee466431f834b2ba6390a02bc3c500d226dc235847109f60a2402b830d0cd600b4828841d044e089453a91a680e3391c6c2816300e2592c05880b700ce02d67cb8e4a80e307ac4db8e471b0a393c05a8e4b0eb236140388163016202e48f082651cba392432d89c72076592205ad2072c9501c6186830f1c96481c7284015997200a40388e55002a391408a8117016a13ac27b84f31cbe395c2e386b3097102d600a8e45021e390c05a80ff004207ac179815304b2397c0fc850b01a2)))) (q (q (ReplayFast.packedGroup 6 0x9fc7244047808e00548854149808e002c72c80911caa003c6c280132c8605048b58e53087a01de1de8432808f002c72c80911caa01a40078d8500260454725964303d6011c72892e71c9a01dc31f867722121de472d92e323ed01de0238e510016396408780911caa01a40078d8500260454725964303d605249068e5b25fe397c230851722d639749188076829302442c38e54808f03fc0488e5503b2011a07fc00b1cb2043c0488e5500d2004c08a8e4b05d6003c6c29643002a07ac0a58e4d0292394c01b8457028245ec3bc8083001a442472b82530a024b9c07f8e508293052c726800b1cb2043c0488e5500d2004c08a8e4b05d6003c6c2964300b607ac1de8149225e020c72b850125ce034472883091cbe054c31f8e89247e10f483d4153812239540418e570a0204547259231133a190c72e4149829639340058e5901223954034801303d605240a9843525ce03442198e5106123a220a9c09106ed052e0058e59021e024472a8013022a392c175800f1b0a590c02d808111ce4c6c897863f1182451c0a08e53077a052495d8a151cae397c35192088293003c6c28013087a09e20a0c03708ae4e32005c10f012239540348013022a392c175800f1b0a590c02d81eb09f6002c05880d1061239340408141225e239c8a3863f24be419472941418016024472a806909f607ac068830f1ca2075cb0c8e448017024472a84fb00d2003c6c28013022a392cb2181eb0296055c0a992e71c9a052431f90651ca600dc0058851228e452c03781412331002e0a580911caa13ec0a4863f086a0ecc0058e571cbe07ac034815702a64b9c72686a3021e127425d853282ff074472341498016395c72f80911caa13ec0f580690296055c0a992e71c9a1a8c08a8e4b042e043c00982eb002a19dc3ec9137109e0a5c1aa85330976127c2db817f0291055e0058e570106024472a84fb021e01a400981151c960bacb2181eb02ae239c113844c82af004c08a8e4b05d6590c0058e570106003c6c2810f1cbe024472a84fb0eda055c72e863f0432396a113c10f0026045472582eb2c8600540f580ff11d1055e0a5800b1cae397c0488e5509f6043c00981151c960bac0078d852c86016c0f586f90c86145c85181539ca2074c8378e468297397c0488e55021e004c08a8e4b05d6003c6c2843d08e209e472e88bf0df2190c370400b9cbe024472a8013022a392c175800f1b0a590c0a58e510016576c2c38258801704540f580911caa004c72f814b1ca2392c175800f1b0a590c00a863f001610bc0ab82588017397c0a58e510122395483d810f0026590c08a8e4b05d615e4005814d1c85052e0488e5509f6043c034800f1b0a004c08a8e4b03d64b9c28b8e4d1cba11c495d863f04c619dc7299109006e1de4acc845b1cb5043e0488e5500d2004c08a8e4b05d6003c6c2964303d613ac0a6825925fe39449738e4d02a63964087814b1cbe419427a8e531cae00dc95d806f08e21de472e91090c8619da0a9c013022a392c1759643001e36140a682591ca2024472a806909e2483472f414b83d6024472a8069021e397c27a8e57223a13ac00981151c960bacb21800f1b0a053412c8e5125ce393431f85cb0cee41ec884877911c9043e00981151c960bacb21800f1b0a053412c8e5101223954034920c812300540f5810f016e054c048857902ad043e08a8e4b021e3964113801305d6003c6c296430295050600a81eb0282599a113c64d04bd02460a98065012213cc1138e568123043c72c8013022a392c17596430122095c12fc6450162397a113c10f1cb2003c6c281eb223a58540878e590026045472582eb001e3614b2185b31cbe02c418486451c9a19dc3f0910910861de421080092b31054e0878e5900260454725800f1b0a390c0a9863f044e397c05884512c6e592c1a5878b0fba4424840877927360014acc4227801e361400981151c960bacb21866c82a7390c00981151c960bac0078d852c86016c0a98e5f0c9a13dc12b899d11d623a44498007028a448a0a9c10f1cb2004c08a8e4b05d6003c6c296430162191422888e31cae2f94726867722121de4136410f8826004c08a8e4b05d6003c6c2964303d658b4133844b09de397c3b3863f021e393418480d100ca390c13782270106054a113c05b112644bc8bd918d0ef2452c003916b028a094a087c1151c96003c6c280132c5a397cb2581151c96085c04084ef001e3614225801305d6590c02d801503d6043c897918d229615e4129834b2c8104560098313001e3614113830d1cbe0b7c72c8115231e395208ac27305fe089c00982df1cb20c1472682e72c86003c6c28e5d08c606e412f8e492576045217fc227061a397c00982df1cb20c2c728800f1b0a00540f582ff1caa038431f842f02ae390c0ec90fc85ff0c4c0079662837300d415981b900e50b7e11383051c9a0c3472f80132c86003c6c282731cba1be41328e4924920a4435086a30ffa395c8a395f724be394a08ac21b0026003c6c28227060a39341868e5f019e019c00a8e570d46045492f8e5300aa00b41de83c31caa1b04228864104be2fb2113c2271cb2019c0f591a8844f019c009831303d609cc72e80d105be089c72a87f926250b7e72e83770c7e003c6c280130e0a590c3fc8e5f0a0a1b9c72b91831082200452f831f1c9a) (q (ReplayFast.packedGroup 6 0xcf2212d4f5179e0f6c5fc442182c605946cc434982c60d2220ec1950c2a42f400e8132859717dc39c8714847f0cc411f406f8c0a01c436481f9222e087402682cb00dd104e1fa890a87a719fc4b841a78a06069a1e4cee91dce3afc6d98ec9240e3b5a007c4f5001d0f1602990b108190f0e0428a471e260ae47924391a48210ca1c7c027005651c494c840c871726f41c58121024e277a1c5ca13023e2c5a1bbc0eb01510c9e0938f6a8603038c1ac87e285ff071c02581c485e74994ad042f1851e4d4a171c3df29890b7e31a92270c0e454215dc109032d0a5e08481db032d09ee075804b014909e608f817129a24d32137c6bf05c614143f5400d801a252c133868d0d0e321a133c94b04ce323a136c6c527cd09a638b93fc84cf185c4a58f6684c700ac15382ad061217fa12fc6c7053e0dec171425994aa1d2212bd573281644ac9b6946c84a70f7c30f42278c061a5ca49421b85160d7210cc327051107ae1c181c4834f0efc25c41958052007c099417f82fe04840928a5a82ff2a2408f8b1a82972bc45718515159504b6096814b0b5216bc60c4157945a30aa0a9c503261100460088e9b1d0e0acc749414f9552047c59f414b825a052c627414d8a4e13a20a5c12d0b463082095c12b146628642c58a248293079c0ce412b8256286c507412b8b423d4a08ac72d27c1043e7aa84571c5d03fe30586050d3d03de366853281c3125426289188173049c9e8856c816f0aec8e4833e816b0fcc2bb40b18d9618ea056c58f23a90246363829f0d7d01c6255922880df028c06080ef0a720aa2036c6c50d9a032202bc0ef0145011e366952a80731b2c12495b8802b069c524401387020ec2008c0111fa60adc7d2401185720ad47cf400f876e4bb2006c90d1c3a24b45fb400b894e0016362925c8007000c0088e4b000a394417693da800b0044725826b0022392c0a68e43001e36140068e4702c6000c05c800b01a6393c07e82ef05d2001472f8e4d1caa02c481d80390cf618fc3348e5724b64f0cb154011a772000a006c003001603dc72782e91c9a0bbc72f82eb1c9602e40078d85000a395400687792cc20bc472d400d801603dc72780051caa000c1758e4b2c8e3fb2002c00305d239341778e5f05d6411c7254003829a002c069800f1b0a000c00292f909e2004c72f8e4b04b2592a002c003001e005400580fd001a395c72380111caa05347218d85008e392c00287790f46442402b907b257615e431f9531119100360a68e43001e13d400640059c8e011c725814d1c86003c6c28163002a002c07e800300223954069806f021e23940028e5320ca23cc31f85792afa420446440479fda0534721800f1b0a058c00a8e4f0016034c8b482f30f0220043bc884d002a393c00180111caa002c069903b208e18fc32f8e5f1cba1be418c82b111221a8436d4015800602dc0a68e430016034c060800f1b0a07ac07d80f71e0239647238e5f0026058c72587591f2e3942009c0111caa003c6c284f11cbe19ac0704011829a390c005800f09de13dc72c92f9001b01c472f4003808e0534721806d02fe002c036814d1c860754722800d0006392c00980111c9e034c0078d85002a024472696651fd90246103930e80db00340018e4b00260044727800b01a6003c6c2805b222200bc01b8035022a394a009c00b002a32e4040807f1c9a3914111836b261e4b3c7ad86c7074644fa001c14d001e361497f800d029a390c00580d30026393c001877f0f020e9c3e788011c8e0c740e890f08007002c069800f1b0a01bc048800300d90246005814d1c86074472392f901a6003c6c2827b22d501b60098e4f029a390c00580d30186003c6c2805b112644bc888870b0ef2452c003857922d6095421e841b0c7e10e472a4013874a0032008c14d1c86002c07b8e4703a203ec72c80d3001e361402d88930ef2004a006c14d1c86002c069800f1b0a39440ec800d1c9e03dc7238163016a4f6c006c00b01a6003c6c2805b029a390c72881d9001a44bc8a587a711261f243bc80c3021e394c0488e4b06963e5c47487b7022603fc31f806d002202b49cd8e550af247ca048c14d1c8639440ec800f1b0a016c00580d3001a224c3bc810f1ca602440178035022b392410d800b018202f40078d85002a098431f802d1fae0ef472b82691caa238c72e4091829a390c72881d9001e361402d800b01a600344498779021e394c00a81eb222259a472392f904ca0244724410f801e361401b8114801b39440a68e43001602f400a80810106000c0068e4d1cae043c724821d2b66394c08a87792212044c1328e4a822b002c069800f1b0a00540f5814100de4be4095410f829a394400580d3001e361408782591c95043e0058e51021e391c97c800f1b0a000c06982731cba1c14231877c821f003c6c2807f1c8a000c0a68e4303b2002c069801503d6058c8a09169033e1de40ca882506aa0e32048c00f1b0a002c06980c300e6591c04840ff829a390c0ec800b01a6003c6c2805b002a07ac72c92f901f6391c727912507163914b288a4a8123395423188ec808f05340a740139cb61184b2e400b81223954283800f1b0a011c97f80911caa003c6c28013022a392c07f80471c860764728810f03d601a49068e5f0a2e39740058e590dfe4b9c72682eb2c8605243c088012c6a) (ReplayFast.packedGroup 6 0x561c01285d312e9009601290eb0b9e260c0348067041624541c0896d0faa2542034c5cf133e02f40348914817b1cbc4c18543017a0e0410587510be626a429389631766269436186c7132e4dec2fb81770b7a251c44394e112a101a64a880c7017a39fc49485cf1306150c39c806500c600640a280690a4e17c40528df3267636249fc406980d2018c24384810cf60f441fc89970bee3e749c5832d12f6255a033c92912a225b448a859100ca008400c8145024204d475f4025a1d601a403189a90ec239544c589a5004a121c34b899700c601a4243867b09020f449c188972196174c4ba85cf1306150c48c896307e625b49ac85911229009687589a90ec2262c033802512bd019e72a852712c614344d2873f00d2019c03280630cea12149ff83d11cca25d2749cd8d1d0a059c1e14e89a2121de4acc4e798b6e12c2734c6cb1bc5257e34d895e9ccb173c07089829cc748941a04e5f8da61b7272ec38301421b341724e5b8d36121272cc3d10fd5395e1fc87ea9cab01a4033860b0dca3ffa729c11b0aed39462fb867d0c3d2a0e1038a82854b0a941ba4e4f80a6525a726c54d208103fe39f80ff0dca481433c4e4b8ebe2f82724c54321a121464288e3d2b124092718c6bb0d7e0c2414649338ec22aa2428c93310a238c2723c761178139163ae8bae9c87051412883529c5f1b241ff94129c570fd4a454e1d82425552709c72d28663e3a704c72f2a4a15bc3cd4e078e8210d42c44deb8dee1c147fc4de797821a2c5ca4be797ce323489c8c9689e31c6c38e8118817713c405d4dd9990a3fac6174dd58112000a6dcc40d08121b24a004db7961636b63ae8b089b531d745f74da38886578a6ced01d204e10fc8174d858ada049c43145c38b86140ca974cb98ebe31e2370c51d2c4a13c417786ff0dc130ae6458c5318d22464605455ba68a227446f8258825704b409545598e56156c2ac802c829b1b340a64c198102020c7ee4bed86fe0ec228ec4f10dfe14725e4c1e10be52ece2fd86d3298d280650095f90c75051e0a3875a975b0244282928c967b0f6ca5f4b3b8d36470a58cc5b10b32288a535d03f190a31842c58c408c2729ac6ea81d11b710a763638613053a1af258bc37b053e4612567c58f2a1529e617580df2126257253ac0d50b65297e05f80cd0a6d29668b0874894970e5c524c37906dd291e024840e945b05fc4e0812713c5286e7678002941f3f8475882b51fe927ee81886f91fe527965758af10cfa2b9a4e3cdad0eb526f62bc919b17c6165c5024989872e004a129c3df242a094a4b8d19b144a2f5c2d68c4e828713940a184e0929702843669150926b065449a492d8a8605f428c48478b1a42ac42384669247092405846818a0a1eea06bc6810bee035a486c3d1210d24261c88678920f15c42bb89058aa204ca481d41d0e4a4a7a47ec1e7033123ce09288c891e354ec8ad4435877a178421a48ed9cee448488a48eb87ea07e2474cda902ce3aea473c1651b39239647f82da91c754a49ff48dda19e57c2469c12711911f2e02a863123b9091e1208247005906060d2818083fb038c18b87cb03f9085610a82131f6d234685395f886033b247628ee91daa3b7c1808ee68f7b06a43e087bd1012432c58c8340919b55ac61348c9a7a24362463c8c71d8e048408f8b1c918f28644e1812713c923065d78683175922fe0a78a44916f461c80048939d965614787487f990a168c62048658c7611b431b4863a65e0d0a430d16f1539217e3af875d1899214e3b08c168c4f182c313478b8a021e2a089c2f70225214622495e6909b1cbca0242d786f60b5a421c3812861210606f916a907f13c48d1483d8702556a011c61700451ec606587b08303075c0c0482b88c6591235ac6cd0d69209633592728ff3182c53c47eb8c0a21fa169c03105a51f8e27c92bc84f706ec13d429783620a5a3f0c6c3244d1f7e2a589228fbb03bc79847d58b224d7a3e4c39d2ad11ee619c94548f6f0df4a9e47b586fe55723d8c39929651eb606f86008f5705846f545e98bd254223d4c37923c50f1e1de83c70ae91e9e35d86bf0a12217a3d2c0eb24d91e6e02890dc8f3304cc09b8053258107560ea89088f2b38146fd8d99226a386a087c10f1eaa113c22384411c49043e087879508b6114c7164795a0161184710410f821e40323c9c131025e23da3c8c6c90a4e0fd427046658bee19fc2c786648f1f0ef4887478b81921df636693a88b8b1ca42e2897a8edb05147a4476786f255ea332c66521511c2e3f982c28dbf12248f984868dbb2cec59e46db866a435a12bc69d04ad1b6608d94de8d6b0fd4359c69d1f7119b634e84128cd31b34949466787be4754332d26910dd128e04c84a2821f043c81146638d960dfc19292508adb049c2b64661846e4b2232ec62126a214e232ac7430b11194e2ee85df01a1189e372925d0d821b1c3fb45eb82220cf22f4c5e90b32543a2f4c5e90b3a16a45e445e993f2163c4fd43c38786291c73245cb8b12041ca824553828a0d4a2a0c14504f114e619883428a374d8c4c643658616098210bc21706c9146624a8f710d49145e2a592a10ae2014c2058029077a5412280c6c5275107e636181f889d7493c35e83850435131619a88ca894300f41f2878f0119127e11b8899100e38ac310447587a2046c92b444da1c6))) (q (q (ReplayFast.packedGroup 6 0x25ca76bc22b12ea3b5409b8ed70b6b16d453e4ed7880e0484778894d0eba109276ac20b13120c8c2f98ecf8bb22692765c0ed01513826a6584e2803300647044ec980324eb2480c0191201156600c85589c270064709479b80321e6a4e3c019138d091e00c82468f4f00643d3479380321e4a329c0190ca5054e00c8152871f00641c748f7803223da763c01929113b1600c95b2936f00644db4ebb8032492a758c0191f693a8600c912a9d3700647c74e7b80324692732c0192b75395600c9464865300641944df9803255826f9c0192acd362600c956c98930064ad742578032095a3dbc0190f6d2fbe00c8fd697d7006490e4be7803254b21f1c01907c52e6e00c951e972300648284b8d8032512a5c5c01928b92e2600c9298970f00648c84931803224c25c2c01926f92c1600c92e69587006493842098032082253ac0192171275e00c9260937b006490649a9803246e24d2c0192355034600c80d0933f0064821402d803200b24cbc01920790486093812113ad262e30894a892e700649ee49298cd21404a1f48b790e2555233cd07b0cf11c5629e873d0e291dde5fb85cf1ded08ae11587770f7b3bdc5fb477784561bee3ae8e4a8457173c11546e3a78e312235cc81b2b2a0712358c80f05951ab611b81271ff6436230dc2af03fe0c1c3ad46198c1655621adc3850b090d5e3628df884573d7c115861b06ae2f6c5ca8bf7169e0d6c5638beb001a22dc39f86190eb61b443728bf5262a0a3c963464b9162535a30ccbeb17ee22dc11b853f0d710d6e3568b9486af192c4b9868917b214fc45b8357158a08dc5a686b107ae4c541ad861921410d5e3448bd90d620d5c1ad88d314f51ac63448e4a8c972e343448b928c3708ac4ba864b0c362f6c5fb853f16160cc43568ac7046e1bec37186b08df71cc439f8bf10bee5242358c6b10eb51b8e29f8b4f046e1ae61c286e30d723bda371ca7d125205f429c90db2be11ae600c839907360e142eb88dd02ee42e2358c23729a63aa45fa86e517e11ab61bf904b1dee00641bf8b0b17b60d5c53e892902fa1ab42ec85d70f7a0ca493e46ad82fa0e6c0cc813719ad186e4ba864b0eba2f645848b4d0a7e1cdc725835b184612363a48a5911b2186c955435b8b1e174c5ea43578142082c2ec939685eb1254208422b932e3d7c11582f512ea0f7c1ab8bd917e62fdc29f85f90eee1d1c3a2835b26b50d5e4c180190456101c4ba83df06ae2f9c34484950ec22f8c2eb84b50e021c0c37a90111fd2405cafe89b686af0f7c1ab84952706104437d937486af1d745fa42f597222e345c48b93172a14fc3448357298108ae11582f50dca182c39f875b03da0a4ca9992e100521cacade874b0d750bd64cb8f5f045600340bb8975091a0f7c5ec8bef05ea4fa2246c48d07be05dc728898305eb225c8659476845708ac39487250e421c6c17a86e50922170c31386792482160c07f464b93522e4a1abcb851736163c1ab44919bba1fe41acd0670c4d0bd64cb8f5f0456003434f82f50a76101c4ba83df06b22fdc5f787330bee3e741adc33516990d662468f691ca21d843ae889f17c62f6c438817d0ad626f453e811b21f10bd65c68491170908ae4cb822b20ce0bd430586e51ffe09cc6ee42f58456419c4c58f5f05ea1a7c00684070a7e0d645c98bf717de2fa421287330bee3da47ec835b1f390d6629f82f50d3e0034203897507be3da48078fd909220d6c0be8359091b1d745f843599ac617dc7ce89bd0c961d44356901e85eb1adc35c86b11ebe1a7c00684070a7e0bd45fb8bef17d2109433285f70e66358c5ea8f9d065a469a17ac69f001a101c4ba83df1ac63da4807901f05ea1fdc7e0864d171e05f44de875085eb0f7c6b1908a845708ac4cb9365080e262c006869f12ea3d7c350853f07be3f647b49015091a12441ac835b1ffa1d64360901f0bea184417a8f9d2a52403c32586e32c0512461ef8b95171e1d7c3328b8b06af174c5c3422b932e08ac4cf898b0b0a1a7c0068407092225d40cf8357170a2b0c0be80891ed23dcc73d84bd1b2a3dd21abc53f07be3ff47b4817d13520d5a2c2c73f279d1246203800d0d3e25d47af87f70d4214fc1ef8ffd1ed240547e0848d09220bdc1ab89bd134a1abc3ad901f0e824b44807864d0b0a1b8e9eb86e286af2e4c5fb8bef06ae1ccc7d049bd8eba0e0453e49a98eba2e524d2cd630ea1267e4cb837f0d8e101ca9087190d761b94375800d0d3e35d46b184c1097a33446bd80ef0a6508ae183822b0e961b1c3ab828c932f2f1c3ae8bc493172f644c1c75d17b525fe3ae8bce92eb2fac4b9c75d17d108ae18389730eb208aa4b9d08b0e321d6435d4971853e505c048496d880a4e642ba496381564dac025857492bf02ac9b5804d03f1255e1be95912881254611b8ea8929b2f448028bea928f122c969494180324742494cb0517a124961ce89158dda1d6a488c9bd12e1193eaa181ca826b1b2427440c784f606ec09991df026d02f62fd864e80cf0be453a4065876a563a031c0350ed500962d4812104a5008604482c2803300943ae806712e624442ce875f1316019401080191282018c10589250266047c75f81451299018e012875d1282019c4b989110b3a1d7c4c58a5500ca018c78685cf12fe150c4a68069828a0cbca124067804a1d7c2e9898a804b) (ReplayFast.packedGroup 6 0x3f860d48001035923760be854311b91ae619a814521ae4c94409811b0d713f661c180a1038d3f5e12e8be69fa7082c00946e98dce1ba406846798cf2497249ac93528f53f36044817d21813ee61478f709f6f08a41564fb58a864e2a7d2c5f9103a207c44d87f31162188c4bc84c10d553e5e1478f849ecf05f42a18f669f1f0cbc1e94f758e5e415a7b8c4950a8605f487485c097bf1d7c5ef4883910617027b3cf71266d15060fa85970a8125d619d950487870f0c0b38d8c921b2434465406380c625d45fb8a0314f61d7c5f085d317aa16746db811f169a173c0348f5b8a862f627aad15b0a863cc60be949c9e4b173c5ec497592ea018c3b0875d17c629f450285d317ae36dc5a7832f0e7a3c94402880f1022435c1c285cf17b6150c3b882cb0bf22fc42c28bf49e4b2c2c9a78b4e97870b243ad46af8d8a26ca327c17d11b916d639f88f70e55019e372806684570304186807b0511019e2ff84331bb9018e031822b17862624397864f00ce1e2c28085f32852175c2958e7a80cf08ac031864f178626241cb83810e5e1d447ad86cf0b6a3c940988283259a1e7c0c48f310e421c8c3a0873f20d215c45248911001a40ec8638eb3204e1abc71f8fcd00ce40ca798c5170f793c962bb81cb009e4b325e1c72f04162e1c3c58f5a8c9f1cbc9fe8f5b0c9e2e1e1cb820b040e08045c381b112f637bc39189010eb52e1e95085730e421ef25a4c189065129c6103820120e624040c78dee938f1784068464f864a2622269d57701a10ea619894d2837f0ea44e340e581fa37e2031c38104561cbc3a880630d8a03fc32780e50ade3ed41e5906f09c50396327822b00c603fc09784a107021cbc3a886c527fa067c0df8b490e821cfc83489110ae200347cc84d909a640bc07287570ea60ec4a86902b04d629c25a4c64f045606fc3cf806301fe04bc5a485db1ee92d26115872f00c603fc09893fd23da193c0df879f070204bc2508751033e24442b883ed09a600b4871822903ce06742ee843316921d6c1d88303065603425a4cdf90eb2034c53888f71ffd29c6006869f205a3f348198eb31f664bbc7f141bf8c9e08ac03180ff025e1284098872f09760e043a8819f249a420c5a487410e7e41a4ae889110ae200348638f4f1eee38fc8138eb307da134c538807f020a0354018802d205a023410881be969308ac03180ff21060804103812f02621cbc9fe91ed169215c41f685e11bf208ac397802d01a2271c871957724692d26115872f00c603fc926812f09420e043a8857109a617247d24941874e1d6a327c22b00c603fc09784a102620e0439787510d8a4ff4873809709be4ec432787210e4a152c2a78997122225043ad83b128560c0c16482850c1d25060cf95cf1bf21d642838f97001a1a7c7cc901d1c7e3d3c0b181d1006e562a327c3810e5e1d4425ec4df0ae112861c0872f0ea2082c13d879f0817173c167c5d9033909ee04b85d70bb203446fc832322b103fe07f8572839317840688df92aed03fe1c0872f0ea215342a880db09be15da06dc64f0391018e1c0822b0e5e1d4403186cf059e04bc06d80ff0bb61d041c08f75038e081c1008ebb0eb6178437680d081ff152c3a08131025e0e04397875104f6029c96689410bb603040618013234e0a34a7687591b49036e1158f2500c60e0439787510d9e0b3c297819f0aba2444205854d0a9e170c2b78b4901fe003434f8437205e409c80e902d1d6612f41da80db094103fe248862701fd2d261158131014e27de05f944e88173c941158063059e2444098852f0ae2374c5c395c52ba23d5439f9069001a40bc7a7902d1f6627dc0cf81b704f64ec47bb8f991c7e073c0b180352b150b3e1c092ad0ae615dc2a8854f08163cc4027864e80c73c94297838104561cbc3a8819f1ece04c416787210e821cfc83495d1122215c4006902f1e9e374c5c3902d00c627de75984bf13ee2f0c0a28b4880c709ec9d882d91f3238fc0318fb2859f08ac167854d1ea90b3e1158f671e4a3e3c2a58911059e3e947dac2930f3d3e961d38f9fa8b61d6a7cbc25d1ffd0b3e115854b02620e043978751033e09ec9d882d905aa0b3c4cb8013277e573c12e8273001a38fc7d98f4f00c63e627c7cf5504553dd62f1819c9ed354cc0094f678456505411592ad045615dc1c08f670392072caf295429ecf08ac397809b1ea53c961c0822b0e5e1d447b38f690e423c9409785cf041617643ab819d22b21e7c076937a9ee706743cf4f258702552c2ba931f018202fc0618f249ed3082c7b4812f0262173c2ec819d29e21e7a7b4c3810e5e1d44aaf85d70bb23c927b3c20b070216d42e783b11737175c2ec839917353d7e2ec8b9a9eb7503c9964f558e5e15cc2b881311ea745c420540698e7a01a2798ce4f08153cb6372905281e703cc03d43918cea50b4a76839092131c9439489089e4b15cc104954503892c1e0f28b069e2704849aa422b84563d7a778c75d16991ef61cb943c845708ac37d87bc9daf0cac73d422b8ba617a411545b59d9e17cc2eb80c10a6508ae76b822b1dd208ac76b8ed50b9e0e5c1bc81370b6a048467687510d8a1ea47788efd001a55dc2ec8e7f07c63c0610685f29de341a43ad85d910bb25840cb833b10b93ba61cb837904d24ff4192871d0762175c2ec92b31dbf08340684ecf9d9e)) (q (ReplayFast.packedGroup 6 0x3fe1e680ff1b5a25fc39783cd10ba03fa430c20b04d6004a07fc97f0e5e0f3407f8861070253bc301820b0cf61cfc2eb85d3072209741329481080a0fc44cb951d005921864bf868f079a03fc43086030cf61d146dc8e210dba2abc5868aff14b60cd414785d316463dc4716c5cf164d38866dc872f065e38845528a7f13821cfc2eb85d307222a34128814506a6204c44285cf12322a42710c72f1c42274408f873f0bae174c1c88ad704a205148b34e219c420cbc39780891c5a047c86081770b9a1cfc2eb85d3072209448b38145174a05f46224e2d948227cc14785d314463dc42e78a269c430cbc3978a09269e1cfc2eb85d3100a0e445fe88111c8536e65bf8ab715f22d445a28a6706620a3c2e98b651ee22f762e78b6881ff0f3407f8bdd1b5b082c6c5c5d70f5226240c48ed697bb25fc1e680ff0e5e21761bc873f072e1ea42e7875b0943079c42e40ff8cf625fc47c83cd10c203fc09784a091f3180c86948618d1e0f343468c8b16ea2b945da8861166628dc9a78805103238440be85cf18d10f365ee80390cf62f744bf860321a61a3c1e680c90ebe2b845b78c0511f228c454b8089218205dc3d443cd8d1e0f34617c5b10b5628c21e6c67b17ba25fc30190d30d1e0f3439f875f11f244e41179481080a0fc46178fd721b930be6408baf15c20a3c602873f0e5e152c2f08fb7286e176c63184951fb90f3633d8bdd12fe180c869868f0ebe2b845b78c81180a2ebc47c8a31152e0a3c9a78089101643043f9817702fa0b04631822f0a9a0f325eec68d17b924de49b8d8b1c42115471645cd8a9a17242e6893492ff445401c8dad12fe36b43478ad116362d6c61e91150cf630bc6dc822f25be202c40287f3103242ec10591411daa2e726dcd4010d9242ec39f8ed51b7130be6d6868f15a22c6c5ad8c3d222a2a243af8c2f214208bc96f880b0fe644945fc808905820a2c1478b9d0f52292c2e7833b03ce065a850c68f16362b44544867b2902500436488d126d62fe40448003023e285a73ac72d238136b63a38e751b5a1d748508e75222a19ec5f98b4d158a1d7c5f090a9041608bc96f880b100a1fcc40c91411daa2e4a8a0c28f1c220b0489fc177010a1e7a850ce751b6e1d745a68a7b024e5734406887121b255545ec85db17a939d6347873f222a180c396867b21420e0473a875f165a175c76a87510d9236e413285d3072136e6396948122e236e273ad0a107021a3c39f91150c061cb433d875f215208bc89c85d7041643a43a886c91cea0f647b5811b2a964b342e9898904ca0e4273ac20b045e0e043478b512b92304c96f8ed5205620145cb83851ce944e639f80c916de2b846408baf25be0a3c40588050fe6206415e920306260e14abb875b0026210c37781e101a142a639f872d2902500436490a91b723b548b84db99b7255bc027954aa1530f440648b41288a4cc2850c68f222a1d7c8508a5b155e2cb4854824b224a2c340559137811244ae5169127826e000a892c73f0c0619eca4585d304ca4372854caaf14b619eca4094010d922c34468936b011228b400150a18cf644543478603224a08bc893832f25be203443890a922560c9c85089c0a25708bc1ec8a7f024e218c86c8bfd0bb63002854d48b07a20c9c20c90a91522176c546512794ce0c9c1e883d929162d42892c67b290250041e886c911a24dac88e832f145a4cc288ecab714ce44745a85123a1922f2caa5512188322c9a88ec089024e000a88ac0630d1e1a3461a911518a61a3c3468b75146e53cc59948b7aae2049c45b880ca22b018c347868d0ebe174c63c4bdd8ebe2f72888c3d91815443e10580c8a217032ca1c510187e22f9a87fcbb90d0e2e4a87ec6870d062b1287cc3830229233e4678a02a1ef175c06850f587de522a878c079091143beace91c70dd612c2876c329041a2fb2875ca2d2a02159a874c04d00a2072a86ec60327920ef4a1650db851e2bfa869c3ff291540c61fc903091f7434434188faa1a32c243438b36a06319ec8674e2f8cf61b24717890b025e40c2867c5712122153c85cc55121291ace36586b2a1470c2498250a1824a16a47b5509f8906576c2704ec39d8630bc2d78a16a1372c3436e8495164d425612582430059424631c87250ae1418e06080cf0a6937662d58dd89837006c2028c1b206319ecaa9872d0c6a1c9438f9062983b49641704c1b8cf618f431b8ba3880a3a82506c3ff258a5072471c60711c527c65d1859d13e1281e8188a0d1835273e4dd8a070112273a50fd36b00861222509ca1f183a16745094a1f8b52163c50f4a1194561684508508f87d22f9a840c799255941f600d80a6a0ef140c833441d883a375a833c54d27da04242e4404587f61224022857698530f4485447118e2230a2306c6730ce2141c3064921924215ca831c79b0ae9417e02a946ea0bb07b406850518d1219fc821504b8bb2411e4cf8f0101a124f6198853d2ae224f405c50438ebe31f281ec75f152d313681e8c4d0b3a28c281ec5af0b2a288a798cf3122b540c62ce858f142125ce4b990178bb2267a80ac50b1d61404637886ef01a1086603c8218a0171d7454e50058eba32e2431c53d024e218c2b34bdd97ba1a3c63c500186f64d2a7fec7430a2d3b1e2aa8ec69feb0c4c1c28fd29fdb4a8491d811b1fc13fa629f94ff22b5) (ReplayFast.packedGroup 6 0x4a8a321c6b31d22410c6ca875f207a30145708c810112190c2ed94a31b72318a321c75f190217ec5b78ae10e66217c5188145269e047c8609167101605dc32188b10f521a9c14788c09d231d7435980ff1d223f948a092190a52148465c8df92aee2e440f385df0f5240f4793875f10be2dbc6408c63175e17e47da4e918e8e1d7481e90630d6636543af8c0515c232047eb808905562ebc1478e909faf0de47eb5141a28a03fc8a08527066d451607f91410a4e451481ec75d207945163a380ff2282149c33d91450eba1d7c85d904316de3204792832f2b9a17ec2098805045e4e1c431853f222945562ed8c62a28b03fc8a085290a4e14843598fe51bf255dc5c881e70bc61ea43a2875d0ebe217c65c8baf127a42ea8a0c75d0d6636548a29141155e2c3489b8a5aa28b1acc6ca8bf915a22a240448137142e05fc0015141a24a174c3a3914122862a34a7989c0a2875734093880d10e2555486c85cf188945063598d95026e4472892c75f0e8e42ec5b78b2d152e5734093880d10e24364aaa911598c6176c42f50ff96ea19fc5bd4b1f824e55522d0c5a10b1e2c7a87ecb230b3a278a869c54d215317249568fdd82121e626dbcb650b3a27a2359c0ff0d661494296837f1bf20c942f883b0935f14942968df90bb255dc4cf46b381fe26bc35987dd1f4d26be3a3875d01fe36dc7ee854b197219fc821842f135e19527eec75d1b6e1cbc9fe8fdd21431d7c5964fdd86fe3f5c3af885f152e2dbc5d783251b92051408f82791e724c927ebd063072e275c27e9319076136de3ae80ff1b6e14a42908cb90cfe37e41bf9043064a55dc7b8c9d7076136de3ae8ec319721d7c85d8c05152e2dbc7b88b2c8de3174c33d85d9133e1bc4abb830b1b6e19cc39289e70ae13e5e61a858f18a53dc61ef8f5b865e2f625b0c7350e6e2d82793c7350e6e2d92792d0430cfe32e278ec67b0e42183c4cb4ef1865e2d125abcb5b0d122d5a717c2eb12b937061f984e89b6f19cc33889e7260136b630e95d89b530fec02885769b1704cc01683e91d910f061e0950497431cdc3998b72971f0074120958083230dec014801b1caa2e2c14c819101a12d8e135822c883b1cbc3a0854b2542248420e4a77823e55aa50fc33526511c4696d871094231cdc9c2463d8e6618f20abc1570cfe27ba506d1af2bee12124f7ceb9142125fe3a1842f0a96172c95048fb805215562aa950491a7039c37048cf974216744f745e5885a1792430c177251d1bee1e8874726611ae66ca8a1e8adb0f7c2b64687866a3e5a31ec7350e6e2d8a1e6d479099103fe1e6868700c603fc36583918e5e422a07fc63d0722082c6c580ff0d0e234c1e688fb0c7a0e446d4868321fa2fcc2e98bd50702233c0a2872f0ea2082c2fd8063141a0cbc4bf828f0d720e147e98861065654349bd8177130e4ca43218f1c8c7b0f341c8863d01fe1a1c53b88fb11a61bec34190fd17e62f142fd80890ba62f54467934f218220140bb93870b9a3d6a37dc68701fe36a231ec68700c618f41e6468781fe23ec343868f0d1a0f3407f8c870df639a4347868701fe1a34643875f18fa0e041058a0d0e5e174c3a88d8b171d2f7e4c481890bae3b5a5c7c68f01fe1a1c5bd8a3d18b205141c0820b15d232443468c870cf643fc14786b9070a3f4c815832306560a0ca868bc326f61c7c4c386391b82431c2288f26941b0ffc71746fb81fe1a1c347868d190e0f3439793e30d1e1a1c07f8aa116f62ba41e686fb181e022450687a902ee430451e4a0d8d1e1a1c07f83cd15422dec648875f18fa1bec60785d318b22ba4044832f21fe0a3c51e8f71218231b40bb85cc8df71a3c343868d190e18f633d86c914190f3607f867b0df62f7c03188fb079a1b2c124863d07a236b453b832507061b2c5c74dad81fe234c197874717b1307660e82dc97bf1bec07f867b0d1a1a3c3438c87166e2dec61c872d0d96092419785a50c7a0f445ec905715412f660939330971f3974172809b2a9d1bee07f88fb171e1bec07f83cd179a03fc469806314ee36a43af95cd0d062f844028bf306f2174c2e787a91cea432ca808bd902ee41245e24b8f8e8e03fc47d86fb01fe2e3c5e6ced501912e3e347868716f60cbc61c868d190e2a84093933106f20f6473a8c0e8df71d1c37d4a7794ee1a0c53d46fb81fe23ec37d839101fe0f3407f897f01fe36a43418b8f024a233a5c7c8c91e4925fe87f8683171d234e5a5868316991bee3a386fb01fe23ea37dc6870d1e1a3407f86fb11a60cbc6438c39070239d460783d92662049451e48d38d0e1a3c07f8b7a8df71a1c34780ff154243fc61c88d3116e31b42ed8c58879b2f343418bce87230e4407f8bdf0d06392a1c8c0ff0d0e1a3c82140ff81fe00e41e640ff81fe25fc397867b0df61d743af8be10ba61d743af8be10bae1cfc6db8dad14062f541058b4d0702018c3018b9307221ae41c288608df73bc433d897f01fe018c47c872f0df61d746db8bf3158a2f1453d832f0ba621742e78bd517263ee45ec46fb81fe1bea778c0ff1de13ede83392ac9c430a3c0be8f86879b018c07fc74701fe00e407f897f079a1a3c3468b7506fe0c9451b8b331c422a741058fd3070a3edc62986b913122ed27dbcffd1c871b344d94e21865e4d3c40288110ba6314c0a290d71e7209e26dcc4951d55)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3aec92745cd872e2f0a2accdeb13f5134e105954b02121e7a199d0c90baa1744296899f17d60c8c7e942cf977219fc5da40458eba0112094cf170251045639f855881ff0cd4707404589a6173416784d3008a0454397875f18f207cc59680ff27fa2b8411b913881ff134c3af80ff022a011416781f312fe217c39783810ea2320463c85f90e7e1cdc596867b180a1b3c192864306664b046314333865e150c1994643865e32041e883fb07d2526c1178be704ba570430745cd8ebe2dba269c115059e011407f90c90a4a14b4a6c8f750d9e0c946fc9158859f03fc818811589a642ec16784d31d8604543af8c7919022dbc59694c90a7e4552167c2cf09a7174c2698115186a30f42fc8b5716360cbc50b8c1f028a1b8452a85cf184a150ca7244d38ba6045437084d313d228dc511864b13c5134e02284d315f22d9499093d3065a2d142eb839f04163b5c4c444d38dc2045402283810416173ca8084d318ba2c8ca648c5289a753cc3ea8b26822b173408a8ec309a61d7c5188b6f165a04941978341101a21c486c915489a7134c2e6c1152175134e08a82cf8ebe217c5188b6f29e62cb208ac04501fe174c08a89af2191045607f867b0416476c1c0872d0ea2045416784d30e464ef4aaf8bc302720e5c2e6824306790b3e1c0872d0ea2082c00d824b07fa0bfc31c871f0b9e557c5e18397059d134e1c081150e5a1d4410591db09a6173409c802702124dec060832b00f2567a2e6c20b0702552ca3a80a7008603b4060828913120ec43ab82610526438a269c381022a1cb43a8820b23b618ccaa0902b014e03bc02180c309061d5ca61441d82b257442a8857287af314c33f8c58878347ec51b413f96b616a44f440458eba01141e080ff027e2cc48188a5b07ae174c59143d79636278c6e38af886d3296c5868aaf226e2c6a0bacc1b0d0626fa09ad2ad1fba1732022c75d078204fc52a867b026a03fc32180452062241c87f8c1b07e60fa419787470be651ec0f790d306d24d34402880d21961dd420e85d718561b7c33f806b02ea28f21e0c13f0c8617cc5e4813f0bae07c21b4c11b023e15cc51b8a411412289c29d85f90667125491c41f1841a37cc26941358eba04d409f8a8914ce2704a7985d3151904d60f8813f026a2d6c61e8c39142e17ec9a78805270e1ab42e98c1e826b07c409f833306d204fc32180ff0cf643fc1fa86c90d6a04d43eb85d3213d0cce09f833306d31d1c2e995cd101a21c42e790ea866704fc5bf89e916a2277445b8e1d26422d14434832d12f6173c865817728e62da20f8c75d0e8e03fc21e863f03e2185c34888a90f0e3f9409f8039044e02ac321867b026e0ccc5448a67145a44ac19793311c323bea199c13700723f9411380ab0666285c5fc8ad102fe3752113c24b044d0cce09b8fe500721cb419983d1290230b412580ab22864472199cbd901720cbc42e8b4483e31d7432180ff0cf607c45448a67154a2a7419785f906662a346168a2d0df50cce2c7853d184507c63a381f106d204fc2e983d1027e0bdc19983c1065e2f641eb8c1e866704dc1e88333065e2f6450b817f19da4ff21b4c1f10c8603fc33d8c2d05ee0da4370cacf183e16a451143698cf603fc321813f185a0da41e083d7183e3174a6485cf2a010f5e3258c3d15a217e411b83d70d5b150c2e78c248c9753cc29e94c914810f065ad8ab70d5a2f721b4c6cd029a138404c85d71bf2173c2ec957722fd0cce52a8b5b16ca24f47748b4485ef0ccc5ba41f18c7e190c07f867b05ee0f441b483c10e7e1d1c52a80ff087a07c432543698e8e19ec07f864305ee0f041e88368878346eca438743085e0f045234369827e295431f80ff087a1cfc37081f1865e0ccc1b48bd903e2307a370c5d70e7e0dfc52a8b7516b62d9449e8bd9168a0cb41cb897b25661764359d0ed1cfd0bde52a863f0c8603fc21e867b0e8e30b417b873f0c960cbc199836902fe07c460f8c5d15ae2d7c5fe464b96ea55945ad8b51156e049c5af42f78cf603fc3218c2d064a04dc158813f14aa18fc32180ff087a1cfc17b832f06660da49a7880d03e221c460f856d17f907c6a798bf9187a17e40f84369942e256c5ec4333986a28dca798c5285ef29542f380ff087a2dd4ab28b5b16a227a45b2812707be4c84056893d1dde3b8c199886f01ce1b843f2864a827f1d7407f813f224a0fe4321867b091209f4848427991fe38ca09fd0a1027e3c920f9cc790cfe31f209fc0ff0d6604fc65c872f0ebe2dbc64093fd0bf22b8411b83d70a76439209fc63f0c8603fc21e867b0e8a1d7c3a3903d16de320463c8c050e7e0cbc2fc8a31269e047c402880d0ee21dd429d81f110be10bca43858900d604fc0b941f1a69e20343ba88051022202c458811f065e051413c916703e607c486b8173070a0bdc3ad83690da2523a359d0a119723b0c3af90bb16de3204a64853f0a7a4452321d14101fe190c37886b320622cc2359c75d01fe450481886b301fe450432186f10b9e174c293872f21fe3024367832f2712306c4608c8b0cfe324260dcaa10cfe2a72460c8c10cfe314c5728c691f722ed2460cae918b231b46438f671771190e19b87470eba3a448a0872f0d6603fc33d8f2507f2190c29486c90826522c60d822f0bea028c273848b0ebe4e245708b6f19024b7c460880b051e) (q (ReplayFast.packedGroup 6 0x414e3d89304986330c41ef8c069d8f036c7639498a0271be415e44318d8e10c42484ff996ea28dc0a28c529fdf0f8c2724403880618ea428c48510a13ebe20380630a5e3c547d74fd787f21a74848494da13e25327ddcfd7182d3b2e203806317a614bc7d74eb58d7e1aec37693049d5f43bc1df91c69d4f40ec0084a538aae294a74ccad317f602245454db984c20d946dc4e978b222a3a3ebd2f11d961f5c05480ab0512030400e82609d1730dc2d18c7a9c37414c879875a922b0a9c85989148cf3007c00e86ed0dd60a9c25886be88634eac305873f0dca1a6c13986791ffe10c4adf44ad895a1bac35d4057a2a2012c02b80a309c2030c80942f99ff2386c7f78e3b1f763a5c17c4d999d6a3a646cc8eaf1d4e58b47454ecd94363b32895c7532b7a1aea867c54316e52c46588858f0b4a2f525b9c17d0b8126465ba868316e50b3e4c882ce9d8f013c76340058d8a1cfc3728005219e4c3430c512587a215d288ec73f219d445639987370eba2dea889cfff04e619ba888c27f04ca1fe2812c0cb0552409287acbf5178e12545ed48e585062392875c75d1899433e30592e50fee19c2812c36f03ca0dd280dc6e124d5406695d91e90d75403606782609f7f0ca41444db584ba0a221eeca3907ba2862449c8931f7e36d27d7cfaf213e4062712ce251b314026024807a9f4311dc2f94a3ba7064fa451d4ec781b6029c05f819c884b10947634da3856e2bba6cec0f50a69098e308826320110a0629e8fa0821f043c1408d9d2832409480d8447201d36766ce8da320321124806502588a61104812509fa13e433c61b50d39c6e3102867c3d907ba303284fc3db07ba2fea81bd037213d40c629386c509d140be33e8a4492231a241e0468f8d1e244250bc14518c11a3e347868d146d256e31292c907be303a2aac95b0aa9199633e8aea8aab288c51e8a170cca28da213c029084e1552804c4a9245121fe43f8a449faf0f7c6204fd5885a182c6d24f7787be286279bc76118c91036206845e9ddb47a40de4ec7a22230d2760cae70d162bc2714d1d30b1138968188eae881b3f5c2064e238be603ec27e85328d5b3bf43568e3e95bf1d7c56f4e03a05a3f547f14893912605a40b18ec088bf38a4701846508b2117c7124dffa96e388c79b8dfe83033fdc7bb8fe320123bf40c08eb2917b182c45e4e3d86963f2a45ec8bd1d8e00b250ad2bb142a25a2261c4c32b8e3bb2426c60b109938a67018e2908b6114c71e4e299c52118480d4ff3aa222b4c2d389d29d0300a42064e3b9c363fcc2258fee884339b42108e809c07380c71d845508ae38fa71dce3b08ba40ba84fcbf7178e14545f14fbfab0a374212ad3b704aa0bac7fc4f99a03a52dc7df8e3e800300047cc50778d8a139a833cb7120671d845c1503188c2112c7534feba0f64c1c4b44911948a1a2c51c45939222466c2c94fc38d8e40a27dac1f917de471a7d7d037182e3104a8c8c849f5b41ec32c89689e9f0c24153485190a2018a713cf991c7e058c7a74e03a03a40642318e269bf737ec7d7844b1f5938067da8e03088e38027dac44f08c23f0a702cfb51c093f167028fc508963f227f2c75d1fbb1d7c6404fd7877a06f27eac6a320653efe22b91ff205d3ed67df84451f893dfe06080cb041d3db63ae8b509d3b037c17583170ffa451c8a58e9c858b0b14a424f6795e23d463b08ae29e4f48ac5224937806600c40014851926e21426ffce231bfd164e79385ad0b262892793ca330b36313a792c3ff0a5d142610985091ec13c5e36489b28ab315648198ff70dfe40ba789c761189d14462888c169ddf03e429a41f18bae26bc2f98bc903e1315e18186f296f328ec5bc814518ad3b8e64b87611905211e342851307b2211a129c67d0bee094a6eccfeb1bb22f3a764c69d07f2433a748d3ef07fe1b247d19151009a3b249b080a3018603bc25c90ae943b16c42cc8a1c9c672264459938329423e3270eca9d02fa31a2707c54d17ba0efc2e44e0b8bea3f526f5c22f0581372687380a30a5617ca6dcc30d0eb531e614c899e983f3dfc4504b138d96095a08ac60302292c4660f8599179d16862d08b110b2a2c4a611c5f90c3e53e43b84c1b87fe4aa25eec54d28b12cae05a92c321ca0fcc59585271366153c2f9911328852f6635a8a0297130f7c17a455f8abe4e0a5afc131025e3a825abc5fb0989294e85e91a6945b28b40bf8a16938f178c4e3412182423c4c52941dd9e9e056cae895dd03ba3bf471f81691f312cae2938571079649ba567c75f1655061e0ac815b0222061a541c08905160b02523c73722cd238e30188e294270dfc541451d81ce147221ac435218d277621e89dc941327ec5c4497186f625c20c6c029031927ee30390f4921f153ca26417980fe05e21b5c36b1c151426175890e84df09bc35e41518a1205420dcc2e9037123be06e88ee83f70e140fd47c981961f2216fc6c905bd0e3e00e838e8caf038c32b49dd88c63db23e8c6c727d516ce50987d085f30be42d940bd8e7202f24dfc69911f124f634c948092131b2431b48c18e422422454c6cd01323d42259d06720ee12ca3f2c75d0dc11f56029840e8e8b08240e246fb8e8610bc2a595048dbf043c03146b58b4a16c450b46ad82be3d3a325c5730bd1190e01484310aa916ae2d585b11b9117562f9812a8ba3) (ReplayFast.packedGroup 6 0x1d74ab28af914aa2d1409f88f104b2046c46c85d30239048e105812317bd0ff61fe83eb0f6d005e04590f9002e022c8d48bf30ed20e040648737231e1cb419b875d0ebe3f946028baf18c62b8424a828f0ea22ff4638893d18fa17ec34386ab162a421a638d4210c5a3f7a5fec7b105551da65f980172352022c0648737231e2ff43ae875f1fca42ec8b58c05175e318c3b4828f092a14fc34e86870bea17ec31b863918fa50842f290551fbd2ff600b833697e7022c5f991a9002e4b040648e0f02ee0cdc3ae875f1fca2b845d780ff103a20249f9934c97e7005c2ed85608ed337645fe875f288a42ea2b0c75d0ebe42ec42f90a129e628c200bc0170116173c7da85d31daa158476487e48ac3432427e853301de45ba00bc08b0e5a005c1c193e0802f1d7400b44158416388c4c441238f520e5c4c4818b06460a14a9f94810c721c7c5e140178b9e022c8d4918f0e6e1d2446b887510222364442886b1036201c8d5832f0ed215842e98017281a04761058381110a206c0e2817717be04747088ba9172e4cac5d2411d95922b6c9958ad6802f0cbc403861715da268c6388a4118ba4d347eb811d024605142a192df17e615fc46582310836105400b456184160e047e7934d023607140bb91ad1c222f7c5d491a3172e2e742b0904897bf082c1c08bdf038946b661e8125148146ae2e99196a353022c8d2c72d0d86415a058c0b116be4dda8d1cba908322e728d0c75d22d53f3e5768ac915a23f3c56d51218eba2b8234bc3f90d2d2d5e58d8b2715fe2cdc29f8b56a1bf448458d4fcfa8e61b6486c4fc78eba2c327dac72d20ad384e09393811f9e1d22617c12729fe57323ddc5d72756173c3dd46978d2e5202385c70b101512c62588bf9a69a0d047e38b5a89632c6c86c8b268117022c1ecc6cb06d31cb4845408b8962463c045875d2142089e76183d88117022c258918f0eba089c1b48bf90ba61b825fccbf9145a30bc5fe8a6701122ada5fec32f17fa0d02617c137145a000a113c69d0156089c3eb408b811612c43ae86b4811712c48c7808b0cf31d7485083d9a5d6096446c903d100e573485d408b8eba12c4045918f0cf2384c5fc85cf07b12fe65fc8b51185e29fa709cb4d179e29ec617d5cd17fb437c12c43d997fa2dfc5ad8a67156e2da41ec8495083251e49694bfd84b223644038a2d269919e658d8a5b161a2c241ec85cf161a2c9c33c9479083112c62588fd70eba2ff43af8c2f17c12ff6258875d1fae174c50144b1a31e0964258903d11b2201c7da84b18eba022c8c78bfd0b9e12c25fec5d30eba3f5c045918f0e5a1a6439f893d10ba386c86e936b04d6096400888d9100e4652258c5d314aa466c2588c1317fa30045868c0f16a2150c2fd93871c25466e5338a91151a2a8452d8aa5065e150c2fd94069c27235c12c44b19c260f4412c85d311b2221425891971ca62da448c8b649ca7201c729934ca32f22145938b23213640e2258c4b111b1384e8b9880710ae12c433c919525a612545b4934f144d19e6557909b25a512c640386dd2aca4d3c520408ba516022c25885db0d861cb433c44b18116176c04581f907e210142a586050e5a1d04a2b8e130961022e045928b16331d74501cb1917aa1674501408b8116173c8cb408ba5161b0c396808b0cf34e2433c5199872e0de43618605069a0ec2045c72d0d86022c3a851979b4e1a648c7863d0e9240d646c8807203340f47dac75f0eba4bac518934f1659022e0fc8da72516463c34c8379080a3abc361860520320f444af834d050e0eb418889690dda0a9c013813303361f4404580fd0bb244e23e8c0c52079022e31e874911be212c46c8857100e14343ae91951f6a022c88387d09f6b2a34550903514f51f466078bfd08362f12137c37b053e09ba12fc7d1009e097a718c1e701a112c639687290e4618143618e3121de12c4067828c8cf31b0c0fc860528e2429c8c686ed0cf20a9c7da5195955e293c55b934f13a12f669428361066a2be235acbd90d6a16a45e75193a88e0e941b74025804a16a438486e2a32325fc7fe518f8cf6369c022518dab3a25a415380cf0f75214605f94aa8ca31944921885097232e44274465b8cb656d25cccb99092a2eaa116c22d0e55462e5c88486922b2454156518787c63fbc56185f2845b08b44cb49cb93964f2a8bfc5c326c93656372959c86ef0ddc6ca85f2a2eb28a424a8a0aa2e7236412c439d8eba3012151c39d0546472a820d0a5204a410289cc6ed0dd603426fbc73d2271189e39f86e50eb6189c6fb51718eba3b0a8b7c20b09a605244ff45e58e7e470c3ad866f03da17928b5c75f15c108a6114861aa2d30e64abb4fff86c249dc7eac28b13db122c8e348cf93da233a313c6e50c16189a7d6c6971f59189e21685030c4e3ffa214c4291fa9459e63f8761192945863b08c7a933f267c2f9428187be0a028acd1d9186d45563b08c609c8f391c5d851458eba2d6a8a1c75d146d45063a4875d11b22e749e38b96a27346fc85b49ed8b5e16544f64e919d222d9c39c8b7c9d231cec39e8c5a98371d7461a4ad598363a424e6cad901122ffa4e5c9cd0b5e16544e549cd939a167456a51378112300a6cec9d10b3a2b5a27cc47f090a13e46ce40e581ca0ec2848caa90ec22a62429c853180d312e33d87e1008928be625859d145d))) (q (ReplayFast.packedGroup 6 0x43840be81ef268e0d7a47fc17f0ebe0cdc426c75d25d62b8476f8c7c84f305fc00b884d122219ec022868d0d8e3f0c031827911fe4eaca8b87e31e6a1222488c17f206a0962426c17f002e21340f9c75f0d12011433d81f3165a2b845b7873f0ff21b9411b8737065e4b7c128875b24022012426c75f0fae05fc12c88d9093e44823ebc17f066d1bee5158a95269e2db2330cc4d0a96453c37d8111109915563058b3a85ef28f433089d082ff005c0bf804505ee16bc2e983c30eba005c022867b146e2ccc54e8c0b16ea314c7fc8ae5023e1674523808904a21fe43eb80032ba239b21e1c5d3008a16bc33d868d00c61ae420e83590cfe1a24604817507ae244487f8ae90b3a05140448e6c85ef174c00b83c316921d7417b43c382fe005c2e980450cf615541e183598b0a37743fc85cf072e0d622aac68913c62c8c58d8af91b8e296a1e1c689181205d448890ff21a60f7c2d48f5a82ff005c0bf8555232227c43ae8b61146e0f0c629880f0b3a3f424f8c17f0aaa1d742b2c56506fe0c942d78a2714aa175c8b485cf13e2022c3a4839b11b2201c5fc8a41154a4d3c5bf4a2794aa278c57c87b70e92235c2eb91690ba620440458b23070a0e5c510c6db15fd159652a85650dc223643a489f18bae45a42e9904b14051b86403849f2329159652a89e315f21edc3a488d70ba6173c43a8b23164e05142a1857c8aab1d740bf8017145a00944f8856506fe0c9452a85d722d2022c1cb855511e245022b2c6e1002e00940bf91690bae28b409b856506f221741cb8cef050a022a4f8cc35146e288454e46e1802e05fc3708325099e173c21846e18dc227061cb85848dc300942b2ca2d14aa27c440788e10ba61b843a4402596662c6c52d8b0d004a278a14bc23701123a1a0bfc75d052e05fc00b85650b5e1edc4e08a370b3a174c62949c194aa174c2e78b510bf227044f4880b100a2274611832f1b6d27a65b289e91446289c9a6832f0a86046c9fb8f9c96cb16749a78b64938327042ce8a8c97f317e444c880727060f4484385770ae2232c15d872906620cbc4bd8b4496a329042ce8c5c95b7227461147b78ba643f22b2c2970aab174c80d44b18b52278a14bc017052e2e843a488d9100e1d741e1ca37153a2ccc9a78b74852f05fc14b85af0eba44543a488d911320f0c25889e914760f4472944b18ba644543a488d9110a201c2e7919b023e4d3c1a08b5116d22dfc389933e8787174c2e79196852f005c12c88d9100e21ac14b891d0eba2fe4599429784b22364403886b0eba28b45fc8b1b0aca2c3213cc32506fe40a413c82dc82ff005c14b817f0ba61edc25885cf0be6142c1bb841d0bb21d6476b83b106f22c64296890122721d742aa90fd002e0a1c23b8577023627c44058805113a432c61583c315b62b2456b891915d90f0e1e18237259228f24f8d195068a08dc5a144b1802e0a5c0bf87b704b2236440384b10bb2175c2f983771dae14b43ae89011d0a4652258c259002e0a5c0bf87b7096217ca3dbc3ad040a08344d991390d9d12c600b869f0fae236440384ff2bfa14cc3ae8ed701ea4654753828882ff05fc17cc5d30fc905fe00b85d30b9e05fa14bc0170f6e174c25885cf0bb2175c76b82f91b3207bc1d3875b0e421c8c2b9857102360a5c1e8897b0eba43f44f8899b1b3927c64f88c692ad62a726ccc5d70b9e0ddc2e985f30a5a37e41d8875b0e9e0de439090810ae615c449081331f42009c3ae82ad0aab00446ce42f98ba618f43a488d9100e1edc00b84b10bae173c1bb872f0aaa0eb41d385f10ea21d6c36787210e3e15cc2b8811b032a0f448f98da522d640ec87682f908f63acc15c8ff685f30be415c8d98a1db1d2446c880711320d143ae8625166515562eb85cf06ee17cc2968df907621d6c3a783790e4242048b5857312423a140998027055912c62e985cf0fca174c0bfc63d0e922364403886b0eba15540bf84b08f6f1edc6efc32b0646176487b47b7802e1a7c3eb80630ba61edc6ef8399074e4b4487685f2a2d71d748ca50edab4a0a246ff8dd304c1377e3ad87211bbd420638f872122561aec0158029003e24c23dbc5e90f6d022e04583b08f6f04dc3db4ddf8ae624846ef857098e3185c6384ee39fca3b8a83ec3ff1cc90d5e30583568c231cbca2b44ad8c2212b2538c54f296124d62858a7086d7140c49a436786ce0daa115c30304553e9611b8fa4818f012c06341b981be06e282ac807269d1f6e089834b0fb50b5608e82d520ad3f3e0e581092a653ede3638fb5907a194a7d9c0ef2572105400d95329f1f16947094f738bb23c2e87680d09dbf08dc7c74e638b1e14f4a034b498eba2cca517c0852a9528862d48e128b5f1cbca8b4595945e16542d78a208dc70a7c4b88def200214145a4456587be15943714e2383264202707d35127e131c61ed806297fb53b496e4bf38eba28b25efc15f1e152d7e0938e62933f082c4cf4b158e4a2d7c2ba47b79fee3ecc77e8eb3057226b2259cfb7255a4b041df84b281b7006c09880da8ed341f408e441584160e049bc4123aa4a280208ec20b09a63dca045c2051dbd005e1ec801725d61d74091918f0116005c8d484151d92174cab28af914aa2d14501825911e2236408d85cf0239105604581231fae1052091c01725d61cb49f180170b9e022c8d4918f0246) (q (ReplayFast.packedGroup 6 0x35e57c8ed51eea185c36785d316462c3446b881111b222641e58aff00c61b6c06b83850b0a2cda1e9cfd3073225ca1e5d0c90b9e176429682f8873b0ceca5e435fa2ca1e740e242f9882a1da40ce4239843a186a113c6c52272484a0f9c23915e504fe09f80450d1a1a2433d80250c2e07cc031822720a21b94305826d05ed089e1bf82b10d8a12ec2f385af0a4e1d4409b8a2d19d60c9467080e7063e56a428f41f3804a04fc30b822703e50bde372860b0bc9089e022867f0d1219ec2e785d3058e089ca758c6d17722a8462c8a3d0a8608ce08f8f30844f1b9488e42198a4e0fcc2b885770be60f2c87384e2827f009409f872f27fa089c10c8233052f1d743af92eb29aa2b82119c337044f009409f872f27fa04fc10c86a1004a089c2e98b2b0eba08cc2e787a90bb20aec726864b0dc245ca11cc7350e6e198455942338eba08642e982270ad6534c14b4227827e1cbc10c86a1004a185c2e98b2b00c61d7457c822710ba173c3d48b230bb21a7c59b81e3032e106c4f18029028a10dc7a04227804a086409f85d30d422cac3ae8af915e617e425d8943155e2c8ca89893f15fe09642ad828f066a236411c8233119622cc2a285470a861a9c24d9278827f086409f822721764bac1af903c844f0cdc09fc13f06f200941cb85cf05f209a43e485d90bae3c2a09fc219027e089c17b903d21760d7e19787370bf25734709880b100a22742af877085ef04fc9754227866e04fe01282270562086430b856705ee04fc39b93fd06be1d745ce8a2d064a23c41ce81f10d690d7e19787370bf2384c73185a90eba174c511413fa28a384c3ae813e85ef159c2aa8737065e1d742e983d2844f086417c856d2342534c3af8b408433009410c86cd0722086417b822706be3f941bf80250d9a09a49c4871d072e4acc4bd8a9b0bae1aca1afc21905ee089c7f2875d187a2a945de88b70ba63172113c35f091a1d74113448d8ba61d7452a856b07a61f947098b9d145a23c21e9ca8914da2a342c7848d1cc50f0e366908b0e3a1c641e1435f872e0b5a17bc567066d086610c82f706be3f94012872f0d8a4e248d086c5046e1d743af92eb175e15ac96f884d100a182c372873f27562064136861909d6189c83d435f866e0bde01282190c2e0d7c17b85d31656018c1e9875d15d90f4e24f875d11b231742cc825885ef009439786c52712174c17b875d052f2afc5278ad7052e274217bc0250d8a08dc3ae856b067e0f4c40584c5113a2ee45508c59052e0bda1afc2190dba174c1af875d21f91316372873f22d24eac2eb85d90c32411c83d435f8e5e009436293890b9e174c579825911b2206c442875d099e2bfc57c8b23164e150c0be84c50b822f642fa835e8cc308dc386421985f215b47f2875d0ebe40f485d8e131bb2213410c903e8adb0be419b42c786f2473438b871d0d8a0e5c4bd8a4b25661d6c0f38e7f0d6e0f8c1068fef09c20b1c1d842f98ace15b417c875d15a2384c527456d893e236452a82f90e91159e2e782f90eba159612c8b1b164e236429f886b145a159a1e1c29f25122eb496b8bea873b04dc5168cef19c209cc143827f0d3e337464d8cdb087a00d471740258c2e0092056c029032d0096056802506b31d7c1ce40ad815a011433d802506b2425a056c0ad004a0f0c0bf822f1eda0cbc3ae936918250f0e0568025078605fc117875d14fe16142e78385072e30048a98b96878702b4012817f045e3db419783d30eba303a056cfc7004b009433f8689008a05fc056875f222231f2056c025015a159433f8689008a19ec0bf822f06b22dec96f880d10e21d1c2b683c31c6d15960128689008a19eca75835921410096056817f004a1594117875d0ebe4bac19792df07a64da44058c7d1fca227430586e50c4a0f441ef83db2176018c960869b0bc915ae1988ef08acb15ac0bf822f0eba174c330856516f61bec19785af26d2324237dcc5915d2127c46c82590b3a28f2330c5d30eba29542fb92c91142227440788df0b9e27a412c456b82fe08bc3ae856b0cc21bec5ad813f1c251bee19792df26d2202c44e862507be31c461e86b98d360d62330cc3916f6307c4ad456b8eba0f4c964832f113e22845ad8871101e0f7c5af4025866e15ac3ae80250aca2cda2b5c73302fe08bc964889d11be1d243ae87b6815b02b481e80450cf60d640ba40ad899e02b40bf822f0aaa0cbc19f817f045e202c44e862507a215c42bb855123ad15563ae8a66815b05fc117903d015a4b7c3ae880b113a18941ef8a88815b29841ef8625113e174c43880ad14c5133e3ae8a5a86bf122c14586be855f0f7c2b54297823e167439a88f084331b942aa417f802e05fc10c900484f32b3c3a488d9100e1d7c37d421986be0a5c13c817f002e16ac03182af0d360c941bf91690e7e0e5c3ad83b103c2275c10780f1043219ac24342af802e05fc13c835f0b56018c14b90eb0d360c948b4873f0bb610bc248860f055e0b6c47280e8852f005c0bf827906be16ac0318297008a1a243308ec2852f09e41af801702fe16ac031869b0d720cdc3af875d207a301414b8ae086bf05fc13c88ff064a133c1bf835f0fad133e1bf8397099e0ec40f08f7f21122f0c37987230e8252bc4bd8e2302550d7e3af8b410eba40f480c8c4d14622ebc402880d0bb6047c40c87c518c6) (ReplayFast.packedGroup 6 0xf0463e90c507ad01b606b806d0e5e4ff405d422b89b2415a0f9c13129cd0676226872a817701b439780d7027e3dd449480bb04f6173c072c5d9023902ee09f806d0e5e035c30b80bb040e03940ce92190e82152c927912923da271c8b481dd8d3e08aa0cec0e5017604fc03680d703e6067439f806d01ae04fc3978929017603940f9819d0e420e04357829704b2236444c85710c2e0f441f993e9270628ec8348b7903b9067639783810d5e24a414b825911b222cc3ad86d10a1641cc956854d023606c421992210b9103961d380bb81ae04fc1c0806d0d5e03941d880bb249e178c18182c90dde3b5a05dc13f00da1cbc06b892907021abc07283b12a1a02ec39f875b0da21bbc0f9875d1dae079c815826b038a0bfc14b811b0f26096411688d9065a201c4598433068257bc86d94d6817704fc036872f01ae24a41c086af01ca3dd405d80cb17861c840f384bd038d02ee1c083b10d5e3dd476b832301762f0c26f930081cb04fc036872f01ae24a4072854b1eea0e6c1cc83810bb606741ea9533025e072a0cec5e114e9039609f80d700da1cbc49483810d5e0a5c0ce873f01ae04fc1c0806d0d5e1cbc4948297033a0e940724297919e16544e583a913b503961c0839b1eea1cbc14b954522520f540e580bb025e1e4c6fc85b529da0cf411280fd0ae250b426c828701c903f603c80fc87ab137ca0d429787360e641c081c514ea1e4c377850722250676036872f027e035c1c0825911b22264494839b070a1abc0ce93e9052e046c0e2954522490a5e3ae88d71022236440395ef093e120457c8a211645067646b881111b206744ef8af716421b6c57e419d9036201c24f83d3157502ee1c081cb0f3e04bc2ee819c80db04fc06b83810c2e01b436693fd1f121c740e480bb0473151c10ac6cd07023e249fe871d039242d405092cb0f3e042410a84a507610856a99875904d907261c08397073e4acc80a875a81770e043668f89039206fc05d41c9a6de08e472e40bb87021b3405092cb0f3e0424275406d827e0e0406b80bb040e080403690b51f12072489c822703a337e43ad41c9827e0e0405d806d1f1206fc3a883d522e2081c10080c91c3608540e483d5027e03248b885db03a108560ad8d011afe35446a283a704fe09cc1748d591a5234ec0ec82150fb501b61ea813f017645c406b82070d8a01b426289c70bb645a40e8ca5504b2103446c861703a21d7c55a875d052e2d5a262c3d501ae1b143f2825911b207442ad875f0c2e158455a44338dba127c4788abc881b156c7f24349821254fa05dc40d074a10341cb839b07aa04fc06b83810c2e02ec3a586c50692025c26f84dd09ae37e42198503027e15540e2811b09891556879813f0c2e54cc9708027005241142aa86ef0a0e157c2ac8e031fb9157e143869b0dbd155630b86150eae1caa240c8b3093e1b744ea89e305e2277a219c0970bba37e2210c481050e11fa1a4c3970d8a43cc1c0835f0736067c0e5879f2a8242c408495df2a7e04e40ce802f0bba37e407e806313fa176c7cc8e85086609cc34f87951c0a18fc7f382eb1d3a3a7c21040bb827e0e0406b840d06be0e6c1cc83d50ea20d2404b8df90176140e2f0812a817704fc06b840d072e42d426783811f120e6c1cc83d506be1d441a480971bf213f470d825911b202ec3688e3303a31b7424f8ade8177140c2838d6b1832340468a8d791aa2360403081d101750d261c0819f03961e7c08495df2a7e04e45c8802f13fa32cc68083491a29133e1cb839b099e025c1138df8899f0e0426781ca881b0f5409f80d70c2e1032262c25911b21d74403813f0192428424f95ee894b3e243ad81e7060626940ce85c709c910361c083b1033e1314815828506560c8c14180c9094a02742aa84df12fa122420680628aab1d4468b8d2b196a00d41a489c72bd6340a252c3810762072c3cf81092a7e079c76b819d09fa12942714547840e080436680a1064a40a49b7829b01a2129c92980470a4236242ff93cc8a8b1b8c58b44ebaa8204e400e955c895712aca2040fd812e0cac29480fc899f1e7c084953f222e0672262c381033e47341d8902b050a0a0c68b8d2b1ab632d40e9803522be0d240b48d0319de261c1f0c10729790f5606b834f827e085e10585cf0bae176476b8fd31bf2262404b811c820b54545f540d7827e035c1e584c5020a1d749758ec3189a3dd42a592a10d8e15c408d8fe507a24bec9a64105898a04fc1e5875d0ebe29541ac829725d62b844268fe5065e127c11b93150c7e1cfc3728813101620143ad889d10320e141cb8625069e0d445d783e107aa57c49018105042d131626280d687970f2c24dc325093513163ae87b7066d126e1058fd30b9e26245cd43cb841643242e785d70bb23b5c7e989891f66047206bc13f04b2236446b88071036204406b849f0eba0f2c1ac8ac9064a126a1e5ca550ebe1d7412c88d9093e235c408881b100e226409f93c707960c9424d90bb25d63dd419786c7190217e4486938289370e041058fd313120e142b583d313e62d142e990d717490f2e09f861715a22adc5708f750ba64d3436783cb02364fdc9f4448da27240021e9d15b0db242321e5c32f13a22b5c37d835b21ad035e12c88d9113204fc30b875d066e2c349e38b1b1eea278c06b83250d8e0f4c36e937f00c5)))) (q (q (ReplayFast.packedGroup 6 0x2e45758aa316722df4197806f19123d1404483790686202c40687f30f8a25e40d6828b02ee0e5c1b9406f8e5a220c9c485cf18de02e45518b7d16722bac5dd817d00de18e210bd0c1147d01be05c82171926174c62d806f1671085e2e78c6f16fa2ce405c8aa315d624145dd817d042e03fa486d34f147d2416441872d2711220e2e78c6f0ba6316c2a18b7d16720cbc57580b915461d3c36186c91926304424a80890bb23ee45dd89050f5207bc0bb8882920b1ea41cb81970762009c19d91928e1714fc79846399822507c51f4561a9e628fa10bca3f103a20249a740b99672459c10b80b88637202498a40b9817213ac62d8c891e8a2df4197916704162bac51f8145262a201440890d7070a1c2c7e9898704ee0a0c18d8f0889d7174c8b342fd87a248ec49740b998222df4197916704160e04575872d234a324c05c8c3b147e13ac40e8887120a2eec9c4863902360d0440288110ac2316c91d863305fa43222b0cb7d065e435c1c2870b02ee063c2b04639a54207149568c5b02ee15869958c6e89d72df451f872d065e202440a92df269a08bc08d954b2542316c86b838520ae3f4c96682850036013c2758638817330445be80b910121576a718a3e817315748b391a519262bac40e8887120a2eec2e985cf0f524f64a178c6e80df2a8c03783d107ea0ffc61d8561017101be55181f900de08bc637915702fa150c4028f872196242614589ed0b812416198828f1c220d740bb83850e173f4c1058381038a046c0e380ed010a0bfc18983bb15d6029c73a8c89046e1c2c1a243bb864a3f4a17ecaeb09fa082c59c82fd077614cc07d89888777509c644800d0d3e08dc695892885fb13f4293852d17d610547e989a905fa292438e87232abe4e2206ec0dd077523fe48e806d118d23c6776845e91d313f482e48e787ee2cd225ec4bd1d991d9600e876491cb38047e248df970601b45ba44cf899e2ac2467c20b1fa64b3c3cf48b78eba01323a3c3811ce90136031872d0e8e29ec5fb83812382005c02683971c960e04444c20b205501365fb80630e5a1d1c53d83812382005c3af8be12192173c02695fd02391d1e58488b711122fdc2e98747101e238450182588e8f2fdc0cf874702fe08bc96f8b4c916f392c5fb488997ee067c3a3817f045e2d3496f880b10b6018c33d80450fc20f44361860511121cbc5e2908b27122b144a38eb491132f3c5fb819f0e8e05fc1178127068a20344388b1f11361d7c2e98be08e8f233c45b8bf7119e2f3c4448be90cf6463c3a38044919f22245f48bf707fe312c4448be9033e1b243968bf714aa1d7c467938917c22b545c985d30236280c47848cf87fe07e411786c90e5a2fdc52a875f27122f845c985d3140629623a3c7e1169a08bc1e8832f0e8e361245bcbf7179e1d7c5f08e130ba62c42137c28f04bf400c8ad40718d961814a8d829f03f209bc038825e913f0de49f0489b97aa1d745eb4899851e43ec8ad48898c2e018a426c6030d3220ee48480168bd737ec6ed8461088e37d210fc21f0bd51f6e17590208faf18fc28447ab8396071c08495de8f3b4ab42b985770aa23b1a3cac0c90555093e0b281671bd9087610e824e8a8b0e5c2a282d68f2717e48248519110e222444d885b0c3e1bdc9d1476987f207e239ac6c91f051c3683d8101218e138237dc23715f51b8e11b92228dc3149c6e046df93a60a3c4fa42d9885e1d0c2e5404d809a20ec4d882d90ea11ace9fc8aab0d661eac0b58dba8d672aac4738da08d5f514c474816d02c23712346c01b1d0119b6812819721490f1e1e384368ccb19b400b4661a7de005a329cbf3118d186e76d89d28c2b009c00d824e8bcb078c6d589fe8b2b2ffc2c68bc6848b09142ca85708b8f31fc6428c651dea2ecc64142458d961824122863a8b2b1c9412689968adb06549d74247848e0b6a2b3c28b26a515865f8858d1875157e15d85728ab7028c00d804d1411155634e879107ea27ec3f585cf20f1144628889d28a8f2fc462d8c3b0ede3042291c5fb233914465058137118e02a46ea89c28a0729c448190b9283913ae5d18b1489cb2fbc27244dfa17e06ba26bcc3b024e2a8a267cad3024e2942262c76115e112f60018a1b05723b621e3c195078d12ae528811f13a512a640588050fe62064161913f2119129e0be8b28894b0a2c0429184893f19945784481832a243a219c433060511360988e4f0ae910ce09883fb0ae9108e36280c3094e148c0a1440d94e22f9c20081310aed0fde59f867d16710f562c694b887a72cbc78f8b1c87970dfc72143a9a06e32142888bf6874b0144127434f851e3e9470840db8e3a54e204dc09b01b50d2604f83f702990c0e8478e6485ef439448280b4852f201c40d83d284d702841c192cb0692071a0cec60b0d361ba48e1413f849e08748fa40fd895200b206bd15d05a502ee362837d256e12aa036c13f00da02ec1e5406d80da1a3430b806301ae04fc022867b20a245a417b87f904ca3eda06bc06d0d1a185c03180bb008a19ec09f90510c160e0439f91690dca377417b87f90eb6194c12e8397040e42cc35e917f0e96108c9de819c81770d3c036868d0c2e018c02286c5027e0e047c480bb0402081c1d391390eb502ee1c080450d8a3e2485a8f750cfe1a2430b80fd099e0ec43ad83230dca271ca7590ff1c6e) (q (ReplayFast.packedGroup 6 0x15c43168633002e281480888f0923b17842c947b79eea1b0c3ce872f27c612cc098856f07f255442b889f70526029c3cf90730a0e44123cec72f27c63dd436184b3026215bc29792b907f255449608571052641d43cf456f8b9e43242ec92b9023912ce1c085770f3a448c064424d8e5e4f8c281824d07f212cc9568573254214ec39487b727c60f4458c89f510fe28a44e18a0b140a29140be85131f56132a259c4050266042c084897b080a04cc08580270ade0fe43978dcb096618148d385930b9e3abc488cf4f231912ce1fc83f10e5e12cc25b82ad1222005c31591a7163109362818577258215c40ca810d0e4a1ca400e824d00a2012c9cc801703f21d3c25b9041055a2446521887f11b61b7c747490f87f24a94486c0510219241648c86dc91d758ecae783b0871704841c5841b1369239e0b48bde91b745d45214885865e0f52441cb99177d21fe50595f3138504d60be813490cb0e5447a46fb8df62dda1bac74d0e3a0dd231cd35726cd1866106820522d243da0c3d5d1295a061a2ddc75f206516a646391268963175c6fc40f7838e0bfc07780f680e34ec43d540258c3212c43618639164e1cb40128b1b00e221b482b8a5b13c616a40d0407180e22bfc30c84b115f20cd431c8b27004a2c6c2c1817d234a296a2c1c887103a3ffa2b2c72d0dca45a439f858289631b740388aff0c722c9c30c802516362be42b28a5b02fa12c440e888701fe51cc55781f5161912c602280251636236c25882588acb011436e807115fe18e430c872d20ae1d1c365801721362abca9a862f051e52947ef40718aca18642dd86dd049201c22b2c6190b761b74361872d275215923ddc8eb002d15960128b1b09620cdc52d8aaf0b761b7431c8619004a15948c78c4b045e0f4486f886f0fe60b1c5868a831d5d159631c80250ac916ee2dd83368f6f25844bd45bb8d42011431c86190e5a0de48e0909b004a2c6c31c8b270a7e174c2dd8b23110e163c46d82588c73173c19b45c187a2312a2d0c37905320e4c1b94025866e1edc71686390f7605fc52d85d31646150c39780251666170444388db04b218e433d8045189616841fc90d08b8316dc2e0909b0b7517063618751271217023ddc6190ba62c8c31c8b0d234a1b74022825911b2221448c46818d8a3dd231cc5030c3301b459945c19ce62bfc2458b728b431b0c3dd87e0822305540888a52836f012c08481b70265160e30186c31b2a18646cf87f7051a4c14432858311811586547841b14f9157659888e6852b037c14a803522ed151e0958d7e8a630cc4ab144eb8be214c207bc4dd01ee4ae226bc3832a4107de340918c81c7038c0fb448d806e20d21e9c5a107a511d628580d08787041caef436f86de3bcc51c436f8cfe40ba190c045008d043609b8133021a15c217ecec310fd09b66778750829b082c05086cd0dc209ac0a64215842a4ff410382010e3244e4136426784b636e210bc9fb212a2822090c12113f229cc08f8b0283eb0dfc73a41b197e60c020a3c3831ce904d6ab888052196206493b8fd5250901be0c880d1032e0a646f74047808e07d409a8bbb00de0dfc13481b11cea19a44058c8907861c744588c9306de17e40a34047808e07d409a8bbb00de304416b8c9322ce06c440290cb0b9e174c637891918b506c60238aa3167224345be404783ea325409a8bbb00de0dfc02380c1019e0a64190837326de3f4c0c78c110a6a31fc6378515042e06c40d98a3f130e461416d8c93096a12547a1827d1df2057c71a421783ea01bc023832117d9011e02381f516fa2ce41978135177601bc10b8eb1018612346498bc30e461c5c398927b0e82292c4bd877d18de316c145818b1822150c24a8f850bf22c4c644404783ea04d45dd806f008e085e0668189277637bc391829f0de61d6a023c04703ea2df459c832f026a2eec0378eb1018612346498bc30e461c5c398927b0e82292c3be8c6f18b60a2c2a18f850b7617e44438c8910da39a42a3404783ea04d45dd806f091625c44ab8c9318de1254608804709fa3ac20fac135072e2eea09ac06f07b204d459c81f518de30ec51f821711e504d603785af026907d603781350d8e0dfc0fa89b3187507d60fa8b38842f459c2e985b283eb2df42ed856118b504d66448c93026a30ec59c81f5042e13ac74841f58a7e07d463742178bf22df4ac188050ab907d629e85db18b504d66448c930bf22df419a806f06fe390c608813518de12548b385d318b63a442a19238826b173c8b340b9823e4d3c0fa84de80df459c5be8b3900de30ec51f94f30ba6316a037c217192601bc6448aeb16fa2ce419780b904322fc41338c5b026a135a133d2a108ea48ea09ac73d0a86099ca7440b980de322410b8c930bf23d145be8b39065e2bac05c8aa31822022409a8c6f092a4bf41e882fd18b63a442bb8543023653f209ac0b9026a085e10b84d78b9e31ba10bc0b915d62a8c59c8b7d09ae30440448639177605f410b44d78c722eec0378c891e8a2df459c832f01722a8c26b85cf18de05f444183430b8220342a187c51fda316a441c883154517061a18805101a432c3e285c1035a3f84245808520ed135e0378c891e8a2df459c832f017230ec26b8343101a21c42e785d318de16cc86c4639817218e41638c108c732ce405c8aa30c72220e08f8a3e8c73) (ReplayFast.packedGroup 6 0x19fc022805902fe4bc413f827d07063acc35689ce80b30a142f983af074e0eb4045820d00da19fc25d84810432018c90280590ae615dc39084010eb645a403d869f11e101668739083070638940de85eb1c7609cc02c821311c90a16022867f00da2d843a488d9100e1cbc1428205075a0e9c1d787510d9e13648e285710aee241c39485511c9a046c8eb801d06e220da142c41d00da19fc14285730aee25843ee9061018a1acc4dd428587060a140bf4383a9ba475a142c0450cfe01b45b0874911b2201c39782190a56262c031828502661e844c84285832a4814abc801b124210043cc8dff22a21a7c14282730e9e0e0c4de83b09323046c086813309b2009c9c4922f106f0ab45a18e85155900060008eb28fcb19fc022868984b22364403834513bd1a0e54b81ab18c515be24d856e8cff43ac58c867f00da1d742ceca370b3a314a33fc7e5165627a46d4890f21f215be5e6856e87af440473241c3a2b6276a02bc48100ad05d613f87e0825304a408d836f0aba049408f8a2102ea19fc50192a1038632144a383d683874a841c081c503c6070a33fca032542011c1b7867d070207140f1876118f6070e2bb90c920c21aca0bac36f0236157408f81250252280c510836f008e15740ba81c3191e17dc10585b9a54231841978c8503d60f5e9568c7483d7508c49f85b91bed070e023867d041645820baca2102ea25141058c7a82eb011c33e8b8282530dbc2ae81251406047c08d817525420574094875d00da082c65c415d83861a240ae90fe838705ec4c8814518a105ee33f8683132205760a283d68253046c006836f0aba0494501811f02ea070c0ae812900d605ea094c06d254236ec0f58129106e15da0f5ca09200905761b7855d024a280c08f800d023607bc0b5815d02d228240f5817525424ab450d836f00da0e044c88c7718a2319ca9181c483874a840e141eb801a286c02341c3930e056ca5681c303d602fcacd857494374a842b98577295a373c1388a1a9443387c54f4a09a54228242bb4a1b9b9e3c8c23786451e7d282620e88371b9d280e8698c331d790dbe1b78a3d146a27ee344804693f33c843268f3c93ef01548f649f5a5d62dc2481c3ff15aa240c028890693e74d1411b8f9a93e327d43ae89f293db22dc50249e99206005a460d0c904162f2c3cf4853865e2542033ce690d964bcca9f863a8017002c03343838e362302071c1d301c509161fc824481370e0c04d435986b2214a246c45b091913ae07c84ea8c7b18f474846e7804a2cfa005c6e70015128625088fc84ab084c12a498b8096372249ac71f2255045639681148fb7082c49a47139d723a2a385c43d1fe51bbe093870a8d4f00d474487da8acb3e3c85d44338dca1cfc6d7856486cf0e0442183b103c2404217dc54b086506ae24a817d22b6201486585be807f08dc2fc8331051e455c7c3949b1016201401f87f3116220644bc82bd0d4e1aac90180d9034a130417d84f503ae44ca0d4d4ed1315036e8b4945f0e7e0e5c3ad86ef0dca06ac06d8a9903521ea40bb81e716e228cc08f934f1dae2034993891a835306ac39f9169072e1d6c37786e501b62a64a2f836702ee079c194891b03de28cc08f81a90f8220249a68b7086cf06ac39f9169072e1d6c37786e501b62a6477186d128be37bc1458b71146600e49a792c718f5036e77183970eb61b440648eb1039206242f185df01b637bc6278c6510a60a2c9c8891883571d840d58c8f0e5a1cfc1cb875b0dca1c4c9f180c906ce1ea2389c7610356323c396873f072e1d6c372837928be37bc5c183d9019212844f48aa883571d8439f83970eb61b9477186ef0da245a4a2f86170bf21c4c57889ed13e20cfca4d880b101a22c43e28f8d0d4e0a2c6f7817703ce4044758832925ae2aa448d885303de13040d549f18bf21cfc1cb875b0dde1b448b4822f064a2e0c522891b03c22b0c75882db15520a2c87d934e93db27c4a2f47138e7e0e5c3ad86e51dc617e430b876128be0ac411b80c90f5205dc38989ed13e30cbc46f49ed867e201486587710b7a31d42ed8b830e7a3182389c761155208dc15885f9072e1d6c36883790e260cfc40588b10d4e0a2c5258b830e3a12844f4c5db18c2150452249e3a6823784a9b49df8eba00924edce451761275633e804693a30cbc6f8934c939b2ae45588ad3185e29424e5c9cd151d26d64e98ab1024a2b4a4d4cffb0ad126965d389f5028a2d1a4bed373099524165948905164925ce72f8b3e92e3318485b8b82920b2414587495b96522a4c9a78b6a92af2ac456c895715711bee37d8ab892af0cbc0a28341100a2034408877521ae3ce40b84947a8be1cbc3b08c61128e305c5c1893f216e150424a887715523b8c40383811eea4b7ca9086c32a06323a4a3c76118c2517c39793fd1ece2e0c85b854110ee2aa44038747262a323a49fd4a7216d24be04480b8923b047c54c47b7a53e005a3cec3f918950936397850327c609347ba86c3096604c45e6856f0f3a176c96083f90b251e76281824d0e5e4f8c7ba86c3179a1e7425981310ade1edc48e893f040e24ba49fc72f27c63dd436184b3025e2f340a481310ade27fc9bd8ea1259a02fc4fb861100261d042a591030eb215c4703833d29da18b48719466925f1cbc9f18df91eea1b0c259813100f641cc100854b249e))) (q (q (ReplayFast.packedGroup 6 0x20639780470102020c34280b711b606d422f40b7a05a3ab47a38e3902ce21fa041caf1192e1b9c63a8c1715520d1424a929a810301340238bf521ea2c2c36985fb1f2a1a9203fce43026e0284aa0407d820a02dc05d8105010602dc03e825900fe08bc33289e9009a16944b5407f820a250c396807f01023e1c4aa837901f901f64a180b7231e253c1178249127201f404082c123924b7a041c105010602dc05dc06d1329020e0c988d9116621ac40387ef0f7e02dc03f807d1286253c0a38939269a020c08d92df134608bc33281f9002e198402683d112d6169420c9291130202ec4934147816e01fc03e92df269a08bc08d8017028e4fbc493929112d5020e05b808300fa020435582c10bf608bc426899c8327255446c881b123e009405b413b826e1cbc6eb41058eba02da05cc4d1257102de05b892b0172269c4d5813b127604144b7894900fe01f404092910f861fcc4588db1057d041605b892b027624ec05c89a7020a266439687e700fe020c03e8081271225244ac8e11103e1fcc42d88b107260b0470586aa827704144cc872d0fce422a082c7e70172269c94088b9027624ec082839112dd04ee15089488173252405b892b017224ec03f807d01021f9c09d837912b2247c40f88210fe6216c3e28979252226644b783931bd607e209dc0b912761d4403e80810e5e1cb44a4896f133204143fa8978817302dc495807d01020dfc2d786c712de0414410821512b20a7c05c875106ea33044a481930276049c66f40b9925601fc041807d130a49dc44687c70171085648f8948820b02dc495807f00fa1f1405cd291129102de05c807f010602dc10a8949052e269c2d7951712de1c640828959123e208444592770b9e2612082cbad0d8e0a7c0824297929202dc14b8999250222ec411891f06350a5e87c8215927608544d380b7070a02e4105838112920e74402891712a6538c197934d12de046c950897721ae204c14b831a873b01fc40c8e1106370e5c4ac42a180fa02044d04215927601f404091a5133225244a9897906361fc205bc94912a602e42e789850ba625dc2a18fd306260e0403f807d01020cbc192893b016e08dc15f89990fda469473a90cb134e41244b240b9922e08544c9898512920a8405c896e854304942d192968173264c3f3894900fa3dd449580b912a5085603f807d132625241508959123e207c41087f310b61f1410a892b252206b43f3896f02364aa41c9872f211624ea1c9c3d1010601f4040897913324b4c1ff8964842b25241508959123e207c458885b0fe601f40408393133225e4940893b134e08544b2928313550e4e1c0872d01f90a861bc83970b8a176c4bb82a11256063ca20927b0bbe0dcc3ad89010fb61adc3b342a1929201fc03e87e7136625bc09390d5252103f63f38750813b1b1427084e9013a03f2054c12b082a246c2f4812b05424d7419280a885430de410590c90a4a14b45f588f51cf606241ce8a9a84cf289429e856d025617a41aa915b101a21c4150820b21924d742968a0b055e28e487c839304cd0a8609585e90542282c9ae81ef0b9e13aa150c5170ada456c4068871144a14f409582af1472173c15081ab026a290a2b6cf9b0ada2c72275c4eb0a2e0a84ab58f9b0adb164459245179d2e270a275ca8b119a2c72253cceb19c21bfc6784415841a0cac48d4393872602a64638511026e02a400189cb0b223a621c9c1e708290db61c98f7f11e9099e2e782f88387070ca2841498b9e24d2088c5af01370dfc04d8e43022205fc12480cf0135044604d8e69019f01b42e990048137176c0a480cf064a1cbc9fe83d90e820bec2a5891b0026026c7a98575025e25d45098eba819f1d040a4872f27fa174c17d83a90a5e0f6410382010ba24044088869f001a3d2c06780d11bf20db413390071c7a237a067c0cf138d0db617d83d90ba24044006869f0ba61cbc9fe83a90a5e1d040688df904ce401c7e5876106962dc20a4c7df06fe390c2e9874105f6152c3978325094e246c1cb84eb03c2083c6de80eb0bb6493c7d380ad02922e2c2b683bd11f505263a0819706da00a40a495e50ca102b672a80ad06e5129e39782fb0e820dfc721854b0452198c28b442b894e2c0217dc97f05f648ec1fd83f906fe1cbc950952113210bee2a5872f0bc648ec2b987410b9611bc236842b025e0fa417d879b21c63efa4ddcb35153e31ac5db89612ad52646099810b14a525d6aa18f6892c3046c2b9490380da4012478c33f0dcd239619f9450908711bcadb48378d1e27b222fce27049f093c22f47dd8bb654ca2e3c5c7180d1ee639489748f430cac42147998ba21bb44e346438402004a2f5c7430c8512ae2558ab088eb078423a455192c2248488c85728a5707846de44b38a8617dc8f3445f9ba205bc78744398db6107614b881287af012c17b428582b223ac00d93e4845706f4863845e83e70a2c5254149804e006c85e8e9a81ef13642974059886e10e4015900c8003175c397867f008a01644f480f70002092c1d691fd120d000607b8903049609fc1bb8001120d03de105838121d2090c1eb40598e5e19fc0228059041643241c0828500c61074538822b03e6103429592c10ae201ec013872520b23e6407b827304fe079c3dc8148883b12cc1c1c1310add0a16397905704321b3a02cc41d00da) (ReplayFast.packedGroup 6 0x557c2b7801d05fe0aa4525829280ff014404c807f070602a2086c09900a2236c2df8a28815301fc08d8a39041601445058099148628641ef80a9010a1e7c0bb85cf1452551c8669472815301fc02890b10faa28e45058a1907be046c105819f0bce0264054818d2976577c09c8e7d1b2600bc47740a99416026451488db079a551a03fc099148628e4105838100a2282caa581c5010a05dc03f810d1432173c51488db015104361c0820b038a05dcaa5808500a204449fb8a250b9e02645218a0b1452236c2a184c9250e4122054c3df256251ca03fc381041607140bb954b010a02645218a390bf201445058f9b13a6186c1a789f127aa236c97e91230aee3dda028c07d004202645218f9b1226014403f89d3021a28e4054943f034904363a3805081533e6c04c802100a201fc4e98a430c3650fc1a289f10dbe202c40283310fe6206415e8ff506b901fe1928e5c80a300842f3809914863e6c4e1805100fe27c41bc8e75147202a415886cd0cd2390c09b832520520b74670808513d60a2c19783411016203445887c529ae06b40d782ef039e07f2054c099148601fc4f883791cea28e40288f9b0042274c30d8345101622744f98a45106e149c10c81370e023b4a03fc05100fe274c4e1809914863e6c2e78a2902fa4a74708407f80a21b341e581370b9e0dfc1aa89c3145205f48458cd70332032c06681e5064a022a028c09914863e6c489811b118e2b5451c805113e200fc1e589d280a30264521811b118e2b5451c85f92542289405a89ed0e5e19a430d8a45106e188444b88a3017a008e42e80468043008c010811b00a201fc050954a80ff008c1bf80510d9a00844d988c680a30144450880f047100861178f9b00424d8c0284021815227c4011837f0132290c0108a39045e3e6c72186691432291403f89c3026e49541a283dd1016281444e8527268a1c04675407f86fe082c03f92ca8153008c1bf8f9b045e02645218021147217e432e867b0a72202c44e8051209a45f41e8833106de20dc2b8814d0a4e28644e18c2d04ce218c5124051804228e404c8a43045e45f41e880231416259c50c93f700a2126c0864023948a3e6c4e980210132290c51c85f9045e05241a2880b113a1fcc4f98837045627c410a820b287e008c19986cf1eea02a2115d013113108560108a390132290c1178f9b13a605241a2880b113a45f41e889f3106e0dbc33d8809101e17e410a89eb0432149c1978a19185a1c5451241498042274c51c809914863e6c4898149118e1cbc01f89f127121b3c4f58219065e20dca69403f80fa00fa0a4c07d0236552c0a481a5807e27c20a4d43f13624322010c22f0e5a29140a4811b0472202c40288090fe6216c40c81a513e20de41ec93891cea274c3198021145e08aa010ca0b13a6046c04c89c310fe231c01092a90e0e236c26341a58e5a4f8c7cd833106aa026452189d30dbe0af4708953705820c4c1c281a51fa6270a11ccf9b045e4b7c4f54149845e3e6c7c98249110e1cb411780991486274c0a489f106f239d4505821520ae082c319822b010a27fcaa08177031e48ec514932b144908ae10587f105860c4c48d42159416274c3f887c1138621fc01081af062607bc48d41499f36274c45a881d0fe202645218a45045e0d5419882bd05e254dc14795350626011c1c282c11fa61a6443f88f9026e1c0c7704099829208bc7cd821513e20cc497b809914721b0c52281490456270c10a89f10c0a221c3b08a330472173c2e98eb51452289424590ce82934434519823913a6026451c8da70cf607e41e8822b138629140a4876907fe27b45058513220e21644248433049a174c2338047083628920a4d10d1466026451c81f907a208ac4e18f9b042a27c41988a19118e05240be954710da160a14bc95f0b5108e604c8a390d860da2115c099234a28e210ac0991472064e39681478d864e2204cca451f36185c0a389eb013227c41cb82d70c364f7c3e087f103260b1c91541938c2e186c4e9839706f2270c7cd8a0b10fe4abc010828b06260dcc430891a813327ac0a389c3148a0264372873f0eb60e143b08a330b9e174c51488dd144902664f580470e76185c1b78f9b065e051c4e18a4512a23aa44e9822f06fe1b1c7e18215144a04443cc8a190132064c50542159f360cbc4d98a192b9a14f435841938bee3e6c19883df1f3a1d8429f8a330293173c514414793d63e6c0a389f10662185c522814913a61b1c6f18a190472282c1ef8193008e39442fb8ea9112e4e1c117853d107a1e6451241938d8e45a48888fb5086105264f58f9b028e27c41988a45262a25444058805008e216c40c86e50e7e1d6c1c283a7211a480c0bb828b06ae37f49b28a0b0e9627fc2458bfd010a56f493f85cf1465051e30b8a451f360e5c4f5832f020a186c7548585008d04161cb83810a8a0a7c800809506e6079c89c40fd8b9e176c09540bb961e29740448ab08107014404181370eca265c85640b79efe275a041c13704fa18ac13f800100a204cc397909d2a4a020413b873f07f2164c1ff852f045601343a98558810318ac3084001921a0144099862b026e1cbc0ca890f04fa09fc1ff95250c660f440408765132e48b4117824912c605240004081826e0144099872f0c061cfca924001826e04240ca811b17ba12dc04085d30001)) (q (ReplayFast.packedGroup 6 0x942b58a9d18d22ed47248c528017240c2eb91690e7e0f3c04183290ba6176430680d104ca05fc366800b0756128a1efc5d722d20e5c7b9432986fe240c2eb861906521d641d843dd84b223643ae880702910ca62ec8328879f01b4802869f0bae01b433d80630ba6186450e85d904b23b5c46c891b100e277c5a1900b023e450a1d5d1690bb20f8a1c1cbfd097107463638f8922720742009ced700250ab61f984e28107020c03685cf200905260a48024821f2364087903c831b19fc0d241158cfe19e2087c86b10be42ec58f833681fb1d7419b903d0aca0132041c2ad0e5a0eac82b86331896020c07e862f0b9e1d1c36185db031a43e406486170496090c19e811507064b44297810f116d0e0e2e783cf04fa0e0a1e7d1af09f10eae2e780830756020c07e82ad045e173c19b90bb068a3dac9c0880f07a22384625874887571d7c19b8375937242ea156c5cf01061cb48c7801727fa1d1c36480fd026e4e241e783f50756369c1c78efd13c20ab44d68fe3051e0dd21d5c0170e5a47041d5872d0106005c3a386c9238203f42ed81852bd60eb41e6c137050e09cc1e64301826e48bc1d68e85135a0c021e7c72d002e1b2404180fd2382176c0c285df02b6005c36487470e5a48bc1d680170d9218ec30186090e3e242c09b8db9050e0f365f983c8810727a495692c10c663dd404141a5834a09621e5d07d17a507fe60e8b8f03fd0e9661f80470bf62fec61f9335184d038e0e982ed01c61f3c17f439d8bf614621cac54f079d0e4e2018016870710f48168e3f203a122424c92b91d650dd63af89da86d31cbc11089f7074a15d21b3c5d321750d763a083790f520e5c2ed80c90f92178c1a7c197278a008a091c72d02450cce38c872d241501f603e917a863701f492342ff80fa1e5a15ec07d225d0ade4ed875f1c8d0abe40c90cb02fa24249424245936e19ca058c245016231d2150c1e1123506963af88d9100e0692058cb27009a02c41bc806d16d231a473a8017045e0a842e98c45053e2a4496f880d101e21c44708b1f184a1e744d982590d8619fa14fc379072e2222058c06d18d21d7c631829f01610a863af8c62853f0a7c2e98c44853f2ea4593822f22ae203c470880d10e20a7c12c879d189630a4612429f8af219fc2c78e57184902c63dd80b1002e181c83c8790848b1d7412242678e46292c3d8873f072e1bcc54d94ae848b0a7c1338bdb1e6e174c5b5832f048a0abc6134245854231cc0888245188e31ac0f8849b008e19f439c802112b6202c56d880485430a8479b4105872e041416b42a18b5e309c5b582ff00410a7e1338983053e0a841cb83790eba0af418d8243056e40aa18dc02116d61a746d38fd70192309c17fc5d329e6311a15ec75d15ba2dac34e8a93057a369c20987a9180605dc04482c3a182008215eca9315ba0de41cb824b20564ed448785a91cea44da15bc3fd0fd6443a150c29f0eba2eac19882a11fae309c3b08c650ba60abe623932100410a8634e81f7045e2eac8ab880b0fe622c415041f784861a7436186050fd63ad471581f685431d84632822f15ba2eac6399535051e0af417882c106261c0c3838047010a26bc507429f853e1d74635429f80da2dac1978add046e4c54754880b100a011c45888190e7e1a6c14f8c7313c62eac1cb83790f521d6c28581e70da23b5ca6b83670516008a14fc73f0dca1fe46ee875b08520e5c3fb42678eba2ca2126c24d056e0ae46a0424d9a360ad468e42398e9a0ec210ad4dd25e507f650b88de82af0dbc17e815713aa1c4a0f2d4111595073e6398aa7177e55d462f41af9b1e20120d2d451168223920a6c6c30ea105262b588f0821b1d7482140b18e6a005a056c7bd06f22a6a055c4fd1c6102a65038c54813330dc6358b3526662dda033c38101960e540c48865038a071cad893111bdd01462e78c7a804706640cb801b0159008679380990042014403385cf11b602a44e9887f0046231c09b85110b52030406180ab01da12d400e8ee51da20aa41598edc8047019c02880a910fe02642e788db1452282c4e18a43004202c452280230e1e17ec023869713da144c2638855219641240bb817d0f5227c2011ca450e5e02a44e9809900a2173c46d8a2900ce270c5058a43021a0f449698855115e4cd49b880230dbd04360588a4500ce0144054887f0132173c46d8a2914163e6c91d8a250a86043495289ed0a26131c42c94e113d5043605885cf00a202641268067021a02a443f88db1b963aaa058c09900a2019c2e7810d015221fc46d8a0b0042290c51c861b0bf24bf47418dcb27ed02a604c80510b9e236c5148a0b148602a41ec8a390bf229140a482fb144a150c058414993da20dc1ed8b3d26e6187a086c4b7005600a400f854f126102a605483d9147102a62e78a29143214fc03388c700a2282c4e18f9b055e21cc40795cd13d501fe4a68ce480cf173c03f8a4500a2282c0108099148628a40338a190152043449e8046821b14fc5d940a99452019c50c853f0132014446d8a4504160e045058a43015202c65d981f1008d02a61e889ed214e52fca5e949f10a9019e04c805111b601fc522820b0702282c52180a907a20fe44f694bf10aa432c457810d26e205dc02381c50c0604bc03388c0815301fc0288021013202c458a863b0ae2082c1c087210e52) (ReplayFast.packedGroup 6 0x1cb4041899703261cac0ac833d07f254942ba4193802e18ac022822f034a0cdc33f92a70ebe1d74771835902361a0c72241598016005c0668149008a08bc0d285ab116d0526041800b002e033482980010e5a0522090c0cd0016048400b41478106002c00b80cd20a60004396814702931b0c3028eb517fa43ba0a3c001019a002c00b82430496051c090c22f0241051e3968f75132e18cc31485752a4a549a090c04522e20692086c9fd03010336005801700020e5c3ad80cd021a03244929199040e11d2086c00b00020e5c3ad872d06f2020c25081470f51033600083970eb650ec005872d06f2020c14f85d90f92128406887a9041a4662000c1210002002c0868017019a1cb404183810ea20a7c87485d9272a4b343ab8fd282430004005810d002e08bc3a087310e3e020c9788159005206540a48fa30336048412b85e9018a064c75a827f2569064e022875d004a296453641598002002c0868017019a1d04041814902b243bc2ec819902b619fc0228017045e1a2408d955721290566005810d002e020ca9a86c3126905261bc83972055048609b80010016043400b822f019a1d0439886c30c5e01142ec867f02b61d2446c8807024209f444941219f362fcc1a240018016043400b80cd0e7e1d0439887230106082c10681590e9e1b0c3178633008a19fc3a488d90292000413e91e480031c849818121000215d2090c741026e3e640908efc8293201c00b822f005600a4336814882b303343a0820502b60834105800b021a005c39f871f0e461c84041824b032601ec0ac8029032a065c7d1864b12f606f400b822f0c6210d4af08eb5008a1a24356838b204d0566005810d002e092c12180cd0e8208140ad820b045e020c0f389b306f2056408d8227062239cc3f24227802e092c48341e78326002c086801704961c7c20481bd84fe18d20c9c00b021a005c1258243019a1d04102815b04161c7c396808328c6243c1f58137271205660cc9557005904360058e75075a002c364871f021a043c31a410d801639d41f7810d07fe0de43a387410106425409b95eb11fa555a0a4c75d0291043606685d900160fd4066871f10761d5c14383ff0e8e1d042f984fd1dae17a409b815b04e6194c1e440cd8e821c7c005872d0106043436181e7032603341cc839b0eaa06644b4959d260a0a9c00b87350f6e07e40138bd3140213541d187d0819b064c005810d0d861c7c04181bd00160434361871f019a1f84087c27f0c75033638f810d00161d0436194690326098c0f387310e461c8404183ff17a6033405f819902b6043a066c7410e3e04340ac8083019a41ca087c137023242548c7810e819b033411341598326043438f800b04b20564143827d1075096600586c3010606f612c801682b3002c38f810d0d8651a414c906d00161d040868721283a04ac38f86c3069a0ec4af6829903ce06f40ac89870036028c3e841bd80161d04086873f1fd604ac38f86c3069a079c1e681bd10750a66005871f021a1b0c1a683b103ce064c3a087230e42020c05f819902b65074af6812b02320f3410b41938016064c086410f821e1d220dec27f037a22da12cceb520a643bc13f8ff083cf1d7c0058747002e08bc08686c31eea020c85d94510e821d749758a6b25be2034407887111c2310c2e08258821b020c3a0873f0cfe0114398874911ae1d7c3ae83371dc64bac086885f1b22318a0dac75b295e12b449a400b8016240a045c3811f9e1e7a005c00b0936022a0bdc39b0775022e005808b01960e6c76786428117002c041808b019e0e5c08e82f901de4322067c20b019d022e005820b0106022c067c5d70025022e1cc8397023a025c87b400b819e022c041800b120605ec37586ed036a079c036875d004a237c54e8bb51c3a28dc572941f181506d6041800b011601b448180cf02f61bb4375843d016216bc0f381b50ba6281a0f3c5271792411a0bdc90300da033c0458083001610f405885d302f60dfc2d786c7053a04dc50381b50bfe0d243a888fd2bd613c401641b591fe0ca433d849118362cc446482ce82f7240c2e9806d019e022c0058083036a05fc11786150336056435c8b610eba00945da8e1d146e321c2ce8a5902f63c120dac903019e002c362842326ba37cc3ad87170369033e022808b001601b448185d30cfe0b1402283aa81170a6404587a903ce0a641bc839700da020c067808b0cfe1ea4022800b0046065c0138615055205fc3d882c596560f3a045c903072e0de4163817f04ee099415185d701150a66067829885431a6ca3f429986f20e5c16b8045010619fc14c873f07be1ef415081e700da0dcc16283dd02fd0a661bc839705ae002c04183fd02fe100c1f1872314960a64162827d04fe104c283848688270e5c1bc808b04cd100e1cb84fd06f20b5c1f1872304ce292c2ec8c7887fb0de41cb82d7010609a41f1c7c90b990f7672183cf8eba2a740128e1318690eae33f8328869f0c941d8432982fe09e611783dc801709e4036800b00c600343ae88df153a00942e98c530b32096446c8807269e28da13cc00b001a01b45d0913d04f1002e005890322d2020c19486e507560de41cb90c30bb20d3a1d5c08300da0ca4372804500160f3c47e8f2d0eba2a746348bb519163d74572432980da240c39f80830eb6174c1c283970eba))))) (q (q (q (ReplayFast.packedGroup 6 0x82c00085cf00160e5c2e9820d004207841bc87210e46292c4bd82bb032e009c00d8029014a12dc01288c70b5201740378fa709fa103c2618b0f16a62ffca798bfa80bb000474c94470176272c2c894f312ae2d4c0448a68804b173c2af40178016009402e8083002e0e5c3ed875a81074224005802500ba020c2e2836b2151020e1cb837904ce3e7a02ec11106b9009600580250e82176c02e83790002036c1f1405d804a002c1cb924f0e8206fca1d835d03c2000410381c91d6224040c8871d0b42227c0d98faf084e091a012c00100420e5c005802501921f6c3ad87230e7e49ec4bd93d90b8e05dc0d98fa71d9610f405885bd110e21e43b08970804b58ec0008021025a0e5c0f08355223614ac10780b7026e231c06980eb0d5e3afc7738db31df601740ec82ed126e0e344138829228e1ffc17f938d0a1e0c72005c00b0e7e1b944a0400b80020e9c01280830146082c10091390eb6002c8aa907080170004051820b0016419a00bd27b170d002e00080470042028c1059461065e002c60b8c07218a2fec7ba86c30d8e30344a88aca80170004010814503de011c01280a304160e9c041820122721d6c38b94612c760eb41d7800b24f617740a681d101a23bbc17380c51e5e3ccc7a680fd0df21b547a5828704fe1a7c6e68f19087a00d44e4807d0712005c56040fd990a323c57885970bde4c52062c145065e07bc0a580fd190a323ca7985970bee4c54620880d0b721dd4a6d400b800200840a28047004a028c10583a70106080489c875b28c20cbc38f963b20e606d488590750a0e1b0c363800b207603140a580fd29e6321463a8947188103f628a895118f503164fc8f4c8147020c012963b0c7a00040108047075a0ebc1d381ef0146173c10291390eb61c8439187170bae17c43a881d106ee1b0c0628b250dce2bec05d81451ce239ac37f8e66818b000406680c5117e2e0c63a8c8f269a0cbc25940c58002008407e8a6916ee1bec06240fd80020084a7980fd186e15444bd89ba81fb0cbc2fb895114a22b740d7934e819b2d9c6308ad910a63152051c08303c2083a041c0252c760004010820d01f2020c59286e728a22bec58785970a2a1db2041c0eb040e083401280010042011c0f780831f4e1b1c814822f014603345478c6118aa031608f851a8147321402b851b18f5020e01080a301060312066d0330a8224ca062cb53180e1504540408381061d8484885411705028e7898c608107015c0514025800200841d781ef0f32176c2e980c101e2081c0758025020a020ca2f83590002028c3b08b83155224bc57840a396e22a64571934d0112137a041c0010ba6008445f876100af2474a284025804207bc0128c6513b6514453b8a98804b07bc01281ef0e82008439781110a9606a414690ef06d2015c2d680b101063a4c6c691d302da12f2041cab115822944255956a80af3a142624025918e1d843738bc1155255ac63a4017976e08dc580400b82a61b02000c00b07b2028c2e9800b002e015c062800107ea1a74878400180ae002c00b808300021cb40668025018a030c1c190af0e8e011407e40c580ae002c00b80a3019a020c0128747008a000439685d1018a043485780fc821b14141c140c58d921cb41fa94690d3a1c9c2ad8e0880af002c00b80a30e8e020c02b85d109fe14dc1fa86650d3a44ec16f4057819a00040128e1b0106002c00b874711fa0114364872d0a520cac07780570a06048c0628699030a0432062c00100161cb4012801701821b240c28bc280af03e4077832b002e14a400580cd0002009470d80830e8e23f408a805713fa04dc3af8e85018a293208ac001004a002c00b80cd0186020c396838301de1b2431584e681470334012800b002e1d1c04180a3008a0454117818c822b015c08a40a38016005c73a83a10016028c30180250bb2005c30387270e4a033433f80830002386c3a388fd0d9250ec5e190791dae03040a185f12bd6507409b8119212a06c2051c00b002e1b2428181210c760e4c00580170e8e1b2401280cd022a176473a867f0002386c04188fd0e5a175c0d3918701820e6405183008243005c00587470d92009406680010a060454091867f1c36020c47e80450e5a092c2eb85d90706461c76b80c10732028c273863103010456022811480af1b243db866107fe015a066c0250016005c3a380010e5a020c1bc83970f5212843ad40258016181400b86c90e8e00043968083004a0de41cb87c90eb612844bd833b019a51a410b827f02a21ee2066c01700161d1c16383970002020c7cf9198804b002c00b8747086603348c786050e6a1edc090875d004a15ac35a800b004a005c3a3874911b2201c516834082431cdc3998b59142229947c78b4a819b002c121801704c6002c09090b9028e002c12580010c0a005c3a386c9024603320a3c00b002e048413185572129048600b8263001610cc30286c900021cb4395833d043e51a450a95b70016005c000872d0c0a1cac19e952500361b24066ceb5019a002c0418001122a56743ac8605002e1b24a348747099a135409085d91e0244e2090c8fd1f3e0f2c3e840cd84fe522a00bc00100161cb40418017019a048436186051d6a170c5fe8221122a43ba090c0cd0242174c33f800b008a09e400b41218016052409080170496090c0a380cd0002) (q (ReplayFast.packedGroup 6 0x32d44618cd0822b08dc783410f86460cac4e3410d9b86336a07fc72d0e5e01b44f740eb846e3d9a031cca3195a193465b404d916e2c2c0758a7d01fe01345e880630e5a1ddc02c8bdb0dde2e541bc83971cea1d6c250801723321ea2026c0630eee043c302810d172a013458580eb14fa2f6c0be8115253e08bc8ab8805101a1d8415787c517c6150c7f6889a822b03ac53e80ff158e2f1c044810d172a2f6c0be8b0b05862d3a087cb0b021a2e5419880ff158e03ac53e804d17ea043c5e3877717b606ac7dc811b2542226a087cad5137e046c02385fb0da62262086c3790e5e03fc075804d0ec2018c5f18f170ba6173c4d98bc711362f6c361854317ea21743d4804702ee1b4c1ce40ff87b2018a075c04d01d63bda07ec0390cc6159c02340eb81d6469403140eb97ea2c2c76a8b950416179c0268381169e018c2e783d90e8e2f6c5638bc721ea039404280eb1016207c8ad86d901fd03ae14787f310b622c415f84c705e2234c82740c581b20ae418b40bd84fa0a1c31b409986720a92041d4512406276a037c5a52175016604c806f00b203ac39f8741008e020c2ae8b0f164a2cd42fb86670b220082041c10d00b201bc04191a501760a5a037c059010603ac03785cf0e8202649ec873f008e02f459a85f70e822c9457d87170e621b1482b82c714ba2c0401083350c7102f62e78b290e822c9457d91a5058e2974580842b066a160c4369367004102664ef80598002020c03785cf00b2026405e81f925163abca3891a5022a043448840bd80de173c04180590d861c5c12480bd03ee4ea408a40bd84fe01bc02c8099049208bc2e780830d861d049ec873f008e03ac38f87170fc24ad41e88eb5275223444af80bd024e000c4e683270112165205eca8f15522a042b0884714f9026602c871f018a01bc02c80830e82173c9ec80eb0e2e00842f48125013207e41e8856910e6203ca71915b168e14041634099845e26a41e8817480b3026439f804701d61d0405e806320d2003420d810f129a101c855900f10de4c1c02c889d203e3f049f4864701f9043e04c873f008e02f4031800d20d2020c07587410d8a1c3408740bd80de173c21e80b101321d049ec873f008e020c07587310e2e00840928de90b2221a405e811916ee2e0c1298b52823321d4408832f1b1e05141a986490afd02f69e986c5271253cc5a340998e8201bc2e793d90e7e011c075873116ce315419785f70ee22014a718020810703ac03785cf0e7e1d043918001008e4f640418025017a02640908c610cfa315204cc0eb00de173c0008083017a1cfc02380250e824f643988021024a04b413481191bd216444378869013222749c386fb259104b60928025025a37a443493872aca2ddc1718b52825b317c62a82e317fd048600080211bd24f4c437886911624e1cab28b83168e07cc9a9411996ce317c62a94e915b1043e2c694b481fb2ddc4428c54817b1b9c00080eb01061d04592873f008e01bc2e78b2915f600949ec87310bb200842c880bd11961dc4409886921ae06841c280cf14b902f60008083166a03ac03785cf16521d04592873f008e1b74369867d017a008457d8269066a2c04a1f8dc714b902f68bc82f5161d020e03780eb0b9e1cfc3a087310e3e011c9ec8083192e1b9c5c18c6118ea17ec1979387100a21a405e8c17092a1dbc026869d1b7e2bc496f948328f902f6037874118c21b9c075873f008e2e0c197871f0d92155402683d507a2043ca454083810603f408c80bd04d22ac205ec06f0e82173c9ec873f008e02f41ec8ab8817b17ec398832f119620c445288b126e2122c3c883d915b202f4563411987b22bba07ec0fd0106043457740fd80de173c041874127b21cfc023873101fa043455840fd8da617ec2e780fd065e20c4458935326e20a2c788866303ca046207ec5cf16d62ecc5a9408380de173c3a093d90e7e011c398872301062bec59489730dba17ec07e8b0f092a1464343817712f62c0207ec5fb0b9e39d43a3837914ba10ac50f8b00810701bc2e7874127b21cfc02380832aca2dac3698bb316a639d439f80470bf61d1c1bc8a690a622d1a041c06f0b9e1d049ec873f008e03ac3988723065e03f4090808318bd04862fd883111624d4c9b882f10516292c44140fd865e01bc2e7874127b21cfc02387311cea03f462f85fb106222c41788379174d04660588c730d0a106c29140fd810603ae03785cf0e7e1d0439880fd0002011c9ec8c27163a30845ae8c41065e03ac61f85fb0da6232ca0888a517f602f42aa8bd081d703f438b86c320ae03f40008b1d16ba01bc2e78c270e824f645458115173e0abc40280ea822b0b1c00b9198821b07d41bf90f90e821c7c4918dbf1f4e1a749d882850f4a008409b86b281fb01bc2e7873f0e821cc4000804727b22c746108b5d186e17dc19788cb112a20c4409888b1162043407e8c3f163a0cbc613837f04d200845fd83a521ae07ec824410d8e7e0004023806f0b9e309c5ae874118422c7461b85f71b1e201498a8ad281fb1c5ca8b40eba69e0082037c00100dd0316364946880df419c0378741189e031485d40d3802e246a037d0bb00de0316041945e814705d40fc4083a9e60082037c74122a901763699410804b17dc2fd8c8c802f0e5c1bc80170b9e082c10680250eb61f2423a4025802e) (ReplayFast.packedGroup 6 0xec09680b7002a1a6c6b64015806a02dc096803b087a18fc0a387190e2e068423b8d531ab619d49d280df002a0c3403980f90ef220e40a996031ae9068605b812d1cb600ea03ac43d028e01cc41a8075019634340b680c719c1066e10993b2807704b405b863f007a051c396872f009a064401d8d7f196603666a88d6b088a358420384db199e1424030c2731a7500ee026803d028e1cb43978197194e32a465682ed00c211046558407099a136c25d8caf193213cc01d80d9057241fc0e9906f193d065e02681470e5a1d34397874b08b6113c6ae8d4b080e136c1728cc9032b0ae438541919942348c2278d28830f051c653845b1a9105be66e8509000504b605b812d0e2e19643ad406f828e1d3429b852f115203bc0378d511a761424667406f809a1cbc037859e825b32d46bf80ff085e04b42f88147047103fe27d874d0e9601340ca8077034e15e40298dc304d9038e6a386a10529035e06b8e7681ab326414a8cc08197051c06f80d5198502de27e803d028e032c02080b71ac632d46a98d2b01be038c07c906f0be214d421e84bb00e61dec3c388331cee33443f18d75076e0f943a6874b1afe158c063826c81c7051c05b8d53196a00f469580df0196358c0208d1701fe1e0440080e3051103fe039848d0325038e0a38d531ab60bb438e874d1b0e447c0628d470562334418287f701de02ac1b840b7828e1d341d8872d0d3e11c421e803d019601040a389d70be2418c25d80e31a92352c6538d5101fe33840c38cc301aa0b4c8ae80b681ff05b47ab40e38e5a1a7c238803d0196010407f80e31a4503fe01e80cb00821cb434f843d0322037c039877b0f0e275c2f89063097611c473b80ff02de332207fc9d70be2418c25d803d01960104396869f087a064406f80730ef61e1c73b80f901fd0646396869f08e200f4065804101c632b2020c1911956010465040e393ae17c483184bb0e5a1a7c21e80cb007a038c6508d211a52037c039877b0f0e20cc70a8cdb016e32f40c3c18721cd02de2f8808d033e02da071c9d70be2418c25d82e701f2032c07180ff81fe05be0b781878be2028405b416f8be21cb4481872d16aa540c7a8823728bd03fe25d872d0d3e10f401e81470e9a1cbc3a582e509ce331c64c8ccf076a037c039877b10660f9c07f95031ea20acc11b8cc107a62f942e840e39cee1e3440080c481971cb483280cb08ee1a7a065c03d028e32d46a98d2b1ab635b406f8035002a41bc4eb85f1087a418c03984bb09b61dec66887871ced005665a8035028e354c176872d0e9a1cbc3a58d1703a6032c2798d751e6a0efc2668cd10faa005413640cb996a051c6a980df02dd00f639687190e2e1d2c01e8055034e06bc13f82650cea0004023814b019604fc35f829b01c505be0d0807c81c71d640a3874d1ee1032e01e8055034e09fc13287170e3219d40008047029613fc396872f0de6032c071816f0c8a32b46b5818706de055c67381670ba6485c67e416f807a099438b827f0e3201540d386750e5a038c0008047029613fc37980cb0e5e328c69d818706de055c0af81670ba6485c67b40e3807a099438b827f0e3201540d386750002011c0a584ff0de60c3c38e874d25660c2406081470e9635b465a8d531ab6351c0cb80e30a6a136c66882e1056a3d9a071cd7f028e354c06f8055034e35b40d78d7509e60184396874d0e5e1d2c29385f12b9607fc68b819f02de038a0cbc1a10099052e6b79600807b052c01e81970cf612120c3c67b0e5a066c09441618c8a011a0afcce70c8a337201ec03d0296065c0a3872d0e5e32cc6a88d6101be497c3c0880102be33b413282151a760ac4175831682bf1cb4397812911fe10bc0b08d0102be050a0b0c74d030d00f60a5867b032e12140da81b1195600f464d8dc302c205ac2bc8c9d2c76327a01ec147194e1cb4397826525e6085409b8ca3020e0ac40cf82eb193a059464f81bb193200f474f41b1836a10f40a3872d0e5e059c0de826525e6085408382b119f233dc17581b0837b06d40b7816d02ce1cbc66a8cd90b0e17c409541b58e5a1cbc1b78021085e01b450341b183621ff48a3884124be059c67d41b181be0c5a0a5c197087a051c396874d0e5e1d2c0d884711e5632d46a9803701be052c13682651a7a0bacacc878110020b4410a414b832e06c42388d7f1b8615e465a816d0e5e052a0d8c19704fe12120cdc7190e2e52520cbc27f009a066c0cb8cb4833706c4026845d033506c613f804d195606546b041af8e5a1cbc1df84cd081d069e396872f08d646220d2c7171b7106862278d7e83371164659419783260656232845b1ac5064e6b0845d1afd064601b80351a4106360c682cd195906362218451195506066b4844f1af105d622e8455196105662298cb282a30134396872f0e9635ec65a843f1ac6101c346838f009213920a6c71122b1052e80d81498eba00820a3c72d0e5e0ebc1418143028e04dc47f8cd9193605bc6764147875e0a0c0a1810f0292327c0a381e30295051e1418149075e327c0a1810f1102051c0a5cc9d02ca32ca0a4c3af0286043c0a4814b028e33cc0b38d1482971d3466c81c502be078c6794149875e050c087874d02c605a40a481c503c633520a4c3af028605bc0b1810f1a02051e3a6872f03c60f820a1c001004104b639785468243))) (q (ReplayFast.packedGroup 6 0x32c05c8d23197a13cc018807d05de0bb469687591a3d02e601a95990ef21dec41787871cee33243d684f3077218fc320849d2b1a334a05bc07f00de10f401e8147016e12ec26684db1a4a353406b8cca816f01fc01e800f00de11ac00a803b087a19ec0a3872d0e5e02dc07780e91e6a013c0cf8d671a4a353420780352b320ecc3bc877f10721f3c08b8d7709fe14d406885e7041207347468d10816f1cb439791bb00fe00f4007806f08d6005401d843d028e1d343a582e5016e57e40bf80b92bee036468e8cc319c23a6405d8115099d036649b803d02fe1d2c0a3874d05ca1cbc2d4800f007a05fc00a806f087a1cbc74c80bb01aa57fc66d91b71b8605b40938d090b16037206ac6a10cf61cb438b872f052a0ae426789e52786337a05cc74b028e1d34172872f1a4a35346658ce90572133a05bc0cb028e067c0438d251a9a332c922915d2379021e396874d0e5e0efc0d787d5016d01fe01e800f00de11ac00a803b0e5a1d34397807f195e0efc79a84cd035e1f5404380b79c9e31240e5403b8cf61c6438b830d0cde00ea03fc07f001e051c653806f08d613f433d80b701de03a45e5853501a2067c15885e70412327c32b81ed195102de03f91b100de11ac656803d1942051c6538015087a3264043819f237a1e248969603014b18fc13040879942051c6538c9905721d2c3a682e50e5a1cbc8dd95f902fe133c64d407f80de11ac65683b909e613f401e8ca1028e329c00a843d001e12ec26d8c991cee1e243c2912d105e4b54b01849d196e18fc350830d0de501be007872d001a00f40a3867b05120974026872f00de14bc2038dff09f619ac299808702fe23fc09b807e80df00f40a3800f0cf61cb4144800d009a1a3c38b874d0e5e1d2c38d80a509fe19ac0c6868d078a136ca82806f05ca17a447588ff1e1a448c7de40a5801e1cb4006804d0cf600f40a387190e2e1d343a5866f016e3adc05285a705ca32cc52b8192816f19ec38c874b0b62011465986bb099a064a052c04d001e19ec01e81470e5a3adc76085a71a5232cc6a882b90326136c6674087828e1cb438c874b01de20f446786bd00c60114760406f99ce114464d4065994218746554063828e09346618cbd05663302030c30d09fe003c01e81470e5a1c643a6874b0de61a84000903b04c20b7435f801d13ca02e41268cc301aa32f201dc25b03490056007867b007a051c144400f89fa003c21e8015007a00ec6bf8d2908ee11c46b080611ad601943ac8d808077018c007843d002a00f40378087014a11dc02080ff016e038c06c81470e9a1d2c16e8839221203e409080df2b323d8c01d87811a6a34bc4008d97052a0acc14885790d421d842f8867f15c503e668c86771a3502de21e80f90ef220e488480b7087a051c08681219a9634c46a483b50335043621e8f63007634d41da841f09ee1d6469f40ff807a003c00a806300de021c13980a481f3051c41a95991a19038e07c8b8481b31de421e959900e902de21e8d231a420ed420f84f70eb234b2052c43d028e354c69584851ada037c01a80730ef21dec41c91090f0e580c7b18d751a7a57dc05280e2810f01bc031800f087a005401e814708e211ac6a98d2b0082037c03987790ef644243c38f631a7a02946a382950d4220940438d830d4635d2052c30b1a56051c6a9874d0e96088c47480f901de345c1728cd1259e46f40d18d06810f051c2388d53141a2a1425d8e7719a101be031800f087a005401e81470e9a1d2c31f806f08e211ac7958d530082037c039877b1066021caed843b1aea007c1d980b704da158c1f284bb0982334407780a525722c1c58282dc816f1cbc8584087801e10f401e806f08d601040318471028e354c06f80730ef61f4c3bc87a3229a18fc00a85790e9a1d2c6e1826d1a56051c6a98385051240ec1b291651a8e084468182b305d22a1c0b381d50f9a08ea037c063001e10f401e81470e9a1d2c0378d531a5612146b680df006a021c2bc8dc305e609b46ba8053035d021e007806f007a18fc00a84851a56051c6a9843d0e9a1d2c144903b06ca0c2c16e8d47004e46c48c58bcb056607a425d81df049e0482037c72f00de04ac01e8015001e11dc3ac87170e3615e42c48dc304e645946738cdb19ca33740438cf080df0054007852d1bf1018e00a8759196a003c238806f04e6018a037c00f196a1a6c02dc001008d003e00a803d028e1cb402680b70d3e18fc02d8ca7196632840378cab088232b427d86590cbe32dc6518f630a121f6464c884f01de42642998caf0976003c652830711d101be6508cb3028e329c026872d0e9a1cbc3a5840709b60b940ca8c9880b71cb401e80b70d3e18fc02680d909f6016c694845b1a4201dc0d3857900a6043202dc72d007a02dc0a3869f0c7e036432f865909f6005402d806f00ee069c52b857900a6370c0b78ce080df013400a872d007a02dc34f863f01b2196432f805b08b613ec037872f030e34d47b191090ef2589c00085d30b4e166c610405b89f6016c0a38d511b0234ec06f82ef04aa14243ec914b199e213c077909914ae14cc6b98d610976003c27a8d45057a073458240d9816e01340a3872d0e5e06440cb80d8816f32d46958d7f01fe065a01dc1471a963d8c69b4015816e00f401d80150d3634aa00ac03b016e005434d8cb4802b) (q (ReplayFast.packedGroup 6 0x328c0208cab00da0a24650869f0c7e142464c8a5700c901b621e872d0e5e00f40208cab001e32c49e683bd00cb32b42238cb28083003c01e8159196100f6007803d00823d946bc4061837604da020c00f007a10f40c0872d0e5e101c00780091a7200543a583bd14ae4f3491e8ccd0fae349a01ec43d002a0024396872f08ae112c231803d1a7a34d469b840714ae1f2c05784bb197e346469f82ef0dfe23b201ec03d04fe277201ec01508c210f400481470e5a0a2434f8d290c7e112c2308457087a3d8c3ec87871ac21cb43978407097639dc6b58a57199d005600781471a9e329c8a48015028500ee3978136802b00543bd8787028e00ec670816d1aa100ee0a3872d0e5e42c409b819f0076330c0188e19011a352425d87d480771cbc09b8147297606ec0838d0d02c633e200ac1470e5a1cbc0a08d49002a491416980731a3a330c0198ce1042a42c409b80a10fa900560a384611aa10046004800f028e32c469c8d4f1a4e45240598f62801300240078147002a353c01e8011056640ec6a14011828e003c004801504e635ec132874d0e96004401d4015802a0024132804120760ac4139806300c20194396872f06de04a466d90e7009604e4684810702c633d2032c14700021cb42ae8237191e1c1437b8d55061a098401381470e5a1cbc09494bb19c101860a38d531a560acc6a3404184e609940a3800f002a4524004874d0e9640ec16e803b1aa634ac6a3803505d242143fe914700e6050421e91b5086a358a01dc72d0002279200ac265001209cc65a80010e5a051c653800f19621c14647874d0e963284a818011a0760b72004c00900ca09cc0a3800f002200ec004863f0e9a1d2c6bd80151b0619ac6b691b500c2099402040158e321c5c36880150cdd004601d8009001e01b4008865f0cd635ec6c18015802a099469540158dfe0bbc396872f002a10f422b8d63080e295c25d88ed19a1005601a86ff0dce0bbc396895d2b3208dc3c18c8f10ce1d7c28e4011828e003c036914904ba00ec004863f0e5a09cc6bd8d6d274a46d403084ef0da20f44ae292671a5600d4acc87790ef620e43e996031aea3cd400a8d4700220a54208823c80db0024032c273196901868da8483009901061728d2b1e6a00d4acc8d75233e460a01dc009001e051c6a98d4f194e197c6a5844b0d360132004c2650076051c0048ca7001e353c231863f1a3a20ac3c088ad00d900ee0a38009001e1c046a740158d6e2242004c63f001e005400486f90e0a35f4335800f0cf635a4228804d0906051c8a4872d0e9a1d2c132803d006a4914300877b1ae21e1c28283bf1e6a33341728e77237a12ec0cf939d015650d2004c0150c7e003c01d843d00820bbc132806d028e452431f88a7111e20e43c18073248a002401e8d2d118a19ac69140418c7e0054007803b087a051c8a4806d1156460201ec2651a4d00ee396872f009a05d422884631ad2357c8c4866b080e295c02a8d7d0976333401d8d26802b003c396872f19621c1400a804d02ea11246558cad080e295c8c4866b0976326402a8cb7194200ee17788ec802b003c6588705196619ec007872f290e406a007c1470e5a1cbc01e800f0cf601bc01d8485002a329c65980650512010432d842f196e1be47cb8c8e808300f40a3800f0cf601bc01d8015194e0194144843d0e5a000464786f900c232da00ac00f0cf601bc01d8485007a01040a3872d0e5e00546a88d1d1a92187403a8781115a0a2404380a50ba6055a052c1471a3a187427d843d0e5a1d34397874b2bb610ec0a68d4d003e149c2968499198640ec16e80a6810f19ec242843d0e5a1cbc31f842f016d0056007867b007a051c144801500de10f401e803b0082037c00780730f0222b433d84850e5a1cbc043863f0cb610bc05286f91a5a359430e80b7940e1a4a052c63f087a01b634a806d0d21021e037843d007a00ec02080df001e01cc3c08801105a003c000867b00de00ec242803d010e40ec3968c8f028e1c643a6872f0e960b74578950300c634846968fbb104a134435f40878e06003a03fc67d13f50056037843d007a00ec02080df001e01cc3c088ad100219ec2428d291ac2187403f8d73002a021c05286f91b0220945f286a1052a3512052c29120763512043c43d0c7e196c34886f91b0101fe01e8d29001e00ec6b0861d00de10f402080df00e61dec419867b090a13ec0a38499076e333c1f380ef097614d480b8289060a06e46a2403b80de10f4007803d08d6005401d807f1966021c0528d72810f051c6a88d290e5a1d34397874b077e3cd426695f7010e1f541728ccf015705fc06a40a580de10f403f8cb3028e354401e8d29006a56643bc883908d635ac00a800f07721eb408b863f00c2360203fc74d00fe003c33d806f08d603a4077872d0e5e02e48dd80150076029427e80ab0e8a14d2052c72f2a7d01fe05c91b1016e01fc01e800f00de11ac00a803b0196035c06c8d23197a00c405240d98e96051c3a682e50e5a1cbc8dd91b1007610f401a95990ef61e1c0528cc9057246f40cf95f902fe133c67340a5814a1eb206bc03d001e005401d81471a96347401a80a50c0102e605b807f007a003c037846b002a00ec21e867b028e1cb439784bb0a4e148426d918b0196073405c8d4b1a3a00d417986010af229ac33e814c8173) (ReplayFast.packedGroup 6 0xce003800f08f600442378015a74a00c439785b304e2052a007c007001e418400880070e5a1c6438b802f006a001c00795f5009a00c400887190e2e1d343a58d6304da11046e18d6d0af200cc080400f8022001c38c8717002a00bc019800e802b004402680310e5a00549d2800d1ada111c6bd4031805e00c400880070e5a1c6438b872f1afe0f0c67682710ce204a2018c011000e1cb438c8717006200bc6bf8035801a00ce1388670806300bc68081471aa200446c0872d0e2e1c6c6bf86f9006235ac2c493a50c82011c0ae83c08063001c6bf846f08e609f40008030803b190402340158022001c38b8014801f003c0268011028e1d2c396872f001a4aec6c18d531af6358c27086ff0849005613a83328023001c13e8011002a370c2bc8033003a000400381470e5a1d34397874b0042231c095816b0b222c7461b828700f234ac68b8237040601944da4015802a00ce00880330cf61cb438c8717006a19d4094403584e2001a019c011003a0004003847308de00c401a81470e5e158c0198c411a3a1c146934035828e00046a48d5f0e0a2762019c72d0e5e158c30e8c368063051c3968d51006634a2008c01d0002001c0a3872d002200bc1388d511a5235fc018847308de00ce6bc8d610e0a187464740319a7635fc38c87171ad619d40b0402f850e001a008c007050e0044017801d000e1d343978079026e1eac3a5814705ca07844de890100c63f4c4e2402f8e96051c3a6801105ca007400080070e5a1c64397826d005e2b3413882a113c9004600080210e5a1cbc0188033006a004466d861d186e1c4c2c885d30151004600e80c7002100d6003801d0e9a1cbc3a5826d018e0f0c68b81651a0500c6003801d0e2e1d34397874b20c200c413680c72bbe0f0c42185d48067001c00e872f19ca031c1e18d0f02ca33ea018c00704e20074000872d0e321c5c397906108de19d40ab80470be6031c0af402f828e336c67082b90005007600e804d0002001c0a3872d0e9a1cbc3a5827d276201c417288c7007616a466d8ce105720a1c760826c803b0134000800700d6051c39687190e9a1cbc3a580f104fa420c03d93b1003a012414382e5005e26d446380630ee60c2415486b703b61e9c27386e91b12427c00681511ab900be3a581470e9a0b94396826d19b6338467280030c3a0ae45734015800e0a1c6bf4011828e1d6411c400f800e1cb43978f02801319141904007800e003c0208015002200243838d1302d20522004c011000e003c0208015001200bc13f80310e0635ea018c72d0e9a1cbc3a587050dfe345c1368d3d1b0604dc97982152a82041c04a8d03240e26f46ad402f8022001c0078041007a005438381470e9a1cbc6898ceb1a4e04dc01a819f04720d7c3b58cfe8023010401e80150012003c397802f1a7200446758137006e067c0dd8d27226a3332008c031002a003c004802f1a720bac0a38041229200f4396872f006604a40398d7b0ef21e0413f87b31002349c00886a70e7623fc1d3819f018a355c66683470366341408181d7063601f40c185fd092e152491c4031801e00240178041007a013438c872f0c7e0a84008803719d600c40958d78806f051c8a4872d0e5e04dc10a819f03760ac402a8ccc80631cb4397820b11fd00be00a8707000f017c3738147001e01048a4803d002a0024396874d0e5e00bc17583b1063a237c1c287fd065e451c8a5924500e6001c01980371ec24a5439d880510220d448b68d0919b2343c8588137042a09acafd402f828e452469c8d0b005e01cc3c0880111aa34cc3ac8e951a7d00be396872f005e00cc01b8031006a337469a8cbf1a3204e409b81b7042a3f648dd405f828e003c0209149007a0054004872d074e237c03682b100c234cc176831d0ffa451c16980730066017a030c72d05d60c743fe9147229649141698073000e00cc0308cdb19c618541a5916319a901b60a391490e9a1d2c18f87fd228e452c92282d300e6001c019805f14f2018466d8ce304fe0d2c1368cd502be161cb1d40618e5e04dc8e981bb1976044c662405f8e5e32fc0308cdc80ab00c497482d28083003c02f804119361cbc09b8cb321920bf2020c05f008232ac3978cb30ac601160008c408083003c6588015008201143828f58808b00540208055008a3264036800919460bac0078cb101ce00f4396872f0632200c433806f048201d425d84bf23763b1465740758e9a051c3a58045007a003c658801501ce010464c805500da002465182eb06321fec3c3880310ce01bc17095ab011e20fc2769093196e32bc31f8be480df1cb439795cb15e212ec3af851e80db1cb415882b5043a3292022c0411eb201140078cb11e6a32bc2768041002a002465182eb01ce00f4396872f0e0a56ac18c84bb0ffa57ec89683bd195a1914b01405f801e00543838cb0808b3cd402080550e5a1d2c158813f0c2a003c65880150e5e4bcc64d827f196a1c1402289d88083003c00a800919460bac02f8cb101ce00f402681470e5e0a242368cb3195a13bc020806d0af215ec2ea963b193901b679a8caf196601343978dc32b42326c896953f036e031c15e81070c25019648082dc808332cc0a38ca1002a003c38b874d0e5e1d2c38d82e519320ae44e28acd0be615e47148af4807b0054004800f028e1cb421e803d1962)))) (q (q (ReplayFast.packedGroup 6 0x2a9c36e85d318be150c010934f100a3c6c02383df011901e677180a50e8e021c24d85cf00f202c47e985d9023a0be404992cc8163000403c80210ba6317c1c0820b177e1b741c284391701029603c849b0b9e021c367827b01c9025e2e78071272a025c36740799daa3b8a028c54d002100ce1c0809c804700cc0288a9f070201c4058802316aa082c13d85d9272901464a28c7b00a2174c62a4051928a0144008854300462edc59a8233004100ce03c8032804701e4011803280f3251463d807d014a01e454f403380f22a7c059894518f6174c0198c5480f330340108b35016e2b9c0448b77125e4304028801100f205f45db40b786fe008459a811f181a323c5bb832f269e201440c832500f22edc3b08051002205f40d590c106c212946464079981a2cd41cb8379002e0ec4189832515ce02d454f8079016502d69a78089101643043f98177057e0a2c05a403380f22edc5bb838100162cd44a2802118f610e41c28032816b0e5c6f740b196aa179c02840a581622ddc59a832f04160e042f38bb700a202d40bd8111014a315451c8fd30e7a05141c2841d06a102d61c0805900e2557c2eb8f5e81670e04367807081632d541cb837b1dd2005c1a74023966a323c8b08c8f16ee0e5c1bc809d0b9e174c64687a9002231542a180b1008e176401294e1019e22d42b3802281630de404e83970bae023430c85d9002501e6647839700f21c8c1cf80cf22c101e603c800b12360e5ca1d8ed70bb24582057c237068902b62e78010800f001c5fe40ab800e06a2054c00709ad029e0039520814b001c16a40a3800e16d2050c0070451027e003822c813b001c8e6408f800e22f2046c00710b9022e0038184810f001c82b407d800e4ff203cc0070a0101b6003877c80d7001c9d44065800e4e2202fc00721c5012e39e8552807b000401e86c900be0fcc2b880b5120e1c949cc403da432012c010805f00ca01b4961803d00f2189c03580b480f300f43628390807b4864961801100da017c025945f00f21b3401e40798042019484880eb1ece391c7108ee280eb29a439e8a8e80e7001ca8b404b80961b343628218809702d4370804b05ee017e1f985770d024b0c036840d00560fcc4a585710e42017c0e081bb012e386c39487251eea137403983b11bf2141c210407384ee2d8a02fc02b25860fcc8a8805f20f20ab202fc74f00da4b0c90c907500bd01c6003875080df001c3c5406d800e01b43c5806d06fa0fcca6c80b50a4e40c4097809d036e0262036c06d000e0fcc05a8b2b239a40c41bd898a80db4b0c1f992190ae21c8439480ac80d7046c1eb80470c2e4b0c00883f3243241dc0308063091624fc5718c8510a65142032cb3516ee31ec62a8541153d018e37d8b8316ee146c57d4061819a2c9202fc0070ea2137414989fe80ab122c83b40498236070a020cb25023e2a3a01ec48107e6454404f8906807717e48ad880b0fe60cc411b822b29a500de7d68fea806b001ca9c40318d0a0132008c0010162001c01a8c6b006e00c4601801107b631d43458513064a1d84632820b2a2e3f4c4c48c7301164e0c042897c806f52345948037006a31ac56e8237016200c4601803518d60f6c5d58b2918ea1a2c11f403780220df4594803518d62b7411b8031180602c41ed8c750d16144c4cd913102360214aa44035800e00d4365905b002100d6058843d006a31d40188011291a469407280372bfa03bc17c403795ba2eac639828f0062010c008820b180602c42898b290bb20be406080ed05563f4c7068f81070a097c0b48020806b00c40088397002e00d48cc80c8806b0044019c5d9019d00c60188c751e6e00443a380071756004463a953915ba174c5948331016231ac345895129a6011c0028c728063001c4948010803b144c0264011816200740188c6b00222dac594803315ba1a2c1978853262a534c023880b100a31cc39f889d10321b949f8875b07b60e141cb8c031756086c1ab4033803a00c463580110d1600cc1bf8e4318060f6c019801d006231ac2d7802118e64bec4ad4031802200741ec8031180600844ad880b116200cc4df8007008e0ffc3648add27122eac17880a318e500ce00e802112b620344388b291526047c0088c272672311c3b085d318c900c600e80111e6e00741ec8add003a2a4c044801116522dac05885130ba6311c39e802112b6047c2cd814510162014406885b10ea1dd42658173088a1602017cf7b10b100763ae8010802b4dcc8834011800231d2001c1230005003e642859718c1001e38d874b0e5e1d3438b8007002200c4007802f08fa11cc9d2801d001e001c017847d002211cc00a402f801e00cc01880110e321cbc01a8137005e11fc01b91c3085a385c2ea8209025500de003802f0022051c01980310e5a00dc6aa8d651afa360c3828e4104fa323c30e8d2c806f1cbc017814700621cb401d82fd02ae00da01dc5d30066003c3978035005e11fc8589232806b001c1438007001e00440a3872f006200d42bc901b094e04ac5e4807900661cb423f850701a2385c0948d83006f354c37f8d7a806b001c0078033087a00c400881470e9a1d2c6e18cf119ca129c13e8271050e336c66e8dad04d900ce003800f08f6004423793a500621c5c3a6872f0e961c6c019801d8af216246e183c319e2339c1368e410039) (q (ReplayFast.packedGroup 6 0x17641e3815702b63cea013c143023e046c9508047065e01d409580ad0082009c40990d7070a00bc0b28853262a016c40588050e7e01c42c288b1103202cc0b68016805f02b41bf832500fa16bc1d880e9002e18642fc805d00b5009e197811b2542050c0208543100e232c98a85f902ca16bc00b40099b7e0fe480480f10186030420280f3276241841ff827104fa02f46d3874f286e0aac04f80170762009c4ff93bd0fba102c3ac80090b26380a013c3f904fa10141388dbf201203046d382ab013e1ca40544009a012030c03b867b0b2604e4138827d20463f2486e8da70011003e0078027005e0fec200840500a6013c3ef95fd0002279c0c281170dce050c01c8251016e0cbcaa5804b01ca415440940398cf6091482f402f805e003c01c8bcb0c060fc4013867b00be03ec07a80a3132e00b4269873f015304ec2b940a3848636d202fc02f07fe0fe401385d70a6500be01784cd001e57dc3c7867b1bb900be000802f00be0612048c05112c100be017805f801e1bc4013402f801e017caf28dd30f1e23dc4cb802f0146003c01380010122005c2fc867b016e03b43738111022e02b439f92bf282100be02f878f005e0002051c33d014500be0a5867b0dce003c1e880b7065e526c017405f8dce000400783d109b2017c0a580b7065e526c9d5801680bf136c26c805f048240a202fc02709b61364000800f1dd21b9c1e880c706624eac00b949b045e1ed2013c05f004e14bc26680f7029e003c1e88001030a1b9c00081112756052c00b80db02d6526a02fc4fd004e14bc20084cd07da297c00789e71e3a0d8c0544027801e143433d83d1007a0fec1f4846b00be009c0768117020e03840174107807a003c27e846b10a2009c777867b00a215cc08d810702ee04240b080c70dce1f341c28012821301442b9867b001e00f423583fb07d221440838109027a2e34051410780a20544008405f8cf6152c3a186552542041c47b802d00be51fa013c46b07f6003c78e8026815302a42b9402787a2003c0a783fb07d211ac01385730cf602a40a8cddd2bed02a633d801102121cfc307802c804f000433d850d004e00be6ee8016804f00f41ac85f92746125442a88af0dea1a9200ac1770021003e017814f000201fc067800d007a214402d85f707f611e42ae850d0cf60f4400a8303016e050c0948027065e049c0aa815105f60c940548117001e058c0c895f703d63afc0db80510021005603f80cf007a425c02d80e5002a054417d8117016e064e2a08142802b0054371419184820a2481d82da829f0fe4792412180a215ca017c3d1005e11e41fc81210002053c197807f00b619ec0a18129024e05442d782fb09360c9400b811701ca4d3c4029403102208bc7b7804a824f02bc9a886e2824300bc1fc800100fe02da017d06500b6003401883ff01da050c2f3850d07a200bc31986c30d96005cafb8bcb01ae17ec0568495274621544579343266a048432086d7051e1fa475192d91f5100be07686e70a1a019406383310722021c06b812701ca00bc8834141828202b4a30414180fa024ca3080238046038c0be80ff0dce01cc1ec86dd000217e40a08111020624b42a186d30f26016c0f88c70828303fc06e81410a7e1e4a026c4670099063e234804c831b166c0264187883601320c2c68b0099060e2db84b6830316dc0cc40118b9200420bfc4af002105ee2ef801082eb17740084161831e004204dc5d306b9019e100806680e30f7c038408d87e20e52038c9c10119008e1bd802328c201c400080ff020a005c37385cf00220f7c02d855d0da64d0c5c488b901ba222c04d816080e31b2c1bd807082e705f4089416f846e455c4058805116220640b6c33113c505ae198832f018905a62ed801080471b3403840018002008a03ac00100e9018e0008062801f0004007406180020182020c001008100960008024819b000406640fd800203f202bc00100ad059e00090908177000405d4165800212aa0b1c00103f90586000890481b7000406d415f8002251a0aec0011395056600089a482af00042b0415380023e420a8c001093d053e00083f6829b00047b3414b8002540a0a4c0011f5d051e0008f7c828300048bc413f800230c209cc001075104de0008fba825b00046f3412b800222fa093c001029d048e000938e824300043b1411d8002263a08bc00118c104560008b66822700045d3410d8002313a081c001164904060008b5281ff000458740f980022ffa076c001182d03ae0008c0681d3000454040e780022a62072c0011551038e0008b0081bf000457d40dd80022c7206cc00116b9035e0008af081ab000457140cf80023212065c0011581031e0008bc0818b00045a340b980022e7a05bc001170502ce0008a6e8163000456c40a580022ac2049c00114b901e60008a8e808f0004534402180022a2a00bcee300021b7403c8aa70b9e005c010811f068a201486585d3039e000402383d915de008403c8aa70dba0de43d48e75170205dca0f8c14802f00040238079154e1b740108093177e0de41cb8e751702305400b88f506260c9405a8aee8127000436e8079154e047c2e78011008e05f48ad8805101a20643e283d9250a368c0d6404780023b8c2e78079154e011c36e8b8100424d3c40285d32196073a023c0011702173c008802300f2) (ReplayFast.packedGroup 6 0x242a5892100be04ca004c0090d863dd2004c0550ba604bc098806302223a842a5857107e200b4004806900ce18b47ba4069844a1842033c10f0511002603d828704e2030400487950e465122031c11129f5017e085861080ab0084950854b05b255442a580550ae10176000814d28c208dc02e83430ec20cbc4fa405d8002052c3739295016d015695083d100b6000408d82fb029a049ca304053846e5182027d49b002d013602780cf01da039402680d6809f013c8d28000809f006c063833101ae08dc19f880b100a227440880b7009e189437186230cf6016c2fa87090e7e1b94338875b04a241aa027c143019e0f4409b923b0ae2057c028404d816e24bc0a1404b8e7e016a00dc01b0d8601aa023c5fb1ef24dc200dc02100de011c2dd8001009600c411b801b0042010406492df100a2704069806700b63b5c2fb80cd1b1e05d2023c021008227d4000804b006208dc06480cf25be202c44e898d009d006e010806f0036011c1e8923a808f008400d854b00820004025837d0062014c22694750236049c023805a80630084a30401b80420104064800106fa006c018804d01fe1b9c06e805d023651d40c5800b00a90176129804f9382016a018c0210082006c02780c90002012c1be8053013251d408d90b1024e2e34047805a8037050c010804101920004025814900360804103819d00b600c40279461024a049a00dc01b00ab014c1be94bc80a7062406985e11dad013e0108001027e1d8409b404da8a23bac06e404b9daa01040a6404781920df404c9475025e17ac01640438a7e0d9c091404180da00e619280d2805f0434013c761022d009624d81408043009424d8141004a00846ef8143004e01040178023269a202c45880ed01fa00042e9803901f101066ef8021004a126c0398017004602b42e980d3092a012c026880503de432c02085bf02e601e2013c49b008e009c017c073002d009e0808023015a034c0d580c4804b00846ef8143004e00bc07f80a501be02b42ec85d301a657ac08180e3004a051419a8093017606047dc817d002e257c730402f804e00846ef805300aa00846ef8143004602b42e980d3009e010c2e980ad00464d344028875005d010e0568023008603a47aa80f8808702b4011934d100a432c7e680790086246402d8433002d00be0a1811302b253cc2a1873d0afa00bc05c40558046011c05685d3022a150c79880d30189014e01380211bbe050c1058fd3234a0e1400b80530046174c48d80b104de044a029cfd3070a008c4e8801704160404020c023015a246c48c8f8b0095009e0108ddf0286008c00080ad0ba6009c020820b1fa6021c48d83850eb212c4367816b0096201440790cb00a6150c01c903905960314245805b04be0a2c9b24053900a20641c08001022e045405880cd022657c411b805b02ee12a488881c70e0e1bf40778fb0808302b40208079022a057406690c102fa016c0388112808302b400080230a8600e402380631e62016c03880c4807302b42a1832f269a1cf440288111e361dc486b805b0bf20102013c5d90ba6056c2eb80ad000200846ef814301fe029406f86e702061cf42a18145004a024c05d8dc701ba009c0f88377208e154402d807f1cde39845d9827302fa005c15180e2804f03fc6388039031a441c2be887510a900960a280ad0a861cf41058fd312360e141cc80e3133e1b6c0c68027102d00866ef80210702126c019943f1fa639d40f6849b0702082c04b84b0804302b4011802101be011c03e85d3022a150c79880c506f201c473a806300b5008603e80ad0286174c010809302061cf46e3814501ba00f40c694cd02ee05f407182c70f510086011934d100a00841bc8071013a39d402d8061004a363a010c0230042013c029811329e6150c02a80b8804301e4a79854300420156034803d0319014e011934d101a1f14402881921963cc40be8123218238442df8fe1010a015400b404f9bca032c7aa80b0809b201440690cb0f8a40e408990e100f1012e8ad934d0189010e39d80930a8653cc08c8021005f3b240c64023805e008c329404186b6005a017c11b04160e040e2849b2a96261c0a1802f00861aca01cc6e7003a03fa018c0dd008a214c06c402f8236021c13d954a804f21f42be40238046046c0a185770be6418420b86b28047082c08d80ad0256009c04980df005e005c01181650062016c2ec86d30bf6010401c956301c500e6049802300721ea2020c32d066a038c4bd80399c9a15ca018c093004600bc08d92a10286010406f81452bd600c2011c0ad00fa008a018c0ad012601c4071817d22d20aac0a98eff0bb20602017c0df0126046c9508143008202b42a1802f00e2161407183850c9d00be08d92a10286010406f8093015a00bc01e82c7031a038c0be94ce805f016c039816502364a840a1804101be051439e8093015a150c09580ff0176002c0178577254a3e849b595eb025239ba017c11b254206341e38031030e00742bf887710f6215c4259107031e0f4447394ad0ae9009e08d92a10286010405685430256047c0238075028a009c0008ec907b206340b2802f0c0a10cc02d80310232055c402884525be08bc0fc929f07a203a400e804c805f0f647d18ec9254202b400b8ad501d2060c24a802f0e7e01c470d95eb01660a3c794402f80b6))) (q (q (ReplayFast.packedGroup 5 0xc00b802b0042514406a8331051e004c005805b13ea004400e838504be54dc40e88150286049486b80292175007639f875b02f61e8480840118006008400b802b01aa51444fa828f023a03ac1aa80e7011200440e1825f101620141c283870fe622c440c801d05820afc94286a9046a08c418a8493091e05e2008c0570285002e00980030016008400b802b01aa514419886d30bf60bc444c9329116a046c0bb801f06ea01447d18010803f51441c0816928ea27d4086801f29c214ec00840138006002c010801700560354a28828f066203ac1aa8495002622d445d88091046456c8ab92850106046c117817702fa0e14073838113ea0074012805b0bf6011ca088043005300240864025a93224f200ec6d10da6012c3ad4013802e1254015828f06aa0bc4827805b0da21cfc7ed86991c3646bc37a8fde801700ac001801700020084a28811d01aa00fc01d4007804a5142001c07300560d5401b833100420354001800112a208dc02d91570e7e1b9430588050eb627d44088819070a020c14586c1000e56fc08686db0285000e01b802101aa03ac361843300b6002c0ba808712be039c0448003001200a4086843b1cae14bc09c81871d49000e06a80eb01ce02241ba800280171b0c30280370042002c0158355003a043400487990bc20d9c05f813501ce004c0558385028639e409286bf0516097a00ec03700421b0c075802b0662150c00e80e71eea42ec020d3210285007606a8355011204d415790bb10aa395c00e403780425142015c0390056008400d81668007016430286c312be000a015c0390056034c0108313028600dc07580d528a202d44fa40378072050c0158021006e51842dd892f029900e601082b6803b007488384c707a231c424584950002005c8e381f9214625a201bc02b004603e407f8193020100ae0108039056d00a6028860512da002401580292aa605fc0468d8b006d006e00d804101910046a3d80108047008c00d94fa8047174c01180b700120114026814702d20bf499940238ec2013c011804d0012026c2e989c102d20d9c0b389f500b6010c9998853185e000472c8f14809f174c06a4023809a0024011876106e901362e99460805b05bc00b40198dce00040a5804d009d00260888055001201742a5805f0ae20f44950811b124229c4006874300020614373814b2806005c362860b0032022c016813a80bf0154004805d1ffa003202ed2a10236002491d83d10ba60444000805d28c2383c0a6402d8e82002402a924f0f42178ca1d901103ba0342004d2a12476017c097802d0011017e004909d010248ea016c3f1212900266cd805511c6) (ReplayFast.packedGroup 4 0x50c9e98065056d001e0a18021000e04940008de910e6203c057800b800601f40a64007804242ea001c0030ec2001c005802b0dce011419880408017000c2f3800b28c2000c3b085e7000e42ec015814305fa23cc0b4400b804e000a003c0030012009c00185e728c2001c0a180030bce059c3b08541016d001e00185e706b23dd400181430b2e00242f3802b000e1ebc0af876100a2002c090857110160f4442d800f0a5e04e426580850bca3d240a280b6801f00ac00185e7028600240af800b10162274028857107a2518404881210ec20cc41c083f90002006405381632ba2005c0b893830bda003c7a440078006179c0158807000e002ea30809122b5001e0a180090006179c0af400380060084067400380160f6401080110026002c003802113ea000c85d94f30285000e00180170016001c0158001004227d400e91690e7e0044192833106aa0144050817b02ea034400a82db045e4c7200ac14300a2021404a80e706d60054860401d8022000c00b800b000e00ac000802113ea03ac198805b00fe1cec00e828121760144a0483310e760a0485d8355270622844078049024100760088021002705a408640118006005c00580070056000401089f501d617e419881430022043400490bb027e04947f44011892a150c39e92388017)) (q (ReplayFast.packedGroup 3 0xc03e800900420532004c005002e00049a28897007222bc40c8005002e003439f816d00610016001800700fa003400489c100090036010805b000e0024001803d00fa164c5388503086e003434f9027030e0182003c03100420164001800700360adc01a8747006605340168000800f0044007800700b20e5c06d8daf2876016c009810500460182009c2c918ae0db2008c1432176001c15b802f02d204948ad880d10e24cf437780e6801f42ec003800f01ce043400889db0dde05a2008c00f000e04341ec8022801f000c3648065028642ec2d18125000e0adc3b088c902d2045a003c0212176000c00386c90042) (ReplayFast.packedGroup 1 0x7001a000c4df80010042036a000c003000e01f40028017007a003439f8001001204b40c2803102de035a004c00100120084029800a8013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43933 : (runProg 6 (evenMask 217) (s43933,get4 s43933 0) p43933).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3076 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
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
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h64 h69 h84 h92 h96 h108 h110 h111 h120 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u96 (R u92 (R u84 Z1425 84) 92) 96)
  have u90 := (R u96 (R u92 (R u84 Z1431 84) 92) 96)
  have u76 := (R u96 (R u92 (R u84 Z1437 84) 92) 96)
  have u124 := (R u96 (R u92 (R u84 Z1438 84) 92) 96)
  have u32 := (R u96 Z1606 96)
  have u47 := (R u111 Z2401 111)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s43933 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3550,(R Z7778 u108 108),(R u1 Z3 1)⟩,⟨(R u96 Z787 96),(R Z4844 u76 76),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1756,(R Z5729 u120 120),Z1756,Z1756⟩,⟨Z2530,Z6811,Z2530,Z2530⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3729,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1012 84),(R Z5010 u124 124),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R Z1866 u108 108),(R Z5847 u120 120),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2669,(R Z6942 u108 108),Z2669,Z2669⟩⟩,⟨⟨(R u1 Z389 1),(R Z4011 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1163 71),(R (R Z5338 u90 90) u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2016 71),(R Z6218 u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u64 Z2895 64),Z7179,(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨Z620,(R Z4639 u120 120),Z620,Z620⟩,⟨(R u126 (R u96 Z1542 96) 126),(R (R Z5504 u91 91) u124 124),(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨(R Z2214 u47 47),(R Z6698 u108 108),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3357,Z7429,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3595,(R Z7819 u108 108),(R u65 Z25 65)⟩,⟨(R u65 Z847 65),(R Z4872 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1789,(R Z5759 u124 124),Z1789,Z1789⟩,⟨(R (R Z2582 u54 54) u58 58),Z6856,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨Z293,Z3783,Z293,Z293⟩,⟨Z1060,(R Z5048 u120 120),Z1060,Z1060⟩,⟨Z1897,Z5974,Z1897,Z1897⟩,⟨Z2719,(R Z7012 u108 108),Z2719,Z2719⟩⟩,⟨⟨Z453,Z4094,Z453,Z453⟩,⟨(R u96 Z1210 96),(R Z5385 u90 90),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2057,Z6370,Z2057,Z2057⟩,⟨(R u121 Z2956 121),Z7222,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z653,(R Z4703 u124 124),Z653,Z653⟩,⟨(R u96 (R u92 Z1633 92) 96),Z5552,(R u96 (R u92 Z1633 92) 96),(R u96 (R u92 Z1633 92) 96)⟩,⟨Z2254,Z6733,Z2254,Z2254⟩,⟨Z3417,Z7515,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3649,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z891 84),(R (R Z4898 u76 76) u120 120),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1820,(R (R Z5786 u120 120) u124 124),Z1820,Z1820⟩,⟨Z2619,(R Z6880 u108 108),Z2619,Z2619⟩⟩,⟨⟨(R u71 Z321 71),Z3823,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5233 u124 124),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1931,Z6054,Z1931,Z1931⟩,⟨(R Z2771 u125 125),Z7051,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z499,(R (R Z4302 u90 90) u120 120),Z499,Z499⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5424 u91 91),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2091 57),Z6450,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7276,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z695,(R (R Z4748 u76 76) u120 120),Z695,Z695⟩,⟨(R u65 Z1694 65),(R (R Z5584 u120 120) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6752,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3454,Z7610,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3689,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z969 u91 91),(R Z4956 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1836,(R (R Z5814 u120 120) u124 124),Z1836,Z1836⟩,⟨Z2651,Z6901,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z341 7),Z3864,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1126,(R Z5295 u120 120),Z1126,Z1126⟩,⟨(R Z1971 u110 110),Z6126,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R Z2850 u63 63),Z7116,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z550,(R Z4543 u120 120),Z550,Z550⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5475 u91 91),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2145,(R Z6614 u108 108),Z2145,Z2145⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z7349 u108 108),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R (R Z4795 u76 76) u90 90),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨Z1731,(R Z5690 u120 120),Z1731,Z1731⟩,⟨(R u127 (R u111 Z2444 111) 127),Z6772,(R u127 (R u111 Z2444 111) 127),(R u127 (R u111 Z2444 111) 127)⟩,⟨Z3506,Z7680,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3566,(R Z7792 u108 108),(R u1 Z7 1)⟩,⟨Z799,(R (R Z4856 u76 76) u120 120),Z799,Z799⟩,⟨Z1760,Z5738,Z1760,Z1760⟩,⟨(R u121 Z2542 121),Z6818,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z267,Z3738,Z267,Z267⟩,⟨(R u84 Z1019 84),(R Z5018 u120 120),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1870 u108 108),(R Z5855 u124 124),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2677,Z6964,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z418 65),(R Z4025 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1171 71),(R (R Z5360 u90 90) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2022 71),Z6294,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2939 57),Z7188,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z628,Z4659,Z628,Z628⟩,⟨Z1565,Z5524,Z1565,Z1565⟩,⟨(R Z2239 u108 108),Z6715,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3375,Z7461,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3610,(R Z7829 u108 108),(R u65 Z32 65)⟩,⟨(R u65 Z854 65),(R (R Z4881 u76 76) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1794,Z5768,Z1794,Z1794⟩,⟨Z2593,Z6861,Z2593,Z2593⟩⟩,⟨⟨(R Z297 u69 69),Z3794,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1072 u69 69),(R (R Z5054 u120 120) u124 124),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1903,Z5994,Z1903,Z1903⟩,⟨(R (R Z2743 u54 54) u61 61),Z7020,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z461,(R Z4114 u124 124),Z461,Z461⟩,⟨(R u96 Z1222 96),(R (R Z5395 u90 90) u124 124),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2069,(R Z6386 u108 108),Z2069,Z2069⟩,⟨(R u121 Z2963 121),Z7232,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4722 u120 120) u124 124),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u96 Z1640 96),(R Z5563 u120 120),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2258,Z6739,Z2258,Z2258⟩,⟨Z3427,Z7546,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3654,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z903 84),Z4925,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1824,Z5796,Z1824,Z1824⟩,⟨Z2629,Z6887,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z329 71),Z3833,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1107,(R Z5265 u120 120),Z1107,Z1107⟩,⟨(R (R Z1949 u46 46) u54 54),Z6074,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z2815 126),(R Z7078 u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z512,(R (R Z4307 u90 90) u124 124),Z512,Z512⟩,⟨Z1355,(R Z5443 u91 91),Z1355,Z1355⟩,⟨(R u57 Z2100 57),Z6502,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3095 u28 28) u58 58),(R Z7283 u108 108),(R (R Z3095 u28 28) u58 58),(R (R Z3095 u28 28) u58 58)⟩⟩,⟨⟨(R Z703 u110 110),(R Z4774 u76 76),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u65 Z1701 65),Z5663,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6757,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3469,(R Z7623 u108 108),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3707,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1000 84),(R (R Z4964 u91 91) u124 124),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1843,(R Z5825 u120 120),Z1843,Z1843⟩,⟨Z2657,Z6910,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z361 71),Z3881,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1132 7),(R Z5304 u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1976 u110 110),Z6146,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2864,(R Z7141 u108 108),Z2864,Z2864⟩⟩,⟨⟨Z557,Z4563,Z557,Z557⟩,⟨Z1484,(R (R Z5485 u91 91) u120 120),Z1484,Z1484⟩,⟨(R Z2160 u58 58),Z6634,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3319,Z7375,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4810 u76 76) u91 91) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1740,(R Z5695 u120 120),Z1740,Z1740⟩,⟨Z2472,Z6786,Z2472,Z2472⟩,⟨Z3522,Z7706,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3572,Z7803,(R u1 Z15 1)⟩,⟨Z811,(R Z4862 u76 76),Z811,Z811⟩,⟨Z1764,(R Z5745 u124 124),Z1764,Z1764⟩,⟨(R u121 Z2550 121),Z6827,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z272,Z3762,Z272,Z272⟩,⟨Z1038,(R Z5033 u120 120),Z1038,Z1038⟩,⟨Z1876,(R Z5863 u120 120),Z1876,Z1876⟩,⟨(R Z2689 u20 20),(R Z6978 u108 108),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4038 u76 76) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1177,(R Z5373 u90 90),Z1177,Z1177⟩,⟨Z2041,Z6326,Z2041,Z2041⟩,⟨(R u57 Z2946 57),Z7202,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z637,(R Z4666 u124 124),Z637,Z637⟩,⟨(R Z1579 u63 63),Z5528,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2246,Z6720,Z2246,Z2246⟩,⟨Z3382,Z7469,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3627,(R Z7845 u108 108),(R u1 Z36 1)⟩,⟨Z869,(R (R Z4886 u76 76) u120 120),Z869,Z869⟩,⟨Z1805,(R Z5772 u124 124),Z1805,Z1805⟩,⟨Z2602,Z6867,Z2602,Z2602⟩⟩,⟨⟨(R u7 Z306 7),Z3801,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1076,(R (R Z5206 u90 90) u124 124),Z1076,Z1076⟩,⟨(R Z1919 u69 69),Z6010,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2755,Z7029,Z2755,Z2755⟩⟩,⟨⟨Z484,Z4223,Z484,Z484⟩,⟨(R u57 Z1242 57),(R Z5403 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2078,Z6406,Z2078,Z2078⟩,⟨Z3018,(R Z7244 u108 108),Z3018,Z3018⟩⟩,⟨⟨Z679,(R Z4737 u76 76),Z679,Z679⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5570 u124 124),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2262,Z6743,Z2262,Z2262⟩,⟨Z3437,Z7560,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3665,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z917,(R Z4935 u124 124),Z917,Z917⟩,⟨Z1828,Z5802,Z1828,Z1828⟩,⟨Z2640,Z6892,Z2640,Z2640⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3840,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1114,(R Z5274 u120 120),Z1114,Z1114⟩,⟨Z1954,Z6094,Z1954,Z1954⟩,⟨Z2825,Z7089,Z2825,Z2825⟩⟩,⟨⟨Z518,(R (R Z4362 u91 91) u124 124),Z518,Z518⟩,⟨(R Z1364 u28 28),(R (R Z5461 u91 91) u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2119 121),(R Z6518 u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),Z7300,(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4781 u76 76) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1712,(R Z5670 u124 124),Z1712,Z1712⟩,⟨(R u111 Z2432 111),Z6762,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3473,(R Z7639 u108 108),Z3473,Z3473⟩⟩⟩,⟨⟨⟨Z163,Z3713,Z163,Z163⟩,⟨(R u92 (R u84 Z1004 84) 92),Z4991,(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨Z1850,(R Z5832 u120 120),Z1850,Z1850⟩,⟨Z2661,Z6916,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z365 71),(R Z3974 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1141 7),(R (R Z5310 u120 120) u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1987 7),Z6166,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u127 Z2869 127),(R Z7148 u108 108),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R Z569 u28 28),Z4594,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1496 u125 125),(R (R Z5492 u91 91) u124 124),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2183 u108 108) u110 110),Z6654,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3325,Z7381,Z3325,Z3325⟩⟩,⟨⟨Z759,(R Z4820 u76 76),Z759,Z759⟩,⟨Z1746,(R Z5700 u124 124),Z1746,Z1746⟩,⟨(R u111 Z2489 111),Z6795,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3530,Z7716,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3589,(R Z7808 u108 108),(R u65 Z19 65)⟩,⟨(R u1 Z827 1),(R (R Z4866 u76 76) u124 124),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1771,Z5754,Z1771,Z1771⟩,⟨Z2563,Z6834,Z2563,Z2563⟩⟩,⟨⟨Z289,Z3776,Z289,Z289⟩,⟨Z1051,(R Z5040 u124 124),Z1051,Z1051⟩,⟨Z1883,Z5954,Z1883,Z1883⟩,⟨(R u84 Z2696 84),(R Z6988 u108 108),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨Z436,Z4054,Z436,Z436⟩,⟨(R Z1205 u20 20),(R Z5378 u90 90),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2052,Z6350,Z2052,Z2052⟩,⟨(R u121 Z2951 121),Z7210,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z649 u69 69),(R Z4687 u124 124),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u127 (R u96 Z1588 96) 127),(R Z5540 u124 124),(R u127 (R u96 Z1588 96) 127),(R u127 (R u96 Z1588 96) 127)⟩,⟨Z2250,(R Z6727 u108 108),Z2250,Z2250⟩,⟨Z3388,(R Z7484 u108 108),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3642,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z883,(R (R Z4892 u76 76) u124 124),Z883,Z883⟩,⟨Z1816,(R Z5780 u120 120),Z1816,Z1816⟩,⟨Z2610,Z6872,Z2610,Z2610⟩⟩,⟨⟨(R u7 Z316 7),Z3808,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1088,(R (R Z5220 u91 91) u124 124),Z1088,Z1088⟩,⟨(R Z1923 u69 69),Z6030,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2764,Z7038,Z2764,Z2764⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4243 u120 120),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u121 Z1279 121),(R (R Z5410 u90 90) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2082 u120 120),Z6430,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z3032 57),(R Z7268 u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z686,(R Z4744 u76 76),Z686,Z686⟩,⟨(R u1 Z1672 1),(R Z5578 u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2313,Z6748,Z2313,Z2313⟩,⟨Z3446,Z7581,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z88,Z3674,Z88,Z88⟩,⟨Z943,(R Z4948 u90 90),Z943,Z943⟩,⟨Z1832,(R Z5808 u120 120),Z1832,Z1832⟩,⟨Z2645,Z6896,Z2645,Z2645⟩⟩,⟨⟨(R u7 Z337 7),Z3859,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1121,(R Z5283 u124 124),Z1121,Z1121⟩,⟨Z1962,Z6110,Z1962,Z1962⟩,⟨(R Z2846 u63 63),Z7107,(R Z2846 u63 63),(R Z2846 u63 63)⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),(R Z4415 u124 124),(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨Z1461,(R Z5468 u91 91),Z1461,Z1461⟩,⟨(R u121 Z2126 121),(R Z6586 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u127 (R u111 Z3257 111) 127),(R Z7328 u108 108),(R u127 (R u111 Z3257 111) 127),(R u127 (R u111 Z3257 111) 127)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4790 u76 76) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1723,(R Z5684 u120 120),Z1723,Z1723⟩,⟨(R u127 (R u111 Z2437 111) 127),Z6766,(R u127 (R u111 Z2437 111) 127),(R u127 (R u111 Z2437 111) 127)⟩,⟨Z3500,Z7665,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3719,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1008 84),Z4998,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1857,(R Z5840 u120 120),Z1857,Z1857⟩,⟨Z2665,(R Z6928 u108 108),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z369 71),(R Z3994 u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5324 u90 90) u91 91) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2007 71),Z6190,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2885,Z7158,Z2885,Z2885⟩⟩,⟨⟨Z602,Z4623,Z602,Z602⟩,⟨(R u126 (R u96 Z1530 96) 126),(R Z5499 u91 91),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2189,(R Z6674 u108 108),Z2189,Z2189⟩,⟨Z3351,Z7404,Z3351,Z3351⟩⟩,⟨⟨Z780,(R Z4839 u76 76),Z780,Z780⟩,⟨Z1752,(R Z5714 u120 120),Z1752,Z1752⟩,⟨(R u57 Z2512 57),Z6801,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3545,(R Z7729 u108 108),Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3551,Z7780,(R u1 Z4 1)⟩,⟨Z788,(R (R Z4846 u76 76) u120 120),Z788,Z788⟩,⟨Z1757,(R Z5730 u124 124),Z1757,Z1757⟩,⟨(R u121 Z2535 121),Z6813,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3733,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u92 (R u84 Z1013 84) 92),Z5015,(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨Z1867,(R Z5848 u124 124),Z1867,Z1867⟩,⟨Z2671,Z6953,Z2671,Z2671⟩⟩,⟨⟨(R u1 Z392 1),(R Z4014 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1165 71),(R Z5353 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u111 (R u71 Z2018 71) 111),Z6226,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R u64 Z2896 64),Z7181,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨Z621,(R Z4642 u124 124),Z621,Z621⟩,⟨(R u126 Z1546 126),(R (R (R Z5506 u91 91) u120 120) u124 124),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u111 Z2226 111),Z6710,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3359,Z7437,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3596,(R Z7823 u108 108),(R u65 Z26 65)⟩,⟨(R u65 Z849 65),(R (R Z4873 u76 76) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1790,Z5761,Z1790,Z1790⟩,⟨(R (R Z2585 u54 54) u58 58),Z6857,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R Z294 u69 69),Z3784,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1064,(R Z5049 u124 124),Z1064,Z1064⟩,⟨Z1898,Z5978,Z1898,Z1898⟩,⟨Z2735,Z7016,Z2735,Z2735⟩⟩,⟨⟨Z454,Z4107,Z454,Z454⟩,⟨(R u96 (R u84 Z1213 84) 96),(R (R Z5387 u90 90) u120 120),(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,⟨Z2058,Z6374,Z2058,Z2058⟩,⟨(R u121 Z2957 121),(R Z7223 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z654,(R Z4711 u120 120),Z654,Z654⟩,⟨(R u96 Z1635 96),Z5553,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2255,Z6734,Z2255,Z2255⟩,⟨Z3422,(R Z7518 u108 108),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3651,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z894 84),(R (R Z4899 u76 76) u124 124),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1821,Z5789,Z1821,Z1821⟩,⟨Z2620,Z6884,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z322 71),Z3824,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5248,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1937,Z6058,Z1937,Z1937⟩,⟨(R u126 Z2803 126),Z7061,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z500,(R (R Z4303 u90 90) u120 120),Z500,Z500⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5425 u91 91),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u57 Z2095 57),Z6474,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3058 121),Z7278,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z4749 u76 76) u124 124),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u65 Z1695 65),Z5654,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u111 Z2332 111),Z6753,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3455,Z7613,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3691,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z997 84),(R Z4957 u91 91),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1837,(R Z5820 u120 120),Z1837,Z1837⟩,⟨Z2652,Z6903,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z342 7),Z3866,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1127,(R Z5296 u124 124),Z1127,Z1127⟩,⟨(R Z1972 u110 110),Z6134,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R Z2851 u63 63),Z7120,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z551,(R Z4546 u124 124),Z551,Z551⟩,⟨Z1475,(R Z5476 u91 91),Z1475,Z1475⟩,⟨Z2151,Z6622,Z2151,Z2151⟩,⟨(R u64 (R (R Z3289 u32 32) u63 63) 64),Z7363,(R u64 (R (R Z3289 u32 32) u63 63) 64),(R u64 (R (R Z3289 u32 32) u63 63) 64)⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4796 u76 76) u90 90) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1732,(R Z5691 u124 124),Z1732,Z1732⟩,⟨(R u127 (R u111 Z2446 111) 127),(R Z6775 u108 108),(R u127 (R u111 Z2446 111) 127),(R u127 (R u111 Z2446 111) 127)⟩,⟨Z3517,(R Z7683 u108 108),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3568,Z7798,(R u1 Z12 1)⟩,⟨(R u96 Z800 96),(R (R Z4857 u76 76) u124 124),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1761,(R Z5740 u120 120),Z1761,Z1761⟩,⟨(R u121 Z2544 121),Z6822,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z268,Z3739,Z268,Z268⟩,⟨Z1023,(R Z5019 u124 124),Z1023,Z1023⟩,⟨Z1871,(R Z5857 u120 120),Z1871,Z1871⟩,⟨Z2678,(R Z6967 u108 108),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z421 65),(R Z4026 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1172 71),(R (R Z5361 u90 90) u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u111 (R u71 Z2023 71) 111),Z6298,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R u57 Z2940 57),Z7195,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z631,(R Z4662 u120 120),Z631,Z631⟩,⟨(R Z1574 u32 32),Z5525,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2243,Z6716,Z2243,Z2243⟩,⟨Z3376,Z7463,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3611,(R Z7833 u108 108),(R u65 Z33 65)⟩,⟨(R u65 Z856 65),(R Z4883 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1796,Z5769,Z1796,Z1796⟩,⟨Z2596,Z6863,Z2596,Z2596⟩⟩,⟨⟨(R Z298 u69 69),Z3795,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1073 u69 69),(R Z5198 u90 90),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1905,Z5998,Z1905,Z1905⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7023 u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z462,(R Z4115 u124 124),Z462,Z462⟩,⟨(R u96 (R u84 Z1225 84) 96),(R Z5397 u90 90),(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,⟨Z2071,Z6394,Z2071,Z2071⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7234 u108 108),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4723 u120 120) u124 124),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u96 (R u92 Z1643 92) 96),(R Z5564 u124 124),(R u96 (R u92 Z1643 92) 96),(R u96 (R u92 Z1643 92) 96)⟩,⟨Z2259,Z6740,Z2259,Z2259⟩,⟨Z3428,Z7547,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3656,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z906 84),Z4927,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1825,Z5798,Z1825,Z1825⟩,⟨Z2630,Z6888,Z2630,Z2630⟩⟩,⟨⟨(R u71 Z330 71),Z3835,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1108,(R Z5266 u124 124),Z1108,Z1108⟩,⟨(R (R Z1950 u46 46) u54 54),Z6078,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u126 Z2816 126),Z7080,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z514,(R Z4342 u91 91),Z514,Z514⟩,⟨Z1358,(R Z5449 u91 91),Z1358,Z1358⟩,⟨(R u121 Z2112 121),Z6506,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3204 126),Z7285,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z704 u110 110),(R Z4775 u76 76),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u65 Z1703 65),Z5665,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u111 Z2428 111),Z6758,(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3470,Z7625,Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z141,Z3708,Z141,Z141⟩,⟨(R u92 (R u84 Z1001 84) 92),Z4967,(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨Z1845,(R Z5826 u124 124),Z1845,Z1845⟩,⟨Z2658,Z6912,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z362 71),Z3890,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1135 7),(R Z5305 u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1977,Z6150,Z1977,Z1977⟩,⟨(R u127 Z2865 127),Z7145,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z559,(R Z4579 u120 120),Z559,Z559⟩,⟨Z1487,(R (R Z5486 u91 91) u124 124),Z1487,Z1487⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6638 u108 108),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3321,Z7377,Z3321,Z3321⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R (R (R Z4811 u76 76) u91 91) u124 124),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1741,(R Z5696 u124 124),Z1741,Z1741⟩,⟨(R u64 Z2473 64),(R Z6789 u108 108),(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3524,(R Z7708 u108 108),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3574,(R Z7804 u108 108),(R u1 Z16 1)⟩,⟨(R u1 Z814 1),(R Z4863 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1765,(R Z5747 u120 120),Z1765,Z1765⟩,⟨(R u121 Z2551 121),Z6831,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z284,Z3763,Z284,Z284⟩,⟨Z1044,(R Z5034 u124 124),Z1044,Z1044⟩,⟨Z1877,(R Z5864 u124 124),Z1877,Z1877⟩,⟨(R Z2690 u20 20),Z6980,(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4041 u76 76) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1182,(R Z5375 u90 90),Z1182,Z1182⟩,⟨Z2042,Z6330,Z2042,Z2042⟩,⟨(R u57 Z2947 57),Z7203,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z644,(R Z4667 u124 124),Z644,Z644⟩,⟨(R u96 Z1581 96),(R Z5529 u120 120),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2247,Z6723,Z2247,Z2247⟩,⟨Z3384,(R Z7470 u108 108),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3633,(R Z7851 u108 108),(R u1 Z37 1)⟩,⟨Z871,(R (R Z4887 u76 76) u124 124),Z871,Z871⟩,⟨Z1813,Z5774,Z1813,Z1813⟩,⟨Z2605,Z6868,Z2605,Z2605⟩⟩,⟨⟨(R u7 Z310 7),Z3803,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1077,(R Z5213 u91 91),Z1077,Z1077⟩,⟨(R Z1920 u69 69),(R Z6014 u108 108),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2757,(R Z7032 u108 108),Z2757,Z2757⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4226,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u57 Z1244 57),(R (R Z5405 u90 90) u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2079 u120 120),Z6414,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z3020 57),Z7260,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z680,(R Z4739 u76 76),Z680,Z680⟩,⟨Z1659,Z5572,Z1659,Z1659⟩,⟨Z2264,(R Z6744 u108 108),Z2264,Z2264⟩,⟨Z3441,(R Z7562 u108 108),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3670,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z938 u20 20),(R Z4940 u90 90),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1829,(R Z5804 u120 120),Z1829,Z1829⟩,⟨Z2642,Z6893,Z2642,Z2642⟩⟩,⟨⟨Z334,Z3841,Z334,Z334⟩,⟨Z1115,(R Z5275 u124 124),Z1115,Z1115⟩,⟨Z1956,Z6098,Z1956,Z1956⟩,⟨Z2826,Z7090,Z2826,Z2826⟩⟩,⟨⟨Z519,(R (R Z4363 u91 91) u124 124),Z519,Z519⟩,⟨(R Z1365 u28 28),(R (R Z5462 u91 91) u124 124),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2121 121),Z6526,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u127 (R u111 Z3254 111) 127),(R Z7303 u108 108),(R u127 (R u111 Z3254 111) 127),(R u127 (R u111 Z3254 111) 127)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4782 u76 76) u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1714,Z5673,Z1714,Z1714⟩,⟨(R u127 (R u111 Z2433 111) 127),Z6763,(R u127 (R u111 Z2433 111) 127),(R u127 (R u111 Z2433 111) 127)⟩,⟨Z3489,Z7641,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3715,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u92 (R u84 Z1005 84) 92),Z4992,(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨Z1851,(R Z5833 u124 124),Z1851,Z1851⟩,⟨Z2662,Z6920,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z366 71),(R Z3982 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1143 7),(R (R Z5318 u90 90) u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1990 7),Z6174,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2874 u120 120),Z7152,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R Z570 u28 28),(R Z4610 u120 120),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R Z1497 u125 125),(R Z5494 u91 91),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R Z2185 u108 108) u110 110),(R Z6658 u108 108),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3326,Z7386,Z3326,Z3326⟩⟩,⟨⟨Z769,(R (R Z4823 u76 76) u120 120),Z769,Z769⟩,⟨Z1749,(R Z5702 u120 120),Z1749,Z1749⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),Z6798,(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩,⟨Z3531,(R Z7723 u108 108),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,Z7810,(R u65 Z21 65)⟩,⟨(R u65 Z840 65),(R Z4869 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1773,Z5755,Z1773,Z1773⟩,⟨Z2570,(R Z6835 u108 108),Z2570,Z2570⟩⟩,⟨⟨Z290,Z3778,Z290,Z290⟩,⟨Z1053,Z5042,Z1053,Z1053⟩,⟨Z1893,Z5958,Z1893,Z1893⟩,⟨(R u84 Z2702 84),Z6990,(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨Z440,(R Z4058 u90 90),Z440,Z440⟩,⟨(R Z1206 u32 32),(R (R Z5379 u90 90) u120 120),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2053,Z6354,Z2053,Z2053⟩,⟨(R u121 Z2952 121),(R Z7211 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z650 u69 69),(R Z4698 u120 120),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u127 (R u96 Z1589 96) 127),Z5544,(R u127 (R u96 Z1589 96) 127),(R u127 (R u96 Z1589 96) 127)⟩,⟨Z2251,Z6730,Z2251,Z2251⟩,⟨Z3390,Z7505,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3644,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z885 u20 20),(R Z4894 u76 76),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1817,(R Z5781 u124 124),Z1817,Z1817⟩,⟨Z2611,(R Z6874 u108 108),Z2611,Z2611⟩⟩,⟨⟨(R u7 Z317 7),Z3809,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1097 u30 30),Z5230,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1924,Z6034,Z1924,Z1924⟩,⟨(R Z2766 u125 125),Z7044,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4247 u124 124),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u121 Z1280 121),(R (R Z5412 u90 90) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2083,(R Z6434 u108 108),Z2083,Z2083⟩,⟨(R u57 Z3033 57),Z7272,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z689,(R Z4745 u76 76),Z689,Z689⟩,⟨Z1680,(R Z5579 u124 124),Z1680,Z1680⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z6749,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3447,(R Z7584 u108 108),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3675,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z944 84),(R (R Z4949 u90 90) u120 120),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1833,(R Z5809 u124 124),Z1833,Z1833⟩,⟨Z2646,(R Z6897 u108 108),Z2646,Z2646⟩⟩,⟨⟨(R u7 Z338 7),Z3860,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1123,(R Z5289 u120 120),Z1123,Z1123⟩,⟨Z1963,Z6114,Z1963,Z1963⟩,⟨(R Z2847 u63 63),Z7111,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),Z4478,(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨Z1464,(R (R Z5470 u91 91) u120 120),Z1464,Z1464⟩,⟨(R u121 Z2128 121),Z6594,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7336,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4792 u76 76) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1724,(R Z5685 u124 124),Z1724,Z1724⟩,⟨(R u127 (R u111 Z2439 111) 127),Z6767,(R u127 (R u111 Z2439 111) 127),(R u127 (R u111 Z2439 111) 127)⟩,⟨Z3501,Z7668,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3721,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u84 Z1009 84),(R Z4999 u120 120),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1860,(R Z5841 u124 124),Z1860,Z1860⟩,⟨Z2666,Z6930,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z370 71),(R Z4002 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z5325 u90 90) u91 91) u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2010 71),Z6202,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u64 Z2886 64),(R Z7163 u108 108),(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨Z605,Z4627,Z605,Z605⟩,⟨(R u126 Z1535 126),(R (R Z5500 u91 91) u120 120),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2198,Z6682,Z2198,Z2198⟩,⟨Z3352,Z7416,Z3352,Z3352⟩⟩,⟨⟨(R Z782 u32 32),(R Z4840 u76 76),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1753,(R Z5715 u124 124),Z1753,Z1753⟩,⟨(R u57 Z2518 57),(R Z6802 u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3546,Z7769,Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3563,(R Z7787 u108 108),(R u1 Z5 1)⟩,⟨(R u96 Z794 96),(R (R Z4847 u76 76) u124 124),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1758,(R Z5735 u120 120),Z1758,Z1758⟩,⟨(R u121 Z2538 121),(R Z6814 u108 108),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z247,Z3735,Z247,Z247⟩,⟨(R u92 (R u84 Z1014 84) 92),Z5016,(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,⟨(R Z1868 u108 108),(R (R Z5850 u120 120) u124 124),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2672,(R Z6955 u108 108),Z2672,Z2672⟩⟩,⟨⟨(R u1 Z398 1),(R Z4018 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1167 71),(R Z5356 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2019 71),Z6274,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2897,(R Z7184 u108 108),Z2897,Z2897⟩⟩,⟨⟨Z625,(R Z4643 u124 124),Z625,Z625⟩,⟨Z1553,Z5522,Z1553,Z1553⟩,⟨(R u111 Z2232 111),Z6713,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3372,(R Z7440 u108 108),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3606,Z7825,(R u65 Z27 65)⟩,⟨(R u65 Z851 65),(R (R Z4874 u76 76) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1791,(R Z5765 u120 120),Z1791,Z1791⟩,⟨(R (R Z2586 u54 54) u58 58),Z6858,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R Z295 u69 69),Z3786,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1067,(R Z5051 u120 120),Z1067,Z1067⟩,⟨Z1899,Z5982,Z1899,Z1899⟩,⟨(R (R Z2740 u54 54) u61 61),Z7017,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z456,(R Z4110 u120 120),Z456,Z456⟩,⟨(R u96 (R u84 Z1219 84) 96),(R (R Z5388 u90 90) u124 124),(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨Z2061,Z6378,Z2061,Z2061⟩,⟨(R u121 Z2961 121),Z7227,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z657,(R Z4714 u124 124),Z657,Z657⟩,⟨(R u96 (R u92 Z1637 92) 96),(R Z5556 u120 120),(R u96 (R u92 Z1637 92) 96),(R u96 (R u92 Z1637 92) 96)⟩,⟨Z2256,Z6735,Z2256,Z2256⟩,⟨Z3424,Z7520,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3652,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z897,(R (R (R Z4901 u76 76) u120 120) u124 124),Z897,Z897⟩,⟨Z1822,(R Z5793 u120 120),Z1822,Z1822⟩,⟨Z2623,Z6885,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z327 71),Z3825,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1103,(R Z5255 u120 120),Z1103,Z1103⟩,⟨(R (R Z1945 u46 46) u54 54),Z6066,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 Z2806 126),(R Z7064 u108 108),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z503,(R (R Z4305 u90 90) u124 124),Z503,Z503⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5428 u91 91) u120 120),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2097 57),(R Z6478 u108 108),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u64 Z3076 64),(R Z7279 u108 108),(R u64 Z3076 64),(R u64 Z3076 64)⟩⟩,⟨⟨(R Z701 u110 110),(R (R Z4768 u76 76) u90 90),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u65 Z1698 65),(R Z5660 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u111 Z2334 111),Z6755,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3456,(R Z7614 u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3694,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u92 (R u84 Z998 84) 92),(R Z4961 u91 91),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨Z1838,(R Z5821 u124 124),Z1838,Z1838⟩,⟨Z2655,Z6905,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z343 7),Z3868,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1128,(R Z5300 u120 120),Z1128,Z1128⟩,⟨(R Z1974 u110 110),Z6138,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u127 Z2862 127),Z7122,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z553,(R Z4547 u124 124),Z553,Z553⟩,⟨Z1476,(R (R Z5478 u91 91) u120 120),Z1476,Z1476⟩,⟨(R (R Z2157 u46 46) u58 58),Z6626,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3317,(R Z7366 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4797 u76 76) u90 90) u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1734,Z5693,Z1734,Z1734⟩,⟨(R u111 Z2449 111),Z6777,(R u111 Z2449 111),(R u111 Z2449 111)⟩,⟨Z3519,Z7698,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3569,(R Z7799 u108 108),(R u1 Z13 1)⟩,⟨(R u96 Z804 96),(R Z4859 u76 76),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1762,(R Z5741 u124 124),Z1762,Z1762⟩,⟨(R u121 Z2547 121),Z6824,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z269,Z3741,Z269,Z269⟩,⟨Z1024,(R Z5026 u120 120),Z1024,Z1024⟩,⟨Z1873,(R Z5858 u124 124),Z1873,Z1873⟩,⟨Z2680,Z6975,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z422 65),(R Z4030 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1174 71),(R (R Z5370 u90 90) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2030,Z6306,Z2030,Z2030⟩,⟨(R u57 Z2941 57),(R Z7198 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z632,(R Z4663 u120 120),Z632,Z632⟩,⟨(R (R Z1577 u32 32) u63 63),Z5526,(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨Z2244,Z6717,Z2244,Z2244⟩,⟨Z3378,(R Z7464 u108 108),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3613,(R Z7838 u108 108),(R (R u65 Z34 65) u69 69)⟩,⟨Z859,(R Z4884 u76 76),Z859,Z859⟩,⟨Z1797,Z5770,Z1797,Z1797⟩,⟨Z2598,Z6864,Z2598,Z2598⟩⟩,⟨⟨(R u7 Z304 7),Z3799,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1074 u69 69),(R Z5202 u90 90),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1909,Z6002,Z1909,Z1909⟩,⟨Z2748,Z7025,Z2748,Z2748⟩⟩,⟨⟨Z464,(R Z4194 u91 91),Z464,Z464⟩,⟨Z1235,(R (R Z5400 u90 90) u120 120),Z1235,Z1235⟩,⟨Z2074,Z6398,Z2074,Z2074⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7241,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4734 u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u96 (R u92 Z1644 92) 96),Z5567,(R u96 (R u92 Z1644 92) 96),(R u96 (R u92 Z1644 92) 96)⟩,⟨Z2260,Z6741,Z2260,Z2260⟩,⟨Z3430,(R Z7548 u108 108),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3661,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z909,Z4930,Z909,Z909⟩,⟨Z1826,(R Z5799 u120 120),Z1826,Z1826⟩,⟨Z2632,Z6889,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z331 71),Z3837,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1110,Z5268,Z1110,Z1110⟩,⟨Z1951,Z6082,Z1951,Z1951⟩,⟨(R u126 Z2818 126),Z7083,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z515,(R (R Z4358 u91 91) u120 120),Z515,Z515⟩,⟨Z1361,(R (R Z5451 u91 91) u120 120),Z1361,Z1361⟩,⟨(R u121 Z2115 121),Z6510,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3206 126),Z7286,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z705,(R Z4777 u76 76),Z705,Z705⟩,⟨(R u65 Z1704 65),Z5667,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u111 Z2429 111),Z6759,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3471,(R Z7628 u108 108),Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z156,Z3710,Z156,Z156⟩,⟨(R u84 Z1002 84),(R Z4976 u120 120),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1847,(R Z5829 u120 120),Z1847,Z1847⟩,⟨Z2659,(R Z6913 u108 108),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z363 71),(R Z3895 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1137 7),(R Z5307 u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1981 7),(R Z6154 u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u127 Z2866 127),Z7146,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z561,(R Z4582 u124 124),Z561,Z561⟩,⟨Z1490,(R Z5488 u91 91),Z1490,Z1490⟩,⟨(R (R Z2162 u46 46) u58 58),Z6646,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3322,Z7378,Z3322,Z3322⟩⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R Z4817 u76 76),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1743,Z5698,Z1743,Z1743⟩,⟨(R u64 Z2474 64),Z6791,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3527,Z7713,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3575,Z7806,(R u1 Z17 1)⟩,⟨(R u1 Z817 1),(R Z4864 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1767,(R Z5748 u124 124),Z1767,Z1767⟩,⟨Z2556,Z6832,Z2556,Z2556⟩⟩,⟨⟨Z287,Z3773,Z287,Z287⟩,⟨Z1046,Z5036,Z1046,Z1046⟩,⟨Z1879,(R (R Z5866 u120 120) u124 124),Z1879,Z1879⟩,⟨(R Z2691 u20 20),Z6985,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4042 u76 76) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1198,(R Z5376 u90 90),Z1198,Z1198⟩,⟨Z2044,(R Z6334 u108 108),Z2044,Z2044⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7204,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z646 u69 69),(R Z4683 u120 120),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u96 Z1582 96),(R Z5530 u124 124),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2248,Z6724,Z2248,Z2248⟩,⟨Z3385,Z7472,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3635,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z881,(R Z4889 u76 76),Z881,Z881⟩,⟨Z1814,(R Z5776 u120 120),Z1814,Z1814⟩,⟨Z2607,Z6869,Z2607,Z2607⟩⟩,⟨⟨(R u7 Z314 7),Z3805,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1079,(R Z5215 u91 91),Z1079,Z1079⟩,⟨(R Z1921 u69 69),Z6022,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2758,(R Z7033 u108 108),Z2758,Z2758⟩⟩,⟨⟨(R Z488 u76 76),Z4227,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u57 Z1248 57),(R (R Z5406 u90 90) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2080 u120 120),Z6418,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z3021 57),(R Z7261 u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z681,(R Z4742 u76 76),Z681,Z681⟩,⟨(R u1 Z1663 1),(R Z5574 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2268,Z6746,Z2268,Z2268⟩,⟨Z3443,Z7572,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3671,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z940 u20 20),(R Z4946 u90 90),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1830,(R Z5805 u124 124),Z1830,Z1830⟩,⟨Z2643,Z6894,Z2643,Z2643⟩⟩,⟨⟨(R u7 Z335 7),Z3854,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1118,Z5278,Z1118,Z1118⟩,⟨Z1957,Z6102,Z1957,Z1957⟩,⟨Z2831,(R Z7091 u108 108),Z2831,Z2831⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4411 u120 120),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1447,(R Z5466 u91 91),Z1447,Z1447⟩,⟨(R u121 Z2123 121),Z6530,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u127 Z3255 127),Z7313,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4785 u76 76) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1718,(R Z5677 u120 120),Z1718,Z1718⟩,⟨(R u111 Z2434 111),Z6764,(R u111 Z2434 111),(R u111 Z2434 111)⟩,⟨Z3491,Z7654,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3716,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1006 84),Z4994,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1854,(R (R Z5835 u120 120) u124 124),Z1854,Z1854⟩,⟨Z2663,Z6925,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z3986 u76 76) u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1145 7),(R (R Z5320 u90 90) u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1993 7),Z6178,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u64 Z2883 64),Z7153,(R u64 Z2883 64),(R u64 Z2883 64)⟩⟩,⟨⟨(R Z572 u28 28),(R Z4614 u124 124),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R Z1498 u125 125),(R (R Z5496 u91 91) u120 120),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2187 u110 110),Z6666,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3337,Z7390,Z3337,Z3337⟩⟩,⟨⟨Z771,(R (R Z4824 u76 76) u124 124),Z771,Z771⟩,⟨Z1750,(R Z5703 u124 124),Z1750,Z1750⟩,⟨Z2507,Z6799,Z2507,Z2507⟩,⟨Z3533,Z7725,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3593,(R Z7813 u108 108),(R u65 Z22 65)⟩,⟨(R u65 Z843 65),(R Z4870 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1787,Z5756,Z1787,Z1787⟩,⟨Z2576,Z6849,Z2576,Z2576⟩⟩,⟨⟨Z291,Z3780,Z291,Z291⟩,⟨Z1056,(R Z5044 u120 120),Z1056,Z1056⟩,⟨Z1894,Z5962,Z1894,Z1894⟩,⟨(R u84 Z2708 84),Z7002,(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨Z443,Z4082,Z443,Z443⟩,⟨(R (R Z1207 u20 20) u32 32),(R (R Z5380 u90 90) u124 124),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2055,Z6358,Z2055,Z2055⟩,⟨(R u121 Z2953 121),Z7215,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z651 u69 69),(R Z4699 u120 120),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u127 Z1594 127),(R Z5548 u120 120),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2252,Z6731,Z2252,Z2252⟩,⟨Z3413,(R Z7508 u108 108),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3645,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z887 u20 20),(R (R Z4895 u76 76) u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1818,(R Z5783 u120 120),Z1818,Z1818⟩,⟨Z2612,Z6876,Z2612,Z2612⟩⟩,⟨⟨(R u71 Z319 71),Z3818,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5231,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1925,Z6046,Z1925,Z1925⟩,⟨(R Z2767 u125 125),Z7046,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4274 u90 90),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5413 u90 90) u124 124),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u57 Z2086 57),Z6442,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3034 57),Z7273,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z690,(R Z4746 u76 76),Z690,Z690⟩,⟨(R u65 Z1689 65),(R Z5581 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z6750,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3451,Z7605,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3677,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z947 84),(R (R Z4950 u90 90) u124 124),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1834,(R Z5811 u120 120),Z1834,Z1834⟩,⟨Z2647,Z6899,Z2647,Z2647⟩⟩,⟨⟨(R u7 Z339 7),Z3861,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1124,(R Z5290 u124 124),Z1124,Z1124⟩,⟨Z1966,Z6118,Z1966,Z1966⟩,⟨Z2848,Z7112,Z2848,Z2848⟩⟩,⟨⟨Z547,Z4486,Z547,Z547⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5471 u91 91) u124 124),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2136,Z6602,Z2136,Z2136⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7341,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4793 u76 76) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1726,Z5687,Z1726,Z1726⟩,⟨(R u127 (R u111 Z2441 111) 127),Z6768,(R u127 (R u111 Z2441 111) 127),(R u127 (R u111 Z2441 111) 127)⟩,⟨Z3503,(R Z7674 u108 108),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3722,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u92 (R u84 Z1010 84) 92),(R Z5000 u124 124),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨Z1863,(R Z5844 u120 120),Z1863,Z1863⟩,⟨Z2667,Z6938,Z2667,Z2667⟩⟩,⟨⟨Z386,(R Z4006 u76 76),Z386,Z386⟩,⟨(R u71 Z1158 71),(R Z5335 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u111 (R u71 Z2012 71) 111),Z6206,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R u64 Z2887 64),(R Z7168 u108 108),(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z609,Z4635,Z609,Z609⟩,⟨(R u126 Z1536 126),(R (R Z5501 u91 91) u124 124),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2212 u47 47),Z6686,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3353,(R Z7419 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R Z783 u32 32),(R Z4842 u76 76),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1754,(R Z5722 u120 120),Z1754,Z1754⟩,⟨(R u57 Z2521 57),Z6807,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3547,Z7774,Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3564,Z7789,(R u1 Z6 1)⟩,⟨(R u96 Z798 96),(R Z4853 u76 76),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1759,(R Z5736 u124 124),Z1759,Z1759⟩,⟨(R u121 Z2541 121),Z6817,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z264,Z3737,Z264,Z264⟩,⟨(R u92 (R u84 Z1016 84) 92),Z5017,(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨(R Z1869 u108 108),(R Z5854 u120 120),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2674,Z6957,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z415 65),(R Z4022 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1169 71),(R Z5358 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u111 (R u71 Z2021 71) 111),Z6286,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R u64 Z2898 64),Z7186,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨Z626,Z4651,Z626,Z626⟩,⟨Z1564,Z5523,Z1564,Z1564⟩,⟨(R u111 Z2233 111),Z6714,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3373,Z7454,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3609,(R Z7828 u108 108),(R u65 Z31 65)⟩,⟨(R u65 Z853 65),(R (R Z4880 u76 76) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1793,(R Z5766 u124 124),Z1793,Z1793⟩,⟨Z2592,(R Z6859 u108 108),Z2592,Z2592⟩⟩,⟨⟨(R Z296 u69 69),Z3793,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1070 u69 69),(R Z5052 u124 124),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1900,Z5986,Z1900,Z1900⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7018 u108 108),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z459,(R Z4111 u120 120),Z459,Z459⟩,⟨(R u84 Z1220 84),(R (R Z5394 u90 90) u120 120),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2067,Z6382,Z2067,Z2067⟩,⟨(R u121 Z2962 121),Z7231,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z663,(R Z4715 u124 124),Z663,Z663⟩,⟨(R u96 (R u92 Z1638 92) 96),(R Z5557 u124 124),(R u96 (R u92 Z1638 92) 96),(R u96 (R u92 Z1638 92) 96)⟩,⟨Z2257,Z6737,Z2257,Z2257⟩,⟨Z3425,Z7532,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3653,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z902 84),(R Z4921 u90 90),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1823,(R Z5794 u124 124),Z1823,Z1823⟩,⟨Z2626,Z6886,Z2626,Z2626⟩⟩,⟨⟨(R u71 Z328 71),Z3830,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1105,(R Z5256 u124 124),Z1105,Z1105⟩,⟨(R (R Z1948 u46 46) u54 54),Z6070,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 Z2807 126),Z7075,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z509,(R (R Z4306 u90 90) u124 124),Z509,Z509⟩,⟨Z1352,(R (R Z5429 u91 91) u124 124),Z1352,Z1352⟩,⟨(R u57 Z2099 57),Z6486,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u64 Z3088 64),Z7281,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R Z702 u110 110),(R Z4772 u76 76),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u65 Z1700 65),(R Z5661 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u111 Z2336 111),Z6756,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3458,Z7616,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3696,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z999 84),(R (R Z4963 u91 91) u120 120),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1839,Z5823,Z1839,Z1839⟩,⟨Z2656,Z6906,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z344 7),Z3875,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1129,(R Z5301 u124 124),Z1129,Z1129⟩,⟨(R Z1975 u110 110),Z6142,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2863,(R Z7124 u108 108),Z2863,Z2863⟩⟩,⟨⟨Z555,Z4562,Z555,Z555⟩,⟨Z1481,(R (R Z5479 u91 91) u124 124),Z1481,Z1481⟩,⟨(R (R Z2159 u46 46) u58 58),Z6630,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3318,Z7370,Z3318,Z3318⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R (R Z4801 u76 76) u91 91),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1735,Z5694,Z1735,Z1735⟩,⟨Z2454,Z6785,Z2454,Z2454⟩,⟨Z3521,Z7705,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3570,Z7801,(R u1 Z14 1)⟩,⟨(R Z806 u76 76),(R Z4861 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1763,(R Z5744 u120 120),Z1763,Z1763⟩,⟨(R u121 Z2548 121),(R Z6825 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z270,Z3756,Z270,Z270⟩,⟨Z1032,(R Z5027 u124 124),Z1032,Z1032⟩,⟨Z1874,(R (R Z5860 u120 120) u124 124),Z1874,Z1874⟩,⟨Z2683,Z6976,Z2683,Z2683⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4037 u76 76) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1175 71),(R (R Z5371 u90 90) u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2036,Z6318,Z2036,Z2036⟩,⟨(R u57 Z2945 57),Z7200,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z635,(R Z4665 u124 124),Z635,Z635⟩,⟨(R (R Z1578 u32 32) u63 63),Z5527,(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨Z2245,Z6719,Z2245,Z2245⟩,⟨Z3380,Z7468,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z35,Z3620,(R Z7844 u108 108),Z35⟩,⟨Z864,(R Z4885 u76 76),Z864,Z864⟩,⟨Z1799,(R Z5771 u120 120),Z1799,Z1799⟩,⟨Z2599,(R Z6865 u108 108),Z2599,Z2599⟩⟩,⟨⟨(R u7 Z305 7),Z3800,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1075 u69 69),(R (R Z5205 u90 90) u120 120),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1914,Z6006,Z1914,Z1914⟩,⟨Z2749,(R Z7027 u108 108),Z2749,Z2749⟩⟩,⟨⟨Z473,Z4218,Z473,Z473⟩,⟨(R u57 Z1239 57),(R (R Z5401 u90 90) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2077 u120 120),Z6402,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7243,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4735 u76 76) u90 90),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u96 (R u92 Z1649 92) 96),(R Z5569 u120 120),(R u96 (R u92 Z1649 92) 96),(R u96 (R u92 Z1649 92) 96)⟩,⟨Z2261,Z6742,Z2261,Z2261⟩,⟨Z3433,(R Z7557 u108 108),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3663,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z915 u90 90),(R Z4934 u120 120),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1827,(R Z5800 u124 124),Z1827,Z1827⟩,⟨Z2634,Z6890,Z2634,Z2634⟩⟩,⟨⟨(R u71 Z332 71),Z3839,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1112,Z5270,Z1112,Z1112⟩,⟨Z1953,(R Z6086 u108 108),Z1953,Z1953⟩,⟨(R Z2821 u120 120),Z7084,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨Z517,(R (R Z4359 u91 91) u120 120),Z517,Z517⟩,⟨(R Z1363 u28 28),(R (R Z5452 u91 91) u124 124),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2117 121),Z6514,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3208 126),(R Z7288 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4778 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1706,(R Z5669 u120 120),Z1706,Z1706⟩,⟨(R u127 (R u111 Z2430 111) 127),(R Z6760 u108 108),(R u127 (R u111 Z2430 111) 127),(R u127 (R u111 Z2430 111) 127)⟩,⟨Z3472,Z7636,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3712,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1003 84),(R Z4977 u124 124),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1848,(R Z5830 u124 124),Z1848,Z1848⟩,⟨Z2660,Z6915,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z364 71),Z3931,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1139 7),(R Z5308 u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1984 7),Z6162,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u127 Z2868 127),Z7147,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z564,(R Z4583 u124 124),Z564,Z564⟩,⟨(R Z1495 u125 125),(R (R Z5491 u91 91) u120 120),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2171,Z6650,Z2171,Z2171⟩,⟨Z3323,(R Z7379 u108 108),Z3323,Z3323⟩⟩,⟨⟨Z758,(R Z4819 u76 76),Z758,Z758⟩,⟨Z1744,(R Z5699 u120 120),Z1744,Z1744⟩,⟨(R (R Z2476 u46 46) u47 47),Z6794,(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,⟨Z3528,(R Z7714 u108 108),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3578,Z7807,(R u1 Z18 1)⟩,⟨(R u1 Z823 1),(R (R Z4865 u76 76) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1770,(R (R Z5750 u120 120) u124 124),Z1770,Z1770⟩,⟨Z2560,Z6833,Z2560,Z2560⟩⟩,⟨⟨Z288,Z3775,Z288,Z288⟩,⟨Z1049,(R Z5039 u120 120),Z1049,Z1049⟩,⟨Z1882,(R (R Z5869 u120 120) u124 124),Z1882,Z1882⟩,⟨Z2695,Z6987,Z2695,Z2695⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4043 u76 76) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z5377 u90 90),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2047,Z6342,Z2047,Z2047⟩,⟨(R u121 Z2949 121),Z7208,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z647 u69 69),(R Z4686 u124 124),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u127 (R u96 Z1583 96) 127),(R Z5539 u120 120),(R u127 (R u96 Z1583 96) 127),(R u127 (R u96 Z1583 96) 127)⟩,⟨Z2249,Z6726,Z2249,Z2249⟩,⟨Z3386,(R Z7479 u108 108),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3641,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z882,(R (R Z4891 u76 76) u120 120),Z882,Z882⟩,⟨Z1815,(R Z5777 u124 124),Z1815,Z1815⟩,⟨Z2608,(R Z6870 u108 108),Z2608,Z2608⟩⟩,⟨⟨(R u7 Z315 7),Z3806,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1082,(R (R Z5219 u91 91) u120 120),Z1082,Z1082⟩,⟨(R Z1922 u69 69),Z6026,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2761,Z7037,Z2761,Z2761⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4238,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u57 Z1250 57),(R (R Z5409 u90 90) u120 120),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2081 u120 120),Z6422,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z3022 57),Z7265,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z683,(R Z4743 u76 76),Z683,Z683⟩,⟨(R u1 Z1666 1),(R Z5575 u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2295,Z6747,Z2295,Z2295⟩,⟨Z3445,(R Z7574 u108 108),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z87,Z3672,Z87,Z87⟩,⟨(R Z942 u20 20),(R Z4947 u90 90),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1831,Z5807,Z1831,Z1831⟩,⟨Z2644,Z6895,Z2644,Z2644⟩⟩,⟨⟨(R u7 Z336 7),Z3858,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1119,(R Z5282 u120 120),Z1119,Z1119⟩,⟨Z1960,Z6106,Z1960,Z1960⟩,⟨Z2838,(R Z7103 u108 108),Z2838,Z2838⟩⟩,⟨⟨(R Z541 u76 76),(R Z4414 u124 124),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1459,(R Z5467 u91 91),Z1459,Z1459⟩,⟨(R u121 Z2125 121),Z6582,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u127 (R u111 Z3256 111) 127),Z7325,(R u127 (R u111 Z3256 111) 127),(R u127 (R u111 Z3256 111) 127)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4787 u76 76) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1720,(R Z5678 u124 124),Z1720,Z1720⟩,⟨(R u127 (R u111 Z2435 111) 127),Z6765,(R u127 (R u111 Z2435 111) 127),(R u127 (R u111 Z2435 111) 127)⟩,⟨Z3498,(R Z7663 u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3718,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u92 (R u84 Z1007 84) 92),Z4997,(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨Z1856,Z5838,Z1856,Z1856⟩,⟨Z2664,Z6926,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z3990 u76 76) u91 91),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1146 7),(R (R Z5322 u90 90) u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1996 7),Z6182,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2884,(R Z7154 u108 108),Z2884,Z2884⟩⟩,⟨⟨Z599,(R Z4615 u124 124),Z599,Z599⟩,⟨(R Z1499 u125 125),(R (R Z5497 u91 91) u124 124),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2188 u108 108) u110 110),Z6670,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3341,(R Z7393 u108 108),Z3341,Z3341⟩⟩,⟨⟨(R Z779 u32 32),(R Z4838 u76 76),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1751,(R (R Z5705 u120 120) u124 124),Z1751,Z1751⟩,⟨(R u57 Z2509 57),Z6800,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3534,(R Z7728 u108 108),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3594,Z7817,(R u65 Z23 65)⟩,⟨(R u65 Z845 65),(R Z4871 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1788,(R Z5758 u120 120),Z1788,Z1788⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6852 u108 108),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨Z292,Z3782,Z292,Z292⟩,⟨Z1058,(R Z5045 u124 124),Z1058,Z1058⟩,⟨Z1895,Z5970,Z1895,Z1895⟩,⟨(R (R Z2713 u120 120) u124 124),Z7009,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩,⟨⟨Z452,Z4083,Z452,Z452⟩,⟨(R (R Z1208 u20 20) u32 32),(R Z5383 u90 90),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨Z2056,Z6366,Z2056,Z2056⟩,⟨(R u121 Z2955 121),Z7220,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z652,(R Z4702 u124 124),Z652,Z652⟩,⟨(R u127 Z1595 127),(R Z5549 u124 124),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2253,Z6732,Z2253,Z2253⟩,⟨Z3415,Z7510,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3647,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z888 u20 20),(R (R Z4896 u76 76) u124 124),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1819,(R Z5784 u124 124),Z1819,Z1819⟩,⟨Z2613,(R Z6879 u108 108),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z320 71),Z3821,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5232 u120 120),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1928,Z6050,Z1928,Z1928⟩,⟨(R Z2770 u125 125),(R Z7049 u108 108),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z493,(R (R Z4301 u90 90) u120 120),Z493,Z493⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z5415 u90 90) u120 120) u124 124),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2089 57),Z6446,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7274 u108 108),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z692,(R Z4747 u76 76),Z692,Z692⟩,⟨(R u65 Z1692 65),(R Z5582 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z6751,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3452,(R Z7608 u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3679,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z950 84),(R Z4954 u91 91),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1835,(R Z5812 u124 124),Z1835,Z1835⟩,⟨Z2649,Z6900,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z340 7),Z3862,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1125,Z5294,Z1125,Z1125⟩,⟨Z1969,Z6122,Z1969,Z1969⟩,⟨(R Z2849 u63 63),(R Z7114 u108 108),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z548,(R Z4506 u124 124),Z548,Z548⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5474 u91 91),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2138,Z6610,Z2138,Z2138⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7346,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4794 u76 76) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1729,Z5688,Z1729,Z1729⟩,⟨(R u127 (R u111 Z2443 111) 127),Z6770,(R u127 (R u111 Z2443 111) 127),(R u127 (R u111 Z2443 111) 127)⟩,⟨Z3505,Z7676,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3727,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u92 (R u84 Z1011 84) 92),(R Z5009 u120 120),(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨(R Z1865 u108 108),(R Z5845 u124 124),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2668,Z6939,Z2668,Z2668⟩⟩,⟨⟨Z387,(R Z4010 u76 76),Z387,Z387⟩,⟨(R u71 Z1161 71),(R (R Z5337 u90 90) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2013 71),Z6214,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2888,Z7176,Z2888,Z2888⟩⟩,⟨⟨Z615,(R Z4638 u120 120),Z615,Z615⟩,⟨(R u126 (R u96 Z1541 96) 126),(R (R Z5503 u91 91) u120 120),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨Z2213,(R Z6694 u108 108),Z2213,Z2213⟩,⟨Z3355,Z7427,Z3355,Z3355⟩⟩,⟨⟨(R Z784 u32 32),(R Z4843 u76 76),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1755,(R Z5723 u124 124),Z1755,Z1755⟩,⟨(R u57 Z2524 57),Z6810,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3548,Z7777,Z3548,Z3548⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43933 ok43933)
