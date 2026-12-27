import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s42031 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244331) (lf 7305793440084505690132) (lf 90117)) (node (lf 1286173) (lf 126450683084811) (lf 1286173) (lf 1286173)) (node (lf 104466155389082) (lf 116556286296104) (lf 104466155389082) (lf 104466155389082)) (node (lf 14430150857) (lf 112157703012428) (lf 14430150857) (lf 14430150857))) (node (node (lf 79791760533807327459983364) (lf 3506533) (lf 855785094605422618) (lf 79791760533807327459983364)) (node (lf 1335331) (lf 837753101091291160) (lf 1335331) (lf 1335331)) (node (lf 125908377247941) (lf 8412697176895033917484) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007331) (lf 7674476113383164837896) (lf 15504007331) (lf 15504007331))) (node (node (lf 2214731789) (lf 85770966990876) (lf 1044943976207532068) (lf 2214731789)) (node (lf 102816082665643) (lf 819740898383806492) (lf 102816082665643) (lf 102816082665643)) (node (lf 58829979623499) (lf 100063612108854) (lf 58829979623499) (lf 58829979623499)) (node (lf 130857655943338) (lf 7231916385199915925512) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 47830836387863) (lf 102261024309259) (lf 909835988728627270) (lf 47830836387863)) (node (lf 97318457409680) (lf 1035913683048071196) (lf 97318457409680) (lf 97318457409680)) (node (lf 62127843385361) (lf 117655797940288) (lf 62127843385361) (lf 62127843385361)) (node (lf 3260675) (lf 7674566187574735667212) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1204359) (lf 3162431) (lf 828750302432985110) (lf 1204359)) (node (lf 86321998758028) (lf 9060679792) (lf 86321998758028) (lf 86321998758028)) (node (lf 12819325087) (lf 128650377510952) (lf 12819325087) (lf 12819325087)) (node (lf 120410684874907) (lf 981901275053113428) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 1269899) (lf 3408241) (lf 828753601639006240) (lf 1269899)) (node (lf 1351717) (lf 8486421091800106762264) (lf 1351717) (lf 1351717)) (node (lf 56630687883331) (lf 837769594302578742) (lf 56630687883331) (lf 56630687883331)) (node (lf 127558718357668) (lf 8781316786604770230280) (lf 127558718357668) (lf 127558718357668))) (node (node (lf 11879587985) (lf 85770967580700) (lf 7453376409769309945894) (lf 11879587985)) (node (lf 26941055082509) (lf 8412553052910864777244) (lf 26941055082509) (lf 26941055082509)) (node (lf 8634058124478226456714) (lf 8412634134196832010298) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16040911023) (lf 1044939576281907208) (lf 16040911023) (lf 16040911023))) (node (node (lf 7896026202252887867526) (lf 125353654517824) (lf 8191246189211708604484) (lf 7896026202252887867526)) (node (lf 12013838485) (lf 94564442800168) (lf 12013838485) (lf 12013838485)) (node (lf 5704933443) (lf 8053981248) (lf 5704933443) (lf 5704933443)) (node (lf 3195149) (lf 936849886958714892) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630618117) (lf 3211591) (lf 882806692101259286) (lf 4630618117)) (node (lf 14966595743) (lf 83567179005976) (lf 14966595743) (lf 14966595743)) (node (lf 6644359235) (lf 8412553061706957799468) (lf 6644359235) (lf 6644359235)) (node (lf 12839366270349736509468) (lf 1035947767908532314) (lf 12839366270349736509468) (lf 12839366270349736509468))) (node (node (lf 6346382602072256233604) (lf 3539321) (lf 127555698163744) (lf 6346382602072256233604)) (node (lf 56627600613411) (lf 83570400690200) (lf 56627600613411) (lf 56627600613411)) (node (lf 8486466157489772093574) (lf 8412616117599299239990) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 131407143526599) (lf 6051252706886319079432) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10403111059) (lf 9060679720) (lf 7674737340853250474026) (lf 10403111059)) (node (lf 3288719399) (lf 7896107269240841109532) (lf 3288719399) (lf 3288719399)) (node (lf 114362968260748) (lf 102262098362426) (lf 114362968260748) (lf 114362968260748)) (node (lf 2023543) (lf 5534689831825006821388) (lf 2023543) (lf 2023543))) (node (node (lf 10805780631) (lf 109957605818379) (lf 10805780631) (lf 10805780631)) (node (lf 101717107957927) (lf 1026922976333217832) (lf 101717107957927) (lf 101717107957927)) (node (lf 5704933445) (lf 8412679177889687191624) (lf 5704933445) (lf 5704933445)) (node (lf 3162391) (lf 7674521155976508391444) (lf 3162391) (lf 3162391)))) (node (node (node (lf 73735) (lf 3391829) (lf 8191291199919214952470) (lf 73735)) (node (lf 53330676293661) (lf 819738699360550936) (lf 53330676293661) (lf 53330676293661)) (node (lf 55531042054213) (lf 8486403088396713525292) (lf 55531042054213) (lf 55531042054213)) (node (lf 1004422578034032798) (lf 128650377511008) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 1187975) (lf 83571943735320) (lf 1044926384021225508) (lf 1187975)) (node (lf 1035927981061849222) (lf 85768349745180) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912455614601) (lf 954863184614424630) (lf 114912455614601) (lf 114912455614601)) (node (lf 128108541542600) (lf 6272640657369000624136) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10537312403) (lf 100064618348598) (lf 8191246178216592326704) (lf 10537312403)) (node (lf 12819226791) (lf 8412670146501176623132) (lf 12819226791) (lf 12819226791)) (node (lf 14966989007) (lf 954875276826345536) (lf 14966989007) (lf 14966989007)) (node (lf 3080313) (lf 7231799293808627335180) (lf 3080313) (lf 3080313))) (node (node (lf 85231410240267290920763402) (lf 1026937272333533268) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9076653869361651826838) (lf 1026930672914726952) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14967038163) (lf 954875277631717452) (lf 14967038163) (lf 14967038163)) (node (lf 3277089) (lf 1044923084412551188) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 155659) (lf 3391789) (lf 7674737328758622568468) (lf 155659)) (node (lf 15944730714125) (lf 128652189450336) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356244535) (lf 1026940568519524392) (lf 35738356244535) (lf 35738356244535)) (node (lf 14363033800) (lf 1026932872743518284) (lf 14363033800) (lf 14363033800))) (node (node (lf 110511187435657) (lf 3457383) (lf 7305793443383040573466) (lf 110511187435657)) (node (lf 3422871587) (lf 83569326686232) (lf 3422871587) (lf 3422871587)) (node (lf 8412670172896167502018) (lf 1035922479141093420) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876069) (lf 5682263782215928414216) (lf 1876069) (lf 1876069))) (node (node (lf 3288473609) (lf 837755301926486044) (lf 1044931881713664038) (lf 3288473609)) (node (lf 129205167038635) (lf 8043600157037493141532) (lf 129205167038635) (lf 129205167038635)) (node (lf 99740291233317385855918090) (lf 102262634971194) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 62129856929895) (lf 8781442887394336833544) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 84022336846697872777953286) (lf 102263642062906) (lf 936859785516154954) (lf 84022336846697872777953286)) (node (lf 3959873587) (lf 8486529180390187106332) (lf 3959873587) (lf 3959873587)) (node (lf 101553901350691461298454544) (lf 119854821228608) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3449251) (lf 7305658327697637818380) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1335435) (lf 3350935) (lf 7674566193072293806102) (lf 1335435)) (node (lf 2214846487) (lf 6862891440528599253016) (lf 2214846487) (lf 2214846487)) (node (lf 35738356162593) (lf 7379517379178834346028) (lf 35738356162593) (lf 35738356162593)) (node (lf 120410617757850) (lf 116555749523540) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 42334217805837) (lf 3359091) (lf 1044926383752790048) (lf 42334217805837)) (node (lf 88255274378863047984037892) (lf 8412670144302153367576) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217821735768226848774) (lf 981884780365217846) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 65427854647335) (lf 6493929528659879837704) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1204243) (lf 100059182333963) (lf 7674755353052736733222) (lf 1204243)) (node (lf 1351106279510409228) (lf 900805692213428252) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 44535388921925) (lf 954865382027067450) (lf 44535388921925) (lf 44535388921925)) (node (lf 202317723713584) (lf 7453376393276635529224) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 18143619768341) (lf 128652189450304) (lf 1071984267817238596) (lf 18143619768341)) (node (lf 11946721428) (lf 100059853537320) (lf 11946721428) (lf 11946721428)) (node (lf 102157552558725185994768402) (lf 8412634141893413404744) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 3326221) (lf 1044939576550342668) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9463472261) (lf 3342663) (lf 127555698081814) (lf 9463472261)) (node (lf 12819095703) (lf 1026904284635398168) (lf 12819095703) (lf 12819095703)) (node (lf 14161584323) (lf 900814488306450476) (lf 14161584323) (lf 14161584323)) (node (lf 53332690001951) (lf 1026940569324912730) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 139275) (lf 3383707) (lf 7674728328156437577760) (lf 139275)) (node (lf 30239724199971) (lf 1035911485232824344) (lf 30239724199971) (lf 30239724199971)) (node (lf 40136939708425) (lf 7822338321638029361206) (lf 40136939708425) (lf 40136939708425)) (node (lf 135805726941351) (lf 7010483398720960593928) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 14161240211) (lf 94567328645164) (lf 882806693846089776) (lf 14161240211)) (node (lf 4228243499) (lf 8633977032190565351452) (lf 4228243499) (lf 4228243499)) (node (lf 5436465227) (lf 1026922977675739194) (lf 5436465227) (lf 5436465227)) (node (lf 7986798679) (lf 6124985642184786214924) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805780629) (lf 109960223391816) (lf 10805780629) (lf 10805780629)) (node (lf 101717107859607) (lf 102262634922024) (lf 101717107859607) (lf 101717107859607)) (node (lf 117112149942421) (lf 981894677983346760) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293463) (lf 828747003763834900) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1122439) (lf 3178845) (lf 828750302701420570) (lf 1122439)) (node (lf 87046200935750735069642768) (lf 819738701508034584) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 112713432342723) (lf 918828888426643500) (lf 112713432342723) (lf 112713432342723)) (node (lf 1859683) (lf 1053967665184194660) (lf 1859683) (lf 1859683))) (node (node (lf 1302667) (lf 837753102634795032) (lf 7305703376888051138596) (lf 1302667)) (node (lf 22542605918217) (lf 85769423487004) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027399365) (lf 8634040096878999814198) (lf 14027399365) (lf 14027399365)) (node (lf 1925227) (lf 7231871349203642138632) (lf 1925227) (lf 1925227))) (node (node (lf 117108525703317) (lf 981884783653765174) (lf 1044949474571059248) (lf 117108525703317)) (node (lf 1450033) (lf 954848890963263516) (lf 1450033) (lf 1450033)) (node (lf 16040714443) (lf 1035940071326974016) (lf 16040714443) (lf 16040714443)) (node (lf 1958111) (lf 1044917586317459468) (lf 1958111) (lf 1958111))) (node (node (lf 102815008792731) (lf 116557293224020) (lf 102815008792731) (lf 102815008792731)) (node (lf 1531963) (lf 954875276826345512) (lf 1531963) (lf 1531963)) (node (lf 16577716439) (lf 954875278705459276) (lf 16577716439) (lf 16577716439)) (node (lf 3260709) (lf 7674593213570546450452) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 548883) (lf 3244337) (lf 7674755343157132083220) (lf 548883)) (node (lf 2214830093) (lf 1035953265466703883) (lf 2214830093) (lf 2214830093)) (node (lf 35738356211743) (lf 126450683084840) (lf 35738356211743) (lf 35738356211743)) (node (lf 14228717720) (lf 1053954470507790412) (lf 14228717720) (lf 14228717720))) (node (node (lf 900803497552822404) (lf 3441003) (lf 6125057710773940551712) (lf 900803497552822404)) (node (lf 12013838499) (lf 83570937298968) (lf 12013838499) (lf 12013838499)) (node (lf 8412670172895966150788) (lf 8634103141776224976940) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 195719848296484) (lf 828743704423596040) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 5436219409) (lf 954848891969896476) (lf 936849888703545382) (lf 5436219409)) (node (lf 8633859947400709554314) (lf 819740901605031964) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 120410282221763) (lf 8412616119798322495546) (lf 120410282221763) (lf 120410282221763)) (node (lf 110620845065368920025317422) (lf 909828288926007304) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 100615582834835) (lf 117656804573248) (lf 1071971072872398928) (lf 100615582834835)) (node (lf 1466515) (lf 1035913683719208988) (lf 1466515) (lf 1466515)) (node (lf 941365585509941392) (lf 7516979264) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3383707) (lf 7453250294686092181516) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597603) (lf 3473729) (lf 7674584207470803320854) (lf 1597603)) (node (lf 4228112411) (lf 8412417942723020161048) (lf 4228112411) (lf 4228112411)) (node (lf 1441187619047604256) (lf 8486322023603420708908) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 745549) (lf 1035944470044786772) (lf 745549) (lf 745549))) (node (node (lf 112709673787525) (lf 3506547) (lf 7305703374689027883040) (lf 112709673787525)) (node (lf 15369281699) (lf 963853889584152600) (lf 15369281699) (lf 15369281699)) (node (lf 118211393167559) (lf 1053942375476887606) (lf 118211393167559) (lf 118211393167559)) (node (lf 128108608643271) (lf 7674521149379438624776) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1812127763) (lf 109955994943499) (lf 7305703380186586021930) (lf 1812127763)) (node (lf 97318390243469) (lf 85768349941788) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436448837) (lf 954865383100809274) (lf 5436448837) (lf 5436448837)) (node (lf 1666396739890462770) (lf 8781541966586139164680) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1261025489527685140) (lf 918844284206678088) (lf 1071984267951456326) (lf 1261025489527685140)) (node (lf 30239992635415) (lf 1035927976698888232) (lf 30239992635415) (lf 30239992635415)) (node (lf 14295916691) (lf 8043735289215570313288) (lf 14295916691) (lf 14295916691)) (node (lf 3260687) (lf 7674737324360576057356) (lf 3260687) (lf 3260687)))) (node (node (node (lf 10000375941) (lf 3195211) (lf 7453367393773962166294) (lf 10000375941)) (node (lf 1318945) (lf 6715389545532692463640) (lf 1318945) (lf 1318945)) (node (lf 15235342531) (lf 94564442964012) (lf 15235342531) (lf 15235342531)) (node (lf 12913148743045081579550) (lf 1053962167626055770) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 253963) (lf 109960223064075) (lf 1044943975939096608) (lf 253963)) (node (lf 88859811084653856798556166) (lf 774704900767809564) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1477220814650114056) (lf 8412634131997808754742) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 9076870068535266394278) (lf 7674566185375712411656) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 83418980732527781374738436) (lf 954857688062918700) (lf 127555698294832) (lf 83418980732527781374738436)) (node (lf 7449600047) (lf 918820092333621276) (lf 7449600047) (lf 7449600047)) (node (lf 5302214727) (lf 102262635364410) (lf 5302214727) (lf 5302214727)) (node (lf 2023639) (lf 7010429357724455305228) (lf 2023639) (lf 2023639))) (node (node (lf 101715631349897) (lf 112159246516300) (lf 101715631349897) (lf 101715631349897)) (node (lf 100617327796375) (lf 6442975272) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232641470535) (lf 109959216627784) (lf 52232641470535) (lf 52232641470535)) (node (lf 3195163) (lf 6125039689778361270292) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1122313) (lf 3342687) (lf 7674566195271317061658) (lf 1122313)) (node (lf 88521357631641) (lf 819738702581776408) (lf 88521357631641) (lf 88521357631641)) (node (lf 125907840311491) (lf 954857685445673004) (lf 125907840311491) (lf 125907840311491)) (node (lf 6913024067) (lf 5534653800828964536328) (lf 6913024067) (lf 6913024067))) (node (node (lf 1433735) (lf 954846692946640920) (lf 936849888569327652) (lf 1433735)) (node (lf 1333091880732491784) (lf 7379472334386467536924) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 13490495625) (lf 1026920777310273590) (lf 13490495625) (lf 13490495625)) (node (lf 1630363545429098538) (lf 8191102041038283653128) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 10537312389) (lf 100064618807350) (lf 891817192172601406) (lf 10537312389)) (node (lf 35737416572945) (lf 963856090218020892) (lf 35737416572945) (lf 35737416572945)) (node (lf 1712209) (lf 981901273039798336) (lf 1712209) (lf 1712209)) (node (lf 16577847487) (lf 7010456379322219577356) (lf 16577847487) (lf 16577847487))) (node (node (lf 120409073885339) (lf 117656804851798) (lf 120409073885339) (lf 120409073885339)) (node (lf 1414164371814629402) (lf 1053954470104891432) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 16577650839) (lf 8412697194487219961932) (lf 16577650839) (lf 16577650839)) (node (lf 3227943) (lf 7305703368091958116372) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1138821) (lf 3522871) (lf 7305604289999667413014) (lf 1138821)) (node (lf 88521223348365) (lf 126452897808486) (lf 88521223348365) (lf 88521223348365)) (node (lf 11732412989545260630046) (lf 1053967664244621352) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 52232909840411) (lf 8412697198885266473044) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 221195) (lf 3260783) (lf 7305649331493499338784) (lf 221195)) (node (lf 15235080355) (lf 8412616101106624823320) (lf 15235080355) (lf 15235080355)) (node (lf 56629748359235) (lf 94566053969964) (lf 56629748359235) (lf 56629748359235)) (node (lf 128108474179749) (lf 7453151213295266594824) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 14026940557) (lf 85770967449628) (lf 1044939578295173158) (lf 14026940557)) (node (lf 1417261) (lf 7527109337371195686940) (lf 1417261) (lf 1417261)) (node (lf 129207314800843) (lf 900822188109135930) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943847) (lf 1071957875511640072) (lf 16040943847) (lf 16040943847))) (node (node (lf 118209782145171) (lf 9060483136) (lf 1044943977952362558) (lf 118209782145171)) (node (lf 12550824099) (lf 819749693805658152) (lf 12550824099) (lf 12550824099)) (node (lf 114912656949392) (lf 125352379449408) (lf 114912656949392) (lf 114912656949392)) (node (lf 3260681) (lf 7674638245168773726220) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1409359877) (lf 3178821) (lf 828759098526138390) (lf 1409359877)) (node (lf 6375858207) (lf 702645112806801432) (lf 6375858207) (lf 6375858207)) (node (lf 5033730115) (lf 837764092986343468) (lf 5033730115) (lf 5033730115)) (node (lf 794653) (lf 981902372954128470) (lf 794653) (lf 794653))) (node (node (lf 95118293049477) (lf 3424633) (lf 882806692772347936) (lf 95118293049477)) (node (lf 15369281669) (lf 981868289704280088) (lf 15369281669) (lf 15369281669)) (node (lf 127008023109831) (lf 7822320307239519846454) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407277777063) (lf 6125012661583527231496) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10134659219) (lf 9060483112) (lf 936849888971980842) (lf 10134659219)) (node (lf 95119165653132) (lf 85769423683612) (lf 95119165653132) (lf 95119165653132)) (node (lf 112713566560397) (lf 981886981401952314) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859795) (lf 1044949471886704648) (lf 1859795) (lf 1859795))) (node (node (lf 101715094462613) (lf 981894678989979720) (lf 101715094462613) (lf 101715094462613)) (node (lf 11437512784544503578662) (lf 102258876825640) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14698569923) (lf 8634031099575349706824) (lf 14698569923) (lf 14698569923)) (node (lf 3195157) (lf 8781587004781436207116) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13221666949) (lf 3178833) (lf 7674737329858134196246) (lf 13221666949)) (node (lf 18143888220177) (lf 8412490000317058220056) (lf 18143888220177) (lf 18143888220177)) (node (lf 1613893) (lf 94566053576748) (lf 1613893) (lf 1613893)) (node (lf 14967070927) (lf 125351842578528) (lf 14967070927) (lf 14967070927))) (node (node (lf 647199) (lf 9060483083) (lf 6494001601647080685604) (lf 647199)) (node (lf 127005875298467) (lf 900805692213231644) (lf 127005875298467) (lf 127005875298467)) (node (lf 128106595147973) (lf 954863183003811894) (lf 128106595147973) (lf 128106595147973)) (node (lf 9076870067985174806694) (lf 828752500516749320) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10182981046451145187332) (lf 94567060602924) (lf 7674728336952530599984) (lf 10182981046451145187332)) (node (lf 16040468655) (lf 918820093407363100) (lf 16040468655) (lf 16040468655)) (node (lf 7449731143) (lf 109957605818432) (lf 7449731143) (lf 7449731143)) (node (lf 16577650871) (lf 7674512144379207122956) (lf 16577650871) (lf 16577650871))) (node (node (lf 6789122479188201341064) (lf 112159246647372) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 7010591510958326464662) (lf 8053588008) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65427317907479) (lf 1035937872975020104) (lf 65427317907479) (lf 65427317907479)) (node (lf 3326235) (lf 7231844334202947633172) (lf 3326235) (lf 3326235)))) (node (node (node (lf 22541666230281) (lf 3375461) (lf 1044928582373425178) (lf 22541666230281)) (node (lf 88521290514584) (lf 837753100017549336) (lf 88521290514584) (lf 88521290514584)) (node (lf 112713432342661) (lf 954857686519414828) (lf 112713432342661) (lf 112713432342661)) (node (lf 15369789635) (lf 6493884492663606050824) (lf 15369789635) (lf 15369789635))) (node (node (lf 1695919) (lf 83572212629528) (lf 7674728330355460833316) (lf 1695919)) (node (lf 90067113590792198824411146) (lf 774704904257503260) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 128107132035209) (lf 100063611977782) (lf 128107132035209) (lf 128107132035209)) (node (lf 131407411765419) (lf 7305676339897124077576) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 7822122132367603810436) (lf 900822189384204346) (lf 891820490707484740) (lf 7822122132367603810436)) (node (lf 91882494582086001678942224) (lf 8634058096983858167836) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 62127843418185) (lf 1053958868151468096) (lf 62127843418185) (lf 62127843418185)) (node (lf 3162371) (lf 828750301761896460) (lf 3162371) (lf 3162371))) (node (node (lf 8043492070650799079562) (lf 119856096542810) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015911276699) (lf 116554675683368) (lf 105015911276699) (lf 105015911276699)) (node (lf 122609976533143) (lf 981896877006602316) (lf 122609976533143) (lf 122609976533143)) (node (lf 3375401) (lf 936849887495585812) (lf 3375401) (lf 3375401)))))) (node (node (node (node (node (lf 155653) (lf 3260715) (lf 7674728321559367811092) (lf 155653)) (node (lf 18143888236565) (lf 128649974775815) (lf 18143888236565) (lf 18143888236565)) (node (lf 102816283967642) (lf 117654187327528) (lf 102816283967642) (lf 102816283967642)) (node (lf 14430150809) (lf 112158239883340) (lf 14430150809) (lf 14430150809))) (node (node (lf 79791760605864921497911300) (lf 3539301) (lf 891813891624452122) (lf 79791760605864921497911300)) (node (lf 2617548835) (lf 837753101628162072) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289221) (lf 8634058105779951190060) (lf 117111747289221) (lf 117111747289221)) (node (lf 15772442819) (lf 8190984947447971807240) (lf 15772442819) (lf 15772442819))) (node (node (lf 3288473613) (lf 774704907143184412) (lf 828759099599880230) (lf 3288473613)) (node (lf 129204361732267) (lf 7379517370382741323804) (lf 129204361732267) (lf 129204361732267)) (node (lf 58829174300739) (lf 954865381221597242) (lf 58829174300739) (lf 58829174300739)) (node (lf 129207784521898) (lf 7305703361494888349704) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 47832447000599) (lf 102263910301754) (lf 936857586492899398) (lf 47832447000599)) (node (lf 11879694480) (lf 1053928081825988636) (lf 11879694480) (lf 11879694480)) (node (lf 101553310987325458780586000) (lf 119853210615872) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3318163) (lf 7305649320498383061004) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335431) (lf 3244351) (lf 7010483406417541988374) (lf 1335431)) (node (lf 87971467526284) (lf 702645107438092312) (lf 87971467526284) (lf 87971467526284)) (node (lf 12819292335) (lf 128650914381864) (lf 12819292335) (lf 12819292335)) (node (lf 122060489244874) (lf 1026937269984690260) (lf 122060489244874) (lf 122060489244874))) (node (node (lf 1400971) (lf 3441009) (lf 7231871362397781671968) (lf 1400971)) (node (lf 55528357437477) (lf 8633995044390051610648) (lf 55528357437477) (lf 55528357437477)) (node (lf 98530627489893313900199942) (lf 918834384642506806) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892455) (lf 5903633718300100444168) (lf 1892455) (lf 1892455))) (node (node (lf 14027071633) (lf 85769423388683) (lf 7674737338654227218470) (lf 14027071633)) (node (lf 1351106279510458404) (lf 8633913981795782049820) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 8634058123378647646346) (lf 8633995063081749282874) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1076488969238724782) (lf 7674728314962298044424) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 7896026205551489900678) (lf 126452897726528) (lf 1044943978355015748) (lf 7896026205551489900678)) (node (lf 12416491669) (lf 1035922479140667432) (lf 12416491669) (lf 12416491669)) (node (lf 6107619411) (lf 7822338331533634011208) (lf 6107619411) (lf 6107619411)) (node (lf 3244301) (lf 127555697999884) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483200005) (lf 3227975) (lf 891813891356016662) (lf 2483200005)) (node (lf 10671579287) (lf 900803493189976088) (lf 10671579287) (lf 10671579287)) (node (lf 97322144410151951708749891) (lf 8633913990591875072044) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1826911) (lf 1053962166686449754) (lf 1826911) (lf 1826911))) (node (node (lf 7526974222789667537028) (lf 3187075) (lf 7305766425083811184672) (lf 7526974222789667537028)) (node (lf 30239724216359) (lf 83570937561112) (lf 30239724216359) (lf 30239724216359)) (node (lf 8486466157489704943750) (lf 8486403093894271664182) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407143526567) (lf 6125039683181291503624) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 12013723795) (lf 819749693805658123) (lf 1044943976610185258) (lf 12013723795)) (node (lf 4228259887) (lf 8043681221830785957916) (lf 4228259887) (lf 4228259887)) (node (lf 112713499443340) (lf 102262635233338) (lf 112713499443340) (lf 112713499443340)) (node (lf 8121147495) (lf 5682263784414951669772) (lf 8121147495) (lf 8121147495))) (node (node (lf 101715094462601) (lf 1026930675263766600) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107957911) (lf 1035930175722176552) (lf 101717107957911) (lf 101717107957911)) (node (lf 1531270608053633044) (lf 981894676372734024) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3211543) (lf 8191029990041315360788) (lf 3211543) (lf 3211543)))) (node (node (node (lf 188423) (lf 3490133) (lf 1044949472826228758) (lf 188423)) (node (lf 35736342700049) (lf 7379517368183718068248) (lf 35736342700049) (lf 35736342700049)) (node (lf 55531042086981) (lf 900814491527741484) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332689952801) (lf 128650914381920) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1302673) (lf 819738698689216519) (lf 1044928583044513828) (lf 1302673)) (node (lf 1035927981531652230) (lf 1026906483658653724) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15638012103) (lf 8043744286519220420662) (lf 15638012103) (lf 15638012103)) (node (lf 128108541542600) (lf 6494001586253917896712) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 117108525670547) (lf 100064886784054) (lf 1044943977012838448) (lf 117108525670547)) (node (lf 16040452263) (lf 8486457122796149047324) (lf 16040452263) (lf 16040452263)) (node (lf 16040730831) (lf 981896874993221696) (lf 16040730831) (lf 16040730831)) (node (lf 2023663) (lf 7305586270103599759372) (lf 2023663) (lf 2023663))) (node (node (lf 85232590831888008332066826) (lf 1035944471588290644) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076653868811560468630) (lf 1035937872303685672) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14430134471) (lf 8412670172889455689804) (lf 14430134471) (lf 14430134471)) (node (lf 3178789) (lf 7305649324896429572116) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 286731) (lf 3440941) (lf 8191246162823429537812) (lf 286731)) (node (lf 1946378261) (lf 9060614240) (lf 1946378261) (lf 1946378261)) (node (lf 35738356244527) (lf 1053962166686400552) (lf 35738356244527) (lf 35738356244527)) (node (lf 14363033752) (lf 1026932873280389196) (lf 14363033752) (lf 14363033752))) (node (node (lf 684626317392527492) (lf 3539303) (lf 7453376403172240179226) (lf 684626317392527492)) (node (lf 6644097059) (lf 1026904284635594776) (lf 6644097059) (lf 6644097059)) (node (lf 7822338331541218279556) (lf 1053936877919010860) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 195719848542276) (lf 5903624711100845686792) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 5435957257) (lf 85770967187484) (lf 8781442903887011250214) (lf 5435957257)) (node (lf 129205167055019) (lf 819740900531290140) (lf 129205167055019) (lf 129205167055019)) (node (lf 99740291233317385788735498) (lf 7527172404258653405242) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856929871) (lf 855785093397463048) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 84023517438318590189256710) (lf 109960223064128) (lf 127556906319946) (lf 84023517438318590189256710)) (node (lf 1499315) (lf 8634103132980131954716) (lf 1499315) (lf 1499315)) (node (lf 114912858317001) (lf 125351037239360) (lf 114912858317001) (lf 114912858317001)) (node (lf 3482023) (lf 7674593209172499939340) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597579) (lf 3375425) (lf 8191075027137100775446) (lf 1597579)) (node (lf 4228128799) (lf 702645109048705048) (lf 4228128799) (lf 4228128799)) (node (lf 175926223028272) (lf 7822239236948668891180) (lf 175926223028272) (lf 175926223028272)) (node (lf 999919527894007962) (lf 116556286394452) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 80999653353768227677749252) (lf 3391859) (lf 7305676353091263610912) (lf 80999653353768227677749252)) (node (lf 10773348921001831055364) (lf 8634031073187070640152) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 98531217821735768159698950) (lf 100062001102902) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13208400242012121219110) (lf 828744803935240200) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1543675923) (lf 102263909990440) (lf 1044946175365038118) (lf 1543675923)) (node (lf 97318390292645) (lf 918820090991345692) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436448843) (lf 8412670162993851039802) (lf 5436448843) (lf 5436448843)) (node (lf 202317723467824) (lf 7674737322161552801800) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 13745439023113) (lf 9060614208) (lf 1044946177512521798) (lf 13745439023113)) (node (lf 12349374612) (lf 954863182198259752) (lf 12349374612) (lf 12349374612)) (node (lf 14430150867) (lf 918844282663174216) (lf 14430150867) (lf 14430150867)) (node (lf 3162383) (lf 7305793435686459179020) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10000343173) (lf 3457353) (lf 7674701301061115166742) (lf 10000343173)) (node (lf 14966579351) (lf 1053925882802274328) (lf 14966579351) (lf 14966579351)) (node (lf 15235326147) (lf 918828887084367916) (lf 15235326147) (lf 15235326147)) (node (lf 105784551419033653416149022) (lf 1026940569861783642) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 253969) (lf 83571943604235) (lf 1044942876427452448) (lf 253969)) (node (lf 56628540137507) (lf 1053925883205468184) (lf 56628540137507) (lf 56628540137507)) (node (lf 44535120453641) (lf 7896125297933001785398) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407143297191) (lf 7231844327605877866504) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7748434236364146507923) (lf 900814492534374444) (lf 891813893100847152) (lf 7748434236364146507923)) (node (lf 7449468971) (lf 900805695434719260) (lf 7449468971) (lf 7449468971)) (node (lf 5436465223) (lf 1035930176930496570) (lf 5436465223) (lf 5436465223)) (node (lf 7986798647) (lf 6272559594774731063308) (lf 7986798647) (lf 7986798647))) (node (node (lf 101715094446217) (lf 109960223457352) (lf 101715094446217) (lf 101715094446217)) (node (lf 135802102669479) (lf 112155286831144) (lf 135802102669479) (lf 135802102669479)) (node (lf 14295802005) (lf 1026930672914923592) (lf 14295802005) (lf 14295802005)) (node (lf 3326231) (lf 7010456383720266088468) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1237127) (lf 3162463) (lf 7010483408616565243930) (lf 1237127)) (node (lf 87046201075363972919820304) (lf 8412535036313332006936) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 117111478853827) (lf 8412634126500250615852) (lf 117111478853827) (lf 117111478853827)) (node (lf 6913040483) (lf 125352379547748) (lf 6913040483) (lf 6913040483))) (node (node (lf 1433739) (lf 83571943931928) (lf 7674638258362913259556) (lf 1433739)) (node (lf 26940786663433) (lf 85769960357916) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107132035269) (lf 981884780768084022) (lf 128107132035269) (lf 128107132035269)) (node (lf 61030076604459) (lf 7305658325498614562824) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10268876933) (lf 100064618610742) (lf 1044957171152568368) (lf 10268876933)) (node (lf 35737416605737) (lf 963856088607408156) (lf 35737416605737) (lf 35737416605737)) (node (lf 14966972615) (lf 1053954470104891456) (lf 14966972615) (lf 14966972615)) (node (lf 1958079) (lf 6125012663782550487052) (lf 1958079) (lf 1958079))) (node (node (lf 120407194837147) (lf 117656804655190) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638576115755) (lf 981896874993221672) (lf 34638576115755) (lf 34638576115755)) (node (lf 14967038103) (lf 954875279242330188) (lf 14967038103) (lf 14967038103)) (node (lf 3309861) (lf 1044926382947483668) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 548899) (lf 3309873) (lf 1044949472692011028) (lf 548899)) (node (lf 88521223397525) (lf 125353386180708) (lf 88521223397525) (lf 88521223397525)) (node (lf 34638576148527) (lf 128649974775848) (lf 34638576148527) (lf 34638576148527)) (node (lf 1794139) (lf 112158240014412) (lf 1794139) (lf 1794139))) (node (node (lf 900803498022609030) (lf 3457387) (lf 6493992592248802672672) (lf 900803498022609030)) (node (lf 15235063971) (lf 7527172385566955733016) (lf 15235063971) (lf 15235063971)) (node (lf 8412670172896167501956) (lf 1026915281094344748) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 128108474425541) (lf 7010429355525432049672) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 9731940489) (lf 954848892238331932) (lf 999900283486847014) (lf 9731940489)) (node (lf 8633913991695816810634) (lf 819740902141902876) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 129206375243971) (lf 8486403096093294919738) (lf 129206375243971) (lf 129206375243971)) (node (lf 13503521126143666798638) (lf 936849886690279432) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 118207768879251) (lf 119855827861568) (lf 127558248497246) (lf 118207768879251)) (node (lf 12550856883) (lf 1053928082228723740) (lf 12550856883) (lf 12550856883)) (node (lf 941365585509941392) (lf 8053850176) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3178761) (lf 1044928581433901068) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7158066364012550996100) (lf 3522881) (lf 828753600967917590) (lf 7158066364012550996100)) (node (lf 6375596059) (lf 8486204919017992585240) (lf 6375596059) (lf 6375596059)) (node (lf 175926222913568) (lf 8633895976193365557292) (lf 175926222913568) (lf 175926222913568)) (node (lf 745501) (lf 1053958868554301524) (lf 745501) (lf 745501))) (node (node (lf 95118293082253) (lf 3252619) (lf 7674638256163890004000) (lf 95118293082253)) (node (lf 11611185285) (lf 981868288093667352) (lf 11611185285) (lf 11611185285)) (node (lf 127007486189767) (lf 100063074844726) (lf 127007486189767) (lf 127007486189767)) (node (lf 128108608643239) (lf 8191029983444245594120) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 3422740499) (lf 112159246352424) (lf 1044931881982099498) (lf 3422740499)) (node (lf 792728653582860428) (lf 1026906483658850332) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 44535388872717) (lf 954865383637680186) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023651) (lf 7674755336560062316552) (lf 2023651) (lf 2023651))) (node (node (lf 1261025489527685128) (lf 918844284475113544) (lf 1071984268219891786) (lf 1261025489527685128)) (node (lf 34638307581975) (lf 1053942375476805672) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698602707) (lf 954873078608461896) (lf 14698602707) (lf 14698602707)) (node (lf 3293455) (lf 8191246158425383026700) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11074117765) (lf 3244363) (lf 7674728322658879438870) (lf 11074117765)) (node (lf 18144022470681) (lf 774702703086764056) (lf 18144022470681) (lf 18144022470681)) (node (lf 14161633475) (lf 1026915279751872556) (lf 14161633475) (lf 14161633475)) (node (lf 122610245099727) (lf 119854821408858) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 385035) (lf 112159246352395) (lf 7674755349754201849888) (lf 385035)) (node (lf 88859811120685952419553286) (lf 819740897712603164) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1477224663142137864) (lf 8633995060882726027318) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 8781695141208057757862) (lf 8191075019440519381000) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 10182981046451145187346) (lf 94567060471852) (lf 7305766433879904206896) (lf 10182981046451145187346)) (node (lf 11879702699) (lf 8412634117704157593628) (lf 11879702699) (lf 11879702699)) (node (lf 6375989323) (lf 918844280247222336) (lf 6375989323) (lf 6375989323)) (node (lf 2023607) (lf 7231790286609372577804) (lf 2023607) (lf 2023607))) (node (node (lf 10805780617) (lf 112159514951756) (lf 10805780617) (lf 10805780617)) (node (lf 105015642742935) (lf 125351036977192) (lf 105015642742935) (lf 105015642742935)) (node (lf 47834326425623) (lf 8486529204579442917448) (lf 47834326425623) (lf 47834326425623)) (node (lf 3244315) (lf 6493974571253223391252) (lf 3244315) (lf 3244315)))) (node (node (node (lf 22541666164741) (lf 3440993) (lf 1044923084815204378) (lf 22541666164741)) (node (lf 88521223381137) (lf 819738703118647320) (lf 88521223381137) (lf 88521223381137)) (node (lf 125908377182403) (lf 8412670155297269645356) (lf 125908377182403) (lf 125908377182403)) (node (lf 7181459523) (lf 5682227753418909384712) (lf 7181459523) (lf 7181459523))) (node (node (lf 1695879) (lf 963853892201398296) (lf 127555698196516) (lf 1695879)) (node (lf 1400875) (lf 7527046286976412385308) (lf 1400875) (lf 1400875)) (node (lf 128106595131529) (lf 1035927976699232310) (lf 128106595131529) (lf 128106595131529)) (node (lf 1630361895557480490) (lf 1044926382142177288) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 117108525670533) (lf 100064887242806) (lf 936853188446388286) (lf 117108525670533)) (node (lf 62126769446953) (lf 981870487116922908) (lf 62126769446953) (lf 62126769446953)) (node (lf 53331750412361) (lf 116554675683392) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577716415) (lf 7231817308207136849932) (lf 16577716415) (lf 16577716415))) (node (node (lf 120409073901723) (lf 119855827910746) (lf 120409073901723) (lf 120409073901723)) (node (lf 1414164371814563866) (lf 112157702848552) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 122609976631495) (lf 8486484170782192386124) (lf 122609976631495) (lf 122609976631495)) (node (lf 3260711) (lf 7674638249566820237332) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 1044919786011836438) (lf 1204357)) (node (lf 720662262378037388) (lf 126452897874022) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 105015911309471) (lf 125352379449384) (lf 105015911309471) (lf 105015911309471)) (node (lf 122610245066955) (lf 8486484175180238897236) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 352267) (lf 3285391) (lf 7674584212968361459744) (lf 352267)) (node (lf 12013887651) (lf 8486403077401597247512) (lf 12013887651) (lf 12013887651)) (node (lf 47834058006599) (lf 7822257256844736544822) (lf 47834058006599) (lf 47834058006599)) (node (lf 127558718603460) (lf 7674512142180183867400) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 10805715081) (lf 85768349646859) (lf 7305793449980110340134) (lf 10805715081)) (node (lf 26941055131685) (lf 7822257242551085383708) (lf 26941055131685) (lf 26941055131685)) (node (lf 129207314768067) (lf 7822338323837052616762) (lf 129207314768067) (lf 129207314768067)) (node (lf 16040943823) (lf 7231979435594699227144) (lf 16040943823) (lf 16040943823))) (node (node (lf 118209782210711) (lf 6442975243) (lf 1044949475510583358) (lf 118209782210711)) (node (lf 12550824083) (lf 837764092583575592) (lf 12550824083) (lf 12550824083)) (node (lf 1728595) (lf 126451354222656) (lf 1728595) (lf 1728595)) (node (lf 3293449) (lf 1044931879968833548) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483101701) (lf 3195205) (lf 7305703369191469744150) (lf 2483101701)) (node (lf 10805829787) (lf 774702701744554008) (lf 10805829787) (lf 10805829787)) (node (lf 5570601027) (lf 7527109346167288709164) (lf 5570601027) (lf 5570601027)) (node (lf 696397) (lf 1026938370838528086) (lf 696397) (lf 696397))) (node (node (lf 112710479093893) (lf 3449251) (lf 891813892027105312) (lf 112710479093893)) (node (lf 1026915284114751620) (lf 1026904284635856920) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7896134315035445444742) (lf 7896107283534492270646) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 135805324288199) (lf 7231817306008113594376) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 10403094675) (lf 126452897726504) (lf 127555698245674) (lf 10403094675)) (node (lf 96768634421388) (lf 85769960554524) (lf 96768634421388) (lf 96768634421388)) (node (lf 114912724033677) (lf 1026922976333529146) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859763) (lf 8781587002582412951560) (lf 1859763) (lf 1859763))) (node (node (lf 10268893333) (lf 981894679258415176) (lf 10268893333) (lf 10268893333)) (node (lf 11437512784544503578646) (lf 900822184887795752) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14698569875) (lf 954873079682203720) (lf 14698569875) (lf 14698569875)) (node (lf 3227925) (lf 6493929535256949604372) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13221798021) (lf 3244369) (lf 8191246163922941165590) (lf 13221798021)) (node (lf 35736342732825) (lf 8633850929201975492632) (lf 35736342732825) (lf 35736342732825)) (node (lf 42336097181763) (lf 7822320301741961707564) (lf 42336097181763) (lf 42336097181763)) (node (lf 14967070879) (lf 125352379449440) (lf 14967070879) (lf 14967070879))) (node (node (lf 647215) (lf 126452897726475) (lf 828753601907441700) (lf 647215)) (node (lf 127005875364007) (lf 918820090991149084) (lf 127005875364007) (lf 127005875364007)) (node (lf 110514274869385) (lf 8412670160794827784246) (lf 110514274869385) (lf 110514274869385)) (node (lf 128108608659657) (lf 7305649318299359805448) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 86321931657363) (lf 94567329038380) (lf 1044942877501194288) (lf 86321931657363)) (node (lf 11745452199) (lf 918820093944234012) (lf 11745452199) (lf 11745452199)) (node (lf 7449862223) (lf 1026930672914726976) (lf 7449862223) (lf 7449862223)) (node (lf 25233924214) (lf 8191020978444014092300) (lf 25233924214) (lf 25233924214))) (node (node (lf 1269787) (lf 963886877550231636) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925158) (lf 954873077803057192) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426780905495) (lf 1035937873511891016) (lf 65426780905495) (lf 65426780905495)) (node (lf 3178785) (lf 7305631310497920057364) (lf 3178785) (lf 3178785)))) (node (node (node (lf 40134926016521) (lf 3391845) (lf 828759098794573850) (lf 40134926016521)) (node (lf 88521290514576) (lf 8412553050711841521688) (lf 88521290514576) (lf 88521290514576)) (node (lf 125908377215173) (lf 954857687056285740) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369789603) (lf 828739306377019400) (lf 15369789603) (lf 15369789603))) (node (node (lf 7600842271574581133446) (lf 1053925885017407512) (lf 7453376408669798318116) (lf 7600842271574581133446)) (node (lf 90068884478223274941366282) (lf 8412490002516081475612) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15638012041) (lf 8634103147273783115830) (lf 15638012041) (lf 15638012041)) (node (lf 129207851638955) (lf 7674611221371986198536) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1237015) (lf 954865384644313146) (lf 936856486981271620) (lf 1237015)) (node (lf 91882494649641645491159056) (lf 981870488190664732) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 62128917192781) (lf 116555749425216) (lf 62128917192781) (lf 62128917192781)) (node (lf 3187075) (lf 7010483400919983849484) (lf 3187075) (lf 3187075))) (node (node (lf 8043618172539944263818) (lf 125353386082400) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105015911211163) (lf 1026937269984591912) (lf 105015911211163) (lf 105015911211163)) (node (lf 135804653068439) (lf 1026932871938179148) (lf 135804653068439) (lf 135804653068439)) (node (lf 3457321) (lf 127555698065428) (lf 3457321) (lf 3457321)))))) (node (node (node (node (node (lf 286725) (lf 3309867) (lf 1044942875622146068) (lf 286725)) (node (lf 18143888236557) (lf 128651921014880) (lf 18143888236557) (lf 18143888236557)) (node (lf 855786745484361882) (lf 117655797940264) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14430052505) (lf 8486529206778466173004) (lf 14430052505) (lf 14430052505))) (node (node (lf 79791760605869320014209030) (lf 3408231) (lf 936849887898239002) (lf 79791760605869320014209030)) (node (lf 2885984291) (lf 918817891968090136) (lf 2885984291) (lf 2885984291)) (node (lf 125907840311429) (lf 981879284820557868) (lf 125907840311429) (lf 125907840311429)) (node (lf 15772442787) (lf 1044912088490803208) (lf 15772442787) (lf 15772442787))) (node (node (lf 5435957261) (lf 819740903148535836) (lf 7305703377987562766374) (lf 5435957261)) (node (lf 102815948431523) (lf 7527091322972686172188) (lf 102815948431523) (lf 102815948431523)) (node (lf 99739700883462732043010058) (lf 102261024358458) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1071985919098699946) (lf 7674638242969750470664) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 47830836371475) (lf 1035930175722176523) (lf 999907981276201030) (lf 47830836371475)) (node (lf 11879678096) (lf 85769423945756) (lf 11879678096) (lf 11879678096)) (node (lf 101553901283135817486237712) (lf 1026940568519524416) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3326211) (lf 7674584201973245181964) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597575) (lf 3277119) (lf 7231844335302459260950) (lf 1597575)) (node (lf 1302559) (lf 6346382606463792283672) (lf 1302559) (lf 1302559)) (node (lf 12819292319) (lf 8053981224) (lf 12819292319) (lf 12819292319)) (node (lf 122060489244826) (lf 1035944469373648980) (lf 122060489244826) (lf 122060489244826))) (node (node (lf 1663115) (lf 3457393) (lf 7305658338692754096160) (lf 1663115)) (node (lf 55528088969221) (lf 918817894920978456) (lf 55528088969221) (lf 55528088969221)) (node (lf 98531217785703672605851654) (lf 954863182198341686) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 56631493189671) (lf 6051207670890045292552) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 14027202705) (lf 85771236081692) (lf 8191246172719034187814) (lf 14027202705)) (node (lf 1351106279510458380) (lf 837755300114546716) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 8634058124478159274122) (lf 918836586081779770) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129856716849) (lf 8191237149027105013768) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7896026205551422750854) (lf 126450682822667) (lf 1044946177378304068) (lf 7896026205551422750854)) (node (lf 12349489316) (lf 1053936877918584872) (lf 12349489316) (lf 12349489316)) (node (lf 5839151171) (lf 8043699260418551283784) (lf 5839151171) (lf 5839151171)) (node (lf 3260685) (lf 7305766414088694906892) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4630683653) (lf 3260743) (lf 936849887629803542) (lf 4630683653)) (node (lf 12819095707) (lf 954846689523728408) (lf 12819095707) (lf 12819095707)) (node (lf 13356277955) (lf 837764096207568940) (lf 13356277955) (lf 13356277955)) (node (lf 53332690034775) (lf 119854284406874) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 7527046280383705464964) (lf 3219847) (lf 1044939577892519968) (lf 7527046280383705464964)) (node (lf 56628003282983) (lf 8486529178191163850776) (lf 56628003282983) (lf 56628003282983)) (node (lf 1646665) (lf 8633977046484216512566) (lf 1646665) (lf 1646665)) (node (lf 127008828350631) (lf 6493974564656153624584) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 14161207443) (lf 819749699509993516) (lf 1071984266072408106) (lf 14161207443)) (node (lf 7449485359) (lf 900805693824106524) (lf 7449485359) (lf 7449485359)) (node (lf 114362968211596) (lf 8634103149472806371386) (lf 114362968211596) (lf 114362968211596)) (node (lf 8121147479) (lf 5903624713299868942348) (lf 8121147479) (lf 8121147479))) (node (node (lf 10268893321) (lf 1035937874518523976) (lf 10268893321) (lf 10268893321)) (node (lf 105015777091751) (lf 1053944574500093992) (lf 105015777091751) (lf 105015777091751)) (node (lf 14295916741) (lf 8412697192288196706376) (lf 14295916741) (lf 14295916741)) (node (lf 3227927) (lf 1044917586854330388) (lf 3227927) (lf 3227927)))) (node (node (node (lf 319495) (lf 3359063) (lf 1071984264730230806) (lf 319495)) (node (lf 53330676293657) (lf 7527091320773662916632) (lf 53330676293657) (lf 53330676293657)) (node (lf 97926681079912863791333380) (lf 7822338316140471222316) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510223393) (lf 8053981280) (lf 6510223393) (lf 6510223393))) (node (node (lf 1433745) (lf 819738704125280280) (lf 828759099465662500) (lf 1433745)) (node (lf 8486322024707295297670) (lf 1035913683047612444) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490512009) (lf 963870382258569270) (lf 13490512009) (lf 13490512009)) (node (lf 15638249672) (lf 828753600028393480) (lf 15638249672) (lf 15638249672))) (node (node (lf 14295408787) (lf 900819990092513334) (lf 8781541988576371720240) (lf 14295408787)) (node (lf 16040583343) (lf 8634031075386093895708) (lf 16040583343) (lf 16040583343)) (node (lf 13893198023) (lf 112156629106752) (lf 13893198023) (lf 13893198023)) (node (lf 2023647) (lf 7453160222693544607756) (lf 2023647) (lf 2023647))) (node (node (lf 85232590957989897410068490) (lf 1035944469373550603) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12416639129) (lf 1053952271081603112) (lf 12416639129) (lf 12416639129)) (node (lf 14430134423) (lf 8486457149184428113996) (lf 14430134423) (lf 14430134423)) (node (lf 3195173) (lf 7674584206371291693076) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 548875) (lf 3522861) (lf 1044943975133790228) (lf 548875)) (node (lf 18143888187405) (lf 7516979211) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356244511) (lf 119854821228584) (lf 35738356244511) (lf 35738356244511)) (node (lf 117661972889752) (lf 8634112166567665778764) (lf 117661972889752) (lf 117661972889752))) (node (node (lf 7379382255801213173892) (lf 3359083) (lf 7674737332057157451802) (lf 7379382255801213173892)) (node (lf 11208532131) (lf 1053925882802470936) (lf 11208532131) (lf 11208532131)) (node (lf 8412634141899923931268) (lf 94565516967980) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 195719848542244) (lf 6124985639985762959368) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 3288604689) (lf 900805696441352220) (lf 882806693175001126) (lf 3288604689)) (node (lf 129205167022243) (lf 8412535038512355262492) (lf 129205167022243) (lf 129205167022243)) (node (lf 120410416455883) (lf 7822320309438543102010) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129856929839) (lf 882806691161735176) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 84023517546408279848181766) (lf 112159246352448) (lf 999913478834339920) (lf 84023517546408279848181766)) (node (lf 1532083) (lf 1026906484464451612) (lf 1532083) (lf 1532083)) (node (lf 114912724066449) (lf 126450683084864) (lf 114912724066449) (lf 114912724066449)) (node (lf 3514795) (lf 1044926382410612748) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335443) (lf 3408193) (lf 1044923084546768918) (lf 1335443)) (node (lf 6375612447) (lf 7379400274593406222360) (lf 6375612447) (lf 6375612447)) (node (lf 175926223028256) (lf 819749696624312364) (lf 175926223028256) (lf 175926223028256)) (node (lf 794715) (lf 1026937270790029396) (lf 794715) (lf 794715))) (node (node (lf 81000833945388945089052676) (lf 3424627) (lf 1044928582776078368) (lf 81000833945388945089052676)) (node (lf 11611185315) (lf 954846691403137048) (lf 11611185315) (lf 11611185315)) (node (lf 118210990497987) (lf 1026920777310011446) (lf 118210990497987) (lf 118210990497987)) (node (lf 13208400238163494748198) (lf 7231799291609604079624) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1812111379) (lf 9060220968) (lf 8191291208715307974694) (lf 1812111379)) (node (lf 97318390292621) (lf 954848888547180572) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388921869) (lf 8486457139288823463994) (lf 44535388921869) (lf 44535388921869)) (node (lf 974947) (lf 8191246156226359771144) (lf 974947) (lf 974947))) (node (node (lf 18143619768329) (lf 9060679744) (lf 1044949476047454278) (lf 18143619768329)) (node (lf 1499191) (lf 100062001020968) (lf 1499191) (lf 1499191)) (node (lf 14698586323) (lf 918844283200045128) (lf 14698586323) (lf 14698586323)) (node (lf 3211535) (lf 7674728317161321299980) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11074084997) (lf 3490121) (lf 1044939577221431318) (lf 11074084997)) (node (lf 14966841503) (lf 83570400231448) (lf 14966841503) (lf 14966841503)) (node (lf 13624729795) (lf 954857684640202796) (lf 13624729795) (lf 13624729795)) (node (lf 12913153249393756454942) (lf 1035947768579670106) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 385041) (lf 9060024331) (lf 7674737335355692335136) (lf 385041)) (node (lf 56628540203047) (lf 1053925883742339096) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535120437257) (lf 8043699250522946633782) (lf 44535120437257) (lf 44535120437257)) (node (lf 135805189808295) (lf 7305631303900850290696) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1220629) (lf 900814492802809900) (lf 936849889374634032) (lf 1220629)) (node (lf 4228243495) (lf 7822338307344378200092) (lf 4228243495) (lf 4228243495)) (node (lf 6376005711) (lf 1053944574903140410) (lf 6376005711) (lf 6376005711)) (node (lf 7986667575) (lf 6493920523659648335884) (lf 7986667575) (lf 7986667575))) (node (node (lf 10268876937) (lf 963882479503720524) (lf 10268876937) (lf 10268876937)) (node (lf 135802102669463) (lf 116553870213160) (lf 135802102669463) (lf 135802102669463)) (node (lf 117112082825364) (lf 1053952271081799752) (lf 117112082825364) (lf 117112082825364)) (node (lf 3490073) (lf 7231817312605183361044) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1368199) (lf 3277151) (lf 7231844337501482516506) (lf 1368199)) (node (lf 87046201075363972919787536) (lf 8486322012608304431128) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 125907571876035) (lf 7896161321232462676012) (lf 125907571876035) (lf 125907571876035)) (node (lf 7181475939) (lf 126451891175526) (lf 7181475939) (lf 7181475939))) (node (node (lf 1695883) (lf 900803497418096664) (lf 1044931881579446308) (lf 1695883)) (node (lf 26940786647049) (lf 6715389547731715719196) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912455598217) (lf 8634058111277509328950) (lf 114912455598217) (lf 114912455598217)) (node (lf 58830516477995) (lf 7453232278088559411208) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 117108257235077) (lf 100064887046198) (lf 1071984266475061296) (lf 117108257235077)) (node (lf 62125695672361) (lf 8412679153700431380508) (lf 62125695672361) (lf 62125695672361)) (node (lf 16040714439) (lf 112157702848576) (lf 16040714439) (lf 16040714439)) (node (lf 1827007) (lf 6272586616372495335436) (lf 1827007) (lf 1827007))) (node (node (lf 102814874558611) (lf 1035945568885194763) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638576050203) (lf 112156629106728) (lf 34638576050203) (lf 34638576050203)) (node (lf 16577650887) (lf 963882478497087564) (lf 16577650887) (lf 16577650887)) (node (lf 3162407) (lf 7305676346494193844244) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359031) (lf 5903651740395191353366) (lf 77978150488493595035746308)) (node (lf 88521223397517) (lf 125353386246244) (lf 88521223397517) (lf 88521223397517)) (node (lf 96111964126363120197550110) (lf 7516979240) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6107586587) (lf 963886874932985940) (lf 6107586587) (lf 6107586587))) (node (node (lf 1138699) (lf 3162479) (lf 828752502127362080) (lf 1138699)) (node (lf 11476983971) (lf 7822320290746845429784) (lf 11476983971) (lf 11476983971)) (node (lf 1630279) (lf 1035922479812231212) (lf 1630279) (lf 1630279)) (node (lf 128108474425509) (lf 7231790284410349322248) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 10805715085) (lf 981870490002604060) (lf 127555698212902) (lf 10805715085)) (node (lf 8633913990596238000266) (lf 837755296893321244) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 129207314784459) (lf 8633977048683239768122) (lf 129207314784459) (lf 129207314784459)) (node (lf 13503521126143398363182) (lf 999900281473581064) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 118208171548823) (lf 119856096297024) (lf 7453376422963449479230) (lf 118208171548823)) (node (lf 12282388643) (lf 1053928082765594652) (lf 12282388643) (lf 12282388643)) (node (lf 114912791199888) (lf 1053967664244621376) (lf 114912791199888) (lf 114912791199888)) (node (lf 3211529) (lf 828759097855049740) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1089541) (lf 3547567) (lf 7305658333195195957270) (lf 1089541)) (node (lf 4228112407) (lf 8633778871607937433624) (lf 4228112407) (lf 4228112407)) (node (lf 1597507) (lf 819749697698054188) (lf 1597507) (lf 1597507)) (node (lf 794709) (lf 1053958869091172436) (lf 794709) (lf 794709))) (node (node (lf 112710479126669) (lf 3375481) (lf 1044931881311010848) (lf 112710479126669)) (node (lf 15369347237) (lf 8412697165899917639704) (lf 15369347237) (lf 15369347237)) (node (lf 127008023060679) (lf 100063611715638) (lf 127008023060679) (lf 127008023060679)) (node (lf 135805726957799) (lf 1044917586049024008) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 5570224147) (lf 116557292929064) (lf 8781442906086034505770) (lf 5570224147)) (node (lf 96768634470564) (lf 1035913683047809052) (lf 96768634470564) (lf 96768634470564)) (node (lf 114912724082885) (lf 963872582892437562) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023635) (lf 1044946173351772168) (lf 2023635) (lf 2023635))) (node (node (lf 1261025489527668744) (lf 954873081225707592) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 65425170161703) (lf 100063074762792) (lf 65425170161703) (lf 65425170161703)) (node (lf 14430134467) (lf 8412670170690432434248) (lf 14430134467) (lf 14430134467)) (node (lf 3326223) (lf 8191291194421656813580) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13221601413) (lf 3260747) (lf 1044942875756363798) (lf 13221601413)) (node (lf 35736342749213) (lf 7822194189957278826520) (lf 35736342749213) (lf 35736342749213)) (node (lf 15235375299) (lf 1035922479140831276) (lf 15235375299) (lf 15235375299)) (node (lf 14967070935) (lf 1035953265466703968) (lf 14967070935) (lf 14967070935))) (node (node (lf 385031) (lf 116557292929035) (lf 1044949473497317408) (lf 385031)) (node (lf 88859811120685952352403462) (lf 837755296490520604) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912455614661) (lf 918834387595395126) (lf 114912455614661) (lf 114912455614661)) (node (lf 9076843046387410583718) (lf 1044923083607244808) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10182981044251920580612) (lf 1035922481355735084) (lf 1044939578966261808) (lf 10182981044251920580612)) (node (lf 11879702695) (lf 8486421093999130017820) (lf 11879702695) (lf 11879702695)) (node (lf 7449731147) (lf 954873077803057216) (lf 7449731147) (lf 7449731147)) (node (lf 16577781975) (lf 7305577262904345001996) (lf 16577781975) (lf 16577781975))) (node (node (lf 12416458905) (lf 1026932874555457612) (lf 12416458905) (lf 12416458905)) (node (lf 135802505322663) (lf 126450682822696) (lf 135802505322663) (lf 135802505322663)) (node (lf 65427317907527) (lf 1026930673720262728) (lf 65427317907527) (lf 65427317907527)) (node (lf 3277083) (lf 828750302298767380) (lf 3277083) (lf 3277083)))) (node (node (node (lf 40133852209157) (lf 3490145) (lf 7305658335394219212826) (lf 40133852209157)) (node (lf 725166411895472272) (lf 7527109335172172431384) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 117111747322053) (lf 8486457131592242069548) (lf 117111747322053) (lf 117111747322053)) (node (lf 15504023779) (lf 5903588682303826657288) (lf 15504023779) (lf 15504023779))) (node (node (lf 1433759) (lf 981868290710913048) (lf 7305766427282834440228) (lf 1433759)) (node (lf 58827831877675) (lf 7822194192156302082076) (lf 58827831877675) (lf 58827831877675)) (node (lf 15638077641) (lf 1053942375477149750) (lf 15638077641) (lf 15638077641)) (node (lf 131407411962059) (lf 8781397851398063046664) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 14295474325) (lf 102263910039610) (lf 999903583229689918) (lf 14295474325)) (node (lf 62126769446929) (lf 8412697168098940895260) (lf 62126769446929) (lf 62126769446929)) (node (lf 62127843434569) (lf 1026937269984591936) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040845503) (lf 7305604284502109274124) (lf 16040845503) (lf 16040845503))) (node (node (lf 120409073868947) (lf 119856096346202) (lf 120409073868947) (lf 120409073868947)) (node (lf 1414162721943142426) (lf 112158239719464) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 118211661586583) (lf 8634058123372137234508) (lf 118211661586583) (lf 118211661586583)) (node (lf 3309863) (lf 1044931880505704468) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335429) (lf 3391803) (lf 6125039690877872898070) (lf 1335429)) (node (lf 87971467575444) (lf 126451891093515) (lf 87971467575444) (lf 87971467575444)) (node (lf 12819325111) (lf 1053968763756265512) (lf 12819325111) (lf 12819325111)) (node (lf 122610245066907) (lf 8634058127770183745620) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 614411) (lf 3309935) (lf 1044925284241145888) (lf 614411)) (node (lf 15235113123) (lf 8043699234030272217112) (lf 15235113123) (lf 15235113123)) (node (lf 56630151028807) (lf 837769592691966006) (lf 56630151028807) (lf 56630151028807)) (node (lf 127558718603428) (lf 8191020976244990836744) (lf 127558718603428) (lf 127558718603428))) (node (node (lf 11879456905) (lf 1035913683047514123) (lf 7674728331454972461094) (lf 11879456905)) (node (lf 26941055131661) (lf 8043618171436002656284) (lf 26941055131661) (lf 26941055131661)) (node (lf 8043708269824413548682) (lf 8043699252721969889338) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040943791) (lf 7305766411889671651336) (lf 16040943791) (lf 16040943791))) (node (node (lf 6715326495144419672198) (lf 9328918592) (lf 1044957172092092478) (lf 6715326495144419672198)) (node (lf 12416606373) (lf 900814488306286632) (lf 12416606373) (lf 12416606373)) (node (lf 5839167571) (lf 126451891093568) (lf 5839167571) (lf 5839167571)) (node (lf 3326217) (lf 855785093665898508) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630585349) (lf 3227973) (lf 7674638250666331865110) (lf 4630585349)) (node (lf 10805829783) (lf 819738698689347608) (lf 10805829783) (lf 10805829783)) (node (lf 5033746499) (lf 7822257251347178405932) (lf 5033746499) (lf 5033746499)) (node (lf 696349) (lf 117655798153302) (lf 696349) (lf 696349))) (node (node (lf 112711552835717) (lf 3473785) (lf 936849888300892192) (lf 112711552835717)) (node (lf 1368103) (lf 1035911484024815640) (lf 1368103) (lf 1368103)) (node (lf 8486430125394151096454) (lf 8043681236124437119030) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805324288167) (lf 7305604282303086018568) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 12013707411) (lf 126453166161960) (lf 1044942877098541098) (lf 12013707411)) (node (lf 1433647) (lf 7527172387765978988572) (lf 1433647) (lf 1433647)) (node (lf 114362968260804) (lf 1035930175722487866) (lf 114362968260804) (lf 114362968260804)) (node (lf 1728691) (lf 1044957168468213768) (lf 1728691) (lf 1728691))) (node (node (lf 88520954929289) (lf 109957605818375) (lf 88520954929289) (lf 88520954929289)) (node (lf 11437512780695877238806) (lf 954865381221548072) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8043744303020015894674) (lf 954873080219074632) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3277077) (lf 828744804740546580) (lf 3277077) (lf 3277077)))) (node (node (node (lf 7231862348606289805445) (lf 3342673) (lf 1044943975268007958) (lf 7231862348606289805445)) (node (lf 53328528777241) (lf 774702706307989528) (lf 53328528777241) (lf 53328528777241)) (node (lf 46734412161093) (lf 900814489917128748) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967038159) (lf 1053968763756265568) (lf 14967038159) (lf 14967038159))) (node (node (lf 81605370723245044590002182) (lf 9060614155) (lf 7305658340891777351716) (lf 81605370723245044590002182)) (node (lf 819750800901554310) (lf 954848888546983964) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14027399367) (lf 8634031089679745056822) (lf 14027399367) (lf 14027399367)) (node (lf 128108541542600) (lf 7674584199774221926408) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10268876947) (lf 94567060668460) (lf 7453376415266868084784) (lf 10268876947)) (node (lf 12819226795) (lf 8043735265026314502172) (lf 12819226795) (lf 12819226795)) (node (lf 14027448523) (lf 1035937872303685696) (lf 14027448523) (lf 14027448523)) (node (lf 25233924214) (lf 1044916486805815308) (lf 25233924214) (lf 25233924214))) (node (node (lf 50031738724379) (lf 981901276059746388) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076653869361651925142) (lf 981894675969933352) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12618104422856248672326) (lf 109959216758856) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3211553) (lf 7674566191972782178324) (lf 3211553) (lf 3211553)))) (node (node (node (lf 40134926082057) (lf 3424613) (lf 7305703371390492999706) (lf 40134926082057)) (node (lf 88521290481808) (lf 8486340027006813945880) (lf 88521290481808) (lf 88521290481808)) (node (lf 117111478853765) (lf 963864886311043116) (lf 117111478853765) (lf 117111478853765)) (node (lf 15772475619) (lf 7231754255613330292744) (lf 15772475619) (lf 15772475619))) (node (node (lf 1187857) (lf 83571944325144) (lf 7674737337554715590692) (lf 1187857)) (node (lf 90068884532267570048622602) (lf 8633850931400998748188) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8560226109437932765320) (lf 1026920778652483638) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 130857656139978) (lf 1044928581165465608) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 30238247673875) (lf 102261024309255) (lf 999906881764573252) (lf 30238247673875)) (node (lf 97318457409680) (lf 981870488727535644) (lf 97318457409680) (lf 97318457409680)) (node (lf 62128917192777) (lf 116556286296128) (lf 62128917192777) (lf 62128917192777)) (node (lf 3195139) (lf 7231844329804901122060) (lf 3195139) (lf 3195139))) (node (node (lf 8043618171440365453450) (lf 125353654517856) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 104466155454634) (lf 1053958868151468072) (lf 104466155454634) (lf 104466155454634)) (node (lf 135804116066455) (lf 1035940071327137868) (lf 135804116066455) (lf 135804116066455)) (node (lf 3162411) (lf 7305766418486741418004) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 548869) (lf 3375405) (lf 7453376399873705295892) (lf 548869)) (node (lf 2214830107) (lf 128649974775819) (lf 2214830107) (lf 2214830107)) (node (lf 1564735) (lf 119853210615848) (lf 1564735) (lf 1564735)) (node (lf 14295834777) (lf 8634103159368411021388) (lf 14295834777) (lf 14295834777))) (node (node (lf 110511187370117) (lf 3424615) (lf 127555698114586) (lf 110511187370117)) (node (lf 2886000675) (lf 954846689523925016) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182341) (lf 1026915279752134700) (lf 125908377182341) (lf 125908377182341)) (node (lf 8634112179769926238370) (lf 5534689829625983565832) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 2214731785) (lf 819740903416971292) (lf 7674638259462424887334) (lf 2214731785)) (node (lf 129204227498147) (lf 7822239228152575868956) (lf 129204227498147) (lf 129204227498147)) (node (lf 99740291179273090748661770) (lf 1026922976333267002) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1957999) (lf 1044931879700398088) (lf 1957999) (lf 1957999))) (node (node (lf 47832447049751) (lf 1053944576715079738) (lf 127556637884486) (lf 47832447049751)) (node (lf 1466419) (lf 85769960816668) (lf 1466419) (lf 1466419)) (node (lf 101553901350691461298487312) (lf 1053962166686400576) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3350935) (lf 1044925282898968588) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204363) (lf 3309887) (lf 7305631311597431685142) (lf 1204363)) (node (lf 2214846491) (lf 6715317487938654404632) (lf 2214846491) (lf 2214846491)) (node (lf 860289795624386718) (lf 819749694476828716) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 122060489179290) (lf 1053958868151566420) (lf 122060489179290) (lf 122060489179290))) (node (node (lf 1155085) (lf 3482023) (lf 7674593220167616217120) (lf 1155085)) (node (lf 10773096719422698307588) (lf 954846690329395224) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 98531217821732469624815622) (lf 963870381587300406) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 61029808136231) (lf 6124994647185017716744) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7674638256168252833928) (lf 94567328481320) (lf 1044943976341749798) (lf 7674638256168252833928)) (node (lf 1351104630041640972) (lf 837755300651417628) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1679437) (lf 8043735281518988918842) (lf 1679437) (lf 1679437)) (node (lf 202317723713616) (lf 1044942874816839688) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1253401) (lf 128651921014848) (lf 1044949475913236548) (lf 1253401)) (node (lf 12349489300) (lf 94566053412904) (lf 12349489300) (lf 12349489300)) (node (lf 5839151123) (lf 918844281589432392) (lf 5839151123) (lf 5839151123)) (node (lf 3293453) (lf 7674701295563557027852) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630814725) (lf 3293511) (lf 999900282413105174) (lf 4630814725)) (node (lf 14966579355) (lf 83569326489624) (lf 14966579355) (lf 14966579355)) (node (lf 13624713411) (lf 837764096744439852) (lf 13624713411) (lf 13624713411)) (node (lf 53332690001999) (lf 119854821277786) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 7527046286980775231620) (lf 3416479) (lf 7305793446681575456800) (lf 7527046286980775231620)) (node (lf 56628540153895) (lf 1026904285978066968) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535120453701) (lf 900819989085880374) (lf 44535120453701) (lf 44535120453701)) (node (lf 135805726941383) (lf 828750301493461000) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 12013756563) (lf 94567060209708) (lf 855785096081817648) (lf 12013756563)) (node (lf 3154468903) (lf 8412616103305648078876) (lf 3154468903) (lf 3154468903)) (node (lf 1695823) (lf 1026922977138868282) (lf 1695823) (lf 1695823)) (node (lf 8121147447) (lf 6051198665889813790732) (lf 8121147447) (lf 8121147447))) (node (node (lf 12416393367) (lf 1053952273296474184) (lf 12416393367) (lf 12416393367)) (node (lf 105015777091735) (lf 102262098051112) (lf 105015777091735) (lf 105015777091735)) (node (lf 14295916693) (lf 981894677446475848) (lf 14295916693) (lf 14295916693)) (node (lf 3277079) (lf 6125012668180596998164) (lf 3277079) (lf 3277079)))) (node (node (node (lf 581639) (lf 3490135) (lf 6125039693076896153626) (lf 581639)) (node (lf 87045020344130017658339344) (lf 7822239225953552613400) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 97926681115941660810297348) (lf 8043699245025388494892) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1585320401457250336) (lf 1035953266674679908) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 1695889) (lf 819738698689216523) (lf 7231916400593078714404) (lf 1695889)) (node (lf 26940786663461) (lf 1053928081825529884) (lf 26940786663461) (lf 26940786663461)) (node (lf 128106595147913) (lf 8486466144289054965814) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638233288) (lf 7010510420318724866056) (lf 15638233288) (lf 15638233288))) (node (node (lf 10537345173) (lf 954863185621057590) (lf 7674755358550294872112) (lf 10537345173)) (node (lf 8781505959783715651750) (lf 954848890426392604) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14966972619) (lf 1026932871938015296) (lf 14966972619) (lf 14966972619)) (node (lf 2023615) (lf 7674521151578461880332) (lf 2023615) (lf 2023615))) (node (node (lf 87421711769747) (lf 116557293158484) (lf 87421711769747) (lf 87421711769747)) (node (lf 12416630936) (lf 109959216431144) (lf 12416630936) (lf 12416630936)) (node (lf 14967038151) (lf 8634031101774372962380) (lf 14967038151) (lf 14967038151)) (node (lf 3227941) (lf 7305658332095684329492) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 286739) (lf 3178801) (lf 8781541973183208931348) (lf 286739)) (node (lf 2214830101) (lf 9060679776) (lf 2214830101) (lf 2214830101)) (node (lf 35738356211759) (lf 125351037239336) (lf 35738356211759) (lf 35738356211759)) (node (lf 14362935448) (lf 1035940072535146572) (lf 14362935448) (lf 14362935448))) (node (node (lf 900799099506311300) (lf 3391851) (lf 8191246166121964421146) (lf 900799099506311300)) (node (lf 11476967587) (lf 83570400428056) (lf 11476967587) (lf 11476967587)) (node (lf 8412670170696942895236) (lf 94566053838892) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1603336999258325028) (lf 6493920521460625080328) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 5436088337) (lf 900805696709787676) (lf 891813892429758502) (lf 5436088337)) (node (lf 6862972516324592599178) (lf 8633895967397272535068) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 129206509478091) (lf 900822186498523194) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129856897103) (lf 891813890416492552) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 84023517546408279781031942) (lf 116557292929088) (lf 127557308973136) (lf 84023517546408279781031942)) (node (lf 1466531) (lf 1026906485001322524) (lf 1466531) (lf 1466531)) (node (lf 114912791199944) (lf 128649974775872) (lf 114912791199944) (lf 114912791199944)) (node (lf 3547567) (lf 7305676342096147333132) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 3440961) (lf 7305649325995941199894) (lf 1597587)) (node (lf 2080595991) (lf 702645111196188696) (lf 2080595991) (lf 2080595991)) (node (lf 1441187619047604256) (lf 8412535047308448284716) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 745557) (lf 1026937271326900308) (lf 745557) (lf 745557))) (node (node (lf 81000834017446539126980612) (lf 3473779) (lf 828759099197227040) (lf 81000834017446539126980612)) (node (lf 125905692565667) (lf 954846691940007960) (lf 125905692565667) (lf 125905692565667)) (node (lf 127007083520195) (lf 1035927976698970166) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407277777123) (lf 7305586267904576503816) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 3422724115) (lf 109960223064104) (lf 1044949473899970598) (lf 3422724115)) (node (lf 95119232770189) (lf 981870486714056732) (lf 95119232770189) (lf 95119232770189)) (node (lf 42336231399437) (lf 8634031091878768312378) (lf 42336231399437) (lf 42336231399437)) (node (lf 811091) (lf 1044943974328483848) (lf 811091) (lf 811091))) (node (node (lf 18143619751945) (lf 9329115200) (lf 1044957172628963398) (lf 18143619751945)) (node (lf 34638307680295) (lf 1026920777309929512) (lf 34638307680295) (lf 34638307680295)) (node (lf 14295916739) (lf 7896161336625625464904) (lf 14295916739) (lf 14295916739)) (node (lf 3244303) (lf 1044942875085275148) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221568645) (lf 3162443) (lf 7305793441184017317910) (lf 13221568645)) (node (lf 8191210140627843104918) (lf 83570937102360) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14161600707) (lf 981879282807078956) (lf 14161600707) (lf 14161600707)) (node (lf 12913153249393488019486) (lf 1035947769116541018) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 647185) (lf 9060220939) (lf 8191246169420499304480) (lf 647185)) (node (lf 88858040197222780681601030) (lf 83570937692184) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1477224663142154308) (lf 918834385984782390) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 9076870068535266394310) (lf 7453205256490795139080) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10182728842672787832836) (lf 918828891043889196) (lf 999900284157935664) (lf 10182728842672787832836)) (node (lf 7449468967) (lf 8043699236229295472668) (lf 7449468967) (lf 7449468967)) (node (lf 7449747535) (lf 1053944575440011322) (lf 7449747535) (lf 7449747535)) (node (lf 2023655) (lf 828743704692031500) (lf 2023655) (lf 2023655))) (node (node (lf 12416393365) (lf 981896878281670732) (lf 12416393365) (lf 12416393365)) (node (lf 105015642841239) (lf 119852807749672) (lf 105015642841239) (lf 105015642841239)) (node (lf 1761367) (lf 109958679756872) (lf 1761367) (lf 1761367)) (node (lf 3162395) (lf 7305604288900155785236) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1630343) (lf 3318163) (lf 7305631313796454940698) (lf 1630343)) (node (lf 87046201075363972785569808) (lf 8633895965198249279512) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 117111747289283) (lf 8043735273822407524396) (lf 117111747289283) (lf 117111747289283)) (node (lf 7181492323) (lf 5460866824533992112136) (lf 7181492323) (lf 7181492323))) (node (node (lf 1302663) (lf 900803497686532120) (lf 891813892295540772) (lf 1302663)) (node (lf 1333091880732508196) (lf 774704902110019612) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 15638012101) (lf 981884781841825846) (lf 15638012101) (lf 15638012101)) (node (lf 1630363545429098570) (lf 7674593206973476683784) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 14295441557) (lf 1035927976698888203) (lf 882809992917844030) (lf 14295441557)) (node (lf 62126769446957) (lf 963856089681149980) (lf 62126769446957) (lf 62126769446957)) (node (lf 16040845519) (lf 112158239719488) (lf 16040845519) (lf 16040845519)) (node (lf 16577847519) (lf 828747003226963980) (lf 16577847519) (lf 16577847519))) (node (node (lf 120407060603027) (lf 117656804786262) (lf 120407060603027) (lf 120407060603027)) (node (lf 1414164371814629418) (lf 1026932871938015272) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14430036119) (lf 981896875395989580) (lf 14430036119) (lf 14430036119)) (node (lf 3211559) (lf 828759098391920660) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1106053) (lf 3408183) (lf 7010456384819777716246) (lf 1106053)) (node (lf 86322065875085) (lf 1053968763756265483) (lf 86322065875085) (lf 86322065875085)) (node (lf 11732417495893667069982) (lf 8053850152) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6107521051) (lf 981901273442500692) (lf 6107521051) (lf 6107521051))) (node (node (lf 106507) (lf 3244399) (lf 7231862355198526914592) (lf 106507)) (node (lf 12013854883) (lf 900803494800850968) (lf 12013854883) (lf 12013854883)) (node (lf 47833655337027) (lf 1053936878321745964) (lf 47833655337027) (lf 47833655337027)) (node (lf 125909316706469) (lf 7305577260705321746440) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 11879456909) (lf 85768349646855) (lf 7305766428382346068006) (lf 11879456909)) (node (lf 8633913991695749628042) (lf 7379535384781250838556) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 120410416439491) (lf 900822187572265018) (lf 120410416439491) (lf 120410416439491)) (node (lf 13503516619794991923246) (lf 127555697967112) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 100615985488019) (lf 6442975239) (lf 7674737351848366751806) (lf 100615985488019)) (node (lf 12282388627) (lf 85769960947740) (lf 12282388627) (lf 12282388627)) (node (lf 114912791167120) (lf 125351842578496) (lf 114912791167120) (lf 114912791167120)) (node (lf 3227913) (lf 7305703363693911605260) (lf 3227913) (lf 3227913)))) (node (node (node (lf 872488965) (lf 3457347) (lf 7674593214670058078230) (lf 872488965)) (node (lf 6375596055) (lf 702645112269930520) (lf 6375596055) (lf 6375596055)) (node (lf 4765294659) (lf 819749698234925100) (lf 4765294659) (lf 4765294659)) (node (lf 794701) (lf 116556286525524) (lf 794701) (lf 794701))) (node (node (lf 112711552868493) (lf 3408249) (lf 855785095008075808) (lf 112711552868493)) (node (lf 125905692565637) (lf 8634058094784834912280) (lf 125905692565637) (lf 125905692565637)) (node (lf 127008023044291) (lf 7527172402059630149686) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407277777095) (lf 5903651732698609958920) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 5570256915) (lf 117656804573224) (lf 891813892698193962) (lf 5570256915)) (node (lf 96768634470540) (lf 1053928081825726492) (lf 96768634470540) (lf 96768634470540)) (node (lf 114912724082829) (lf 981886979791339578) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023603) (lf 8191291192222633558024) (lf 2023603) (lf 2023603))) (node (node (lf 84122774184073) (lf 963880280480464968) (lf 84122774184073) (lf 84122774184073)) (node (lf 65424633159703) (lf 100063611633704) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430134419) (lf 8486457146985404858440) (lf 14430134419) (lf 14430134419)) (node (lf 3178773) (lf 1044949472155140108) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11074183301) (lf 3342667) (lf 7453376400973216923670) (lf 11074183301)) (node (lf 35736342749209) (lf 774702705234247704) (lf 35736342749209) (lf 35736342749209)) (node (lf 8338874188302428700867) (lf 94565516705836) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 122610245099679) (lf 1053967664244621408) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 385055) (lf 117656804573195) (lf 1044957170078826528) (lf 385055)) (node (lf 127005338427555) (lf 85766202261532) (lf 127005338427555) (lf 127005338427555)) (node (lf 13490512069) (lf 8043735279319965663286) (lf 13490512069) (lf 13490512069)) (node (lf 9076870068535266164902) (lf 8781370829800298774536) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10182981046450943836164) (lf 1053936879865249836) (lf 7305793455477668479024) (lf 10182981046450943836164)) (node (lf 12819243183) (lf 8633995046589074866204) (lf 12819243183) (lf 12819243183)) (node (lf 6375989319) (lf 981894675969933376) (lf 6375989319) (lf 6375989319)) (node (lf 16577781943) (lf 7453151215494289850380) (lf 16577781943) (lf 16577781943))) (node (node (lf 12416393353) (lf 1035940071326973963) (lf 12416393353) (lf 12416393353)) (node (lf 135801968320663) (lf 7516717096) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232641372183) (lf 1026930674257133640) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293467) (lf 7010483405318030360596) (lf 3293467) (lf 3293467)))) (node (node (node (lf 40134925950981) (lf 3514795) (lf 6494019610548032061466) (lf 40134925950981)) (node (lf 725166411895472272) (lf 7822257240352062128152) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 125907840344261) (lf 8634031084182186917932) (lf 125907840344261) (lf 125907840344261)) (node (lf 15772459235) (lf 6124949611188743929864) (lf 15772459235) (lf 15772459235))) (node (node (lf 1695903) (lf 83571944194072) (lf 7305793448880598712356) (lf 1695903)) (node (lf 58827831861283) (lf 8043555121041219354652) (lf 58827831861283) (lf 58827831861283)) (node (lf 14027399305) (lf 100063075106870) (lf 14027399305) (lf 14027399305)) (node (lf 131407411962027) (lf 7231889363602151653384) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 14295408773) (lf 900822189115768890) (lf 127556101013566) (lf 14295408773)) (node (lf 91880723694654925561987088) (lf 8486484144393913319452) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 53331750395977) (lf 1035944469373550656) (lf 53331750395977) (lf 53331750395977)) (node (lf 135255903944894) (lf 6125039685380314759180) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 6862900449933387776138) (lf 1035947767908483083) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015911276715) (lf 981901273039798312) (lf 105015911276715) (lf 105015911276715)) (node (lf 135804653068487) (lf 981896876469731404) (lf 135804653068487) (lf 135804653068487)) (node (lf 3326247) (lf 891813891221798932) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1597573) (lf 3440955) (lf 6493974572352735019030) (lf 1597573)) (node (lf 87971467575436) (lf 128651921129578) (lf 87971467575436) (lf 87971467575436)) (node (lf 12819325103) (lf 126451891093544) (lf 12819325103) (lf 12819325103)) (node (lf 122610245001371) (lf 981901274516242516) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 1155211) (lf 3342703) (lf 6494001599448057430048) (lf 1155211)) (node (lf 8338730055520019054755) (lf 918817893310365720) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630687899719) (lf 8412553067204515938358) (lf 56630687899719) (lf 56630687899719)) (node (lf 125909249589412) (lf 1044916486537379848) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 14026940553) (lf 1053928084040663068) (lf 1044942876830105638) (lf 14026940553)) (node (lf 24741897609229) (lf 837755299040804892) (lf 24741897609229) (lf 24741897609229)) (node (lf 8634004080183119200394) (lf 918836585008037946) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040911055) (lf 7674701293364533772296) (lf 16040911055) (lf 16040911055))) (node (node (lf 7895918115861830975622) (lf 125353386082368) (lf 7674737355146901635140) (lf 7895918115861830975622)) (node (lf 12416606357) (lf 954857684640038952) (lf 12416606357) (lf 12416606357)) (node (lf 6107603027) (lf 128650914381888) (lf 6107603027) (lf 6107603027)) (node (lf 3178765) (lf 891813890684928012) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1409392645) (lf 3162439) (lf 1044931880639922198) (lf 1409392645)) (node (lf 12819112095) (lf 837753097467265048) (lf 12819112095) (lf 12819112095)) (node (lf 5570617411) (lf 837764095133827116) (lf 5570617411) (lf 5570617411)) (node (lf 630813) (lf 1026940568519573594) (lf 630813) (lf 630813))) (node (node (lf 112711552966797) (lf 3506553) (lf 999900283084193824) (lf 112711552966797)) (node (lf 30239321546787) (lf 1053925882802733080) (lf 30239321546787) (lf 30239321546787)) (node (lf 8486466154191170060422) (lf 900819987475267638) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108608413863) (lf 7674539163777948139528) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 14161191059) (lf 128652189450280) (lf 7453376411968333201450) (lf 14161191059)) (node (lf 3288719403) (lf 7822320292945868685340) (lf 3288719403) (lf 3288719403)) (node (lf 936861435992506508) (lf 1053944574500405306) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 135255098540210) (lf 1071984263790706696) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 101715631349911) (lf 109960223260744) (lf 101715631349911) (lf 101715631349911)) (node (lf 105015777091763) (lf 102261024309288) (lf 105015777091763) (lf 105015777091763)) (node (lf 1744981) (lf 963880277863219272) (lf 1744981) (lf 1744981)) (node (lf 3293461) (lf 7305586274501646270484) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1105927) (lf 3342675) (lf 7674755344256643710998) (lf 1105927)) (node (lf 53328528777233) (lf 774702706844860440) (lf 53328528777233) (lf 53328528777233)) (node (lf 55530505183301) (lf 8412616112101741101100) (lf 55530505183301) (lf 55530505183301)) (node (lf 14967038111) (lf 126451891093600) (lf 14967038111) (lf 14967038111))) (node (node (lf 1187979) (lf 702645113813434392) (lf 7674593222366639472676) (lf 1187979)) (node (lf 1035923583015338118) (lf 981870486713860124) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128107132035271) (lf 954863184077553718) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638249700) (lf 1044925282630533128) (lf 15638249700) (lf 15638249700))) (node (node (lf 117108257235091) (lf 837769595577647158) (lf 7674737344151785357360) (lf 117108257235091)) (node (lf 16040452267) (lf 954848889352650780) (lf 16040452267) (lf 16040452267)) (node (lf 14027448519) (lf 109959216431168) (lf 14027448519) (lf 14027448519)) (node (lf 25233924214) (lf 8781316788803793485836) (lf 25233924214) (lf 25233924214))) (node (node (lf 50031738740763) (lf 116557293027412) (lf 50031738740763) (lf 50031738740763)) (node (lf 9076626847213796245654) (lf 109957605818408) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12618104419007622332438) (lf 8043735291414593568844) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3244321) (lf 8191075026037589147668) (lf 3244321) (lf 3244321)))) (node (node (node (lf 79790579942186610048679940) (lf 3457381) (lf 1044931880908357658) (lf 79790579942186610048679940)) (node (lf 88521156264080) (lf 8633913979596758794264) (lf 88521156264080) (lf 88521156264080)) (node (lf 125907571875973) (lf 981879283209945132) (lf 125907571875973) (lf 125907571875973)) (node (lf 15504007363) (lf 7305541231908302716936) (lf 15504007363) (lf 15504007363))) (node (node (lf 1140957193) (lf 83571944390680) (lf 8191246171619522560036) (lf 1140957193)) (node (lf 90068884532267569981440010) (lf 774704905868115996) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1663051) (lf 1053942375879884854) (lf 1663051) (lf 1663051)) (node (lf 130857656139946) (lf 828759097586614280) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 30238650343447) (lf 102263641866298) (lf 127556503666756) (lf 30238650343447)) (node (lf 11879694508) (lf 1026906483659112476) (lf 11879694508) (lf 11879694508)) (node (lf 53331750363153) (lf 117654187327552) (lf 53331750363153) (lf 53331750363153)) (node (lf 3227907) (lf 7305631306099873546252) (lf 3227907) (lf 3227907))) (node (node (lf 8043618172539877081226) (lf 126452897726560) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 104466155454618) (lf 116555749425192) (lf 104466155454618) (lf 104466155454618)) (node (lf 9076798001593970114710) (lf 1053954470105055308) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195179) (lf 1044939577087213588) (lf 3195179) (lf 3195179)))))))
set_option maxRecDepth 524288 in
private def p42031 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4942af80faa5c70494938c56101f51f1693880ae8117067400d808a8f7b226c3de47af80c2037403087af11661f149718188a6231c942c2530f81364a72986c83f0f251e1e030809d0f0e4bb2985c7d110814c2603684df0d7e130295cd2b904d94c1e21e92e4a4eb49d406e5305868e491a981c12525fd4c064208851918a214297fc0a306a603ea290c0a50a414bf603080dd0f56230c3c98083000a4b7293bc0dd24ee062a421c0dd0f561ebc46188b30f26210c0408007094514960528524a5f701b41aa80faa5ef08c404c92f6a5f30ecc3fa52f782624bd61d9929ca5e700dc05752f18f2e2002976c54900c210f497652ef80c24bb626584a4a5d34ba406e52eb90b21612974c7af0f2e020a3dac7b501b94b9e03081ad03154b96375850aa5c70eb416e52e188e21a7a95dc1ad25754b7e3d580dca5bb492c16852db82ea1732455c8c711561cc296cc06105d200ec03f52d78f2e204296ac1ad020e0bac1a087f4a5a70f941ee52d188520dea91fc0f501de48fa92bc0e301ea0e0a3fac061250621bc3fa82cf001e001492b528380c21e6c3e49282a4eb49d4169482591362092967c31906f9497600a80dd24ba1df2402c86f10094b36035824b0bd6067a41ec8b3107921264148848a4e349c406e47ad8f5a0372965c03900c2041c101808125931ee40a752c7a56610ca950d2a104cd49a61469268a58b1e5c3d152c38262062217cc3ed05f14ac603692b0a583026c17c52bf85de1fec45e52bd86d610ca40ec8c710394aee03081070452099c0c492b9a4f21f7a95bc89b10051e9e402886f0f4d4ad608b833106f94a5604f811706624a52959c8b9105d1e0e3c1885ca4ff0d5416e47fb914e1fea922c0dd248a0202431c0e301de49fa3c6c78d10c54ac61aa923e90571c1c368481b9036232441548b9917622e23d9c7b301b921864638860a55f059c1d3479188561e4440d47b98f7223143ca408b823606f404552ad8ac603ea3f6c1130fd9490e07180e924854aae0358249078e0672954c11b04e94a9e17d87ff81ba49743ff47fd91861ff2905c04d24154a9614386a705a94a8e45987f0a5431f7c3cbc8b30f2d4a5e03282eb252d4a7e0d68266a53b018c06e9277031d4a6e464881aa533048c13e5297807201fa3d0c8c50f41203e4078378a52b014c06052938fde4a4646287fea4eb49d43f8528780ca4a1a938c7ab11861e7a3f6c09f009203023c3c8490f0703743c387b48ef71fb43fa877b0f061e4c4239270a51f1ebc06e5271a4e2020a946c0dd094a1ebc945c8b310854a263fa886f108d4a1e14382d0a50b10f42eb84aaa50701fc0018188a50301348f1527f8096022a93ec0a50aba03ea93dd27701b949ce93980dca4f322cc3e252778f8a49d645987aea4e71ec4900818890271e0c4095271800e12923e0c8c30f8149be031803b020e06b4936c07f24d70374922d2450f2549a61b0806d078a0b72933c89b0fa9494e92987eca4cb08bc0c4526391861fb2930c06901151f4646287d0907f230c41f525f81ba1f4492ec8c50f59496e3ed826883f702840fd525981c60df23e3c7c711361fca92bc18900fe49563e0925391861e4a928c267029e1f74927c8c50f7149260519248a3e702948f9524d8f061fd2447c8c7111d492e3fa80dd0f061eca924c35d062507fe05081fea48f0a1c16741ff828207fa407c0dd101e491646187aaa4870144060524180da0d8491fc28d05b902460348090914b01b41b0828d05bd1e2e3c588a4a3ab013c8ea4819814207fa3c7c78f103148f614b82990e7d1e363c688be905720ac216523b816a151291cc7430eb548de1398222a443488440d478991721e24417842aa46b0da421552338e92127c2ee523187160e9a917d1f700651e463c8882aa45b0a3c02982baa45710b41dd9229905620564648814a44f09cc0b4821ca44b0e340b783a6a447060c1dd48ad915a1cc23e6c78d0f99488646488b490cb2324432521f8e7e4876016802f0d0d486e14e835f06210dd61ae830e84c70dd41318432a4330d6c1885217890214f2439c5150a79166645c88bb10e5163e2c780e70b31485600d802f0915484e148828f080548461ff840301460a3c1ae8310a41f17e42f9814aa41b01a408e808aa41701a427d8090a3af11348eb5209814a15942268524a40f1fb4461880e9043230c410427781ce03dc13b520580de12f43aa84baa4072114900c89b0f8d47fe25e91fd8d621aec39f51fb871a0e928fcc0ed01e600ca8fbc29105261cfa8fac06f0aca12ea8f9c5670a4947c60ea8610a3df15bc07d51ed827e16f28f5c2410cc1074608d806903a2022a8f4c11b00d2074c278808ca3cf0724308486b918621aa8f2c13902f109fe07080ef04f509e613f80e304f1478e03484f9011d47862b08596a3bf01a408e808ea3bb01a4279808ea3b704841c151d982ba0ab401951d7814a159428e51d1814a111c8e844d58abe01bc26a844509794756034811f09da023a8e9c0690abe138425e51d18a6a157428e51cf8abe138425d51cd8b6a16dc39e83a523970ae41588032a3930d7c18951c7852a0c3a3aec75d0d1a471645b887b918e21ea3afc7450ebd470e0a481f8a3831d1c3af51bf8b5e16c401951bd86de1caa8ddc38908120fba8dcc29506b60b928dbc36f064546d62bc857d1c05) (ReplayFast.packedGroup 6 0x480c0c753c3807e018c08093c111521f043cf53c1841a02aa20ac343085210529dfc67d0df94ef61a184290f66209c20a53bb807a132425293b9a61a02029dbc35726ed4ed602480c2a76705040de46538ca64ec62d98622a75f090c0a081f6a75b18748e153ab828e0e340fb53a9823a477602791dca74f06949d185e50c452236214822b254119c611a83b3031116861758347050e018404d8039265204ac3c987950ef2498c3fe924f260a4a1c17f874b07620ecc33883f102aa207c2d0888ca74b1a64277848ca74717ac0d253a1827608ec10981f6a73f0aec1c783a6a73b04140208533015d4e6e0fb81fb0292188a9ccc04d272f13ec047539589ea1b92995c68526554e4e36086c70e7d4e46343873ea71f027c110538d89ee024a9c5c451089e1cfa9c4c84909451ffe04d834907da1ffa9c3d25305a14e1642f864ea707157c25e5381838e4b329bfc28325b24df692982cea6f70e2c1d2537989f6024a9bbc12507054dd62b584c2a6e7136425e537180d6092407d41cb823a072a9b7c1c32556006c930536d8cee1a6a9b5c24906ae0f1c21341cb8096072a9b4c35907014c6e035931a9003200493c87aaa6cf184c0f2536587da08c40f0536386ae093497151ef849a47ba9b0c179027a0e929afc67d0e054d7621b84a2a6b721bc3fb532f849201ac99747dd84d202b43d087dc8887110c41b51ef86ca47ba9acc6770e054d5e3dd87a2a6ab493c0a853538d2a1cfa99ed33d029d4d462788090a3c7047c8f1534f8abe12ea9a6c4d909754d2e1ce873ea69304542cb53478bce12ea9a2c03109194d0643b87b50f2621249a05343a3ee0aea9a0c083267f001c251533d8f821eda99dc5d7031d496e43b925aa5d721dc97541cb8396498299cc5cf0cc14cde2f581a2a64311142615315871a100a989c31901894c1e2e786a309854bde3cb8082a5e7013493052ef886e1292973c24902720672972c44509b2123a433c699091d1cc64338730a5bf0fa421352dd81561e8c3dd814ea5ab046429d80c48897112c224873ea5a301fc92a9264a59717bc952c4e309814a160d6926487c317bc25d43d987b21cdc1f05275a51212923d7c06d0f5d037608880dc8f8b025c3e2526f80ca4b728ffc06524e9476603791fe8f0f15443c3477b80ce1dea464c22924dd231e0b591d88fe301943f842f981360be2462c34325a1230e04e92e49177027498348b3869a4bda458c067254922be2a99284915b04b496548a984524c82453c06f2629227e0379312913b08a4973489b84524b5244ac54b25dd224e04b92f281070184041407f80c201fa040c06101010216030808483c302640f042cf80ca0b3a057c097015d0bee04d82fa83c702640f141e581320792253c067094d129603384a48157025c0554507813a141a251c067094512ae03384aa8953019c25442d580ca0b52168c06505a10b4e03282d2831f018c0c7418b80c6062a0c6c0630319062603181888a0b02742824509813a1422056c09701590bfe04d82fe8a17027428542fd81360bf2446c8bb1159221e45d888690fb22ec43e4809918e20223bfc8b30efd1f9e45987e68f7722cc3dd487791864b7a3bcc8c30ef1213e4618894906b230c4274833906a20ca406c835101921d643b887490cf21dc433484d90ee2132221c8a708852226453889290ff229c444484b914e212a438c8a710fd1e1646487849053232444645a9905216a2437c829113d21b6414887090bb20a442e486990de22723f5c86f0fd5217e44d886c8fc3226c3f0477d918a1df241dc8c510751f9646287e48e6322c43984837915e1cc23c2c8a90e61190643486408b53217c2d44443906e110a00ac78500291e063c080148eff1dfc00a477d8efa00523bcc77900294a86083806125414cd61f6823106921052982c06526094996098806324c94cce089804924c14c262af9308a4ff01b493f521b8146486a90cc0a324310dd60518374a39f01bc8e753318246478228ec0a50a39031e04f80c6818b027c06242dd80da0b7228fc0a50a3d148e052852285cb01b417242e180da0b8216fc06d05bd0b8e03682e2862f028c18b430f81460c3a188c0a306210c4e0518312a38f028c8e3431581460c5225ec06f09790676035819c834701ac0d141a580d60692046c0690119024e03480928187027c06140c1813e03020d0c06b0341067e035819e811f01a404751c38142470a0fcc0a103f107de05081f683fb02840fe44bf80de12fa260c06f098112ee03784baa3eb11348fa51df809a477a940c11f250147a602791e8a37301b48dc532f86ca4ab2996c06b047a06fc0ce52a1a54201fa995c68300650d9e38e8366a52f00e408492c9252d4ca60849296837b01ac11e81bd03394b0e1a1810d08520dda045c06b047a06f404547ab846201941d992c281bb03742a686630f56230c3ed885904da0dbc2c352478132491a993c31b054d130e03784c2a56f49e4411524783ca0bfc3ead2b70fa9209e43788268fe30d3411883ed248e10643f888b310454c9611a87f490af20a442b520d809a48323e7c8c30f9d4c8e92582d4a64304ac0d48188a63f028412392e2a63b1394367531b847a03ea98cc28d05751ffe3ff82fea393028c8e4531780d2013404740dd8222153406e47b18f6203720e8c04d03a14c56273808ea627)) (q (ReplayFast.packedGroup 6 0x12f2a61c67d0e09530635f9468a97f42d417590a8a97b14e4a5dc4470a3952e6090827aa96f187440c47a7a47a0b723d2c3ed063a1e940f08003001e1e9a3d2c7d724ce20143d282f9000a02aaa5ac61903c91e9e19f87a6a96708bc098818ea963018c11b87b2a95f16d4a56c4550e7d52ae30f91d6a9530d1c16a54a7828a17d40d254a5842e4fe2a51c235031d52862868652a93f044c047549d84ca526e9598760a93315a437a84550a3d525e0cf83e2a92b01b416f802901f5524e45b887b0d1552462d5948f8eb21cfaa46c04b0121522e23094898cda1a2aa43c3e5246152162d98623112217faa41c5150a85488e33a9222a7e71a7434d805b27e552061c88165075151fe384866f0ddd51f605f8336a8f711b423f8032a8f30a8ca3bc36b06514e1e02a80c6a6bf0294051935ea28f4e1c0415039a072440c1d99146a4471b6c34d50818d3a1cec1d24f61814a0284313452d8a5a3d9c2948f608a5b14b42979052a0d310f492e4fd78e7a0e9a7b7c8b70ec126be04f80a31edd25ce04f80a102ea0882492c71510d21eca48ac0a501422422489c74d244524262d68628843725cc489821b1212009c074819d034a03ac21389af122a24924fcc6af0e7d26be49280a11f3a27e40ee9080922b06fc0dc891492e7244c4848973081226ba7e4c0a31ef7027c19b80df07053dbe15a8338932b19b43464983885625d6417895f91721d8248ac09f0142257c4c14913921203a401381a5033a24540e381c10376180c10d8f6f1225245601380e9033a06940dd8f9d122925a63a3947692bf25d47eb82091ef52456484821b122a25a43a3838902f603ac074809f084e2654204895f077625d41f88817903a205a489c62f1225260e4c1906a9edf077404f80a120d23dbc1068fc8a8ef0eec3ad90b78f1e23023bcc2870ef13f2e2cb85409f3b029405090b68437009c074821b0339257e3a38389081248aa484c02701d206744af89090437027c05081bb0382086a4afc95f004e03a47b8c1c70339260e7e5820d1ee125d610182051ea1257e4ba895f004e03a40ce80eb084e3e744c150b78b6619543154f9d840203a406f827a9307027ca3b8f9d0812260a7cecf9d040a42da4c1d477013e260c1308f79041206ec7ea5477814241a484082610812260aa3ac35b052a0b7aa39d255031151c61aa9468a8df0154062472f8e5a1cbc2ee429b85360a7439f546d8e7e0a74201546b81360cfc3d95469851a0b7a980c551087a12ac980850aa8cf01941418778a6e711149b954658aaa10f435384aaa8c71a9c2545461826249daa2fd3fb0a49517604e855310ed0a9e1748283054d516e12283fb03ed5166090823f01f5515e090824101f551562b684c0a8a7157c2c9545186a60caca27c28f061d50b611f942ca89b00bca0a91bf02f14bce08d92f2a897013404654498cda1d72a23c691288b47143ad54438b6a17dc228873ea88316cc48e543fa85203ec0508402a87b14b42948f52a8771ca4a1cc78b11794ee69dc84a28f73053c3dc8080a86f048c08a8f58a85f0eb40ea838d285d50d626584a8a867186428247a7863a02ac3d392c0a8631b2c172542f847e109c072827ca85b0d5c213542ba58a02aaa14c0a306ba03eaa13c14707f2509632a8818a84704ac0988f42a843051c40c541f8efa1e52a0ec38d084d49de0319276a5e34bc4960541b863a506614392c0a82f016c01954158cfe504e3ab873ea8230cfc142831b05f5503e07c80e705be0074047437b8e4a0deaa06c5ef2817090c0a081a4a813179ca03c56b098122462b28890a80b3f0c2f38fbea4f708a493d818ca80709141fd940186ba109a1c2c3fb06e90dfe1c280e506fd4ffe05f8222a7fb19ac34653fb8b6618929fcc13b03ed224622684bc892721f444844898912007c24953f7823203129fac0550a724fce223848aa7e31cec34f53ed8b5a173250ec2b50751285e1c683a8942302fc0f88220940312042e649f78eb217fa4f6c4810d3d27961c689d78612100a4c2c6770df925be28a8622923b07c431248db8cf600ca40fc8b70eb5025604a881f10fa22e450e8a010c6e18d44eb89e511b611642408a110eb61cb434548db940218b44fb863513ca16b431c92db1239025604c809b012a28449f8838707ea0e344c24095940227b445b8639123a223c43d896f27da27dc3b493db142e280446d80950c6e18d44eb89e50a2a16b431486fd03de19a434186850d1600cc22c817382e617329f8ca010c7224749f689f712de1d9446d80950c6e18d44eb89e50b5a12042e6873f02e6058c9f7c67b0cf200ca4f6ca1d12de4fb44fb86550ebe27b24b7c96f13ee4fb63168a0092df25bc50b8a010c6e18d44eb89e50a2a26962d6862292df28044d2809901361ba431b86390c6a275c48e89e50b5a188c312851103e226148dd83f512de0e1c3a9873f02ea17341d4869705261a1a959d2b308594fae0ba83a8a7d30dbc19253e786121bfa9f2c1cf04394f8e1c683fca7c30a3c18853db813a026c9ed53df8eb622e444853dd8ee60ffa9edc66d0de54f663a88776a7af0194423928b249a4f56947800b05a14f4e04e855510ed4f4622284d7097520de355887f106d4f3e1f68418a79b1e8442053cb894a4c3404153c98ad608ec2f9861d0cc14f1e120812324e14f1603185d7115e) (q (ReplayFast.packedGroup 6 0xaec9d293ff12013ff6309822900da01bc7f3805f0f261f043e7867103c63ff47e787750c3e403c803834f27a5433e036806f1fce005c011807f25b20bac7f18ff1211f1a6419882baa0df025c01b80ad0f461e7c3cb927910ee01fc16181889f6709844d54a139e6213142bf857714321cc49a586090b7e07540d384cd01de03840378021002e00e40958921219e46842e289d91f66284c10082030186423c29c862303f1284e036806f224a00e407881510f7a1e6496c932921fe4ad48b049d9841a542a490c7311e6213142be857f0aee2864a89934b0c1216fc0ea81a701e603bc33085ad0b9a27642408a130c722482509c03900de005c011820102a21ef43cc807f27fe0aec3738a1312b20a8c8804f759eea41bc1048f7e9eeb08341018f74aa27073c9a554058f8206229a5cf311f5713143074f318e62133450c84c500de01ac79881a71f5643dca8a904f035a431a87bc0ef01c209f27d5cf31034e1cc450c80ef01c201ac7d5827d1f053eae0d781ad28093e0e037806b204e3cf60d58fda9e63173c39884cd143215cc2bb857f098a01bc036806b004a005c0118f3129f6180c79e848f1d2a413c88d81d50256431c44e87c324021e843cc92d9265243dc8ab8f8305753cf679e85cf099a01bc036806b23423a5482791a3223607542f485e10256431c44e92010f324b6487b869526953e0e18c833111263eaa79ec5cf098a01bc036806b1f063cf4893905d201a17a42f081d50256434444e92010f324b64880869726953e0e2e7806f00da01ac34981d51f0640d489290a51fce17a42f0803902561cfc44e87c3249e01ac037806d206a04ac0778021071a053c100820303ee41d27c1c6990d261a24037806b1f065014817803921f70a0c17492d921eb1e543f282aa9fdb233443b4f8383aa1a242e7806f00be544c7f683192a324b6487f90991fc617a42f0812b0e7e22743e187a11126546c7c190f527ea3c7404e90faaa3703c407783bf28395466037805f0f261e543e087e5031606340048003001e04ac43b8fe305860aa27f6c0f101c201bc7f6879325b23f8c994837d21d13fb6037805f00461f040c5818d001204ac09883b310ee3f3c7fe8347070a3fb2a89c1d501de01bc11a822f0452430c83790cf0bd21784a13873e940316ac50054fd8a2a1bf2798c57d039e23f2794c17511bd3c761d9834d24f51cc62be8577143201a40378f2d11ba01b4775806b1d5e15cc2bf84c501e603bc02f802529fa069c0e781d51d2e3b3409582292a32173c30486610c2616b42e6951324e64a3c3d687b507620ecc428886f1e3a1dd479887130e2a1ba433782cb0e6216943bf8505007e3ca473f85390a3d544e036806f00d2544c775551980d201bc0358eaf045204ac0368eeb24ee544e1a7834d1e621dd478e54fd80de286403480ef01c253f413e8ecca9fb13140378a1900d218440358eaf0afa53f40d4825d1d2e05d44905509817e151250cc57d14325462792c6a30dc92866a8485770afa276450c84c709961314a8d8603039e544c07980ef00d23c94a8ec5cd0b5a1982a8dca190afa15dc4ec84c50c1e16ac31c89212a264b6aa8bc28329ad544e24086e6943315f426384cb0ae615fc26280ef01c201a479e8f172a023c9ca8a8e9f0256546c50c94fd035209f4a744a1980d201b42658ef32a02237403781a70c0607544f794e9093e08a450c95130e9e1b5c1a69516aa3715f4a8cc63513cd545e3ba8f20aa2b073c2e58610aa2701a40368ef300be49cc3da83b310de3c8438a87751e7d54460ea827caa1f17143045461845e518276bc7751dad3a267398e8b1cde08147444e739ce639d41048eb69ce708341018e72aa13131c265857700d23c342e588d300d201ac7558e91025601b477285730afe15f402f950d1442542447e876103b223041288833085a08d41d9834d24e5543607780e1034e09f47ea550b815a4d5c0a848d380d2025c04e88d31cf614e478848d7a4ee235c30188caaa1326642be89aaaa0f01a478b550580d23a7aa81c013000a4f2aa80c06b00d23ad274ac06f1d2a132c26690009d2b01bc0348e97098e3a527eac06b00d23f52a7bd4f7126905f60bf817d24b953fe26584cd22f146be3c9883f09453cf60378069235e132c79e54fd91ee53ee2be88fca9f34b643c982cd10ed4eee21b93baa20f01bc03680691dd643741769104a1bf01b40348eef21be0bb488354f793c60b1c4b354f592d627fc16389389fab3ef47ea8e9100d601a4a79c1a91d553f560358fbd00d23b1a7decfd5035a06bc7de4fd59faa06ac81054f185aa1f1c0c754ef835a42fa759c06b00d23acc76981a91d3953b61738f06a9d707c410e54e980d23b527e2c1ad035e3f12a5fd4bf1da9539e036806b083a0e4c1f154e580de01ac03490431e1e06b485d50e585d60ba487253f1856a4fc41d254e380da01ac1c583dea9c301ac03490451e2606b485e54df8cea1b52919c06f00d23c3c17490ee8e9301bc0348f0f05d6452a398c7490e6248caa6ec0f301c2165aa6dc799108a132c25180070101536637c86fb0d9d10561158414a9af0d04937477b8ef60b42915c22f046248aaa6ad2290859534e39c873d053d534618b94cf87260ffaa66c28329970d3c16852f7a5ee216a9a8c04f26a1532641e8852a98f47e425e54c58ada) (ReplayFast.packedGroup 6 0x1a4749ce931e4e131c2cb8f389d27131403495151e2d3a3626280f301c2132c74690cf0b2e463a746c4cb098a03cc070806d1d1a54542e588670b2e24e488882e921e13a3626584c501e6038403785971f661cc60e78e928bd31164037806d116e22f443d884b1266134c36c873f0e320e1c5058a05115615e433689d1090227ea2f0c5a70bc217a4262806f00d218440e78f0f29fe1cc22f4c5e90b4e05f40b78e928bd3169c2f085e88e5f131437345e980de01a42628f0f1e5e04d61d181348bc305f42d385cb098a01bc0369515221e461c43392331271169e0be84c500de01b40348025002e17847f38e971e62402474a900d0b4e123434c85e88b4f178403780691d2e05f4749817d0bc201bc0348e971e62402450788d9099a042c74a806d1fce017c0d3872f0c0612044f585a713f51cbe03780691d2e403474a806d1fce131443385e98bd23f8a2d3c7450eb622dc45a887b10ca1cbc2ee868f0b4a169c01d8283283e4b622f0c4c501e603842f084cb0dae17840be84c529ba3a3274ec2eb12713a3626284c909963a348014e9391ee01f449c4e8d9d1a1ea47f24e8d80da3fa42f4c2e9127117860be80691d3a46042f08a0f11b2069c2e7806d1d1a01ac7438e91098a017ca6e8e9b0a96180c8f88e8b0452043c78e94b91d2517862e785e10bd201a42628a0f1e623a6ca82854b29f653b479288d91d4227faa76c0ef01c201a408794eca9f701ac0348e8701de038411494ed84fa3a2a750c069051601b4746806b1d0e017ca5c94ed1d420e1c4fc5181898a4604307428b80d201b474680f101c20d041c18e8e85130a2c14487849d273a4c75054eda51e4a2c2558011088210fc94e83b7269552e6353834f251e4a2c2558011088210fc94e83b707624d2e3ad93238f0a22d28c0c0691d2246040ea8e8a9d271dd4749518180d601a4743822900da3a3474e817d098a03cc077806f00be23644f58661141e182424f85d30bb6126c2d689ff0b9a1d3ca6e8e9b2a0a043c3ad88b710f624cc39f86d9070e1dd44558e9305160d341d993229267116433486930d1627ea0bec4c501e60384034857f126605f42cb8e9aa2ff21149459201251e00240c54edd898a165a0bed17f0afe24cc0be84c501e60384034859707463b728bfc57f1266131407980e100d245c62cb8f12a2c321a438a51378ec223fa0bec933098a03cc070859702f9440633a869ca1ff01b40348ee52a2a3ba287cd4ed1de53ca63b084d30d53213445f417d80d215fc78982a1098a545479c81358dce1b9433a869e82670d0402f87ad0f66535c3be924d0d521a940998135059e1e140be88b50eb623fa499c57f098a01b40358f29126654540e790f92202132489b94dd223a43fc8295137aa2a449607980e10b2e420c8645101839e03cc070806f2202165c84190cca20303cc070806f00da01ac2cb912320b243fe17481ad11c143e649984c51e5215fc87c84c9074603cc070806f0b2e43f287cc933098a3ca4a8a857f21f224cc1d18f28a1f303cc070859721f143ee42887eea1eb19ac34550ef869a4be2867c4c501e60384a8a90ef0992433a877c06f29ba46b2867c597234d41be2629514926715fc26280f301c224cc36bc59720251b4e36b87330da524ce2bf84c501e6038403789330b2e4022499c57f098a1324a6e900320de24cc373508381de0384a88493380da3fa424086991fca0ba431b8932a0df131426494dd200601b47f488671fca0ba44904f298afe131407980e11e52165c7fc4f298afe3ca40e4905b898a01bc30885cb201753747d94f29898a01ac79481a729ca132430885cb1f3f41040d690b89e5313148058f9f0c2218e4794500b898a18242e5900aa01f45fc2649186a01703cc07084c500de15fc7fec5971f67460c264917a9f3f15fc262806d004a005c301873109923cc488890bd22f6463c083848f10ce1a24878803b21f53cc626294dc90cf009400b8866924318d449a473181e603840378597230515fe262806f00da01a401280170afe28643988f0f221e53fc8c389211fee172c308848f034e1a2434c8a13a46643bc01d92d9050643d2490c73100de28640348f0f29fe01ac821806d221e15cc2bb857f0afa1314077814d035600e409589210f261e543cd87c10f42493c409867122e2284c7cf8f311f660764a5c82150402420c0a8822f0b7e062c2e786089f672864034806f0e623c3c0359043035653ea798c06b00de410c09580691e1e00e40d5814d00da443c070805f002e452c3a4834106f20c6406280c10a7208048c08151013a16fc43b8611045e076410a9082942701a40378f0f007203bc01180ad112608041068209063242ec8418385297244dc18e914a924301a40378f0f00d6410c0d5918700da443c96c90ef0f531a643734731943215cc2bb857f0ae203cc077806f00da01ac012801700461cc42668f312a264d2c0d387a920ba3efc827903520b619844908613002204b480c861f20ae1414429879725b24ca4817903b0d320aec9d283310a811ea6798857d0afe15dc50c87312a264d2c0ea81a70ae603cc077806f14263a54805900d1fb619843098fb31ffa004400181311f9e187c803850510a6215c3cb87a9219e02b47aa4ffd80de3f6c114806d1fce017c0128017004641bc7aa8ffd25b2433c7f180770d32)))) (q (q (ReplayFast.packedGroup 6 0x15d478188d906821ec275ec10f00d201bc0358eaf045204ac0d4818b24f21f7c3e1929100da3bac077802101360d1c1439277258215cc1f4826903ee080c75e4edb81c2005c060831900da01bc0348eeb1d5a0cb476d8f0305ce0d04086837893b308344ec4ead81c2005c19780c09d37026c143877c9d2f00fc4ecc10101591f7610687dc8bc300fc08089d889a3131407980e10b2e13422ecc7390b99160645e875a89a301a40378f2b01ba3c3c2c0806b1d5e075476685e10cc617642e7814d098a182450784d108b23a5c505857913a2173439a87390b5a1b9c079806f00da009490b85250dca1aa638c86d88bc301bc03485cf01ba053426280f301de3cb42bf86610c12283c2d687450b9a1164268c75b0d5213422c0c5cf1f5505f630781358b56173206ec0f301c213142cb813501ba01bc034817d1e1e3c342638f1282fb037409a85e102fa190c262806f00d6073c2c04e9980de01a47658ed1098e3b3274bc06f00d23cbc79384c71e713a562638eee9cfb3a042638e7c9d1b3c042638f049d0f01ac0348ead098e3ac22f0c0691d2a3a6a09acf311d0e13342f080dd098a01bc8c19009026a46b2745c3b31135160630885810c1d3a1e2f080dd02fa01bc8bc90011e6201bc8cf81cf00d6413c87b85a70cc606b447b47e7909623fc36bc8bd0ec117862f084cb09920374262806b0dae44940d694dd20a51b5e262806f2015178626580dd098a03cc070806f1ffa131406e84c909961b5c0e785e08daf131406e84c9099603cc07085972006037426484cb01e60384262817d0fce175c2cb91a70c8623cc746806f00d61d542ff85c70dae1e3447f47e781e60384035859720a51b5e0e7860d11e20e7c8f387550b86166c39f45e1a9ba400a2c0c5c71fed04ce07980e10b21037626280f301c2009400b80dd0266122c2e585810bc2132c2c890128bc301a42628025002e122c2e58e9e8b03131401280170266122c2e5848d01ba17840be80f301c201ac03486990b02180c0ea85910dae3a1c74592331d351b5e036806b09963f047f48fe50bae533a2c0c4c50c1e05f4321806f00d6131401280170266122c2e285ff0e6e172c2468699075104ce26285e12a2a04ca165c06d00d23bbc0878ec285174e14422413385160374262817d00d604cc2eb94dd1f8104ce145817d01ba155c262806d00d6160436b94dd1f823fa411b87e71eb214e4808843d14263fcc04e834105d6042402f937f251e069c03a928b026612ac00782cb25391f9e26294dd0a4e1f9c5098ff28fcf03fc01b806d1fd2017c00b802305d60d0477087c51fca0c6434c82ba8daf03cc07086d68b0301a4a6e8e9a851705f406e85570bc21314035806909963a1c2eb87e709020a2c3318e96851701a474c8481051601ac74382370a4e131402f85810f06043c74bd1f11d151e0e3c185868b03160474b4e99812e027473785391d313a5e034828b00d63a1c11b805f29da1ed23f3c0dd099601a43978e9e81bb17840be80ef01c201bc798906f2012037433195111fb5037603780691d2e4034a7d806b1f7e08dc2a6810b00da3f9c262805f01ba538494787e70dce1a2434c8fe300760ba414182aa81bb01bc0348e97201a53ec2a6806b1f7e01b47f384c5004a005ca7f8fdb01ba123434c88d91fc60ba446440dd80de01ac7df80691d2e06b4a7d8237021601b47f3864300be149c06e8f550a72401c311945d0b5a1e4c43392d91fc50376037806b1f7e01a474b81ad29f608dc2a6810b00be025c01b87c501ba3fc2a7fc61300de01a474b94fb00d63efc11b854d0216131402f81d529fe1ed4436864b0b9e183aa7fc0e100de005c04b809d01323d548038fcf042a14e406154fb80da01bc7f383411fe3284c7f854e181e601bc04b809d1eaa52f4803506fa0de1782a5cc2f523751e363c68760a3cf01bc03587390e6617fa7fbc7510bfd1786798806f00d217842e58e911fee132c7fc45e180d205f4262806d00d6017c2f0855729723fe47899045222208dc2eb918f10ce479c87894e1217a00ec174810700fe1e4c41f87c1031a2274004801129f212aaa5cc17d0bc2131403484cb1d22479c763810f0cc601a48f38ec700d63aac2eb8237004a005c245852711a6155ca5c54ed90da193aa5cc06900d63aac0368ee500be184450781a729723c7478c876b1e151786262806f1fee460c8f3806900de3c3ca7285e12175533e1748936a6ff0424175834110ee49dc3c9800300fd48ce33185d713d54606143926ea2e30d1c94350ff85d24dfa867c98f06de279a82dc36905d6441a770c34105060c843e280af093a1e8c95182d09d430b9ca6b4e9380da01a41a0833f1dc1284e07880e107051cc60f894ce8d271d4ca7345e1804a005c262848f0d12041c037806d0996461c88788671425169e86384cb219105f62d3817d0bc21a4c4ff849f13d63a4c265873120b6180c4ef863d02ce2462749c5e10b4e131407980e100d23a4c3498e8d898a1b92349c5e102fa23642d384c501e60384037806d00d601a402f8025002e3a3475090cf08b254542e590ff1e2a3aac30491e70c22123c2e787551d8e069c349859714161b6478985810a963c743ba8f0aa19f05f42d385e11d1a131407980e100d2433c78684c722e1433e0be85a70bc23a8426281349d433a3426280f301c2) (q (ReplayFast.packedGroup 6 0x3af2499c06909a2131406e806b1d5604ac7988f1304aa131c786879f0f86493c3a49507004a005c245848d0b7e1a6476c804312e9234e3cf87c3249e134403482551e623c4c2638f0d01ba01ac755812b098a025c00088d31cf6149c2d047eb80d201ac755806d1dca009400b8341022249dc46b88d30a4e122a1dbc4d100d209547988f13098e3c34a83806d1dca01bc0358f1514320edc4b583d90eea1dcc78c83df0d4e1cec36c89fe876f283c0348f1500d63aac0368ee500de0ecc1db8f0b0eb622dc3ba877310f63c6435389ff12661b623cfc4d100d209547988f13098e3c34a8380dd00d63aac095806d1dca01bc3388f0b0b4a3c5450c8a0f0eea1dcc78c86a713fe1b6439d893307be21c44b588bd076e1d6a3a4c4d100d23cc478980dd00d605340ec8eeb1d8d0b2601f8097025608a44ec81010f461e7c93c877f10ee0b240c444d189a2041c08480ff04aa132c2628a13229a3e543a490ae8f7f03840128017091a03142d0868906321efc3f582a889a3095426584c500de01b42688f311f6644448c792d90f5243c2465c5350b2115d6195837c89a3095426580dd0072131407980f101c201bc036806b00be008c3c98795106a1e84268900f222a41248c7812b0b22149c29a853b23163e8c2a8843d0a0e02bc74d86e906320c4489d44d18f2a13442ba8f311196037412a84cb00d6411409584c5249e1e8401c8025002e3a742458ebd8b7e25d64ba81509d3b149c29c8fa1015a25d6100827e9197037412a84cb00d64114095806d22221e549278793007213148c4809d087a519c75690f08aeb3cc403480dd029a01ac0ec88cb0f261f043ca8255099600e4036805f217a411488888a9045204ac0c58497093615d43be45a5846e175c0c54575859221da268c2550992132c798917a84ab13442d2806f098a03740359043035653748c1810b00da443c02f8255230a08dc2a68a13229615d41a093291fda1e4a12ac5a500de131412a806b208653748c1806d221e190c2bf8a0f1d3a25d420383b307b225aa4bac251133225d42184e9d89a201bc2d284c529ba460c321857f00da3a7488745a181c2009400b80c3091608042d04ead90ce16fc0aa474981e64d2236ec321015519ce50b84268b4b420c12a417d83aa05f48f84587875a0f9a281c36f086509be8d184cd23590956037825504de284c858426f81ba01bc0358255204e04ac03690a5029a13447c180ef00424ca41a087930ffa1f0433890c304de08042818f7f1eea516c0fb90ab07d2506a281c0dd09a20954037826f040205347c1806d214a4ca43c987950fca498c1a082eb00721314070801701824344036806f214a140c84c832f21563c94943450386320a0c15482d10d121a8c36e426f80de01ac813812b029a3e0c03692972149095606e84d100721314037806d00d6041c0d78f3104aa284c28180d701b208a4115903520b240ec2668edb26520bac827905d0f261e543cc879d24c6493c3f287e110ba09bc2c385bf02a2003c09782cf12d2283a2c3c06b00de01b481a8025002e219c245848f205e149c34482830b0e0dbc154450389a203740d784c500de01b403585a5224641648af85032651169626880dd035e041c01c84c500de01b403584cd1db609a43ef87970f7601fc75e8673265240d488d85a5224d19ce037806b22ae458c81d85a590ce04ac2d0c5bf02a115d6037806d0e92443a281c12b035e00e4221c7930f2a1f04927889d02a2173c196c5bf0c11095679884d101ba06bc08380ef01c201bc036806b0042005c100820d0406095489190591f62423411480c103ee0c641f48443252a0cb487e914125b20a0c1a392f08887008407781f707d201ac037905900da448c8af8f2b26520bac97c8793232e1ff4a2d94192281095606e820d040213440d7810700de0384036806b00be005c2668f01088640d47b1904f0186030429c83191426415c81d8f2b013a152499482eb0f261e6c43b881304aa0dda221c021040203bc06e84d1099a3c040fb820d00de1314070806d002e110c7c4911b224e030c0608a130a724414890809d0a92140c75683fb1d7a437488b83431191140e50987a90669110e11480dd0256080401084d1099a3c04101820d035e041c01c806f00be15d45098f971e564ca4175889b25f21e4c3ca83b707623e943e0945b113a3e3c04d85a11d3621dc2d285030ce6110a2bac4d101ba284c2ba8f2b01c2005c06180ef004207e40fb83e9099a01bc29c861f2342198c2a688d91e1d15d679580ef004208a40fb83e9035e041c0378f2d1e1e15cc2ba8a0a9e5b026c04e913f22ba0fec17592f923293cae037802106820d341a3915328b644c2787c0e1002e030418c8229025606bc083803900de017c43b87ad24e61e4c948807f26523af415f8ead258244c2780c203040206bc083806f01c201b4035805f002e3dd483a90192112030c11485392116284c04e854920fa4ca41a0926a9df33b6c48c4eeb9db623da770d2c526513af682d806f220e0ba48744e7f81e203841be44d180d201bc0358eaf01ba3c3c26890831d9a08a409581a9031649e43ef84c529ba3cac0878edb04d208041068ebd1cfd3b6e331857e9d7b043c034806f00d63abc114812b0352062c3e48813240201b477580e100be005c06083191d7a3be476d832d0afa) (ReplayFast.packedGroup 6 0x37412a80af088604cc0a884c51db627ac24f85db0ba6182424d825501ba02bc22182670266054476d8a0f0eb6230441988b7103a17144ff88d9021e08a42a5857108b2069c095805f13a2485c4fd83f3065a1e0c2d087bf04da511c1b99516865b283c3ad806906820d3c1968f090d6a17a21f9c0dd04aa02bc221813302a23b6c4e888d903aa069c095814d00be0da43df874f07e63be49ff8e7e87e70d1c1a6820307e625fca73896b058624e23dfc10f0452152c2d0927304da0ecc21547498b2e3b420a8cf3102a10b26309866082a307540348ed102a2284c7824151845201a47998551013a01b477781a70256017c0868341092e49cc2eb83b31e6e1db478f413384ce110c05781d5034e03740958255029a131407980e100da01a4012801702660b24245851d0b7e180c3a48eef1da208a45098f0502a20d040868e810186087430f8f370aae175c46b474984aa1d244e889cd0bae15fa3a4c577093715e45054151807e184c0958ed1045208340a887b70f821f3c2d281e31e6e187c75f42c99426099c29c84c50266110c05781d500d20b2404b8e811cea3b6c46c42c984ce14e429384c50266110c05781d5034e095406e814d01de01a4010849b1da23b1473a854b29d204441648237045e3b4c75b861f044607e2164c03f00d201b476183410256131402f82c90f8a493c1908ead1d81126e13385390a4e13140998443015e07540d380dd02560954077806d00d2017c010822909363a0473b8e790a96043c76d8341092e16842eb82691d06080473985a78c3e07e224dc2290886069c06e812b04aa01b4034805f007e08340808e970fba1e8476d82c91dde0d0478241338a6a04ca24bc229021a49da133cf3104cd0cb603680691e0e0d0477942c98f86126c3d6426784aa110c24b806914263a341a080af03aa3a640868229034e0374095805f0592099c76d826d119e1682133c4970682075474c810d0452069c09580ef00d20084196867107661f2493c88270fbe105413383e90402080c0fb8ebe865b01a47918045086e075474c8497034e3c7c114812b00d2017c46785a104ce1efc3a48efb1d361eb2164c0690886284c12a8e8d015e075474c8429059215642a585571e76169c78f42c980d2110c50982551d1a02bc0ea8e9908520b2473e84970682043411481a701ba03bc070805f0042005c19684c71db63c6c3f582690402080c0608ebb063207dca2d83e91dee0a1c449d2c1100a51aa3f5c229025601a402f87df0b4249e404d809911523bdc75d879f875a500a196c1d51d3210a424b8341021a08a40d3812b098a01a402f8f231e3e10dc022879f0f5a3a6c77d832d0f7f01a401082010406516c75f479f91ba0dcc466432d825649dc43b85cf0f6e0cb2164c2550886125c0348a131d1a0d0405781d51d32043411481a701ba04ac02f8097007e08342d0826904ce3b6c2148f231e3e10dc3a4887705921edc22e81508e9301a42ac85571e76169e3ba8f368b431f7c3ed927910ee126e24d818a8933480c255449780da01a474a8ee888873cc4221432d865a0542221c2550996132406e8039015e07540d384c500da169c0838443093244bc88e849700fe284c3d490de892f132c264806d223a00e409584c501e603bc3c987950f8220d492785a5113a168489685cf092e126c29385390cc244a430985048933041c26484cb00be1d2424c87bf0f3e284c8ac47bfa5b21efa3cfc05f0e921314265803902561e4c3ca87c1249e22742d084970a72284c8b390eb013a519a24cc05f0e92132c24c9169066239fa3a4c229020e04ac99482eb06821e4c3cb87c124c6227424f849b27a9126611481070992132c095805f0932284c8ac932905d60d043c98797119a4a3c3e0849b1139126608384c5099600e4095805f004a005c75686990f6e1ef4509848d0f821e6429c807f2652459c04e84988887131426484cb007204ac03684430e923eb47c58fb71d5a1ef43cc8a1326523e623a4c4cb099204ac262806d0e9244bc3cf911c8e93083404b8107007204ac02f874900fe4cf424cc229020e00e409588a9113a0b0c15f849709364972221c12b0886041c265806d1f163e1417492d90f261f0493185a5113a19c47da849f1f4e53343ba8fb88887041c26284cb007204ac10684990fd6110c03f47eb9426437a24cc107099600e4095805f09321d2499487bf942643aa3a4c20d007204ac9644499812e12622d3c4c50992132c01c812b00de01b402f85a7214e43543a48f81012e03fc3cf909b09330a0c24c92d9092e507a3cfc0ff0072009400b80230d323ab424682bb0f76149c18c87a311251d2603690a700721d2484d8ead0f7a284c3cc932921651d2603690a70072017c17482830f7e14e450990d32166027421e941f2651126614182e9012e03fc96c87930f82498ca33818b0932035c16844d18b7a1cfa1dbc63926aa1f0a057c0af01ba0534a8640af84aa0374262806b00d2005c01184d11d5604ac7988f13098e152ca838f0d076e08dc2eb87eb1dfe02bc01f80431cf6423c76c40af9266149c469806909a2131406e806b1d5604ac7988f1304aa152c2638f0d076e08dc2eb87eb1dfe1e7c3e1924f0f421d24a83806d1dca03c4070805f12ea219c76c82830efa10f478885391cf6041496780ae92eb01a40358eab0256))) (q (ReplayFast.packedGroup 6 0x11342b2851e9f17114c0a491f90a493e263a8873e9f0b15742cb4f0b81ca039c7854f8384c2096c55d4f7f8eaa1b627b3c5250aba151276dcedb16653d8e1308a3482e7120c0b94f3b88123b9a79bc0431395262e021898a9e6700b4017831701f21492798c11f011d3cb601688189e5711dca84458d8b1a03ea794c5b500653c96963875a9e4709c407d4f1f88aa149278cc41d1e313c6e337874326953c663a987769e231d3c33a86d89e1f1d3c36c4f0b862e00c42924f098e864f7ca3f4f0588ee488a780c3dd1df7090c0a081f89df30a8434f47c580ce1f1277bd14d215e198c8a74ef580660e6c778c5b70e7d3bbe2db819913ed3bb601180f1062d3bae147869e9dd3163423c85449dcf4acc8e042b7890a0adc34f4ee380c649ea770c35307053b6e12e8a8a921b010c48649b5808626d2767c4f51d9d3b5e14a835b062d3b3e26e86d29d93137c36c86de9d7f09846d04ebd847609ea3d2c3430f493aee02d93a49d73092c9d147ff84621ffa75bc10b29b50dee088837a9d6308dc9e24ead86924f3a3c3c10b0f0d177e3a285de84df15c41374e9b80ca3a6a755c23329690a9e01d82a69d4b1564a314ea3824a514a750c35728b13a7601f93c085f30d2417c48c5821a2312461c555118522ee2a888ba91630d2c45848af80ce22ba456c1af11592d3e14b8b4e8fd7016c3f5472f8a921cba2ccc1d30b31169e12385a69d330d648ed4e9786c650c274ac11d26dd3a4e08e88a6919f091c46743b78d660eda746c167290d3a1e024949e9d07091c9d64e818dee486a73fc35b238d1486290851f0b5a111c2e64277838209da73ec6a70ef539ee0f886269cf315ac2f393d09cef0a3416e4e7590fa1a32739c2a327f939c61aa82e29087210c000800d27712d3e1e082e094330a3417049ef90ee003425149eb8cee1a724ecc72b28721d824e8c73d07bd273692a808092ff0e341ff4975886e129a4a9c31b2585253e2b4835f0df21c8a3bdd5030ef524ce14394a8923319549fd48f78c5e23da2efc59d0bbd23de31e863b169d09be265826e91bb1d5c33a86ce91af04741c148d388060cac90845a19f5e3c9c01b85a0919f0524a5b48a985060d34167486782264ed23f5c32b0d321fa614782ba8fcf16b431247dd848e4fe23dfc73f08961e8634080328e9311149a7472f887214a428246dd8d6e53122f4c11f09f202322d2c2952431168607f942b00fd166608d93788b230504955457f8d06144c37e44d3824209f224dc039021201fa221c0a500d60f5c1e8923d0e7e115401943f386120cd21dbc7330e7248f4196c35505bd0b2e02784f301190aa608e937884ab024c04880e70267007c25d40dd8e8619aca49875a815f1a9ca65404380d601a402180af04aa037409990831d4504ce26280f301c2165c265806b210640a206ec06b0086095406e84c500da0cb401c84cb035e0aa4293813329ba40dc7b38a1313b23b8481e41338552131407980e10b2e06bc08384cb00d601b402f8133206e14e4509905f207a02742a8834126521e4c43b822b045a412c3b69060855313140d78107099600e403580f301c201b401280170b2204cc81b9063091a1a2434c8a13206240f4174828325b21e543d087e505960aa49898f66865b0374021806b00d20cb4738820d04a2053426280f301c2088c77c85971d610cb6034804300d6095406e8f3102663ac476d8a131d520edc196820f12310edea80806900d601b475384c5004a005c24686991d4a0b9c49c432d80d2010c0358f311d62284c7548edb017e254c505836d12710b2e10686dc84db0e2c1d4413380d63a1c26484cb20a5010e021813301ba13143078611029a04d2021c13301ba1164021826d035223fc794813301ba09b40d482290256131401c860f0c22173c2df818b0f86493c0aa426d82660374021832d04da116416587e709a50b2e06e803901ba09540998043065a09b426282cb0b3244da196d083015d0b2e09588f70c22199c2df83b70b4909b626280f301c201a40d58748808704cc06e804303523baa0a8c2831d41010e12a84cb098a04cc06e812b015e05340348151210653a473a8a130c1e184476285bf00862804373404380d201b476180e1004a005c24680c501861a2434c831904023b04021828305ce0aa43f487bd02ad099e3f782d082a30954057813302a2099c240908309961cbca74426784aa02bc2659083002e1314012848d014e01a4a74869914263b0419d8ec50642254c2bb894e82a31314308413384aa03740578443026605442a5857103aa01b4034826705963b0c7768edb013a09b45098ee284db01a403681d51d8608a40d3812b004209b40c5927724f20d0c74987df1dce09a4100820328b63ae2136c06900da075476181a70bae3bc41368343068a3b9c3ba8ef484db08a4095806d00d2017c2d0826d08521db4773426784aa0374057844304ce04cc0a8854b03aa069c095805f065a173c30183f30452043c76d818b11b2283c93c8f1d24ee1f7c1a0898304d90fce262854b025601a402f8ecf29d2027421e886714263b047628043050604441a0801524ee212411b823528ca3b4c76b8ec8865b095406e80af088604cc0a8832d07e615fc2be85d713dd0fce13384c5015e0754221825529d218242e289eb141e127c2ed85d30eb627fc3a785e8865b) (q (ReplayFast.packedGroup 6 0xdbc800541f903e4b0c4ef926b1c55277e31a89dea2530a8470a46d790e21b5a4efd129103e4b0c31689dea1fb22e487e51c58546385670a876091270cfc4495129903e4b0c913488d85d6223270ad1c51329207e70a89f3103e0e34a0f860b1d1a059c89483a9054251247f654678c5e360aa0fce1513e649aa70ac81f1c5638543a28e270cda31c47f48bf8a1670754111481f8c6a27cc1c6860b1d1a059c1d482a1244e507c3a3881f10f62654859546382ce0f9aa2cc46308c2369aa29c07d05e151063d8885f0c9550e61518c0690fb0dac43e90fca8632fb43188c06a85702ec1114e1786de385aa0fc63519ad506e31a900aa833198c8b954138cda1bc29a4d34913294f56a369060a69320344414e1f8c6a18b470f52c78c6a18b470c4e4786de46f4723842a90fb21f44ca4c9786e6325a94bc66f0e961c24355c2c70d5506e60dc81bf043949ee32c850d0c4d48d62b386608b1b162c2c6490983e2242290dc44b0919313e62782a3179d462e9c584c2a23b00c488e50c386c61e9a775c9190c1527664ec89f383e20e3490891fb0752059c86f83e693b33bac4ec89f318df430c71349d99dd627cc4ec862d1c42277e70f8c6f1ae22fdc1b793df0ec2199496349d9a7aa3bac4f989df1ae631c41c6921b252e462c714836f1c5649ec1d4869f08e21d844ec88bd118215c43c588330e5210ac3838709080e38944bf9235042e3c449048540a4f74f5477589df24f635cc6388e2b1c520e3415092110d32504c5fc4e478f1620c24f9c62f0c6a4f541c6921b252e27cc8c5941b1c8e50649a4541b8b3616747c48e38a8334f544f9927b18fe360c7238e45071a0a849088699180e504e9ef87610ae222e42a28217085d4d261c683a90d3e05349a453fd87ce0e9a9f2c5b523954f7e1b989d8a7ab3bac6f753cf86de0db45e653c585e64f8a9e0c5b51f114ed6a1c872aa75b16d439f53a58af64e8e1b689d8a4f70e3493d81ed271e486c8c5869b0d3a11c48e5538f82e20ae41d4538586de1ca29b7c1d527c94d5631d8e00a6970dbc1b68bd0a69311643c653258ace147a97cc67525f143ae0ed90ea9f2f3e5c989c36305b94be625a8f969c2f09942194def9bde385a978c21d044204540624e179c2e18dc3168dde9c2f37843188e16a4f749ec908869ca59319d4a0952c59b4618dc6d94327814e0c9a8c5c67b0cf2462a961c65528814ace3a38743195d4a5e00f80bb090a3d9a943c36d06451e363c685c2a4f71cec33d9060a4d718d43178e46a4bb0dac2154fcb813e029406f80ed1f9523b602188eca23b00b42de911ca46b01b42d29233a2b20ff2913c62d1c41486e050802920c14866091923aa2bb0d341d981ab02124c92775ceeb090e11cc240838d02ea0e9c8a983a905624574841918aa40705a4913946f04413bae1c68175074e17348a983a90b5e16c42d682b10572484401991f91dd60f9c7c580e12106181c2cb8223242e03128e3c66f0e121bc2845d08b0b99468689b83ff233f08fc10e440187fe10040519158a32f02840518400a32b16ac7c4518ba2b200cc0f69060a30b437c0f690df20de07a40cf516781ce19828aed15304460874a3781ed01c200ca8acc399073600ca8a9c0a1271d329e3a38745194d450613e821ea27f03e40738380953b18dc3168a9ca26f0874110811504f944c631b862d19993d9e7b385429dd70e4c20e875321be0ff40f4913106223bac14d5131883a0e4c1fe906f01f20d7c78c85eb0cc144b61b7842aa2531d143a38ce4a0df0e4c20e875320de0f8a892c3931e3210743a9912387fa3a0439f4eeb8e7a1ce420e8eeb07f94486223851ea23b0e6433d873ea23719ec33a94c6a22f1b54368910f8ada12ea882cceb0c62333a87ec80b105e10ac219840704a20ff411182f321e3029c192442f86de202c41791b706520bcc05383fd0446101c128842ea1d7094410e50df872610741ff50dd872610741fe50c38c6a42ce3168e1ca1571d3c3df4b578c7218dc5ab4523888e148a847c19d0bfd37d631b862d1be92de631c862d16f137c631b862d1be1423684686310c5a380a846ce470c6e37e2845c1690c1d42263ab907d8d021cfa83ad0751c8e18cc5c350758c5a18e45be506f8b4a0ff2830c40307fe0d74188505b98a218b46275059a0b235943188d82a0b318b431b8d62a0af37ec3188e3ea0a72cbc3168b30a09f0e4ca48504b88b21732821c4591fed40f66c98639167540de3aa873ea05f40bc5ad8637170d40be31f86391c052d4e81786370c722d4a81ad0351aca18fc59850358c6e18e459550318c7e2b82817cdfb0c7e2dfa80cc5ad00b6015c2e64e1b9c3618c46f2500f9c4631c47398bf899af335c3168cd8a01731bc3168c70a00f401c316863316bd401e70b863916b940063c4875a9ffb0e4c2024ff7a88a52225b9c63d16e53fce2eb92769fe318bc31d8df09fdb18bc31a8e4296e718bc31a8b729fd30a8c3ae4def8c5e18ec31a8dee9fcf3d542eb8f5a9fcb05447a44fe38b3a1e127e0c63516153efe33587430eb9236e350869d090a236a7dcc40724693ed63ab83de9f67188439f4faf80a6031a7d6c45329592d465a88fad169a18dc5af4fad8c7218fc6f04b518c7618d431e8b509f57014c0614fa786d20cd27d2c4550d0d3e662dd81f50c493e5e3aa86ce9f1f) (ReplayFast.packedGroup 6 0x1b7c884559f80de01b433e8f0eab3b1d1c1d689992b2e01bc036806928921c2415089ff1db23c3c1f3873b039e0ea2acdc06f00da01ac3ab959b0db21cec1f184070ec22304419899906e610aaacdc7072b332664acbc76106e650eaacac47b2445564e3659506ab230f941d3437b868a0dea756c2311d5954f60d4953ca00f02fc2a14b7396e6401a751c4df1d453a760808e9ca89b00c4a2654f980ca53e2ac7c39907f93c760328f1ca4e7018c939522b844e48aa9dec22b277945fe031917ea5131a9ca32928905a556363539275015d54f6114953cab17133401e8080a7731fcc3cc807f000a0b4275bc1ad1d6e132c900889d0022000c9dc546181325182ac4c04d245d485602c921502f1561e025808ca76b4ed43ad5585a7be2eca245c0590915560e09192acab030a84348557f86b2515aabec04f012155ee37f8e7f0db14506050809f228155e604f80a50a8555de05080a50c5155d61ca951eaae7102421554f3a2b200cc0ad81ed0b6e53caab8c113018955be33c84730d35556607182732ab11e9608187a49d5306bc0d48ea8aadb1f443ca46c98d921cfa962d2c50c6a18ec6d34163a2b2058a8aac48722a955ae2d685b11031058e8df8163006555a633d82af0d39559e11d8818aacb0e5c40c5563806607b420055618b6a115aa79c19302954eb63ac93ac90530ae44145415871650527dec2f506453a467de8ec729e63a423dfc5ab0f7d557e18d842aaabb11cc2d785ccaab7556c69b86311a3d556e31686371a3954fe147953e9de31d547784e039c0638ac31b8dea9c0718d431d8e029e5b3cb4187514181be03a48a055599032087aaa0c0a52a8148de0b39236aaaf09341ff555583da05841105553989a18d4628555181be03ac1be554f82c207bc11054b783de52daa47c5b3291d55361a983590dfd552e121819ea4b303d492c5549851e0c52aa3c38d074d551612181410339550e1228818aa83111c019553f81f20c3aa9ec12b031554ee1ae8316aa731bac17d553788a61472a9ac3df07b609240cf53e5aa56547c9f2553386c20b7aa98c56b097954be0f3821d047a052aa96c5d728c154ae1c5948ea833144429e4ef79dee10a4a0c55298b7607bca9393250c51549e31186250a3e07bc8fc51a183d618920b1c16303da052c10e81c1234120a68e59505105154963ab83950e7d5386a82873e905305841d346f190521bc2872c4452a09436e13292bc9db3538476c90e521b5548e1ef9521828a1cfaa8fc7591de1546e34e873b0cf219ec1d4951982c200caa82c38f072200ca8aac4732a090e561ca9154a5ab015496a551787861cfaa89c5f12a07179439f54e1aa0653828aac397006544668aa8f2105d64462a86ceb50bae3cbaa85c043125d541e1b182dea6ff01949bf550582ea453aa67d4cf226d45d61d583a907160f9a8a7d48107520e3c0195113a08e444c8a78f1522ea3a2c85f550385da0b9c772550182ea0eaa138c1eb04e208728cecf1722a20bac88a516b8eb216dc1cb873ea1af45ac8ce842921ad53fe8608f17209245dc8a88e8b222953ee111822104e22062a76c2b5067553a605f8540a9cf059c1d554e1a206439477f484380ce210aa6ec19b13ed04f609e813f0e7d536e07380f704f93c8e1398f22a99f090410e54cb843e072411047ff850e1ffaa5bc5bb0c4952d61ac8382a95b0ad434f51858eaa1b424a5c04312951bce17986f2a1fb07c431446f389fe1bca729c445097d392e33686ee93e70ea4a3183a493bf0a8c8db481f88c6207a4ecc42103d20ffa40fc4611b5910be1c689df02ea0ea4150881f13e627646438e5b1cb2362c4af842e99c717fc604c4b50c2127ce1c689df13e6394c746918493e727cc4ef8e4b103e27643168c0899030ca412880a7044530260ba83a7295a36146408ce30eb643f460454ad8c060f9a725c81f13b20e344ef8175075248440f8862d1c95207e1c6881ea95318bc675549f8c6237faa49c7550e7e1e8633f87a0a8cf42240194c8383e20ffa43ec7471fd1207e43e8c8328ce322c40f81751826363c87e8760a8cf277c43e866d02ea0ea4150906ea87311bc2e6541f8b561734300912580b6123401882ba90fb320c4ef817507520a846478e63182e21f46c947bf8eaa1efa7f4c66d1fd141be36b868c9ca7180c8374c8393be18b47298175075248440f882a1224a3a34a0f8c831b0e302c67691c121fb0dac87e541f8c065124671c7450e8e338a892d06f1ceb05d49fe4e5382ea0ea490881f11ca618b47284e538cda05d41d4921103e20a843168d89190a394c73a842ea0df41bc8c285ab0bd6449293dc1a707cd3f8e7f18878a00316d433f90369c8b16d4a0a49df93b2207c4ef8e451c462764800912d8c5e38fa800cd8b071a27ec0f890df12fe100c678840708423b9c31d82511bf6087c93d80b5285139164ef89d9103e18d46ba8c73258e07c486f8cdb23822304419897f080e44b471649df903e276471789d90c6a396a40fd49313be207c9618e4518ff18bc63f4e45a926507c40f92c313be4004a338fed27c60bcc3178e4528724d22800d2c328ce107420390010c5e3912800c36f0c5e33ac3a39000a8cf4b0ca335349a69246daa49c9df1ae631c4713941f29264f8c1798e2906de2fe415193490645524e6b98407083a33643a38e2928db))))) (q (q (q (ReplayFast.packedGroup 6 0x20e423340158b5200527dcc01305a13e9e3c9807e95630a3c99d4aa7833a00b41724a9f8eae0f8a52bd1851efe12d437348f98cfa1bfa444c309061a0aea355c74b0d5520ae33e878d8e321bfa36bc3351f724f8a2c8c409237610ac1798fa685df0da4444426785de0f9c13342ef958220ac55d8a4711f21c3c17782a10546295c1c5917515862a240a683730b222ac43a2875b117a1e2c39585710dae2a9ca40817702ea51340198a2f211216b43198ab28daf2ac42ce878d08b2118c31e8a9f2a1228ba2c8ca4715820bbc5448ac3054245d447c870f0dae2a9c2c887072b2d1b5e1c59491290205dc3d045918dae099c4158abb0e9e57c455f948b152e12d4af385b30caa24643bb859113ed57c61c5867d291e579e3178ab28daf1b5c56142ef90562aec5238ac315123854560837310562aec35186d70d221a34396875b117a1fec3c582f105de1ca4395810b2b160d3c2a78793109e1c5a133c26715854d2617a93488b03114c30d852484cf1d3c47c870f04ce2afc33e87190dfe4efc2c08a6907161cfc229937b2462015c1478f6f827a00ca2c0c267157e1c6433e86ff15822a243a382f30eb622dc404881d237629e418491fb14ae0a848db42679ede20ac55d826714d244a49bd426794f220ac55d866d15821a8c2c0887129121a341508047074a2a241c4874708121d6c45b88b5118220744558815106646ec1f8843b13f6579c19f8287026e0dcc13345818e8e16027b7c82b157619b47b7887b0d1a0a848fd47dd8c521f7431155ef85360c42af6c7190d9d4d1600e9344abd3014406355e58bce47d2415ca4715862b04af4867522020a843a78761117a1fec3c595e505de1ca415e882aabd70e3c1d255e99582291caf28ac315821b6c3b088bd0f162a5caf48a9f0af21caaaf4d5e90cea1c3c47c86db2bd62a9c2d785b1239627b2af5c5bf0c2157a65618a47158219d43b088c110661d3c39f95e51512579e1c5838d14d255cc53c55e586e62a22abad575006555fe2b7957e9cf7145473d5557848e555a87cc74f0e321b42870c5b32a6d3c0e1638f029dbf438487c8edea1c3438417582e921d9438687082ed22113abe0308eaeabc30424af055e3973e0dcc63c55e1821a04447684eaf80c6019c757551589de5452ab8c06102120cfc3d852d7ab860bb496b54c98872141ca64846480930124ab853f780a64fdaa22d44529153ece7d984029ed708341018f6aabbf144422b50798136026483c4e7d8ab239f2aeec0ff0105576e115810f0f6957661af8316a3671d2c16389faa257157c2604791a37610243c8506da1e6454417391149efb44ac8d586a723653dce7b9820904063df27b9cf73041a41b27e7cfcf1ea93f1e7e38f489f9f3f6c1028fce9f8f3f1c1028fd09f1b0bac7c655c38076570aaebc03b0101575617593b8aba70b8c16f83cb2479574614d830ea73709141fd939aab9f1eec0ac500da026132c80655cd8ace52eaae5c2950d720b7aae4c6190c99571e14d8374a5af4b5c1bb55c58d661cfa80bc22b202d570e176807eab8300dc0404cbb8e8e1d1465d51218aba4482adfc1f72b7b006cade43f187120fc27ddc24703ed3aa612581a29d1f3eec7548e8e9f63153c2ac8fb0ab7b00bc24652b984524ae40c4538d823e4e32addcb811466099459a55b9852a0d6c16e55b79cee01340729260ab6b0d541c155b3a26e08f410e554b8282552aad8c11b04f956be2b2844d098556b6006801324dd56ae27786e4ab53111c9924e5d9bfa3904ad28e5cab4f156c38b43bd80c601941de42679d36099aad2c5150c51568e09c81a0ab430d8c171559f8492068aacec16f0755566e2a48584ab335414019815d074d53d60ba9230a9df55142ff54138e721894314845526494f762b3851ca763143c2a149bf8a36188a444c66d10e222244df868ca677016caa053118caa4ec2974c30b060210ba938c23b03ed49160889310a34f0184974518ba47a0b82493c0a3013e0ccc493516d8d7e4dca8b2d54706e9457e5a784c3231600c41e582e0a2af047c034824d24e1442e051835b01f50c4e2a8843d09450a76189830f053a1bf22d3c1410b4d441e11b933a9f7706bc0d68fbaa05719dc37f4fdf8212020a7e1c67d27cd3ace0358eb320563f7c0d68fc2a05706ac0d7902aa16348040c5504787063b6248ec7370e6a07c49ee891ca077411ca778f149e070e241dc4ef98992469a507c75100de01ac2d986550bfd24e60d581a91da91c3e387893894170e348fd83a9140b073c1f349ff8bae3ada4fdc38908120ee24dfd41305420bcc19a49998eae538a4b5c373207d1c3e38787071416566450748d986d20a8417391068e1f01b4037870f1e2227ec5058a0f29ea566c4b5470f941626641b980e101e20e0c46c89ff22da26fc50786e50e861d6c45e878b0e1d26fe50789ff14160384078838300da26641b9910b0e122814505899913fe1d0c3ad88bd0f161fec02189bf01c203c41c1837322da2364ace89fb0cee1c3c17784ef1df11c3e021837322da01bc035806900be0b14acf914b1e0640ec8b284f5210613bc387915f2162455c0858229035a00f4922559f8d4e1ca28b6c06f00da45b48b186a72211567603780690d12037436f93df08b215c427e54f5941626641b980e101e20e0c344806d075a5674502959f29ea) (ReplayFast.packedGroup 6 0x3d2ab3ed4372cf7152c2a4854f1eaa3d5c7af935b2b5d59e69a7967789be3d72b3ac2e92ce73d3c1e48f48ace3070496654178896505ab37c06d2b8601fc7a38035051a00f4019844b1ea559b611a966b9e9e0f247a055c9a8ba5722b32c2250452089c7a08f43038a17ac0a0819eab93043c0338549013a59947a6959b2b924a3c1168229044e3d6c7a08f43028259a60e292ccaccf1c9493a566589f6572eb008f4eab93152494583130b9e043c033809d2b36572c7ad822d0cc6175c3d88f4110be0714aa595c91e85572e94583130b9e572c11482271e823d0cb11954aab97566c033809d0a92043c3d68851251658fc2a4809d09f6482c7a38fe51eaa4d440498f5301c6039c263872f0626184c99c4fe5a8121a8c35f8fe4ab370cf419f8341068a3d2c7a495cb1ebd51762638f53009e1314553d63f01210b2e1a0854b00ce0444073856f0ad23d6c7ab809d0b323d14116866310ee4a3c42c928b1eba2a9c2638f532c7e0b2a553c54b0b060c4ca1e85d7059607147a04649a3d2019c7a6811105da00ec0418793107e498c3248f4906820a0cb1e82cf1ebe0eb42b785691eb63d5ca2e8313046e08cc2e78f4128163d0a324d1e91e9a0444176803b01061e7442e879b10261e4c41f85470c921a8cb318f5f0ade15a47ad8f57013a0c4c2e785d71e820704553954b07a63d0c7a882312b35598e7a682ed02220d14392947506f2598618d8f4a8c93151c08892ed1eae15a47af87250b1319242c4565f823650dc73791e905da00ec975565d834a3d02b2dc28d052e0ea2b1dc5572c763d6ab2cc23f09a5595e03492fb25fe3d2474a8f4aacab10dc7a952eb8216020a2ccc5991eb947a626584c71cde47a47a9489786360b9c1bc484fac863d241468111109e216444b928b10d2156403384cb0b121924351947528d23d2c1b0946b1ea208d47a082e11d770f247a746498996156444a92ed09524bac7ab86491d763d6ab29ce771e8d5946adc964f878a3d3a26dc43d08723d547a984db24415936073835d0ae9460604d9180ac970eb4b24cf4b2c8f500c7a14fb180b60894116822b0452089c7ad8f511e823d0c2b085eb00d602840a0866128161dcc30e83cf23ee3ec27d3c2d323fe498c0008fa6a5034a047ae564585ce0bac7ae8f471cde590c9408f58ac873d74b1e8e6f2c83587c7a7563f83ae3d3ab1ec111069e0bac2658e7ca24314d4890563b8aa2152c7ab8f59014a455ab1cc5351ea558de30f9208ac6b0d04032926f0f66203c140828710d20c647a58711070a0dd437483f720c1573638885270dd2147aa53c23904623d6c30f8f42a28f00040059146a6b71adc7ae5325834a529c0a193928b4f094411482271e823d0c11185a69d77152c9928897109e4a2c42c84a5248a10d400984370a4e3aec7a95325868a1c942a587149d773d741a287250a965734992861f0dd23d0c75d8231045e3d1c7a88f412c6a3d2435382e70e224d6c168563587a658ceb138f4ea5d700341a287250222152c03387b525d6217431b8588ac6351d47a5562f85da3d1ab16c249266f4cdcb15c1c71e9d589e11296271e8a4cb40df814103463d0c11996298bd63d6ab13c2271e86071caa252758eea3d7a7d8c44b00653a567ae9627098a4ea47a984e709f23d547d886a7086e49d474a5627823a57ceb1180929d2b4ea47a9811d01360d3c03286a71162156421b83ad01163d147a78e9503863d4404984c509f21294af98f58ac4b007c8f1562383863d3ab10c6a7086e15642555327850a4c9ab0fc1d7241527e635a89f8ac3b136436e561b8166088ab0cc3a52462585e02b8178ac2b17b42f1873ea53f17cc2fb923ca023041c94f452f8bfa1cfa294c529202214bc7ac45298a6614a47ab559b8686469a97bc10b25ee566ab09c1ad031958462b695930d9600c426155f9813657e2b07c05b0921566e294959aac1b07cc4bf5115a4ee45fc00884a2a1e743cc88a82e91e2d5826201824507f93e367cd8f8d1d092906b048a40ac1718d431c8adcac135824132825d15ad58265e8825b15c129065238a4104c2288ab03c1d727193fae7fa8e9f05d63faab02c14703ed561e08f9586ac07132c2638f26ac030474affc1d701254886027808e9f2316ac81b4f6d82ce454a4fac2f50f230dbc3c84987a38248848dd40a985ea029404f80a3014202a47c88f6d0a0207744c349d3890255e24e7c9f513a618b44e749f58c6218dc4fa55fd813e028c19b55fb813e028c19c55f9869249ca89ac2f50e1244d2a61c0a50146530a403c7370e761b3a378cfbd05ea1bc440350698aa241a27e7cfcb08ee55e27bbc2091eed3dd67ba8fceabef172c24755f5a5161292af9c8492bb54c5605180a126294c2e457930b1d5557b63a7867d2bd957c644893830a81176624085d913d941f63a7907c963757c458f8635163557c631c863d1a51579e01785b91f7718a47dd8622965b35cc31c8b2cab2f2da431a8b8696c318e431a8b60a46748cc69b8639163948ce319862d163d414e82986390c66360a200c401060a48ca200c03303ea1002a4fc46f0a22150a721c6370c7e2c7a6facdf5293e390a8c2c0a3014a4d621f9c30907e6422619c811701850abe33d82af13d92de65bc8b830c66390a445d1fb2a8e015c444483982164eea3c7c61f23d516a63c7888a88cf)) (q (ReplayFast.packedGroup 6 0x175c7af86a3044a0eb40c687cb10925b74255807b001a00449398351069659447a8536981ea4b2eb4782de9f73254c7dc52a5a6d23d7294fcf4705da3ee67ae93691e9906860d0929f1e8906867ae81a701ea06b47a08f4f1f723d241e482e303420b7435e85e524793ee607b81a72dc23d740d68f4125963d54083822500c209247a8835104863d0c04c928f25464a2c9528fb90b9e183c26284ef2caa12927dccea5095601f47dc52cb89c617bc30752a58d461a9c9658f54a53f5b847ae806101ea08f411d8241047e3d047a18f5b1ea25b6c7a496d9254a0424085929f1e994a961a88099044a03dc3da88b310de173c2eb87151eaa1a8c95256e18ab2156c2a785551eaa3d6c7ac8f5709ba579292bd2571e995b6e0d68f4500c6038c07a96db02125b7e1c18f4cadbb175c25456db847e3d441a882411eb6156c11d8f430132089407a87b10f6a20944378f5d2db21c5435182e328ea0eb4756cead1e955b6607b80e301ea476c7a687251eb25b5e27a8596adab0eb4aebc0f52cb60b728afcf5d1cde041c7a8822501ea01848af83ad1cee56e41718f471e961afc35c82ed1eaa3d7c7a685592cfe1e5caeb84cb253f4ddc7ac515f9eba39bc0838f5101ee03d4b678f4705da3d347a793691ebe0d44b698f550d7e0b7ca3a915f1e96173c94f809b1eb6156c771536981c61ae49b4947506715b4e11283510ab25b4c2eb8f5b048e3d0ca11809924e55b4e8bf8ee301365b460068f4b09561a8ca3a56cf9eba39bc0838f5101ea0a3473b94c128d23d543ab86b91ebe0d442ac87af1e86091c3bb56cda50a3d0ab65d5c31e8d5b1eadc809b1e951ebe0988099044a03d43d756c1875a0b7220dd2b108365142464c6bf1eb9061614a8f4b01360a347a38f412d820d842eb8f5b049a0a0435196c31ebe1564b6396cb1eae06147ac9437024a3d147a682ed11915b2e0738295052e1a0483e96c98dfe1602b63cf471e82175c7ad82810052008c00e80fb0ac2159c7ac8f57030a39bcb62d63f24c1061621e806700764bb43c38841030a1df2b61d68f0b9e00c4b5f969f1ea95b0614a8f4b051a3d1c2e780310052008c1a58f5f2d7a47bc7ad85d71eaa1b2cb5fc56d09855af61a58f5f067e3d34b47969aad7709240d25651aca23d2ab5cc34306a23d347af81250ac64beab5bc3e525615ad6adc8f4aab1f069c0c4822903aa3d128eac3b70a960d5408584cb2b1e5ad401d91d4ab1f019c3c98797107e1294351947505be0b8c7a5802d052e0f4c1eb873f1ea259fc112823904623d6c7a1861d2b1e2062b5ac4cb0216152c033835525d602040d3954b1e86026498d86a30d7212947af928b03420f4c7a8835104624a3a0d0c2dd005a068298dc35528e20b8cb3a8f46a3ab3d1c7a783c92561455e090931a89330d8408f85991e8a08a4b4491d5011e455c7a9801d1eb610dc16f85d70d4612640c656b38d4624947ac835b1e960d547a683631ebe018c19e80f901ca51acb3f886925161c5c3758f5d1eae1afc7aa84a90956131421b9639ac72164a492c35b1e96026c1aa8f4d06c63d7c031833d0222153c3928924a2c30fb40f243e19ebe1c942a781110d460cf407c85cf096a0f847a08063046a5ac47a4835b1e964584a3556b1846a018c1d994f1251e4a74951800f05a953c6004800b29e1481e3928111067a0d841ae8f491e96590cb228f4722e2481c44b43e1896e0f82b57c09b050e0544a6b8f4705d64c5c73756ad867a0d541ab8f491ea20a1c1d994b385aa1f1ca5956ab9ebe15642ad85551eaa3d6c7ab88f90caa4822b54d1d91eb92e76199831b05da2e72b53c42910ee1f6c3d98827075a0f2420a93351e820fa47a181ad24e640440949682ad4b08a411596a39e825a861e98f50ad3f175ca90c7751eb54c960a19520a4a70474737803b024a3d6407e80e301b615242a5854d0a9e3d5c7aa8f5b1ebe11342fc910f2b5e131499286cb075a59d47a482cf24a6020ab4dc11d1cde04847a281251eb203f4072969b1e925a7cb4e82dead3f03f408e8e6f024a3d640908f452d363d2407296a11eaa5a7c16f56a182423d1408e8e6f035a08a404d8061024a3d6407e84cb1d6e175caeb8f5b0f261e5c43b967f069649d47a8569f81fa047473781251eb204847a2969b1e920a5c14c803101ce5854261569d8a92152c2a68f571eaa3d6c94f95aead37026c0d68229068e0ba446490ef0a9a153c7a892751eb55a660d381ad2d2f06747a05695867e0c6c96f92c0ad27173c2eb965ca76708dc119822d1e823d0c7a293b30c9239bab48d64f23725a3e35c8f5cac4b17e47ad558dacee3d62993c54f1eb1474e2738f5ca1631ba418b44e18b9e047c27090b11eaa157c993958d0d46474cb128f5ca64f01a43f787f30fca48040c6818b0766000ca118f5101424c5c12294291e8e03ec7a58357264e3d32ac6d4cd262e3d1a858c5cf09c2047c1a786a721625194b108f571ea6157446550b1908a211c900924d031613b600782d089c3131427084ed1eaa3d4c21b85592c425634422800f21615a36b4684f91eb95a3608f808f009a3d1c17395cbab963d32b45c4e70d7e503c25e56898032029406f8f571eba023c27c8f5909ce57247aa568780d2047407d568587d25a0e10081f6ad033d0c1f481f6acff026c1a4928ea6070d041a38f4d2606) (q (ReplayFast.packedGroup 6 0x12ec7a7801f03ae02320d0c195098a4de47ac82cd0f523d5403d8f4901ee13347a98f5d26e64f4473c86a30d6e173c2f78f5b1ebe3d049cb81a1069e5ac4a308f51048a3d0a0cad3791eb20b343d48f5500f63d240ca854f0a9a15247af8f5b1eae092c1268247048211347a08f511e863d141d98b9b1cde06b494292011eba1e64b0e958b1ea52e6e9bc8f59032a15247ab854d1eb61ea47aa84e52bc906560ca8e6f2c7e0654b6149cd81c603d421496de826701ec7a493791eb20b341a687a91eaa5ac42e78132907b4de47ac82cd0f523d5403d8f4901ee027404c80d31eae3d0c2268243048a3d047a896b10b9e139425d4195832a3d149bc8f59059a01ec7a4883d013200040048f43048609147a08f51035a2734338483d9eba1ea47aa883d1ebe1adc27186e4907b4de47ac82cd0f523d5403d8f4900ca089407b81a1069e4a3c3cb958b01023d4c001844509b212ec2e79277083717bc7a04195a6f23d64166819500f63d241128599047a08ec11f8e6f1e823d0ca118f5101320d341d992fd24e60bac0d08f4d1d323d7a166c10b021e2e6a162c5991e89065635187a91eaa0b1473791d30b323d143d48f5526f23d6403d8f4901ee038c25e84c11122007c222844f0b9e3d5c29f808d013a50f40d381951e823c747a88245049a3d0c3158f5b0c323692162c6a30f523d549bc8f5900f63d24032822501ee0b14b6684bd112210d42228f571ea60274a1e803d251e20f42328f5d0d121b9a162c07b1e920d3416682c51ea24a949b3841aadab3d4cb69d3731eb95b363d4969d9eaa59562718f5c8f534de47ac807b1e920194112854b2caa3d041248243049608f47a88f431eb63d141a680990cc6043c94787b110ee4a2c41288592d3a39bc26585830f525b347af96d30d463d742778f53007a14a48d3894f058e3ab2b69c4a5086e3d74b67c4ef1ea55b369bc8f592d3a39bc265807b1e920194b2a8f41047a3d14087854b04863d0c04c822504923d441a6928f0f2e4a2c0d086a70102001c25247a980f63d24b2a8f4104923d441a6822504863d0c04c93791eb208f47a2810f00ca5a7473784cb0a964a3c94596cd0ef6129417484371e8e3d743d48f52ad9b1a8c3728f5cad8b00f47a9464f8cc6193ab4ed6551e8259440e2969cacb7131c9ae5655a6f23d642a5807b1e920894b2a8f45021e596c2eb8f5b049a091c7a88f4328460d341d9809924e6069c0d696c39cde5944b4ec0e30125596e9bc8f592caa3d142a5810f1d6e39bc07195ff9eba13ecaff8f4eacab4de47ac854b00f63d242cc823b048208fc7378f431eb63d4408585d711654e5e2ab93971ea9581e0e18092abaf581c7a753978ab6154c7af8f57089a1b729bccf5d01ee038cb6b536989ba165a9b3d25501094a9611f82491e8a06b47a0529f85360c5a92bc67d0df21b428eec3170a4a0fa49b34fb9821a04245cdcf450b3239ba20dc23f049209147a296cd1e8101ee03d8ebb2bad01ee20d80e31eba477403d4499ac9e3d4203dd5d700f63d7c7a080e301ea2e6c7aa84990d460b7c00e9396973703d4b2d87af8d7e0b7a20dc07b1ebe3d0473781a108361eba03dd36901c60074b62807b08363d0203dc28d052a3d2c14b807b1e8a08ec11f8f43080a3d441f692a515ab3d2c7a38f4d06660c6c5cd47af9e8a08fc7a882411eb608ec7a18ad526d23d7c2ad83510f5e042492b4ad59e8a08fc7a8823b1e8601ec07b80f501de03a414b82951e9610141f68a3f1e462efc31c8ad4883739bc03d8107035a106c7af9369051a0a547a38f4b007601fc3c9879b0f82204c94f8fb91ea14a7e11282452d86508c0c5441b9cde06b408382252dc25b5494f8001000600ec9398f47068a0d2cb678f4d08363d2a94fc1ad00f65b540838225253e01fc0049472a53f0684030807b044a041cb6a92d124da3d0c1a882451ea104ce07b80e309ca04cc047407b81c603d49bc8f41253e01ecb2a82dd003a59d6b119260acab4de4b35529fa6f23d0407180f5034e4a7c7379261003a3aec16e55939eba0aa47a6529fa6f23d0407a81a11ebe3d3c94f83c91ced4de607a9655075a4de4737807b034206b403e8f5f1e8a4a7c11d8241051a51a4a118f5b2b261a8c7aa91070bae155c3e588490951595607180f505ba00741469655034e498473781a1253e3d7ab2ac0f505ba00c403d96552d163d72b2ac0f505c65a3c07a82dd003a038c03d808f05320b8c27d874f0d9d4de6b2a86a301c63d7435c86bf1ebe3d5424c91dd834e4de224cc55901c647747a983ad0b323d1407a96751eb213e424c8f512da604349bb8f4caceb156421b810f098e5b4c2528f51108a091412692012846441c7ad565581c603d416f801d2d89594627d8f5ca2bf15647af407b844a03d4737807b28d20b7ca3a82e31e8e4a7c7a583ad05da59d47af809b06963d347a08f4f078a4ddc8af8f591e8a5a74085823b284649ca03dcf5d1cde018411280e301ea1a8c35c86bf0d7a3d7c7aa855900f63d041248243047a3d447a18f4506a2026408393bb0f5a1ecc7a9929110d21c54b2882dd2b720a047a582f906320db41c08f4caca303bc07482d92cea0f440cb94171e8d01ee7ae86b91ebe1afc7aa85591cde595403d8f5b049a0904b2856559cde038c07a82dd051a3d1c17696deaca3457c7a2407b9eaa) (ReplayFast.packedGroup 6 0xf347ad8ea90d4e3d547ae95af097e4ae47ab84d91eb218643978f529d53101c06a8f4902860504066802d00f6569c37493031e9624cc1d6945d03450f36a59802f26ea3d547a783cd038e3aa21e6c0d51e921a9c03281411e86026406682310f66493420381450286006c01683ad079a24cc16a91ff0e7e3d2c141964529a23d1c7a6867711125142a59c1430282156c2ac85551eb63d547ab920f2b5d517e3a7945ea8bb05047a18231080e03547a480650132050c0668129005e00b49818f4b050e0fb4a2e82f905fe3d3c18c86eb03863d5c737934f0f62460493382eb03ca3d34309913f0a49517e7af81411e8608c420380d51e92019404c814502860334094802f005a1cfc33e93031e960a1c1f6945d05fe1bac7ab934f0f62499c0f2861323e61dda9a7c143028200bc010802700f6151c2ad854f0ab2147c7ad8f591eaa1634907934ea8bb0264066812910064a4493387ad03ca15642aa86131eaa48247ab530387fe0c5a06acebb01a91b3636286cd0e7d4b2e28590b187d242c24ffc6b31eb91b2601682de893300bc0168e970d961bd41cb951f2d7d035601682dc819b033419e802d05ba033406a8f5f06a21262325c4cb28ba39ba06ac0cd067a00b496540d38d861b22066c0cd067a04a4017801b0042009c03d8f49069e0d341a083471ebe3d447a68f4b01a63a84b438f451cde03541f4915907f63d0c32588d31e8e1dd43918f5b0fb205142dd8f410a4a06b47ab92d92ada3aaa3ecc9f91eb9192e7a4834d1ea20d3c7af95211e920d1c7a5834f1ebe1be47ab86e9069a3d4406a83fb1e860fa41a08f4d004e034c0108ea11e8a4c0c7ac80db01ae04a433186191d561f6442b886d0a161424325843d287a0b162e793d11ea903567a483411e9a01ec013833d01a65a1c737834d1ea200847508f4526063d641a38f4b069e3d7c06d80cd005e00b418b86f7084e0e5ca8f877528be1c647ad81452d7e3d044ff8f5481a73d241a78f5f0ad23d5c2b68f55087a15bc7ad802126063d641a38f4b06823d341a68f5101b6035c06a80d3067a04a4016871b06220c5c19583e907f63d1c7a182830c323aac3e987d90efe21b401d864d1cde198c1625303869e3d7c03d85632605517e3b886f70e7d512e42f8650a84f0f1c1f354258ad21bd4a2f53798472589c1e38f50a6cf149c8eb5347a68e0a5c14c9614a68f00c498dd655097d4ae626f934ea55b1b7c7ae52a5869e175c35394b2882f153c2ac85551eb23d547ab80a5113d01c67a28229075a03f406f8f4d06c601ec03881ad024e3d3c1e28f512d7210a420b8f5d10461ae43cb94692d954a860d682290252000ca1196832541478e11a879700c60b34b3f8f4b0f26002443b834d1e925a3ca3a4011846a018c16681ad23aa0edc3c98797107e1f04b0981890b9e0024008917f1ebe58447aa854b112a59fc3519630876f0b34ac58f530896020426284cb1eaa3d741db86bf2c2a12fa8eac23500c60b340008007000600ec0c48f470f9649e4a3888490d4622547aa86cb1ebe45fe2a78351251d3f7e7a8822b1e8a04847a882351e8208ac7a2807b037e09f278ec2eb1fbd110e7a98f55086e152c03380a5098a0b3403d85671e3a3d7c8bf8f45088601a408e968725f64bfc1ab8f491e963d44353822b2bea59fa221c0a50ace3c747af917f1e8a3d547a984c50ae201ec73784fd23aa1a8c3538f4928e20d5497d83b71e8e0174a3a8e7105be3d2c016969b2d92110c7a051d5886e152c03382cd277612940d381ad10923d3c7a085eb23aa3aa4aa58f49078e3d0c1a78f510132576a8bfcf550a963d4c166807b0b32048473792fb1e921a9c9dd8fe5834e09f278ec5671eaa3d4c262857100f60d64b4384fd1e3a476c7a24f1d80f6159c1ac96871cde152c1668f1d0d464eec0d381ad1e8201ac2f592cd1d52006c01781450d5e549278ec03d086e152c03382cd129e1dd47a58f51013608ac1a491a7251e1eb43cb958b034e06b47a0931b259a3d240948e9a9d330b342b88f570a5215242c14e938b9e184c3254da58d463d7427d86e497370d9446b49cd86b24ab241ec1c125311ea6375871686970d2ca9c4573ab6a3d22270d17f094504ce099801f1eba478c00f8e931e9a11347ab809d1eb21524126c5991e8a0434b328fe52c823d1a099d531026606864648f48826715ac25d85f91e8217cc2e795310d4601ec0998f5903420b347ae86b723b23d7c1a794612d623d0ca138f508483051ca1241a182663d642a781a0844b1dd47a841338ad612ec2fc813303433d7c36e8f5c832b493449941338b323d147a082292d1a138203dc22500f63d249bc8f59059a06540d08e6f0b323d140998f5b049609341238f411ea23d0ca11834d0766026412092730ae6273495c424182663d6c0d08e6f032a13143d48f5501ee038c0d3808d003e4d1a099c1a11cde065426293791eb20b343d48f5500f63d2411280f701c6153409981a7289602347a3801f097a1a8c41e81512b2504ce0d08e6f032a131407181332be63d02099d3791eb215340d08e6f0b323d140ca84c5059a1ea47aa807b1e9203dc12082451ea20d341d981330d46130444885cf1eae02747714241834239bc0ca84c500f63d2412083412b9509067a193791eb215340d08e6f032a131416687a91eaa03dc07194610b9e)))) (q (q (ReplayFast.packedGroup 6 0x26430c96348a0b136c7aa85051eae11047af80d5005e19442ad854f29664d3c7ad8f590cfa17e495c90f88ca305047a182270c3214147ab84411ebe0644013802100f6023407d80fd01aa3d240328099019a04a4017802d0f621ecc933886923021c5c7a586e923b9186626d8f550a0a3d5c35185ef2b5d136e2828f5708823d7c0c88027004201ec04680fb01fa097c7a880d51e9201940a08f4301320514066802f0d4e156430c8f45044e1ecc26d88690fe6193637487168a0b11047af8191004e008403d808d01f603f412f8f5101aa3d2403281411e8602640668129005a15542828f550d4e18647a282270f621ecc26d918124ce21a47ad8f4b1d5642c438b461981fa1664a1b91e91cfa39ba282c08d028a050c01785050bfb130c3a7873f0d623d72282c4411ebe1554013802100f6023407d80fd01aa3d2403281411e8602640a180cd0b9e483c7ad82330c32512c3d844db813247fc1d6962c88830644013802100f6023407d80fd04be3d4406a8f4900ca05047a18099028a050c0668129005e00b43b887750e7e3d6c11984db1eae154c30c87b10f6a499c42f88571d5619441f485cf08820c5c7a591810d461c8a220c6e90cfa142cb5f843d1ea906460468145028600bc7ae81911eaa138c8ec4191804e008403d808d01f603f412f8f5101aa3d2403281411e8602640668129005e06447af86a72c8a15647a696871d4204947378f451eb2089c7a787b10f661e1c9b5926710d23d5c1f481e50c261c5c3748524832300bc0a08143028a0234013802100f603ec06a8f491eba27e422080fd04be3d440328f430132033409487710e7e1dd47ad82330f621ed4933885703223d5c26dc6f50fe50ed61e38f4e832308cc21e86190a09023612f8f5101aa3d2403281411e8602640a180cd0252151c2fe8191011a0ed47aa872f2c8a3d347a7840326d50ed604680d51e9217f40c88f4b050e151c073825f1ea201940a08f4301320334094856b0aca15b47ad8f571ebe08cc30c86eb0f6a491c42b83e91186136c73782eb1e9e4dac7a6408d81aa3d242fe81911e9605047a18145011a3d542b585650ada3d6c3158f571ebe08cc30c86eb076a302a046c64d1eb203547a485fd03223d2c2a3806502823d0c04c80cd02520234397cf5f0ade15a47ad8f570466186421e87b10f6a499c42b850583c618fc282408d850e151c0a08f43019a006c05786a70fee46044248233011a3d6c21e85671ead19362fe81911e96151c073825f1ea203547a481411e860334013855f265e15847aa8f5f1eb61a9c11991808bfb01ec1668f590bfa39bc0838617907a3d122fec2cd2bae3d620c8c25f1ea206447a783c72c4d06462a380e701aa3d2403281411e860264066801b0f621ecc94787b524ce4934945885704ee3d7c0c885650aba3d547ac86a7011a004c05796452dbd02362a380e7094a22542628e6f038a02320c8c1411e860264066854701aa3d2403287b124ce1ed442b82771ebe4a3c94580e704be3d44094801b005a3d5c1da831707d23aac7ad856b0ac23d547ac86a7087a4bb42528e6f098a58b40c8808c876b3d5c7af85470132033403287b510ae4a3c94587b310d21ba44c283b50c323d6c2b585611eaa3d64353843d0e2212942bc8506876b151c017801b0a16142421e84390a4e3d547a9848d09b23d7213bc547025200b42b6856f0ad23d547ad8f570c323aac21e92ca84bf03547a4806502823d0c04c8143019a04a401684070462097c1d783b524ce17f42a3856d0ade15a43da8f551eb63d5c42b86191d5610f41f682770a1517f612f814502861f641da926704be0ebc0a08f430462101c06a8f49028a050c094802f005a11042fe86171eae1cbc98191f31e96184c8b04617805e097c2fe83af02823d0c11880d51e92050c0a28441076a499c2038129005a19349818f4b07da185c0f2464d80ca1ba43b7873f0dee19322fec25f075e05047a18099019a08c406a8f4900ca00bc0a1814508821ed442b83b524ce101c094802d1eb61ffc7ab86191d560fb47a593030dee1ba439f850b087a3d542fe96be8fff3d0c39787f38c4a1492397c0650dd21be4326c7ff1e9511062208f5b0aae154c7aa8f570a5f5afca12852e88830f347aa84410aa23d5a1e6c5f92d7d0ed612f83af02823d0c11880d51e92019404c81450286033401787b1079a3d6c1da854b0a923d547ab85f9272656ba1dac02f0286051412f81411e8608c404c80cd01aa3d2403283af0f62009c010807b0a8e03ec1e68f5b0fe6101c0168f5925c6047c7a68e6f05d60ed47aa85511eae110435191711e961be498144418e4610fe37a876f0e7d0f362a685571eaa0ed69c9958d29890ebe010802700f603f416680fb0ac63d6212fc1411e8608c420380d51e92050c06681290042009c016807b1ebe0ebc07e82cd01f63d642af85610aba3d547ad8f570d4e186412f889910aa569c45d82778dd24c0c7a5425f859a3d642b08f5b0aba3d5c30c80cf24ce217c0f1864d0402097c13b8f44875f3d7c0a08f43046203547a4806501320334a2f94b30f664a3c926928b079a173c0c985ef1eaa1a9cb108ea509563d4c2628013088210fc93782d5076a0ebcabe87851cde22d403e875b15910f360a08f430132033411880d51e920194a5987b510ae1ecc434924d005e) (q (ReplayFast.packedGroup 6 0x5aac7af91cf264d04ce8e9811f02663d642a68f5a8933069c27280908343151c2ad81bf075a02347a0802f00360084013802d00f612640d081ad2dc23d147af8e970d8e1b047a483b31ea20d9407d84271dea59f224cc55b037e02347a08f5d0d7e1adc7a48f5f07660bac2a78f511e9a4edc7ac41a18932033c06c85470ab61a8c0468f41019a04a40178085098a12ec2e7818b24024ee40d044998a8e06fc0468f410c323d642a4854f0a9a3d5c7af8f5b09323d24328c3b3044918660178547025203640468f410f261f040c585cf2cee12ea30bcf5128523d2a2fec08d1e820084013807b26c604947a892fb07663d222c2c03d059a4bdc2c28f570a4e52aa2adc02f0ab6595425e455b837e0eb40468f41019a04a42a3856b0aca157c7ad8f571eb208dc04e82cd1e9e156c2c0d27b24ed156e2af8f59059a02347a080630a8e15ac7ad8237019a15947ab809d10ee1e4c0df802f0b9e060c25f84d709ca3d4cac58e6e837f02347a080cd025200bc0df85470ad615942af8f5b1eae3d6411b809d059a4a742e7931b037e15ac7ad808d1e82151c11b855f1eb20b3409480cd0aca3d5c04e929d0b9e49cc0d384b30c1d06fe00d96550b023d640df8f311cdd06fe0df8f4d0b023d640179655097616dc2e784bd011a3d04094807b0bce3d6c11b818f2402156c2fdc1a7035a4a647a2455b9f721a8c0468f41019a57547a486cd0d96051c7af8f430ab651820dfc5811eb200bcb2a84bd09760084013807b037e04944e692ff2d5516060179655097616042f4c5e71eb51606166802f2caa12f435184bb0b6e173c0468f41019a04a411b854d253a0264a788f431e92051c366452fa2da3d7224cc08d005a153c2a68f5f1eb63a5c24c83972c6e16040a54405880a020a24ec2eb1e3a101600282ce837f02347a08063019a04a4017840506aa0d5c1a98f491ea23d2c11a809b037e4a3c1668f592cee12ec25e85cf0d46528c220c7c7126510160468f41019a04a40178021004e01ec07d968701fa04847378f45035a08a40c492732402026400087991e8602040a3814909b50f361aa802d2d8106fe93c92a3031e4c1c49941a3a53a06461d682e081ab1f5c41388050fa64a8c14383b305f20b3c1b59334811b0334094802f0282050c0a28f430132023406a81911ebe0d641b2835f06c63d347a88f4b1e923ee41f68065037e068c7aa83cd1eb614bc7ab8eab0aa6497a0d1cf4f038e02340c88f5f06c63d24220835f1e96006c07283591e9a17a498283ad00f6068c04681911ebe0d8c7a4835f1e960a1c066801b01ca0d647a685e91eba01940a08f4306ca3d441f68fb90286101406a8099028a04a40168ad5093a07943eb9267100a1ec417c855706323d6c15d85fb26a5127600d808d01ca06447af83631e920d647a685e906be3d2c2208f4f050e033416885fd1cde01947dc80d502823d0c04c86130c2e1e543d685510a9612747ab8f591e3a4744b6246178c2602340c88f5f06b20d940a1814106be10147a18f511e960fb400d80e51e9a0d8c7a485e915aa3d3c14380cd1eba17f473780f9005e00b4948883b05f20bfc18c86e90576149434486991eae3d4c21e8501099200f423245fd838649822f4c2eb2cea39ba220c08d03223d7c1b18f4900ca05047a183651ea20d7c7a583ed050e0d647a68fb901aa03e404c80cd025200bc3f792a325221f4494782ff03ca15443748440837f06447af814502861f620c8c0d5011a05047a18099028a050c06681911e9a0d4c1aa8f4b1e9217a40df8e951cde3d742fe91fd1ea917f67a4806500f615643d682cd020e185c7ac41bf8bd21fbc04681911e9a0d547a4806502823d0c1ab8f5106a63d2c1f682870286101406a8099019a52cc3d685fd1eaa1a9c0578e951e9e39bc08380791e8a06fc53e45fd811a06447a6814106ae050c38380f9005e130c90793d88bd305047a1808d03223d341ab8f5106a63d2c1f683551e920a1c06a80f9019a04a401792910fa20bfc0f286e90dd6110630985251ead06460c88f49005a050c0a28f5d1e9e0f2417086bd2b89064604680e50036064417596451cde3d544538f5c83233ee406a808d01f205047a18099005e06447ad855b088239bc2828f550bd21a8c8e984bc8bd314147aa8fb901ca05447a391d3262d14167dc86a702a23d1cb2192811eb1110606a806502823d0c04c80cd251e4a2c3d9924d00f611047aa86a7015e47fc0098005075a12ac93685cf034e068a220c0d502823d0c04c80cd011a03e40a28143005e110426dc4c52d51110697e91a70d4600f4b6a4191805e06442a785591eb23d542fc9678832301947dc80d5011a05047a18099028a050c066802f00361ecc409924d03223d442208e6f0b323d1446287251eba3d64b1f85e8888303540a08f430132033404680f9005e01ec2208f550d4e47fc1d69336888317e426184bb0d46097e26292fc832303e41ae8f4b050e02bc0c88f5481ab023407c80e502823d0c0a28143019a00bc0108027019608cc11382311eb63d147a891ef0b323a841b08f5f1cde3d347a482eb03223d5473e963d098a165c7ac408d82823d0c0a28143005e023426d8f5501aa08cc7ad81918bf217f206ac027004201ec04680fb0a0a3d14a1b84411ebe455c7a687250a9e064407e825f1ea203547a481411e86) (ReplayFast.packedGroup 6 0x2347a0823702663d542eb80cd025249dc94e81ad076639bc5cd8f5083c302347a0823702663d542eb80cd0252006c7dc81e11cde16647a2832d1ebe0a2493b8499834e110eb288090851300b404d809d1e963d5c14486f92bb10cb67dc808d1e8208dc0998f550bae0334164c6a72c8a0352144c0af1e8604cc7aa808d1e8204a41f483fb1ea20ecc88392b7082907867dc808d1e8208dc0998f550bae02bc7a180cd005e00b417580d50d4e3d7c0f0809b013a3d2c7ab835f04ef15a437c831703ea14920f0c08d1e82033411b8f4f02663d542eb812924ee4a740d3858681ab4f5cad684aa815f02bc06a41919cde587c7ae40af815e3d7c0c88f49011a3d04117809902663d5406681290042009c03d8359075e078407d9687024204947378f451eb206b42a5952d24e619447ad41e1815e3d7c0468f41045e02640998f5500c603342a385690ade158c3da8f571eb63d64424843d0bae192c25140d5811a3d040c88f4901aa0ecc7a880af0ed63d7a06acf4d01aa06447a481331eaa02347a08021004e01ec0f08f5104ee151c2a5963b01f650dc737889b1e8909de7a681e11ea23ee40578f5f011a3d04117809902663d5406681292d3e4a720f0c0d51f7202bc7af81911e9202347a0822f013204cc7aa8063019a00b403d82890f5a22cc24c81e10fa221442e785d71e960fa47ad8277062e1ba437c8f57087a0b24285428982663d540468f410042009c03d85470a9603ec7ac811f286e39bc7458f4481ab3ee40578f5f03223d240468f41045e04cc7aa80cd025200bc07c836506be3d447a583b307da035424c81e50aa2184c7ab871d0a4902be0c88f49011a3d04117809902663d5406686a70ab202bc1448f4d1f7214141968e6f076618647a84289815e03e40998f5503223d24353808d1e8208bc094807b06a60d5c7a58f51050e5ab41f683b3254a173c4588f5b0fde1f4416481e4815f04cc7aa81911e921a9c0468f4102520084013807b051202bc07e82cd037e03ec7ac83b30ac215747a88f5b1eae4b7c98540af82663d542ac81911e921a9c0468f41045e026403180cd0f661ed49268849065a110c7a696450a0a02bc7378013000a12ac0c1926c888702347a081911e920cb41d98f5102663d542ac822f019a026403187b510921ecc43487ad0fa20a243538129005e01ec21383e90e2e0794374861311ae39bc1c1937701ce3d6429292ed1ead0cb60998f550ab202347a0822f019a026403187b510921ecc92681911e921a9c094927323fe0b54b22801305063d342528f47098a01f48ef8e6e851304cc7aa855903223d24353808d03b63d04117809900c6033409483ad072e052c2cd81bf0f661ed4939929d23fe493442485db2c8a0b540098283051212943fc9452837f04cc7aa808d1e8204a4010802700f603f416680fb1eb215842ae8f5b1d623d5a0c8c02d037e06447dc832d1e9906460df8443005a136c1ad836106aa3d2c7a88f4d0322126226dc1bf0d91110e0998f55011a3d040108027005a01ec2a385590aae152c7af8f5b1eb20d8cac192e305ca03ec08f80711cdd06fe01681bf06c2097eb2782dc837f06fc1668fb91eb23d341aa9376837f1a8c7a88f5d0d661ae40df81331eaa3d7c2ac808d1e8208bc04c8063019a04a4017801b0042009c016807b0f661ed4939929d104e21240d385cf0bae3d6c12f84db1e9a4b8c93f82a91eb2549473791bf25da18347ab84ef0885136e0468f410d463d447ae86b91ebe1acc0df806302663d542ac822f019a02643d9886909323d2c0f083e90c9a3b5a0f0c08d1e8202641178129019a49cc0d380630f5a1f449de81e11e8a080413c4499811a3d0404c822f0252033493981a700c61eb43e8936507da08049de82791e89097e1ad8eac837f04cc7aa8f5f0ab202347a0822f0132018c0668129005e00b41d683cd1e9a3ee416e95b90f5a1ecc07c8f4b0fa221a41f681e50c261bfc29287a91ead06860a381490d9904ce0d08e6f0ab61a8c0df83ad011a3d04066802f0042009c24c8f4907663d4409980cb046e08a4117817f1eb63d147a1856b028e0524a018ea11e963d3414382eb05a2498c3c984db010904ce0468f41037e12647a483b31ea2068473781330ab61a8c1d68063019a00bc00d8021004e01ec30c825f1e9a227c7ac8427059a1d3c8ac86bb05d23d747a386b10d6e1cfc7af81491e8602643d988690e2e1ba446946bb805e009c010801b011a3d040df83b31ea203342ad86a3026606847378619075a01ec12f8f4d084e456444f8f59059a46047a594031e86052c04c85b724de4bf414184c51e8e593425d425f8ab61aec36086c70ada03347dc81330d46068473782eb23023d2c0468f41037e0ecc7a88619075a00bc00d8021004e00b403d842728063bd47a184bb0132097a35dc0cd1f7204cc2ad86a3034239bc17591811e9602347a081bf07663d4430c83ad1ebe3d7435d96350132591a35dc55b0d761ac47af81bf075a00bc00d8021004e00b403d87251eb24ae477a84268c330d5c1ae8f4d1e963ee41759180893323242ad41a1a3a6006c55341338036068473786191ea212640994619834239bc06c855b0d4606fc1d6808d1e8200bc01683b31e921b2cadc82dd2d5624948e78f588267068473785470ab600bc010802700f604cc07d942906ca))) (q (ReplayFast.packedGroup 6 0x9d47a241a382663d548f481911ebe03247ad81a30b3239bc0468f41019a018c0a880cb037e09dc1449340834706447af81a31e9203247ad8021004e09d47a285992afe39bc1758f4c84eb032c0c88f5f04ee03247ad81bf02a204cc7aa808d1e820334094801b04523adc93b84991cdd06460648f5b019606fc0a880af1e8604cc7aa808d1e820334094801b0042009c03d81911e9a4c7c7ac82751e8a08a475b8e6f2d0e04742b392611eae069c04e927684eb032c0c891db1e9906460998f5503463d2435380c91eb6032c0df8151011a3d040668021004e591406a82291e8a16649e38e6f2c7a3d62065c15103463d240998f55011a3d040668191019609d47af86a72d623d441ab835d1e9a3d2cb22920722e23d643fb884928ca58847ab91d11ea5032e07c815103463d240648f5b02663d540468f410252032c1668fb91eb23d342fe835906a6063c7af8f4b0f921a9c0ca427582a2068c7a4808d1e820334094836506be3d447a5823507664c3a0c8c15103463d240648f5b015e3d0c0468f41019a04a430f8f57013a064413a8f5f06ca3d4411a92f484eb06440578f4301923d6c30f8f570c2605440d18f4902663d540468f41019a1a9cb5893011ea21bac1ae8f4a832303e40a880c91eb602347a0812901960b347dc8f591e9a17f41ac8353031e3d7c7a587c310a20b920a8c1a31e9203247ad81331eaa01ec2e78151059a3ee40df8f591e9a03e42fe835906a619847af8f4b0d4e24cc87d82e482a304cc7aa808d1e82173c0d18f4901923d6c0578f43025200840138151045208d40c38f451ea216643ba8e6f03c23d7c7ab86a7087a06449e38f592c7a22547a6884528ae4804a6d958f1e9d064607280f923d607bc75e415183463d240998f5504ea3d440a8835706ba0d947a68f4b1ebe026c14386a72c8a535a0a8c15104ee0cb47af4151811a3d040d18f4905823d3c1d682751ea204cc7aa80c91eb602bc7a18063019a01ec3d69291075e0f3415f81511e9a500c2138f4b07d24b0418c837e82a3054417581911e8d0f360d18f49015e3d0c066918128063d2a1d7c6a724e90b0613a8f5101923d6c1d7927484eb04cc7aa808d1e82068c7a48063019a04a41d98275075e3d7c13b928f0f5a49cc3cb92a3034e0f5424f84a11eba0b044548405079a3d1a160c1a703463d240468f4100c604a400d82c10efa01cc2218e6e87ab02347a080cd025249cc0d38063251e4a8c94581a31e9204cc7aa91ff05aa004c1418f5d094a3d1c03e83cda41639ba1d7c27503463d240648f5b015e3d0c0998f55011a3d0403180cd02520084353832d251e49cc8ff928b2546069cb2282d51e9a004c141931f094a3d1c7ac84cb241a39ba196c1331eaa068c7a486a70e0e03247ad80af1e8600bc04d809d012a3d2c7ab85670c3e149437d8f0e84eb068c7a480c91eb602bc7a181331eaa00bc07c8275013602747a58f5706be187c2928f5f0df61a9c787809484eb09d47a680e503463d240468f4100c60334094801b251e49cc95181a7065a3d7c1af8f4b260a0bac9308e6e865b04cc7aa80cd0d4e5914169427583463d240998f55011a3d0403180cd06b20d4c7af8f4b0d4e026c9258932834709d40d180c91eb60d6c7a583631ebe026c06683551e9a3ee40468f4100c60d847a882350f6a215c17280f900f64ce4b5941a381923d6c13a835b1e960d8c7af809b019a0d547a68fb9011a3d0403183611ea208d43da885705ca03e4094802d00f64ce40d142e5815e3d0c0998f550c26187c45d8f56851308d41124275815e3d0c0a4802f00360084013802d05ba0b7c4ff952483c3159c3c741bf8042009c03d80fd059a03ec2b08f58819300b40648f4903c20d84b6080c91e9207841b0808d1e8208dc0998f550bae02bc7a18149028e0334094802d220e1f2c42481bf253a026c04e800d1e963d5c25583fb0d463b5c17286fb07aa1cfa0dfc02d037d07860648f49005a3d440f082751f723d341aa81bf837e1a8c16f42759ea209d40998f55025202347a081e1220e1f2c424927901923d2411b85d7015e3d0c0a38063019a00b494e967f001a3d2c255835b0d460b943a983dc84eb04cc7aa8129011a3d040f091070f96212493c80c91e9208dc2eb8063019a09d494e967f2da109d60578f4302923ee47a683552ba61a8c0df41e181923d241e68f4d1f720eb40468f41046e04cc7aa85d7005a0b84b5982dc819302347a081e1076603247a841e183c23d340998f5504ea3d7c353832d011a3d0411b85d7019a04a40df94f1253903260648f4503c23d340998f5504ea3d7c353832d015e3d0c0468f41019a04a41d68f4f28063d2c04d8289020e235c7374289846e175c2c040c983c23d340998f5504ea3d7c353832d011a3d0411b85d7015e3d0c066807b0512026c06494f11e965ac41d68f5107f6109a144c1e11e9a04cc7aa82751ebe1a9c144832d82663d540468f4102520d4c1ab8f4b1ea20ecc2209106851302347a08289059a06fc7ac83b3276e3d42144c1331eaa07847a6808d1e8208dc2eb80cd025201ec93b81a709a509d60f08f4d011a3d0411b81331eaa175c0578f43019a04a403d8359075e09dc93b929d0512069c1d683b31e8a3d44090842703da09d213bc0af1e8600bc016809b013a3d2c13b8f56851307847a68359075e) (q (ReplayFast.packedGroup 6 0xb342cc8f45023a3d0411480630a9613ec11281a72afa482c7a98f47098e0934947928b1b4a0aa2126c09b12623d2c1738f490d7251d2112c0931ebe575c7ac85991e8a57247ab8569023a3d0403d824d0b9e175c7ad822501323d0c30f8660844b16647a2811d1e82575c7ac82cd04aa3d34acd84fb0a9608a4031928f25160894b1f8a430596482c7a482e71e8d0896aeb8f5909f60892126c5991e8a04747a095d71eb20b3412a8f4d2b3613ec2a58229049a089488a424d84aa3d34acd811d1e82575c7ac854b0b323d1411482cd09f600342708225898e3d4cb1f957c812709547a6824d1eaa575c7ac80931e925914112424dabae3d642a782551e9a566c16685991e8a04747a0822909ce3d3c1358f49049a026c04e80991e963d5c7a191f51122173c35194f12d621e7c7a8424d89ce575c7ac854f04aa3d34145824d1eb50a2eaeb8f59059a153c08e8f4100c609547a6959b0b323d1411487b510da3d3c27387250cc61e0c293828b1eae47d474991d68517575c7ac943d03ae55f2135c4e70d7e5a2ca078b4f268e114426093ad05c109567a796512c01047608e8f5909f2047caf9411d84d616647a2811d045a3d6c2fc8f552b92169c7ab411d8b323d1403d82551e9a0474b4483d507860a2c7af8f5b0ace595a1eac26b0b323d147ab95c9079b17bc7aa428b84d617bc2a682551e9a4ea47a983cd04d6173c7aa84c7086e0a2c25143c38ad20d64b43426b804e01ecb11819e84ab009c03d826b1eaa3d3c27381c32c0e09540ce809101ce17d41e1801f23b109ae1358f53009e13cc7a781c301210f362cc8f45004e198cb348f5a84d7152cacd85991e8a0b3401384c7086e07149668f5b0cc63d3c03385991e8a009c03d81c3033e067495585cf075a3d442518429108a4a2c3f08825251e09ac20a809904025a02049d63f01250aa62a584c725dd024e27d85991e8a57247ab854b0552024c9a8809105963d3407280e71ea6007400f884725160d1439284c705be21a442d92450d465732112cf550e4a0d142cc8f450a960b341128f492c861a9c7a394cd0fee4a8c43788110e220de446288970dd20c647a88f4b24920fdc1d442259eba13ec1128811251658fc165c54b01264d4404880e51ea60074263843705be1a8c25242258e4a16647a288c51ea23d3c1e281d707cd05467aa80e71e9205447a382cb1ebe58f4aff8e6e82a30d0403382cd0a8e039c013807b2c863d7c2b4856f1eae3d6c04e843d0c9605443d98877251e49343c9928b1eba128cb4983ad080a4e647374151804e01ec11682371e8a3d042cc81511cde0c4c4238849249a1e740428405034e0892165c34106d215a47ab856f1eb6192c04e82cd0a8e03e403d82cb1cde00ec32491a7069308b47a2432d86d23d7c2b48f570ade3d6c325843d013a0a0403382cd0a8e009c03d82bd051a0a547a38f4b067e0c6c19687b3251e224c402928b2822128c25286ed2d2617542e885d7106e3d041f596a0865b03e403d93b305cb08dc11c96a285830b341b0835b06c63d447a58f5f046a026c8bf4029acaa5022008cf4f05823d341aa834901360a24b528107075a01b403d83c900223d047ac80291dc657e4a1180a1263e227c7f34029824a0d5403d8547082e4bec0148f5e85830d24179809b05125a9408383ad00da0184013807b06d20b041768f4f1eba3d1c1e496a7051a3d042a382e507aa02041968f5300b60f321eac54700da009c01a803d1ea60f36aa0916d1eae15447aa42e588521e4c1728821075f0fa420a432d898a13249cb8f551eb61afca0442e5804e01ec3c9879910421f8499a90112d063d0a160c2892d4a0eb47a68fb9004e01ecb278f5108520b941608f4f07920f2c1e08f412cde4a84a3942e59ea23d2c0508f431ffa0fb449542c185125a941d68fb9004e0fa41c984151046209c3cb92832cde0f5c7a04289835a59aa13ac2751ce109de75c8f5a84eb04847a281251eb2097e7a78011875a0f241e283cb07823d040088f50844b0eb40ce41bf85d60d047dc80610d46451c43b854f1eba1adc7af41a38cee1a7a0c8c03b068a3ee473e80831e921e4c03687fd00f60d14a088e7d1e96442c7a440c9838e067c0ce85e50be2545a038c1a3023e39bc0c88f4d1eba3d3c0df80711e920bac1a08f451f72009c03d82250d461adc35786b51eaa13d437380c90ef613247a986991e8e0a0c16892630f26570c0d381ad2d323d041e19503033d032601380c91eb602349c08f40844b4e547ae407181ca1ae417183c900e23d020d1c1a31eb906fe09181a38ac65b5a0c8c35926ed0546013807b0b9e04ce0e0819e819f0d5412f40cd8d7e4d1c16f40cb90323d0a064c5571eaa137c9cb40af824a2732046cf451cde02340578a131e990236014807b011a0d649714029804e00a400c802b014a3d5c7ae85511eaa1adc26f94c6815f01b40578f48811b3d147378f4d011a151c03d80fb015e3d243ba80711ea210a4737808d035a033c06d8e771eba3d1c35c92d723725982057ce8b044902361b183651e923a2c7a84027805e04cc7aa80af1e86051c0a480270a8e15642ab85511ebe3d6c7ab861f087e1492013c0af1e8602347a080cd02520084013807b01923d6c0a880cb03223d7c13b856f01f6068c7ac9437263e047c7a28f4d1cde06b424b41a38346) (ReplayFast.packedGroup 6 0x3d7c7a58f5102fa3d642a7872505823d5426581911e8e213c00886a30e2900467ae80110dc90b06008817d1eb203341ad8f4b06c63d7c07c80931cde3d748b686bf1ea622441658f56802303341b18f5f051605f47ac835b1e96026c1b08f51067a3ee40498e6f098a06447a380112d3a13142a78fb9012639bc7ae82c10d46286417280931cde00f4b6742c19eba1c94196834a8023024c737828b1f72033419e83631ebe0d6c7a583611ea213140c88f47051a03ac03680271eba3d3c2718f5500220f5435e824c80233d4c0498e6f05163d3c7ae8fb9019a0cf41b18f5f06b63d2c1b08f51098a06447a3817d1eb201ec21b82c114320044a888f448583024c7378061004e01ec35186b3112a032494582c11e8105f60be84f51eb90896b3b8f548323026c030803b05da0c6c14280830f261e6c3fe881328224b041128377081a1c2c43b417d9eba03341ad8f4b06c63d7c145817d1eaa1afc9849383112211447ab87050dd6064450c93ad169e3d3a0c8cf4b06d2024c7378f4706660bb41fb417d819a0d6c7a5809b06c23d441b18f5f067a0a2c7dc80931cde01842ac817d03223d5c89084470a6a4744374902b091a529c02d87b31e8e2014a084191819a0d6c7a583631ebe1bac0be82d701f203ac14580931cde0f542028f471dba0642202c6990dc50f5603680931cde009c1768f471e9e0a3450c83cb049905f60498e6f1ea6132416b80cd06b63d2c145836902fa28645ce8f4682fb024c73780cd06b63d2c1b08f5100223d140be8f4e85cb59b48d342d7819a0d8c7af855906b63d2c04d83611ea20cf407c80eb00da0a2c7dc80931cde1a8c35e86b305ae0f547ab84151ea600f421b84c905ca4f2a1eacf5f1e96026c1b480931cde13fc375843d0e0a0b945f284c91ea60f547a3833307ef0c6c5d243d5804e09347a742e58d4615647dc80931cde0184013807b05da3d1c7a7824d1ea61324252928b01924a3c11a8f40849b0e74a0b40cd80da0a2c7dc80931cde018403d80cd1eb249f47ab809d05ca3d541268551087a0bb47ae80711e8e3d3c7af946924d239dc1e483c107960d1435186b31ea23d0439f8235251e4a2c25284ab098a13242e7950f1ea50b960668f5900da01ec2af80fb00563d7435f84df270509360668f5900da0a2c0498e6f00f609347ad8561221603ec7a580711ebe1bac8f084c503223d1ca3494c3127d09360668f590516009c03d80711ebe0934172822d046e3d147a0837983820672126c345087a154404e8fb9012639bc030802700f64a3c9458379115e09342554379868a3ee40498e6f00c24f4c3c9802700f61a8ca348f472b86069c94c8f4505125a62166c43f1e9d03367ae828b012639bc0668f550a960b3435186b91ebe0d14392832d06960bb47a3884f0e290d2e7dc80931cde0f0c01a8007007a00ec44a8f531e8e211c34c828d10260aec18c8378865b1c942a580931cde132c7dc87930f3a20fc42e8588859b03347aa828b06d2024c737807b28d23d1c01d82ed07861e6c409966305be0cb4a4a4225867e0892145cf4d1eba10141458f4906aa0332145c3d51eb23d34202806f00f60d2c145854f0a923d7c7ab8359014a03ea145cf4d051652d47af428b9e9a0a2c1fb8f4b068e0f547ac82cd012639bc030844101364a3c9518933075a0d2c7a7840500de009c03d84431eae029407d83571ea20ecc7b88f4088873d3414583f71e960d1c1ea8f59059a024c73780610882026c3da886f0f5111067a78f4d1fbe0d5c1c1434b87ee3d2c1438347012639bc7a783d51eb20b347a6840500c203e42a3856b0aca15b47ad8f571ebe0d2c21fd379046e3d021a5c09b0f662014967834a87ef024c737843f05d20fdc7a3443f87aa3d641668f4d080a01bc145807b1e9e10fc97f83f70a8e15ac2b2856d1e8e3d6c7ab8f5f05060274a66834f249a110c937443f9e9e0f547ac82cd1e9a1014037828b1eba024c737806100f63d2c04d834722e24a8c9268441087e03ec2a3856b0f663d6c221d37929623d0221fcf4b014a24f421f8f5688833d2c04d82cd012639bc030835906ae3d7c7a88fdf22fd10fe35886b70e0a3d7c375893e87ef0fdc7a643d587aa3d3221cc2b50dcd105627588ca880b10141eacf5d07aa5b5a202c3d5082a10147a5441b875a58cc7a04415882a3d5c7aa8f590ae60a2c0498e6f25da21049488287068e1e1ca5a8f4f1ebe3f7c1a58357259d10567aa8f590a96024c73784cb059a0f541458061004e01ec05292fb1e9210147a58383296a3d3c1ab8f5f1ea23f7cb3f928b254612a445885cf075a0eccb2e440580f6284c97f43f786a615d21f5d5b925620ce21ebc25f1e890f5607c83828787132c97543818ae2133429492f708724bac3848793106a141a145c28b1e921a8c7ae94b51ebe1a9c7aa965511220e047ac8ea309aa150a1c0cee107010ebeb4c8f4487030b347ae94b51ebe0a2c7a486a71eaa1a8cb2a88911eae155404e834f012639bc7a5828705963d4c2229373097e54c489f8f5b06320d2c40294b108350b2e37585710aaa00f4266852929921a24370428b8d460d54a38947506720e02135c1a70339095691e82de849b59acb49409381263d72112c31b06f104761d781f68127024c7af811d1eaa139c36e801f154d04760498f5f04aa3d34acd95d71eb2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3341168f45286e47a41e1849d000e4e243fb40cd802203f40498e6f00c203541648f59099603320a8c02700f658ac75d819c819b4d0400083c2801b155c41f801101fa024c7378061095212ac265800d286e0d2443b4071804e01ec0c04011819a3d540df80110ad60b347ad4011837e01ec0a88f4104523d147f280cd1eaa024c737828b00223d2417581bf02a23d0411a8f5100f608bc7a180a100de08dc7ad91ef1ebe01c47ac94291e9608a40ef82250f261e6c9318813260a45c41bd81870d4656bc9908ee71eae14fca1e8dec82a3077c0388f5902a203347aa806f051600447a48341012639bc175802700f606940cf83ad034e08943c99263260a0b3c1698f4b000a1a8c05195af264203ec7ab8f5306be0e047af422583be01c47ac80cd1eaa024c737828b00223d241758fb9019602147a984c5088a12ea0efc1bf019a3d540ef8f41046e17a20efc0cd079906fe0388f5902a203347aa806f051600447a48341012639bc1758fb9004e01ec0ef8f4b037e3d4c01e84cd0196469c8a38793013a002c35192631eae2244ad782cf0aca0eb4a148f5107663d04302819c837f077c7a580a300e23d640a880cd1eaa01bc14580111e920d040498e6f05d63ee4030807b088a06fc947809d1eae1594a1480fb1ea20d7c11286a307c2451c26291f4844b03347aa809d1eae1594b6941bf83be3d2c05180711eb203347aa806f051601ec0df8225097a50a407d84bb1ea20d7c1f04225837e01c47ac8151019a3d540498e6f051600447a482eb1f7215b42b28f5f1eae1c9404e8225097e1a8c13596351ea1089614580111e920d047dc80931cde01840a880cd1eaa15947ab809d0f6a21bc17580711eb215b47af8725101e0c6407c81df1e961c4c37485e30bda57ba0efc0711eb205440668f55051600447a48341012639bc1758fb900c2026c8c0946b251e1a8c434879701963d4c22281bf112253147ab8f5f0dd61c9438941bf812639bc14580111e920bac0388f590f2e032c7a980cd09ae3d52065c03d099a4baa038c071019a3d542af806f012639bc14580111e920bac7dc807b044a0b2c16094291e96032c35184d51ea600f40df88530f2e4a8c03f817f260906fe11280cd1eaa157c06586a3097a10d40df8f571ebe01ec03782cb058250a47a586eb02a2141c2938592819706fc7ab8f5f019a3d542af807b00de089416582c128523d2c37580111e920a1c0a8828b0682024c73782eb004e45c43f7929110a20bfc1f485930a4e142430981df01950b2e0df8f57013a03347aa855f02a201bc14580111e920d040498e6f05d63ee403d82cb230209ac30b42cb851600447a483411f7206fc7ab809d012639bc0308151019a3d54175822500f61a8c26a912b1ea600f42f7926d0bf63d02135c151051600447a48341012639bc1758fb900c2009c03d926f23fe00141d683b324da09ac7a042c19ea208e41158f5b26623d12112c0cd044906fe0668f55037e00443518ecf002203347aa828b05823d44226855f02a23d241a08fb923ea48142e796b11e8217e43bb42c1819a3d54226855f02a201bc14580111e923ee403d94291e963d7426f92b911221a8cb5785ef2bca3d0411b8f5a837f59dc44841518a8e03347aa81511eb615349b48f5882a35b847af80cd1eaa39e42f38f5302a23d6426e935b28a905460498e6f007a03640668f55051600447a482eb0a9213349758f570f2606fcad740cd804e01ec06680d902a20b042e78181ac56067a066c02700f60b2c06683ad03023d040d2819d0bd607041a48f5a83030b2c03d82291e8a54447a7417f875a009c03d81a702fe5a5a066c2cb019a3d640498e6f05163ee40088f4906820bac16480711ebe1dec2648f531eba0b5c0be92891eae157420a417d834e009c03d85cf030205f216bc0111e9203347ac82c9012639bc14582eb06820b4c93187930fee21241658fb90ef613247a984c5004e01ec87f807f1e8e001c7d884ab1e8a173c0998f41046e4cc47ad42cb80223d240668f5905920a2c1a080931cde0bac7dc802700f6054416085cf034a067c1d681a71f4d0b26353819085830b242a885571eae0b047ad42c9819a3d6414580111e920d047dc82c903210b060668f590ac2024c73782c1098a1324b1c42c1819a3d6414580111e920d040498e6f05d63ee473e819082a303347ac8151032301c47af4151812639bc14580111e923d040668f5906820bac7dc8e7d0ab20b2426285d723c23d6a066c495051600447a48341012639bc1758fb900f658f40a884cb0a963d7c0668f4b01460d7c07d806b1e820644466823380c221dc94791a726821e4c9518005010a060c1674191846a0b047a840cd80223d240498e6f05160bacb1e8f5f092a05440668f5106ca06441608f4126e202847a182332a410b0611b9520832300447a482870136152c0498e6f09960a2c1a082eb1f720184013807b10ee4a3c9a087932546173c04282cf034e060c0be40cd80223d24143809b0a96024c73784cb05160d041758fb900c2009c03d80cd10ee4a3c9a087932546173c04282cf034e0ecc0bec19f1e8103362a580931cde132c14580111e920d041758fb9004e01ec11a8f41019a0b3c3fb92630f263c740428007034e067c2e79388819b08d420d401185163ee40498e6f019a0cf41b1835b06c2) (ReplayFast.packedGroup 6 0x3f407380931cde018443b926d0f26000c01e808524ee3d4c26582c4801300040068f41002203f407380931cde018417582e91e9a3d747a38f4f024a04847ac8f45035a08a40668877251e1e4c945958b00123d4c003800324e649dc16385cf112a3d54222934c819b00347a0801102423d1411480931cde06b404d80992c960332004c01101fa039c07080df012639bc013958b01023d4c265869900b63d54972937327a2111430183e7072a1efa000c00d1e82004407e80e7012639bc0308f51046a00047a6812502423d647a281ad00123d241d990ff1eba03547a3400980023d340048f5100eb024c73792b11e8e00ec0088275001a3d040908f45035a04947ac823501fa018493f95b91eba0a5c7a586bd2cfe1e5c1db40018012024c737800105da0bac0a88f47051a3d22000c01101fa024c7378061001a3d047a8823500024a3c951927910ee1f6c3c9800901ce01c47a9811d1e920ecc87791ff093a06040df86a300ea003c1e194a31eaa173c990411d8012024c737811d00763d1c1468011030f039416e411d801200347a08f51046a024c7378061002203f400088770f2601c47a980e5004e01ec93696991e8a39dc0c38f4680e3024c737803d023900060048f51001a3d0400880e501c2009c04d809d0002002c7a58f5700e23d1c147933b1ea6054408e879324c6060473b8f4883030ecc1674151802203940498e6f05d60b747a4411d802203f40498e6f004e01ec065807f286e0eba038c009001a3d047a880931cde0bb40388f49076624a2038d6c7001300347a08f51046a004407e80e1012639bc01383ad00e23d240c0809b013a00247a58f57052a04747a9933b1e8e05447ac9437024a3d147a681ad03110546013809b1e960a5404e8f570022038499d8f4701323d0c00483ad001a3d0407380930ae205447a68127030e1e4c3e094a30b9e4f447aa910703c23d6a0c3c01101ce061a0c4c18924aa570a08ec181001200041d6800d1e8208d400880fd012639bc08e8f4d024a04847ac8f45099a06b4a398080823b060404c8f43013a3d5c04d8f4b00120eb40068f41046a00440498e6f004e01ec0ef94371e8a06b4214818925761f2410088270239077e112883f1eba0a5400880e528ea1ebc0ef4225812639bc266801101ce21647ae94751e9e1ae4359875707823d7c39f92450c42149ca9b4181875a00347a08235002203f407280931cde018443b928f0f261f6c9459279037e05440c08f4d1ea6032c1768f5d1e8e5304a3481df9eaa1a8c15441bf801a3d0411a801101fa024c7378061004e01ec7ac9437024a3d147a6928508524ef47a19685202106060068f41046a024c7378061002203f443b879301ce038406f80270ae205447a681271e9e0f041e581811e8e061eb2f852f1ea90606146941682a300440498e6f02420f5a038c3ad001a3d047a88235002203f407380931cde018403890ef21fe0bac7a38f5d1e9a04947ac80d5819a21dc94792730f264a8c001800f2b16020416a8f5309961a8c9b98f54819b00440928f59001a3d0407e80931cde026c0048f4b03121fac9008f530f32562a038c3ad001a3d047a88235002203f407380931cde06b47a2943702423d341758071019a3d4c9e88f55099608cc000800b26fa3c72066c03d019613348d387930016498c1674071801a0af43ac838b07c5003600880fd012639bc030802700f601c42e7800d024a04847ac8f45019a20fc0c380d52d320a247a78f49078e17bc7a88f5504560d3426589ee81ab06047a48151030e0334008800d02423d1407e80931cde01847a783c71ea208ac1a68877013603547a54187802200340928f5900e2152c2a696251ea903560c08f49012639bc0c38f4f05d23d1c7ae8011001a04947ac80fd0fd63d4cac5879d10ba03520c3c1811e9205441d680cd1042004400681211e8a061c1f483b51ea208ac1a68418830f06047a480cd24c605441d693051e9621ac008800d02423d140928f5900e2173c07e80931cde51447a3828321fe22a492980d7069e3d447af87750c9e3d6a0c0cebb02a300340388011012639bc0c08f4904ea1d540a8418180e20f34066883f002200340908f45024a3d6403885cf01fa024c73780270996152c752831309523d7c7ab86a3129e3d2c1a38843045a09da0a8c0cd107e004400681251eb201c42e780e5012639bc13a92b10d463d1c3d3927f0bea0a047aa925328690336008800d00e2024c73780cd1e9209d43aa85e5247a49fcb3980cd90b21e4c0498e6f019a0ba47ae8f471e9e0356008800d02423d140928f5900e203f407380e101be024c737802700f617bc2f285f10bd603247aa91f71eb61a54265854b049a198c2c18f530a4e3a6495684550cfa147a066c011001a04847a281251eb201c42e780fd012639bc2f785eb1eaa3d6c265854b045a021406681a7069a3d3ca138f50801b01c41e68f4d02a23d241a080931cde0bac03885cf01aa1e4c41f9263001a060416482d10026129a0c0c0710b9e03543c9883f001a3d340a88f490682024c737801105d6498c0138f59024e152c2518013059e0eb49968f4e801b03543c98f4d02a23d241a080710b9e024c73784cb1eb20b242f5800d1eb50356013807b01aa58ac0ce40d59e9a05447a480710b9e0eb4b148341012639bc17580110aae)) (q (ReplayFast.packedGroup 6 0xc3c18a835f0afd0b3616682cf1d8a0ba484f42cf85da0b9c76142cda1263b04175909085970734ac342c9805a006c15d42c5809a0242160c30906710a9e2bd872683c305c40f0429582e2285a145c40904b63b9a144c75b06e64afa142d50507510a0624185cc84ef19f436c95b90dfd09d612d949a84d71d840d887cd117d097e1f2937a849b19fc25b86ce846745dc89d83ed210d08b625a94de844b01f478b41e18566285a0efc65f29b900460088f9b1f0e0c6c7c941bfa08a3fe40d58f128323091c91a418d872655920c4c7350e7a0f720c2d5070dfd05fe07a82de82fb0e440b08a1c82a31c243934127861a51ec9b6411d8e6e1cd40ba85cd0752036e22c958081b313a42e640d78036058497840d586121c0a068c0330d0a0c3406640cf82ee406450b40cd8a2a1c0a049c2b302ee0ea2046c0c101ca04644398310810b565c31e86391c55020e01991bf287101ee070921902464cec2a04075a4d6489c71540718a7a150c014c1190181009e384866f0de100460089133063e43b2008c321063a438a006c35506f9002e27e861080130154aa04003813e02ecab1400180120eb40058f49001a3d04000801100064ac47a396bd2d69000e04980030002009c00840098126000c00080110012009e7a68127068a0642004c00b1e9200040068f41002201c47a880091e965af47a3828d019d00260388f5100163d24004800d1e82024c73780031e8a06b400880fd004e0a540148f4325a200ec7a3926906564592038c011024a3d640058f49001200347a080931cde000c7a281ad0002036c06b80fd06a247547af807f0f26478ca024029a8b6586c1c2400b801a3d040498e6f00063d140d6801101fa002c7a392d90f2a1f9400083411e9a0dfc18c82a6801700041a08f4d068e002c7a540098002024c73780091e920d041a382e91e9a3d2c7a3800b86560dfa004c0031e8a000406d801101be024c737807b00123d441a196b91e9a3d6412f80748013000406d80088007000400881211e9a0d0c7a8833f1e960d147af83412d223d22000c011000202347aa800b000650dcb3d854d0bd1002e0668f4d012639bc17580831e91000e0008093019a004409380291eae3d140468f55001a3d04737800b1e92000c3c987c124c659dc8fa88910b9e1a8c276889c805300347a080930aaa154c04240039e8a002c7a4800d1e82024c73781ad019a00440938f4d005200040468f5501fa01fc038967700063d4c26a87490d46173caea92011139002e014801101ca594c0068f41012639bc0d680cd1e9a00a400880fd01ca01ecae187930f361ff440980d11e96254c0058f5081a300a4000808d1eaa23248dc4083819a3d3400080931cde020cb1740cd800202347aa801101ca01ec09284171eb23d7c2a48f57089a3d7427186dc805300041d680291e9203342a68f5b011a3d542f3967a819b00347a08011012639bc7ac9437024a3d1444d8f4c80530eb40468f5501b200347a0801101fa024c73780831e8e00a47ac9437024a3d147a681ad2b861e4c3e0818d0b9e4c247ae4029811a3d542a6854f1eb63d7c3658028811b00347a080110126152c2ac85571eb250dc042cf5f011a3d6a041c28d0022039416f8f5d29821ae48af8f548013593c0068f41002203f407280931cde0b7417192411e8e0bb47a68f5d024a048435f8f591e8a3d540c28eb6800300247a480010022039403d8f4f078a49a4339400b850a5a52004c0931cde01ec0428f470506004407e80e500020024041879324c60b3c1d6800b0ffa03347a696951e960b440068f4101a2500ca7c822f1e85002e0428f4705060024041879324c60b3c000801101fa024c737806102fe002c43b4083810a3d1c14180931cde00ec0048001001a3d0400880fd01ce01fc04181ad098a3d3c7a294370242032c1e18f4d1ea63d547ae811d27a211149b985cf0bc61a8c8ec94d7285e53c2042c009001a3d0400880e1012639bc0138085035a3d14a1b80d50f26032c7a981510fee4a8c926884902fa026c04e8f4b15623d5a0bec0931cde00440068f41035a3d14a1b80cb1ea603f4030928f296205f47ad8e791eaa132c99f83c282a30024008800d1e82024c7378085035a3d14a1b80d50f26032c7a9805b02a23d3c0d38587059d05460498e6f01963d4c00880e101be009c140800500660f0c2228f5481ab00040498e6f001a3d04004801101fa0184931800b10ee08dc3b68f5a8017026c04c800b1e963d0c3cf82ce810b03347a68009000200347a08011012639bc06880d5046e08a47ad8f45286e02143c9879d24c621740a88f552c7a49d20a8c011001a3d041148f45286e08dc7ad822f1e86002400080e701c2037c0498e6f004e4f2408e81511ea6599c2c2415180b61114019828123ee0b442fb86a326410476008800d1e8208a47a29437046e3d6c0498e6f099a39e47a94085802200347a082291e8a50dc11b8f5b01fa024c737958b010a3d4c8f48e791ea903560668f4d001200347a0801101fa039c0498e6f00c221dc947926d26fe1e4c95180050b9e021416884c5093e1a8c2608f5481a300347a0801101fa024c737809b013203447a58f430f3e1fd2066c009000200347a0801101fa024c73781211e8a08a43fa83ad019a026c04c9648819b00347a0801102423d1411481251eb2) (q (ReplayFast.packedGroup 6 0x549c8c786e70dbe12bc36c424b86ae4ad2089d5471ff203940718117022a044c8a690bd1e2600e40d78331040248c41d3873d0e6e1e9c888888d04950cc608a90bd1ff2044c78981af0072045c8a680fd2a8e0cc482293af210a04b41018227029e49443de84290f3245cc994834122210cc608a90bd1ff2044c78981af0072045c8a680fd01c603941148ff90256551c91883a72756421410192510852092e213917282373c4c10080610236041c85e416dac0a05b407785512a0908e60899399231d0706034814d2a8e014c04f82010406219c84283a72b323a1c0b6815588d2506203fc3ab03a64bca030cf1300c248c403b81c12a8901867fc8f1300720eac91882012a8e41140df812b00c2053c84287b70f7a1f043e7879900fe44443d5932922e650b48a6407fa48256e48b99365227101867fc8039040204ac0a787bd0f321eec3d187b700c20e9c39b873d075648c4aa382151f42025c07f8529015602b418c807f02aa45348bd94512562116c89c8779222104ce920911080ef0e9c1c892311ff204cc0d38076826748c4aa3821b00d63fe4842812d013200e403083a707220eac1488201029e1edc09980fd01fe04247d0914d00a60cc400694510066444489c84350ef104ce7fc803904024214096814f0f7a1e641d3839107560204007815522f613248c185ef026608720aac29100b60aec34c918e82373c4c7fc9045037e04ac3dc407f8256040c01f814f0f6e1eec3e087a301560c7489c8e7f2b8e44443389172801f0eac26282b3001e3c4c0e28090801f010c1d383ab056648c4aa3821b2a0a10d41c884c500fe0ab400785bf056a3fe401c811b230613248bd95410912462429394e9275e42140aa8159a17a08f41bc41559ff204b41018eb9029e46343db88350665046e01c80432a0a10d41c885ef06a2503422681a5026645ec8429189049642f422e812d231a080c199814f0f7a215203fcff9034e0b1408d8f1280ef06bc03f400f898a0c647fc80771e26003c0d3811b835e06fc03fc19d047a42f2007c319098a01dc7898039001e05640aa8201025604b482293af2109003e18c84c500ee3c4c01c87bb0f7a1e8c3cc807f217a003c7d080ff0156080410492712109003e18c84c500ee3c4c197833122724534007849a80ff1ef43cc87bb0f460c6426280771e2600e40838e9d00fe3e8419783312272003c8a640779d0e024408d8fa1034e42f474e820d007e573c3d1400f808601dc03e82eb231e4444920837b05c245cc8c886bf230613242ac917b2a824624375800f046208e411a9085231a41142f5940a801f0424030833f0a9210343de800f02a9166609285968b2727ac2c4c4770dc9161e1f8881723651616204881b07e11606aa693768237046c98b457f8db64402270c73b0e7206640a5418983120d84270457582961e822b9cb1b1c860a0468f8639163115be6a18639164d15b631b863f17090fc620483f08ad73f8449c902c8acb581490f81f68ac72cb431e8635166115869c685448abf099412d8b1e8abb56f42e6455bab7a3eea26dc4db1b1e2e0c12d8abe8aa7399475f8b96897728b4594826516890f3ea4283bf8bd606369d793fa82db051c0fe415f871e01bc3018607097603b40af856b221e1cdc39e877702da0a04301860723ea12ec2b589a501ee039c07c873d00de17340b68487031905b607b80f901da45641ca842682bf057c0b68032831b181c2e5848d009e0154a0e818d077e0f3ca65827b03b106061a681808aa31444af34549813655c227cc02d09f1151e11887a487a7152cb2d434187a60d02126c755049914d6197922c826708f4099452f8cfa43e2294c0ff2b8113de01b95dc859713dc16541ff848607fa285c02b289914261288ef68a0f3b24373450580d256221cbc3972a4513e600d952889e705a485944ed8cf2446a227c6211f1502c60588ee8888b111422785cc8323187c0c844eb80ae48ba274c055088e14e424644e787f6038c07295431e5a04ecb0d44e18e6a274226fc4770a79136e26d825d04ca2cda26dcf631519135638393d8899b0da42b8872a898f102425344c18e9a127c33582c70d5912ae3a58f0289534ebc1f144a78712244a252c75321be0e4c20e8f00894350ec3ad449d8cea27b224cc2c7224d125e2d690192685125628884710a8511461f2959902d648c2221c5150e061c0439c87690c45110632b91a0887f1c649df443d8ea654d220dc1f125e1106633e8681062d105e15a9174882b14543ee85bb02f201640289482881b026c953440580b257da1fbc675206d09561ee83df06c209521f4d0a1206606b477243e186e645421ebc73d0b5e16c48e581a30b920ea21eac2a11f7d0f361c593e48797101c3bb43c39c8a00ca1dbc38911550ed632a85b312dd0ebe45188870d550e16031806103650e062b0854086fb16b428a87dd0b99023633b80cd0346520c1478053065e02321bdc6b92b410dde23b86a086a301bc872434b8a5a414200ec01d005a05e21a4c17102c21e821a0c24906c2109a199c55328650cb61e1854b235d0c8602b80530441027604e906885f30a1c40082f8863f0bd48e3413f827e3ca217fcf030b521aaa174c69b26da19e47b342e587165054a3342e3a7de52b216bc2b5229d0b5609d81f885a7014406142d18b7616e48e542cf8062) (ReplayFast.packedGroup 6 0xcdc98c41c188a650520dfc0330a3e052433e873e835f06a4adb800f24160f04026926101ca51a408f80df26664834278828d054201a429f80410c163914019814922d64b2433481af1c2641bc70441af835e25ac6b741af92d641bc6b341a1895e068401941a9ab6e003c1e0804d24c20394a3480df051a01a40d480d3237e06bc0dec0331c8a182a0d7c04d24c20394a3481a901be0a3403495b7001e0f0406991bf074606748b5860a835301a4026926101be0394a3495b7001e0f041d1819d24161d5c98e419d8e7215d20c5c6610eed026e017814929c10106296834b033a3d92007c0412b6e0e2cadb804d24c20394a34875701be01a41ee800f0f4204ec1d3400f809a4984adb80e528d21d5c07180df25e60a34034873f074e05248df800f02f216e427390dd10310106adb804d24c20394a3480df051a01a4020838b01a646fc1d3813f0c1501060c595b7009a498407294690eae13c404d9319063248c4020867f24161b3a0cec53320bd0106adb804d24c20394a348757023e03f407380df26664834979828d001e1acc33e905520c640fc7b4902d2036419482e819d0082089c2a783450f890676293852d0a3e41442998f64831756dc026926101ca51a43ab80df051a01a436284af072a003c1d34187a9b21694981844f253e1004292416d91ee2d320accc25174e0dbc5ec414f85be0394a439260828f06dc09c8863033d04ce0e183c92b6d046e9bb80f90b3104562e491ec8227146c8ac410da3861cfa083c6372061040e143834705f5030e061822f045208d483540c38186089c11890228187405c80a40ad8ada2d6431c8e0081371b6c46e409983ea023e2dd814a81170f4c9e6939c810309141fc960480ff32fc679849f19c901de07180f70b2d01968d4913d0dd64692031c8910e0101860c3808e801f01a40258f6e801b3fe40309547001a4ebc842812d013201ac91883ab074e086c1488391001e453494a945125623e8489c9111007e0824143806500c601dc21a803300b645ec21b918324b217bc0d24077825a02643bf87810fa61ef49b2814f22e6069c124819c80c700fc1c8806b06320acca8284350efe1e8c0558e9d01fe42f40de8f12801f0e9c1c883ab05220034aa39231043601849d7908500d63fe400791730492067403182b3248254148888435010201dc084810d00fe3c4a040c0611ff200fc01c80451f423c4c8bd81131f5611a4047407780ca0c640d3812d013201dc7d0832f22720a1c74d87810f2a1ef4994814f1e26070403fc08b217901de096820925b9018e91883a7072200340079173049206740d387370e7a0eac7fc80612a8e4ebc842812d00fe571c7d09139007e0824081831d25b9003e1d38391075648c47fc80612a8e00349d79085025a02641a18231001e01fc7d0803f0412040c2a391391cfe513c88880f506be01940ce9191034e053c3db87bb0f9e21dc9e987a303c615648c480ad0c264d9c8c1400f874e0e441d5923100c2551c00693af210a3fe4159800f00c6069c0ce80e3047a498485e88ad1e25018e9d79085046204b40318f13011642f4101810d08522c5492883ed007e44e41978fa080c70e444568158801b0184aa38ff9208a018c0958077001a027c08a80c3229a48c41d583a700a601fc7d5873b05220e4418c832f02da44e4842809b067e08bc11c8f13037e00e4084810705f20fb4888806d14320b74351836323221bfc08d87950f861eb4040818b0ab2155426285cf230647d48c4411ba5221f4417e81e50dd6184c8c492092676460c8bd85592775041e01c9173248244449948795249e082c0a740c3801a018494a83aa801b0eac7fc8fa1007e01dc822812b00c2551c0068319074e0e4493890850412041c8a681030185041e03b80612a8e00341d3839124e242149188319208a0cac1f5811b227244440a382f922e500367fc8fa1007e01dc822812b00c2551c083914d02420034888811b028e45cc33887c3249e053c1049085047604ca0a3c23f06ae109c1c5875307bd046e0d3920d037d041e7fc8fa1007e01dc82280612a8e041c1478e7f289e0dd488880f522e60ecc0a390850412046c095933d24c9051e0308133a7560e9a083cfa11ff201dc03095472272041c104908524e2051c1d3411b834e4aa40df4107863a040c7fc803f208a04ac061c0ab0f461eec0a781a725e606fa03fc06100a6044c06040779ff2411485e81a900c2551c91883ab074e01dc7d0809f00a6044c94a80c3229a05b40869085040608e478981d90072288c12582eb026645ca03bc229035204ac01f820d0202053c3dd87a30fbe02b431b826880c30184111807704720eaa03bc3a707220eac1488061217a48c410095471ff23c4c01c81af020e01fc8b9822b0236092c82280770436088c02981132a0a027c0ff8eb9231a502c2f791830aae173c85e8f13020e3fe40d781eb274e4cec28b917b01f6132419e8842849708ac095814f24a21edc21487c1229a19c4958911082373fe4789803900d6010c08d407f80c2088caa39231075649048888061217a3fe478981af00720e9c100809f00a6044c125914d26521e54927814f025604b4822908500d607fca0595052622144419880c480c301fc0304331a462490419780bf056a0e9c1c882910e761cdc39e954700a6550c3b5876d0dfe)))) (q (q (ReplayFast.packedGroup 6 0x20cc12881c91d1a551c4b3826f12f50c76302824885fb181c12442f984f60924148c60713d109be204842c83b3059c0ec4183830609ec0d3860b141e1c3c31689dc849b0e34641424b8542278c4a88fbf056a27820c1c1a701de038413e8249004201b403580691faa539430081750e1e0994810824b13e2060c2eb897120760f643b994e2849701ac3878265204201a403683e905f206f431c890484930084036806b00d2010c79b824d08b20924137824b05da05bc48688ed04b60fa4810829112ca0be61d98ee6849303bc070824904f90bb60ba8fd70b990a46036806b07b2101ca4d42498492092a13dc6350e1d092612684590086180c38782490b5a18b44dc424981de0384124424d837a010c12689c304f60a440e4824b0e1e18b44dc85ad0b9a120431b89b08497010c12589b4852343dc13dc06b00d209bc13d89b50b9605bc7868f9f11d909ee137814d1e6e010c4b287470eb622dc430862f0b8626e42ce8a0f136d09be035806904f5093602189651e6e00840358069004a1a24126840504de094413dc1d91d2223b2137c0432a8e3cec4bb424d849a26d402180ef01c201ac0348f0d04de26dc30188ed04fa3e7a137cf37008625943a3806d221a01ac82083b322de1d6c45a83b100de45e42eb85d322fa1e1406e87750ee619a436c89c4849b16fc021824b8c5e26e450786088493422c13d40218042262a0dec75329c500860de89a3135a1d0c12486df135624b407880e107060084037806d00d23b6415a894706da452c88186a7094106f60de8249804203c4070806d00d224b41c1919c837b06f401086db135a267c4cc89610e8e1d7433682ed134d08f644493e2837b008407880e100da01a41509047125900864d58021049206f43879083047a23ac305863905223aca11ec70f04de262a0dec249131603cc077870f0cc218dc4c681bd0b5a11d42e68639052106f6126870e804326b4321898b01de01bc03680210496268c3a782f914261b6c4cf892d05da269c11e87071e1e1ddc39c873b23ce1c3c4c881bd0c8a0a8415189930752251c312833b066a516c0f894a485db01bc036867d0e323c3a11ec24b1346262c17c86db133e24b4336823d00da01ac03487450eba128417682e711b2175c75342f98496268c3a7864300de01b403580690da6537c36a8707133e19a48f389910e8a54343ae84a105da24b2125c70f04961c244d387070c86262c17e8605132219144c982f929fa1ce44b742fd8c8609244c886451326182c2d6896f05f318dc4c6429182ea242a11ec23d1321092e4c5824b0e1e09be303824d8c6a263a125c7430eb622f43c586430e1e0a9c4c68249132219144c9860b0b5a26944b784ff1e12269a124c98b047b283c30089930c5e263a11cc06d00d60f9c1c58a9e822707c411c89d7022643f211cc73d028e0c3420142358cb21f9a0e1c1c31e723be48d6421b8e761cdc39e86d52186201a105c05b273d073637e870306be57420e1c26f2c063cba0dbc1b71a1615ec68b41b78aee15f469241a188123c0c85b9238830f52242498e4a829f20347de4133a6da2222030c37317b5003e026800f058a0a3403081cd290d047e39f861b0ace54da044d0b51f36081483f400f809a13c404481cd2b6e4984072946909f60e841d184e5241a1d5c007817b07ba488c98c9333066e57b420e8ed681130a340448a19009a053a044c089051a13c4099821b023e15c41ce9269001e05ec0268069036e465c9f183ff06b656e40d087570416498499980e301ce061c29f81c311ba1b3c98c867f2ac610043bb86610c022d420e1c6c301a6050c8df860a837f18ec71b41b7811206fc044828d04360e74934800f02f6013403482db0416498499980df036e050c33a8419038506de007817b011249a410581b684630dac1b98c9884375adc90641d186e60dbc56841bf83ae56da0c7c4370471047e08f81d70111047e0db804d24c2047c06f95b7075a022414684f102660e740e886a3001e131403485cf096a050c33a87a1263243540948229031e1f2c42481bf200625d480441bf86320134930811f2b6e0eb499993c31f6d06de026926101be0a3427880690352182a099c08924d2013414680690d7a1acc35c839d0266521c93080df01c6039c0d7818b02874eb4aba413381120a34026839d0d721acc35e926900d20b74adb923f01d603e430282348137026c40c4089874e02241c595b681130224146804d00d20e9c1c582dd01d60d8c11e400f851a0134034800f037e08c40db813304920e9caa3814307160b7410d959901ea0d8c12681a4849306dc1244231801e0a341188a192a661d4c1044249a90e286211fd02d209a10a481f423d900e12bca82423980ce15649464235835e062a118c28d037e003c27281cd03ae0e9c1c59313100d082e3ab820987164b4a0f2c87708cd06fe007808981124e620dec745289106be39f81478b7616e401940419a0236842048d50801f003cadb83d10266013493080e528d2037c1468069074e04e41e18146801f003c026926101be13c41468069074601040d4d1bf0b9901062789333009a498408f8069241a56dc06f80e501ce51a400792690782482c0d4828d030e010429f82a1035e2fd40df8149037906fe3ab873f259219a48378bee830f0a340d087570382061c0df8f050387) (q (ReplayFast.packedGroup 6 0x11400281830dbe56ac07880e10706010c010806b00d203bc1b9818101e60a841d186951d1e0834218882d105e20c440488b90f1648e44ae91b7270a0bcc38386ff036508360c1806b004a0f9c1c5806d052103ce07880e1070601140c195ab0dbe03bc0c0802507ce0e2c079806d00d6068c3918291036703c40118311004200141b98183004a0f9c34981b312ba287c89a89888367008400283730ec204144608957106649720c0c183004a0f9c097c2b503460602077c0f101c20e0c0c1802507ce03bc1d181a3025e060619a86931dd904be010818314421d844608833000a00941f3838b00da01ac009895881df00845108761118220cc078800501c20e0c012804300d601a407784171d1e4af44ac40ef800a00841b58373004a105c4ac40d9804206c4021404581e203841c1804480bf52fc1068f8c808b010c0028025004203bc070806d00d21c3c13e8265297d010e01280430e1e283c31688f48087009447f802511e600840c1800500da01ac3af83e711820e2c3a9883307c6101c215837311f900ee18e841680270a4492e4005804a001447040078e124e12002d50b0e1e00143008920800b0014010870f04ca03bc01280e104fa04bc166950b01e6182c18e80d9126e004c2d682fc800b0084387826501de0094070827d025e0b34002831d000e004e03780691e7a3b32003c70f004209940028025059a0c7449b812f01de182c89b80e104fa542c07980690bae3acc330861d0b9a13bc49c8fe0800b0114010870f04ca03bc01280e104fa542c03480051d9613bc76a40058b9e0114010870f04ca03bc01280e104fa04bc1668201008603cc03781ab000a1f8c3f2883f0f9e1e5427b80071fba43348648f810626085c8699071297a08bc09881b2800f173c0c1804300de4bac003803b00263f6c1d190988027152c2514005825e06ac2e7804500421c3c13280ef004a038413e82f90306010c02f818100260014141832d1fba0e8c84d41818e1e03bc01280e104fa008413280452a1604bc0d58183030209ec1d18fd909de3f8213dd50b212e13bc84e41818e1e0114a858601128209ec01d82ab01ba18d44f1405faa1601bc86384ef21a10116010870f04ca03bc01280e104fa0be40978941030601bc0348761118220cc0228ecd219a06ac0658fdb0f26498c1d190990506060421640458042250403484590ec222fc3e6870f04ca03bc01280e104fa04bc166820100be3b440da814d0256011419883d3108218d49278156866303cc07780690b9e175c305951d1da5017e21b845900421c3c13280ef004a038413e812f059a010c07981ab007a017c305831d0b9a3f742d6832d05fb19842eb8eb280bf00f421b80211282542c0348761118220cc45f88750e1e0994077802501c209f417c812f0086017c2e78601065a199c11b85570c6a4d74216843311aa21241a695e10f690be609782cd004a010c01080ef01c201bc03680690e1e09f413290a51d8606ac7e882f9214e0bf4851803d086e0cb42e7831d82ea182a17ec0ef004a038413e806d2a1613bc85442f981de0094070827d00da542c27a90a88367184c0f1412f804206c4036806b025e009407780e104fa4072097c27b1276008409781b184ca1c3a097c02501de0384037806b025e09f4813412f92821d0c3ad88bf0f9a06c40d98039004a03bc07086a5025e09f4a858025008601ac81684f509de40a48128437065a173c305412f807205344a0875b116a0b34100950b004a010c07780e100d616fc13e902d09ea13bc81485cd25d6166c3ca8785249e04bc0ab42cd8e1e18e44804291880e1d4c1f1427f8e7a173213dc9410306009411c840711c20084a4e870e8497095c0c740158c2a00520dec4092abe46ea085c6df1dbd04163a18104804b060c1f28043037a00944e541058e121282012c10b037a010c4e489650e8e00840d380f101c201b4034892f070647041b988b7117a230440487fb0f1620cc01281051dbe1b9412587070941092e037806d1e21009602189c9125e1d1c037806d00d2009400b848f0dce456c8b191091e0e4ed42a582c71071042e0de8043139225943a381a7004203c4070806f00da01a412589c3125e1b9c1c183731dbe458c8848f07276a0a842a582c702164eeca23424b837a010c4e48021008606f44b281a7125e47041b9816f116e22f446088090ff61e2c4198105142e55cc4bb410580420dcc02188d100be0a8415a82f112960ca49c291bd24ba041429484110f2e45fa0dec1bd04f609fc150824b059a1d1c15a8607004201bc036893513ce0bf414484a129ee1c1c36d86d2849709ec1488607037a1d1c0108017004609fc15d8319054209ec037806d13c224d44f38373049612843ae87070cd23c3a166c27b052109fe01082f904f6181c48881bd13d21d1c0368069126a1c3c13f8261059a0da479242f984f60a4417c827b037a00840b38a170c0e25ec8e084090f110bf6867895085f309ec0108607126a0dcc4f3424983aa4ffa0ecc0bf067507260e78a16837b1c3c303863512cd060e0c1827b039223c4124860101de0724070827d030609ec47888ff004223cc3af88b7037a207447281d902ea0874aa381db07e223a20ecc18303921c3c31c88de839309ec01082f90e1e0bf418e81c90c7224420e4c06b00d207644ed875f1182) (ReplayFast.packedGroup 6 0xdbc250409b80c2044418981750b9a0d841c78391013607acace84f300aa020c28b80e328dd07ae1ce820a81370184088831306c205d42e686e701361e9c0f5409b8e761ddc0ba80e501ea03e41ac835f0e3a4884a3e8337066a148402a839d134a026c1b141eb80c2044418986e706c205d42e687770c0607ac07380f70e3615a41c1929f134a0cd4a1082a1073a08cc27341eb87d20874b0d940b01f60e0c91081eb29fe0e7476f8bdf0c5a2f721b0c1750b9a4fac1d3844b23ee016c27982bb017e1232189c17506261734307875127b20d5c2ff8445298a4e4c1a8805b22e90d5eaa295b2862705d4249411180c204440ba849b0ea6108c746838b246244dc8ba83c72ad647dc2e6873f0c1e104c225805b0bfe0b2424693ff017e57c4b2c841928f9044603086e702ea126c21380e501f20cf41b2836106ba0d5c2cb84eb0ece044439e956b26de0e9a11bcdd70626356a088c603034e05d424d85cd27a21b4c0888237071e0e4428b80550a53016c279959c8a2f05d404183d92406269440c423782ea17349f5873f08960b248fb805b01c21a1a088c17528fa0cd419b80b9091a13a4017844b134a5aec1ce9543001a41248c991511ff6461c83c854d022208dc0958ff289d701840ba849b084e0394203913704fa55ac11185cd09d2183c4d29543284252047c482a10cd213ac285d06f09ef37243168dd089d7375c6ad8dcb293a2a62273cd111a32385468a436386b20d8c1af919d04662eea251c04307c5126e122919e89271cf49fe4467803a0ea222dc1f905aa0b2450b44539b9606a63168dc4800b00140d4409b800a026a0d7c005035d051e0028146833b00140ce4143800a050a228c00509d50f5e00283d6889f00142284127800a049a16bc00505ad0a16002828485a3001416842e3800a0b8a09fc005027d113600287a088530014a494349800a0d2220dc00529c10b9600282e4800700140014009800a0022209c005282d1036002933a815f00140574083800a020a200c0050801102e00293ee880b001477a43f9800a56621f7c0052ac50fae00294f287d3001479143dd800a546a0b1c00502c50f66002954087a7001441443cd800a0f321e8c0052a090f3e0029154879700148a743c3800a16321e0c00521550ee600288da87330014a3d4395800a142a1bcc005287d0d3600288c6859b00148e542bd800a473207dc00501f500ce0028032836700148df41b1911e2212030c1b31aaa36cc16680611b6a06c46dd8db51b7a018474681671972285c3738bdb0e8e0a847df875d051236dc33682bd0a5e36e20d8cdbb1b7a36cc54a82650ec222dc460887b106618dc2818da318b602fc0d88db901b20b041ea8db6836352244ca8459054206c21a5c373068b096c21943438d064f020d9c2ef0c12018496181b2868303849f343339b960ccc6d4433f8612110a199c57b27be2f82198c36b1f790cb68fa86d886273b9c66042fd8ea20f3a17cc1db12310bbe31e863516890b0e17a928685230f1cacf406180c236f431a8dd080c301846dd86351b9d09ee3838e4a80c309ec962829105de19541618d551b6636bc3a28061059b18e459f42c38caa190c293863d0c6a2d146ac8dbf0b3a1d143ad88b7116a230440e8865106617741618cbf0eb6230441988bd0f1627044de82cd1d1a1cac54b854b04c6160c792842b10ba102caed42efa58a0a4417c8d551b660bbc65c8639167e3a34308406185de32e47468a9504ca018479242f985224b1417c86351ab21d844608833117a1e2c3a982cd0e5210ac38383ca85f318d431e8d59197e2d148e088b71182207441982c285df0e248e084090c7222dc45e88c129362cfc40e878b106619941f7842b237a0bcc1b4947d18b50b361b98bde858710248dd842b05e60da41b7947d18b90aae1c483f1081225a4915842d0262081c0f187cf0c810a4668686351a1d0a0e05a955884ff19f4abd414f829e265213dc1b31b6218b46d94239817e0ce2117c78b05de1ca2106c2f5236d06ce31786351b8506c6a84900703b204947c241959ce60a8c1b5814f829e220a0c3c501030d064e8eb843e83070e6418683fc8303031c9c38053034504e61cd8193013103364b78e7b0e720332089c005019e16b40f881750226569420d40cd8a2a03349cd8626825f1b9434e40f38dca4fca078cdbd103e375a077c005028e26fc01940d1800a1234ad281f501a10386002932a81b31c647e1408b8a0620c43c5938480df559c111406d8bae022a035c00502e25462034c1211dc1011609c819e80874c940cf4025856a4202011c27f075100860ba827f27d5005e1c482c308260ee2009c7071ef900160c18045000a00940098239080e1a8c1f383ad004203c4070806f00da005c01180691e6e13bc36d8a15070628841b9804312ba0aec92e8e47054620b487390e921b2202415489df032a211a021c021000a01140c1806900263cdc51083730db6285407880e1070600941f3875700de01b4021882d106221ec3c587290e0e1b64334868d05421a4c20c833480870084002818300d2004c5108373004a08e42038043036210c2034c183004a004c11c840700420364a4d40138306009402283e701e203841c195ab0dbe01a4009812f12a9004e01080690306286c3b088c11066001401283e7071601b4035801280d3))) (q (ReplayFast.packedGroup 6 0x175633d850a8ba70d54ae945d1a43a04f22e1c6350c6e37922ddc031003e0aea2d4c5ab0bfd169e3f385670b05166631d8e22888316cc220429d853a1c022c6d3ed2b7e1f9a2c1c5ad0fb915d60d9873e8adb16cc32b94dc849f066c12745698c6a18ec5f645598c622d722abc68f16a515562d6873e872b007c1ca454daa9625fa285c1770a15152639c85f30d9d151e31786351a6d14fe03582228a671ce436285fe8a5b18bc7264517827607f2285c165006507de21281f687270e4c1ff954b07c513de20e8730811f07bc04744eb8e421c7c07d44e98c6a181c5fd44e78c6e18d46f144d585420762266c14705c9129e777844c872f0e5ca9a449396c218f45bf434d869a0e921b0c13f206d0d062da8428867f04ec0bc42f98a2601c2177c2ef05f22cfa196c995062b1164150802086270e340f089d703da0d0217cc2ef0c7236ca13dd2a322e109d628d86fc846f0cb49df40d185360c5204dc5ab0851018604d831301a209ec03082750c06034417c823701360d9431c86331ba236fc3af88c110660cfc62e816f06de140c373837f041e3fd219fc75f116e21ec6e185ad067e3734a44845902de173213ac0d105f2026c03082750c1d09ee31c8dce84eb0d9431c86331ba22a5c6e183b50caa26943b082751b9a13fc45b8407111e0d82068c2f9046e026c0308b4b04f6180c5a08b450e8a0d943168b4302de16b448782810b9a50e422c80d11fee2d2213dc27b0c1d114e3a7844d0e7d0be604d82f8846f026c189806108a6180c11b809b05f2133426a80610b7e026c229860305f208dc266849309ce0182249c493197618fc3ad88b7118218e431984a7103a20cc15544cd89262d2c5a08745099a139e0b79230899b0d94581816f099909ee04d8061168e09ec5944237846e0f94229c60f01360c4c04d82f900c209ec22984d58c723742229c09b00c21d8445b888f0c660d9431c8dc3152e0ed432a89a504ea373427f840706c319b426a86ee84f72d2c5a28a2d0ec2527431688b706ca101c5a1888f076a19544d28b4927b213fc13d42f9968e18e46e5423788a6026c03082f9039e180c11b83611976124c2538313099b1d8445b881d08120fc4a4d81db040e2d143168b430b5a56942e69043169108de6888d5b168e372c660840904c208da17cc09b0c1e0d8417c8313965218e46ac42f9894e124c3b088b7103a0c4c17c83f0894f2c0c31c8cbe89272c5c31c8d0e86271d8445b881d2466124c20483f10626526a24dc14b050200ca249cb030c6632f21b2c3650c7e18e46d34453813601841f385bf0c060d8465d875b116e230440e883306ca18cc31f86391a16354c1558cb686cb2d1431b8b3c86c3374431c8b4a8667173401185b10b5e0acc156803285fb195417e4313840e12ea11ad59d074e0acc156873d28720fe210ec74f0e321dda089c65d01f501be03782208137018404d8113046a10bc253821d06c2356210ec2350136018410e8113085e129c22984f70dce0cca089c11306263562089c09b00c208740b4823506ca10bc8a981130dce4234199c06102d2285c1509225085e1d847df88c11066075411180530a6a4c649f1852f080e318492e8be2846b087404d82351bba01841998dd4846b018404d821d02d208d46ac831314220d863168d56862718dc6a9423580c2026c10e8169046a020e05f822103da454c0f08a17055a020a11ac061013608740b4823509ee018418983338ec222dc43d8332846b07c4484823513ca1482199c16922a60e340f08a17023a0d8415681b286270ccc6eb421d8136018410e8313085e373c31686371b8e129c6d5431380c2026c2498d5b0626357a249c061013608742178493094e10bc030849b062613da253c5151211126e6eb8a9918be372c1b782651e4a1d0c3a387451ba633046e0867d209d124e0308365062636b431b8dd086271d8445b887b071a04749f582a120de19a4189873e86cb372c31b8da8848f05d4aa34241899a542210ec09b00c225cc1c6817503c24fac73a82ad0ea610741f7844b000906a6204826529aa129a04dc06112e601840ba809b03521cf446783a726de533a0d4c06102ea026c2e68e790352090474682471a32357c6ee8dd1198e102431b8dad02e650e410e83d118c60e9c1b78e470dce07541bf86652169091e03081751d1a173422c876101ba22dc43d881d023a1a441b082a107564dbc37381db0436330c68983f11ab909060ba860f048219547c493eb0cd20a8428541a9813601840ba8d111bae356c6e58761116e207431b8da902e650e41e883a703523a349b78cc103b60fc20d4cdcb0c1e19540d44241a99e183c123824086c71c648e44359817e53ea10ed3ff017e0944a6581db0b0901560ea81690b9a4ffc2798055091904463918776813701840ba811101361d4c746838b0eee45d410e83138b56183a119d54b2b6508762e691f70c1e112c2098eef2726531204dc06102220c4c0ba809b0e6a1cdc2e693eb074e4dbc27981db09d214d44d2845300c205d439a85cd09d21cdc9f582a10e661c0c273811d10f221c494d88bd0ec2357c1f88cc68137018408883130c0605d43bb87070dce026c39c873d0b5a16c42d793eb074e53ec150805300660ab4146911726de076c229821d1a32357c6638ddb0b0e2f9a10ecfbf20de37646ae8c610e5a) (q (ReplayFast.packedGroup 6 0x1e6c66f47898e8e1d6c4608833085e1f943c48acb1a9a39841328f3a8fcb2aac63b8e331c2e389a3c4c7e5081218d43c4842a8fcb310c53f8e171a7d1f8e6f386371c4d177690e8f888ba318d46c7452b8ba205e20a8c0ad06ca1774784800702a214ac2be8c688cb3223c21787db0cb218d46288d8d063e341232cc6350cb11f6e6268d7b1aee0c7c68143bd9a060bd462642f7a76a04142bd8e54845f31d4a5c8d2c826f1d241178558802b470445a8815116e20743a3838907e2261c17b83b7077a04dc00a47d98c9e1024a4e8c868faf18e454447d194b252e453d41138cbe044a1d8c59d0e8e0ec21eec9af0d3a1cec1ee46ada89219b47fb85df85421164379422f8e1208ba1d8c66f1e36127c35683b10bbd0f769c783dc8cf719ec582863116111f3e0ed83f10ccd17564f689d30baa17623e2c7c516011f1e59c826517091e76a4082e30d3e1cec04942d7935e55bcab486a1090e0b5a3bcc7c71f063b6c6c547118e7a1e72189d3150625020e0ba80828a671ccc29945498eaa15220d0c74303410ee62d783b8879f0f3c324c9730ef1190e36d92f8889325cc388422d8db608b208ac449022913e601784f88b5f19e432445098b5e50e217fc74b05fd01ee05a807a813b190c284406780ce02723e5c38b2c31049e051812687af46141eb42e3935e0b8a200d19708010f4e1e986ec8f93332c31b8ce48de708e437990068f8f2ccc518826516fd1f165858265144d1f0e02c9360879f25cc1e745a79bea52246f890568a3f160c28f80f727f2169a2e4c44b09230164248458d81ee16322bac74f0ae911f6049921a88d711f423594810e1e0f2c2e483c089171cfc22585c909151efe3a487b58f7a1ed206dc0db05d91cc631c86330c7e1cc23c2c4750c1d17063368ff70b821e123dec42f0e911ee667b863519bd1ed632c86351af6337c7198c790c9e34c22bac44d0ae910a67ce85b308511ece15083a320961a42326c42f0c9a1d36316863916e919363a6864c8f631cf4a1c879c8f5f2ccc31c8d8a8f5b168c1db47ab99b618d467847a98e261ea4643863518e51ea63a3875b117a1e2c32791bd0afa34ea3d2cfed18dd1e8e70b8d288f432bb431c8c2c8f070e3c3ce850b0b9a11643c1479f99a218dc678479d871e142c14083d08f3733645338ca51c2e30aa3cccc4d187a31b42638a548f2f46f433285028f2b192c3ca8fed05ea151a3cacc6f05ea349c3168d288f27335c31a94a88f1f4b1c711478986de322a3acc74f096a16cc3ac46c796ae1b1c31f8dfe8f0f241c31c896c8f071d8445b887b0d922d4c81a948916ae1b1c55f828b1a7d0d861f389f3074e0ab41a483608f032aec31c8a308cff2c8431c8d3a89d313a460744af8cfe12bc23485b92bbd1dfe3a781ae88cf0ac423345698ad22fe431b8be88efb08b498992f88da31d3c368477b9cc218dc708477982ea008435cc5cd05721ae23b7c63319dd1d7e20393c506491d76741873e8da31c8436847598caa53bc9fd416d91ee05b431f86331bbd15662ac86350c7a2e022acce250c722d8a0b6c8f70ab205b23abccf10c722c323a6c6331c7d1d263a48b670c7238a23a4c6350c7a2e1239ac4b52ad219d47cb822c8e6333dc6c882ab1a8101b685f90bd1ef242e485d806d20411a4e1d28693075107a64bf93e303d24ba407d472fa3f6518c50b41f383e61cbc313873d2aad1cbe0f986288e5b0cac9f14727856605ac50b434d871a0d34aa347259f8e3dac7bb90668e2b3fc46f186311c311c4e6c586bf8c6a35d22ccc6510ac655cc58d44e78e861afa1cdc4e70b3237ea04cc39b01310206040824527f20e9a388c17505da0e9c387c47d08d60f42382c4f905991bc63788ccf0c76336237accf50c6a3372378c6370c6a3322377c4410b6652dc84746ed874a0eac0b883d08dc301ac1e883a68dbb4ac436946c98d9218e431f8cce8dab299c31e8a268d9f2c0431e8ca48ca3194466c8639160d041e0838bed0c722b6a366c38d23f64f841fe46cb874a0e9c164961688cf0e3c23346c9960a18dc58546c796ae2e0a116c7550459124e5b084931c451b0e32b960b17f11afe3a2874719cd1af631886371c811aee60e8bb117462f0c3278bd48baf175c19a46b9856206ca35ac5b105991ac63198e488d571aac5ac863116f51aae31f86331bed1a9e239838f0a151a9650b91fb0d2705bc1f3468d82323eaa33dc63f0c663332339cc531b2a0bd4683467198d618dc64346679a7618dc690466384360f0232ec5b7059919662178e611b2233dc646864f1a81195e31e863515c1194631e8fc08c9f0bd44c3464d885e2dfa2edc6970bb5192ea0d8c7f20151926238869a8c8b0ce419a811705a5190681593590a3b1c6c28e45f5a8ea17d21c9c753083a4374a3a83928c3f04f40bc461d80a6015c111461b87d2088a30ccad7177207745e7461789021a6a0adc15b011d185656086351559170e2e18dfd0c763892306c60d1c5218dc6f4460d8c6a4d522fec40724b917ee09d92108bab19e42ea45f98bde13f22fbc4fd01ce130a2fac2df06aa0cd22f8cc150c6a2ffa2f6c0e501f2165216bc50b05ad0616a3a81848bd306641f145e7ab76096c1308abc8bbb17745c0863f1bf9177631c863716a9176e2e2873e8baf3eac19b44bb89762ca457892bd15b10f3616686790799) (ReplayFast.packedGroup 6 0x4a5c06586430cea079440293a306da18e42b88729215e266c4cb899d1ab240d482986330e1a1c2c307825304b21d4432a807d0902175450094190b5a173ca20813d0a0a3c520f2c4bb15de2cc42be93a28197032c0f286db22a243041b6825d18a1079631c8d8c81972bbc59a836d0db6454201ec0cb0d46025400a87470eb6230441983e708763cec0f284670e8e1d6c460883308763cec0f286a71dce103c2088433117e1f341c283e704f2430401e860f0dca0e34154c6751f21079615492bd188900f62df8689098a11ec27a84fb09c642e485e95e11d8e42ec01e854b086e0792353ca0d0c72248a065c09501951a8e04a801507ce0d861b08417856a105c3e193f08877096c3e34361935e0ad420b8297a7e21a9c1d24095802a0d8404a829708761a8c1b993df0e8e1d6c4608833085e10ac21984090cca29e2351c42f0fed1966215810f0e1a1c2c208925a88771d1c3ad88bd10fe0f9c32c929727be0d4421d86bb04ce15ec2be8a9311de4fc423883d2887715c479586a30876182a35dcabd0afa2a6a351cabd0af62a8232cca470c6a0d44522418f8db6184204ac361002a1d1c3ad88b7103a0f9c547809514ba52e42178a80812b2a3c3a3875b118220cc45b881d056a47ec2c88a8080f31b9404a84c509f6138c2778eff2296452403c818e84af104412b84308c870dfc3728c550b330db48a8436186c200543a3875b118220cc45e878b10fe0f9c14b859906fe1ed432c826386e64a5c1f087290e0e1c34308860b09c6190c26284ef229602548a4824b84c6092c219465986c200542cc842f0f6a0f9c2b4914107a611c430586110cf208b425686bb2ac213fc784429786c200543a3875b116e166430586590c2208b636d822d0efa0a5c349c2b113e5167e3ff8bd08b330f9c232c9af27e20f4c236861088af0764034c069047110ee36d873486c300541f3835185da25cc23983d285ef2ab431e8a3685571d1c3ad88c1106622dc40e8a3723f618fc540863305550aa6574828b178d01ce386870b24b500563a3875b116e21ec1f3801500e60a9415489950f010aa615091fb0fe628a431c8a78854b1f5c515407387ce00540238279054a0bdc3bc90c10dce1b7c27d84f509c613bc26286a31d8e42f485d90b900e60aa421b8841107611942938b5285ef0f9c02387470eb6230441988b710f6265415091fb05ee1d241b9859885ef0f9c3a3875b116e21ec4ca82a123f6011c46088330b7e0bdc1b987f30abe10ca17bc7470eb6230441988b7103a1fcc3988b24854b00543d780150ac600543a3875b116e0f9c43d8995054247ec81a9053122a16b42a887830d25032e6c886391671011e13c8a4121821b9c36f84fb09ea13bc27186a31d8e42f485c90bb01964c3415440158e8e1d6c45a8815116e21ec1f3859f002a011c15282f7157618d455442f78e8e1d6c45b888f10f622d44ca8fe9054227cc397838705ee1ab42e08a5485ef1d1c3ad88c1106618341b993df2ae629e42bd8a74854b291c31a8a44808f25cca80817505da112410582a10566551c1d386e7132a29ec1a8821b149246cc5624015886a184421a80470b3e1d1c3ad88b710f60f9c00a842f0fa22654a448fe9054211644f9873d070e1cec3cc85cf0fde450437684ad08ae14443254015886a011c2cf83e7002a0a948a082f727be15c4a84846908f21bb415686e085ef38b431a8e58854b1d1c3ad88c1106622f443f860d06e64f7c94b957305ee275470282a51a410bde3a382f70af627f469d82a5871a07841b0860a802b1d1c3ad88b5102a22dc447887b0cda2654a4493db0d5a0a8415289f30e5e0e1c455843b0c1a4f7c2e08759098e00523accd1b0af634a221ac3e72a0205d422482c506ae1b9c78b904903563fea023c59f0e8e1d6c45b888f10f622d41f38759085e1f44336899529124f6c150804713e645041c386ed0f32170421a85cf002a2ef23acc7470eb2303c31a8bfa8eb31d6c45b888f0d5a15a22cfc7470eb622f43c588b710f60f9c403859f15162a3c4ca94891fd20a8422c8a532a020904543863b1509167e1f38747100e167c03086e700fa3c5c30882c52a01167e1f38747100e11243ac842f0e2611243a3875b117a21fc45b887b0cda26547f482a10fd6315c4a48c4d18721bb494b83b718aa167c2578c4e8eb30f9c2248747100e1d64389480d8c6a362a3acc3e708921d1c3ad88bd10fe22dc44786ad101a4a5c30587591023203c6b947598c7618bc6b487591ac5203e31b8d60901b35ec31d8d6c900f1d6c45b887b17a62f444ca82a12a021ffe31a8bcc88cf119c1c691fb2a8e1ffc830480598a2312412e807d218218dc7638c4b24161752400cad70c722f423ffc2b9067d1ff623983d08ff342541b482e7066a56e485047f7947e193c51d47d9a48256e49f147d18e8e1d6c4608833116e207421787d10fb231045e090db1a751fd6a8483d929d1082ea80817504160bb23f9d1c1118220cc45a88150e8e102479d89fb08560b9c5204799a38222d440a88b7103a1d1ca2485c10f3252e41518bbc8fdf1d1c7fb91c1116e19b4455843b116a17048e088b7111e4f6c3a38ff72892011c33680150ad20a8c61e47eb8fd60a8c626863b18951fae5e6863b1795090612081d88fcb1d8445e88c10f1620cc3cd8635185a33dc0038cf28f37))))) (q (q (q (ReplayFast.packedGroup 6 0xe241fa81db1b22059c110934b21e109366bf87470eb6356431d8d65133a22d443288bd10fe02fc1d88d8d0c5e19d46c182b7092a059c11081ef00660e3c50e424b848e089402a86350e8e1d6c45e878b1aaa203c6bd857d0e560da49e78c4d056a0762123c2250e8e01543ad88b7002a091c6b98d7f0b3a18ec6b28f051b1a19bc1db8d0502ce05f42174247844a1d1c02a875b116e223c00a824702ce18d4782817d085e1f6a0bec9af056a05f450e873b071e0e6434f42258e8e0154126824b044909363a3875b116e223c43d8d731afe362c31d859d0cda52244ca8d65076e11641508d050de610ba125c6bf0eb622dc44786ad0c6a31348e2859e848f0154112c635101d082e38883a680ab005402a8169041e557482c891509f205ce16683ce80ab1d1c3ad88b710f601546c5832d2911015600a8607044a05a410589a10a121d1c3ad88b7101218b46c285ad02e61c441d383cb03aa015427982a129d6314c3398326844b082c31b8d66841f1204324420b8e8e0796a2483151fed06d62178d28830f1d1c6268d751fd22f32039cb6b0c6638e2023c463030d005e15a847b0f39005600a801714de2ecc6588761118220cc0238015002e1d8445b887b07ce1bd41a8803d19f5011e587834506e633fa00bc01507ce1d1c3ad88c11066011c5468a4b002e296c1b5925d080e102453f91fb0fb21b349f1897f06a6551481c401787ce00540238a8d1496005c51a8639157d005e18c87470eb6230441988b5102a22dc40e820100e629fc1c4840907e23cec4fd8987002e0eec215922b057e0bec09883711006499c3f081e30c5a09a2039c8fb048e2aac8fd81e1055a1b84317863b156e2a8c0f885b90a2218a2023c1b500e6011c0f280150e8e1d6c460883309b64af464b8432836b01cc02381e5002a1d1c3ad88c110662e94573825b0a0630820a6c0570fd1011e03987470eb62304419801503ca011c0a681b508120a2c2158373172506d6591834b1a9905365e2828b15cd011e1f3801500e60794aa3814d23f60ad43ec87470eb6230441988bf0f9a136c13c804704d606d485082eb076610c20f2c073002a063e59b86391b1d041631e8d7880fb01f463b4079974a06f45e2407380f201cc00a83e701221e2206dd25d192e10aa04acba518422f141b7957280fb49742048d2e80f301cc3a3875b118220cc45b881d002a0f9c03c89af06a20ad49f883d323f616442388d2f0c76348a03cc01500e601e403e80950c6a304c72b86350e8e1d6c4608833116e21ec5038e6114060dcc9ef8f25085612842b8854f081e5424aed845910de43d438b40958e8e2ff471983731e4a0994713407d8e8e01f404a863b1c220dcc79282651bfd01e600a87470eb622dc43d83e700f200f460c40959bce389c3188265293a387479d8407049a34ba03ecbfd0c762fc2039c01507ce01f4039809186a2082a03ec01513520f9c03e835127e20f4c6bc84710c7635aa03ec7470eb622dc43d8d95007a01ce2e88d78807b036ca804015802a00f45308a3d0ec222dc4608809106601f4528836b257a47145358073144e1b5431f821114ca0ca415085d480e7005401e8a61147a1d84460883300fa294492e92bd045622f43c588e711c6080453893df270a043c332807280fb005401e8a61147a0f9c538807d144e18e4534407d8ec222f43c583730e521c1c0828a6d27be01f4535825314d215f4531407d8ec222dc447887b0cda41bca4482a108b254043798a670c76299201ec015007a01f40488761118220cc04a818f06d64af41a287c4831f2bb41a58c34812301f400a8b010c7232aa03ec03d002a0f9c0f2809506fe083c1a8807d06d645440c787e480fb251461a83d306e60f84082801f18621b6c614809100fa3bfa107c0950416083c8e287aa841f0dfc3b088c1106622f43c588b710f6250c61a8c2f18560dcc1f0948929161ca408286e709c61c34125914a83cb00f400a83e71752309c659837f238a0db46569151020a0d440c78cae812b1d844608833176a2e642818265175900f61f3803d06c2025401e80150ec2230441983e704f2079421980cb0eae44a43fc41e584b61f12065cbad0c722b4a04ac03d002a0f9c4b18b010ec222dc43d809523f60e9431f8633194632a42a887110d9d025615082b5132a32b201ec3e7007a0d44232403d802a00f203cd50108920acc03086e70122089201ec4350f561d8445b888f10f619b483794890542116437986f0802b0f9c3a3875b118220cc00a8095007a1a8c1bf82a500f2032c31c8a4706e610ac2198407040e0844107907b1f2a3fbcaa2813b24860144063903902f24fe43ec85d481971d1c3ad88c1106622f43c581d1144a041439585031466199413340798e8e1d6c4608833116e20245268a3714ba18f41b592bd0c720bdc8a881e50d2a0aaa01ec095002a0f9c01e80cb0d4601e41bf87470eb6230441988bd0f1621fc131838480f30f9c1bf87470eb6230441988bd0f1621fc45b881d04f20e141b9929707c20d143948257215e1c3403c82650cea1b6c57c860f29723e441c6855e870b1d1c3ad88c110662904281825995a218e45d042538db6488c2bf83e109ae1b72065c03d012a0054351856307ce032a0f2c211041e0ca47f782a10b961a7a065c37f0e8e1d6c4608833117a1e2c43f82791002) (q (ReplayFast.packedGroup 6 0x151a161c64b0c5a52e469342a58e8e1d6c45b881d116a124c58d838908120fc4a5c85c108223b9a112c38d0e8e1d6c45b887b09262dcc4ca82a1142e05ac0ae8385085218e48078558830f0a941128015036e061c0b391530762008c21782a10c061d1c2cf875b116e2024177863518a234141618d9085df31346bd83bd250d0a9600a82ef0045061e0c380150046180c3a382a50e25061e11280150046180c0c342b7856a0ea415b873b25c10ade15a89af07520a1439d82b6844b005401181b7044a0bbe3018562854b5114087422582ce454c11282b5076108963a38224845b1d6c45b888f10f608b2145c57d00c1089630182250eb622dc44786ad101908963ad88bd0f1622dc43d8d751af63fdc4ca8459044908b63368ff70bbe26520f9c63f0c622cba0dacc71297206d20dbc023002a0bbc15281f32382230441988bd0f1621fc0118015085e180c14583710ad2183400383730b8610ac1168409036d0dc631d863718e2193c69442a5854a008c00a82ef8c062d42152c023002a180c17782a51bdd0bbe00a80230c0607cc8e088c110661d1c6f7860d0ad24b0c1b893df06e63fdc1778f250a6219946f042ef802a3fdc31a860528b107ce01180150c0607cc40842a5856a059c1d4873b0d3e0e3c0be94e7135e180c988844727ea47c429f41f38c6a18ec6b2410f8c0a0182034c16f04ad015628882cc8047008c3a380550eb622dc40e8015021e01a40f98431054a2c6c32783f11e760bbc10382fb8c6a2be2177cc3d15ea093463842a5802a0154011810f00d207cc21887470eb6230441988bd0f16069c152863d0c6a245c57c891b05f61ef2152c1f316e60e3498a84310e8e1d6c4608833117a1e2c43f88b710121ef415282b10572103c0038558854b4c5450b816b02ba102c34f847705de0a945af8bf918e24af41b5925d04221d7a218c7470eb6230441988b7103a0ee615a859116360a7e15a89af071a1c9c50b815d05c6102c2388033060a0cd419c829f022e56d20f9c1f3077110461038af48773124c1dc86570c7a18d443e8af887730e1431c8bf910fa31c21c2cadd10fa2bd20f9c1f3045f1d1c3ad88c1106622dc40e849316365124150859083e71d1c3ad88c110664c54393849316e63fdca2484590542285c36b815d06020c1401981470a2250642a181f30c4604641e191e080d3043c011874700aa1d6c45e878b10fe22dc40e801500d210bc1c287bf000e08bc7828608800f001c94b83b90c6a2e82207c6750efd0ee60039297173d0ec64f9873b07220e3c34f8471090a00ca1c2c01500aa008c0878069085e1d1c3ad88c110661efc1b087a900c213a41b8c74727be0dcc792842b0cca102469d43618e8e1d6c4608833116a512415089f3070e17041a5864f0812578c215434b987a21f45de406982ce1d1c3ad88b7111e4ffc35680bf04a23cec1a58361056a01a4a7643619a5618d469d434b871a284450e81e58f1e4b1c896410f80462d44011874700aa1d6c4608833002a069c10081e5085e15a4306837327be1284792842b0cca153c087870d082210244be898124b5079600a816703ca008c155c17d0c1107960118055002a07945a8828b885e0a2c0b387470eb622dc336944905420ea41c387ef115616742b4887d18ca18dc63841e580462d44011874700aa1d6c45b881d002a059c0f282ab0cce0fc48758f3a8557059c3a3875b118220cc45a9449054215a41d483870b8218341b993df085610243ac41e580464c541c681e10e5e0ab46f784f9028e43f448e81af08aa00ca011c01502de079401185d513a6054624086b88047005402a87470eb60794155816f04ae22f43c586072aba05443a7832d00460ac415c800507a2176a011d55d0046121c1e5432d922a273a155c16f04ae1d1c3ad88b7103a25cc1a88649079e10bc9b7847309020b340ed81ef07e2556a126c2611e75079602a801502de07941968607049a0d2c3a3875b118220cc03083610cfe1a94326901905561fa46438c0f0bfa4f8a1b0c64f190e18e457d434b82de09340b786070a121d1c3ad88b7103a01847e583330e2208d424185c5038e092c24d803303b60fc433f81f505560d1671f863316fd0aae31c82ab15c50cb60f2801502de2d4c126c7470499079600a816f0e8e01543ad88b7103a20244b981e5065a142438893eb255e0a84124842f26de07540ed822307e2029c5e09477188109264b9816f0a121c4412492ae865b1d1c02a81e5065a10bc145432d802a1d1c02a860703ca25cc0b7875b116e207443d833308b256f49a285c50b4e0cb4206862903b60fc44848666865b540439787cf26dd0c9e3b383fc862b039498142a5854a582a117c22f0c6a32243278d3c836f347c6928c3b036e46f202ec47900b90bee281938506de19648de42bf8d622e32155c639171a0a962be93de8517199c327867084a70ad44d793f1074a11b423f83d084970ab4142405584a601541258609002a05bc829903504d712049f642638902175428486b50b99095e4d782b50f3a2874aae848707a1094e12586090e8e015400a816f20a64fb422c8ff70f5d09363368ff720de116415080228497015400a86070ac5091e201960905a909062d782cd07710896150824080ab01543a380150eb622dc404881d044a091c1258d73049a10bc6288d0505ea) (ReplayFast.packedGroup 6 0xa442a642c586be0c3a161c6ff0e02029407042af858e1c92153c0590c3d0a7e02b91f70e7e114433c82ba8153271c4d98979129a243c05489ba84f700bc00f817884df163c137824080cb0a7c03284c904f500e60e18060806f00e401b8000854b016402d83aa853f3cd477e86eb1e7d0a2e602849f183d09ee8d891ab0dd6450a105c5cb08de082a137c0df01da165a131d48d058a0eaa117cf17231e132c8c3422d8a160e9a112cbf50a023032107c2f518f5083631e862f16f907ce337870905fd06f61d283a700ae47920dbc6c507bd06d61d782a682f705ec2ec41878d7a37cc3168dfc82f7274c240955d1ece014c00282af0182039c08c8525242d05ce0b9863f0c622bda0b9caf30c66319a0b4c1690c7e18c458e41699a3a18cc58c413783e6358c3198b2a823b2b7c3178adc821f076411c8353253d032e98889190a2207bc019403d8f0a4fb2003c007007a0054587863919e90056003803d002a032c67486030de9032e01e80070196334c67f8cf5196200543a2875b116e22f443d878b0dea18b40b4860719da33149f6857d08b2120439591bd19f60da461984d50d21032e003803d19fe33d4658857b2b0900f6065803d000e005403c865102ce0adc8a983b1085e0a843dc810f12be202a087c10f0c6a32ac616820d1939043e6158ca5041a326a082c6351859036e151836b029d032e00a8007007a036c06587ab020a18d461691c51759041661591c51755032e0038761116e005401e80db020a1d5c3d091c5019504160b78509101221ec4b9842f0e224fac1508995195a2ebc6178331193d036e3b080db116e05bc124887b0eae1e1ca4484590665036e3b088b7111e21ec32887ab0cda41bc2ef9488807b001c00a803d0de21b24011832d02d2041204ad55d02e500f600380150de21b2430181690f921d1401193ed08b23fdc3cf4023a2624412003c03d000e005401186c7031e01e64e9816f04c5008e003803d00461d1c21780790eb622f4460878b1066025406d8409188634fc6a692bd0cca46f2082c3cf2aba1c1203ccd8f0c6a18dc6bc820f1ad501562bd91bc807b1d1c02a875b118220cc0118007002a00f403c8b8b1922395c13092bd183101e63a3875b118220cc45a8815116e207403c8b790c2604141c4840907e246ec4fd842d077648ac103813115fa078c0de925d0fa63efc13d4105964618e469f40798e8e1d6c45b887b16f2063c0b792250b5a1ecc50b403d8e8e01543ad88c1106622dc40e8023000e00540b3842f007a01f46a2403d8046001c02a842f002a059c3a3875b118220cc45b881d007a01e431a8d3f00fb10241f890eb085901e63a3875b118220cc03e8bfc807b059c01e9153085e1d1c3ad88b7103a202443d85090e224abc9f582c9023a125c03780a726de076c1f88c4328f22f1201ec03d0fc618ec09b403d885e059c3a3875b118220cc45b881d101221ec01e8df527da13cc22c9203014e511c0ed807907e251e46214055800e363c02a86351af101560038d8f00aa18e459b40558e8e001c6c780151b2a008c02a816f0eb622dc43d89a90a121c4408e93eb092e18b46c34055800e35ac31b8d8e8047001c3a380150046015408782b500d20a7c082875b116e230440e88330b222c8c31e8d2e820b01a40828b36821f01540118007002a043c0c3818f0e8e1d6c4608833116a205445b881d02de06d431c8509141234fc1998711071210241f8859109060eec0ed82ad02f606cc24d41b58e8e1d6c4608833116a205448f8b8b16462b9c199840913f6116421582e7288d061e0038023030e063e0c7863d0c72389a0c7cb650c6a2e0a0c3c0150e4e4c540038055004605bc91286a50a120ab401981c701322de2087c0070046063a02ac023000e1b1a011c0070e8e0054011875b116e20740b38055017e08840ed83f1049202fc110810f0f4a284431a8d3e821f389c3168d2f03e2387202ac055000e043c09bc6351bfd043e31d80558046001c00a805500d2389c6f38e330af64f7c5fe4055800e1f8c3a38023000e00540b489730666116402a8dff1c0e38445f8944701ba0a8470693df08d60a2a02ac0150046001c3bd86370c0e304c030857927bd008e0038d8f000e18dc6b586351af2092400a400780aa005401181370c06043c3a381870eb62304419800706e209bc31e82fa800f180c1c687470eb622f43c5887f0e92001c5b985590b660fda02ac1b7002a008c09b8603021e1d1c0c3875b116e20742178fcf076206d402a82ee836b3f3c21787470eb622dc40e81b505860156988891903de015209bc0150046061c08781370c06089431e863509262be443e8656844b08941524137802a008c0c387470eb622dc087842f0c06207409b863505de24640ed83f106c234ea09bc7470eb622dc40e81b5058624640ed83f1069634aa087c747030e1d6c4608833116e20740db8023002a043c30183b9021e06dc00a8167056d043e0118187002a043c09b8603045d04de0878023002a180c393838d0e8e1d6c45e849316e604dc21481f51231043e0db80230e8e061c3ad88b7103a005411680bf070a059c11081db07e2351c69d8bc127be15f40874385817e059c98a9555071a1c9c50b82ad0ea200cc20994af200d09be57a8c71187a098413743718e8e1d6c45b881d29722c6a177c64b2972))) (q (ReplayFast.packedGroup 6 0x183a35bd55d0b751ad63aa8c090ddd15fe7358c930afe36646a4879119f914365ca86391cc511ae48a93ed08d6183a01ec5ad007a245483e850a8843151c29743b784c22c921bcc3b71a750a5698a8a17052a05840358183061a1dac1614301871a024c30783010842107c3b683790a1a2692180d31527c61004b06830107865062358caff0c72323a356c68907511aae7278d39190a39441b78026841f34cc6708d7d18f638dc10787908bb334cc2ec8d7c8d131cf439b873b072213540e680bb0a2a01ba333c6891b311346268869e8bb331ec7178e37269238d2127c0fb02261094127458d80e255e42c644858e760f44242869e86fb176462c408b88ea193c83a837d0cb640f42ec85df0cce022c31c8e630e12397a353d1530caa03ba22ecd411b22102467b40f188ba03c2351ce370d2318d473246899a92102467e457f8afe39a2290c6070b5a14849f645838e061bf438e944e8a3f147c7d685828cff2c142048b188a3b0b0c28e87028ce73e3c37746718e361bfa2aec5ab0c0215722eec5b70bb909162d9865512321f749fc824529324f62336d3ed0e1e183a2eccc370bb2323a333cb1316e22c9c0d48b868cbb26bc205465b95062b3c52f8a73152227d456645c38b86366232cc7330ec61bf2239c4732429195eaa188cf0eed193e6a88acf1b42340471e81a91cc90c3e187837501ea03e438e818a8aef454c2bb464d861e0dd474080f501f2062a2e1c5c31cb50fce32d91a085830fcc02882c083573a3c7e98ec50356407a060cf6700a200a4060853d01ce3c7a239c4730a15148e243919489a3112c26844ad895a148a13ac2c30146038413a803289b7136c28546438aa21a1ca47462f81c200cc7d682c484b7099412d460d8c1a3efc38a460d9c3618bc31d8df28b3b523c7d2931081973e7406544a5894a437c0fa87ca8b371dbc58845479cfe20aa263c007098e0ed45b944c789ce04c63ad88b7116a20545b9881d0c26001c3748b1b0ac619440988748876f102467843258b5a05d43ee41319e760fc4103813085fb180417e41e383c605a60b4905283c71d0c0c3416982e61aac0b481e30cf501ce273875b118220cc45a8815117a1e2c8299233064a18e431980731566131c6754325864a18b457b879716f50c960398b0b098e28ba113c3890cd64c8a0f1c40928d904c63a38f3b0712261c20483f113f625a4a3682270262078c3ea8102820b001c3b088b7118220cc0828325076e1d1c65383b50f250ede40e83b71ae61e6c31683891ae21454221843f05e635dc1fa866b03b6166c45543b78c6a18bc6558d83076a14546bf843f0b3a363433583b6864b341431a8d02820b1d844608833117a1e2c45b8809000e151c08287470c1904163c9851508860bcc19281050f350c961b78325237918364c3840905e651b4221864a8a8f151c53b87a31879151e31a8547187e1454221836f237a0bcc192c571064a029c2a041e980f607a22fecd971f7e366a2f0cabb0c5a2ad22a6d31502ee1534285425b84b62be2066c76d0199177e132825b170d166e2cd95a48bb3311c52f81a918f9170e5638cfd1a9206a471d425d84ba170c1328b868ba3403474f45cf91222694a989443280d0b56830855b05a9170e548825d1675170651c86391585156e07a83112c1114b62968e3087673efc0c3436187660d8474f45218a42156a2d3c8b7117a21ec425868f099e2db424f8b888b233ffc7d485e1218916367d68032890f121c3fe457f9a920bd464945238d0e5852290c5232b521634290457b9ec2051c312456b8ad601ba2bbc39100de1354978856b818a13a60718818835b06b4274420f9c6a083c69944c99eda4502167c683059e13220e9c04903a6088a230cf212336132c8cc445fa1120cd222ec45f08ba38ba106c20d1c4218cc5b442c58e060b1437e445d88ba1184705445f88be11846f5436ba36a0daa2afc1a307b2073212ec25d04b6364a2a7c6331bf113561c683d1059e135214ec4bd298a224407c829c8a9b11bc17c454b805e146c7dd4531aa8a4b9c1ff4513957218c455244e9957218bc55744db8a36160a26ac73b07a213262898702898b55e407044bb8a32194a0dfc1bf1c250b2e3f682cb09e2151224ac533068106b678b90c1035a4122249c4e30bfd12262f283de8903163c01c44798dda0ab415986e088cf4d7c10244658b5605948fb829f13a60aea231cfcb01c1082e10581c288ab1b9c10d41b78716187c0de81b6887706ec2ff44118822070a01cc489007110de1b8800c886b55bc166434f869e0d1c8a2443182c205c41cf840b0e7d10b62d592da8823172c90a43f798c20b1c6144225844a308a1dec17701350eee86a84cb21a10ee629c83370df63cca1d9cfc50ad50d2e7908eb51d3e3a1476a834b27850ec67c493c10cb9081633e834080bf017c7f540019eea3a242648f7300020ec41028fcc86833bc41a0803287633f642648fda875f163c01c43ab8cfa3e421c2c53d1122070a1bdc3711e72466c8b4901320c64574897437186e215dc2be8bf286e330542bc8bec84b3004412c42ed92e6082c1764183830610ba1b5cddd1b5a15ec6e8436192723ad21a5ceb507663bca198c2a5014a111c11642ffa3ea51544c242fbab720dec815422f845e0182116c3d104590bbe3f482c285cf47d435b89848523) (q (ReplayFast.packedGroup 6 0x1b9a0afc15f02d200243a781dd0b5a24540d4816f27da07cc24b85210aa20a041e541f3922a19d4243855483530dfc1f382790c9e0df432d81a906da097485741a9982e2edc5e48c0503522f620eec16920e906c61bf8ba718462f245758159181a0bd40ee907682d3001c0afc0090e321d3c33e85470db210840af84e30dcd057e4c2827f2b2a47d2023cbf5181a306c611804718010156a3f81b1252d0026004800700aa0212061c9af056e05ac0ae82e30b120902039c3e7082d0156004807300aa013c11f80c319f218e458940c3818615bc8179075207a16b448a85510e22024c0e883e702de092c1e581c70f66126c43c81db25360fc2061c0c31a9104b61708a192bd5030e7348e6b1cce33f433381f280e70024003404f935e095c03482b507ce0a5a004c009010a00243288073009e00245a884430ac60bcc4c3408b8a2a569431387390ed253f2039c0091635013e0048b72806b0ad42c981a28013089c39e873723160e441c7838700aa01cc374831902d2184c48a854b09b63eec19983d10e2219b40af80090dbe1164387805b0662013c2c781a706760ce403081d5038e17441b4835307060bcc07180fd2756109c23080c306960eec01a8761205d00d601a88b7103a022c31b857307ea04b4101867f24a1022e45e878b116e21ec045845d21ea1cac2bc8e5c84c309e45209072844f015403985bf012605a42d689150a961b7c0e883e7034e181c0b780610b9e0ea49f6824b0542286422c848d03aa00cc293844312de145409485350eca1db42a0873f0b2215c433482270082199c347888110f6213445084cf0e560a2c1b98206844f139c3ad88b710f6169c34786390115074604983a5055a08b20b4c16920e90656130858482d305a40ca81d10c5a18e458441d199d618cc585419589ce06540e892330c5a414c79d81a104c22dda0e8c4e70eb622dc45a881d102a48cc0e882271b1a35fc33587ac844f0fc48d981dd170107466c191b31c8106560ca92330c5a2f3c1268ade832b301c5df8c03182248e42d1822682d30154039834481170de46c5407380d20ad41f3808b07490156039805502d21cf40bd85512aee1c44046417b800e41d20b4c05500e60e3c39d82cf058a029428a871116e5015604b817b00e61cf439b918b072205a47dd80a500aa2d4436f837f071e1cdc24b84db20da4fb4387819480ab0e7c02a83e682d305a4817417b80e6074419283a105720cf4003808504d605ea19ed18509a90c9639d82118d3a078e2c4869e83a3025c0e8807307221cec8c28583059a146c5b980730e7607441c8838f0b0610348c282b9074200120e8c073012e04c61c8838f0e761cdc39e89eb0346157c23f86e48117461424381a280ff36645ec81311af901ce19e807306ca01fc0b7837f01161b7c0e8864f06fa166411f41d182de0dfc13c8325000e1454af4903522a23e8c86080ad04220742045c91502ca022c003902f0aa20b342ea408b922a136c15889eb034611ec372407396e601fc0b7860f03c601cc04541e383c640ba215cc57188a32548d98c34871318b431b8bea823b0474319863d17ed0c7e1b687090e522284451888f110e0c7c94b8ca086cb281403fc07f074d04c60988c58867b2d442638084857f300431d8bf484d3181c89293ec82d3139c0b441958b1e10dc1b241818d923092098ccb51b3a360468483890e9619ac7f18e7281bb323c0ca8e6281b733e472f85871a850236003808480ff4ff403f808d00aa001c81e857f047e15bc35880db0a19015602a86df06fe145406e823f0302021206ec0550a2a1b7c1bf84e701ba04c40c0c5ad1f76075c01682c903010376273875b116e21ec09885150b5a4fb47dd8459005a0b1433482690c722b8c06e8ae484d31a2c607405580aa40ba11fcc170c722baa02ac6df06fe01545a8822b8c0e4fb40eb9125268a06061708ede80ab139c36f8b510eb622f43c580550c0e4fb40ea80610b1e4e1c1b88fb704224352046d3fd011a001c04b80790109025e003902e811b01fc33b80970a2a02342c18592812f4ff404b860716a1054e5958b3916624e945774101820227aa02acadb15d22b84568805515ad0406ad581a2812f06048c2867727fa01fc37282ff0d3627ac50c82b10572160c20681af27e604a42df81d7038e1d8c3b287671d5e40aca27833d038e075c0ea86e506fe069c15f8f8d0d7a52fc88c8feb012e00fc0a9810104561edc3dd92510f8221dc3ef823f21ae54f43238268857f163c372837b06c9081e65a8d9d040e36020cace5f032a396a14ecd4b194234d4103c49f093101fe83a86bb27fa139c03f8607026101fe2739053000e05a4167875b117a21fc45b881d0dbe0dfc030829d00fe48cc2cd82bf08120fc4773820716de2e442608ae880ff139c3ad88c1106622f43c588b7103a48cc21587a10f2e0dbc03f9162885710241f88ee70856081c0e846bba7fa0ea435d807916e51b3e646845d24b91aee35d90748d9b163c1b586be8d93308c60f8ba71792056401346bf86e645a235ec1d503ae017a35dc00716a219dc2c1866f26da55bca5d953f0c8119be30386e485df0b2417744a186da12820dacaa5159e293c5648a7315861c2433781b4829f0db40a743458e9a0d121d9d02f07662d4a157cc1719f2397c1578b868d730ac415c800508f6) (ReplayFast.packedGroup 6 0x312126c9f329ce2d3c0eb8ede839b00940048015003e04140e640d783de035a115c71d0e3603ea0e6c67702ce454c0c9860926de07bc1cc81a3059a146c2c14105871e1a4a012c009002a0dfc00f816704e2181c2d680910b9a075c0e3858f09e600840728427004a1b9c030934508420b84115837a804b002400a809126de07bc0b3915304a60f3c3378434803f005400481cd003e0934012403b855a0acc1ce81ae804b00ec00480250c1500ee004803b0dbe13241f381050c15007e004801522820f9c23c8031005e007c077c0ef0ed209d201dc0090076073600a8009039a098c32a8441049a0874a00882a84c700540e6800904c6182c3a78175092e11aa131c009039a1d3c12bc2350c15094e3a78719087e07748fa827e836b06d4566424d8ea24c4432a8672839b00241f380911c0600241f3812d01220054264800706fe064c36f860b0ea216cc98886550a3652dc3768505233a15a20c9c67707a6146c2dc8659039905f65e48c471aa2352c18f8d4e82630ec41d44021818a51bc029802080fb01f431b8bee80470e24a18401580120054011817d0262092403a413182fa002400a81310e9e064c011807502ce454c30186070a121ec437383a9059201bc05d9319089a445a11ac3cf06a219241ce85da8263008c004801502fa064c0988d890c5a364a098c0750dbe059c8a986030c0e14243d882490262018425f83a90542286402081810d560a7431680dc832700540be802300f201d20bec0232119030e50e82b502fa1cec09740419aa2340461280411cda326492e9229095500b66a88d010b0e39b2011c009002a059c003802322a609341d4802d0e9e19f438c81870a5e1b6437f828f018608d43738507061e1364a8440c38cfa3c141d88168805b002400a80070046030c01686df256604c40c9424d82ce454c1c883590d11064e0b3915303260d64389801b005e0a141508fbf1aee18d46c641938eb622dc40491530d5a167c15082c90bfa01bc053864b06da0ca203ecc0f1f7e3042016c009002a008c0b3915300fa4ffc1ac802d003600bc0ea83f880fb002400a80070046030c36f813102ce454c356868905420b241d3806f017614d407087030a6e14e403e860503ae0e14030413182ce454c30387b1049201841d482c9050601bc98b80bb0a6a038438185370a720e12061c009002a059c0119153000e030c33b80790d5a1a2415083b109ce1d6c45b880900fa416c098859f06da128438386ff05e60c8a098cd7b0c6a364203ec4e70eb6230441988b71012192c03e85f11c3e1b3a03ec50306de3202011c00700461d3c33e8719030e064c36c4023802a00246f790590c06139c0b3875b116e230440e88332ab601f4011402587ce02440ba844912e60d4473a8479088a115200ac009004a00540988075045f0f9c17641318012009400a908c820b02440ba844908f211142c78263045d00960af875107ce0024012867d0e32061c11a86d9298612dc1e940258012057c126807507ce0024096815f020a009436f8253099204c41bf919d26664d442b042538012057c1268dee820b0f9c004815f049a00946f784c9026217c408281e4826302fc23c8031005e007c34183430fea01bc2c083a106750096004815f0ea20f9c33b9185057a00941e9873f003e04c41d08576849b1d441f3809102ea10b44b98e7508f20d5c22284470e7616a43b486fc82bf00240af860a804b094c372802482bf0f9c224860e806b1244b0783a88013057c81e815f006a002404286030c020f9c13c86e72182177c2e042358cfa1c640c38a56844f0db462c403582be00d40048227010a19d44f68a0107423e42113d02f02bf00d40048751000e19f438c81870db2295c815898502be089c1ae842701c60e0c11a85e32b8d08d615a869f0a7253b2113c4b70e32530c33e8751043a17cc7c4841b057212120c3c7192b7223e20afc4b90cfa43848eb8f890caa0e4410e945b123100d601a81a1001101ce09b80c300e504de15a80170dca0b5a01ac007001200d409b83b520a500d60af8007030e00243a88137076a00d436f8b730c0616ac30083e704f2462c13190c121e61de41ea85e6826f2d440af800905fa04da0afc15f000d06a63018b72830f00240c380070343021417e9074830f061c00481a9076a41d20c3c009030e06840d483b50b36414c3a3875b116a230440a883308561b3c92e92bd08120eda0d4c187015906865eb8bc7182a2ed41268ae8830f00240c382fd032b0ed45a8418782be0dfc0048b7320a6180c300814b07ce1b8c1f04137830e19ec91981a1026d057e004815f05fa1b0a0afc11d0012180c300814b07ce09e452086e32181052e33b91850a464db430086e48013089c042822700122e5c31c8e64801300243a7815f044e095c0d4856f032a24542d6902f207a15443888093007a15540e8816f089a071c1d4814b0f66076c11f8879110621ec1b9929b10662284219872b07e2199467c4195922a16b40278e5b171e33f42e18d9902de065429087b1046a0a040ed8555038e067212bc22720e9092e1258b7d0c622d6a125c63f0a9d05a638c816905f63c42113c009000e06a63a7867d0e321bfcadc81a90a5d080e27186d883bb40ac4c286db2b72495a0afc15f001202143a780070cfa1c642a3842103531b64271816985ce)))) (q (q (ReplayFast.packedGroup 6 0x551c1f3800d00f2181c284806900c212fc29a87e9090601342a281d500ee116c000804f00ba0aba027c04f1f7e2e043168b76809f2dfc3168b7480830e3498a809302ca15d200ac2b50cea013c09e84d0801b0024006804101b20052020c00d00120e340208247015a0534004838d048e56e43a7931523f61a941f3815d02d6113439f91ed00624e2c35482d4815b1d3c004838d0cea007c39f86a5022a44740d182d4808300340048a1700121f6400f8069051e01b429780410dcd01b61c6806d20c101063a7871909c609da00fc0090fb21d3c1c6867505621cfc00f87190a5e07740b4401fa0c2156c8e1400d801a0104004838d003e091a04ec2b505c61974236812e801b00340b640479846011c6128709183d004e11280470026307a03fd6bf0e010036004838d0082287436f800d00fe0052043c6cd0aa652fa03fca170e4e0e3450e830913ae08f4b04841f03f200bc04388d707064ddc03f4087805e0cdc2eb88670d1a01fe07384c30c0e0184ade81c280db156c22d405d8c5a2df2020c00d008205bc0b6404180ba010400a4039800e367401c8da080bb002402e8a1680d30e34201960908b5017615083b280ab070c27e8060808305b402086770d360024006838d07ae11ecab7873f05fe19043a082f3142e3ebc50c82a12a8e092c2c7837f0eb622dc45e88090ff6041c02e80550159017635e815280ab0dcc14491b70d7e458c17884cb07ed0106006866f02d900e66cf8cb500aa35bc6cf85011b11003600483e72a8e0e34123800d003f0c2400ac0070495003600483e723f60e34aa38247051e015c3f482d50cee003430f83d70e7d003600483e723f6551c1c6824700ae1fa414782d5001a0054093813b0ece0ffa00ac00907ce47ec1c69547048e0a3c02b87e90d321d0416a800d018e0bccad182a1025a13d427184fb0eca1d9c83a827906fe1d6c45b8809020e444c0568279250e01b482d85e7013a0a2412d82c714d100361478057262a1b9423981328013002401c8167002a007c32a94b7001a4c4428894a11f3a16cc3a8804123ee032c206942b017609cc2a286050b2d01060b389f329ce0f440ea942a8073003400a8009003e4c4428883b51f3a19541f3822f000e11e437683d30d6a0a8403f8180803f00240068015003e057c0b391530072036c9ff824908ae0ab41598033095e182201cc009002a057c0b3915304e2007c3a7800d0072010424b860900d201740b381d5255e4e7c0f5821b017613742a2405d859250ac111805d089a4c6405a84b30da203ea034c0690c1101fe003820f0afe1a4431a8c8f1cc6053c6a1406989c613bc27a805d03aa4e7c05d854480bb0b243a7942b0446113498c80b509d61b62020c00902be059c8a9801f001a3c140a8860880730024006801502be059c8a9801f13e61ec4304816722a612bc1e880bb010e017200fc009001a005400f80bf2a9e13240af8167246e4ffc22b82ad05661fd40a380330a22401c311846923c1007e004801502be059c8a9801f001a001c01c82a114320604034807f0f62181c0b392af008213ca03fc00702fa06042ec807f0c6a0372020c00702fa1b7c1bf86090b9e01842d685cd040e14ec02080dd0afa1afa034c009002a059c8a9800d020a01a412085af072207bc04781b907a501a615c8009001a0054372816722a613d40aa83d307a200cc0e3815a8073007c003800902be059c8a9800d13e61ec4192807f041e05f431a80dd182d00968fb9390803f003400480150a2a0b3c221808b0cb213240f7801f07ce059c3568689051e0b3429a80218826520a00fc4c908860b3c0c986ed0fd214d41529482801b002400a801f00421d442d993110caa24640068025005a3e3c2ff8605038e4abca738439043500b64159403043900960068021002a002400f8655262216cc301875102ce030c36f80251f1e17fc30281c50901003600a800900421954988801f0b66180c3a88167005a00e40038f8f0bfe18140e3858f0d460dac00640399056571c10e402d80420054004801f0caa4c442d986030ea2059c0128f8f0bfe18140e981c70b1e1b9401c92af0e7603ca012c0150012008432a94b7003e16cc3a8816722a609c425d802523ee1a9c30e827307d208ac3bb835d0dfe1cec0ea92ae804b00540048021003e059c13889f329ce1cec3028655296e1d440649484804300b40128009002a007c01080db02ce454c048806913e610fc38c838f0a3223e413a83030172186a06dc16722a60692034c02100d21b7c01685690012005400f816722a6036c04881a5805e07bc9b7847881b7059c4f994e7049a1cec0ea954d2c360e0a048c2ad056603ba034c02d0012007c0108167055500b60048015003e00840b391530c0e16b403483330dce56f49a2809100660f64222862903b603bc00386630dce01842c782e1012a081c01680db06d618dc8978cd5058e383a04ac371051646b2048c0b90a5100960038e02804300940038e03002a002400f816704e2035c0d291530c0e16b404885cd09e6075c96a8021022e0394073842727a202541348061268a0b744f981670dce086c126837a830f0c849784025839a0094004801f0c12094c3a7867d0e3210840c3820284a718241bf81670dbe15a41268a190b76583c129939f009a4672129c1d503ae088c30e93f70bee) (q (ReplayFast.packedGroup 6 0x16d41a194af2716001c80387510c0a07540e381d700c21b8c07885ff0386004c88f913d20aa401479390cb234a468c0898775024a04647c6834f050e04ac01b80ff0452019a01ac009262a0e340008005002a4abc217802d07fa27cc0ea80350e721dac37f4035880607b43a8873f0c3a0382016c001000a0054004838d255e27cc3ec860302ce08043a89315051e00b418c81e1143a0c24195832f07d6001c80094af0896401c0d3860503ae03c4371911f22b63c9c17585a0805b00140048001002a0e3495789f302ce4c5421780730a6a42ca00ac001001200149618751071a4c5401a816102ea14c4016840313e60f9c1098039056a0ab423c841320020d0ca5790070dbe001c02381ad241a005201cc009000a0e344f9803507ce05c40b080010ea24c5414f82bd00f100b6027800500124c540008751006a0c141c6806b02ea52bc2259007278219e48008309258627cc003832b057e005600383e70dbe01b401c400580021d44004838d262a00b400a85b30caa001420181f50082016c0e7843b27160d3202dc727142e0ab402d4041871a4c541f3954523f6551c2ff938b08a1001600480010ea2005432a85b3005a0e3498a830500821c9c02d843b2716001202dc6550b661d441c693152a8e04e4019938b038e17fa020c30506120e3498a83e723f6551c15a85310bfe4e2c2858ce3004900560bd8009002a0e34123954707ce100c016960903f200bc00d8001238628741fe841f1df64c5406c81d70dbe180c302875100c2123c03185ff0386044c08c9377066d00560048015005900d600483e72a8d00b6000805b005a001c3018084805b00241c6802d07fa107c201805b00021d4498a8343008216cc0fa83b50f4e1cfc03b80e10cee033c0b58035142e141436f8605076a01842c781c300c753140314041871a4c54123807300d100b6000875100120e3401683fb008216cc32a862b0e7e1bec9ea40738cee04c2020c0010352016a016c0010ea200241c6802d0b6619548918776805b00244bf80010ea20e3401695571d06116c39f867702f500b6004897f00b600043a88041071a1ddc1af8e81224600b49f081c8805b00042db8009071a4f043a89315061a00b437c840502d6285c098804d0826014c36f85430c0a178c1d7405b80021d44004838d262a013c20183e723f6551c02b824702760cfc2d6829e809f00043a8800907ce01061c6931523f6551c02b828f027e1fa439f829f0cee17ea006cae30c72303a000c009071a000400689f3190607c490983210eda15ea006c00d011a016c02782b3055a0004004838d262a010403981d1244a11bca4f80b7060101ce98a83e7074614240e380990065010602d804f055a003400380730012020caa39225008209e436f90c104ba06d2041c05b0002002498a804f05660ab40a387d9001a001c039838d07ce0e8c303833300c21b9c2c795bd081a104c1e08e5303aa075c04a89a5040e1dcc396808680b7003402d808c80ff0dfc085405b80120004039804f071a033c24b87e9064d0036039800100120e34006830913ae0ff40fa80cd00b60acc03f405b8582285a006c0730002002498a8083019a022c9f181f5061a00340778a1700b6014ca4140838012013c000807301062d4203fc009071a4c5444480e100fd020e06784970ec60bba03fc3fd0e060b0c3b88fb280e70004004838d262a013c15a82b900e648440fa82cd00fe1444238807080ff025c039c009009e0ae41588001262a0e3416886770e7e03bc3b28f98809f282c004404984623684118822680030004004838d13e6012415681e113b24c5402780bf010655543fa807325d20f0c304407387fa51f420f9376809f0004004838d13e6013c0248073000e4232039c2ad001207841c6931513ae0c4c11e81ed0ee200cc0708fad01a9012600080730012551c1f38001085e013c1c689f30fb24c541bf807f009201e4a1580bb00b64ec41f44079885e0aec177876b03050126004954707ce0e34000804f13e610bc0248dee80ef19f438c852f23fa3c3a024d5470b760b2498a80770fd203849788079044601249fb80c501ce181c373878d0986018489281c280f30854279407783aa1872036c3e1037d013e004838d000227cc15a81050fb2276498a837f009e10bc33b806d00fe01dc372861700f101fe20f830b06cd01e633b838d271e4c5437282410b5e1a6caaa83ef27ea1dac4c2407788ee0f0c29e923b0a1e03ea027c001009e01ce0ba81670c1501b633b874f0e32077411b404f80124c54000838d13e604149c782b51bde1adc0b1400582ba05ac019400180120e340008247000a0056184817a800b0014004838d0002091c006800700da0a3c352820c801b0024502888a800b0004004838d000a1d3c00a80ac800b0024000800d00e60e341238005051e0b542a683a300ae4c5430583f908e20be2002d31523f60f9c0ae816b0482102c0f1400180020024aa383e7000a03640bd401f87fe1ddc0c8955707021982002c74f0012285c3ec838d003e01a416485bb051e01b433e87190e7e08dc30385bc800305ec004800d000201cc50b82b3055a0e3498a830913ae013c33490750542139c3ad88b710f600145b9405dab5e01fa002c00508b21a3c1a2400180022dca027d609021a0ff43b886fe8003002450b87d90542) (ReplayFast.packedGroup 6 0x19ca8983e32a760ce2016c067002e013c00095fb007a00141c58611005a1a841bb8059067e01ca016c279003a09ec9bd875307165454271869f0e72077c9fc8073005a0ce405e80690816108c2f4402d8ea60e2ca9d85e9005901ce00e80730c8a54ec1a9930280e70074a76833505a654ec18a4017809e0004033803d000a005c36f817702ca16ac2e58601005a5234030845f066a046c1c24069817a02dc019824f022612c47774067807a00140008753071601a402b83a307b60f7c04085eb0bca06642f79513037a1f9c9a1829f0d2a1804232814b015252340334069800200f400287530716013c034807304f6007429586870096523c03f811c80e7013c0028001071601a42ee86df06fe00f41d682fd0b56180428b802d04f2523403f8a410362098476a90ad215242d484e861902121fc41a3831b21fe52745d04069809e000401e80050ea60e2c034861100e6523c2d98655048a0efc249837680e700f40278b7300d30014000838b29220bf40b281770c02175420584ed291a1b94054806784de1042027c001007a00141c5804f0dbe019c5b9948f082a0912033c38b068652440b281770c021a1407091f908c6523403084bd01be1654208404f800a00043a9814b009d00f601e800107160ea41568a1d00ce00143a9861100d212b4039948f0b66190c2b68565282501a60338001071600f41d482ad056600141a1806908463f240ca8071806601c40a140698ea60f8c2f5819927b200cc38e8fc8807b45d40338001000a0e2c01e806916e6523c1da82930c8501a68ba803d05920a840338001000a1d4c1c580690b6619541df862503ee0f8a034c60d041900f68ba800100ce00141c580690c2201cca4785b30caa00f434a83bf09fe27dc27281a104f20d8417b85591e12063a039c06716e501a68c2807280cf0014000838b29220bf40338071000200141c5949107520a4c3a9860100d204d47e5841280e31d4c270819903f610941f1406d81be03ac1c195fc80d328742d5860108fa1732033c0050b5600041c5949122ea0a4c00482bb00c70a04a0f4009800a16ac000838b29221a5c2e6400580021d4c0028009262a0e2c1c98395083a437caa583e305b2142c305405f8cfa10fc08f821c80bb0a9c34f404f8cee0a9c0d14029866a045c19c40098c160014000838b02ca05dc0048029072a013c1d182ad087a08b416d8fc8809f0024002800102ee059401495fb0b8e0b92014c00500120004014817702ca1d4c1c585cb0b8e55e439f80e1005a013c3a9838b26f60cd419c85d3022e0e0c07a8423292d00a6002816500021d4c1c585c70052013e1d1843d04aa51a407a8044805300041c58753000a05940bb8009002e1b7c2e5860f0b8e1cfc014845f005b1d4c1c5829b28ea54ecaec8777259a0f8a014c0e1014600b4afd401782ee05940008753071604dc32e82b5002e0b8c24e848a80130004002817702ca1d4c1c585cb0b8e1cfc004867d20fa4b242ba858d0051010e0088edf124d00a648a8042801300041c58753000a171c1bf817702ca002436f9343009e00a430782cb000900a600080050b8e00241c5816502ee0dfc36f87532686013c2e5873f098a034430780710b1a56bc14c84fd00fe00a412c40318b96171c39f84c5018200c42c6404fabd21d4c02780d10a3e00440b9404f8ea61cfc19680e0801300041c58753000a171c39f817702ca013c20540058002001486e800880b709b400040098012182c2e2805b0666027c05285430659016e00280090e72016c307860b0b5a01743c68f0522ea0a8402f405d8012182c2d6800500b620ac021860b22ea0cb435c405b8012182c2d691750542016c02e805fa0ea0d1470a8b7880bb0014004873922ea182c2d6805b0b6207f415086df0dfe1dac83a8279068a48cc8298fbf0bce42b483983ed2189016e35c804f93a60cb2023c73907160e5c0c482de808740bc08386c716a647140b94041884a065c1f1403d8ea6188c314876d095100e63a9819f0786108c1f140098012182a01bc0e322cd002600485cc805b1a0c02e802d066e483427e80358bda4dda016d3330d1a13f2004d1750c1e116423a8001054200241c587530e7e19a48178761116e21ec2ab401f84f2290485490ad260a4a4c081401381a6541a004c60b0c1e11ec2e64005800a00041c583a905660a3c051801300020e2c00283a9001210743a9923105220f8c00790df07260acc50e853501461cfc22980d30d6607d400f827906c22a741334015a0de1782004c00500020e2c1d4828f143a1d4c004953b062e3b5caec877701ea03e41f18661275e010c0cf9413005e487401e860a801300041c5800507520a3c15980a30012004e0d9860a8013028c002800107160ea415987530e7e0384147830308320b7c50e86df0252182c000838b0ea61cfc334800507520cac1508a1d0a6a0c642df82790b9a4d440048feb1f1a52fc02f803f1d3a00369ab8156801308fc837800c800b00043a9838b000a0e4c20e90df2a960f8c2d280078cfa1d7410e4005800a55248ba40059cfe00043a9838b000a1ce48ba828f289e0dd407a84a2800b39fc3a995c70e7e0a6c1f1864d0df64ebc314400180124c541c680010ea20014961801502ce180c95789f30fb200b420183fd03da107c01a81e1143a0ab420983eb2002))) (q (ReplayFast.packedGroup 6 0x4c1a18143060e08e428e4011801e0014000838b075205c40b083a507ba5454171400f801e0014000838b07524fac746875306fe00b436f8019007a1ce406880490062182c32a93fb2742085c85a801114be323c1328c5880931b7c1bf8761117a23043c58833008601240258011191a18d463c404b8e724ccc10b807f0c520a647d240498092554c1b989830e52101c30587070caa4f62024c011042e3baa021c5f10b3e010c3cb938518221c246094043974218d45cf403d80320076000800507164fac746801c806301240ac4019801e00b436f800500020e2c9f5875300321ce4068807506fe079432587950f4a471489985f106de167a00cc005005a00041c587530e7e003c9f583a900ea05843b088b7117a23040f2879510f620243c58833003100b6000800507160ea49f583a51d1a1d4c0169141086216cc305402d800200141c583a902e20584746802d2282102a016c211002d00a6a478012801f0014000838b27d63a3400783a902c205c48a080e1003b523c305400f80020dfc002838b075205c474681010dbe003c002800107164fac03a810100020e2c3a98005075205840b880e10e7e005c36f837f00264fac3b088b7117a230443d88090f1620cc0f2864b00320bcc37f867100221c7405a82170432093a00cc64b00320a8c73992870a59006632585f10b3e4e1428193e90e0e09440538657043d005e002800107164fac6f7400f81d2003a009c001000a3a341c593eb0c15003e05180df01d603b4a4a92610039001600b8001000a004c014800f290e0ab4159815d00da1332007c013002e0004002800f05b200b42dd93190032113a016c013001e000400b82d90ea60014014802d07160ae42078fcf16a100b60b7849703e64fb2014c0050002521c0b78b72803f4b249a14017800200141f287530716003c00988a5041206ec1d3400f800200141f2875307160f7c0dd800e8027000412f8004801f00041c595910009002620581ae800f461431740058012000486e931521be107400287530716003c09d8013000e0ef425281790746014400b835b0792169400f81f9291e1954299401f81c60e0c19d4017801e002400090df027600141c5931500260ef40bc805900a2012c25283a30ea610741f18efb0486523c2d986551e32184489186c10d5e13f4057833a8027437486f841d0ea60e2ca3a83e31df6523c32a8f1906be1bdc4a786530e45003e0008009262a001413c8a1721ba0e2c3a990df083a004c1f19475000e0a3c1ad8311001e0acc80084050d6619a420082b505420d8401e90748027437486f841d0ea60e2c77d81410b66195478c912305664c44214894e8013005c000838b000a002416c8031003e0acc2338ed7005a0e8c3a9802902f206dc0098eee80530b6416d838b20023dec285401f806200040028009002e00b4021838b2bf64dec1e4804f003e0b6416d84950052044a027c00126f60f14afd82d905b61d4c1c5831708321c64102821d00be54ac2a4811301621b9a018c04f00120014000803116e6013e000837f002e39fc016800905b200141c590012922142c01586b304f2028404f8011124e2524481895b06e60222021c753071619d4154861f054e0ae434f402d8002002400b82d9000a0e2c016923122ea0f24159804f092a1954021404f802e00041c5800500120b6401691750566119c76b82db1ef5010e16c84950286067432f81fa805b010c016801700120014000838b009e523c32a86cb079214ca027c02d16e5010e0168001001200141c592c90b662dca016c0010012005c16c8005071652442d586c522ea077c01582b3246201b41e48495033a19540fd4017802e0024000838b008600b41d181bd1f6900b600b802d0566002400280010716013c25a8057291e19547ce84a680af00140048001005a005c15682b3071640040368070809f1844021c0050012005c01682ad00020e2c800804300da142a021c001000a0e2ca4886690012005c01682b505660ab4150900104f201b42ba807103324fb430086e72afa0d842e0803da0de1e02016c017000a002401580010ea600b45b9402b80021d4c1c582a90b5600ac9a140318ea600b200fc0510671005e00b8009000a00043a9801f005b16cc32a818d19c5007e5b9801780020024002838b29221a0400b8093290257ec2ba401780020014004838b29221a042d583ab002e40043a980d100b605dc28580df2aa2498400e86010dcd007604f8042802f0014000838b00120aa433a875300ba016a004c017003a0a340028009114a007a00ec009002e00148ba801d2a66007ea8393d9002719545b94009802e51d400280010ea60e2ca4882fd0b560a6400982df2a664f6407580e501ea0d540fd801f001e002409b85d70dbe180403091e10bd60e142e5844b0935002600080050716524414c85ab00124c64015c17700c5002600080050716524433c850b0011007e000875307160014a48829905be03ac8ba85f5290205dc285840b2716180401886df009d005e01e800500021d4c1c583ad00ce0c6400b805707460ab415a83db07be1b7c2118199037a5244016953b0d0e3e94015938b08961804a468061009e082c9bb876b233a019400f404fa91a01842c78410805b3f24070401780020e2c002803d002e0074027827b005a1a1c3a9852b00a2) (q (ReplayFast.packedGroup 6 0xb6400883a309110046000800705b2534c1b185e31efd002e006800f000e00041c59001000a00247468753246245d41e6802b002216cc9888655088210a483e8505081a338ca1583c704fa1ddc091800a80231d4c037803f00a610940cd8012801b00040028e8d07161d4c00680110c15003600280011d1a0c7400080051d1a1d4c1c5917504660034164806f007e014c2128013a6320f8a006c00500023a343a98256801300040028e8d228200340048005002605840ba801700020014004800d00263a3418e40138002001c0028e8d0ea648c48ba803b0566113433e84f8801b00040028e8d2282003400080050716001c00487531bde05d411a80930aba026a006c001000a3a3400689730c15003600080051d1a182c0048013055a0acc15a82a10002001c0028e8d0ea60e2ca7a8175066615d40d9844b091a1cfca9784f10cd244dc26b84ef2a96003436983c50eee00dc13e8361002a144a006c00900260ad4003800107161d4c15982ad036600140ba83330896123427784f10aea54bc09485bf06323a34100871f0e42034c07d80fd0166586c269800d0045002600080051d1a1d4c1c5800901ae00443058017800a001c0008e8d0ea60e2c21485b3291e4c4432a817129324f6467183c7246100469f58235092d003e0008007000a3a343a9838b003605842db801f22e90026000838b0ea600140048dee801727e49c98054801305d49f58235002d001e00080051d1a1d4c1c5800b000e002498a841d21be43741c981ed28ea0f341ed83e325d214d41d1822329b659c43918f188013002c00080051d1a1d4c1c580110032058400482ad228201ac2098fad200d002600087530012002c002801902e24d0c1d1838b02c23a3498c800e803300140088007001600047468019055a02fc9ff8221047609f40728121062e51f200cc001000a0024003800b1d1a1d4c1c585bb0592009400c860b0b6600fc07a80f7084a197c088401985921d4c24b806f00a64c6400c80f501ee007200cd56b226d00260028011001600047468fcf00120584018400980220014000800b056a3f3c3a98235000e0a84746838b001200bc00c802d226e05240a081ef0e7e1a5434b82e9016a08540138361007a00841f1946901f2149429e85710ec222f4460878b1066192c30a93a300850086211876d01f63bbc2588610803303d4a348018801300140009231001600447e782b107164e3c0038e8d0ea609041e682cd081600243728fad0e7e137c2c5802128d20f14a8380f5031500862c58753007203d400ec4250e460f8c32b95b280331d4c020401180020014746800b004200443a9838b00320ab41d180072282007403585b90b3a09541f98044803b001400881751bdd00660108005002205d40b880191bdd00460058011055a0acc0008021000e00147469141006613e490e801d005100ce00280011d1a45040058011055a0acc3a9838b0066104c7d68333008e4c443054047800a000474691410022002c156838b0ea6104c19982b300664e2c01487390c16077c01fc819226d004600580010ea600841c580070b76009439c82c9000a3a34008948f092e182a010c00b00020014746802102c24504018c3a305620ad43a9838b079a0a7c21e817f007d009e1bf803103562b2452f8a83159e009c5664021800a000400582b5000e0ac43a9823507164e3c01084f91bdd00fe0228046804300448a98008800f002c00080051d1a1d4c1c58007262a107486f89d921ba0e4c18681ed28ea0d0c20983cd07c60fbc035842d0dbe14d4026822304fa184409185f88033002c0008753268616cc01e4007800e01b40058007055a001400c817102ea05840708028800f0004002800b000e00640ba875307160e8c0b882bb263200f4149951307bd006600080050016001c7468753071600648a080350886022c147853503de008201ace8d0ea60e2c01a93ff017e01bc11081e7029209f439f92190242048c1dc94e8806b45043a982c900de02d4029931905de1dac11583e3048656ca00cc001000a002c746838b003201b401a809103de56cc047403d80020014746860a806b0004002800b000e006400e8dee805b4cccad88222805300040028e8d0716050c305401d80160ab4159831900021b7c0028e8d0ea60e2c2df8973066606cc22c847d082613c439f81292a5e19a489b81ff211a0a8474682010ec222dc43d868f0bc20d8413e821501ca03f4090946900fa00367f58f8d007e00340554019800a0004005800705423a343a9838b0032125c305948f0cd2380c837839a80330004002800b000e005e1648011830e01bc029856a800f3a343a9838b271e0ad41588677000e061439f8161028a0f8c0a48425226d003e1ef85e52a69002e0008753071600141d4800f21be084c98a821721ba3a341c98011085e0c1429f844b27164ba40b8816127d60e9419d809d03964ddc36f800a80234c5418683430a7d003e00c800f000200143a980170022115c0ec810f047202fc1a9821f26ee1884a744011800a005c00886df0032003c000838b07524fac1d28e8d0ea6172400e9413042e0cec0e580350c1618449888f8f09f9005e00c800f000a005c0ec823906a60e0c9bb8f0b29d10066002800f00020e2c1d4817102c257ec0708029000a00041c583a902c205c400795fb01c2) (ReplayFast.packedGroup 3 0x838b000a3a340038009262a437c86e81ed00060784182844d0aea0d043054003a1be07b427b841d262a10bc0c1843f043a07042b393dd000614fc0f48294801300040028e8d22820014004800700021d4c1c5800b017e00340b0817108a6004422b81d90472003c10f8353070610a4274401182c20e2c156806b08260704803400f817e115c0ec8239043e0d4c9bb950929d2188408a400d8012001400580bf00023a343a9838b22ea28749ff8221055a08ec13e80e500f60484aa7814928fa00d494f400b800a0004003875307160034800800f001605c41a4806b08a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42031 : (runProg 6 (evenMask 217) (s42031,get4 s42031 0) p42031).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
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
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h28 h46 h52 h54 h64 h84 h90 h94 h108 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u63 := (R u127 Z3211 127)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have good : Claims4 f s42031 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3521,Z7145,(R u1 Z4 1)⟩,⟨Z652,(R Z4655 u112 112),Z652,Z652⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5155 u84 84) u124 124),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u108 Z2270 108),(R (R Z5735 u112 112) u120 120),(R u108 Z2270 108),(R u108 Z2270 108)⟩⟩,⟨⟨Z163,Z3782,(R Z7353 u28 28),Z163⟩,⟨Z811,(R Z4823 u120 120),Z811,Z811⟩,⟨Z1755,Z5286,Z1755,Z1755⟩,⟨(R u121 Z2548 121),Z6726,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4050 u84 84),(R Z7550 u52 52),(R u7 Z336 7)⟩,⟨Z1051,(R Z4953 u96 96),Z1051,Z1051⟩,⟨Z1879,(R (R Z5506 u120 120) u124 124),Z1879,Z1879⟩,⟨(R (R Z2769 u118 118) u125 125),Z6831,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z500,(R Z4395 u112 112),(R Z7748 u28 28),Z500⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5037 u112 112),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2049,(R (R Z5623 u96 96) u124 124),Z2049,Z2049⟩,⟨Z3323,Z6941,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3606,(R Z7192 u28 28),(R u65 Z25 65)⟩,⟨(R (R Z703 u94 94) u110 110),(R (R Z4722 u120 120) u124 124),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u127 Z1595 127),(R (R Z5187 u84 84) u120 120),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2339,(R Z5766 u124 124),Z2339,Z2339⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3827,(R Z7413 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z864,Z4854,Z864,Z864⟩,⟨Z1779,(R Z5429 u124 124),Z1779,Z1779⟩,⟨(R (R Z2612 u118 118) u122 122),Z6747,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4110 u120 120),Z7612,(R u71 Z368 71)⟩,⟨Z1088,Z4973,Z1088,Z1088⟩,⟨Z1921,Z5536,Z1921,Z1921⟩,⟨(R u127 Z2869 127),(R Z6854 u52 52),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z543,(R Z4448 u96 96),Z7800,Z543⟩,⟨(R u90 Z1322 90),(R (R Z5066 u84 84) u112 112),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u57 Z2091 57),(R (R (R Z5650 u96 96) u120 120) u124 124),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3373,(R Z6996 u28 28),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3644,(R Z7249 u28 28),(R u1 Z42 1)⟩,⟨(R u71 Z740 71),(R (R Z4755 u84 84) u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1675 1),Z5229,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u46 Z2370 46),(R Z5818 u112 112),(R u46 Z2370 46),(R u46 Z2370 46)⟩⟩,⟨⟨Z294,Z3864,(R (R Z7451 u28 28) u52 52),Z294⟩,⟨Z921,(R (R Z4886 u112 112) u120 120),Z921,Z921⟩,⟨Z1816,Z5448,Z1816,Z1816⟩,⟨Z2651,Z6779,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4182 u84 84) u124 124),Z7668,(R u65 Z424 65)⟩,⟨(R u7 Z1135 7),Z4993,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z5569 u112 112) u120 120),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z3018,Z6884,Z3018,Z3018⟩⟩,⟨⟨(R u108 Z579 108),(R Z4487 u112 112),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1369,(R Z5109 u84 84),Z1369,Z1369⟩,⟨(R u46 Z2141 46),Z5674,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3422,Z7048,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3708,Z7284,(R u7 (R u1 Z89 1) 7)⟩,⟨Z774,(R Z4800 u96 96),Z774,Z774⟩,⟨Z1726,Z5253,Z1726,Z1726⟩,⟨(R Z2449 u112 112),(R (R Z5847 u112 112) u120 120),(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨(R u71 Z319 71),(R Z3978 u84 84),(R Z7499 u52 52),(R u71 Z319 71)⟩,⟨(R Z967 u84 84),(R (R Z4914 u84 84) u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1851,(R Z5471 u124 124),Z1851,Z1851⟩,⟨(R (R Z2715 u84 84) u120 120),Z6806,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4318 u96 96),Z7715,(R u90 Z472 90)⟩,⟨(R u71 Z1172 71),Z5015,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2012 71),(R Z5598 u96 96),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z6909,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z620,Z4566,Z620,Z620⟩,⟨Z1392,(R Z5132 u84 84),Z1392,Z1392⟩,⟨(R u108 Z2216 108),(R Z5710 u112 112),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3472,(R Z7080 u52 52),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3528,Z7153,(R u1 Z12 1)⟩,⟨Z657,(R Z4660 u112 112),Z657,Z657⟩,⟨Z1554,(R Z5166 u84 84),Z1554,Z1554⟩,⟨(R (R (R u108 Z2289 108) u112 112) u124 124),(R Z5740 u120 120),(R (R (R u108 Z2289 108) u112 112) u124 124),(R (R (R u108 Z2289 108) u112 112) u124 124)⟩⟩,⟨⟨Z185,Z3789,Z7370,Z185⟩,⟨(R u1 Z825 1),(R (R Z4831 u96 96) u112 112),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1759,(R Z5293 u112 112),Z1759,Z1759⟩,⟨Z2560,Z6732,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z340 7),Z4068,(R Z7586 u52 52),(R u7 Z340 7)⟩,⟨Z1058,Z4958,Z1058,Z1058⟩,⟨Z1895,(R (R Z5519 u96 96) u124 124),Z1895,Z1895⟩,⟨Z2826,Z6838,Z2826,Z2826⟩⟩,⟨⟨Z514,(R Z4414 u124 124),(R Z7754 u28 28),Z514⟩,⟨(R u57 Z1248 57),Z5042,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2055,(R (R Z5630 u96 96) u124 124),Z2055,Z2055⟩,⟨Z3333,Z6964,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3613,Z7197,(R u65 Z29 65)⟩,⟨(R u7 Z710 7),Z4737,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1614,Z5210,Z1614,Z1614⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z5771 u112 112) u120 120),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩⟩,⟨⟨Z267,Z3833,(R Z7421 u52 52),Z267⟩,⟨Z887,Z4862,Z887,Z887⟩,⟨Z1790,(R Z5435 u96 96),Z1790,Z1790⟩,⟨Z2633,Z6753,Z2633,Z2633⟩⟩,⟨⟨Z387,(R Z4131 u84 84),Z7618,Z387⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4979 u96 96),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1925,(R Z5544 u112 112),Z1925,Z1925⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6863,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z547,(R Z4456 u96 96),(R Z7817 u52 52),Z547⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R Z5089 u84 84) u96 96),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2105,Z5657,Z2105,Z2105⟩,⟨Z3380,(R Z7007 u52 52),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3651,(R (R Z7255 u28 28) u52 52),(R u65 Z62 65)⟩,⟨(R u71 Z748 71),(R Z4762 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1694 65),(R Z5235 u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2408,(R Z5825 u120 120),Z2408,Z2408⟩⟩,⟨⟨(R u7 Z302 7),Z3881,Z7463,(R u7 Z302 7)⟩,⟨Z928,(R Z4896 u124 124),Z928,Z928⟩,⟨Z1822,Z5454,Z1822,Z1822⟩,⟨Z2657,Z6784,Z2657,Z2657⟩⟩,⟨⟨(R u65 Z431 65),(R Z4204 u96 96),(R Z7689 u28 28),(R u65 Z431 65)⟩,⟨(R u7 Z1143 7),Z4998,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1981 7),(R Z5575 u124 124),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3032 57),Z6888,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u108 Z585 108),(R Z4502 u120 120),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1375,(R (R Z5113 u84 84) u124 124),Z1375,Z1375⟩,⟨Z2171,(R Z5685 u124 124),Z2171,Z2171⟩,⟨Z3428,(R Z7058 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3742,(R Z7297 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z780,(R Z4806 u112 112),Z780,Z780⟩,⟨Z1739,(R Z5261 u112 112),Z1739,Z1739⟩,⟨Z2507,(R Z5858 u124 124),Z2507,Z2507⟩⟩,⟨⟨(R u71 Z324 71),Z3994,Z7515,(R u71 Z324 71)⟩,⟨Z973,(R (R Z4918 u84 84) u120 120),Z973,Z973⟩,⟨(R u108 Z1855 108),Z5477,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2719,Z6810,Z2719,Z2719⟩⟩,⟨⟨Z479,Z4340,(R Z7725 u52 52),Z479⟩,⟨Z1182,(R Z5019 u124 124),Z1182,Z1182⟩,⟨(R u71 Z2019 71),(R Z5603 u96 96),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u128 (R u127 Z3245 127) 128),(R Z6915 u52 52),(R u128 (R u127 Z3245 127) 128),(R u128 (R u127 Z3245 127) 128)⟩⟩,⟨⟨Z628,(R Z4582 u124 124),Z628,Z628⟩,⟨Z1447,(R Z5138 u84 84),Z1447,Z1447⟩,⟨(R u108 Z2221 108),(R Z5714 u120 120),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3493,Z7102,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3547,Z7158,(R u1 Z16 1)⟩,⟨(R u46 Z667 46),Z4675,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1559,(R (R Z5173 u84 84) u112 112),Z1559,Z1559⟩,⟨(R (R (R u108 Z2294 108) u112 112) u124 124),(R Z5747 u120 120),(R (R (R u108 Z2294 108) u112 112) u124 124),(R (R (R u108 Z2294 108) u112 112) u124 124)⟩⟩,⟨⟨(R Z191 u84 84),Z3805,Z7398,(R Z191 u84 84)⟩,⟨(R u65 Z845 65),(R (R Z4836 u96 96) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1763,Z5299,Z1763,Z1763⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6738 u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z344 7),Z4082,(R Z7592 u28 28),(R u7 Z344 7)⟩,⟨Z1072,(R Z4963 u120 120),Z1072,Z1072⟩,⟨Z1902,Z5526,Z1902,Z1902⟩,⟨Z2848,(R Z6842 u28 28),Z2848,Z2848⟩⟩,⟨⟨Z522,(R Z4434 u96 96),(R Z7762 u28 28),Z522⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5048 u120 120),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2078 u112 112),(R (R (R Z5635 u96 96) u112 112) u120 120),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3341,Z6976,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3617,Z7210,(R u65 Z33 65)⟩,⟨(R u7 Z719 7),Z4745,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5217,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5780 u120 120),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩⟩,⟨⟨Z286,Z3840,Z7437,Z286⟩,⟨(R u90 Z899 90),(R Z4869 u112 112),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1796,(R Z5439 u96 96),Z1796,Z1796⟩,⟨Z2642,Z6759,Z2642,Z2642⟩⟩,⟨⟨(R u1 Z398 1),(R Z4143 u84 84),Z7636,(R u1 Z398 1)⟩,⟨Z1114,(R (R Z4984 u96 96) u112 112),Z1114,Z1114⟩,⟨(R u46 Z1935 46),(R Z5548 u120 120),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6868,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4470,(R Z7832 u52 52),(R (R Z569 u28 28) u44 44)⟩,⟨Z1355,(R Z5097 u84 84),Z1355,Z1355⟩,⟨(R u121 Z2119 121),Z5664,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3386,Z7017,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3663,Z7266,(R u65 Z66 65)⟩,⟨Z758,Z4769,Z758,Z758⟩,⟨(R u65 Z1701 65),(R (R Z5240 u96 96) u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2427 u63 63),(R Z5833 u124 124),(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨(R u7 Z308 7),Z3927,(R Z7472 u52 52),(R u7 Z308 7)⟩,⟨Z940,(R Z4904 u84 84),Z940,Z940⟩,⟨(R (R Z1842 u44 44) u52 52),Z5458,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2661,Z6788,Z2661,Z2661⟩⟩,⟨⟨Z462,Z4214,(R (R Z7695 u28 28) u52 52),Z462⟩,⟨(R u7 Z1149 7),(R Z5005 u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1990 7),(R (R Z5584 u120 120) u124 124),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z6892,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z589,(R Z4526 u112 112),Z589,Z589⟩,⟨Z1381,(R (R (R Z5120 u84 84) u96 96) u112 112),Z1381,Z1381⟩,⟨Z2200,(R (R Z5691 u112 112) u124 124),Z2200,Z2200⟩,⟨Z3443,Z7069,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z141,Z3757,Z7302,Z141⟩,⟨Z785,(R Z4810 u120 120),Z785,Z785⟩,⟨Z1744,(R Z5270 u112 112),Z1744,Z1744⟩,⟨(R u57 Z2521 57),Z6714,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4010,(R Z7526 u28 28),(R u71 Z328 71)⟩,⟨(R (R Z996 u28 28) u52 52),Z4925,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u108 Z1859 108),(R Z5488 u112 112),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6815,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4362 u124 124),(R Z7734 u28 28),(R u90 Z483 90)⟩,⟨Z1199,(R Z5027 u124 124),Z1199,Z1199⟩,⟨Z2030,(R Z5609 u96 96),Z2030,Z2030⟩,⟨(R u127 Z3255 127),Z6923,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z635,(R Z4614 u124 124),Z635,Z635⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5144 u84 84),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u108 Z2225 108),Z5726,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3501,Z7121,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3579,Z7181,(R u65 Z20 65)⟩,⟨Z689,(R Z4698 u120 120),Z689,Z689⟩,⟨(R Z1579 u63 63),(R Z5179 u84 84),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2310,Z5762,Z2310,Z2310⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3822,Z7404,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u65 Z853 65),Z4843,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1768,(R (R Z5310 u120 120) u124 124),Z1768,Z1768⟩,⟨Z2602,Z6742,Z2602,Z2602⟩⟩,⟨⟨(R u71 Z364 71),(R Z4094 u112 112),(R Z7603 u52 52),(R u71 Z364 71)⟩,⟨Z1076,Z4968,Z1076,Z1076⟩,⟨Z1911,(R Z5530 u124 124),Z1911,Z1911⟩,⟨(R u127 Z2862 127),(R Z6847 u28 28),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z535,(R (R Z4442 u96 96) u112 112),(R Z7780 u52 52),Z535⟩,⟨(R u121 Z1279 121),(R Z5058 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2082 u112 112) u120 120),(R (R Z5641 u96 96) u124 124),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨Z3355,Z6987,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3632,(R Z7238 u28 28),(R u1 Z37 1)⟩,⟨(R u7 Z725 7),(R Z4749 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1666 1),(R Z5222 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5789 u112 112),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩⟩,⟨⟨Z290,Z3860,(R Z7445 u28 28),Z290⟩,⟨(R u90 Z910 90),(R Z4881 u124 124),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1808,Z5444,Z1808,Z1808⟩,⟨Z2646,Z6766,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4162 u84 84) u112 112),(R Z7647 u28 28),(R u65 Z415 65)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z4988 u96 96) u120 120),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z1957,(R Z5564 u124 124),Z1957,Z1957⟩,⟨(R u121 Z2961 121),(R Z6876 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z575,Z4482,Z575,Z575⟩,⟨(R Z1363 u28 28),(R (R Z5102 u84 84) u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2126 121),Z5668,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3413,Z7030,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3689,Z7273,(R u65 Z70 65)⟩,⟨Z769,Z4778,Z769,Z769⟩,⟨Z1712,(R (R Z5245 u96 96) u124 124),Z1712,Z1712⟩,⟨(R u127 Z2441 127),(R (R Z5840 u112 112) u120 120),(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨(R u7 Z315 7),(R Z3947 u112 112),Z7490,(R u7 Z315 7)⟩,⟨Z958,(R Z4909 u84 84),Z958,Z958⟩,⟨Z1847,(R Z5466 u112 112),Z1847,Z1847⟩,⟨Z2665,(R Z6796 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R Z466 u26 26),(R Z4242 u120 120),Z7707,(R Z466 u26 26)⟩,⟨(R u71 Z1165 71),(R Z5009 u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1996 7),(R (R Z5591 u96 96) u112 112),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3060 121),Z6896,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z593,(R Z4542 u120 120),Z593,Z593⟩,⟨Z1388,(R (R (R Z5125 u84 84) u96 96) u124 124),Z1388,Z1388⟩,⟨Z2208,(R Z5699 u120 120),Z2208,Z2208⟩,⟨Z3449,Z7074,Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z158,Z3775,(R Z7341 u52 52),Z158⟩,⟨(R (R Z807 u96 96) u112 112),(R Z4819 u112 112),(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨Z1751,(R Z5274 u120 120),Z1751,Z1751⟩,⟨(R u121 Z2541 121),Z6720,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4024 u112 112),Z7541,(R u71 Z332 71)⟩,⟨Z1044,(R Z4930 u112 112),Z1044,Z1044⟩,⟨Z1863,(R (R Z5492 u112 112) u124 124),Z1863,Z1863⟩,⟨Z2761,Z6822,Z2761,Z2761⟩⟩,⟨⟨Z488,Z4376,(R Z7741 u28 28),Z488⟩,⟨Z1205,Z5032,Z1205,Z1205⟩,⟨Z2042,(R Z5613 u96 96),Z2042,Z2042⟩,⟨Z3317,(R Z6936 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z647,(R Z4644 u124 124),Z647,Z647⟩,⟨Z1485,(R (R Z5150 u84 84) u112 112),Z1485,Z1485⟩,⟨Z2233,(R Z5730 u124 124),Z2233,Z2233⟩,⟨Z3508,(R Z7132 u28 28),Z3508,Z3508⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3522,Z7147,(R u1 Z5 1)⟩,⟨Z653,(R Z4657 u112 112),Z653,Z653⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5158 u84 84) u112 112),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u108 Z2272 108),(R (R Z5736 u112 112) u124 124),(R u108 Z2272 108),(R u108 Z2272 108)⟩⟩,⟨⟨Z164,Z3783,(R Z7355 u28 28),Z164⟩,⟨(R u1 Z814 1),(R Z4824 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1756,Z5288,Z1756,Z1756⟩,⟨(R u121 Z2550 121),Z6728,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4056,(R Z7578 u28 28),(R u7 Z337 7)⟩,⟨Z1053,Z4954,Z1053,Z1053⟩,⟨Z1883,(R Z5511 u96 96),Z1883,Z1883⟩,⟨(R (R Z2770 u118 118) u125 125),Z6832,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z503,(R Z4396 u112 112),(R Z7749 u28 28),Z503⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R Z5038 u112 112),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨Z2052,(R (R Z5625 u96 96) u112 112),Z2052,Z2052⟩,⟨Z3326,Z6952,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3609,Z7193,(R u65 Z26 65)⟩,⟨(R (R Z704 u94 94) u110 110),(R Z4733 u84 84),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u127 Z1597 127),(R (R Z5188 u84 84) u124 124),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5768 u112 112),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3828,Z7415,(R u71 (R u65 Z232 65) 71)⟩,⟨Z877,Z4855,Z877,Z877⟩,⟨Z1787,(R Z5432 u96 96),Z1787,Z1787⟩,⟨Z2613,Z6749,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z369 71),(R Z4111 u120 120),Z7613,(R u71 Z369 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4975,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1922,Z5538,Z1922,Z1922⟩,⟨(R Z2874 u120 120),Z6858,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z544,(R Z4450 u96 96),(R Z7801 u52 52),Z544⟩,⟨(R u90 Z1328 90),(R Z5068 u84 84),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u57 Z2095 57),Z5653,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3375,(R (R Z6999 u28 28) u52 52),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3645,(R Z7250 u28 28),(R u1 Z43 1)⟩,⟨(R u71 Z742 71),(R Z4756 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1680,Z5231,Z1680,Z1680⟩,⟨Z2401,(R Z5819 u112 112),Z2401,Z2401⟩⟩,⟨⟨Z295,Z3866,Z7454,Z295⟩,⟨Z922,(R (R Z4887 u112 112) u124 124),Z922,Z922⟩,⟨Z1817,Z5449,Z1817,Z1817⟩,⟨Z2652,Z6780,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z427 65),Z4195,(R Z7671 u52 52),(R u65 Z427 65)⟩,⟨(R u7 Z1137 7),Z4994,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z5570 u112 112) u124 124),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u57 Z3020 57),Z6885,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z580,Z4490,Z580,Z580⟩,⟨Z1370,(R Z5110 u84 84),Z1370,Z1370⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5680 u112 112),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3424,Z7050,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3713,(R Z7285 u52 52),(R u7 (R u1 Z99 1) 7)⟩,⟨Z775,Z4801,Z775,Z775⟩,⟨Z1729,(R Z5256 u124 124),Z1729,Z1729⟩,⟨Z2463,(R (R Z5848 u112 112) u124 124),Z2463,Z2463⟩⟩,⟨⟨(R u71 Z320 71),Z3989,(R Z7510 u52 52),(R u71 Z320 71)⟩,⟨(R Z968 u84 84),(R Z4915 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u108 Z1852 108),Z5473,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R (R Z2716 u84 84) u124 124),Z6807,(R (R Z2716 u84 84) u124 124),(R (R Z2716 u84 84) u124 124)⟩⟩,⟨⟨Z473,(R Z4320 u96 96),(R Z7716 u52 52),Z473⟩,⟨(R u71 Z1174 71),Z5016,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2013 71),(R Z5600 u96 96),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u128 (R u127 Z3242 127) 128),Z6910,(R u128 (R u127 Z3242 127) 128),(R u128 (R u127 Z3242 127) 128)⟩⟩,⟨⟨Z621,Z4570,Z621,Z621⟩,⟨Z1393,(R Z5133 u84 84),Z1393,Z1393⟩,⟨(R u108 Z2217 108),Z5711,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3488,Z7088,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3530,Z7155,(R u1 Z13 1)⟩,⟨(R u46 Z659 46),(R (R Z4662 u112 112) u120 120),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1555,(R Z5168 u84 84),Z1555,Z1555⟩,⟨(R (R (R u108 Z2291 108) u112 112) u124 124),(R Z5741 u124 124),(R (R (R u108 Z2291 108) u112 112) u124 124),(R (R (R u108 Z2291 108) u112 112) u124 124)⟩⟩,⟨⟨(R Z188 u84 84),Z3792,Z7377,(R Z188 u84 84)⟩,⟨(R u1 Z827 1),(R Z4832 u96 96),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1760,(R Z5294 u112 112),Z1760,Z1760⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6733,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4070 u96 96),Z7587,(R u7 Z341 7)⟩,⟨Z1064,(R Z4959 u112 112),Z1064,Z1064⟩,⟨Z1897,Z5521,Z1897,Z1897⟩,⟨Z2828,(R Z6839 u28 28),Z2828,Z2828⟩⟩,⟨⟨Z515,(R Z4422 u96 96),(R (R Z7757 u28 28) u52 52),Z515⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5043,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2057,(R (R Z5632 u96 96) u112 112),Z2057,Z2057⟩,⟨Z3335,Z6966,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3614,Z7199,(R u65 Z30 65)⟩,⟨(R u7 Z713 7),(R Z4738 u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5212,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2347 u125 125),(R (R Z5772 u112 112) u124 124),(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨Z268,Z3835,Z7427,Z268⟩,⟨(R Z888 u26 26),Z4864,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1791,(R (R Z5436 u96 96) u112 112),Z1791,Z1791⟩,⟨(R Z2635 u52 52),(R Z6754 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4136 u84 84),(R Z7621 u52 52),(R u1 Z389 1)⟩,⟨Z1103,(R Z4980 u96 96),Z1103,Z1103⟩,⟨(R u46 Z1926 46),Z5545,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6864,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z548,(R (R Z4458 u96 96) u120 120),(R Z7821 u52 52),Z548⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5092 u84 84),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u121 Z2112 121),(R Z5660 u120 120),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3382,Z7009,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3656,Z7260,(R u65 Z63 65)⟩,⟨(R u71 Z749 71),(R Z4764 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1695 65),(R Z5236 u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2423,(R Z5826 u124 124),Z2423,Z2423⟩⟩,⟨⟨(R u7 Z304 7),Z3895,(R Z7466 u52 52),(R u7 Z304 7)⟩,⟨Z932,(R Z4898 u120 120),Z932,Z932⟩,⟨Z1825,Z5455,Z1825,Z1825⟩,⟨Z2658,Z6785,Z2658,Z2658⟩⟩,⟨⟨Z436,Z4206,(R Z7690 u28 28),Z436⟩,⟨(R u7 Z1145 7),(R Z5000 u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1984 7),(R Z5579 u124 124),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3033 57),Z6889,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z586,(R Z4506 u124 124),Z586,Z586⟩,⟨Z1376,(R (R Z5116 u84 84) u96 96),Z1376,Z1376⟩,⟨(R u108 Z2177 108),(R Z5687 u112 112),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3430,Z7059,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3750,Z7298,(R u71 (R u65 Z125 65) 71)⟩,⟨Z782,Z4807,Z782,Z782⟩,⟨Z1740,Z5262,Z1740,Z1740⟩,⟨(R u57 Z2509 57),(R (R Z5860 u120 120) u124 124),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z3998 u96 96),Z7517,(R u71 Z325 71)⟩,⟨Z976,(R (R Z4919 u84 84) u124 124),Z976,Z976⟩,⟨Z1856,(R Z5481 u112 112),Z1856,Z1856⟩,⟨Z2735,Z6811,Z2735,Z2735⟩⟩,⟨⟨(R u90 Z480 90),(R Z4342 u112 112),(R Z7730 u52 52),(R u90 Z480 90)⟩,⟨Z1193,(R Z5022 u112 112),Z1193,Z1193⟩,⟨(R u71 Z2021 71),(R Z5604 u96 96),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u128 (R u127 Z3246 127) 128),Z6919,(R u128 (R u127 Z3246 127) 128),(R u128 (R u127 Z3246 127) 128)⟩⟩,⟨⟨Z629,(R Z4594 u112 112),Z629,Z629⟩,⟨Z1458,(R Z5140 u84 84),Z1458,Z1458⟩,⟨(R u108 Z2222 108),(R Z5715 u124 124),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3495,(R Z7105 u52 52),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3550,(R Z7165 u52 52),(R u1 Z17 1)⟩,⟨Z679,(R Z4682 u120 120),Z679,Z679⟩,⟨Z1564,(R (R Z5174 u84 84) u112 112),Z1564,Z1564⟩,⟨Z2295,(R (R Z5750 u120 120) u124 124),Z2295,Z2295⟩⟩,⟨⟨(R Z192 u84 84),Z3806,Z7400,(R Z192 u84 84)⟩,⟨(R u65 Z847 65),Z4838,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1764,(R Z5301 u124 124),Z1764,Z1764⟩,⟨Z2589,Z6739,Z2589,Z2589⟩⟩,⟨⟨(R u71 Z361 71),Z4084,(R Z7594 u28 28),(R u71 Z361 71)⟩,⟨Z1073,(R Z4964 u124 124),Z1073,Z1073⟩,⟨Z1903,Z5527,Z1903,Z1903⟩,⟨(R Z2849 u63 63),(R Z6843 u28 28),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z523,(R Z4438 u96 96),(R (R Z7766 u28 28) u52 52),Z523⟩,⟨(R u121 Z1274 121),(R Z5051 u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2079 u120 120),(R (R (R Z5636 u96 96) u112 112) u124 124),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3351,(R Z6980 u52 52),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3619,(R Z7217 u28 28),(R u65 Z34 65)⟩,⟨(R u7 Z720 7),Z4746,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5218,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5783 u120 120),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩⟩,⟨⟨Z287,Z3854,Z7439,Z287⟩,⟨(R u90 Z907 90),(R Z4876 u112 112),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1797,(R (R Z5440 u96 96) u120 120),Z1797,Z1797⟩,⟨Z2643,Z6761,Z2643,Z2643⟩⟩,⟨⟨(R u1 Z401 1),(R Z4146 u84 84),(R Z7641 u52 52),(R u1 Z401 1)⟩,⟨(R Z1123 u94 94),(R Z4985 u96 96),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1937,(R Z5549 u124 124),Z1937,Z1937⟩,⟨(R u121 Z2955 121),Z6869,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4472,(R Z7842 u52 52),(R (R Z571 u28 28) u44 44)⟩,⟨Z1358,(R Z5098 u84 84),Z1358,Z1358⟩,⟨(R u121 Z2121 121),(R Z5665 u112 112),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3388,Z7019,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3665,Z7267,(R u65 Z67 65)⟩,⟨Z759,(R Z4771 u96 96),Z759,Z759⟩,⟨(R u65 Z1703 65),(R Z5241 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2438,(R (R Z5835 u120 120) u124 124),Z2438,Z2438⟩⟩,⟨⟨(R u7 Z309 7),Z3931,Z7474,(R u7 Z309 7)⟩,⟨Z942,(R Z4906 u84 84),Z942,Z942⟩,⟨(R (R Z1844 u44 44) u52 52),Z5460,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2662,Z6790,Z2662,Z2662⟩⟩,⟨⟨(R Z463 u26 26),(R Z4226 u112 112),Z7698,(R Z463 u26 26)⟩,⟨(R u71 Z1158 71),Z5006,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1992 7),(R Z5587 u96 96),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z6893,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u108 Z590 108),(R Z4528 u112 112),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1384,(R (R Z5121 u84 84) u96 96),Z1384,Z1384⟩,⟨Z2204,Z5693,Z2204,Z2204⟩,⟨Z3445,Z7071,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z155,Z3760,(R Z7305 u52 52),Z155⟩,⟨Z795,(R Z4811 u124 124),Z795,Z795⟩,⟨Z1746,Z5271,Z1746,Z1746⟩,⟨(R u57 Z2524 57),Z6715,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4014,(R (R Z7529 u28 28) u52 52),(R u71 Z329 71)⟩,⟨Z1023,Z4926,Z1023,Z1023⟩,⟨Z1860,(R Z5489 u112 112),Z1860,Z1860⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6816 u52 52),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z484,(R Z4364 u124 124),(R Z7736 u28 28),Z484⟩,⟨Z1200,(R Z5029 u112 112),Z1200,Z1200⟩,⟨Z2035,(R (R Z5610 u96 96) u112 112),Z2035,Z2035⟩,⟨(R u127 Z3256 127),Z6924,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z641,(R Z4622 u112 112),Z641,Z641⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5145 u84 84) u120 120),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2226,Z5727,Z2226,Z2226⟩,⟨Z3503,Z7123,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,(R Z7186 u52 52),(R u65 Z21 65)⟩,⟨(R Z699 u94 94),(R Z4702 u124 124),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1591,(R (R Z5181 u84 84) u124 124),Z1591,Z1591⟩,⟨Z2332,Z5763,Z2332,Z2332⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3823,Z7406,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u65 Z854 65),Z4844,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1770,Z5421,Z1770,Z1770⟩,⟨(R (R Z2607 u118 118) u122 122),Z6743,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4095 u112 112),Z7605,(R u71 Z365 71)⟩,⟨Z1077,Z4969,Z1077,Z1077⟩,⟨Z1914,Z5532,Z1914,Z1914⟩,⟨(R u127 Z2865 127),Z6848,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z538,(R (R Z4443 u96 96) u112 112),(R Z7789 u52 52),Z538⟩,⟨(R u121 Z1280 121),(R Z5059 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2083,(R (R Z5644 u96 96) u120 120),Z2083,Z2083⟩,⟨Z3357,(R Z6990 u52 52),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3633,Z7241,(R u1 Z38 1)⟩,⟨(R u71 Z733 71),(R Z4751 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1668 1),Z5224,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z5805 u124 124),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩⟩,⟨⟨Z291,Z3861,(R Z7446 u28 28),Z291⟩,⟨(R Z913 u84 84),(R Z4883 u112 112),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1813,Z5445,Z1813,Z1813⟩,⟨Z2647,Z6771,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z418 65),(R Z4170 u84 84),(R (R Z7650 u28 28) u52 52),(R u65 Z418 65)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z4989 u96 96) u124 124),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z1963,(R Z5566 u112 112),Z1963,Z1963⟩,⟨(R u121 Z2962 121),Z6877,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u108 Z576 108),Z4484,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R Z1364 u28 28),(R Z5103 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2128 121),(R Z5669 u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3415,Z7042,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3691,Z7275,(R u65 Z71 65)⟩,⟨Z770,Z4780,Z770,Z770⟩,⟨Z1713,Z5248,Z1713,Z1713⟩,⟨(R u127 Z2443 127),(R (R Z5841 u112 112) u124 124),(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨(R u7 Z316 7),Z3955,(R Z7491 u28 28),(R u7 Z316 7)⟩,⟨Z961,(R Z4910 u84 84),Z961,Z961⟩,⟨Z1848,Z5467,Z1848,Z1848⟩,⟨Z2695,Z6799,Z2695,Z2695⟩⟩,⟨⟨Z467,(R Z4244 u120 120),(R Z7710 u52 52),Z467⟩,⟨(R u71 Z1167 71),(R Z5010 u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1997 7),(R Z5592 u96 96),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z6898,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z599,Z4554,Z599,Z599⟩,⟨Z1389,(R Z5128 u84 84),Z1389,Z1389⟩,⟨Z2209,(R Z5700 u124 124),Z2209,Z2209⟩,⟨Z3469,Z7075,Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z160,Z3776,(R Z7343 u28 28),Z160⟩,⟨(R (R Z808 u96 96) u112 112),Z4820,(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1752,(R Z5275 u124 124),Z1752,Z1752⟩,⟨(R u121 Z2542 121),(R Z6721 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4036,Z7546,(R u71 Z333 71)⟩,⟨Z1046,Z4931,Z1046,Z1046⟩,⟨(R u108 Z1864 108),Z5495,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2764,Z6824,Z2764,Z2764⟩⟩,⟨⟨Z493,Z4382,(R Z7743 u28 28),Z493⟩,⟨Z1207,(R Z5033 u120 120),Z1207,Z1207⟩,⟨Z2044,(R (R Z5614 u96 96) u120 120),Z2044,Z2044⟩,⟨Z3318,Z6937,Z3318,Z3318⟩⟩,⟨⟨Z649,(R Z4650 u112 112),Z649,Z649⟩,⟨Z1487,(R Z5151 u84 84),Z1487,Z1487⟩,⟨Z2234,(R Z5732 u112 112),Z2234,Z2234⟩,⟨Z3512,(R (R Z7135 u28 28) u52 52),Z3512,Z3512⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3524,(R Z7150 u52 52),(R u1 Z6 1)⟩,⟨Z654,(R Z4658 u112 112),Z654,Z654⟩,⟨(R Z1499 u125 125),(R (R Z5163 u84 84) u124 124),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u108 Z2277 108),Z5738,(R u108 Z2277 108),(R u108 Z2277 108)⟩⟩,⟨⟨Z166,Z3786,(R Z7357 u28 28),Z166⟩,⟨(R u1 Z817 1),(R Z4827 u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1757,(R Z5290 u124 124),Z1757,Z1757⟩,⟨(R u121 Z2551 121),(R Z6729 u52 52),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4062,Z7581,(R u7 Z338 7)⟩,⟨Z1054,Z4955,Z1054,Z1054⟩,⟨Z1893,(R (R Z5514 u96 96) u112 112),Z1893,Z1893⟩,⟨(R Z2771 u125 125),Z6834,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z506,Z4403,(R Z7751 u28 28),Z506⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R Z5039 u112 112) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨Z2053,(R Z5626 u96 96),Z2053,Z2053⟩,⟨Z3327,Z6954,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3610,Z7194,(R u65 Z27 65)⟩,⟨Z705,Z4734,Z705,Z705⟩,⟨(R u127 Z1598 127),(R (R (R Z5190 u84 84) u120 120) u124 124),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5769 u112 112),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3829,Z7416,(R u71 (R u65 Z233 65) 71)⟩,⟨Z880,(R Z4857 u124 124),Z880,Z880⟩,⟨Z1788,(R Z5433 u96 96),Z1788,Z1788⟩,⟨Z2629,Z6750,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z370 71),(R Z4116 u124 124),Z7615,(R u71 Z370 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4976 u120 120),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1923,(R Z5539 u120 120),Z1923,Z1923⟩,⟨Z2888,Z6860,Z2888,Z2888⟩⟩,⟨⟨Z545,(R Z4451 u96 96),(R Z7806 u52 52),Z545⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5069 u84 84),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u57 Z2097 57),Z5655,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3376,Z7002,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3647,(R Z7252 u28 28),(R u1 Z44 1)⟩,⟨(R u71 Z745 71),(R Z4758 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1689 65),(R Z5232 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2402,(R (R Z5820 u112 112) u120 120),Z2402,Z2402⟩⟩,⟨⟨Z296,Z3868,(R Z7459 u52 52),Z296⟩,⟨Z924,Z4889,Z924,Z924⟩,⟨Z1818,Z5450,Z1818,Z1818⟩,⟨Z2655,Z6782,Z2655,Z2655⟩⟩,⟨⟨(R u65 Z428 65),Z4196,(R Z7687 u52 52),(R u65 Z428 65)⟩,⟨(R u7 Z1139 7),(R Z4995 u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z1976 u110 110) u118 118),Z5573,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u57 Z3021 57),Z6886,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u108 Z581 108),Z4494,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1372,(R Z5111 u84 84),Z1372,Z1372⟩,⟨(R u108 Z2164 108),Z5681,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3425,(R Z7051 u52 52),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3716,(R Z7292 u52 52),(R u7 (R u1 Z100 1) 7)⟩,⟨Z777,Z4802,Z777,Z777⟩,⟨Z1735,Z5258,Z1735,Z1735⟩,⟨(R u46 Z2469 46),(R (R (R Z5850 u112 112) u120 120) u124 124),(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨(R u71 Z321 71),Z3990,(R Z7512 u28 28),(R u71 Z321 71)⟩,⟨Z969,(R Z4916 u84 84),Z969,Z969⟩,⟨(R u108 Z1853 108),(R Z5474 u112 112),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R (R Z2717 u84 84) u120 120) u124 124),(R Z6808 u28 28),(R (R (R Z2717 u84 84) u120 120) u124 124),(R (R (R Z2717 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u90 Z476 90),Z4322,Z7717,(R u90 Z476 90)⟩,⟨(R u71 Z1175 71),Z5017,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2016 71),(R (R Z5601 u96 96) u112 112),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u128 (R u127 Z3243 127) 128),Z6911,(R u128 (R u127 Z3243 127) 128),(R u128 (R u127 Z3243 127) 128)⟩⟩,⟨⟨Z625,Z4571,Z625,Z625⟩,⟨(R u90 Z1423 90),(R Z5134 u84 84),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u108 Z2219 108),Z5712,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3489,Z7090,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3534,(R Z7156 u52 52),(R u1 Z14 1)⟩,⟨Z663,(R (R Z4663 u112 112) u120 120),Z663,Z663⟩,⟨Z1556,(R (R Z5170 u84 84) u124 124),Z1556,Z1556⟩,⟨(R (R u108 Z2292 108) u124 124),Z5743,(R (R u108 Z2292 108) u124 124),(R (R u108 Z2292 108) u124 124)⟩⟩,⟨⟨Z189,Z3801,Z7378,Z189⟩,⟨(R u65 Z840 65),(R Z4834 u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1761,(R (R Z5295 u112 112) u120 120),Z1761,Z1761⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6735,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z342 7),Z4074,(R Z7589 u28 28),(R u7 Z342 7)⟩,⟨Z1067,Z4960,Z1067,Z1067⟩,⟨Z1899,Z5522,Z1899,Z1899⟩,⟨Z2829,(R Z6840 u28 28),Z2829,Z2829⟩⟩,⟨⟨Z518,(R Z4426 u96 96),(R Z7760 u28 28),Z518⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5044 u120 120),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2069,(R (R Z5633 u96 96) u112 112),Z2069,Z2069⟩,⟨Z3337,(R Z6969 u52 52),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3615,(R Z7200 u52 52),(R u65 Z31 65)⟩,⟨(R u7 Z714 7),Z4739,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5215 u112 112),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5776 u120 120),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩⟩,⟨⟨Z269,Z3837,(R Z7432 u52 52),Z269⟩,⟨(R u90 Z895 90),(R Z4865 u120 120),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1793,(R Z5437 u96 96),Z1793,Z1793⟩,⟨(R Z2637 u52 52),Z6756,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4138 u84 84) u96 96),Z7624,(R u1 Z392 1)⟩,⟨Z1105,(R Z4981 u96 96),Z1105,Z1105⟩,⟨Z1928,Z5546,Z1928,Z1928⟩,⟨(R u57 Z2939 57),Z6866,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z551,(R (R Z4462 u96 96) u124 124),(R Z7825 u52 52),Z551⟩,⟨Z1341,(R (R Z5095 u84 84) u112 112),Z1341,Z1341⟩,⟨(R u121 Z2115 121),(R Z5661 u124 124),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3384,Z7011,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3658,(R Z7263 u52 52),(R u65 Z64 65)⟩,⟨(R u71 Z751 71),(R (R Z4765 u84 84) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1698 65),(R Z5237 u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2425 u63 63),(R Z5829 u120 120),(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨(R u7 Z305 7),(R Z3903 u84 84),Z7469,(R u7 Z305 7)⟩,⟨Z935,(R Z4899 u124 124),Z935,Z935⟩,⟨Z1831,Z5456,Z1831,Z1831⟩,⟨Z2659,Z6786,Z2659,Z2659⟩⟩,⟨⟨Z440,Z4208,(R Z7692 u28 28),Z440⟩,⟨(R u7 Z1146 7),Z5002,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1986 7),(R Z5581 u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3034 57),Z6890,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u108 Z587 108),Z4518,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1377,(R (R Z5117 u84 84) u96 96),Z1377,Z1377⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5689 u112 112),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3437,Z7060,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3754,Z7299,(R u71 (R u65 Z126 65) 71)⟩,⟨Z783,Z4808,Z783,Z783⟩,⟨Z1741,Z5268,Z1741,Z1741⟩,⟨(R u57 Z2512 57),(R (R Z5866 u120 120) u124 124),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4002,(R Z7520 u52 52),(R u71 Z326 71)⟩,⟨Z982,Z4922,Z982,Z982⟩,⟨Z1857,Z5484,Z1857,Z1857⟩,⟨Z2738,Z6812,Z2738,Z2738⟩⟩,⟨⟨Z481,(R Z4344 u112 112),(R Z7732 u52 52),Z481⟩,⟨Z1195,Z5023,Z1195,Z1195⟩,⟨(R u71 Z2022 71),(R (R Z5605 u96 96) u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u128 (R u127 Z3247 127) 128),Z6920,(R u128 (R u127 Z3247 127) 128),(R u128 (R u127 Z3247 127) 128)⟩⟩,⟨⟨Z631,Z4603,Z631,Z631⟩,⟨Z1461,(R (R Z5141 u84 84) u112 112),Z1461,Z1461⟩,⟨(R u108 Z2223 108),(R Z5723 u124 124),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3498,Z7111,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3572,Z7173,(R u1 Z18 1)⟩,⟨Z680,(R Z4686 u124 124),Z680,Z680⟩,⟨Z1574,(R (R (R Z5175 u84 84) u112 112) u120 120),Z1574,Z1574⟩,⟨(R u46 Z2302 46),(R Z5754 u112 112),(R u46 Z2302 46),(R u46 Z2302 46)⟩⟩,⟨⟨Z194,Z3818,(R Z7401 u28 28),Z194⟩,⟨(R u65 Z849 65),Z4839,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1765,(R Z5304 u120 120),Z1765,Z1765⟩,⟨Z2590,Z6740,Z2590,Z2590⟩⟩,⟨⟨(R u71 Z362 71),Z4092,(R (R Z7595 u28 28) u52 52),(R u71 Z362 71)⟩,⟨Z1074,(R Z4966 u96 96),Z1074,Z1074⟩,⟨Z1905,Z5528,Z1905,Z1905⟩,⟨(R Z2850 u63 63),(R Z6845 u28 28),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z526,(R Z4440 u96 96),Z7776,Z526⟩,⟨(R u121 Z1276 121),(R Z5052 u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z5639 u96 96),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨Z3352,(R Z6982 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z35,Z3620,Z7220,Z35⟩,⟨(R u7 Z722 7),Z4747,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1659,(R Z5219 u120 120),Z1659,Z1659⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z5784 u124 124),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩⟩,⟨⟨Z288,Z3858,(R Z7442 u52 52),Z288⟩,⟨(R u90 Z908 90),Z4877,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1799,(R (R Z5441 u96 96) u124 124),Z1799,Z1799⟩,⟨Z2644,(R Z6762 u52 52),Z2644,Z2644⟩⟩,⟨⟨(R u1 Z402 1),(R Z4150 u84 84),Z7642,(R u1 Z402 1)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z4986 u96 96),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z1951,(R Z5557 u124 124),Z1951,Z1951⟩,⟨(R u121 Z2956 121),(R Z6872 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4474,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1359,(R (R Z5099 u84 84) u120 120),Z1359,Z1359⟩,⟨(R u121 Z2123 121),Z5666,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3390,Z7028,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3666,(R Z7270 u52 52),(R u65 Z68 65)⟩,⟨Z761,Z4774,Z761,Z761⟩,⟨(R u65 Z1704 65),(R Z5242 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u127 Z2439 127),(R Z5838 u112 112),(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨(R u7 Z312 7),Z3935,(R Z7481 u52 52),(R u7 Z312 7)⟩,⟨Z943,(R Z4907 u84 84),Z943,Z943⟩,⟨Z1845,(R Z5462 u124 124),Z1845,Z1845⟩,⟨Z2663,(R Z6791 u52 52),Z2663,Z2663⟩⟩,⟨⟨(R Z464 u26 26),Z4234,(R Z7703 u52 52),(R Z464 u26 26)⟩,⟨(R u71 Z1161 71),Z5007,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1993 7),(R Z5588 u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3058 121),Z6894,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u108 Z591 108),Z4532,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1385,(R (R Z5122 u84 84) u96 96),Z1385,Z1385⟩,⟨Z2206,(R Z5695 u120 120),Z2206,Z2206⟩,⟨Z3446,(R Z7072 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z156,Z3762,Z7325,Z156⟩,⟨(R Z805 u96 96),Z4815,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1749,Z5272,Z1749,Z1749⟩,⟨(R u121 Z2535 121),Z6716,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4018,Z7532,(R u71 Z330 71)⟩,⟨Z1032,Z4927,Z1032,Z1032⟩,⟨(R u108 Z1861 108),(R Z5490 u112 112),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2757,Z6817,Z2757,Z2757⟩⟩,⟨⟨(R u90 Z485 90),(R Z4372 u96 96),(R Z7738 u28 28),(R u90 Z485 90)⟩,⟨Z1202,Z5030,Z1202,Z1202⟩,⟨Z2036,(R Z5611 u96 96),Z2036,Z2036⟩,⟨(R u127 Z3257 127),Z6925,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z644,(R Z4624 u112 112),Z644,Z644⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5146 u84 84) u124 124),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2230,Z5728,Z2230,Z2230⟩,⟨Z3505,(R Z7126 u52 52),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3591,Z7189,(R u65 Z22 65)⟩,⟨(R (R Z701 u94 94) u110 110),(R Z4703 u124 124),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u127 Z1592 127),(R Z5183 u84 84),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2334,Z5764,Z2334,Z2334⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3824,(R Z7409 u52 52),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u65 Z856 65),Z4851,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1771,(R Z5424 u112 112),Z1771,Z1771⟩,⟨(R (R Z2608 u118 118) u122 122),Z6745,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z366 71),Z4103,Z7607,(R u71 Z366 71)⟩,⟨Z1079,Z4971,Z1079,Z1079⟩,⟨Z1919,Z5534,Z1919,Z1919⟩,⟨(R u127 Z2866 127),Z6849,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z540,(R (R Z4444 u96 96) u112 112),(R Z7794 u52 52),Z540⟩,⟨(R u90 Z1316 90),(R Z5061 u84 84),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u57 Z2086 57),(R (R Z5645 u96 96) u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3359,(R Z6992 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3635,Z7243,(R u1 Z39 1)⟩,⟨(R u71 Z736 71),(R Z4753 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1672 1),Z5225,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R (R Z5814 u120 120) u124 124),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩⟩,⟨⟨Z292,Z3862,(R Z7448 u28 28),Z292⟩,⟨Z917,(R Z4884 u112 112),Z917,Z917⟩,⟨Z1814,Z5446,Z1814,Z1814⟩,⟨Z2648,Z6772,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z421 65),(R Z4172 u84 84),(R Z7665 u52 52),(R u65 Z421 65)⟩,⟨Z1129,Z4991,Z1129,Z1129⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5567 u112 112),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u121 Z2963 121),(R Z6881 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z577,(R Z4485 u112 112),Z577,Z577⟩,⟨(R Z1365 u28 28),(R Z5105 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2131,(R Z5670 u124 124),Z2131,Z2131⟩,⟨Z3417,(R Z7043 u28 28),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z87,Z3696,(R Z7276 u52 52),Z87⟩,⟨Z771,(R Z4781 u120 120),Z771,Z771⟩,⟨Z1723,(R Z5251 u112 112),Z1723,Z1723⟩,⟨(R u127 Z2444 127),(R Z5843 u112 112),(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨(R u7 Z317 7),(R Z3963 u120 120),Z7494,(R u7 Z317 7)⟩,⟨(R Z964 u84 84),(R Z4911 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u108 Z1849 108),Z5469,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R (R Z2713 u120 120) u124 124),Z6801,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩,⟨⟨(R u90 Z469 90),(R Z4246 u124 124),Z7712,(R u90 Z469 90)⟩,⟨(R u71 Z1169 71),Z5013,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2007 71),(R Z5593 u96 96),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6899 u52 52),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z609,Z4558,Z609,Z609⟩,⟨Z1390,(R Z5130 u84 84),Z1390,Z1390⟩,⟨(R Z2210 u44 44),(R (R Z5705 u120 120) u124 124),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3470,Z7077,Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z161,Z3778,Z7346,Z161⟩,⟨(R (R Z809 u96 96) u112 112),Z4821,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1753,(R Z5283 u124 124),Z1753,Z1753⟩,⟨(R u121 Z2544 121),Z6723,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z334,(R Z4038 u120 120),Z7547,Z334⟩,⟨Z1047,Z4933,Z1047,Z1047⟩,⟨Z1867,(R Z5497 u124 124),Z1867,Z1867⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z6827 u52 52),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z496,(R Z4393 u112 112),(R Z7745 u28 28),Z496⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5034 u124 124),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2047,(R (R Z5615 u96 96) u124 124),Z2047,Z2047⟩,⟨Z3319,Z6938,Z3319,Z3319⟩⟩,⟨⟨Z650,(R Z4652 u112 112),Z650,Z650⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5153 u84 84),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2235,(R Z5733 u112 112),Z2235,Z2235⟩,⟨Z3517,Z7138,Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3527,Z7152,(R u1 Z7 1)⟩,⟨(R u46 Z656 46),(R Z4659 u112 112),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1553,(R (R Z5165 u84 84) u112 112),Z1553,Z1553⟩,⟨(R u108 Z2283 108),Z5739,(R u108 Z2283 108),(R u108 Z2283 108)⟩⟩,⟨⟨Z182,Z3787,(R (R Z7360 u28 28) u52 52),Z182⟩,⟨(R u1 Z823 1),(R Z4828 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1758,(R Z5292 u112 112),Z1758,Z1758⟩,⟨Z2556,Z6731,Z2556,Z2556⟩⟩,⟨⟨(R u7 Z339 7),Z4064,Z7583,(R u7 Z339 7)⟩,⟨Z1056,Z4956,Z1056,Z1056⟩,⟨Z1894,(R Z5515 u96 96),Z1894,Z1894⟩,⟨Z2825,(R Z6837 u52 52),Z2825,Z2825⟩⟩,⟨⟨Z512,Z4408,(R (R Z7752 u28 28) u52 52),Z512⟩,⟨Z1235,(R (R Z5040 u112 112) u124 124),Z1235,Z1235⟩,⟨Z2054,(R Z5628 u96 96),Z2054,Z2054⟩,⟨Z3328,(R Z6957 u52 52),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3611,Z7195,(R u65 Z28 65)⟩,⟨(R u7 Z707 7),Z4736,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1600 u96 96),(R Z5209 u96 96),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5770 u112 112),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩⟩,⟨⟨Z247,Z3830,Z7418,Z247⟩,⟨(R Z885 u26 26),(R Z4861 u112 112),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1789,(R Z5434 u96 96),Z1789,Z1789⟩,⟨Z2632,Z6751,Z2632,Z2632⟩⟩,⟨⟨Z386,(R Z4124 u84 84),(R Z7616 u52 52),Z386⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4977 u124 124),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1924,Z5543,Z1924,Z1924⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6861 u52 52),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z546,(R Z4454 u96 96),(R Z7810 u52 52),Z546⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z5071 u84 84) u124 124),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u57 Z2099 57),(R Z5656 u112 112),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3378,Z7004,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3649,(R Z7254 u28 28),(R u1 Z45 1)⟩,⟨(R u71 Z746 71),(R (R Z4761 u84 84) u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1692 65),(R Z5233 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2406,(R (R Z5821 u112 112) u124 124),Z2406,Z2406⟩⟩,⟨⟨Z298,Z3875,Z7461,Z298⟩,⟨Z926,(R Z4892 u124 124),Z926,Z926⟩,⟨Z1819,(R Z5452 u124 124),Z1819,Z1819⟩,⟨Z2656,(R Z6783 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u65 Z430 65),(R Z4202 u96 96),(R Z7688 u28 28),(R u65 Z430 65)⟩,⟨(R u7 Z1141 7),Z4996,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1977,(R Z5574 u120 120),Z1977,Z1977⟩,⟨(R u57 Z3022 57),Z6887,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u108 Z582 108),Z4500,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1373,(R (R Z5112 u84 84) u120 120),Z1373,Z1373⟩,⟨(R u108 Z2166 108),(R Z5684 u120 120),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3427,Z7055,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3722,Z7294,(R u7 (R u1 Z101 1) 7)⟩,⟨Z779,Z4803,Z779,Z779⟩,⟨Z1736,Z5260,Z1736,Z1736⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z5855 u124 124),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),Z3991,Z7514,(R u71 Z322 71)⟩,⟨Z971,(R Z4917 u84 84),Z971,Z971⟩,⟨Z1854,Z5476,Z1854,Z1854⟩,⟨(R (R (R Z2718 u84 84) u120 120) u124 124),Z6809,(R (R (R Z2718 u84 84) u120 120) u124 124),(R (R (R Z2718 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u90 Z478 90),Z4330,Z7718,(R u90 Z478 90)⟩,⟨Z1177,(R Z5018 u120 120),Z1177,Z1177⟩,⟨(R u71 Z2018 71),(R Z5602 u96 96),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u128 (R u127 Z3244 127) 128),Z6912,(R u128 (R u127 Z3244 127) 128),(R u128 (R u127 Z3244 127) 128)⟩⟩,⟨⟨Z626,(R Z4578 u120 120),Z626,Z626⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R Z5136 u84 84) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,⟨(R u108 Z2220 108),Z5713,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3491,Z7100,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3545,Z7157,(R u1 Z15 1)⟩,⟨(R u46 Z665 46),(R (R Z4666 u112 112) u124 124),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1558,(R (R Z5172 u84 84) u112 112),Z1558,Z1558⟩,⟨(R (R (R u108 Z2293 108) u112 112) u124 124),(R Z5745 u124 124),(R (R (R u108 Z2293 108) u112 112) u124 124),(R (R (R u108 Z2293 108) u112 112) u124 124)⟩⟩,⟨⟨(R Z190 u84 84),Z3803,Z7380,(R Z190 u84 84)⟩,⟨(R u65 Z843 65),(R (R Z4835 u96 96) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1762,(R (R Z5296 u112 112) u124 124),Z1762,Z1762⟩,⟨(R (R Z2585 u54 54) u58 58),Z6737,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z343 7),Z4076,(R Z7590 u28 28),(R u7 Z343 7)⟩,⟨Z1070,Z4962,Z1070,Z1070⟩,⟨Z1900,(R Z5525 u112 112),Z1900,Z1900⟩,⟨Z2831,(R Z6841 u28 28),Z2831,Z2831⟩⟩,⟨⟨Z519,(R Z4430 u96 96),(R (R Z7761 u28 28) u52 52),Z519⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5045 u124 124),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R (R Z2077 u112 112) u120 120),(R (R Z5634 u96 96) u112 112),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨Z3339,Z6975,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3616,Z7208,(R u65 Z32 65)⟩,⟨(R u7 Z716 7),(R Z4744 u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5216,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z5777 u124 124),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩⟩,⟨⟨Z270,Z3839,(R Z7434 u28 28),Z270⟩,⟨Z897,(R Z4866 u124 124),Z897,Z897⟩,⟨Z1794,(R Z5438 u96 96),Z1794,Z1794⟩,⟨Z2640,Z6757,Z2640,Z2640⟩⟩,⟨⟨(R u1 Z395 1),(R Z4142 u84 84),(R Z7625 u52 52),(R u1 Z395 1)⟩,⟨Z1108,(R Z4983 u96 96),Z1108,Z1108⟩,⟨Z1931,Z5547,Z1931,Z1931⟩,⟨(R u57 Z2945 57),(R Z6867 u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z557,(R (R Z4464 u96 96) u124 124),(R Z7830 u52 52),Z557⟩,⟨Z1352,(R Z5096 u84 84),Z1352,Z1352⟩,⟨(R u121 Z2117 121),Z5663,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3385,(R Z7014 u52 52),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3661,Z7265,(R u65 Z65 65)⟩,⟨Z754,(R (R Z4766 u84 84) u124 124),Z754,Z754⟩,⟨(R u65 Z1700 65),(R Z5239 u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2426 u63 63),(R Z5830 u124 124),(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R u7 Z306 7),(R Z3923 u96 96),Z7471,(R u7 Z306 7)⟩,⟨Z938,(R (R Z4901 u120 120) u124 124),Z938,Z938⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5457 u112 112),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2660,Z6787,Z2660,Z2660⟩⟩,⟨⟨(R Z461 u26 26),Z4210,(R Z7694 u28 28),(R Z461 u26 26)⟩,⟨(R u7 Z1148 7),Z5004,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1987 7),(R Z5582 u124 124),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z6891 u28 28),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u108 Z588 108),Z4524,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1379,(R (R Z5119 u84 84) u96 96),Z1379,Z1379⟩,⟨Z2189,(R (R Z5690 u112 112) u120 120),Z2189,Z2189⟩,⟨Z3441,Z7061,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3756,Z7300,(R u71 (R u65 Z127 65) 71)⟩,⟨Z784,Z4809,Z784,Z784⟩,⟨Z1743,Z5269,Z1743,Z1743⟩,⟨(R u57 Z2518 57),Z6713,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4004,(R Z7524 u28 28),(R u71 Z327 71)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z4924 u96 96),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u108 Z1858 108),(R Z5485 u120 120),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6813,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u90 Z482 90),Z4351,(R Z7733 u28 28),(R u90 Z482 90)⟩,⟨Z1197,(R Z5026 u120 120),Z1197,Z1197⟩,⟨(R u71 Z2023 71),(R (R Z5606 u96 96) u124 124),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u127 Z3254 127),(R Z6922 u28 28),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z632,(R Z4610 u120 120),Z632,Z632⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5142 u84 84),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u108 Z2224 108),(R Z5725 u112 112),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3500,(R Z7118 u28 28),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3574,Z7179,(R u65 Z19 65)⟩,⟨Z683,Z4695,Z683,Z683⟩,⟨(R Z1578 u63 63),(R (R (R Z5176 u84 84) u112 112) u124 124),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u46 Z2304 46),(R Z5761 u112 112),(R u46 Z2304 46),(R u46 Z2304 46)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3821,Z7403,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z851 65),(R Z4842 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1767,(R Z5307 u120 120),Z1767,Z1767⟩,⟨Z2596,Z6741,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z363 71),(R Z4093 u112 112),Z7598,(R u71 Z363 71)⟩,⟨Z1075,Z4967,Z1075,Z1075⟩,⟨Z1908,(R Z5529 u120 120),Z1908,Z1908⟩,⟨(R Z2851 u63 63),(R (R Z6846 u28 28) u52 52),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z531,(R (R Z4441 u96 96) u112 112),Z7777,Z531⟩,⟨(R u121 Z1277 121),(R (R Z5054 u120 120) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2081 u112 112) u120 120),(R (R Z5640 u96 96) u120 120),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨Z3353,Z6985,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3627,Z7222,(R u1 Z36 1)⟩,⟨(R u7 Z723 7),(R Z4748 u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1663 1),(R Z5220 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R (R Z5786 u120 120) u124 124),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩⟩,⟨⟨Z289,Z3859,(R Z7444 u28 28),Z289⟩,⟨Z909,Z4879,Z909,Z909⟩,⟨Z1805,Z5443,Z1805,Z1805⟩,⟨Z2645,Z6764,Z2645,Z2645⟩⟩,⟨⟨(R u1 Z405 1),(R Z4154 u84 84),(R Z7645 u28 28),(R u1 Z405 1)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z4987 u96 96),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z1954,(R Z5559 u112 112),Z1954,Z1954⟩,⟨(R u121 Z2957 121),Z6875,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z574,Z4478,Z574,Z574⟩,⟨Z1361,(R (R Z5100 u84 84) u124 124),Z1361,Z1361⟩,⟨(R u121 Z2125 121),Z5667,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3412,(R Z7029 u52 52),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3670,Z7272,(R u65 Z69 65)⟩,⟨Z764,(R Z4777 u112 112),Z764,Z764⟩,⟨Z1706,(R (R Z5244 u96 96) u120 120),Z1706,Z1706⟩,⟨Z2440,(R Z5839 u112 112),Z2440,Z2440⟩⟩,⟨⟨(R u7 Z314 7),Z3939,(R Z7486 u52 52),(R u7 Z314 7)⟩,⟨Z956,(R (R Z4908 u84 84) u96 96),Z956,Z956⟩,⟨(R u108 Z1846 108),Z5465,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2664,Z6792,Z2664,Z2664⟩⟩,⟨⟨(R Z465 u26 26),Z4238,Z7705,(R Z465 u26 26)⟩,⟨(R u71 Z1163 71),Z5008,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1995 7),(R Z5590 u96 96),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3059 121),Z6895,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u108 Z592 108),Z4535,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1387,(R (R (R Z5124 u84 84) u96 96) u120 120),Z1387,Z1387⟩,⟨Z2207,(R Z5696 u124 124),Z2207,Z2207⟩,⟨Z3447,Z7073,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z157,Z3763,Z7332,Z157⟩,⟨(R Z806 u112 112),Z4816,(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1750,Z5273,Z1750,Z1750⟩,⟨(R u121 Z2538 121),Z6718,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4022 u112 112),Z7539,(R u71 Z331 71)⟩,⟨Z1041,Z4929,Z1041,Z1041⟩,⟨(R u108 Z1862 108),(R (R Z5491 u112 112) u120 120),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2758,Z6821,Z2758,Z2758⟩⟩,⟨⟨(R u90 Z486 90),Z4374,(R (R Z7739 u28 28) u52 52),(R u90 Z486 90)⟩,⟨Z1203,Z5031,Z1203,Z1203⟩,⟨Z2041,(R Z5612 u96 96),Z2041,Z2041⟩,⟨(R u127 (R Z3263 u125 125) 127),Z6933,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z646,Z4631,Z646,Z646⟩,⟨Z1484,(R Z5149 u84 84),Z1484,Z1484⟩,⟨Z2232,(R Z5729 u120 120),Z2232,Z2232⟩,⟨Z3506,(R Z7130 u28 28),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3593,Z7191,(R u65 Z23 65)⟩,⟨(R (R Z702 u94 94) u110 110),(R Z4714 u124 124),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u127 Z1594 127),(R (R Z5185 u84 84) u124 124),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2336,(R Z5765 u120 120),Z2336,Z2336⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3825,Z7412,(R u71 (R u65 Z221 65) 71)⟩,⟨Z859,(R Z4852 u112 112),Z859,Z859⟩,⟨Z1773,Z5425,Z1773,Z1773⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z6746 u52 52),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z367 71),Z4108,(R Z7610 u52 52),(R u71 Z367 71)⟩,⟨Z1082,(R Z4972 u112 112),Z1082,Z1082⟩,⟨Z1920,(R Z5535 u112 112),Z1920,Z1920⟩,⟨(R u127 Z2868 127),Z6851,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z541,(R Z4446 u96 96),Z7798,Z541⟩,⟨(R u90 Z1317 90),(R Z5063 u84 84),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u57 Z2089 57),(R (R Z5648 u96 96) u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3372,(R Z6994 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3642,(R Z7246 u52 52),(R u1 Z40 1)⟩,⟨(R u71 Z739 71),(R Z4754 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1674 1),(R Z5228 u112 112),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5817 u112 112),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩⟩,⟨⟨Z293,Z3863,(R Z7450 u28 28),Z293⟩,⟨Z919,(R Z4885 u112 112),Z919,Z919⟩,⟨Z1815,(R Z5447 u112 112),Z1815,Z1815⟩,⟨Z2649,Z6774,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z422 65),(R Z4176 u84 84),Z7667,(R u65 Z422 65)⟩,⟨(R u7 Z1132 7),Z4992,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1973 u118 118),(R Z5568 u112 112),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z6883 u52 52),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z578,(R Z4486 u112 112),Z578,Z578⟩,⟨Z1368,(R (R Z5108 u84 84) u112 112),Z1368,Z1368⟩,⟨Z2136,(R Z5673 u112 112),Z2136,Z2136⟩,⟨Z3418,Z7046,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z88,Z3706,Z7278,Z88⟩,⟨Z773,(R Z4782 u124 124),Z773,Z773⟩,⟨Z1724,Z5252,Z1724,Z1724⟩,⟨(R u127 Z2446 127),(R (R Z5845 u112 112) u124 124),(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨(R u71 Z318 71),Z3974,Z7496,(R u71 Z318 71)⟩,⟨(R Z966 u84 84),(R Z4913 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1850,(R Z5470 u120 120),Z1850,Z1850⟩,⟨(R (R (R Z2714 u84 84) u120 120) u124 124),(R Z6804 u52 52),(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R (R Z2714 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z470,Z4316,Z7713,Z470⟩,⟨(R u71 Z1171 71),(R Z5014 u112 112),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2010 71),(R (R Z5596 u96 96) u124 124),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6900,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z615,(R Z4562 u112 112),Z615,Z615⟩,⟨Z1391,(R (R Z5131 u84 84) u112 112),Z1391,Z1391⟩,⟨(R Z2213 u44 44),Z5709,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3471,Z7079,Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z162,Z3780,(R Z7351 u52 52),Z162⟩,⟨(R (R Z810 u96 96) u112 112),Z4822,(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨Z1754,(R Z5285 u112 112),Z1754,Z1754⟩,⟨(R u121 Z2547 121),Z6724,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4042 u124 124),Z7549,(R u7 Z335 7)⟩,⟨Z1049,(R Z4935 u124 124),Z1049,Z1049⟩,⟨Z1871,(R Z5503 u120 120),Z1871,Z1871⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z6829 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z499,(R Z4394 u112 112),(R (R Z7746 u28 28) u52 52),Z499⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),(R Z5036 u112 112),(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨Z2048,(R (R Z5618 u96 96) u112 112),Z2048,Z2048⟩,⟨Z3321,Z6939,Z3321,Z3321⟩⟩,⟨⟨Z651,(R Z4654 u112 112),Z651,Z651⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5154 u84 84) u120 120),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2241,(R Z5734 u112 112),Z2241,Z2241⟩,⟨Z3519,(R Z7143 u52 52),Z3519,Z3519⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42031 ok42031)
