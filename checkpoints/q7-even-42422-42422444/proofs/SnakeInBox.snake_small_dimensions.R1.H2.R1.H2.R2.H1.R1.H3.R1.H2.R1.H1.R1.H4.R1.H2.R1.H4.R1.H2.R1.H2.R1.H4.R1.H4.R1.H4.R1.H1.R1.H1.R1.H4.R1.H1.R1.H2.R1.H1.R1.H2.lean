import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s28677 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981884783385329718) (lf 90117) (lf 90117)) (node (lf 15369347237) (lf 8855419034664868462636) (lf 15369347237) (lf 15369347237)) (node (lf 6376005711) (lf 9150612001129799385178) (lf 6376005711) (lf 6376005711)) (lf 110621361574202983892762670)) (node (node (lf 1269899) (lf 8412490000317058220056) (lf 1269899) (lf 1269899)) (node (lf 792728653582860428) (lf 9150611981338590085174) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 103367511432038939215151174) (lf 8191020978444014092300) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 17114783927)) (node (node (lf 10268876947) (lf 9371954879332323426328) (lf 10268876947) (lf 10268876947)) (node (lf 105015642742935) (lf 9150639008433912496192) (lf 105015642742935) (lf 105015642742935)) (node (lf 1144036915530023070) (lf 999906875724562464) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3244315)) (node (node (lf 8043492070650799079562) (lf 7084369473998944649260) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691389105) (lf 1117012562409111628) (lf 106115691389105) (lf 106115691389105)) (lf 135805189808295) (lf 3391835))) (node (node (node (lf 1335431) (lf 14228185172) (lf 1335431) (lf 1335431)) (node (lf 11879637157) (lf 9372026947921477763116) (lf 11879637157) (lf 11879637157)) (node (lf 16040714439) (lf 9150666047623862812768) (lf 16040714439) (lf 16040714439)) (lf 9372026984762366017742)) (node (node (lf 385031) (lf 8265006119719660945432) (lf 385031) (lf 385031)) (node (lf 11879702699) (lf 136352327729216) (lf 11879702699) (lf 11879702699)) (node (lf 136904298930329) (lf 8191327223218675843084) (lf 136904298930329) (lf 136904298930329)) (lf 2089087)) (node (node (lf 47832447000599) (lf 8486276978811053899804) (lf 47832447000599) (lf 47832447000599)) (node (lf 16711622839) (lf 119860995244116) (lf 16711622839) (lf 16711622839)) (node (lf 6913040483) (lf 8560262118987189125158) (lf 6913040483) (lf 6913040483)) (lf 3326247)) (node (node (lf 6375612447) (lf 8412580083304722071596) (lf 6375612447) (lf 6375612447)) (node (lf 14161633475) (lf 1144030862041071700) (lf 14161633475) (lf 14161633475)) (lf 16175145191) (lf 3506533))) (node (node (node (lf 4630814725) (lf 16644137080) (lf 4630814725) (lf 4630814725)) (node (lf 12416589961) (lf 12214517814) (lf 12416589961) (lf 12416589961)) (node (lf 5839167571) (lf 7969660047360073564168) (lf 5839167571) (lf 5839167571)) (lf 132507192107185)) (node (node (lf 1695919) (lf 136349643374616) (lf 1695919) (lf 1695919)) (node (lf 11216124835161333678096) (lf 8486457142587358347328) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 999920078253867162) (lf 7969741119849947774998) (lf 999920078253867162) (lf 999920078253867162)) (lf 3195139)) (node (node (lf 48930482233367) (lf 864776896133988380) (lf 48930482233367) (lf 48930482233367)) (node (lf 1392794) (lf 123159932829786) (lf 1392794) (lf 1392794)) (node (lf 1603338648727339076) (lf 1044943977549987910) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3350935)) (node (node (lf 35736342732825) (lf 139649520484396) (lf 35736342732825) (lf 35736342732825)) (node (lf 12027736546106338197510) (lf 9150621005030519259220) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 131407411962027) (lf 3359091))) (node (node (node (lf 1237127) (lf 1117015861950873696) (lf 1237127) (lf 1237127)) (node (lf 11745452195) (lf 8634031089679745056822) (lf 11745452195) (lf 11745452195)) (node (lf 1531270608053633044) (lf 8560262102494514708488) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 1859795)) (node (node (lf 14027202705) (lf 1026904284635775000) (lf 14027202705) (lf 14027202705)) (node (lf 12416491669) (lf 8855419045659984740416) (lf 12416491669) (lf 12416491669)) (node (lf 69825364451415) (lf 8191327228716233981974) (lf 69825364451415) (lf 69825364451415)) (lf 3211535)) (node (node (lf 119309428007049) (lf 139648446742556) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953575599) (lf 136354743648356) (lf 12953575599) (lf 12953575599)) (node (lf 57731273252903) (lf 8191291225207982391364) (lf 57731273252903) (lf 57731273252903)) (lf 3391821)) (node (node (lf 11476983971) (lf 8634031084182186917932) (lf 11476983971) (lf 11476983971)) (node (lf 129207314768067) (lf 1117015860944044118) (lf 129207314768067) (lf 129207314768067)) (lf 62129856929895) (lf 3473791)))) (node (node (node (node (lf 155659) (lf 12886040640) (lf 155659) (lf 155659)) (node (lf 56628540203047) (lf 8634085127377715462188) (lf 56628540203047) (lf 56628540203047)) (node (lf 7449731147) (lf 9150639022727563657306) (lf 7449731147) (lf 7449731147)) (lf 132507192090799)) (node (node (lf 80999653353768227677749252) (lf 9150359763266782461976) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1062946280693858444) (lf 9371999931821271629878) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 66526426882133) (lf 7231799293808627335180) (lf 66526426882133) (lf 66526426882133)) (lf 1693419988264484952)) (node (node (lf 117108525703317) (lf 8855491081263790243864) (lf 117108525703317) (lf 117108525703317)) (node (lf 855785096552431766) (lf 9372062987713613070400) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 53332689952801) (lf 999917870841004064) (lf 53332689952801) (lf 53332689952801)) (lf 3178785)) (node (node (lf 86322065875085) (lf 819749695953223724) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953518256) (lf 1117018059967332428) (lf 12953518256) (lf 12953518256)) (lf 9076843046387410583718) (lf 3277151))) (node (node (node (lf 1597579) (lf 15301640199) (lf 1597579) (lf 1597579)) (node (lf 12416589991) (lf 7822284278442500816950) (lf 12416589991) (lf 12416589991)) (node (lf 62128917192781) (lf 9371981942711529554020) (lf 62128917192781) (lf 62128917192781)) (lf 9372026984762097385646)) (node (node (lf 81605370723245044590002182) (lf 8855301930079440338968) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11745452199) (lf 981890277923455040) (lf 11745452199) (lf 11745452199)) (node (lf 136354006204568) (lf 7969669061156398088212) (lf 136354006204568) (lf 136354006204568)) (lf 1720444884563509310)) (node (node (lf 84023517546408279781031942) (lf 9371720694350722990108) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16711688377) (lf 128657088397396) (lf 16711688377) (lf 16711688377)) (node (lf 7181492323) (lf 1071957878195994672) (lf 7181492323) (lf 7181492323)) (lf 3309867)) (node (node (lf 4228112407) (lf 9150449846254446313516) (lf 4228112407) (lf 4228112407)) (node (lf 55531042086981) (lf 8855419056655101018196) (lf 55531042086981) (lf 55531042086981)) (lf 16712081641) (lf 3391851))) (node (node (node (lf 13221568645) (lf 1053958868151468039) (lf 13221568645) (lf 13221568645)) (node (lf 1044936280432230564) (lf 126456051843126) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 6107586627) (lf 101164196823048) (lf 6107586627) (lf 6107586627)) (lf 1085498367919587536)) (node (node (lf 3288473613) (lf 1116976278525280280) (lf 3288473613) (lf 3288473613)) (node (lf 16174686383) (lf 9371900858127027437632) (lf 16174686383) (lf 16174686383)) (node (lf 15101305051) (lf 972878684648833046) (lf 15101305051) (lf 15101305051)) (lf 3482023)) (node (node (lf 10330573015638421454868) (lf 8855301932278463594524) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 368669) (lf 131956025983066) (lf 368669) (lf 368669)) (node (lf 130307766132933) (lf 972891881070067792) (lf 130307766132933) (lf 130307766132933)) (lf 3195205)) (node (node (lf 53330676293657) (lf 1008900880974053420) (lf 53330676293657) (lf 53330676293657)) (node (lf 113263053914246) (lf 9372026969911710318676) (lf 113263053914246) (lf 113263053914246)) (lf 1071986469458690218) (lf 3424633))) (node (node (node (lf 9739988966106397196292) (lf 7822122132363240767512) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1417261) (lf 981884780365398070) (lf 1417261) (lf 1417261)) (node (lf 121510599237781) (lf 666609712812425228) (lf 121510599237781) (lf 121510599237781)) (lf 8121147495)) (node (node (lf 1812111379) (lf 1116976278525362200) (lf 1812111379) (lf 1812111379)) (node (lf 1343636) (lf 8486511185782886891584) (lf 1343636) (lf 1343636)) (node (lf 123710025195727) (lf 8191327230915257237530) (lf 123710025195727) (lf 123710025195727)) (lf 3326223)) (node (node (lf 7969822186296669536392) (lf 1026906483659030556) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 140200686117047) (lf 136354877866086) (lf 140200686117047) (lf 140200686117047)) (node (lf 131407277777123) (lf 7969930297422576746566) (lf 131407277777123) (lf 131407277777123)) (lf 3342673)) (node (node (lf 1315075282931302404) (lf 981879282807259180) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 1053962173196812426) (lf 1117019159478976598) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 69826572574823) (lf 10201653272)))) (node (node (node (node (lf 548883) (lf 954868679756480523) (lf 548883) (lf 548883)) (node (lf 10847144912193109417990) (lf 8634103141776224976940) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14027448523) (lf 9372063002007264231514) (lf 14027448523) (lf 14027448523)) (lf 140203907735759)) (node (node (lf 6346382602072256233604) (lf 7822239225953552613400) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228259887) (lf 116561118134336) (lf 4228259887) (lf 4228259887)) (node (lf 66526426882073) (lf 855785093665898508) (lf 66526426882073) (lf 66526426882073)) (lf 136904835801273)) (node (node (lf 117108525670533) (lf 9372026936926361485336) (lf 117108525670533) (lf 117108525670533)) (node (lf 1107989974220062870) (lf 15033172044) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1585320401054597152) (lf 8781695104366632828964) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3195173)) (node (node (lf 120956816408724) (lf 8633895976193365557292) (lf 120956816408724) (lf 120956816408724)) (node (lf 5033746499) (lf 1144050653250650188) (lf 5033746499) (lf 5033746499)) (lf 62129454243941) (lf 3408225))) (node (node (node (lf 7158066364012550996100) (lf 15435874311) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637880999) (lf 8412580088802280210486) (lf 15637880999) (lf 15637880999)) (node (lf 132506252353743) (lf 9150639029324633423974) (lf 132506252353743) (lf 132506252353743)) (lf 62129856913457)) (node (node (lf 1433745) (lf 116558433779736) (lf 1433745) (lf 1433745)) (node (lf 16040452263) (lf 1053947873035124800) (lf 16040452263) (lf 16040452263)) (node (lf 52232909840411) (lf 7674755343157132083220) (lf 52232909840411) (lf 52232909840411)) (lf 140204310257855)) (node (node (lf 711652314142883974) (lf 7822239228152575868956) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12953526425) (lf 14630469718) (lf 12953526425) (lf 12953526425)) (node (lf 15369789603) (lf 7969930285327948841008) (lf 15369789603) (lf 15369789603)) (lf 3309873)) (node (node (lf 12819095707) (lf 11543429164) (lf 12819095707) (lf 12819095707)) (node (lf 125908377182341) (lf 8634085149367948017748) (lf 125908377182341) (lf 125908377182341)) (lf 1630363545429098570) (lf 3285391))) (node (node (node (lf 11074183301) (lf 1008926172358901850) (lf 11074183301) (lf 11074183301)) (node (lf 1400875) (lf 139650191573046) (lf 1400875) (lf 1400875)) (node (lf 14698569923) (lf 7969786148149640167432) (lf 14698569923) (lf 14698569923)) (lf 1085497268139327664)) (node (node (lf 3288604689) (lf 8412670144302153367576) (lf 3288604689) (lf 3288604689)) (node (lf 16174686381) (lf 1035933474257289280) (lf 16174686381) (lf 16174686381)) (node (lf 15101304989) (lf 7453367393773962166294) (lf 15101304989) (lf 15101304989)) (lf 3211529)) (node (node (lf 84122774184073) (lf 10469687324) (lf 84122774184073) (lf 84122774184073)) (node (lf 69823350956087) (lf 126458870415456) (lf 69823350956087) (lf 69823350956087)) (node (lf 1062977070778040484) (lf 1044957171689521246) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3227975)) (node (node (lf 87046201075363972919787536) (lf 1080958476085723180) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1035941177349128326) (lf 1053962166686400598) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16175177963) (lf 3539321))) (node (node (node (lf 1188963496839159814) (lf 6715389545532692463640) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 24741897609229) (lf 1053942375477067830) (lf 24741897609229) (lf 24741897609229)) (node (lf 990910679573217428) (lf 6493920523659648335884) (lf 990910679573217428) (lf 990910679573217428)) (lf 8523800663)) (node (node (lf 14161191059) (lf 8486484142194890063896) (lf 14161191059) (lf 14161191059)) (node (lf 11437512784544503578662) (lf 8486529200181396406336) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 140202833862815) (lf 972874282441244704) (lf 140202833862815) (lf 140202833862815)) (lf 3227927)) (node (node (lf 10404098780955983101962) (lf 8486484144393913319452) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 17114325167) (lf 139653681234026) (lf 17114325167) (lf 17114325167)) (node (lf 135805324288199) (lf 8781650096957661364312) (lf 135805324288199) (lf 135805324288199)) (lf 3473749)) (node (node (lf 11611185315) (lf 1053936877918928940) (lf 11611185315) (lf 11611185315)) (node (lf 42336231399437) (lf 1144046255204073558) (lf 42336231399437) (lf 42336231399437)) (lf 61030076833871) (lf 10470121500)))) (node (node (node (node (lf 1204357) (lf 1116998268757737479) (lf 1204357) (lf 1204357)) (node (lf 12282355879) (lf 8855491092258906521644) (lf 12282355879) (lf 12282355879)) (node (lf 13893198023) (lf 9150621011627589025888) (lf 13893198023) (lf 13893198023)) (lf 131407411994799)) (node (node (lf 253969) (lf 864774696439644184) (lf 253969) (lf 253969)) (node (lf 7449468971) (lf 125357211287616) (lf 7449468971) (lf 7449468971)) (node (lf 66526963769369) (lf 972878683977744396) (lf 66526963769369) (lf 66526963769369)) (lf 1121531562716496056)) (node (node (lf 1237015) (lf 774704902915325980) (lf 1237015) (lf 1237015)) (node (lf 16711622839) (lf 16107044940) (lf 16711622839) (lf 16711622839)) (node (lf 123709958095056) (lf 7453376409769309945894) (lf 123709958095056) (lf 123709958095056)) (lf 3211559)) (node (node (lf 1302559) (lf 864785691555921964) (lf 1302559) (lf 1302559)) (node (lf 15235326147) (lf 1035944469373567060) (lf 15235326147) (lf 15235326147)) (lf 1621357445551800420) (lf 3375461))) (node (node (node (lf 2483101701) (lf 15704580202) (lf 2483101701) (lf 2483101701)) (node (lf 15637815461) (lf 9150449851752004452406) (lf 15637815461) (lf 15637815461)) (node (lf 131955422773392) (lf 9372063010803357253738) (lf 131955422773392) (lf 131955422773392)) (lf 1657386792662138928)) (node (node (lf 1433735) (lf 125354526933016) (lf 1433735) (lf 1433735)) (node (lf 62126769446957) (lf 954868679890862144) (lf 62126769446957) (lf 62126769446957)) (node (lf 1558295504352788506) (lf 972859988789952534) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 140204243140798)) (node (node (lf 1253401) (lf 8486322014807327686684) (lf 1253401) (lf 1253401)) (node (lf 12819194011) (lf 15704342614) (lf 12819194011) (lf 12819194011)) (node (lf 15772442819) (lf 909834889216999492) (lf 15772442819) (lf 15772442819)) (lf 3277117)) (node (node (lf 14966841503) (lf 126455380754476) (lf 14966841503) (lf 14966841503)) (node (lf 125358554259588) (lf 8634103163766457532500) (lf 125358554259588) (lf 125358554259588)) (lf 131407546245323) (lf 3408241))) (node (node (node (lf 188423) (lf 1080983766396960858) (lf 188423) (lf 188423)) (node (lf 10994736874783047434250) (lf 954863182332723254) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 46734814781461) (lf 1044936277747367944) (lf 46734814781461) (lf 46734814781461)) (lf 811059)) (node (node (lf 11879456909) (lf 9150539907251877609496) (lf 11879456909) (lf 11879456909)) (node (lf 16174817457) (lf 1144019866924793920) (lf 16174817457) (lf 16174817457)) (node (lf 53332690034775) (lf 7674755344256643710998) (lf 53332690034775) (lf 53332690034775)) (lf 3326217)) (node (node (lf 119307280507017) (lf 126454307012636) (lf 119307280507017) (lf 119307280507017)) (node (lf 11732417495893667069982) (lf 139653010145376) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1892455) (lf 7453376426261984362564) (lf 1892455) (lf 1892455)) (lf 3162443)) (node (node (lf 3422855203) (lf 8043735273822407524396) (lf 3422855203) (lf 3422855203)) (node (lf 99740291179273090748661770) (lf 1026943867054456918) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16175177901) (lf 3359103))) (node (node (node (lf 221195) (lf 7822194189957278826520) (lf 221195) (lf 221195)) (node (lf 97318390292645) (lf 9150566945342316298294) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232775721031) (lf 7305577262904345001996) (lf 52232775721031) (lf 52232775721031)) (lf 17114800375)) (node (node (lf 945840594210685075) (lf 8412724187497681911832) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 135802505339063) (lf 9371972915721065496640) (lf 135802505339063) (lf 135802505339063)) (node (lf 1008928926708908190) (lf 122058139484192) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3490073)) (node (node (lf 10537361555) (lf 9371972895929856196636) (lf 10537361555) (lf 10537361555)) (node (lf 4362592305) (lf 116554004594764) (lf 4362592305) (lf 4362592305)) (lf 127008828350631) (lf 3408215)) (node (node (lf 15369347237) (lf 8265123224305089069100) (lf 15369347237) (lf 15369347237)) (node (lf 1495237412451287052) (lf 8634085152666482901082) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 110621361578709332567834670) (lf 981879285827190828))))) (node (node (node (node (node (lf 155653) (lf 12885426183) (lf 155653) (lf 155653)) (node (lf 15369281669) (lf 9150566939844758159404) (lf 15369281669) (lf 15369281669)) (node (lf 7449747535) (lf 9371972930014716657754) (lf 7449747535) (lf 7449747535)) (lf 132507192090855)) (node (node (lf 1400971) (lf 8486276976612030644248) (lf 1400971) (lf 1400971)) (node (lf 1062946280693907620) (lf 9371972910223507357750) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 103367511432038939215151126) (lf 8559955859918876213260) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16577781943)) (node (node (lf 10537312403) (lf 9150611964845915668504) (lf 10537312403) (lf 10537312403)) (node (lf 135802505322663) (lf 9371999937318829768768) (lf 135802505322663) (lf 135802505322663)) (node (lf 1843297) (lf 972886377069330464) (lf 1843297) (lf 1843297)) (lf 3277083)) (node (node (lf 1286173) (lf 100067101294636) (lf 1286173) (lf 1286173)) (node (lf 106115624272048) (lf 1144034160575987788) (lf 106115624272048) (lf 106115624272048)) (lf 9076870068535266394310) (lf 3440987))) (node (node (node (lf 1597575) (lf 1106006) (lf 1597575) (lf 1597575)) (node (lf 12416508069) (lf 9372062976718496792620) (lf 12416508069) (lf 12416508069)) (node (lf 16040845519) (lf 9372026976508780085344) (lf 16040845519) (lf 16040845519)) (lf 9372026984762366017710)) (node (node (lf 385055) (lf 8412580072309605793816) (lf 385055) (lf 385055)) (node (lf 11879702695) (lf 139650862661696) (lf 11879702695) (lf 11879702695)) (node (lf 136354476007636) (lf 8560262104693537964044) (lf 136354476007636) (lf 136354476007636)) (lf 69826438225983)) (node (node (lf 84022336846697872777953286) (lf 8633850931400998748188) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 136901614297241) (lf 123159530176596) (lf 136901614297241) (lf 136901614297241)) (node (lf 7181475939) (lf 972878685991010346) (lf 7181475939) (lf 7181475939)) (lf 3162411)) (node (node (lf 2080595991) (lf 8486367059599694495788) (lf 2080595991) (lf 2080595991)) (node (lf 15235375299) (lf 8265123246295321624660) (lf 15235375299) (lf 15235375299)) (lf 16712016103) (lf 3359079))) (node (node (node (lf 9463472261) (lf 17046757502) (lf 9463472261) (lf 9463472261)) (node (lf 15637881009) (lf 119858981978166) (lf 15637881009) (lf 15637881009)) (node (lf 6107603027) (lf 6493929528659879837704) (lf 6107603027) (lf 6107603027)) (lf 132507192074449)) (node (node (lf 7600842271574581133446) (lf 139648178307096) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879702701) (lf 8634031095177303195712) (lf 11879702701) (lf 11879702701)) (node (lf 999920078253801626) (lf 7969786155846221561878) (lf 999920078253801626) (lf 999920078253801626)) (lf 3227907)) (node (node (lf 48929945346057) (lf 8412580074508629049372) (lf 48929945346057) (lf 48929945346057)) (node (lf 12752076954) (lf 125358956118106) (lf 12752076954) (lf 12752076954)) (node (lf 1603338648727339044) (lf 1071965575314260038) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3522881)) (node (node (lf 53328528777241) (lf 954857684640301100) (lf 53328528777241) (lf 53328528777241)) (node (lf 12027736550504854511622) (lf 9150639019429028773972) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 131407411765419) (lf 3252619))) (node (node (node (lf 1368199) (lf 6346382606463792283672) (lf 1368199) (lf 1368199)) (node (lf 15772016811) (lf 8855392018564662329398) (lf 15772016811) (lf 15772016811)) (node (lf 1531272257522401300) (lf 8781695088973470040072) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 16510632146)) (node (node (lf 936845489248239752) (lf 1035911484024733720) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1507492) (lf 9150566950839874437184) (lf 1507492) (lf 1507492)) (node (lf 69825364451407) (lf 8560262110191096102934) (lf 69825364451407) (lf 69825364451407)) (lf 3244303)) (node (node (lf 828746454143238280) (lf 8265096193911231774748) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953575583) (lf 139653278580836) (lf 12953575583) (lf 12953575583)) (node (lf 61029808136231) (lf 8191327254005001420868) (lf 61029808136231) (lf 61029808136231)) (lf 3457357)) (node (node (lf 15235113123) (lf 8855392013067104190508) (lf 15235113123) (lf 15235113123)) (node (lf 981897982089117834) (lf 1117018059967332438) (lf 981897982089117834) (lf 981897982089117834)) (lf 69826572574827) (lf 3506559)))) (node (node (node (node (lf 286731) (lf 105562176585792) (lf 286731) (lf 286731)) (node (lf 10846928735012479320070) (lf 9150593961442522431532) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 6375989319) (lf 9371999951612480929882) (lf 6375989319) (lf 6375989319)) (lf 140203907735783)) (node (node (lf 81000833945388945089052676) (lf 9371720692151699734552) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1433647) (lf 9150666024534118629430) (lf 1433647) (lf 1433647)) (node (lf 48934106603545) (lf 7453160222693544607756) (lf 48934106603545) (lf 48934106603545)) (lf 206716307161192)) (node (node (lf 10268876933) (lf 9150638986443679940632) (lf 10268876933) (lf 10268876933)) (node (lf 1107989974287311014) (lf 14227767372) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 53332287299617) (lf 1044953867785797664) (lf 53332287299617) (lf 53332287299617)) (lf 3244321)) (node (node (lf 121506572230805) (lf 8043600165833586163756) (lf 121506572230805) (lf 121506572230805)) (node (lf 1597507) (lf 1053968763756265548) (lf 1597507) (lf 1597507)) (lf 9076870068535266164902) (lf 3318163))) (node (node (node (lf 1335443) (lf 15301927012) (lf 1335443) (lf 1335443)) (node (lf 11879637129) (lf 864791189785149494) (lf 11879637129) (lf 11879637129)) (node (lf 12396644407632502292496) (lf 9150639028225121796196) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 9372022478413690945710)) (node (node (lf 1187979) (lf 9150449835259330035736) (lf 1187979) (lf 1187979)) (node (lf 12819226795) (lf 1008911876090331200) (lf 12819226795) (lf 12819226795)) (node (lf 136354476007576) (lf 101165002129428) (lf 136354476007576) (lf 136354476007576)) (lf 1720444884026638398)) (node (node (lf 100615582834835) (lf 7084369465202851627036) (lf 100615582834835) (lf 100615582834835)) (node (lf 1515673) (lf 131955623329876) (lf 1515673) (lf 1515673)) (node (lf 15504023779) (lf 7969876242132420296752) (lf 15504023779) (lf 15504023779)) (lf 3178801)) (node (node (lf 6375596055) (lf 9371810775139363586092) (lf 6375596055) (lf 6375596055)) (node (lf 11953868503918561476612) (lf 9150566961834990714964) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 1117024664621465828) (lf 3441003))) (node (node (node (lf 10000375941) (lf 1053958868151468043) (lf 10000375941) (lf 10000375941)) (node (lf 1044931881714614408) (lf 128655075131446) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 14698586323) (lf 972852292208558088) (lf 14698586323) (lf 14698586323)) (lf 1085498367919587504)) (node (node (lf 2214731785) (lf 954846689658306584) (lf 2214731785) (lf 2214731785)) (node (lf 132504104607919) (lf 981890277923536960) (lf 132504104607919) (lf 132504104607919)) (node (lf 14832853205) (lf 999900282413105174) (lf 14832853205) (lf 14832853205)) (lf 3514795)) (node (node (lf 10330573011789929414664) (lf 9371810766343270563868) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 173727132516380) (lf 136354072559706) (lf 173727132516380) (lf 173727132516380)) (node (lf 130307766132901) (lf 999917876880851032) (lf 130307766132901) (lf 130307766132901)) (lf 3227973)) (node (node (lf 87045020344130017658339344) (lf 1026915279751970860) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1035941177349128326) (lf 9372062998708729348180) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1071986469458493610) (lf 3449251))) (node (node (node (lf 9739988966106397196292) (lf 702645110525100056) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26941055131685) (lf 1008906378532274230) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311307415701) (lf 6051198665889813790732) (lf 119311307415701) (lf 119311307415701)) (lf 8121147479)) (node (node (lf 1812127763) (lf 1143997876692238360) (lf 1812127763) (lf 1812127763)) (node (lf 12349374612) (lf 8634085138372831739968) (lf 12349374612) (lf 12349374612)) (node (lf 140202833862875) (lf 972867685371379744) (lf 140202833862875) (lf 140202833862875)) (lf 3227925)) (node (node (lf 972878684850667656) (lf 1035913683047989276) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12819292335) (lf 139653412798566) (lf 12819292335) (lf 12819292335)) (node (lf 135805726957799) (lf 8560262136579375169606) (lf 135805726957799) (lf 135805726957799)) (lf 3375445)) (node (node (lf 1315106069726666786) (lf 1008900880974135340) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 8634058124478159274122) (lf 1144040757645852758) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 69826572574799) (lf 954846692946640920)))) (node (node (node (node (lf 548899) (lf 105562176667712) (lf 548899) (lf 548899)) (node (lf 88859811120685952352403462) (lf 9150611975841031946284) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027448519) (lf 9150612004428334268512) (lf 14027448519) (lf 14027448519)) (lf 140203907735727)) (node (node (lf 702640716170477700) (lf 819738700836945944) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7449485359) (lf 12885606464) (lf 7449485359) (lf 7449485359)) (node (lf 66526963769429) (lf 882806691430170636) (lf 66526963769429) (lf 66526963769429)) (lf 136905708339416)) (node (node (lf 14295474325) (lf 9372062965723380514840) (lf 14295474325) (lf 14295474325)) (node (lf 12953526455) (lf 15301640268) (lf 12953526455) (lf 12953526455)) (node (lf 123710025179345) (lf 972878685722574886) (lf 123710025179345) (lf 123710025179345)) (lf 3227941)) (node (node (lf 120956816408716) (lf 8855256905078282829868) (lf 120956816408716) (lf 120956816408716)) (node (lf 13356277955) (lf 981901273039814740) (lf 13356277955) (lf 13356277955)) (lf 66527500755045) (lf 3440993))) (node (node (node (lf 1089541) (lf 15436144742) (lf 1089541) (lf 1089541)) (node (lf 15637733513) (lf 8486367065097252634678) (lf 15637733513) (lf 15637733513)) (node (lf 132506252353681) (lf 9150666050922397696102) (lf 132506252353681) (lf 132506252353681)) (lf 62129856716849)) (node (node (lf 1695889) (lf 10201251864) (lf 1695889) (lf 1695889)) (node (lf 16040583343) (lf 1080969471202000960) (lf 16040583343) (lf 16040583343)) (node (lf 1558297154224275530) (lf 8560262109091584475156) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 140203773386943)) (node (node (lf 819738705199775878) (lf 819740899860201500) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 16711688377) (lf 15033172054) (lf 16711688377) (lf 16711688377)) (node (lf 15772475619) (lf 8191327243009885143088) (lf 15772475619) (lf 15772475619)) (lf 3326257)) (node (node (lf 14966579355) (lf 119858310889516) (lf 14966579355) (lf 14966579355)) (node (lf 125358554259650) (lf 8855446078252865290324) (lf 125358554259650) (lf 125358554259650)) (lf 1630363545429098538) (lf 3309935))) (node (node (node (lf 13221666949) (lf 1026940570868416602) (lf 13221666949) (lf 13221666949)) (node (lf 58827026571307) (lf 100061330112566) (lf 58827026571307) (lf 58827026571307)) (node (lf 14698569875) (lf 855785093397463048) (lf 14698569875) (lf 14698569875)) (lf 974947)) (node (node (lf 5436088337) (lf 8486457120597125791768) (lf 5436088337) (lf 5436088337)) (node (lf 132504104607917) (lf 1053947873035206720) (lf 132504104607917) (lf 132504104607917)) (node (lf 14832803997) (lf 7674728322658879438870) (lf 14832803997) (lf 14832803997)) (lf 3227913)) (node (node (lf 101715094462613) (lf 119857237147676) (lf 101715094462613) (lf 101715094462613)) (node (lf 69823350956063) (lf 128657893703776) (lf 69823350956063) (lf 69823350956063)) (node (lf 1044961022799544484) (lf 1071978769453793374) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3260743)) (node (node (lf 1335331) (lf 1116987273641558060) (lf 1335331) (lf 1335331)) (node (lf 1663051) (lf 1080983764853276758) (lf 1663051) (lf 1663051)) (lf 15906726117) (lf 3187075))) (node (node (node (lf 10268844169) (lf 7084324427007554584600) (lf 10268844169) (lf 10268844169)) (node (lf 3020251149) (lf 1144014369366655030) (lf 3020251149) (lf 3020251149)) (node (lf 972894631594852500) (lf 828743704692031500) (lf 972894631594852500) (lf 972894631594852500)) (lf 8523800631)) (node (node (lf 10403111059) (lf 8634058094784834912280) (lf 10403111059) (lf 10403111059)) (node (lf 11437512784544503578646) (lf 8634103152771341254720) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 140202699612367) (lf 104465953177632) (lf 140202699612367) (lf 140202699612367)) (lf 3277079)) (node (node (lf 85232590831888008332066826) (lf 8486511165991677591580) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 17114325151) (lf 136355548954736) (lf 17114325151) (lf 17114325151)) (node (lf 128108608413863) (lf 8781695132953935151192) (lf 128108608413863) (lf 128108608413863)) (lf 3490133)) (node (node (lf 125905692565667) (lf 1080958476085805100) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388872717) (lf 1144050653250650198) (lf 44535388872717) (lf 44535388872717)) (lf 61030076833839) (lf 11543830572)))) (node (node (node (node (lf 1335429) (lf 1116998269764829248) (lf 1335429) (lf 1335429)) (node (lf 15503581351) (lf 9150638997438796218412) (lf 15503581351) (lf 15503581351)) (node (lf 14966972619) (lf 9371981940512506298464) (lf 14966972619) (lf 14966972619)) (lf 140203773485263)) (node (node (lf 385041) (lf 7822284261949826400280) (lf 385041) (lf 385041)) (node (lf 4228243495) (lf 126456722931776) (lf 4228243495) (lf 4228243495)) (node (lf 136904298930389) (lf 999900281742016524) (lf 136904298930389) (lf 136904298930389)) (lf 136904768684216)) (node (node (lf 30238247673875) (lf 7822194192156302082076) (lf 30238247673875) (lf 30238247673875)) (node (lf 12953526455) (lf 16643981388) (lf 12953526455) (lf 12953526455)) (node (lf 123709958062288) (lf 8781559997477323096102) (lf 123709958062288) (lf 123709958062288)) (lf 3227943)) (node (node (lf 2214846491) (lf 7822284272944942678060) (lf 2214846491) (lf 2214846491)) (node (lf 13624729795) (lf 1053958868151484500) (lf 13624729795) (lf 13624729795)) (lf 132506789404901) (lf 3391845))) (node (node (node (lf 4630585349) (lf 16107233392) (lf 4630585349) (lf 4630585349)) (node (lf 12416491657) (lf 9371810780636921724982) (lf 12416491657) (lf 12416491657)) (node (lf 1080987069898670224) (lf 9372063014101892137072) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 1657386792661942320)) (node (node (lf 1695879) (lf 126454038577176) (lf 1695879) (lf 1695879)) (node (lf 62126769446929) (lf 8043735284817523802176) (lf 62126769446929) (lf 62126769446929)) (node (lf 122610379350171) (lf 7453223278585886048278) (lf 122610379350171) (lf 122610379350171)) (lf 140203706269886)) (node (node (lf 18143619768341) (lf 105563585773596) (lf 18143619768341) (lf 18143619768341)) (node (lf 1556650) (lf 16107044950) (lf 1556650) (lf 1556650)) (node (lf 15772442787) (lf 936856486981271620) (lf 15772442787) (lf 15772442787)) (lf 3162431)) (node (node (lf 35736342749209) (lf 128654404042796) (lf 35736342749209) (lf 35736342749209)) (node (lf 1630279) (lf 9150611997831264501844) (lf 1630279) (lf 1630279)) (lf 131407546245291) (lf 3441009))) (node (node (node (lf 319495) (lf 1035951068658057312) (lf 319495) (lf 319495)) (node (lf 11745468587) (lf 8043735279319965663286) (lf 11745468587) (lf 11745468587)) (node (lf 1531272257522516036) (lf 1071957875511640072) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 1666396739890462770)) (node (node (lf 14026940557) (lf 9371900836136794882072) (lf 14026940557) (lf 14026940557)) (node (lf 16174686353) (lf 8265123235300205346880) (lf 16174686353) (lf 16174686353)) (node (lf 69825498701915) (lf 8560199059796312801302) (lf 69825498701915) (lf 69825498701915)) (lf 3195149)) (node (node (lf 119309428007063) (lf 128653330300956) (lf 119309428007063) (lf 119309428007063)) (node (lf 11732696719620923834398) (lf 126459138850916) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 61029942616135) (lf 7969885260326791331908) (lf 61029942616135) (lf 61029942616135)) (lf 3195211)) (node (node (lf 2886000675) (lf 8265096202707324796972) (lf 2886000675) (lf 2886000675)) (node (lf 99740291233317385788735498) (lf 1035951066443415638) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 15906676909) (lf 3383707))) (node (node (node (lf 352267) (lf 774702704563159064) (lf 352267) (lf 352267)) (node (lf 97318390243469) (lf 9371927874227233570870) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232775720983) (lf 7453151215494289850380) (lf 52232775720983) (lf 52232775720983)) (lf 16712130791)) (node (node (lf 1220629) (lf 8634085116382599184408) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 9150620994035402981440) (lf 101717107859607) (lf 101717107859607)) (node (lf 1144037465621479582) (lf 127555697704992) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3522841)) (node (node (lf 14698127515) (lf 9371981903129110954012) (lf 14698127515) (lf 14698127515)) (node (lf 35738356162593) (lf 1117009263874179148) (lf 35738356162593) (lf 35738356162593)) (lf 135805726941383) (lf 3424599)) (node (node (lf 1351813) (lf 8412697176895033917484) (lf 1351813) (lf 1351813)) (node (lf 1695823) (lf 8855446081551400173658) (lf 1695823) (lf 1695823)) (lf 110620845065368920025317422) (lf 1116987274648551468))))) (node (node (node (node (node (lf 286725) (lf 12886007872) (lf 286725) (lf 286725)) (node (lf 1368103) (lf 9371927868729675431980) (lf 1368103) (lf 1368103)) (node (lf 5302214727) (lf 9371981937213971415130) (lf 5302214727) (lf 5302214727)) (lf 140203907735787)) (node (node (lf 1663115) (lf 8633850929201975492632) (lf 1663115) (lf 1663115)) (node (lf 1062946280693907596) (lf 9371981917422762115126) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1777753) (lf 8781316788803793485836) (lf 1777753) (lf 1777753)) (lf 1144050661371723958)) (node (node (lf 14295408787) (lf 9371972893730832941080) (lf 14295408787) (lf 14295408787)) (node (lf 135802505322647) (lf 9150666030031676768320) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332690018385) (lf 999913472794427424) (lf 53332690018385) (lf 53332690018385)) (lf 3293467)) (node (node (lf 18143888236557) (lf 819749695282135084) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953567416) (lf 1117015860944044108) (lf 12953567416) (lf 12953567416)) (lf 9076870068535266394278) (lf 3473755))) (node (node (node (lf 1204363) (lf 14630838362) (lf 1204363) (lf 1204363)) (node (lf 11208532105) (lf 105565330604086) (lf 11208532105) (lf 11208532105)) (node (lf 1712209) (lf 9372063005305799114848) (lf 1712209) (lf 1712209)) (lf 8855513644349823500462)) (node (node (lf 647199) (lf 8486367048604578218008) (lf 647199) (lf 647199)) (node (lf 12819243183) (lf 954868679756578880) (lf 12819243183) (lf 12819243183)) (node (lf 123159866671256) (lf 8781695091172493295628) (lf 123159866671256) (lf 123159866671256)) (lf 1720444884563640414)) (node (node (lf 84023517438318590189256710) (lf 8855211860285916020764) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1581241) (lf 125358553464916) (lf 1581241) (lf 1581241)) (node (lf 6778806339) (lf 1071957877793341482) (lf 6778806339) (lf 6778806339)) (lf 3195179)) (node (node (lf 4228112411) (lf 8633941012189639344172) (lf 4228112411) (lf 4228112411)) (node (lf 8338874188302428700867) (lf 8412697198885266473044) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 16175145189) (lf 3457383))) (node (node (node (lf 10000343173) (lf 17046790270) (lf 10000343173) (lf 10000343173)) (node (lf 15637815433) (lf 123157516910646) (lf 15637815433) (lf 15637815433)) (node (lf 6107619411) (lf 828744803935240200) (lf 6107619411) (lf 6107619411)) (lf 132507192074417)) (node (node (lf 1187857) (lf 954846689524023320) (lf 1187857) (lf 1187857)) (node (lf 132503030849709) (lf 8855392024062220468288) (lf 132503030849709) (lf 132503030849709)) (node (lf 990912328639266970) (lf 855785094336987158) (lf 990912328639266970) (lf 990912328639266970)) (lf 3252619)) (node (node (lf 18143619751945) (lf 8486367050803601473564) (lf 18143619751945) (lf 18143619751945)) (node (lf 532525) (lf 126458467762266) (lf 532525) (lf 532525)) (node (lf 1603336999258325028) (lf 936859785516154954) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3547567)) (node (node (lf 53330676293661) (lf 94563771973676) (lf 53330676293661) (lf 53330676293661)) (node (lf 98531217821735768159698950) (lf 9371999948313946046548) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 129207851638955) (lf 3375481))) (node (node (node (lf 1630343) (lf 7084252369413516525592) (lf 1630343) (lf 1630343)) (node (lf 15771984035) (lf 9150539923744552026166) (lf 15771984035) (lf 15771984035)) (node (lf 119311307530389) (lf 5534689831825006821388) (lf 119311307530389) (lf 119311307530389)) (lf 2023543)) (node (node (lf 1204243) (lf 1053925882802651160) (lf 1204243) (lf 1204243)) (node (lf 1507476) (lf 9371927879724791709760) (lf 1507476) (lf 1507476)) (node (lf 105785658228184424664121374) (lf 8781695096670051434518) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3260687)) (node (node (lf 972861642219094152) (lf 8412670146501176623132) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 17114341567) (lf 128658296356966) (lf 17114341567) (lf 17114341567)) (node (lf 108203214782563847118798918) (lf 8560262135479863541828) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3178833)) (node (node (lf 1017906985415508131) (lf 9150539918246993887276) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 1053955576127045770) (lf 1144039658134208598) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 62129856929871) (lf 1105931)))) (node (node (node (node (lf 548875) (lf 954868679756480519) (lf 548875) (lf 548875)) (node (lf 10847144907794593103878) (lf 9371954890327439704108) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7449731143) (lf 9150666044325327929434) (lf 7449731143) (lf 7449731143)) (lf 132507192058063)) (node (node (lf 95118293082253) (lf 7084369463003828371480) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719403) (lf 9372026953419035902006) (lf 3288719403) (lf 3288719403)) (node (lf 66526963769431) (lf 7674521151578461880332) (lf 66526963769431) (lf 66526963769431)) (lf 206716307161176)) (node (node (lf 14295441557) (lf 9371999915328597213208) (lf 14295441557) (lf 14295441557)) (node (lf 1107989974287310998) (lf 704588) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 1585320401457315920) (lf 1071984262045827104) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3277089)) (node (node (lf 121506572181645) (lf 8264961094718503436332) (lf 121506572181645) (lf 121506572181645)) (node (lf 4765294659) (lf 1117021358502264908) (lf 4765294659) (lf 4765294659)) (lf 9076870067985174806694) (lf 3342687))) (node (node (node (lf 1597587) (lf 15301640203) (lf 1597587) (lf 1597587)) (node (lf 15637815463) (lf 8043645207327418089526) (lf 15637815463) (lf 15637815463)) (node (lf 12396716465226540220432) (lf 9150666049822886068324) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 1974385)) (node (node (lf 1187975) (lf 9371810764144247308312) (lf 1187975) (lf 1187975)) (node (lf 16040452267) (lf 1026926274868248640) (lf 16040452267) (lf 16040452267)) (node (lf 1117015867454554264) (lf 972858889278324756) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 140204310388959)) (node (node (lf 100615985504407) (lf 100066027552796) (lf 100615985504407) (lf 100615985504407)) (node (lf 2039993) (lf 136353669906516) (lf 2039993) (lf 2039993)) (node (lf 15772459235) (lf 7969885249331675054128) (lf 15772459235) (lf 15772459235)) (lf 3211569)) (node (node (lf 6375858207) (lf 11543347244) (lf 6375858207) (lf 6375858207)) (node (lf 11953940561512599404548) (lf 9371927890719907987540) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 1925227) (lf 3457387))) (node (node (node (lf 11074117765) (lf 125353386082390) (lf 11074117765) (lf 11074117765)) (node (lf 1044936280432230536) (lf 131953610063926) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 14295916739) (lf 828753600028393480) (lf 14295916739) (lf 14295916739)) (lf 1085498367919390896)) (node (node (lf 3288473609) (lf 8043735262827291246616) (lf 3288473609) (lf 3288473609)) (node (lf 12953460909) (lf 1008911876090413120) (lf 12953460909) (lf 12953460909)) (node (lf 14832853149) (lf 1044936278686892054) (lf 14832853149) (lf 14832853149)) (lf 3383707)) (node (node (lf 10330573015638421454856) (lf 10469605404) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1564735) (lf 139652607492186) (lf 1564735) (lf 1564735)) (node (lf 128108474179749) (lf 1044953873154637912) (lf 128108474179749) (lf 128108474179749)) (lf 3162439)) (node (node (lf 87046200935750735069642768) (lf 1035922479140929580) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 126457193447558) (lf 1026940568519524438) (lf 126457193447558) (lf 126457193447558)) (lf 1062978719843958954) (lf 3473785))) (node (node (node (lf 1188959098322862084) (lf 8633778871607937433624) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 26941055131661) (lf 1026920777310191670) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510330671253) (lf 6124985642184786214924) (lf 121510330671253) (lf 121510330671253)) (lf 8121147447)) (node (node (lf 10134659219) (lf 8265123213309972791320) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 9150593972437638709312) (lf 1499191) (lf 1499191)) (node (lf 123710025195679) (lf 101166210138144) (lf 123710025195679) (lf 123710025195679)) (lf 3162391)) (node (node (lf 972878684850651272) (lf 1053928081825906716) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12819292319) (lf 131957099724906) (lf 12819292319) (lf 12819292319)) (node (lf 131407277777095) (lf 8191291228506517274698) (lf 131407277777095) (lf 131407277777095)) (lf 3391829)) (node (node (lf 10773348923200854310916) (lf 1026915279752052780) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535388921925) (lf 1117021358502264918) (lf 44535388921925) (lf 44535388921925)) (lf 69826572574767) (lf 83571944112152)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981890277923356679) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745419427) (lf 9371972904725949218860) (lf 11745419427) (lf 11745419427)) (node (lf 14966989007) (lf 9371972933313251541088) (lf 14966989007) (lf 14966989007)) (lf 140203773485287)) (node (node (lf 774698310208405636) (lf 9150404799263056248856) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3154468903) (lf 119859653066816) (lf 3154468903) (lf 3154468903)) (node (lf 53332287332377) (lf 909828289194442764) (lf 53332287332377) (lf 53332287332377)) (lf 136905708339384)) (node (node (lf 14295408773) (lf 6715389547731715719196) (lf 14295408773) (lf 14295408773)) (node (lf 1515703) (lf 15435874380) (lf 1515703) (lf 1515703)) (node (lf 123709890961617) (lf 1071957877524906022) (lf 123709890961617) (lf 123709890961617)) (lf 3260709)) (node (node (lf 990878240020267148) (lf 9150404810258172526636) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13624713411) (lf 1008922871206690900) (lf 13624713411) (lf 13624713411)) (lf 66528037642343) (lf 3490145))) (node (node (node (lf 872488965) (lf 15435874315) (lf 872488965) (lf 872488965)) (node (lf 12416589989) (lf 8633941017687197483062) (lf 12416589989) (lf 12416589989)) (node (lf 131956429430990) (lf 9372063008604333998182) (lf 131956429430990) (lf 131956429430990)) (lf 62129454063665)) (node (node (lf 1433739) (lf 119856968712216) (lf 1433739) (lf 1433739)) (node (lf 1450033) (lf 1116998268757835840) (lf 1450033) (lf 1450033)) (node (lf 1558297154224275482) (lf 8781695095570539806740) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 140204243271902)) (node (node (lf 819742003801809030) (lf 8264961085922410414108) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 136902151184537) (lf 15301640278) (lf 136902151184537) (lf 136902151184537)) (node (lf 15504007363) (lf 8781695110963702595632) (lf 15504007363) (lf 15504007363)) (lf 3359031)) (node (node (lf 12819095703) (lf 123156845821996) (lf 12819095703) (lf 12819095703)) (node (lf 116561454579844) (lf 9150593983432754987092) (lf 116561454579844) (lf 116561454579844)) (lf 1630363545428901930) (lf 3342703))) (node (node (node (lf 13221798021) (lf 1035947770123173978) (lf 13221798021) (lf 13221798021)) (node (lf 10994466657705893576714) (lf 1026920777310109750) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 981901281160872082) (lf 972878683709308936) (lf 981901281160872082) (lf 981901281160872082)) (lf 974931)) (node (node (lf 5436219409) (lf 8634031073187070640152) (lf 5436219409) (lf 5436219409)) (node (lf 132503030833297) (lf 1080969471202082880) (lf 132503030833297) (lf 132503030833297)) (node (lf 1008927827197329564) (lf 7969876227838769135638) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3260681)) (node (node (lf 119307280507029) (lf 123155772080156) (lf 119307280507029) (lf 119307280507029)) (node (lf 69823216672815) (lf 131956428636256) (lf 69823216672815) (lf 69823216672815)) (node (lf 1062975421309026468) (lf 1071984267011932264) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3293511)) (node (node (lf 2617548835) (lf 1144008871808434220) (lf 2617548835) (lf 2617548835)) (node (lf 58829979623499) (lf 1117012562409111638) (lf 58829979623499) (lf 58829979623499)) (lf 15906726061) (lf 3219847))) (node (node (node (lf 684626317392527492) (lf 94568200896536) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 26941055082509) (lf 8412697182392592056374) (lf 26941055082509) (lf 26941055082509)) (node (lf 990909030104334484) (lf 7010429357724455305228) (lf 990909030104334484) (lf 990909030104334484)) (lf 7986798679)) (node (node (lf 14161207443) (lf 9150566928849641881624) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091751) (lf 8855464081656258527296) (lf 105015777091751) (lf 105015777091751)) (node (lf 140202699612319) (lf 114361557975072) (lf 140202699612319) (lf 140202699612319)) (lf 3293463)) (node (node (lf 10404368998033136959498) (lf 8634085118581622439964) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 9371810785588483047582) (lf 139654083887216) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 131407143526599) (lf 3539285)) (node (node (lf 15369281699) (lf 1116987273641639980) (lf 15369281699) (lf 15369281699)) (node (lf 1495239061920104516) (lf 8412724223781565628506) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 69826438324303) (lf 94567060308012)))) (node (node (node (node (lf 1597573) (lf 1116998268757737483) (lf 1597573) (lf 1597573)) (node (lf 15503646887) (lf 9371999926323713490988) (lf 15503646887) (lf 15503646887)) (node (lf 16040714443) (lf 9150639026026098540640) (lf 16040714443) (lf 16040714443)) (lf 140203773485231)) (node (node (lf 647185) (lf 864774697110732824) (lf 647185) (lf 647185)) (node (lf 7449468967) (lf 128655746220096) (lf 7449468967) (lf 7449468967)) (node (lf 123709622493337) (lf 1071957875780075532) (lf 123709622493337) (lf 123709622493337)) (lf 1941725)) (node (node (lf 30238650343447) (lf 774704903586414620) (lf 30238650343447) (lf 30238650343447)) (node (lf 136902151184567) (lf 17046683724) (lf 136902151184567) (lf 136902151184567)) (node (lf 123709823844560) (lf 7969930279830390702118) (lf 123709823844560) (lf 123709823844560)) (lf 3260711)) (node (node (lf 2214846487) (lf 864785692227010604) (lf 2214846487) (lf 2214846487)) (node (lf 14161600707) (lf 1080980466318360660) (lf 14161600707) (lf 14161600707)) (lf 15638257893) (lf 3424613))) (node (node (node (lf 2483134469) (lf 16107266160) (lf 2483134469) (lf 2483134469)) (node (lf 15637880997) (lf 12214435894) (lf 15637880997) (lf 15637880997)) (node (lf 131956429430928) (lf 5460866824533992112136) (lf 131956429430928) (lf 131956429430928)) (lf 1657386792259289136)) (node (node (lf 1433759) (lf 128653061865496) (lf 1433759) (lf 1433759)) (node (lf 11215908654132681342992) (lf 8265096213702441074752) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 122610245001371) (lf 7969732112650693017622) (lf 122610245001371) (lf 122610245001371)) (lf 3162371)) (node (node (lf 13745439023113) (lf 864776895462899740) (lf 13745439023113) (lf 13745439023113)) (node (lf 1556634) (lf 16643981398) (lf 1556634) (lf 1556634)) (node (lf 1876069) (lf 999906881764573252) (lf 1876069) (lf 1876069)) (lf 3244351)) (node (node (lf 53328528793625) (lf 131952938975276) (lf 53328528793625) (lf 53328528793625)) (node (lf 56630687948871) (lf 9371972926716181774420) (lf 56630687948871) (lf 56630687948871)) (lf 130307900137643) (lf 3457393))) (node (node (node (lf 581639) (lf 1053965467167572064) (lf 581639) (lf 581639)) (node (lf 11611234467) (lf 8265096208204882935862) (lf 11611234467) (lf 11611234467)) (node (lf 1531272257522515988) (lf 7969876220142187741192) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 2023651)) (node (node (lf 11879456905) (lf 981868287690981400) (lf 11879456905) (lf 11879456905)) (node (lf 132504104607889) (lf 8412697187890150195264) (lf 132504104607889) (lf 132504104607889)) (node (lf 69825498701911) (lf 7969930271034297679894) (lf 69825498701911) (lf 69825498701911)) (lf 3244301)) (node (node (lf 119307280490633) (lf 131951865233436) (lf 119307280490633) (lf 119307280490633)) (node (lf 96114251527134608588390430) (lf 128658162139236) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 61029942616103) (lf 7969903274725300846660) (lf 61029942616103) (lf 61029942616103)) (lf 3244363)) (node (node (lf 11208532131) (lf 8412670155297269645356) (lf 11208532131) (lf 11208532131)) (node (lf 129206509461699) (lf 1053965465221333078) (lf 129206509461699) (lf 129206509461699)) (lf 1080994218402152620) (lf 3408255))) (node (node (node (lf 614411) (lf 8043555118842196099096) (lf 614411) (lf 614411)) (node (lf 130304007577765) (lf 8412724203990356328502) (lf 130304007577765) (lf 130304007577765)) (node (lf 48934106488855) (lf 7674512144379207122956) (lf 48934106488855) (lf 48934106488855)) (lf 16712130743)) (node (node (lf 46731190542357) (lf 8855446045267516456984) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802102669479) (lf 9371981922920320254016) (lf 135802102669479) (lf 135802102669479)) (node (lf 9371954918371161129118) (lf 130854232637472) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3162395)) (node (node (lf 14698143899) (lf 9150638988642703196188) (lf 14698143899) (lf 14698143899)) (node (lf 4362477601) (lf 136347495612492) (lf 4362477601) (lf 4362477601)) (lf 135805726941351) (lf 3490135)) (node (node (lf 1876133) (lf 8486484153190006341676) (lf 1876133) (lf 1876133)) (node (lf 5436465227) (lf 9150593986731289870426) (lf 5436465227) (lf 5436465227)) (lf 110621361578709332567638062) (lf 12214919222))))) (node (node (node (node (node (lf 548869) (lf 12885426187) (lf 548869) (lf 548869)) (node (lf 56628540137507) (lf 8412724198492798189612) (lf 56628540137507) (lf 56628540137507)) (node (lf 6375989323) (lf 8855491117547673960538) (lf 6375989323) (lf 6375989323)) (lf 132507192090831)) (node (node (lf 42334217805837) (lf 8855211858086892765208) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062944631225090188) (lf 9150639002936354357302) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53332287348821) (lf 828744804203675660) (lf 53332287348821) (lf 53332287348821)) (lf 2039929)) (node (node (lf 10537345173) (lf 9150620972045170425880) (lf 10537345173) (lf 10537345173)) (node (lf 135801968320663) (lf 9372026958916594040896) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332690018337) (lf 1044949469739221024) (lf 53332690018337) (lf 53332690018337)) (lf 3326235)) (node (node (lf 2214830107) (lf 7822239236948668891180) (lf 2214830107) (lf 2214830107)) (node (lf 12953567408) (lf 1144037459110920268) (lf 12953567408) (lf 12953567408)) (lf 8781695141208057757862) (lf 3490139))) (node (node (node (lf 1335435) (lf 15033491552) (lf 1335435) (lf 1335435)) (node (lf 15637733541) (lf 864791189114060854) (lf 15637733541) (lf 15637733541)) (node (lf 62128917192783) (lf 9150621013826612281444) (lf 62128917192783) (lf 62128917192783)) (lf 9372026984762365821102)) (node (node (lf 647215) (lf 8633941001194523066392) (lf 647215) (lf 647215)) (node (lf 16040468655) (lf 105558888251456) (lf 16040468655) (lf 16040468655)) (node (lf 1117015867454554264) (lf 828744804740546580) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 1720444884563640382)) (node (node (lf 84023517546408279848181766) (lf 9150359765465805717532) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12953526425) (lf 126458065109076) (lf 12953526425) (lf 12953526425)) (node (lf 6778806307) (lf 972878686393663536) (lf 6778806307) (lf 6778806307)) (lf 3244331)) (node (node (lf 6375596059) (lf 8855301941074556616748) (lf 6375596059) (lf 6375596059)) (node (lf 1613893) (lf 8634058127770183745620) (lf 1613893) (lf 1613893)) (lf 16712016101) (lf 3309929))) (node (node (node (lf 11074084997) (lf 116554004594695) (lf 11074084997) (lf 11074084997)) (node (lf 15637880969) (lf 125356540198966) (lf 15637880969) (lf 15637880969)) (node (lf 5839151123) (lf 7969669054559328321544) (lf 5839151123) (lf 5839151123)) (lf 132507057856721)) (node (node (lf 1140957193) (lf 1053925882802569240) (lf 1140957193) (lf 1140957193)) (node (lf 12953460911) (lf 9150539929242110165056) (lf 12953460911) (lf 12953460911)) (node (lf 999919527894007962) (lf 882806692101259286) (lf 999919527894007962) (lf 999919527894007962)) (lf 3318163)) (node (node (lf 48930482233353) (lf 8633941003393546321948) (lf 48930482233353) (lf 48930482233353)) (node (lf 532509) (lf 128657491050586) (lf 532509) (lf 532509)) (node (lf 1603338648727093284) (lf 999910180299456586) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3178821)) (node (node (lf 53328528744465) (lf 981879282807177260) (lf 53328528744465) (lf 53328528744465)) (node (lf 127007486173379) (lf 9150666041026793046100) (lf 127007486173379) (lf 127007486173379)) (lf 1071986469458690250) (lf 3408249))) (node (node (node (lf 1122313) (lf 85772107743256) (lf 1122313) (lf 1122313)) (node (lf 8633859947400709554314) (lf 9371900852629469298742) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 117112149942421) (lf 5682263784414951669772) (lf 117112149942421) (lf 117112149942421)) (lf 8523817079)) (node (node (lf 1543675923) (lf 1080947480969527320) (lf 1543675923) (lf 1543675923)) (node (lf 12349374612) (lf 8412724209487914467392) (lf 12349374612) (lf 12349374612)) (node (lf 105785658223678075989245982) (lf 8191291202118238208026) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3293455)) (node (node (lf 972878684850667668) (lf 8634031075386093895708) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 106115691372703) (lf 131956831289446) (lf 106115691372703) (lf 106115691372703)) (node (lf 108203214782563847118798886) (lf 8781560015069509140550) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3244369)) (node (node (lf 1351717) (lf 9371900847131911159852) (lf 1351717) (lf 1351717)) (node (lf 1053962173398212746) (lf 1053968763756265558) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 62129856929839) (lf 702645113813434392)))) (node (node (node (node (lf 286739) (lf 954868683179196480) (lf 286739) (lf 286739)) (node (lf 10847144912192639614982) (lf 8486529189186280128556) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7449862223) (lf 9372026973210245202010) (lf 7449862223) (lf 7449862223)) (lf 132507192058031)) (node (node (lf 95118293049477) (lf 100065759117336) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288719399) (lf 12885524544) (lf 3288719399) (lf 3288719399)) (node (lf 53332287348761) (lf 7969669056758351577100) (lf 53332287348761) (lf 53332287348761)) (lf 206716307046488)) (node (node (lf 10537312389) (lf 9150666008041444212760) (lf 10537312389) (lf 10537312389)) (node (lf 1107986675685179542) (lf 14630469708) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1585320401457315872) (lf 8191327236412815376420) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3178789)) (node (node (lf 86321998758028) (lf 8412535047308448284716) (lf 86321998758028) (lf 86321998758028)) (node (lf 5033730115) (lf 1117024657037197388) (lf 5033730115) (lf 5033730115)) (lf 1908841) (lf 3375457))) (node (node (node (lf 1597603) (lf 15301959780) (lf 1597603) (lf 1597603)) (node (lf 12416508041) (lf 8265006136212335362102) (lf 12416508041) (lf 12416508041)) (node (lf 12396716473473078771728) (lf 9372063007504822370404) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 62129856913489)) (node (node (lf 1302673) (lf 10201169944) (lf 1302673) (lf 1302673)) (node (lf 12819226791) (lf 1035933474257207360) (lf 12819226791) (lf 12819226791)) (node (lf 1794139) (lf 972878684514615316) (lf 1794139) (lf 1794139)) (lf 140204310388927)) (node (node (lf 6715326495144419672198) (lf 819740899189112860) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16711622809) (lf 139652204838996) (lf 16711622809) (lf 16711622809)) (node (lf 15369789635) (lf 7969903263730184568880) (lf 15369789635) (lf 15369789635)) (lf 3244337)) (node (node (lf 10671579287) (lf 116559775957036) (lf 10671579287) (lf 10671579287)) (node (lf 125908377182403) (lf 8412724220483030745172) (lf 125908377182403) (lf 125908377182403)) (lf 61030076604459) (lf 3162479))) (node (node (node (lf 13221601413) (lf 139646433148939) (lf 13221601413) (lf 13221601413)) (node (lf 1044936280432214152) (lf 136351656640566) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 14295916691) (lf 7969741112153366380552) (lf 14295916691) (lf 14295916691)) (lf 1085498367650955440)) (node (node (lf 5435957257) (lf 8265096191712208519192) (lf 5435957257) (lf 5435957257)) (node (lf 11879686289) (lf 1026926274868330560) (lf 11879686289) (lf 11879686289)) (node (lf 15101305045) (lf 1071957876451164182) (lf 15101305045) (lf 15101305045)) (lf 3178761)) (node (node (lf 10330573015638421438472) (lf 116558702215196) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 35738356211759) (lf 125359358771296) (lf 35738356211759) (lf 35738356211759)) (node (lf 1062977070778040516) (lf 1071975470918910040) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3211591)) (node (node (lf 87046201075363972919820304) (lf 1053936877918847020) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 126457663250566) (lf 1035947767908483158) (lf 126457663250566) (lf 126457663250566)) (lf 1071985919098699946) (lf 3506553))) (node (node (node (lf 1188963496369373188) (lf 9371648634557661675544) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 3020251173) (lf 1035927976699150390) (lf 3020251173) (lf 3020251173)) (node (lf 990910679573217476) (lf 6272559594774731063308) (lf 990910679573217476) (lf 990910679573217476)) (lf 8523800679)) (node (node (lf 10403094675) (lf 8412697165899917639704) (lf 10403094675) (lf 10403094675)) (node (lf 34638307581975) (lf 9371954901322555981888) (lf 34638307581975) (lf 34638307581975)) (node (lf 140202833862863) (lf 972868784883023904) (lf 140202833862863) (lf 140202833862863)) (lf 3211543)) (node (node (lf 1269787) (lf 1080949679992782876) (lf 1269787) (lf 1269787)) (node (lf 17114325175) (lf 136355146301546) (lf 17114325175) (lf 17114325175)) (node (lf 131407277777063) (lf 8191327257303536304202) (lf 131407277777063) (lf 131407277777063)) (lf 3424597)) (node (node (lf 1351843) (lf 1035922479141011500) (lf 1351843) (lf 1351843)) (node (lf 44535388921869) (lf 1117024657037197398) (lf 44535388921869) (lf 44535388921869)) (lf 69826438324327) (lf 10470088732)))) (node (node (node (node (lf 1106053) (lf 981890277923356683) (lf 1106053) (lf 1106053)) (node (lf 15503515811) (lf 9150620983040286703660) (lf 15503515811) (lf 15503515811)) (node (lf 16040730831) (lf 8855473106447699329120) (lf 16040730831) (lf 16040730831)) (lf 131407411994831)) (node (node (lf 774704907278172292) (lf 105563317338136) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 4228243499) (lf 123158187999296) (lf 4228243499) (lf 4228243499)) (node (lf 66526426865689) (lf 936849886958714892) (lf 66526426865689) (lf 66526426865689)) (lf 136905708208312)) (node (node (lf 7822122132367603810436) (lf 94568469331996) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12416639129) (lf 15704342604) (lf 12416639129) (lf 12416639129)) (node (lf 123709958095064) (lf 7969876236634862157862) (lf 123709958095064) (lf 123709958095064)) (lf 3162407)) (node (node (lf 120956816359564) (lf 105564659515436) (lf 120956816359564) (lf 120956816359564)) (node (lf 14161584323) (lf 1026937269984608340) (lf 14161584323) (lf 14161584323)) (lf 66528037642341) (lf 3514795))) (node (node (node (lf 1409359877) (lf 15436177510) (lf 1409359877) (lf 1409359877)) (node (lf 11879620745) (lf 8855301946572114755638) (lf 11879620745) (lf 11879620745)) (node (lf 123159329751184) (lf 9150666053121420951658) (lf 123159329751184) (lf 123159329751184)) (lf 1657386792662138960)) (node (node (lf 1695883) (lf 123155503644696) (lf 1695883) (lf 1695883)) (node (lf 62126769446959) (lf 1144019866924712000) (lf 62126769446959) (lf 62126769446959)) (node (lf 1558297154224209946) (lf 101165136347158) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 140204243271870)) (node (node (lf 819742003734659206) (lf 8412535038512355262492) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16711622809) (lf 15435874390) (lf 16711622809) (lf 16711622809)) (node (lf 15504007331) (lf 972881985465417790) (lf 15504007331) (lf 15504007331)) (lf 3178813)) (node (node (lf 14966579351) (lf 125355869110316) (lf 14966579351) (lf 14966579351)) (node (lf 125357547602052) (lf 9371954912317672259668) (lf 125357547602052) (lf 125357547602052)) (lf 1630361895557480490) (lf 3375473))) (node (node (node (lf 73735) (lf 1053962168632688730) (lf 73735) (lf 73735)) (node (lf 90068884478223274941366282) (lf 1116992771199696950) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1744981) (lf 999900281473581064) (lf 1744981) (lf 1744981)) (lf 811091)) (node (node (lf 9731940489) (lf 8855392002071987912728) (lf 9731940489) (lf 9731940489)) (node (lf 12953460881) (lf 1116998268757917760) (lf 12953460881) (lf 12953460881)) (node (lf 1826911) (lf 8560172038198548529174) (lf 1826911) (lf 1826911)) (lf 3293449)) (node (node (lf 101715094462601) (lf 125354795368476) (lf 101715094462601) (lf 101715094462601)) (node (lf 69823216672799) (lf 136354475212896) (lf 69823216672799) (lf 69823216672799)) (node (lf 1062977070777794724) (lf 8781695118660283990078) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3342663)) (node (node (lf 2885984291) (lf 954857684774584364) (lf 2885984291) (lf 2885984291)) (node (lf 99739700883462732043010058) (lf 1144034160575987798) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16175177957) (lf 3416479))) (node (node (node (lf 106507) (lf 774702703892070424) (lf 106507) (lf 106507)) (node (lf 3020201997) (lf 8634058111277509328950) (lf 3020201997) (lf 3020201997)) (node (lf 990910679573102740) (lf 7231790286609372577804) (lf 990910679573102740) (lf 990910679573102740)) (lf 7986667575)) (node (node (lf 14161240211) (lf 9371927857734559154200) (lf 14161240211) (lf 14161240211)) (node (lf 105015777091735) (lf 9150611986836148224064) (lf 105015777091735) (lf 105015777091735)) (node (lf 1144037465621479630) (lf 118759604551712) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3326231)) (node (node (lf 10671595675) (lf 9371954881531346681884) (lf 10671595675) (lf 10671595675)) (node (lf 1581121) (lf 139654620758136) (lf 1581121) (lf 1581121)) (lf 131407143526567) (lf 3359063)) (node (node (lf 1417381) (lf 1144008871808516140) (lf 1417381) (lf 1417381)) (node (lf 1495239061920104460) (lf 8486511200076538052698) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 69826438324271) (lf 94567060389932)))) (node (node (node (node (lf 1204359) (lf 1105996) (lf 1204359) (lf 1204359)) (node (lf 8486322024707295297670) (lf 9150666019036560490540) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14966972615) (lf 9371999954911015813216) (lf 14966972615) (lf 14966972615)) (lf 140203773452495)) (node (node (lf 385035) (lf 8043645190834743672856) (lf 385035) (lf 385035)) (node (lf 7449600047) (lf 131954281152576) (lf 7449600047) (lf 7449600047)) (node (lf 136903762026649) (lf 8191291194421656813580) (lf 136903762026649) (lf 136903762026649)) (lf 1933532)) (node (node (lf 47830836387863) (lf 8412490002516081475612) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416639129) (lf 14227783764) (lf 12416639129) (lf 12416639129)) (node (lf 1859683) (lf 8191327237512327004198) (lf 1859683) (lf 1859683)) (lf 3309863)) (node (node (lf 4228128799) (lf 8043645201829859950636) (lf 4228128799) (lf 4228128799)) (node (lf 15235342531) (lf 1117009263874195540) (lf 15235342531) (lf 15235342531)) (lf 136905372803303) (lf 3457381))) (node (node (node (lf 4630683653) (lf 16644104312) (lf 4630683653) (lf 4630683653)) (node (lf 15637717129) (lf 116560447045686) (lf 15637717129) (lf 15637717129)) (node (lf 1728595) (lf 828743704423596040) (lf 1728595) (lf 1728595)) (lf 132507192107217)) (node (node (lf 1695903) (lf 131951596797976) (lf 1695903) (lf 1695903)) (node (lf 11216124826914795126800) (lf 8412670166292385923136) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 999920078253867210) (lf 828753600967917590) (lf 999920078253867210) (lf 999920078253867210)) (lf 3187075)) (node (node (lf 18143619768329) (lf 7822284264148849655836) (lf 18143619768329) (lf 18143619768329)) (node (lf 12752076954) (lf 17046683734) (lf 12752076954) (lf 12752076954)) (node (lf 57731139018789) (lf 972886383511928902) (lf 57731139018789) (lf 57731139018789)) (lf 3309887)) (node (node (lf 18143888220177) (lf 136350985551916) (lf 18143888220177) (lf 18143888220177)) (node (lf 12027664488512300269574) (lf 8634112170965712289876) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 131407411962059) (lf 3482023))) (node (node (node (lf 1122439) (lf 1080987064931844192) (lf 1122439) (lf 1122439)) (node (lf 15772000427) (lf 8412670160794827784246) (lf 15772000427) (lf 15772000427)) (node (lf 12544182333624451366932) (lf 8191327221019652587528) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 2023635)) (node (node (lf 14026940553) (lf 1008889885857857560) (lf 14026940553) (lf 14026940553)) (node (lf 8855301943827497320592) (lf 8634058116775067467840) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 69825498701903) (lf 8191291199919214952470) (lf 69825498701903) (lf 69825498701903)) (lf 3162383)) (node (node (lf 119309428007061) (lf 136349911810076) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953575607) (lf 131956697071716) (lf 12953575607) (lf 12953575607)) (node (lf 65427989127207) (lf 7969930296323065118788) (lf 65427989127207) (lf 65427989127207)) (lf 3342667)) (node (node (lf 11476967587) (lf 8486457131592242069548) (lf 11476967587) (lf 11476967587)) (node (lf 129207314800843) (lf 1080987063388209238) (lf 129207314800843) (lf 129207314800843)) (lf 1957999) (lf 3441023))) (node (node (node (lf 1155211) (lf 8264916047727113371672) (lf 1155211) (lf 1155211)) (node (lf 130304007577741) (lf 9150593966940080570422) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232641372183) (lf 7969660049559096819724) (lf 52232641372183) (lf 52232641372183)) (lf 17114783975)) (node (node (lf 10182728842672787832836) (lf 9150593950447406153752) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 135802102669463) (lf 8855491103254022799424) (lf 135802102669463) (lf 135802102669463)) (node (lf 1144037465621381278) (lf 972885277557686304) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3195163)) (node (node (lf 14698111123) (lf 9372026939125384740892) (lf 14698111123) (lf 14698111123)) (node (lf 1441187619047604256) (lf 1035947767908483148) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 131407143297191) (lf 3359067)) (node (node (lf 11611185285) (lf 8634058105779951190060) (lf 11611185285) (lf 11611185285)) (node (lf 5436465223) (lf 9371954915616207143002) (lf 5436465223) (lf 5436465223)) (lf 110621361578709332299202606) (lf 100064618528822))))))
set_option maxRecDepth 524288 in
private def p28677 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d263c587a68d871ec436147398f621e22386c7b10e191b063ea86c08e6f1f543a447118faa1c4232dc7c10cb50d2e39b834a8d871ce41a540158d860052360c6c100291af635e801480d3032c02b80689c1f016c7074e2181d601647104e5988263a526eac0831ba936760328d9c87c702141f1409780fe025a04ac07f012936360318d8c87cb02141f243e9810a0fa210fc063043d099e0418266825f0184097413780c204da048c07f012104c60308130830302040c043cd80ca0f321e7c065079d054e0a98e589bbb19ec6ee4db5873636d26bcc0631af13ac638581ca9caf054c71740699cae01a2757c539006138be076813380c204ca09ac0610269024e03f80929c0f0a44068837b05791c9671787248e7f010c02f8e068797007c01683ca87a301941e8471f8f161cfa382c7050e3d3ab632f86b89d5713744f4475f8e821d7a37ec7d30df93aa604081b31d4536860248da08dcb0ab4315420d80b6083203ac05f00e902a637280a89d4f016c17787169d4b038420980c29d470384750c41501853a7e16380c29d3b0b240614e9b80f638f274cc74d0d9d3a5e37f874e9d2b018c2b983ce9d2739440e84e71872239c238bc7170151383e14a8e0e9d2303847154e8f8e9e1d6e3ea875a9c57020c15080c287cf02141f346df80ae02a436f87d30d9e01b40028e1085ab0b540614751815238ac09246e381521b7c37187d30f861b3c3a8806b000e0efa745c0a90dbe1b8c3e987c30d9e1d4474583be87d702141f54e8d80c60a8c0614e8b800e01b2744c503085d3a1e20a85009d0b0bbc70d4e8385de38f2740c6d30e4d39fe06684050d8939f61fe805707220f0273dc057078139e6066840b0ac21b1273bc76508591ba637480a89ceb02a436f87d30d9e01b2739c057027e0492738c5af07b539be2848dac8d8b015c3624e6d8dbe02a2735c2d9070d3846708820c9ccf015c7334e698da61cba038c05700e1399e01c80689ccb04fc065828f1c35398e02b8e089cc3015c01d806a9cbf0dec1604e5d8a1210ba70dc0570db61e2c38f820b001e001470d46db80ae1b5c37a86da8e2f1c5c10847298f161ca272dc061036e04c23a5c7c30e9539660768e428eaf1d043ab47058f161c12370c6e1015136b6054842f1b5a1b7a72bce3f03951b7636986dc9cab1114729c4d90969095603d82549ca31bc43854e2980fe036413d8e289bff110c24b8dfe8d971b2c3b94e4f887a143a726c6670d15392e3ee87818fae1e023e4c7cb0f911b9e37380a88edb1f5c3b64e498ce213743544e478b2636523ecc7db0fb237e2722c4170185390e03081b505ee04ba391c7d30e4539060ed856304251c6e3e1871a9c7f1c2c369c7c30da538f602c80a91c5604a271dc7251c5e0afa705ce0b057d38ce6c187989c5301340484e258faa1c9238bce290e351b1e02d8e328d7f1c5c38f86bf0d8e1b3c3aa8e249c731b8c05446c581521b7c37186bf0d8a1b3c3a88e259c4a01b271bc7c30ea138d638f878b0ea938ce0ed820c9c630e4423f83c48db701a400181228113022415e86db1c5f1f543964e2d810a10440614e279c4e02a2378c7c30de138ae3788e298f861b8a713c6e51b72048a398c6c70e61389600383c08ddb1f4c3764e2380b200e4065813f1c1301a40548e090d9d1c0e3d887029c2f385c38b4e218346048a70fc7d30e2d1bfe3ea86fe8e9b1f4c3a64e1d81a2072c0548e090e111bce37987b10e39386e09180691c331bb470bc7d30d9d3856363871e9c271f743d4c7d70f51384638f80a90d8e1b9a707c1db0415383615e8e0b81521cac704c7d30dbd1ef611c83888d931b243de4e0781ae01d2702c6670d4e36143444e0383fa37026c4c6671b11380630586b69bff11746fec7730d1a1b2e36587ce8d9b1b343ec4dfb8386143a6fcc6670d511b3636687c50d1937de33e831d0d2d37d6333868c9be70724247850e9be31dbc22e4def8ce61aa26f6c107065d1cd63ed8734865f0cbc1724deb865637a608682e49bcf04841794de586661a5a3b7c7cb0edd378e33c86b68df31b2c37c4de18ed61dfe3ed877e9bbf1dfc3ed87c49bbb167c3494ddb8ed61dde3ed877685bb0b7416580c29bb319dc2478dd78242120a6eac2a904cd374e3ec87db0f6d37463448dcf8a1a10f63e487cb0f2510d621a80b308793736339835105e1372e220845a9b93006401683b49b8f0cf41a08dc58106077c15582669b530e6c6d44dc3810a10641cd83ea9b830c941714dbf857e36f638b87d30e551cee3e9873a879301941e44dbb8ea636e63d886f29b6f02dc05d80309b6b019420c83c89b67108c06146998cf61a626d8c0ed022d36be33c86969b5b1f4c3b24dab8cf219fc2d54da9810a10641f14da783fa155a6cfc085072a367a6d2c41309f701941c983ca89ef13ec05f84f69b47017c20983ca9b43017c06f80749b3f10441f14d9d88260f226cdc20303ea00c26ccc66d09321a326cbc3d50b69365634585431b271f1c3cdc7d70f35364610e830e9b1f0f5425c4d8d8afe35e26c5c6670b1216342c785df1b131a2c6c3c6a71b0b1f146c1c7db0fb1360633584910d1935fe1918d7d89421a5a562c66d0d19278e562834513c5269e1a38349134d25264a48345124935ee226844f006135e60f082a9043d35de26c8445096535d6549848d152d) (q (ReplayFast.packedGroup 6 0x1e043c8850e9fe301ec14686e69d1f10141c883c51d1e0f6a35ec05b03aa1af27f7c4090722158c1e24fed81d61d427f5c07d080e1e5a7f4c29b035a38e27f3c1d503d13f961938d0182160baa282cfe50a0a142c6804fe59ac6142467f4fe38cde1a9a7f0c421079d3f7e2cb8b66941f2bc41a28a0e9fbb16542c98b5e9fb72bec7ecc345142d3f5e5828fd5868a287a3ecc7d90f893f4e50d8fd1868a2c027e7c44309693f365508fcb868a26fa7e4ca991f8f0d144db4fc58b2e3f0e2a38fc19b261a2a7dfc34516113ef67d58ae29f770d145024fb993ca3ede1a28ac69f6b148c2a24fb39f36030c04083409f63207c1d4882a9f5f0fbc1f68c769f5b2b0c1a289e09f570d145014fa99e3e16ca7d3c6390d921f327d2c7c70eda117277acef5077d3e8e72584b49d330ffc74c83c29f4309ac12a4f9f8b5e38ea7cec57f043d3b3e0d18ece8bfb16bc2fe4f9b81060aac0614f9981ce03ac63346c18d821b423a8c0590ea13a0674082549f2f01540184f958d06198a7c9c0b301621acc3134725851a0af4392825484af0a340eb826b04ad3e46206855b07813e3e31982c09f1b06bc0798136877310641dc4f8b8cfa0c6434b4f898b663e1e1a6825106753e163c387e30f0a1e942f185b10ca61a9213fc27f1f07036404a4f8186be0cea271c4e30bea1a927becf7d07113dfe6c186a49efb3b2c28e4f7b9ebe3dd27bcc5210a853dde220848708b91e362b3878d0f313dd622084871c9211743b787de9ee7134428b4f71865a0b927b7c10705c93db60fb82e29ed7041c19582e49e23134c7884f69899e1a7a7b3c4cf08dd3d963338dfe9ec7178c3534f61869a39227afc34d07093d7615583749eb7112c2374f598ba21a7a19ac3350d2d0ee61cd83d087670ecc00e83b89eaf0e541da4f5589b6143a7a9c4cb089611c27a8c76d0f36150432b845a9e9f11043b6845a9e9b08041744f4b8f4a16da1cbc6610aa2153c02a839707693d2612f83409e8f135c2604f458a5a171a7a1c4cd1e7d3d063c8850c9e7f05ec26044b789b612da79ec7cf0d1937c66f887829e770b641c44f398f221e4c3b687c908ba19543464f378392144279ac5310a5e00c216ac44b097d0b1616282d48c27184c30880c308661462799c11305d13cc608484709e5f07f41714f2d86620e22795c25f0b913ca63b187849e4f097c19d4f25855a3c8e0ef82669e4301f403d8f129e3f1f243d54f1d8d620cf278dce551e331e0c78bc7c90d193c5620a843301853c4e29185b69e23044c2384f0f888612e2786c05b0eaa38dc70a8e3900160832785c07d08121e5a784c04f01253c1e1c88f0587823a6674c806c9e07016423f87bf1b7604a21acc29106f60d62780c03b1dff03340364efd8a66171a77dc29106f61b9c38f83589df313440cb4ef780760f0477ace9900d53bce29986269de318bc2ad85fa80d30dec0cf8068863f0c7c09b4eef83520bbc0914e35819a0a540ed8e349d7b174c75e4e3b84d6075c71d4eed8d9e01b2772c1331dca3672757c1b50261145628a869e8a7714ec7574eeb895e13e22bac5750af6198a774c04b01253b9e269869e9dcb0bfc771c39f073a198a037c56100de3b8670b820c9dbf38c41da4edd89b2073276dc15b1cb53b660ea8e671c2e082a76bc3931b391b7603081b50185022e03586dd01153b56296854e9da71744768c6050b953b3e07581709d9b0d8c0614ecb854a06e47514db3837236ca764c60701853b1e07681369d8b04c4761c02d07913ace2118eb29d830a3c2ae86310bf536ce1598db29d7f107c1e74ebd8a5a173275dc5330b113ae607681309c7f38fc0e64eb787263ad620f83c89d671acc74a46478c8e1a7a728c3930791141e283847b039a39440924dbf851e15743188dbf04193a9623f81289cef1e5c73b4e95856618a273fc10303de00c271ac26d006a38d273dc1b5026939e635985009ce71b4c0364047808e01d2738c2b30842030a71dc28d1c76095a736c6b305660dd2732c77f096538863768e209cbf1b4c0354e5d87260eda720c0db012938d612b8e8100d538c61cc83970cc509d60358e191c410326389872681131e54286403d819200f413a80889c4704fc7104e118e32389412c49a79c6a0f02044c0770111252602d8e108e2f016c38b4045808a01d23edc07d1cfd1f5e1478e788d7f017435f47d5833a388a3e9c4011cb91f2e1488e5e8f8701f473847c180ba39023dfc4071c611ed60328ea48f67067473947b1833a39923d7c3ff1cf501b602b806c80df015c037406b80ae01aa0b8c07902e1082e02d820a84af01ec12b417380f205ca0bac07902e90f0602e83c087b301f41ec43bf80ba0efa1e2c05d07890f0e02e83c2841f016c107421380b6084a108c05b042104a602c8128824b0164092412780b2049a091c05902450f5e03e83d6811701dc04547ad88520fd212cc07b04b10f6e03e83da8f4f269c4a4477b8f961dea3cec7cb0f391d863eb8760802b1f0c00a47138f861c4a375c7c30dd51e5e3e98e6c8d7b1f4c35e47598fa61eba3a2c7d30eb11d0e3a287428df71d1437d47958f2e1e523c3c7970f0d1df63cb877c8ee71e5c3b947a58f7e1eb23d1c7bf0f491d8e3df87628f3f1efc3cf465b8fb6196a3c6c7db0f451d063a087b48f171d043c647698e821da23c4c78b0f65) (ReplayFast.packedGroup 6 0x110c7878de108b52f6e2708bdaa28f0dbc19e514581aa39da7a5cf4b096d377e6ef868a9e97148c7a58784a28737f423151418926118a763cec702d544fe2cb8d94a27b10f4347513b8fb21a3289ccdfd1eed44de0ef8554a1bf437c5b651358b3a1542899c5e31c0944c63d287e10d4d44be6c28ac4a25b1f24726512b8bd23f8a894c5a50aa1449e4af91258b2e2572891c49316dd44863e38688a23f121c549511d8cf21ae288dc493090e2cf288cc4871165445e19b84a4a22b123446551138f4a409a888c2ad0c4d414e06790529cff07ec73f45078342141a772c15b1dc9443e07682e48f1b16443c6503d8b2640f23a9c0cf0ea50eae1c783aa9f1f03547c74fe980b63fa274cc0cf1d313c0e0d58f029de31034778404581be0112861c5d521853e162f18f84a21b069c8244fe780723f9a7efc5931fbd1f4e06987d28f9703443e547c3880a1f0a3e0c2990f811efe02e87bea1fb133487e50d1899643421ebc3fd07ad43260d990c8a17706cc85d510b8b223de27cec2b11f3944261a88dee9cdb06e47364f458ba63d12883c1072061440e87c910301293cfe1f383e507423cfa882c241048e193a881c01b003a099c06083e4a2031a7435a86bb0cbe0ce426050ff8ac61afa87ec17b098543ee0bd8340a1f302c40598267005e0f9287bc4290a191b2e3658d80a1a305ec86850f58b463bda879c6530b6d1b8e3718001001a3bd278fcf1f0d193c16782820ea1e314b42e98550a1df04fc2c550ed819a1afa875ce1900d53b1e09a8ec702d943a61358e06a1cf107415685c30c491afe78286bea087076c82150e587523ed2871c4cf08e119d633a866b0ce230d2870d0df16d617845b850df8bd2178c5b250dd9182165445d50db868209e46e350d98b22165c5b44fdd96c23f745ad50d783aa0a6c10550d59232247c1d4891aa1a71324868c44b0981433e3318e31219b14dc01843d7871e0fb41eb50cb8ada41426eac1e11ba90eb6020853f0759432620d84bd09f9431e2689088a18b431455e848915d94316243848d158d188e0ee821e8c4318840608622a187097c141478d8a423de42f4878c9b5b0a4406a86351b5943063888718a17f122c2478491176901260248074a07b19a4290903d0d1541562b19054a17b110c22d50b3a1661f3a366c6cd0d4907360e8834703993bae2898eeaa17712f40c050b9833a03443a850b78dea3fc638f83588e5309543948ff0a16b115433150b38f2a1442858c1ab215f11fc09250ad868a0afa79ec66b09021df479e4e3f833a032c71f4e5f9cbe1c2a855c6eb0e01216e833885aa153158414780d11e1a0f14006801320b5429e17787b09c7f04fc71f806aa14b1b3c03550a38f9a1a3a850c1d50415427e365868ea13b17a41a88fe2811704fc045509b8cd61a3284cc6cb08b5022e065808aa12f033414787970ea21b3c001806aa12b076c4a450938aba415a363c2950d8d424601a8274a11f1f64726508d857e422e388872ca113176434f50878cf21a4a842c17b0679061601180170769022e0c2808aa1071b2c34450818a561542742c75b0e31162e14d8e848b0f162c32e8586a0ff00d4704507d801a0f12045c035011541ee3768122a0f3199c352507783aa416a83ac023002e175c1db50678cfe419a7f6c1a31fd941ce265869ea0e304ec2874f05802600147824ef78cf21a5261fc06100be30fa779c11305c90c7633e831d0d2932ae1c68ef6994f1624779858a988b31540a08c44987f329c6558c3f00c2017c09d8c4499570184653805f1891329e655813f028a329a655ccab027a32da837c2130de604a267cc13f19f13dfe7bf878e81131aa404487e2a0db1334835c17b032141a641387e903922012833c06500c6182c2c5506586ca0e1a831c4cd0d3d376e6ed845aa0c30804171505f80ca018c29585888ea71b543a983bf000e01aa82ec5c30b8a160a1acc19f06b1416e14789488d7f1afc10650598cc2079282bc1d520ab0a741065053885639ce73987668ebb00740118029005e35ec23943ab87fa0fb41eb83ab0e961d72828c42107a1413e29985cea09b02cc05886b30c55412e1ca83e2a09312c40ba40eb834603ac094504780b206ac37350458746198a821c2950425410602983b6a07f10742df83a307c940f63e3879b0a8140ee30590398cfe1ad281bc6690d1140d62918540a067134428c5031862e0b927c2c4db1f0a195c32a85b11c261a927c2c4db1f0a40a2817c6670d11116632b84590a8940b634e81930322012c04a4f578aa2153c02a8f56a0570414174502989b612ca813c5e10a5216c2812c49d1ea5408e1c182b50c711eee3ce87baa04301fc04185db04020a1a80fc1f705d53b86770806ca03b02dc05a80850106197433d86792021380633f8e0099a703ec22e4c8d810a020426684c29913334c64683ed1911334e1f783f119a5406e33d8694a033360c3534ed18ba23b4280bc77308b540561ea8d76a0271ddc6ec50118b9a173c2e88628a01f0e9c2a9500d8a46150a805c66d1bfd40261ea84b2a00f1254802c44308b9379e33b8de6a0071104245845ca003112c26245698ad2198a142c5d905093c1e2028f069da302140418ed09fff08dc1c44ffd89b612d27fdc07f010213440c94ff99c32048a7fbc04f0129078e0f186629feb198c0f183409fe7))) (q (q (ReplayFast.packedGroup 6 0x1e043c8850d1a7a2c5a94dd29b25052806570834514014a6e94d9288a53b0d144ea529b8d260f5494846939f0a3c645b945a78b4e1a4a2a5c32905c60b946e3854b2533062c34f52979b8e44dc94ac2e3063249a24e1c9c3068a2a92949caa924fb0d144e34693a4fa1a4c948c9ad068a2a3a349d27d0d264a02947c9db251b0d1455e528b93f20d1456d528595d60d145045281952e0d144da4693a42e49b40bc9233250a1a4c5948b2f10420f5426d8f85238e2cac593867b25011a4e93e921724da05bc942817702f237b4944869313760d1454e469389b6110c92087830f0a1e1c3c0876f0f4a1f8c3c88c9b09ee4464252813108ba143c3498ce10cf604ec45d528995460d144e05225a46600c491280b923914a1e55d834513b14a1693e92828407043c10182e8a50726cc1a28a94a50347ec2eb818b072e0ba4331852f1b3549fe565834513d149f690b83291bda49ee252869aa4f31e0c3b790bca4ef0ccc79d5275890e2cea939c429153d49c62148b2aa4df13646ec526da47247646e3801b005e0ed42a9526b9dc61622934cf5d015e40b27aec3411eba0cf2933c2b90c71499691c8552a4c7178460d51f38eda47cc22e5261a3f240b405984fea4bf178c33986a4a4bb0d9419e525b88360f9289bc341067a0aac89b525984a216ca92bc4d70a1949561ea8d8f0f061e1478b87a521e5494e2958552a30b175c8c2525186ca4932927c5d70aad0fe6198816c84e30fe413885b6a49b0cc41c2524b87ea1d8c3b852498cda37f2923c4d7207537f66fe90bc9b9f373c3465245a472371c2aa869d032148de5c2923717fa363c60e524386be0e12920c4431b1d44de89b8267247f006c01783b48c23184427c4f958a563e527fec4431ff94876298852f243948f6249923b892e22da7d4cfa90d15427e2f785b288bf427c22f52398a62476291bcbfd08862ed282dc56320b5453691b911b229a2cb25d4cba91caa2e7285fd2372236487c46c90bf173d48de591923716ad4896912921ca46f122459952358792161a919c081004e4762542c6670cda19a45425231a2b60d7c0bb922182620c2290bc4d324420ebc1d8811305d207d490b522189a64882917c67906ca1ae46f18423241e13e2916c113245707f417452298a5217842d95227883613fa910c11308ea0654174844d089e4882912c0b904cd488e0b78dc6a443080c6cd80ad012a065a19fc08101060cfa90fc499091a22ca90ec031243705e48ec5209a28e05e49045219916e12445995209a28e48240bb8130a42f06540cb81911fee05e40568030832b020403f8194a42b1a34909c66d0cd628aa881d103032548461b28384a41f06cc8fc520d855a1ada905c66b0cda29aa904c36f0d02476c188520789f2108c35b46b986ca1ae2902c39507c93f8e1ea8f849f1313647a08d769a7b10a45b64c9b8a5217bc7c48fe29213351c69e83f11935231e46384291211480e26e8acaa4033e9c72651ff8b1216148fec421079147ee2eb869ea3f306e419e43238cfa0cec19e8dd502ee05e419151f78b461a528fac5a320351a662d18698a3e703ec0c851f186de0cea867c67f219d47be3c1877b1bb10fa61ca83e8a3db1dec3c151eb96da165c5ae51e98cce19b454451e79b063d828f2c5df0c9545ce26d917286470c4418583230261478e1a88e48a3c308ac2c351df94f22b8c1a88c1097c3138426d8be0a3bb136c0e491d2a3b7375419d51d986820cf48ebc2ab04cd47562708bd8a3a7393c34651d19b261a22820c4cb089611bc7a983952081473e2428470a39b136c3c187df096e46468aa8df89c2717bc8c88e131fc5472e33e8662a26f44dc13351c986ea0cea7e0cfc12069471e8c88e132369471681a9017a02e1e828e1c4d103020d028e0c41d07cd46fe2d08582a37b0ea458b51378a6244da8ddc41107cd46e60b791b784a20d028dac5ef0cde1a928d9c3a91ea1463e10e918ea363148c81787c70f361ea42a1826f1e2546be133833aa35b11fc64051018d3a43ec79f841d220146ae1288f128eab1d243aa5187a30e1e828d4c4dd0d493ab60be83731d5a1302723c5210cd2391a8d3c7c7231546962498954a3471a0c18751a185b6030a8cfc59f0d294676156833aa3371dd437d81489d3b0b6c74e43218cfa16a41908694a33319e435a51818cd246028cbc04d012d41162428ddc87430e8482251958b0e088432751938d2a167c5ad51918a5217bc2d8518f8d060c2a8c6c51f0cc5462e2c99036a313036c04951878ee6118a8c2c52b0b3615428c1c68d0f8e1e6c3b6845908b546062c9868aa2ff0dbc34086b8a2a3167c8a8517d8752372a8bdc39b08320f928bccae51aee2b628bbc66b0cda29ca8bac0bf06e921b60e2886c887b143c21e8688a2e713745e651718b2e2dba8b7c6671e2d3d063c08f40a2db124c5a74f1f8a463c7c2db4f0f82de3c3a8b5c67306a21a9a8b4c58f2069459e2128636a2cb1dcc3d051638cfe16328a5c6691e3e409a78cc66709263c648a5512da25a1f7a8b0c30d22bf06bc07981809bc335dc6f08f76a2bb165c31c515b86be0cf28acc41d0c4d455e3e3868ea2ab0d340b7833ca2a70db418651518cf6160a8a7c5e30bde2d9a60bc5e30bde305a5c9c4db09ba2e4a88cc495223145362468b1ea297110c8144ddf888640a43338ddea293) (ReplayFast.packedGroup 6 0xf941da83ab1522278c15c89ae875731446958d2f1a6200ec1d5480f9c82064a0a9c27302f6371c174810702a6203c472cb33091622da407c27302f648e419e8b090682371c174810724ba231c3588663087e135c8a380fb02a62a5c22e876b0eee0d1443f898d13d6048433b848282a709cc0bd8dc705d2041c0a98b09101e125424388e4961305ec1a084cd0d3e4984463c4cd2206130a407d21704e605ec4078dc705d203ec19e81532472231c56a858f226e28e426b86b10cc610fc22e87730eda1f3c3c8868f0a1a34f45c64ad582f6485c93648c782f649746e382e9020e03ec26686790cc61a7c21f8a3908ba135c3b687910a1a143c50081c9118d280657f842915612676252869682a72804139817b2472485c6e382e901f6041c407815315aa44644ce4ad582a60ddc139817b1b8e0ba407d833d069a280490b929714420d140a9499d82f6451c4ce8345132a27d444481211eee07248cd499d899a19e4331869f087e28e422e84d70eda0d143c8850d0a1e072443b8429110d054e139817b1b8e0ba40838a01133a49740a98a19892a121c44e499d82f6371c17480fb067a0d041a6921715aa4a5c13bca191611054e139817b1b8e0ba408380fb099a451c92e815310e626044ce8677024211047bb869f0ed628e43bb84d70905054e139817b242e203c19e8dc705c60ba40a981070406280494f8276947313340bd9101098509de0bd925d228e28e455a88ab160a2b5c2538429024232f466e82771c82323a6c3c3451443288c7ba89f494333dd456b4a0184e605ec91c921709260cf46e3834d05d203ec0838f39101e28041a28a191b0e28847ba89f29b0f361c4ea888b1e6f10a479b4a198926451c50c8553074e45043b987cf158a1a3433589889433124c2c7868f0f8e1db47bb89b09403485c139817b1b8e203c17480fb067a0d045008ad51431361e33385e3160f361c3464ad5899a05ec1b1869f146f40b405990f909fe43f250cc17b1b8e0ba407d880f14020cf41a68a19160e3dd456a4a19867a0d3493684930b1e1a3c89987cd156e1b2421486370b3a4382500c4931e7205ec8a3925d242a1f1c3b68f7708ba2a9c56a843f0852495c7a149d195a60d144f849c38cd63c6a47ec0bf086d09ce13988a9a3f6485c407818b2455152e92087830f92152c562825123e226323b0c36506761d84133480f8bae44da1cbc5df09ae4662139ce0304e6485c947827325160e5c13981fd05c60ba418a832b01f6203c1a2898d201621fa407ca2f201622823d6cdff11f909ce70182728ec3030415692b08a97110c92a4273872e485c139854b1f5a1d843d681fd05c60ba418a832b01f6264480588848f5b0d140fe82e305d20c5419580fb146a402c453454b94320d1457f4273872e485c2a58273250e1d869498493085207f417182e9062a0cac07d8f390a221d841a281c910f91d86516889f1b321f1c3b68f77159509ce2a58397242e09cc4e182032466485c1ea842903fa0b8c18a832b0ec20d144c38879093207248598d988ec3203c514889b243a12646cc914b0f8e2b043b0859d201e1eb2139c54b072e09cc45481fd05c60ba418a832b01f6261480588769153124c22183d503fa0ba407d845d0ee21dac3b987630efe1f3c3d692410d1e0e9c0b7858f24c909ce1cb8493088609cc0fe82e305d20c5419580fb08ba0d143b98a2711320fde3e78d9884e70e5c24984430a960f5421481fd05d203ec22e87710ee61d8c3d287cf07ee1a3413990f28a97280490b89e30a9627441a28ab28a970e5c24988a90a96221c0fe82e305d20c5407d900b1325152e083910705d2152c4c948a9872e22a40fe82e305d20c5407d8dff068a19b451b48a9872e124c1a288a9020e441c1748a370a97371c336816f1e2e1e0c9204397872e485c7c492b324ba0d942a5816f0676308460e8bfd170a48dc12883d50f0a1e946cb90270bbe4ab460c52b39f124a7c2cd4f899c063e22958c4f90d753e267c4929f1f793e267c48e03253e3f4a7c4ce031f114ab633f86b68a97152c1948ef69f13485c7c492ad253e2792956cf89242e4a7c7db4f899f124ab49588f6b11114ac66f68874a55b3e2494f83451ed622aa7c4d2ad092a4a7c95789d307aa10a47c489f4a55f0d1455052ada53e3f5a838d00320e2120a955c66d01f637fa954c0fb254f0c541724f419e8212ca952c3271edd4a7e1968f2ea53707f42a943979c060e5a922c34513bd46d68aa8ffc9e1f0f4c787512389b6199c2498f170f061f7c8c88ffc9f2b0d3419e4a0b941a169e1a28aee872f0e5c940459b94160d145764397a42e3d5c1cb858f0b4e166c9518b7122463e543e3902f16dd166e94183970b4e166c944511b9b8e0b8a7cac4430eda1e0422d845d1ffa0e9c07d816f2489377e4e98693868a2ad22cdd29109b6163c1ea86931bbe471c2cd8b68872f485c1cb8f5693cf279c1a28ac89eaf2a4478cc345135d0e5e90b85a724da05bc94d85d7072e448c95184431e321dac3bf8ffd25113c66101923308b60e9c2a7883924390e5e94192170b4e49b494d816f2512175c26d8ffd0f061e1c3e487e3236a0e5c78c8b1b162a124c5628f9514793c6626d83d51e3214ac7ab911b09ee128c6b74f199e322da294dd26d02de4a6c94f92a395be4a861a289fea53f4a2489184db1ffa)) (q (ReplayFast.packedGroup 6 0x27e421f8a391baa133446384f3101e39b434f8f9b0bba0b6c882824b0b1e453459186a908be2d5a51cc9f9087e094c0bd91471b8e0b8c174810701f64764010801b0682375419e8373099a2b5434f8a3909ae13cc4078e6d1f36441416d824b0b1e453456c8aab08ba1dcc3e7868f14ae323c5434ad995b211743b587730eda1ddc3e787910d1e143c56d88c9191e242a56dc1c91bb22b5a56cca91140e2b640e487930a1d2b663e4877b1b3237645cf4ad5899a054c559c5dd0d3d2aae5148a3b868a261a442c345110928de44d8a07868a21e24fcc17b067a3fd43588f4293ef048421349f387522c62354c3a91621109e8f684b487eb3ca41fa42739cca1e62129cb09084e094c0a98bf513e60ca41398bd9245e05bc60a8f5f0d5127ce1298153084e27be503834515cd1ede80c87b6884f109c12989ef065209cc5ee816f02f62fe49178385183e0d3435449ef884e094c94249dba3b60c2a445c34513f1109e213888a933b2ffc5c39103176d1aa6338844509c23e8c35444b9a37212e2450c02b2435222e7b88ded1612094c445834510ff27e44e4887f13b5222e4458abc90ff27ac43f848b2205222e566888309162282443c41f0b0d220e56d9103155522066f6899c90e30cb434b4815982e498c611478f91420d1443f477d9f1a04cc01591d88ce70ccc8fa459f890e45f2129c253084f054c194827305ca062c34f92770bb90c8e0bd84cd0d3e0d0419e8363146d094e0a98b0904a646ac88d8ded0646109c1a28a15139628444f78880884f2bcc57c8acf15ea2ab445183d522e611143be91c715aa19f418c9192864737b41298b092236054c40a8f7f15e62ab47f18adc84a7094c88d8673064637b444584db0f1e109c1a2887b110a221c22283d52052471c3c388830fc619ec2cf91090d2a0c64438442789b607241a289ef13e211143be848f1bb2143c213899093df072426d83d5238e27dc8848a3513e626244f7867d0632467a51ac48f1fe635da4fbc7dd0fc61e043ca8d770a1e27cc82289ee8f1f37b43c7834510ed1e3e26d81c9068a2714222877d091e37642878985084f109c3c7488ba53a27dc1a2888a93ef07244fb84d9091e143c1a28791143a1e0480a49f7868a27da50cc1c9092a143a4f4c46321ca21f607d881783ce0ba2191c6731bda446c5848fbb102e21f444c867d06460c641b682e305ca040c098899f861e089c34a4899868a262a43ed1090fc60d1493f87951be621f240bc4dd24fd19ce40b8ded04a62c2488d899f09b619cc57f8ad3114e11143be8dd9064228d23bec67109b61de43be87810fc639548aa86a88ce7205c88d8b09133e136c6f682530a4622641ea91c7140219cc512867d06460c641b682e50206044c0988d91158119ce26d91c71bda2c24176867313d2134c089819102de12dc3c287870f4a1f8c2db8f870d51280650c910293d334f4560816f0cf6078a44ccded11322acc4f48321144d27a6553844509b60bb46ec8f390efa05bc3f18f610679267e6f68ab715b22c0c456899f07aa111426c811322f20b943c183190ef6376451d48179612094c88d8aa915c20c845168ae5240637b444f8acb091e3dc455d84410752376c6ec4253a2362c2412988159bda2c2488d8a01102e136c1a28815139e27c444284291d5627a240ac4db0bc63e141ea8877138a072424786711029205e1a2881694033eec1a289d5143a27dc7a0888a933f2adc5728b03115a2b24137c4952205094e6f68f7f2406094c4cf8ded0c5a2b4c4538a0104de3aae247850d02de1e3c8f3833c933f37b47c283d5154e09bc1968eaa84a7094c4cf4f7f956e2b645728b03115a3d06214844507aa13642478f409d57488c17143ab83ce0eaa5e9c79b1f6927a63388e550f0e1f8c8848e490d4a0d342f183231321205e755887d13d227fc0e4848f0ce2178c40acf7f0a1d109e8f3832287af136c26e8bd284df19c42228e550f061e1c3bd87e31c921a941a685e3064628d46ec88a684a7480c40a8acb15be227c40b8671091e148c2f186a50fba1f8c3cd87a90f2a48ac2d8850f0a1a09bc12981bd038e109c7da86e10eb60f5a755c4db1d5548e626d84dd11b9480e26d9202a26344c4915c5230b652c2688d8b089feb3fd48ec5227899a05ec7a184c523f2489a7b8c1131ee148761a289dc933b19e4196899c9a7b34f455d521789b239548f6d1ed090547be20d84f8a3572b741a289faa3372b3c1a289eca333163c8594fcfa4f23f3a8a5c5a9210d4006269817b2001452619b8ef6a26f11048e25133868a284288dc15321e70cb48798ef6a2070f541d490bd22921dc40b787a523560d0287cc4d3022611dc17480551c620eda879c32d0b520b8c17285dd2532371a859c32d1ded403e43c89d703923e2626c850e9a7b28a444d8ab9088a34f20f1d1d9068200ac0f14f39944e2a9c69ec4d923de3952698c77f0f3134be77183d083c700bc22a81e29a570ea485e91650a8d1e861d490e50f421dcc22d844124fd323e1d491c495ab2b3c9378a3087570cb417142738652446a0a9c2731612054c1d5921704e605ec4ed925d25190eae1d5827302f6371c174810702a6485c4c6cb1f091e22c21d5c273161209cc0bd8dc705d2041c171925d253e485c26684a723f60d048ec802f0406054c25788c715aa13cc40782470486) (ReplayFast.packedGroup 6 0x71e7b5928710fe136c2cb8667068a222c408880d11361f143e787c91b061e548e68df909c6143c28683d506aa0d5c0e34323837a0fdc2a583231f5a05ec6e382e9020e0b8c1a082510cce166c8fc83151eb9166e266817b09862b941e98f1e87ef152c3ce859b037a228c2fb92a507ee302c8f4890d08b31aac6ff43f78bee124c29183f708b229ec33688191b290fde2fb92a50926165c4638443064a0b9407d845d1e761dcc54683f71221231e95288f714f636646e087c71706079c3cd90e49147166c2a583228f3b166c0de854b178a4a942fb88db14ce1264336879d103b117c40cc1e71b811e762cb8bc90edf0c9479d459b8a964a2225bc37505660abc2c341df82f6288a0dec15304a606f45dd8c130a9630bc25b8af70b36300426d8c2b254a17dc4818a810ede1dac80380fb05d2371c0b78ffd14721e1c1a687e30676497c0ef8c2d04ce0b2c1c3459b837a094c0a984b714022bda25bc345142509be1988f3a837b12dc12981bd183a09bc5008dc103ce371c0b78b85246e34c4872426f84a6166c0dec1bd04de17de95288a114a509be25b81bd14024a942a5825304de17dc6048a8712161dbc3b588188edf136c6c1877f236a37ba2fbc2530a9612dc0de8a0104de4a942fb8dc103ce371c0b78ffd0f061e743b790e51192206680386ab81f609da2fbc2530a9612dc0de8a0104de29e413b92a511ea03ec4638bd50ed6137422090128beb0ea48c390e484df30e460892a5122609bc5c84277864a0b920dec4b704a6152c4519107037a286c4448277140609bc4e9427784a605ec266833d03220d3407d8a20837b094c13b8fbf1fa20d148838253103a206457188ab09b6125413785f5067a0cec0b782511ffa1e143c087a50f2206f491545f584a62b8c88388ab04de125426d8819103a0d34511816f1ffa1e1c3c087e30f221aac0dec50f0a1a178c2fb85f5037a071e0e38e769447371c4cac31505c509de129817b099a0cf40c8834d01f60d1413b48a3896e152c12988a314e2288c50189a9132a136c1a8910914721f740b7876d1b8e0ba407d8107200e2222538c253255d28e626d8ffd1c9637ba451c17b067a371c1a682e901f6361c13b44b79146094c5da854b179622849528a39175612dc5328a539f020c4c6ea9230896f2f0c538816f096e0d3419d825116f60f547a544b782de136c6f787dd0f02294c25b4a7189b62f0c19e8341069a09446f787dd0f523c4c529c3d516f528e64518a0182f627ae6e38dc09147094c7dc476189ae10fc7a1454b82a6078c51c854b175e054c451925d06ca4a940bd8177067623e45fa876103be0b8c174831301f6402c53e48a382a627ba2a5ca3903c6054c2a5925d02f605dc451849306ca0cec3b081df05c60ba418980fb13d61dcc3e7868d0cd619b453649eb88ba3ddc2218bcc9147054c0f1854b24ba05ec5d2817702de0d9451c833b0ec24a940ef88d105c612641898a5f0cda3c6c5cb454b9472078c0a98a3b1146054c2a58493131e2b143e3876d0f0227ac4fd8a0113d927ae0bd8dc713d627b2451ca3902a6078c51d834502a6152c2498a310cda294c56e8f170f06228c6e3816f1caa2b3a451c2e901f6041c6ff88a294a7124c0bd8dc7159e0ba407d91389477487455f454b86de1a042a54a3983c6094c0a98bbb02a6094c6098a3924ba0d94952816f02f605dc19d890318021d8424a844303be0b8c1898a8115b22f8a51cc15304a6281e509834515ed28067bb8e5501f605bc6e382e893d70ba44e4c0fb1eed2266305903b0c963b2c3244459888622640f38458913f1e7c851489989260ba407d8fa50d1d116622c868e9117366443e4729851a1ca2441c2931c1521fe1a28a2890fb3dac44d454b862a276a0f1c1e324ba05dc0bd836506761d840ef8dc088bf1a2422ccd932019078e22f81e304a611642cd887d10fe041c44582e91b8e05bc2a58489068a27aa2a5c3451412152c4e4487f868a21fc504487d95d62b3486288828ef71f1c354c79b0eda403443e845c88b34a3c0f1c45f04a61aa40f19107020e0ba40f38dc702de11643bd8493140e22644e18a712206294a3bdc77b113e121c56d489f913e2df48818bec913f13647e783a9068a274a3bdcc0917aa2e0424387a088b31dec249921515aa1f1c336879b0eda28e422c845b07522aa44e18aa68ef72b8c56b8b01156a431488141e3a412227c3bd849303c605bc5038899138629c4449826f14a51dee7d58443140212540e48a3b09b2143c3c983450ef637644ca4a3b96fa09bc5f64a019192242c47484872205227e500849303c605bc56a889f13862a9c8818ad2913f124c565889f155211046cc83a921311aa622f8f6b04a6482451d86a915c12b9624c911495c30d144f24a3b958e2ae455d889b1452111426c8d991bb21ddc3e24a07892619b451c80fb05d2079c8c183a924fa270c4e2c3451389078e0f18dc70cca0ba407d8a388d53281c3548a3a94032b8c5808a0115692b6e1a289f495b319dc090921695ab28b44e18a2a93ef19dc4fb4aab868a265251cc4930d1a1f1c3b68f7708ba110c93f48c79eee401c5ea480f8f361e045d485971b2a403432b8ba71ca62e6a354c4991b321f3c3ca8345201e2762279cab9068a275a22fc25302a605ec19e8dc70682451c8ec837305c60ba400d802101f6)))) (q (q (q (ReplayFast.packedGroup 6 0x1aea213c44509c212d43c387e3084e44243c78986884f11142138a288f434a1c42587a1138d212e1a28aa9065a0b9417180fb03ce17d23d0c3ab0f41206e409817b1036279c8818b1c909319f418c869505c6089c187481b97062f5c5d683a90882116c3b8879f07564392409c15309a21a7c6e392948ef305dc8fc4677888219dc09089f7090605bc8f9877890231db4669480f86520e123ffc32d198d1f265cd8a6111aa138422289f68f5b0d144d8479d816614023bec37302ee0cf235dca3d13ee22ba349c3a9161d19060a9923309a21a4c92e8365070e05dc19d82a104ce008434f85dd0c820b74356c4ef0d75184e0a9923309a20b941748dc7046a05dc32786ad0c251a4e3be90f30d26279450d910313a51a4e8798fd10efa43cc7db91030d251e3e1a28a29157237b4213c677084e048444d477d837a43cc7de476186e20cec15686ba8a97110c2228b9e88931fcc1abc3451009094e8839208838f0dc4906833a837b054c26884eb21fa440434f4153838e054c5a78357103a0d5c2fb854b089213dc0a981c7037a20041ab8253254a1eb4253877d0f1e45cc670879d1bde1f7c3e487611b32448c468479d869a0bbc19d8dd51a3d1e3e3368be5177a300c48284d9088a1ffc6c0444982f627ac1abc3570891116608992a6889311240de81c702a61e3c3ce91ab068a27748918a1486af0d5c0de81c702a6044c1748dc702de1162400d16d091a2e5a3d6ca5f14ea448c541479d957e2be48918adc8f1f11240de81c702a6466c3c7848d13ba0c8c50a478f838e054c8cd8345091a2afc1918af88ec329d46cc88ee889348cc224854b09a606f40e3825302a6044c17282e91b8e05bc3b087f7109a1e723b0c11305ca0ba426988530f3911668d587f7233511262a5844b13f106f60e3825302a606f408982e514260d141928af683c714d486641c7838e11240f18a0902260b941a2832515d5078e224811305ca0c9440781e30892044c172866705d2371c0bb84d30d4222843b087c70d1a121422c84708ec3078c224811305ca0ba40f38dc702ee134c35088a10f363ed41d3847508b311343f64449901e078c33381c708922ec43b092a511f6280422c8bf88ec3071c9428449901e071c224878f254a1d823c7cf6b101e071c2248b23092e1e3a3b0d23b172a12444674449901e078c33381c70ec24a94224832505c60b940f380fb08be165c79d87ad1765112640781e30892199c0e383251b82079c22f85971e762fea3b0c1c72501169e27088008893199c0bd84cd067a0d041a682510891078e0f1880f0b4e134c24281c7022611dc1d38b59207a3dac08982e903ce0b9426981c72466094c904920b0ec208f47e288128b4f078c40781c70a962edc24b8f6b1201078e0e3923304a6169c42e8c1f03c6134c40845a78b4e206c40ec11304ed206e2d3880f0a46071c08982e903ce1e642c785930b2e282c08982e905ca134c91982530f3a204e42d885e8b4f169c25781c70a9626722d3c1c72466094c2d384d306ae2144408c11305ca1e7417445a7838e152c5ff8a0d02f6371c6e085a6901f071c12981bd02260ba417284d310c248cc3ce480d888620063e387c50f02360c8c884b48fff1f1c3e287cf0eda1ddc3ca90708ff7199c89d4799913e150a358ce4922de1f7a224c68d0f8e1f143d48d831e2637e41e984d709850fde246849313ad0d5e0bd833d0896434491386b11fe9071e3cc81bd07ee071c333849306ae448c19185f7254a11244798a771b321f1c3b68dc1064a079c17280fb1e7611746038657227d1e6608982e5064a1e623f6c1ef03f60c5491247999ed6044c17282e91b8e05bc3cc87fb09a648cc12983150fd91fde24689c28fdb1ffc0fd81ef0fda270c3fb87608fff07ec0f787ed1002270c3ff87608fdb1214246849908e21fb46bd48018cda1a341a287c70f02395440987608ff73dac3cc811305d2371c0bd82e50ff60c5408982e91b8e05ec17284d32466094c0f781fb047a2004336880d10ae1d82406c1130d1a1f1c3cd82e91b8e05ec0bb81e709a62284919845f1f6a164c2cb83a708ea11346bd922510b2419c42a480190021e723fdc48d093223723ccc11305ca0c943cc479d86561d823ccc11305d20b94269923304a60cac3cc87fb0ec11e6608982e506560ba412984d324661d841a2881a8ec307ec0f78d7b0d5712ac23844e383de07ec018444989260c8c8918667103a165c1928f3b16910d5e249832322464a0a191c66702f60cf46e3834d05d203ec34687c70f8a1db46c1845d0ec237e20e3c3f7037a0c8c0e392a50bee138c5d388491096235453084db093236643e387c50f9e1f243c08d830f2a47346fc90790a1e14341a6835506ae100c069833d0dc21ba40b7875b0e8212d422483d908520fb481e85fa89c7071c19181bd07ee138c3cc84990d551e662fb92a5119a224426d8dc1064a079c80687991e76360c92f88d68d57199c40e44e38bee4a9433385971b820c940f38dc702de3cec53188d71b32203c3e341c79f5a0c8c0de83f7038e441c2718499146d138e33384e308be166e0f3899489c7441c333859309c60d144ec91dd10f1138e88388a115821a0c18a821d13b60c3c1b68130838f071c24c887d068a3dac43c41c7a50e136c27181c723620d141ea8aa489c7266c4c3912f2211) (ReplayFast.packedGroup 6 0x10047064a7d8a461e7c3d28a7d0a852e462f18b87938e0e1c15a920085a70b4c1c34a79891229e46fa4b838ac615746a04b09851e43b212dc26304b6054a583c0571ce92c0e873841d0b860b141334aff87da0eb257ac0df00be06e47504aed81060aa40614ae7880a0e441df4ae583563a9221bc0df0a2610da570c5c322212b7e302864a95b718142e44ad99a260bbc69b4ad58f2a135c2874a77869a29da566c53314e12b2e0639090888f197c0bd8f1d1e85039e0738447090508261048566956f332c67c8c56956310340ea89a6955f134c7984aa98b860f92553c49323a52a36198816a95130334065837e8d7b00e435e8eec8d831b040364a8788822a0e7d2868895031e6c3d48f7914fb48ac0f38251050529ee331846505d129e67a787c694ef018c03083118d060c42538c5d51e551e36337878c94cf0a4c7c7478f899a1e3a0f9c5db03e5298e2658f5a94a719f46bf4a4580b2389a51cc19f1df5269e2b189a720a928de38e86d500d600141064753827e1d4c6dc87b30022000c77a4a2d90a2054a511c0531dbd28860298dc9022d287633584910d11285633c8d7c876b014c1da4a0d83ce151a505c5d7225128260e2850e8fb31f648174a05817a02fc3134a038bae16940fe82e90226155a500c30d04460c424ffc12b061d27f632f80f881af035c04a454f8a5e0ebc2a749f98dfe1b42045c3f1011527de2448b3e93eb15f433149eb8d0616220f9c53103e61542445cbe111162ff242cc03102f20cf233ac67510b127a654884891525279e1ea8e1293b30ebc22684748aaf155c297855093ab02040418340933b02144ce44fd89fa43248fc45578aae080c1da49cf9b6a161a4e6c2a1054e172247ec0af11f9271e1a68d88938b06bc09849c3835e03cc097499d872a00c24c6c98d195a310409f8ca8931b263462381451971263609d813d1895262e1878eaf06151e76057879c930f0acc315498588fe3fb2486ca3f148a124c527490ba43e486247ac30f11e703d433148ef8aa214bc29882e911bf040c01843f787ee26d246ec04f1c81231e05880b30c5510de20a8436914748f44588499164522863338b068d9b199c366489f80b6425a445c4dd17a921de5c988769017206c4054889820e0baa43fcaa110fb2a442498a9690f734dc693837b19ed21de5ca84e1174521c691c88ed09c2237a430d1191319217e47b84d911d51b8e02e86e290bb1a14331485b95c6136c57640f181e2198a42cc66917d5215e896907890ab0d44702485386c23b32428c4d10d3d21364268a909017202c563481b9036122440d84971139213644b848b1525212e22883e486f30de46c448498922235a40dcab90922226a409cb2d1182122c59e480b95ae122c45547f98ff2125c45e47ff8ffe122424b887a8fff275c24888788ff32e6c24888d48feb0d143f947ed8cf221c23f1cf2306751f264f289f5091622223d0ca93144a048444b478f82f613123c2c0b1015e0dd23b0c3930799184e21884331f65166e1268047049106f60de811305ca0c940de811305ca1e3c3098153022617dc08982e505d208f40f781fb02a6371c0bb88a124661344224859a8c270c540a984d10d3e044c1748dc702f605dc17288a1065a088c11e87ed089a11d471883930d0a161c306863f0a0214622fbd0e30cbe43e22cdc4e31af611d47188613086210cc2898761018513ce27085f686470d7c73541bd837a1dbc3c741df824233220dec1df037a13cc7d6859b143a273c33383a9064637f44ff459b868a2c0c558866707520c8c6fe8ade89e706f43c781df1eae054c268869f0f4213cc3e49107068a166c88189d50f0a21da2cdca05138e199c34687c70f36166c87247c9868a1f2488189ac8f93271c3f1898a8f43054c268869f114248cc27987c9152a440c55b880b0cce3c5c3d587df062a326c1718aaf0f42138a3e4c7c9145a2aa43f1c66d07521a343e3879b0eda27a23d0c5350d0608742d0926a89e705ec6e384f305c506f63c781bd03bd094e1b78e00837b06f40a9923304a61f8c78c87a125420d144e78991075249223d0c77d0f42110c8818345130a1fd456287c70d52164c1b889cc8f431df41a289c70ff20ea481e89fd06e340ec70085a10f420dc478a47a1a076182c3d08e008fc72a4454e81bd152a1f268818a8e8f4313bc327837123411e3e22d81528f0f138c1714785a5523d92320c44308822b2a2fbc4451bad152e1d3903c89db0ea458d445b89a22aca213c4eb1e85077e0a984d10c82109c0ef84ed0a9617dc5f68b8d1872302422083a909c2116c3b5877f096a05bc8ad8a87254a19dc48545f78f0a054c26892a50bee1e1c88183a917aa110422d87710f3e2064872478797022df44648a5709c219da3c2cc1122062e422a5c641084e28040ef44ed8c82109c0ef8b9f17962f0c5bd89eb02de05ec5d5854b09c20f546c787850f4a3c4c1288f8114ca27dc95288d883bf3ee40ef8fbd1bbe440c7e941df82f613b40ef8f5c89db054c26880bf09da3cfc87e44f3862a49a2213c15309a21a7c2ee9277084e204c0bd817702de22846f681310766212495184f3237a42f43b5877f13a2111425a84e1121a2a2435dc1210ffd13ce3e48bc4884f204c0bd817702de22846f681311092206c3d0842709e6440c4e28aa6884f138422284272206)) (q (ReplayFast.packedGroup 6 0x3e827fac47f1fe9425e0d08c689cdf10047374e4b83721acc2e18e4b0a0115ae639822318d5049e02f87190e3a38946dc8127024a0bbc7cc8c7318ea020411d81b11f3631ac0618c6f054a15ac63850959e7231aa322c5590ac218a43228c82a123017c06e80c29a37439c68d90718c86038a827c07b052e38e2665c31f199641160ad8c72863f056418f4e91851e0a546388e9118dd40a620b86b30a2613fa18fd029063e31f2814c3ff07fa408e7788c78999705b417d8c6d187a04e4176809d07f605b417f82f718ea0c7c63e83ff18f201c469786cf0ab2332a18fc12b025a408c06f831ea04704b4030813905da3af461e816d05f60bfc636902318f23b8c6ce4ccb9c3e332a811c09d014e0fec202840d18f6321404280c3055a31bc0ed820b1c2e01c280ccc7305f631b27cbce311f2d404e0318e6700d631ac01981dd007600c47188c76a02331cc17d8c64a01f06640ce819b18ca319c0ac80f30261396e63f81591cb5402e1808c6c8ecb3b346414049851e0ffc02e80d50166108c20e8c8118f601f463481a10a121e5c71c87651c6e0ffc2158ae71f5e11fc23c8049201331940ac8c7ea00f0f042b08c829ffb00e47834ff5826e31927f9cdb323592bd62058af519013fb61228c709fc7033c0364fd3852231d27e8cc711f9f09046394fbf81aa18d42174fbb84d60afa7c8c2fb18e51d562ad853f1f221d542cc4fb79a5e31e22fcc2f518e509e635080b3055609e486d82df0b5a186c31685f919093ed603d90949f5b084438b8e1f0002429279fcf8f1e7d3eae2b1840d1c6e1c6c1e08fa9802641527d2cc7f1f4705846394f8f81aa0a746564f81980e31da7bfc05f01be27546d94af5880a0ffc63d8c7d010a2bd27b0c6310aba3d2c7adc07b00f231bc7a7c33918cd3d2e147805b12921b9c70581d303b61e241348c6f0bf60ce42d691d89d2715747948e929e83106403286310aba0a3c7cd8c6f0d8e1c843a085fb0b5a45ea79fcc3d1e7308ec6394f3198fa15641478f290dbe0ffc795cdb518f13ca6000800b1dc13c8e03e83fd0dbd3c7e1fe8ef19b6a31ea533cef114ce3bc4149863301aa42b2778c55b052618cc06a83ff0e5e1cac3998e370eb21da47c883c31de217fc217838b072213742d68c7b24b6320278dcc71052603546568c6d1e363c761118c729e3731c4149863301aa31ac01c806d0dae1cc415f834505813bee1188c729deb103481f8c849ddb31a40cd8f8d18cd3b7682a8c789d9b091c6394ebd82ae31ca75dc9d50c5e18c463e8c71054a1ed2757c563071a10341e2456b83ae3e822b4c56b0ad13aae04681969d4b1a041b786b70c0a276a739c49709322eba65bc5d905a237f2624c623049d2aee67b8c49028632da55cc57f1fc12a9655d8aa51a622ae2658ce7319620fc463e4e7387e60fb463d442d819e39cc2164ea187fe142c2174e97881e1e5a216c3ed08593a4e14e86de82e7068c6dc87030e1a049476e81728bfb0a642fe4bb78c062eda73bc34103620cea2e0c5c1068137c62218df1096527362e889cd0c12192a73ac345068e245a735c4e305cd06560898194863f05b418f81649cd30874126419589a60652732c4290a21397e220848908b939560fe91848fff1ffc1a2881a9ca70b443254285810a020c827407f85a201fc04182848a7f31ac29f8c769c9713fc26484c4816f02dc05a8085010640423dfc7bf1c673a5c8864d918cfe14cc6c84e2b83ee2222713d1d12069384e2ed869e9c1b020c0428ebc8127097c861828701b2024a6fec1f7050537e627485189be70ea481a420f83aa083a6efc165048e059a6edc497117e165c45c4dd9964a165c5954901859208641264871892e238242fc87110be24026ebc5290bc216547d44dd186160c3c0da88f50261364e7a891209b2318542c14d878bb60804840455183f2176c2a84d7f8cfe18542c2403d86f60a4401e4c17982e399a6bec4db20f1359e33584d91ba1035e26484d10301010e02180d69a8301347204d3d89264922139c4430a460ea42a083d504e534de029846e9a6311148044d1b8c8a439a68cc4d308e933e63018efc99a72ea44894be997d2241c2458bc099970a6c1084cc78b86099a656c40d21fd32a620983ce98a316948784c45988a34642ad8d1a988b15842ae8d669887189c75d8628934f10344d34c418566189a616cc45028e04fc66441418282051c09f8cc28283310c0a08c50983f00d472f4c1d806a38fa60bce690579302e336866b1481302605780bf0871301e208920497ff00645ff4b7d8ac22502392c1d704d61c9252bcb7d0242295a5ffc02d076d2ff60ce8e9302452fe609d8c7295df0a3416049c581e627124bbc135026602bc00c807492833c341e088ad801a2276009894890d722740e481c510d5227644e81c3128121be4378aef115a070c4a5486f90de25dc0e0890090df07240e2886e97db103c201850c97c314ac89a4601881e18025eec4c909d613025ebc853067638ac1c1442d87fa10b2358c48d0d612f56018810105c92f2e18b836907090e8e33084c1098a0e8c92d4bc588360f8a3e4c7ff0f912eb62f48bac8f7717a488587bb22b92ede2998584897f0f8425f4355835a0d545c94bb3864a3db25d6d10b17521e6c1a687b920452ea68958e3322152e9e18982e497470c4c1714b9381aa) (ReplayFast.packedGroup 6 0x90c638837b030e073a772d0d1002231b4177829b1cc2320c63480cb214e3b647724f9d847231aa772cc6b047231c2730ce61019631a2730cf9d002231b40cc8e6118f215844a0829b18ea3d048578e1900e139860088c6d1f3a06646da8c7b00fa398414c829f190a3d0463a8fe918ca47f40168ee518e53fa614d82ef0e2e15647f04f41836a3d02730cdb518f643146408f9d017e3fa473080dc9fd301f40088c6d03321b3c36986fd1fd231d40da81b118ca319c7cc90489f3b02748628c8108163e7463c50c5802231b40cc81b7037231946d68c749fe3029c0088c6d0ac2102c1088c81036e06e463282ef18e93e762038ef09b5b43bc6344cc7880e0ee463d401198d2004487246018d3a1942008c011033204fc14c80cb18ca321463981b5035e06dc1188223045231d46338c81190631ac638829100f200e43008cc718fa36b463c840b160d36b62bf8ca8998f015c2008dac8c03004409f8c65036e3204281850911fa31f2008d0cd0022084e0688c68802343cc0cc80bd18e608bc1188223187a320c6358057218a3fc436b8c810e62004463a82911fd631ec634837b21d2381c7608c6f04d232140f08cc6802343cc3768601033206d40d890af18ca3e6463c8213024a32140088f9ca15f06640da81b1037231947cc90af190143ce36790c521c93b061498ec0a18b433406680708c033c7463590cd1ce230f401c82ed019a01ac36786ed218a31cc11882fb0c02320a862c1b5036231a48628c64a1a717e463a4fed9fda320a7f8c1b7037218066328ff118d10a6614c829f98fe051c634429998d2408c14c8c8318e60a7c1f3c23118d90a7e05f813920460a64641813f18ca31cc34880cb0332015c0da8c75053e06bc633807901521ce43738789036e320435190f30c0216b46408c67033202fc25584a90a06434c27284b107ce31ea728ce51079212ac254839d099e11d2879c5590ac61d061e78c7885330a643a08c6c9e8343446324e938c5a10ea3a0c29d033231a40658e928533015c033819904260a643a08c6518ea06bc6338c6900f2032c3cb8c730e563d02811c40d0812408a864c47f0785084e8648c69042643b609f90e59ce230f2864ce71187a4324868c13f18d143268648c68a19b3fcc63850c99fe23a6677d8c82842739c40dc8c81081e06c46338079033202fc61e80cb04260a4c14c8e989fe33fcc7f850c59c46319a7f8d0c5190a30f40658c75033202f46388c1705da3fc436d4c17987a31d41bd829101963c746358039182e09a41358c6f03c236346bc826718f215642e18f0718f5431661e80cb18ea3fcc63886310f961cbc78e86d3215b399c6354ff3845231ca7a0c22918e20dec760c63105811d060cc80bf036a06c40dc8c6918ca319c64080cb027e01e4109c985042631e214cc0bf017a163c61e809b05320a7c1498c6f18ea31c40f081b5036206e46348c6518ce3e64640813f044231ac01c806b04ea1b3c17686ed043e42c41148c7902c615e472885530a7e22e2109c0791cc600ec06ece5118ed009e03289d501863e6c14582af054a31bc6368c7103b6084c10687210e823b042d78f4118f500860678b068023078463781dd18d6009c01080dd0afe00447f98c7881bb078463781dd18d600bc013802120a231e423f847d190231fc6d981b901ba40a4071506f8afe4142311c299190a0a34638801101b915ae053809b0516018c4ea83910ad615646bc821f0c4631bc0158c6b051a00e4638806d0d9e1d341df906f18ca11fc06e8db3190141be0da81368ad7026c78380390ad5403e148829f18e2321407084171d193c162b08f04839b10a40e64e9999063a261168c708eab31dc1c68754846708ac1198c7114ce320a738c22f18e5382e6388dbd848631ca109c9d50ac2157463c8e711909003e0d4805905de36f471c8e3d0e36003c1094dbd8012002c83748f38c66035414582af055631b46378f3f18d61b1c6de8fba8de70a2c15182a518da31d40ed82ef01d7084c37980ea8e9318cc8a24599a132074214bc19d033e07b6632830118e9004603d857f18f201742b78c83018a02cc05780b10156004461e80df212231f46348c7107fe18d4146826b1c160afc3998769201e3a8463f401183ae079c2bf8c790ade320c2ac80c5016600e40368f070d9e1b4463d872300221c44638826b04ae07b42d692050a7d00460708c7d00220ffc2018c790afe3212008cc6901c231f406280b3015e1bb43a680390ab201ec2cc8c791d321ebc7f180110daa1c343a480a3052e0a6463a8c850aee15f44798c65027e11fc0918c8105da1acc73684ff06ee140c0e848f3860223cc09b474980ae1f543cb8c650336067c6338c7506023e322ccc0e118fa02cc01c8fe30ab2079c36786d71c3e1d247448c6d0afe15cc6428c830c5e1664728853e9d13075c14a820c9c2f385c03640dd81c231f486280c501ba30f40708c7d18d242b4636807b016602c47448c792192087c3ea829718ea0c0c6974e8998d2037461e813f033a01ec02b80e118fa031405980af0ea611fc7338c810d9e1b6436987970ed2413c14c8c75190a3acc359862d1d1213fa864c02f01660f42862c3fd07fe31ec1dc8c78a15b01ec09f819d052a3b643ea858b05da10042018c7318ea320464290a3870239b284cc139027e04bc6324fa1851a))) (q (q (ReplayFast.packedGroup 6 0x31bc14e8c850b8631ec2d6829b18ea0ce463380a701ca00b4258910d0e0e1d7c1ed839123fa31e200acc6d053a321420e8c7b084231e41c8842319020a54637828f18e20a6c63a80a70142027c072833918ce12c488687010e0e38dc3af83db0b5a436c63581d5002a00e461e8245200d11ee14e8c850022105c74844378d6a19742e3442b833a31a2075c29d08fe158c07543c380b2016c8058c64875b100c206840918fa31e463d80850f690bd63508c69033a0bb406280ab18e20044033813f01c631cc17a8c75201e0dec1ae873d0da6088c856439f8352016420786cf00121e5c14d8291219a31b20e7c039036f08846354199851e31a40688421033a016c0cc855907a20ee475f838b072631ec6408c771fd63ebc1238747075a320a0ccc28f01a2075410687191c2a1cdc0cc8c810802411c0d7c07d1de106662108ebf1b6a3adc1e4856d18f631dc1c58aff1905061e2b08247190500a663681d518f241543908757030e00a4640847908fe4022014c139005231f47d2840f18da31e40ea90550e421da46348ea10c6618bc7f64187881a158c1e14173854e39120b3c0cb028e01aa0b0c5df077636f42c34127848a4782014c0df082a00a463c8c6900be00447668c8313aa030c7e78c7101a2049c7bf82b1055a31d46368c6f033e0dec2b086c70e3a1c6c386872f03a22bbc2818e92824f320c63c8c850ab631c402f80df00222754061828b024e2bb4112821b18de0a04635826b1371049e6418c79190a156c2068c6918e2034463685871e72250445d8249033a055c63240298eca3ad41cd8c7b072631dc1c5802918fa32c41fe88af1f4631f4207858f18d231fc2858b1108561d9c3a583ad18d608dc63886351632180428e40299d6a007406f807500523af463240299d6a0e4c008843718fe1d7402f841f0052037c061828b003a01d42c7839f18d204640b3823b04820cc419b853f0aa631c454c8b61164a0dec63a84891efe3214634819d045e08ec6368c6b024e424a0acce15208500460b08c7d00220ff463d81591e5500460b08c7d081e073c6348173187a06dc63a81b5036206e46328c671f323204008819918fe061c283419982e630f47d18173187a056463c80bf015e1ce2008c1af02c231f4207801118da0664057813917f2011c1208c6b20ee31c20dbc16118fa103c0e78173187a06bc634815918f20044636805b033202fc057829b01521c3423d8c65036e320428484e503a204e439cc3c9003a01d2272c37b1fa111ee0088c6d02c231f420781af03320a6c75341af82b231e405f807d18f60e6c1e4417398d2058463e840f002231b40b980790002002463381af0362319463a813f21d63bba0b9cc6902c231f420781cf002231b40cc90c50dbe320414d8c75036a06c47a08c6518ce3e6403886d5030e05ca207c0d318d1073e2ac815918f202fc1e74159802231b40e78c65036a31d414d816118fa31a40698159187a0ffc35f8563190a058463e81cf18ca31a406983ff035e319c03c8199002231b402d81b518ea0a6c0db8c810a12056461e8e6f0c5a02a439c80bf017a156431486a109ca12bc2588c7b160e412c01d8c7682b30044636805b02c231f40e78c6518d2034c1ff81af18ce01e40cc81b518ea0a6c71c871b08f6056420782ed12ed11ee0b08c7d039e319463481b71902142463f851b08f22cca0e7c16118fa0ffc0088c6d00b6066463480d3039e11fc64081b9036631d46338f9905360bbc03c8e39148a1c6c09c813f187a103e0088c6d015e011c44f41cf82c231f463480d307fe0044636805b033211ec63a81b118ce01e40e7840f1c7238dc1e1440f802231b41478c7102c231f463483ff01a61d4c20741cf82c231f463483ff01a61d4c61e8011039e31b2395c24717f111ee0b08c7d18d20ffc0698753187a0044636829b001e073e2b0876482c3058463881cf081f3f3c61e41619812073c61e8c6901a20044636828f081e320c02d8199015e18b479c8c6b03aa05846d080750a7e493c00e882d117211ec397872b0e361e5c1068ff10ab2368c63c447b98d203440088c6d051e1f2c1608c75038206c40c7895682c3004463681cf187a103c6418f3918d6075415a824918d20344147805b033202fc057813902c2055c63f8c650e821cbc3e58c75036206e46338c8100f211ec71c81271fe2101c1068c79198f31ec2ac83b88e830044636828f017e1c6c10685590ac21d0214cc40b053231e244fd0d718d5103e0e7829f9d9a30f20e7c01118da016c0cc8e611906073c63a81b103723d046348c671902032c03c829f18f20a6463982431dae31c463b828f0076382214cc40f080e321414c8c7a853f073c63a81b118ce01e463480cb037232040da8c651f323d047308c83002231b40cc840b08fe42c444f8db918e21b547338f9c839f398464181cf1c150a661cd90ca839f073c7728c6518d2032c0d78c6700f206dc6408e611906066405f80af06f60a640e8850308760044636829b00b6066431686430f96321474b872a8533073c7728c6518d2032c0d78c6700f206dc640801118da0a6c02d81990e121c343cb8a37081615646638c78839f3b946328c69019606bc6338079036e32040088c6d05363984641805b033202fc057813905320a7c6428c730c8610ec34885031ca231e420580a90e1a) (ReplayFast.packedGroup 6 0xb76317842f09ba17fa0d2c1a500d9096677f81a5800a082a0cdcf290e2d0586634813f1c35049e20f8419190212c463d40f58e021c6c0ed80f385de082a068c02d02c2321407a873901a2058464282a718e20ac4636805b01e6319c1598c75055a31bc0ed8213024e01e400a80e5033608342b08c731906091c61e81a5027201c463486cf0daa1b5c1bd87230e761bf43cb870d0e620b041ad81d104b205d42028f84834b03440b08c85056231b40cd82ad18de383c17680110269066e0688161190a0ac4636805b01e6319c1568c6f03b60a9c6388213024e030403c801501ca00b438c871b1c4a1bfc71c825902ea10142d6819a81eb03440b08c85056231b41568c6f03b60a9c6388213056631d406080f318ce03d400a85590aea31e40d2870504190586068816118e20a841518c6f18da0b7438c83050ab21b1a182c2dd0e3203440b08c71054631b41508c6f03b63b7406880c107950b760798c6701a2058463882a118de0a8c63681db024e030400a80e5005a389437f825902ea16b42d7819b895e0fac63d4161833631e40b08c6d01a20304016821b07a1066e0b08c6d05ba30f402b80f318ce03441578c75055231bc109812700f2005420686e70e62066c1bd8c688337084c3928ec103350b76068816118da0abc1548c6f18ea31a41bd82130e4a089463542458426158c83b909482c300b43008213024e016c0798c6700f2005471c80d1018200b41e48fab18f1049e079809b8136319a068c02d01a2049c1e48c78824f05846428025003e004406880c3018a049c63680f318ce00542b1840d0489058607980f50b7e05842e0866282c3058406884c70c5218b400880f30c5631d42df870318f6009400f80c3018a319c00a80e5060a0d041ba837705ba31c4160872d0dfe44341ed44c781e603d42df870318f615642ba84c718f11c0e2e183408b7f0584068862b18ea03d401689870ab215d463c84c707ca31ea263c025003e004406880c3018a049c63680f318ce00542028245813625020b0c025003e004406880c3018a18ac63a812718da016c0798c6700f203d400a80e5005a1abc35986631902069c1228c7b080e0582122c5bf07c906fe17b8c7282c302a4381910c81a31d040938c6d01e6319c07a840f0e6e31f46428413082a104463c8c81098e31ec2b184b101a230f40668c7102c22d12068cc67081e31f42088c7b082a32042588413190a31a40c780d118e206fc1228586837f31a40688c7118da103c63e841318f2158c4b881bf046e23c40148c6a8e8318ac63a874118e60bdc776474187f6049c636805b01e6319c03c801501521b9c71c87031c2a38dc3a08c850e96106463c85631f520fec1e0474b81e6319c03c801507f6049c636805b01521c0c3a08c851c7238dc0728c7b221a320420f8c790ac61d1e1c883c08e830394211841d0a7d06960d2801501ca00b40ed8fb50d8e05d42028719095e31ec71283eb0b5a096239cd05118f11cde00f80250022031420780c3082e31f2383c89d078918ae0798f948c03100c2068c7d1b3a31e2093cf91024d160601c8b068af310341198c3d1e3608b4362855b1905049e07a802b043e049c63c822b8af21604331412781ea00ac10f82c5190a15640798c67002a0eec1158e71187a18ac30081a71902106c20a8c7b18fa049c78d462b881a03942078c7d0822105463d8c81072238cc1e04601858a39c461e8c85081a156403c86c4845703d4015821f058a321400f80250022030c1158c3d0466037c63e422b804a007c00880c3018a03d4015821f058a3214206855901e6319c03c801501361b120cdcc83013f089c635409b833631a200ac02b051600543008c850e0e087c04d8c6501ea0b1204dc0250516007c008809f0c02321401580150e0e087c30b80c30ade320c30186150c5631e405180e5013608ac61e90d1024b00448588125190211f427f8c7f0a263fcc071422b845e08ac06f807318d231c463e8bf90c6a22fa2dcc12321da31a204dc28b013e1804642802b002a1c1c10f856f0ab218ac63c80a7013600b400c86f71b721d5c36a83c1000e0e441c6806d18f631dc61e85b9076e0894840471d98fa037c6348c3d027e01c2383c0151fe631c414890d2824f31e410f82210ab2049c6358ffd187918ae00a862b0c023212315c02d20dd18063008014813f005404f8c850c030a4c866453f9902141e8868c7a89cb14fc094409f802a0a2c072802b013e1084211841d18f2320463d84e5043e0bb42838c6508fe2b9429fcdbb15cd141e01580150516139410f80f306020cf2272c09f084231e420e8c7b0722108c6408015014e03942ac83c10e9e1bfc88682c501ee319a04fc0250516007c00880c3002a00ac04f82c5043e189431582db06de3f4c63842c58aee27d204fc02d002a0a2c072802b002203d422980f718ca0fac6338c7b013e15642bf8c79067a1efc73c8c80813f087c8a3862a802b026c14580e5005a007c012802b002231b414e829b051e0a546428c7518e231bc00a80c3212231a461e833918ce027c13390db058a31ac7c986270c4a00e464086af09ca03d42298c6507d604fc63d8e6713f24432272c5590136198c2ba8c791e0e40fc63d409f98da0a54637829b18ea0ce400a829d190a004404f83db990202863598e4b08a6140204fcc6d052a)) (q (ReplayFast.packedGroup 6 0x49c63c80d118ca039419c8c7505de42dc57240eb8426034463281ab024e31e423f801318ce005401680a10ac6321407580f580f601f46378c7b083a170c0bf83ea81d7034463280150356049c63c847f01ca43443a840a19e1a22b41e24013824e31e40688c6500b2005403c81a301f231b41608c710142084c2ac8013190211fc20586e90eae1c1a009c0f518ea0b046388213048a02840098c8501f203440b789fd024e31e435980eb080a0ffc63d8c7d1dea16243218ae1068103ae0098c8501ea31d43598025058231c4075801f0022084c12280c301a231940d1807900b2005407286e10dfe05d4257879c81eb0b0463880f918da034463282ef01e90b060098c8501f231b40688c65034601e40938c79002a039400f802500220a9c39b8245018642440708c3d18d231f409f83ff18e626145228c8105da0bbc8518c74848b004c64280d118ca068c03c812718f2016400a83fb083a108c3748c7b19021d5c12240a1802632140688c65034601e40938c7900b20054638821305821ba43ab80a1083a108c63d8c81048b0e4423f83be814305bc1a0812718f20344632801102de004c6428c7101d6091407c8c6d05de31d40508c8108fe009400f80c30426068c00a807900b20b04374878b0dc21bfc072802d05ba1a8427384af096231ec2e183ea85bb231c2e185068143009400f80c3209a02841a042c181a2319407c8c6d048a0bbc63a8c7101d6004c642816f024e31e400f802500220fec20584050186320463d87032099091663880eb01f231b40938c7901a2319407a8c75048a2bd461e87b118d1091663880f518ea084c0098c8501a231940d18079024e31e400a80e5003e00940088e3d08fe11f46408c7f1b663acc82690290ba2038c766865081eb03ac10980f918da0c140938c7901a2319400f802500220fec1ff80c318fa037c61e90a718d103ae1098013190a03e463680d118ca068c0938c79002a0394016801101820acc1568c7518de0bbc07a830502ea102c20284af190231ec1f5861d0a01004e07c8c6d01a231940d1812718f200542b1840d002603ac638821305820bbc2df8c7481d7004c060812718f203e4636856301a231940d180e500220a841528c6f18ea076c37982ef01d611f43e082c1190231fc38c840f0dfe31f477581748027049c63c80f918da158c0688c6501ca007c01280110026031420780c318fa10542088c810f7e31ea009c12718f2103407c8c6d0ac6034463281a300f2016400a86e70dd238543ab82c105ba31c41229055187a004c00283c50242382216ec0d118ca03e46368c73024e31e420681a3002a01e402c86e71c2a158c11a905718d50b060938c79081a034463281a3002a01e407c8c6d0ac61c5a092c12718f2034463280e5003e009400880c5081e030c63e8415082232047818c7a81f3049c63c80d118ca039400f80250056004409280f9018a103c1098c7d18e20a8c74681731d46087c2088c8519020bb41168c7b1906156c78140f982de049407c80d118ca068c03c812718f200541608c8518e608c41178c83187a156c36242c180f2034463281a3002a01640b7812501f202a46dc80e500560ac410f82ed0b7103e60938c7901a2319400f8025005600441fd840d08160ffc6428c8118fa0ac4751821f0186037c07c8c3d08a60bd43ce42798d661e72092c16f01a2049c0928efb04f104961608c7d02de0b7415784c701a231940d18079024e31e402c801501ca007c0128011082e030c634871d01be1b3c61e86ed0f2e04fc20581250d663202160c21d1fe631c40b782dd055e131c2ac80d118ca068c03c812718f2016400a83ff0af21b9c3748c850e621d5c2b78c830c6a43241608c8106ee39b2263c12701a2084c39b8c71045a09e216ec2dd1d310c160688c6500f2016451c8c6885bb05bc0938c7901a2319400f80250022163c13c82b10e6e0b741fd83ff018631f438e80e101be31a43678c71187a1bb4711813f05da305a16ec0d1024e05bc2c7827905621cdc2ac80d118ca068c03c812718f20054639822f0d8a30f213cc9fd0b06198407c412781a2319402c801505ba0c142ac84c704f231b42bf8573190a320c2e08c6700f2068c31586e70e621e240938c751fe631c43188ec106a217fa093c0d118ca0164263830504f231b42e08c670346005403c862b0dce1e2437086ff0ae6320c2bf8c850ab203940088ebb0456114c0ba85ff0bf6049c2d68dc30d42140429f462b860a09e4636821b003e009400880c5081e030c2098c7c8b8303dc115427981a23194016827903563ad46404279805a00940688c6505ba0bbc63a8015060a156426385bf05da004463985c118e20e043da8c7d081e0dd402c8fb518de0ce4633807912921b9c0ea878918d609e41e446019e521b7a2e0c5c108423b0a2e0c0150426131c18285591f6a31bc0688c6505ba0bbc63a8c850b823d2c03c8f4e8b83321401686331b3a31f22dfc2a5055631c463782131f6915d67388c6c898f00b41fd83c8885f31d47cd8c6e87b70344632801f004a004476580e118ea3a341778c6c87a30ce463743cb802a35e4637807b160d0c1601683cc85bb00b41e68ec3083e32040688c6507f606ac2098c7d081e039400a841918f601f471e80590dd21da437387891c2a1084642855905ba320c2b9821118d9) (ReplayFast.packedGroup 6 0x140c007401398d230f4638800d027e027405283fb0022030c0098c6d002a31d41bd801f05da0bd401285030a262ff40e88c7f00061c2c3698166804b0fec00884fe803f30f4006813f182d00566348c3d002631b41fd8011001a1acc27f8c69187a04fc08c80110a263c5463f81651d6615fc63c847d1165004e006813f013a0294053800700221ec485382ed18ea39b41bb800f0a063c542cc8eb30e1a156451b400f8d660fec27f400d85620acc63690a718e9001e016812718f2004c633800707f6102c20280a91901001e0098c6701a2319400a80e5003e0094008800d190201640078099190a03d421180c3000e31f475480df18d231c461e813f2171001e007800d1902026464280f501d601640038c6d024e31e40688c65002a0394634819d0ea602843a88c3d030e2fe2054c12518f50266007800d1902049c63c800718da158c075805901a2319400a842b0141003e02c800718da049c63c80d118ca0054054809901ee32142b1800f18ea0a941558c7118de23cc3638c7d0e421d5c7f78eaf18f6367c63b4099818201640038c6d001a32040938c7901a231940728099081e084c63e8c7107b60a9c1508129190a31bc37a856302b103de02c800718da0344632801501ca0acc1568c7518de06a41778e9a815301640038c6d001a32040098c6701a2319400a80e5097a31ec03e80a901ee32141598c7503523a0a07bc0a90026319c0068c81097a31ec2578059000e31b40938c7901a2319400a8563001e3a3c63a85af055631ba054c0c100b2003464080d118ca039404c840f042631f463883db054e0a840948c8518de1bbc3ad80a880b3001c636800d1902049c63c80d118ca004423e8c7f00b2103c10980eb18fa31c4060851307b60a9c15084f9190a31bc2b190431d0a02a202cc0d118ca10ac0038c6d024e31e41168c7500b20a9415582b318e231bc642807b03b6416a02cc05901ea03e4642405981a231940038c6d01ee04841168c75024e31e402c80151c721b4c0bf800718da004c63380151f6a0f420bfc56100e2047e14f8c8281ef08b463a812718f20344632847d18fe001c636800d19020054072801f004a004407b811f190a03d421190290d6636cc522817f18d219145fc818701c508b60938c7901a231940038c6d00b20054177811f190a03d471c86d30e3605fc2b08c8321ae06940b98c6a82ff0054003871718d905ce11f8c3c823f03dc0038c6d024e31e400a85630e2e03e60938c79000e31b42b185df001a32040098c67005a007c012801100f601f441a8c6f18f6106c25e83eb01861e742e2916281ef001c636800d1902004c633812718f200b400880c101ee01ec03e8c6f18f60ab425e83eb190a14042e2856322c620d207bc00718da03446328059002a38e438d80f7190a0ab47078c6e81ef049c63c80150ac60842003c00d1902001c1548c6f0562321403d8015054631c410980d118ca01641578c7503521ba43af80a90f2e1c24373871f1c721bc406080e5002231a41bd80f70ea21ecc5fc822f187903de0d484f90a02140c35081d102420d72054c01318ce049c63c84af097a1f0c63d4007801a32040098c6701ee0344632801501ca007c012802b002203ac00380a9190a0b1407a8423043e030c1768e3d035231d4359817f0f3902a607c8173187a049c63c8ff31e35001e07c80d118ca001c0548c8502e6434461e40a981a23194003811f0242003464080eb00b2005407280f5015236e42dc400781f2003464080eb0026319c07b80d118ca0054072802b000e30f4634819d02e6321416280f5043e0bb45224173824e08cc63c4007824e31e40688c6501f2003464080eb002a039401581730856001a0b9c00d1902004c633802d00fa31ec20d8125897a0f8a003c059148a1ba473182ed0eae001c10f85590f5d03e60068c8101d6004c633812718f203446328059002a007c012801118fa105463480c3033a037c61e813f01f211f463f851309f212f463d807d0f2e1b3c38e40f9824e31e400a86e281d7007c0128011018a103c061841518f900360758c6d001a084c866400d8026319c00680f905da00ac0758c6d055e087c19c8c6f00f615640688c650356049c63c8059002a1ba43ab90c881f303ac636800d055e034463281ab024e31e423f801318ce005407280f91c7a01ec1e840f9824e31e41098737024a31c41168c84801b03ac636812718f2007c012801101f20034062840f042631f4638817305463214092822d8ab608b4641400d98ea09140938c7901ca034463280f915ca1bdc3ab86f101d631b40d5847f00b200540158e3d209e003463783c50552156407a821f190a0c3434086a3109d091607c812718f203940688c6515ca1bdc3ab80eb18da06ac23f8015045231c41df8213001a38f207cc0eb18da034463281ab024e31e423f801505da3fcc6388c73042608bc1118c3d18d600e403686d907962c1c3ab855920f903ae63480eb18e2049c63c8245190a158c0688c65002a31cc16080cb01f10b060d5847f0141091607a824518d103d60098c67005a03d2122c0eb18e20a9c39b80d118ca06ac0938c7908fe00540728751027e2fe407cc241187903ae0688c650356049c63c847f002a039410980eb187a31a48548c8301f21cac3a840f980f603e463741758ac6028207cc01318ce))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20d458487d7004b003c640401f877603e40018c6d051e00a461e821300223e3c02483ff190a007c6378083055a030c0308c6508561f9402b87971c722c1c74586cf0e36001403881210415007e0018c6d005230f407c8f8f190a0eec024801f18ea0acc012842b18ca1b74040809a80ab12ec0c04025800631b40ed807b07fe00a461e80f9051e084c02b800700221e5c71c8e8b0d9e1c6c038820b02720484072401f800631b40ed807b07fe00a461e80f9051e084c02b80070022007c3cb8e390d9e1c6c038820b02720bbc072401f805230f407c800318da0a3c1098007002206a4632801f0416387c3678071027204c200fc1a918ca0bb4776400381f20ad40148c3d00060ac4642802518fa007c78d8c78803f3bec00180f9055231bc1458213005230f46418055043631ac1dc801e80ab00e413581d71d0201b2012c003055231bc1588c8501f2084c0148c3d1df6320c3188f1d18d638ec09385ad0b5e1cbc63d86d3180e3c0463b401f83ba03e40148c3d00060aa463782b1190a0a2c06080b500c6001c63d85af003e3c0463b805500620e4c1cc8c790b9e156c10d8b648007018c008800318fa38b463d809f004a31e204fc00318fa018c0088413013d00960018c7d00c600440128c81082a027e4ea80c2804b101403e800318fa018c07c8213005230f40548c83002632141498025160e00e404f4025805230f4003801101a206b40d58c7518ca009409786cf027201c2054c0f9005230f400889d50186105c642855b0526425c3ed400380c603e415a8029187a004477d8c8313aa030c05480eb18f2299c64280f50846107410f8c8118f60bb4068901108fe139457380030eae1b647f140a9805230f464180f90426001c00880df18f215fc20f8419190a320463d821d042e04dc09280a881bf15640148c3d01f218d45338c85084610746408c7b1cfa38dc3b380de824f0a347dd41258356319207cc0f918e1047e2128cb1085a0e3c7f185e10d9e1d141ec4119841e00e470b40f998e608d417440f7827204ba06fc7d318d1017684c8c6880533f4479c80f7190a275402f805d18fa037c00880290826030c63585751d9a320c318828b042631a42ae81d5041a36fc38d826b0e5e31bc3e582ab18e903de4ea805f00ba31f406f80110052104c061821318d20ab41598c6f18ea0dec79c872518d500a602e8c7d01be2754634805f002231e407b8029190a105c06182b1055a0acc6368c6f18ea1b1c38d872f21d24252014cc7900ba31f47668c830c623ce463587551b4239c401440f781be3b3464189d500be00442b0855b18da32141588e4480bb15d47668c830c6a001c00880f718ca017407c87330ed23efc09b831f026103e663480070f9631d463981571c8503de14782131d9a320c634819d01ee31e41ff8b7c81ef31a40ce828f00b63b346418635042606bc78f86e70e621f2c63a8c731ec208ec642819918d5017663480070a12142c72d8c80809331e4636805d18d601246428f8f14ce047a02ec28f00ba103c1fd800700223cfc642841d084631ec640807d0722425c4a086e70f2e38e42b08e150d9e38dc64183bf1fea0bb40d2817280930a3c20e8c7b0846320403e840f07f6012461e8039212e2c1a07acc85084632040e9805d081e0fec0ee81e118d631bc13590970e5103ae63886350426108420c8c8518f603ac0ee81e118d63e7c63740eb883231ec20f8c81084232141098007043e034405490e481a306ac0d681ec8153015c03e829307f61d245838faf00660e4c6db40a198e217e463a80a101020d0a050c0a1052e0bb4109800706b21cf438f86d30db6404c1838c64814304fc808409d884a0a3c10985591e463cc463d40999b4a31da02cc52d0aa9004e64184170c860164638821318e631a405480b101be30f402b823118da0a3c11e8c6b0072028463f8147013a01c431286cf0dae16b4391873104ae02646378c751a363acc63d80131901028606f8c3d18d600e414780b118d2084c3218417000e004406880eb0ab201b431286cf0b5a1c8c050825718ca31bc3ea8d1b00fa31ea075c1d5051e084c0038011041a387c3678e67027204fc072c13118c9034600382991902003c76d8c64813b320c2b68c790ab202a406f8c3d00b231c4639823118da0a3c6348213028e01c451b8b090d9e1b5c38680a50532387c398809d190208441bb837b05da39b463a40a998e6320c1f38c8300b231c46398c690426190c02d828f048e08f461e8c6b007207540548c7f028e399c36786d70e46387c398820d0132156463a8eb31f423204637801321ce31ea054c28f18d2190c20b843b0a26320414c80a918ca429c3ea8f5b18e902a600380110143056c098409d857a0d240e54099828e381c1a4806880b336f464140258e4601640128c6e80b31024744807d042601646bc8301078631943cb81a31e9d01663a685590ae61d1c63c40258b5e3a2412b809e803f00440318aed18de1b5c39886cf0eb2015c4ea80c31d1a0ac41578c71190a31d4109863108123c2c76083530bf9004e0d08fea801f31a461e813f013a0294053801300c6003c6368c7118e6007c63a90a305da386a00fc09d014a018c00ac58b18d9004e4ea801100260a9c751400f827e027405280070022018c63687b1214e0bb463a80711cda1b541bb870d0b32) (ReplayFast.packedGroup 6 0x2e0048c6d000200146328003001631bc31181b68017002c63a800918da00146328029187a31a409f8003018a0ce463381cf04e9002e00180e118fa0024636800518ca00a461e8c69027e000405380a3018a073c03586cf073e41ea004cc7300020a6c63a829d190a000c056847b18fa0a3c638800518ca00a461e8c69027e029c05180c5001231ac01c8e670daa1b6438687690016428c64085090fa60734829400b80020a3c6388243190600146328029187a31a409f8003018a00246358e670d9e387c14d8c75014e02cc17682f9041e3c142ac8fb680130004147823518e1001e000829118ea0a346378293190a0a3c63685f91b19000600080290016000c071800718f600247954007800a31940148409080e001a005c00d000202940028c65000603140588029187a004407083ad18fa31a46428401001604fc6408c6d18e6428c2c58c74801b0004052800518ca000c0628029187a0bb4006816118d90036176800918f202940028c65000603140148c3d1e3a31ac0058c7d01c231a409f801f0db602847cc87311cb2320c0068ab919090036001800b18fa03846388c690c621f2c19c8c748017002463c840108063204642857f1d7d00260028c6500520ffc206840b18fa001e0128c84800300146328029187a43440008f5b000a31940018c69033a03140148c3d00ae1e5c3678070800300146328003018a00a461e8c75035231a409f8015219a000c0628029187a015c0028c6518ea06a40008e390e361e5c367800718da0bbc12c4007801a00146328c75035200a461e80570006031400087970d9e002463b800b006600e463581dd000602c405680ab005230f4003821f0ab200c44ce839318f61f6c63c400b800a319463a81a9005230f402b8003018a00043cb86cf004d00260148c3d0076003a000c00d18ea0014632800100160024635800f0d9e387c0798f1d18d9003e00180c5005230f4003801100ba01aa004c00d18ea31a40148c3d00f2319c03e8c7b001200040028c650352000c0628007002204fc1bd80691cce060c36786d521761cec376870d19021ecc2cc84dd06b5003663a800d001e31b2013c029187a000c062806c803f048c70c8e66801f003c004800105da001463281a9000603140148c3d18d204fc7fc806a801f0bb40028c650352000c0628029187a015c3cb86cf003e003c0248c76803f000c0628029187a015c63e80e118d228e4638400f800a31940d48029187a000c06280ad0156001c63982fd001e1604635400f83ba3e5a006c00518ca31d40d48003018a00a46d68c3c800b001c0088137203200340028c79000600a4007809b01c5003e0068c71051e00a461e800518f2001c00881370262332c00180c50d7d00360038011026e00340df8c74801b000c0028c79000e004409b8131199604e417680c5005230f40068c6d05363b64635801f0ac2003a00fc003018a00a461e829b18d2067c0cd400f8472320a006c00700223e4409b4005800e00440989045000e004409b8131199604e41768003018a02cc0148c3d000a31f40708c6902da31c417d82f705fe31b463a8d2f051e067c2ac8fac800b001c00881370262332c1768003018a02cc0148c3d000a31c4634816d04520bdc17f8c6d18ea34bc14d819f0ab2066a002c029084a000c15a80e28007007c63c807b0006107c84b8c808007007c63c80f9000631b403d800518ca06a463a800d0022068c633808100ca06ac6408db3190a009c641800f18fa18cc7cd8c6f051e084c04c86d70e623eec639823d18d500160078c7d001a007c63c806501f2000c636828f005230f40038011026e0bb404c86cf1c3e383c105821118de00142ac8083077213ec0618c7b18ee0ab408f8c848133003c63e801f18f200a461e804901b901ee006801f18f203e40018c6d051e00a461e821300f631dc01d8b071e5201f4663407b803e31e41c9801f18f20f240078c7d001a007c63c80f9000631b410984210832321463d863300fa0f342ac809d1e9631d2024c03b1fc5003e006801f18f2019407c800318da0a3c0148c3d0426015c0088413001e275406182ad18de01ec0248e391f6a1b4c2ac8f0101310126007801f18f20194209801113aa030c1598048801f007c63c809f001e31ec642801f18f2104c0088065015201247cd8c6f0b5e000c63681db01f20a3c70886c68153003c63d807d003e31e4209800d00ca03e40018c6d051e084c00880a91f6a027421740a9803e31e404fc5591951027600680f9000631b41478029187a084c02b80070022252438b800505da0bbc70480f718c9012663a819f18d1003e00f8f2a801b0124632801f18f2019407c8029187a00448118c85001e3204200840718fa31ec716800d18d1003e8118c8500923194014809d001e31f204ec029187a029400f8c7901f2000c63683fd18f602741dc4049800e004404f401f800e004400f80a50092027e0988ccb026d007e00f8c7d005230f407c8213000631b414786bf0137158c2b080131909012600f8c7d01f2000c636828f005230f41098c650092156404d8c850d7e102c012409b805230f407c800318da0a3c1098cac8093319407c800318da0a3c0148c3d0426015c0248c850ac610340ba883512921c5c3cb800502424292024cc65003e31f407c800318da00a461e80130ac2)) (q (ReplayFast.packedGroup 6 0x20ac248866b0b2e117c6718d2118c2087c09080cd0231106624781590172421c41f40b9883220fc05c806500c6161c05d8c430cbe131c4118461092212243f58f1108a5131e25d8842891f06144194159830a123c0ac90671065123e2d0883282b306142478843030a118441f87e91066056425dc06300ca161c2ef88050722228453b87fc891f37744194483891e32e20c2c18508421126196883e830b120c0c2883b105612ec22b81f90891115e2ca806300be43c41258457107112ee2108243047a20ac33485950d160d5c3f985db0f8e1ea414182512452430c41c4457856a11ea0c2c483030a20ac22b84b18bae369a0c2c48308c2115c0c287e888af16944154185830a41d44108f6908ad12be275882488af11840328063104e41a424c8cef1a061584685418588ae0612245c4910382028220ec41d2079120e2a5880523021f1c3cd85210b2614f42a0841d068e1fbc240c11307fd11ee33485e1043d1186195842088a720141a387e682c7041c0b1444b95b2332221dc1e71c8e20aa217c0fb1cbd10b61a387ee8857079c1714421900a0b8c0fb87f4883b3ec44104419817602e403280630cf6329a20ac5e10c6d104603280630a6618548b1440f8a4216442a0440d82f63d22205c3d104ca0d02203c66b0cda26241a4893286630cc40ad4405836e355a201c3271bd10ffe269847687fb17841ce863687eb03f472f4171a15605c21f5d1eb185645c461b43e790ee2b221f1cd690c6634b217ec66b05f90f7e6bd847487b7198c1e8c45308a200c21e5cd4f0c66349a097cc89025e322c1f98cd884d71a2c3e387a9043e09ac2d940c98bc219a42918597207a032415bc6691bad03266ca821f0082075c15b81e9019209521e2c4330c990f0e2898434877f06ac5c943bb891221221dcc41d1551031e0638cac875b475460a439f89b6136459f439d87da16c21c8cac51b0a45aa1c7c3f7137d0dee00285ab1a990d761ef835c86d30d14405435d899213a4261435b92162d5c24788c0837f1a7428e41b7837e06da1acc36906260e121a9c44d089e138c79940a58752461c052434392162cf219bc1290b190cd62218a82863f124c80243178b420a82182c0051a990a361468aeb12ea070447d430190ce24ec0e4895485ff1114270848085fb19b43338a7285f7222c60842f98ce246a20dec53d03790a861508e0085eb0cac71542ef8a6635fa16ec41d15c10b562e88ada85371a1c14d42c189960b52158c5d31da90abe2e88cf881b7036c78442ab891619da154c41b09f90a8e33884f28543419c44c429f8992470a14dc6670ce906a60d48812853313d4756429787260e7423a429396622d3426e8b4083673124126405d897a017202ac1b301de062c02a40e78a42164c24480e68523205c2a3428d851a070c0e48946851b21b4453428b8752124c6c94287893244f46fd42758b262d92136c5210b3e16448b280a484b3176477340a1824202820f0c12119b904ee727909a81cf07846e540d3888219ac249868d154e1f1c3e287cf0eda1ddc3ca8e5f1b96120c073850d007e067409d80ff01a61bac75842579a0e1a4467a4245866e2852119c4d11efa0e12117c49d155d08b6340914706de458210fcfa70d15084e268851c8423108c313420f8d4e374c31d420b8cf60cd20f6c49103bd07868b2854083bb03f43658e5e83a70ac412641cf8242321a0e6c1991af20cea0e5cd25193a09b469441bf837e30cc2f78c36837f178c2f48c30836f30d461d85e1187101de67e8ccf027e316a02bc07700ae031c83f41af9742125c47541ad8f6e18da0d4c1a90922125c58f41a99162122445941a590c2239459141a384ca07920cfc17b23b1066e6768cbf027e31320ccc2af043d063e0d88374830f0ca4171417f89361a6a02cc5d300b105d64d78487136105ce230816d87522c720b3c59716ed05864f98b2a82b70b5c1c441598922208a0abc83f1b12210a0a3c34510e904de33f84ef0c3e1ad2097cc8919a104a677183c88037006c0158116824f043c08181e2824b178c9154123864e0b8a08fc32b099e0434238844d089e39aa07cc6e5130e0cea07bc32d1ed903d679a8201004903ce077818081d7012c8c440e591163092070c55b0901037e195888881bb175412f828681a310a431b409b821e026a062c10f05d102d630286b6815704b48a940a98c062b32053c6091d9102961d4854081470c5c68040a18d1e052437c87ce813f03ec7a6409d83ee265204dc1ff05d1026612581e70f310206212851a80f7136451a407989b22fc2035cbcf09ba2fda034cbfb07ae303a02ec1b323dd00ee1ea83f51a6100ce6168aba8053112c3338f5308ea12141d38e26804f040c7a640258bb6155200fc4450b4d005601c8ee0801b197412f800d1e1e0d02009c48922f9004632f81131a320ba41d38a0c801f06e427f400d8baa097c2e6400b83fe045417440098bb607e45f040078362063a002cfdd1fbe43645b940038c4218a420e85cc800300040048c6d000631d414890cc800700246368ff300160bb40048c6d000a31940148c3d18d204fc00080a70006031463880e305260a340038c8518de31e40098d790ad6163c2ac857d18f632ac82e8f80801700146328029187a31a409f8001000603140058c71051a0a446378c7500e20ce43678e2118cd) (ReplayFast.packedGroup 6 0x123a1b9c373241e4472186c30d091e03dc01d430d861a00ea18cc36f23e216ec6f1430d8cf237b4186877d1bda0d1418c83b3026a03dc4d689b1130621d41d486ba86330d1407b89b6861b0dbc18c9147138a0c32279c32b1ed913960f38fc4896b0f94538440d83ee0bd404e82e911724aac523408d89b204ea01dc03b09fa00ec25a850a807700ec268808c84e70d1c4ae403b80761034251914d09ca142c279827309f5142e2838a98881b00ec046c50b09464534272808d09e610342868b1916aa167c3b987cf1ed6360445f450d8cd611042cb84610d121dec58b44e5886a0ecc20ccb73163610642728b56881b0d142068b19137a2d5414583c100091036335859708c21a2458889ad0f8e3d247a8840d02de1fdc349450ba29a2d8454c8b35169e2c4c5af8f6b0a1222e43c98f368a1319ac2448f16891f39d449d8349132d00ee01d848f09fa12d62138273891209ca213caa107730d1c4af42738cd609cc2638343068e4492139ca8f038f0d1c4a6408d96761184586403b807613ac223817b084e43f41dc83408077123c01d8b31167a2cec5498b0d0b2e071c59c808d0d3d071e1d48443238a09cc24284d70a2d02362ea87ac8077005c220848f13aa1a7c3be850b0bba00ec33f8137038e030c755808d01f6041c0c984a9035205bc28b845d09ae1dac3bf84b516922d2c2308b0e807711041d980050b5600ec58d8b17162a122435491a680770ea42848485091206fc5a5803b16dd142e2ea850b025319fc09b86150a6604a46c8858d0462089c171450b876600142d5850b09123f32285d2910a130ea48be8d650ee212a43cf81070521123e5b08a99166a123c283c34712ad123e58984890cd611045af882f0d3e3c5c3c187ab068a26dc04d85d516ba123c5a184eb00c1123e69883d51b1e135c813816f16b60d0481c8251091d10862d48420898713ac5ee884b098513f654984fb868e2542273c4e7151d13e6604903289eb13240ab44618b2e1182279ca8f154221fc1a1828b152d139e0098a92872f0ea47a887910f7243dc1cb80d085170ea414586530caa405c2a044e58852357a263d1b3224112fe2d490b28977079c06f4479949a165c5274343953e165c55042d59da60d0c16a44378a660abc6d491be80770f5421291bb195200ec23c8d58816b005c2e886050c92056476884370b8e3b2c32e80b4895f49c4591448f8bbe365a23dd0390bbe459c8194461a366455a22bc6791bc9114e2dd869e8847108c27f442d899a10b2224c11320d910ee07d82e8885b005c0bd906b1e86043c2054421a10e445c77b441d868a26f220ccb2d09da2d82208c01707a212fc01843e5802e14ea1dcc45107720e721f1c10106b50f0630a8acc873b13ac35a438d813601821adc0170f0d0d5e00b81ef09c614e41ed43438a722f12188c35b068505662e88ade82af13ac28b4061802e43ec7a1825d07a1017e00b810f11bd005e00b805f06520b8c00b805f0666018205dc591175901860f3801700be203c1a680611dee406c42188331e764a7c41d8ba9105501863de801680bf005c19280bb0fd2056402f8113187d017e05d87e902ae02ec030805f095200ca063c29d018d028624880a08177005c19380bb02b30c4400b87ef059a0562188c017030b0c941c4416384020a220acc3490fe5055e1928016825f3d640a940bb80c2017c0b140b982263462056c5ef2261018e2f092668093165423d402383ee0ba200bc805085a1084196883f00c620cc024846102ae005c01184d3017219848fd843b14f5008e41f8461095a13448fd841d1055005e02480631066108418a87fd065a20fc2428ac510761f1c3cd84610fd202ec05680610046005c41184a90242134c34f8159105607f404c85d308ae02541f2881f087215240974159a216079c799415788420cb441f8485062a1ff456287c70f3611840ab883b09523ccc0f381fd221620aa0abc65f08c202e625484ab0226346483a8f688133176c77340638842018c224406583ee3cca031c82300921214032806300be426c3e686c90172161c2ef84bb1086419c33f883b20be1624415851f22ba165c15a80988233072409d40b98ab2168441d83570b1e0124242909b0f9a1b243e387a90cd620ac05c863702ae104408c883882af163c3438049090a201403180611086055c42a8158817302e42ac85a110760d5c415868700921184254858f090a201484d87c51b061f1c3cd806500c6177c81c88430bc6061441c86a30a66362c1a380110fdd0616402806300c2423c8848159869a0c443fe40b9903e135c343804908c212ac2c7848521361f146c187c70f0202e442b8843082213ac41c8d31104902e626b85a11076201403280630bbe02e441c84110a66210c2c691090d061ff205cc4d70bc634c42578842809302ec056818502b202e441d8833071a10e4024438d8b4620fa024c18501720d5c024882286af16744194049809202e42108243107208f41ab90c30fe5012605c858f084219ac34587c70f36090c0c2846100ca018c02f87e9105612448068fc1073a17941f1838d07822ac43ab8c4f1a3a1b64024439d8172163c34587cd0d9218dc05c858f0d161f1c3d4882b0233148c7e0839d103d02e60ac818508c20194031806100be123c2c385df0172104433f905f08321fa441d88231072))) (q (q (ReplayFast.packedGroup 6 0x1f1c24787810f5217545478a9d1b1e0f54291816f236e16da00ac015022337ac006401580ba1fb4027811100ba0d1c283895d224e0c040548cf71a1616ac11e82310486091c2ac8ceb19de33c4625828f03aa0aec00a4111809e01740068507068e133c34f895f10ce25446c087c70f021ea424785d5129a13d44ad895307aa3c4c22284b881b30c3423840a992be219c24c895480bb013c006805d153202a424f88971276126c54b81c323322a5c54f8a8f086a10a412b40a9953e0d0c05440c786ae276a054caa1090a1a3c3e3879b0152123c08682e903ce391c8068319153502a62558aa1090a1a3c26787cd0d921f1c3d4879b1012123c34f85d500462a3c54e8465022a0414291903507fa02a454d405d80ba013c27e405d868e013c207804f00ba0034255912712ba257c4a8866b099e121434787cd0d921f1c3d487f1091e1a7c4a6800b0baa008c4ad8465020a148c7e083fd12b202a633f81e30cc50176283804f825202a422b800d025202a41f8906524220d9419f84d30d3e13bc2ee805d009e0424088824104fe064c0bb82530cbe1a0433f8dab08de0cec18880051af21d846518d6b0b76318469080c71ae5013e2698477032e013c13f40a982520a840948365001a134c34f83f30bba03648328197032604240bb833b095616ec35680a881b30d9419f84d30d3e419406c827f205a3fdc08881771a32158432f861b0d6d0fce09483f1859a41921f7c3f107e60fbc1f68c9287e734e41f98c9487e3325c6a283f11a7504a60948f71001913be820900082533dac09444378212134c24e81970a3a23741ff4129886e04a420e8a9e8253003421b84ef15322a8444b83431e66079c7238a9b02522a5c24c85788253134c34f81290bb913be21b84ef062200347e38fcb0b2e15e634787c70f36134c0898f3303ce151c1d384ab08ed15d608985f689e322e42488b3489df00347e384d30d3e17740948f3303ce0d144df8e47137110de032800c8817085c82c4371891a2cda0e9c2a703a50cde3308336866706c40c842a18666484200dc01b05d1094e1b292070d7102a619f82d70ac101762688f7300ba147427780b1087101767b9821309e210da006c00d00770c94908400d80760174242914b00ba0034592803b015245320dfd03b09e20dc2054ca91037e091202ec2a1001a094c591803b164a2a4459680a90f8e1e045858347068a253c4d785d900ba418c58f8b29202a2c82129c03b001a2c9454883c1048902a6562918b147e094c593400d801a02a420542a1897e00ea006c00d015221fc5508a9900762a3c54b88090516163c2c98a9b054217442ec857382a6123a210d0050d250036054800d0817108401d4017802e102a1efc01707bd0f6e00b83da87a3005c1e84353802e0d4a119c017046515be00b8e9c823f005c08f40f5802e03d20f1c01703c5049e00b8126814f005c053456d802e38b22b5c0171f2d158e00b8f348ac3005c74f455d802e2f5a2aac01717a9152e00b8b028a93005c42c453f802e23ba29dc0171339143600b885286e3005c1b8450b802e184a271c01709c5141600b90ce892b005c7d9447f802e3c5223dc0171cfd10de00b8ea286e7005c6cd40c3802e030a018c01700610c3600b8d7a85ab0d1c4aa40c98b1e164c150895880bb1814538825f0cba3b4c1a0805d0d69003606480a90766128c8a6803b001a039e7b5840e801b00340738b3310d62c341d48cfe81cf039c58d894d03ba22ba073c3a919fe0d1c180400d8efa039c0068b3d11662ccc5868a4103920ea4336903d154e491c59b40e78d020dbc8bf90850c221ada006c77d026a003458888af147a07240908cb8801b0ea48be8cd50ed61dcc3b683450efe1f3c3c8800d09ae426c5ab8a191181003681d8d6308fe356c6548db51abe43f46ae850516820f544da800d16a50326054914d00762d845a78b351626141c284878301ce22e433584410192441c2668a47168634f426c84b307da373a073c1c903ba04ec4ab84d9019213345a140a9807612fc01d80a915322a8454783a91526139c073876b15361dfc33f860b20760e7426b8a951a6210dc54e41bf837e0dca054c30d081e02a2006c60504be003416a86b4881f13cc247430d81520c340df803a878313448638f59037906fe26881071eb2422442882e91df206f46a08485037d0eae254851c815300ec186837313aa02a41cbc34710cd02a6186803b091e0d1c2ec908912be253426484970752254c81e90bd12b21dc405482a10f3e45a44ad437389a2431c7ac81a903790c36283803b09a203268448fc6807700ec54880c9048a22045928f6b16562cb42cb8b23217e22c40e4868f0f9e1e547328b0a819300ec0648a91048b0d1c4a740c980762a4406480f71e31032601d84d1164a2c2c34f8b2d15222cac1a289af0baa2ca41a289af0b2e027451f866d01921a2c59387c70f9a1e04364847b09ae13ac5908d31163d00ee1868245152e2a7c54c803b076610d454783732292447c2c7839686e72a5c54784290752225c24a84a51abd0c661e08a9c848b0c3454f803b15324664122889706320dcc1d48a8e86e70dcc3b8879f0756151a1b9c93b01fa400c549431986e6091454c919910a22a4c42683b3151e11041d4917d191e1dc454e879f0632103c3d081351536168c66b44fd81ee) (ReplayFast.packedGroup 6 0xd24150415787963522094cd4d1a9208e42b483ca823f004402e8667026a007c95284351b820c940f382e51b2a03ec0898657114612b45418d49095e2c2a00fc00d00ba04bc3e28735039e04d4008801f02522e1c2f685e90bd627543338dc1064a07ec0f781e705ca3f146ca83a70a3e1964292852704e6055c267830d020a11bc2428f5f211e135c208811f069221d46f389b084e70c94333924d07120d3411b8239211e0bcc1788c5919f606ac065860082af0b9408b80ef01e20cf41a682f1134e12a40d48d4d02ae15c469f4129a54a0c941728167022612a200fc66713060d2449681290892290c00f8a40839f2ecc0084157964e118458a4135826a291c02e8011105e199c5d989b70692255c19292a51b820b9445c81fb03de03ec0898b2502ae37fc6fa8b43063213340bd83d11e8d04d6006805d025e291c5af801104e62c9409a89b7069220744ab41358f8a360c3e387a90cce073c5ad813516ba178c7b1925f069a135c19d82510b6a0f4c1608b3509c22d0a139c00d00ba04bc5238b5f002209cc4db834912ae0c6426b829117222d7218cc7c51b0637bc1a69085101a2d0a148d2a5117220bc333842d1686448c6ff8b4f01f63be48198d4105d109ce006805d025e1f146c187cd0d92291c5af882d1052199c008837704d2073c5ad813516ba178c7b1925f0c720d5431b413584be04d456641cf8f8a360c3e387a92256326c1a68f2716b904d62ef89c7067501760068135025e1f1c3cd81cf12c22d8c0088349138209cc006801116c6294409a812f00ba100c46187c50e6a19b440c8d950cb2379c59f4273869a0cec12f8b7102db2064806405d801a2cbc5ba8a510cda2d8c008805d1186048c0f3816d1f89073e008881d001a2dd495288c316c60176597849708c22c72008c011039e19b4148827315320d0c54f848f1c9a1f1c3d4805d069a0cec128825f024a2a72139c0110a0e09cc1a3912684e7073c008829104e60d446c485df0bd2178c1a28347122e2564566895a852300440068961068e2a8a0b9c4891675017672687c51b0636248958f630bbe2a6c5668a9c8023017400689d5002213340bd84490521004602e817313aa073c18c84d3022600442cb834306a62d241a88471090a1fec2708b3a80230c6479981e7022601744ea81cf0cda004419f8a9e802305cc18c8f3303ce044c172805d13aa073c336801116920cfe7e283a706a63462008ce4d0f8a360c88484e1167639343e287351b061f1c3cd81e7022619b484e8fc5002236541d3851f0cb234646e6823d089a08148ff8b36863301740b983190b2e3dac5a481571bea007c59d431980ba05cc0e78e4d06322a5400f8a92863339343e28d830f8e1e6c4ea916b0bbe0c645a48b2b067e0ba40f3900d16da1074119c09b04650cfe07d81071eca22fa18cc7c51b0645ac2ef83510cda42747b18319168a2d1c566834513650c6633683510f8a360c7b1916b0bbe44244ea84e1068a26c404d8b3904673d240bc84b480bb05cc0e78a9906a2275411984d3022611245a1831900ba1fea18cc4e1166908ce0b981cf15322d7c00689d5164a0c645a184cd02f642147ae823303720e4421685e316b90c661a2840d136d05ce0e7866d001a2d8c09a817309a62dd44ea81131e66079c7e283a706a611d20b9cb2f025e1f1c4ea8173169a13340bd8291a10a087c7ae8233037210b40de41738eda1e6c2218b1d02e60ea407d829086030d1c496421f82f642141c681b91eb9073e0068a51149a291c23c8667144a0d144c181cf06f2087a0e7c5df0bd2178c5248acd149504a651f8a4d025228f40e783a9020e139417442a1a34a253a14cc3e10b8d09fe14984db09c22cca12cc19506a5095e089819506a6438a129c35308e108ce0d48107032107c640887dc839f28fc24b888e82cf3fec1198f7282af376c6ec414788f2291a09ac00d16c6059c5ba412f8d1639348bb4129947e29342308a3c823f25844af895312a213843ec41118c2e18640614015807238fa006c015097e00ec00640c9936e0d244ab40a9878212142ba404f810e073a006c00d009e0444460400d801a013c0888896801b04bc08f804f002a00340548129091d02a64ea8015001a176412c800b01520434174903103ce07c418683471c8e032449689590cda19fc8c68d9481530d1c054412f809e044445c412989a604ba08fc015001a133c844811f086e123a08fc015001a133c844804f028d02a600a800d0252219a046c49d023d01761a991ce809f017402783471541013e02e81390152003409a8a970386126454b84ab152604ec04684d7152a45fc2658299009d04d61a3805c81530034267805d03060054844848e80bb017409c8015001a04a44af8957127602a41808955026a24b46cc83450f9e245c3ca85d920e6254c7c48950826b04d4340858f0b26256418a860b2076380410e858703720c3c20f8ec4826b1a3c3e78ad522fd04a62698f592112054a02ec015001a133c844848f002a003426790890aea12141e08fc8802b00ec02e87ed0029013e44b8a930f4204d42414015801a37ac00a8a9906862a84027893b1006201c02e800d112e04a454b81c309320a1c3478d0b19ee0d243e7823d048608c437c879505d233c4677851101f60a3c1df81488253225c26781570d3e2a4c54a8a1d088a)) (q (ReplayFast.packedGroup 6 0x12064c01306c203241b984d123f6003413a82fd1ed61dbc0548593136e2d8c54c85ef072212141df8575164902a626891fb16b622ec05481bd092e2c9a1b9c0c900260d840a9427393720d1454d40c98192004c1b08e03091d0326009836104e6164c0644361812e163c124c5d9196e07dc1688d790512092c124832b0e7d021e335866d14dd0006043800085fb025c5238593149109d6009827516b909be04b8a490b2a293206dcb270b2a2caa009c01304de01941378013012e1a1c2c78d870016007c2ec8f6913aa13cc1688cb703ee0a2412e902b0e7e0c340f1824b0956198c2be82a30c9e036c237426f8026025c343826f003e48b424780970d0e09bc701801e8597134c08989d91e6611c4227837284df3954009826f059612142ba83ca85971dbc1e581bd1f9109be0a983ca84271e7428c40df83fa037a07ecc0309b22f92009c0130012004c0fe80fd0d0e004c2c7925321021a740a981c7a47e0ba406291d902f605dc0838edf0cfe12a428e8e870a2d03f60e3848e800303f400041dd80a6045a0e3ce03002504ee19d8dc7036212da069c0bd06c61f8a009c00d012e1a1c00f8687002606a42798687035209bc4f48f1909121eb2009c097042617640098b63166a291c09d8a9906a21fec2708b43068e418c4ab40138426176404b89d50b1e0b2c0ee8013165e0d845484013812e0bf40698b3f0d1a1f1c3b680131639034e4ea809704260b2c0ee82fd09e61a343e28d83038e060c10f90c704fe442454980d3152d071e34687c70eda0f7c27d8013038d0f7e549893b07ea225a1b0c3910bbe394a0eeca51147e290427981f705d2223c07d81dd1eca24b410f8a4285972ecc109c9d507be26dc1a489571f92054c343826f0952084c7b983610ef20b2c23f436182a60e1c7b9821306c20d8c23f43df837a0f2e3b7848e85a70a240758650827717642c78f3b02760b4a1dfc497068a225a1d6d24113f50e3e27182e8870302c410d859a82bf057c1c2437f88e60f7c26784aa86f316544de4371938a280219fd0dd117d0c8e05982de81e303c408b404d809a01440cb42f98b2a2a6a04bc1ab012d058e2ed8162839f051c7a641c580be4a9a0b6c03310be05b20d5c1fd132905b66508c5f19c22b2c674412d825a0db4184413b869a0e048f288a0823f3154657814519ed04662318a90812f046422c811f012e0464267816d06464224070411f812e04640b6811f027606ac2c98b37117612441e041ab899e042424e83ff0a3a422446e819681c303840e74135826a21c45cb416182c22e6424888d282c3125c24488e282330c8c08c8a99013a3f1a08cc16d012e0c8c08f859315362c9c59b84890232134418a92a705c63d6407d81e716ca17d458a413b823e164c1918a9b02330d1c4ac4097801a025c22c837903560274070c347068a247a04bc1ab169e06ac04b80e1120a2ef45f28d810f8e4a9c3b689c881c3025c0d58801038a04ec07088d102322e5a070c6870356071440080970276129c07088e103920c5467b413b86462afc56780e1862a038204bc097220e06ac1918af9068e25e204bc1ab100207141b88097172e04ec84d86b10f8a0d340b0837e8277137409d8964812f441c0e281ab068e025c4b440e18882137433482e501f614247bb87df0ed60be43bb80e0812f1374220833f012d0dfe8428ba486f306ac1b8c32315310d9647c849311a107160d5811f06460274507413b838a04ea1aac34712d50d0e1a489a28357047c2c98835064605b43168a9b16a22dac4188667068622ec24c81c9068e37d44ac87c50f9e1f446c186f90f2a1d0c7aa8b4520da421407d834d029e052435387fb06fe0d1454481ab09be220a1a1c11f0b262d441b88df50f9e1e5408f859316a20c8c54d8b3709ba28248838958867f156c79e4323864605b218dc3ad17e90c66098830e86030e9c6e542f786d60db4061413185ee443c09842ffa112476a0a3c115028d0bce69b847085471a7432542a18c9e3684125429193ee2cba116c501206506be0d784890922236a0e7c943069226820b6c687023e001208cc4dd02310586270866b1b061ddc83c855b05fd051e0828030826b124424488d0823f0c5408f412f86ce04c2092c35f0636463a063c68106de031c116411f85c607ec4ea858f0d060874187910f06b6078c77189ea814707ec051409789ba1234366405d868e24b44aa91e312a1013e1808a24803f007c0a381350022017419282e51b8207ec5d98597137a2c6459d811f0806044c45f8e2f12ba025c027411f8b2e37640b08a78803f003409787c70f3604d4008801f023e05b45b6411f803e003402e812f0f8e073c09a86670022047c14882a10f8a360c3e387a9024a3e1c7b1429189a62aca08fc79b023e0a4409181e7201a0a864dd834912b50a4608f81579b820c940fd8dc705ca04a60778116823f4a940de8b910ff1007e006805d025e1f143bb87c70f36073c09a8011003e29344de811f1656100c45f812909a63ccc089844903ce2d242a383a708ee2cec24282a2823f047c24b88bf254a04a61a4895c823f199c2638b18803f01740e781350022007c21a811f13aa370419281fb03de079c723815708060c3413984ab062204a2139c959069226e20abcdc1064a128c5c385df02ae353413983f682af08e40ab838f04e7) (ReplayFast.packedGroup 6 0x11fc35540eb891e04940ee80eb03d3169412440eb83ba0b442ec8269024a021c00986890f8e1ea434381f7196e09446bc82890e7e07a423f84ab01d60d840fa800d03f107d66758cf119de312c1478fe721824282075c1dd03ee0b44343847f024a32dc6bc81e904a2021c009868901d607d20fcc529213e21ba075c5290bb20a2400986890f8e1ea42d985df0c9a03ac17441f58bb200343e28d830f9a07d41a3835515e22ba44528afd14fa0a1c3518e4883eb25cc4bd896b23c625120f4c5d905121cfc316826908fe12ac1468ceb19e233bc625828f1fce033484641dd88ee002e0fc800b1e9a11b4709400ba056002c07a41cfa042176c2a781f3039d0506156814083b3275411941c7991a10b20cac493051505860ca82ca829f00345b1414b93aa15720a0c0830a95024e2ea8092825f05845f440f5a04203d2092c09b024a04bc242809b01ce0c94796813b881608dc171412f81ce026c95280e70136100c192801317660b8c1728e03080e079c07d86890f8e1db4097845f038e0d244dd412f88ae0f7c72f834913d9047610e830f05ca03b4097830a823738bc17240e781ce026c192868705ca046c0a98113089d046e04d80e702ae0c9417282e31b8e034c07984cb1c061a7c3b785dc81cf2ecc04dc0e70041019e2ce92528043008409d857280bb21941a48872808324ac1a48980804304ec48581f705d203ec4ea809d001209a409d80130d1e1f1c3e2879b0eda1e043d4805d0306019409380212426112412b86c3206a40342918715008207a40eb81d91e26196c1e9843f0f1e198c32083730cfe0f9a010c09d00ba019400981f70d1e1f3c3ca86f90f8e1db417480fb001204ec01080671cbe23445d781dd14bd019e4ea88e117b21114536402183ee0ba44ea805d024e0fcc09d8687013a0194253809b00260b8c34787cf0f2a1f1c3b6879b1c5e03ec010866b1cbe018481a806714ba22440e4843d1f12135c1c68a5a80cf1a3c3e3876d1cbe1f146c1878100ce233c8f188db0cfe0f6c4668d671aee0fb446240678d1e1f3c37c81210142052c671837d00ce090c0a0406180262ec453081dd11a900860fb82e913aa017404e80650136004c34787cf0f2a1f1c3b680fb02762ce40108a6b14b2224c18f8a1900c229a2010c1f70d1e1f1c3cd90350f523c8480682e913aa049c1f9805f07160274032876d01f600843549005087e198c33f821f1661008633680410d1e1f3c3ca86f90f8a1cd45ca88471196072421e85110292053c0678401023a046c01086bd0d820d3c0ec82f080bb004c0fb868f0f8e1db417480fb013a04ec02e81f51526397c49f8abd1452226c0e180a084af2bac5618f7715a507d63b6834709f6397c4b1893110d207760e480a0838f259c72f896c80bb04ec009805d03ee0ba404e8e2f00121a1c0ee8687038d077625587a119c50176009813b13aa07dc00583bf2056078c347809d00b9071e2d0801e80bb198c33f83470f8a360c02e896082770b4c09d84850ffe095c247413b86a60b4c00986870276077426881bd03ea0d9490986890f8e1db43c081c7155a2afc22480fb05d2371c836816f248246aa1b2c2d306a604ec0ee81bd03ea134434383450602071e2ce852b03fa071c94d4301837a27744e5898f13da2b1428487c70f061db472f80fb05d2371c836816f075907d6009830124262bcc5618ad303ea1a22180c345132227c450889e1158a07d62ce852b0f8e4a6c3b6830083bb0d4c0098479076e03842ce852b03fa07d494d82e906ca07721dbc483076e484c263848d93360d2449f43b78a7a0d141a3891d21aa44dc48d43538d06087418a830b061e04c61b681308277133c4ea82d3091a0d4c799811303fa07ec6e382e51a3205e411e8223076e141414b813b1e4a161a246c2d3091d120e241893d06922662241c345068e246223cc479134a0d244a34479868a0d1c49142d383ee0ba423c85d90b420b4486382d288f3002423c447f8bb23da223cc09d08ef1a1c00f4475874a197c2c444739cee4722232c1a909523532227c4a9081903660f781fb05c20362129c19504a51136242851d217d103e195840e86b70c94227844d06b5093e166824e88b3491456043f3842e0fca030c4d700c1115e4ee834912c911160e4844488932b3c72f8abe888b143c0a484d702420e345cb9005179910de21d8e5e83eb07d400d441d826e130a207c55500560d6a206c32502cd0136026827b84f63e0a1f1c32b07c60b92205c32b249a3b1c0da8a8c87ef07ec7f243f384ba07921dfc3bf06190eee1dd8b9d092e239a1f8c2cd1e590f7e4b28e5f12d10f2e52f848914d90d561aa8ad0877f09742054391867a0cec0bb825b018505f60be84c486f3483c7ae41ff83fe042c1744373954a2b0a043c669010d01ae03584db17b509d6137827486cb07f48ec80ef05d10d0e1a18921068a25121a1c34706850d86519834712710cfe739836485fb06e41c242538226094a17cc2e303de017c172426f868e09ba13ac94b069226aa137c3451251063e17180db031e371a06dc7e305c503261b1833a80271a1c4ea858f00260324002826f0cda09d42ed81f320c215446d3832b0a5e0e9c19f8f4d01f6051c06d8497228509d600980c90d0e001413a859506f20d147018a9e84eb26e45b38275068a0be213ac6871c06)))) (q (q (q (ReplayFast.packedGroup 6 0x18401f400b807e01b4014800b008602a2027ca29091228aa01fc04f0052002c09c801300c628c452a83cb068e1a3c49b87c7020e1e6c3b6878120da00fa031c04f0052002c009808700c619ac010921280c700dc3458fc10f8e1e6c031807f068e0ea449740878016004c043852309763652031ca271be628a2027c06d001600a4031804f006d01fe514834705ea24c2036c0a100521a1c48680130d1e01b4014800b00fe28bc1a380df126901fe3e3876d014201b4014800b00fe00dc0468040814301b4014800b014202a605480368143002c0848f4d02a5021e04d808680db01fc0148013014201b401b40a181420d1c49a892f126e065449840a1945e289c5188195145101fe0a982f5001500fe03f8a5f007e29d203fc817201900a603f8029014211e2066c4890133420c04c403f8886401485e924107aa12cc01f80e9034e05c407f40a9821a3d32014c07f014239d401440a19ed6002a01cc549007200c204fc32b1e5d026604f8e5e805300a403f848e811b08040ff82e901f604048a083a701e901fe279800a80db002c031c10d0656407a027cffb011900a600580df0051010e7fd84d1045e042424e819703220ffc7c683b102ca0c340218ddf03e500a633680130d161f1c3c0879b0052002c02784d1045e042424e9025087e06441ff816f074e40d456e8d8f155900a600580df0051018606f800a8053004c336802910fa1a243e3804f95321db42738a90805335d454b800b002600a4501804e8053002c030866d00261a243e3878109a604245498a99151e2a8c26e80291a622a52030c4d3002600348fd804f8cda1a243e787950f9a1b240c181391006201c54f8a8f24e6399406890f70c7a06845f685e71c3901060a68a2880430d1c499400b801601043ff8020808300842428049091e002e020800b009e0e5a020c8970017002c0108497009e0914005881b0041002e0058061099e0102030c0210932013c16a802109322a5a027c687004212140d4804989a6094a020d08908ed00e60bc83331eb900de0fc8040804f07f4505852f0bae16946d383b505d100860138a4b004e00844e88021006e009c04c8a9d110a07f40098687024212a408f81450b4a090c4dd8b6d05d20ae47178cc2804300dc0fe80130042021c01386890f8e1db404c85db009e00e456982e901f640145e89063009100e604c8027006e07f434384a9117a09a40098121023e051412182470462081c6238cbd1986330406680391fce1c44368806c809f004c46a8ac317360ba407d806101420704428896680930d1c4b640378132009c0108013010e1a243e3879b006e01240278479037a44ca027c0130d121f1c3b688a715a62bcc1fa81bd128d01260098bb911aa2b0c5cd8bbf1ef2079c0de82e912ce03ec2454037804e2ce404c802700422ca400980870d121f1c0fb876d086d009e04c801301aa009c01080870d121f1c3b6803703fa01240dd8a3e809300dc0098021010e1a243e387a9004e176c0f48a49149a012491482b504a237f201bc0130042021c34487c7004e11dc0318037009d018e2ec82d1149200345238a810bde294201bc1bd148d009e06a801300fe00840138345137221d44d880371379009e05485db00c619b40138da7074e027c8a1402781aa0d1c031807f004202a40138ac50f8e1db483085db03fa090c1418251086e25bc15b8354804f19b40fe808f20c2090c013408fa042176c0eb4027804e058c04780f5074e10ec8a140a988ee01fe03180d5158a1f1c3b6809900fe02a42d281fd09620e9c0758347068a372c48e40eb8bae155a054c07f091e080c03fc02101aa2b1412485a500fe0d1c3e28d830f8e1ea400689611936256203fc1f7004209242d2807f00c62b143e3876d001a087c17480fb1cbe4014598406381aa2b143e686c90f8e1ea43cd80990d0e12a4009802103da03ac0548121023e051411e8247048608c42d581d513c60d1403189de83ab09a42ed8dfd04a20754103cf8d1cf60cf20eaccbd1986330462381d5051e3f9c066870f0e26387c397820d056e0afa0f6c0d5013207b402d81ed115207b4101c0d501320d1418041ed8042035404c82490b4a09142ec8ac50f8a360c4288b1f1646478c0068b2e80c7018c4d741bb868a0ba42178988829b0d1c49840eb973a2e642948063056e01244eb8251056a37f45bc85db07fa40d45cb40a991a6235c2948063056e012443c8251056a37f446285db07fa40d4468405b868e0d1448d403782422b143e786f90f9a1b243d1866d0a5202a40758063056e178402484150ace0aec02d82070e5209540dd87270142053436980371fc50356512809b1526225c04c921300261a1c2548121023e051411e81ed0b5614f454d92130d121f3436487a3153e03541748e2f197907b62d281ec828b338c72b8977196631840a28d0a83db1a243e28d830f8e1ea454d800d19362a8a08fc11f12ee07b20f5c5d703af080c29f40d58a5202a415b85e1009210540eb826b01aa0af484581ea823f07b4717811e83f30d1c1a289148173096405c41f5868e0d1443140eb8a5217c41de8564815314a42f98208813303ac092809909a6021c00986890f8a360c3e387a90d0e0964089922d08e211dc25581bd01522d7464d814e83bb08f4174409981d61a1c0ee809908ed077626982590226) (ReplayFast.packedGroup 6 0x10c02a8029006a032c4ea835b012214e4020803b10b9010629c83a50806033c1e380c300821a7423784ab05fa1462020c0411df9032e20180bba2b60d7c045c9c50611018e0fb824e80ab010c01480350806061c0bf869520364a7c18e8ef700aa034434f81e703f607bc32f865d203a046c172808b0122041416382d700c616f41ee80c90185018e1d28ebf0822032c55b88bf117622e405d88c280870b8c0318035080607dc0fe804301a901c66da807081a303fc34d40558d3611ac172402985c61dbc014404f905e20f4422878d106d00a601a8029176607f42678ab2808716ac11380d080530b8c3b7803508060154021802903fa00142d5804e80ab2ecc01a840301ce010c34c80cc808700d420184ab00531a1c01a8377008600a2027c00d062218846b98055009d03fe23482e481d313dc06fc85f1aa100d619282e3006a0c947ff40d389ee034a01ac035030901be0d4837a806b0c94171806f006a12a406f81fd05b20c940288033014b11dc46040358ce607ec037832504720b9408b802d079a03bc0fe803524f60ecc77b89d5044238a40f781e7059a0b5c16c8051101e0d8c286834106ba042405280e908360fbc58e8b19162a02ec58940e9956e03a407f83ef028203da084c23900de0c9493d82e503f6045c0778035101e275416b82d9059a19cc77b802d0a1a0d741e6869b044201441e18417014a2adc07b80e881ff2c7458784e1161903de03b8b83033503a65b58b3709c22d1206fc239044207f416c832500de0c7406884a903520c12037c32505c61dbc0378f2c81170c7433980a080df07f403781f701160352067c43918121ed420b858681170c9492140719fc2173a037ce2905ae03dc0fe83f702720c9401a8673229201bc34a869b13aa197c32e840f05ca057c0aa843501be0ecc1c585ad074a0f3c75f8fe107f6171c2e7869d0672130406580e918ae022c067807081d32424074408b9ac235b46828ce719be022c64f40f7864a1ef2074c6cf0e8a0f646a340df87ba1432020c0411fc1035623b80cc81a7032c6a540998b92172c04283e4811b22e445888af1a5622d2020d1fd0af63b8a017c02f079100d63b7803500820c940ad8047808e0b8a020c0df006b2ecc0ab832505c600d4192924d05ca04040ad83f103fa3714921840b01a6371c14f814b01d237e40794035864a0b8c01a808d0132128c06a81fd07d6010204cc0d5064a00d48a4869b01320cba07acc0b150d035619282e306ee00d40fe80d5005103ae11f8d4c80830c946a6401d805a007408b40138026353201ac041006a037e19382e3064e3ffa01ac32705c607f419380352486102a01ac1f7006a079c09280df08ed03a62ee851481bf1a1c251924d069a12145e585dd0d3e132400980551c0a02a206ac687024a16aa01ac37700690346341830b06ce1a0c18c40cd92be0d244df40cb84fe0a4c1cf8b5881530034597814f163a34ac5a640a590ce0d2443a4055a1c20152050c24d03320e0a034c04700ea0454175404388060ca403484851f16061c34b869b1b5e046c33d80430c4208fc05290e118b6333c0a188c3116622dc26e847d1aa63afc6a140698652100c03480a10d2e36bc33d86211a9e4384052cb5516ea22fc4ae81c3229e33f2034c49b0085015e02b806881432ecc94f832905ca11a45594091828e0b9201ac035008101fe4608b3d0236077c52740798d060472030cb9f0242299202ad14f16e900d619380350712493415a834d00de01e403f8b77167a2dcc2f1867105ca083c212851d0a360154030407f864e0e245e5813a80f300d4037924d069a0c9c242807924a22ddc59e8b2d0bc619c422082e503e21a9a03ccb7300df0c9c1c48a53094204ea01ac327006a4534251925116e62ddc59e8b570bc613746a78d4b140a108a01ac327006a061c6d7820b03ce01bc5aa8b5112aa2d6405d8b4f04020d244da406f864e00d40c382e51b5e082c310869b00de43846a7810b064e0cc40fb8239012205d41c38dc5039501be193820b1b5e2dd4595914f24ea353a01ac673006901a65ef8c2309c201a202bc3d700f201a201ad2510c4200d440a83270272048c172815d02aa0e2467e8c5b199e38a4065819d193a307c0e840358c420c9c09c832f05c603ec0ae815502be0e241a690db1c52088419c823900fe43846aa8ccf1a2a349467e8c5b193a06740ed829500ae00d403783fb079e350a03fcb7516763dd4595405185c60b940288db080c3436c17140298052018403f8b6f090a0c9c6fb81871ffe102a046cb391652121c5a9407f811a25f4279807e811b100c193808d1dee1a6c25082e5013303ec0af834d16722ca45b88f7516a50236046832705ca042c0c38139066203dc11c8227047e07bc0488d27070e344c62a8c991c6a475c691408d864e128494f8b5316722ca40068b711ef603ec197408781660f3a036c32900d90186014806112fa2ecc03fc34914350186194806100db1a6c031c7bd030d01865d9832900820b94234869f253e1772027d0df16e1010e19486970cbe061c34d84cf1ece1a7c2a68bb30bb901065d98156805300a4580403f8b22148405240378cf60cb48fb402981ee11e2010c7790a021834443400b801600a4525400b8086002c01f8029002600dc020804f004219ac066404fa426013c04c8a2a8087)) (q (ReplayFast.packedGroup 6 0x163420f84130a3101360058426808f03f44874045a55e249c1a389a8806b0ba40f3804c805300a4007832b065a00d4008c00f065a004c008404393aa051c1c74029801e0cb419580288077263402e4029a17e12b401440358956012200fc1fd0b3a43c2007c01301be003c268801f1eb242240c784d105c60b2405881ef1ed63bcc02380f50b52191c1d540338216225448983511155007e17180df001e07f47b6845b05ca037c7b78e2f0026003c4ea82f909a2140c09c801f008600ec3c28133006a10e4116401f81be0b9408182e303f627541f282f90272007c7b78013001e07f40f38f6d1de613441a6833b04c6011442880d1008616f41d9806b0b1e00cc0378ebf19521462037c3b3074a197c34b8485011901ae34a81b30cbe0b7c04383a48067003c06f84d11ede0b940218e2f0066121477982e303fa0ecc1a6833d0312079c2c7806b0a262adc03b80a880d7134481983ef09ae2c3c5868a3d05562c2a022c0df1ede0b8c0fe8ef3003e12a40374043808e01141094041868a1f2201bc0c11882467200fc013006e3db400f8fcc8077060c19e81890075007e7978037003d00ee6298cf3198a3074648400f81be275477982e305ca0be47b68f6f03de07ec07d810302a638bc29c80430272003c2e880990b8e096c1e9839b07420aa4332803b039a1a142d480d50082192c3248485069a08dc212806b10be032c04488eb11b6378447b40cb919e37c4476406b81ee01ac55b403b8736004c2d09151232a161c25390bf11fa08941108375006621ec44b400f81be275417c8f6d02a60b8c0fe8f6f1de6003c01d80cb027213dc0d28106827305ec266845107c21312065c0df1ede3bcc01d8699217e0b8c0fe80288077037c7b7803a801f037c7b6815305ca3dbc1718ef3002608e411f8227094a06940658133001e071c0694133818245d2065ce2f0066032a090ca3b200a46aa08ec9d5067a0e440c480e281a30cf419d818b08a5010e06f8f6d1ede3bcc00980430272034408e8133008e048208ec4a50d31034606f8ef3008604e400985a301a23a54159917481a3037c77982e3044e08e41728f6f1c5e004c01d81a501a1010e06f8f6d02a6004c77982e303fa0b947b78e2f095a42fc0218607023a177c09d834d0f0a011c01988c11142230a09dc2e303de073406f8f6f1de642fc256801305ca38bc4ea839105b6034209cc0d51ede129202cc1fd00b104ce05880b30c51049629a8474824739040cb412183a618a419181b280db2dac5bb8593029d01ae035806c823f1a9c35291df10b6136c8b58a7e80b7016c07084830752492c231411d8c06183c0c740e787c20e92026c0e70099046e15c87ba80870ecc02141178b560014202410d8f4e0384241846100b7016c246410b921e241c669890282130da43e441079a9a015c6a540ff869a038413a87a717520d0a05bc661016e0c3207eca8b02422fba008c011084d03d612683810399039e0088aa1149e0d445bb40e580660172056c66f0159037e7b680ce81ab16a434d40438022010a068c44b10f6289202ec1f500b901de3518076819f004c24740cb90f6112c44640c983023d7205dc8e911fe23644818907119209b44874071a2be05aa02bc07100ad01fe85f84a709ee01fa042c085184102863cd910a80ab01545c64085976a2e14609803f183101fe0348d4a80f7037c03ccc5919f604fc666407180e201ac2c8917301f901ae0358c0509b22faa038c06d0b220c6a036c06b183501a644580e505f613645f94055978630c401f8c2a809f2fbc610807b1819013623b8b7316d22ddc5d48b608083054c19e818b1eb100064af8b1b165a230400089be80530ecc027401384ee0c940098029020e043c0ad8074806b06e427c4013805200d41948041009a4a7c009404d87121344175804d1df1004e014810f020600d4009804109360ecc194838507120a942688ffb0ede061c13d819303621a7c13e85dd07ca1ef434a901b0cbe0ce4038815b08f612541ee83a4808300a401a92a50652004c01dcef3094900d60098029064a4a9477984a8802701b40208029006a07f40208029006a05846e48055035200ec3b78ba321e204cc1928167002500ee0148055064a059c18880410b1e00d40b0854d17460bac07d803b118222c407a88b280770104014816100aa2e8c6e48133006500d601a82530765004e21a801300762302031c55305d214c4297805e8083380c020403b967a293c01d81e080ab041c1fc404f88ee010a020c029081a00a424092a503521dbc020804308ee025c1898d4c808710d420c40418ede00a424092a5035216ac192807908ee01fa01dcb73163610a45ab403589a60eca014c325005100b6186837e805300d4201802902b601a2014c76f05c627540218035008207bc014824d03fa018c02a809101aa00b4065856a80530b5c11081ef008201540218029006a02ec4ea8091005a0e4c027803b0d0a15aa027c58705ca04442368453019101061718043005200d40f381fb03de010404280a1049a08141588359009e2e9c082835b07ca198c065c30307050216021804100520ac403180551cd20352020c1ef008600a41588055006a088416382d7008202141ad80910a720f74061800d0196217405dc0350806088405d40cb801a273c16e80c880830b5c163822103de) (ReplayFast.packedGroup 6 0x7bc0fd8039074e0e647188395090a19942e385df003a281c00f87dd023e2dda00fc79b0a8a14847ed401d8d1a1f146c1801d1c8e2dac54d916b1491007634687c51b06053c8d58d7d13dd005606780030ba22144007832b065a42fc00a4019a00a118c1d48b80802b0064007832d019e004c05280030ba22144000832b006e12b41d980150bbe18247dc84731af2281c2768cd51a2e007407d82e90476317409e88c0803b118c7ed87710ed614843cf8d830a8201b42af811e80371a343e3876d08b2450c80280a08033003c00980cf000617444288001014a0cac00c80fb05d2079c00d8e4704e5006e04a814e80332a1434687c70eda02347ab8421228500560678003001e005417081fb047a08d415181230c9d005600185d10002003c4ea832d05d2031408180a907ca171c34283a08023476401280f28003004c007832b006e2754001832d002a002c0008183002209a40fb82d10bb2431c10f806505d20a240c484a7217e13dc0348d091a6633846748ecf0dfa0df41a540118002000c00980150b4200440a98a2d003218fc8198e6d210a008200cc0030b42004c00a80110b0e00040a984d1001e0cb472a800b065600641708007052e030200cc1530b0e45ec26889d505d23ccc09385850952197c28b878f0041000600185a113aa003c1958001003207dc16885d905120ba439f804b049615f41628577077e03c200cc013002a003c196800b0089000600185a100020b4415190888003005400185a113aa003c195832d002600442c3801f003a00047b484cf0bae01ac00d802f1eba00ec06480f3005600645ff802c80770b0427485130ade193a017c0bf005e009200dc4cf1ece0bcc72e40018006168400980150022161c005800f06560cb400d82e1232e0002012c0bd04ce39da00ec013002a004400185a113aa003c195832d003a12ac012823505460362012c00f06560cb4255801f000616842c38013002a002c4ea82e92056045401282c114c6483c20f856f054100962558311006e032427b8069015e347c6b78d711a12343c6708075053a01f420487d518bd0076009800f06560cb400185a1002a00442c38037217e12b400d82e1047600ea00dc2e90036007404483c8803f000c2d089ce802b003c00185a10c060abc4e7822905463d62001c015001e0cb4009801f0016000c5828c3b151630dc0db8c3322d614a43ee87a91faa4964058401581aa0052001c013003e002c007832d16ee007c009800f065a034406a800303fa03144ea82e90206158c03b80250086032c01a805e8087004c007832d000607f400f89d500ee034406282e90206158c06a8025001606dc310804301be07f406282e9020648b4009800b065a48fc1da80b3039a067c29d8393188a2dbc58d83d51695009600581b700c600942c78fd90166037e1a88aaa81ab000c0fe922d003e003c195832d00262f8403380090d3a48fc0a991d90112067c0bb84a90a02145a068c0770026007c005800f065a0ee2065c25d016102ce89587e10d92499c4df404380163f6a00ac00303fa0ba400f800f0656004c2ce80670012014c5108011075e40ac00a8467246a161c0598075008501de009801f0016003c1968aa0803f004c007832d010e032c7eb80cb000607f417480fb0026007c007832b150a2a7c03b891101a202949168c0f1bfe2f22068c34712fd01de009800300b207f4174852d00ee032c00f8a8521e2163c3458a9f0f8a360c043834500a6264c8b583470bbe24947a281030a75032e06883450026003c1968003003e016404381fd05d214b403b832b21e2163c06589be81a3004c007832d0656000c00f805903fa43c42c7808705d214b403b8aa10197014c542868b0f9a1b240658aa301a214ec7a285df24ce2702068c10304dd032e542868b0f8a360c3e686c901a2032c933916b1305034634587c70eda014c07d83a71c1a032c6c4834d067a03bc01883af10360462065c0530bbe17a47a2853b02060d0a058c1f705d2004c239834101620b0c14081891dd102a64ea800f00260b84087810300be0f9403b40a582f60de40e34095947646ac89189ee800f0ba40fd81ef13aa004c271854902f21e147ae8095000d02861d48b7e811b0cfc0904087802607dc12f80a5218501de0d18265042a11ca01ec7c70f4e03840508342806f270c7ae81b5067900ce29b83f28053002c5034015806e28148ac821105820322008c21b1baa11ca002c9d500be14cc0434003801e0cac196801300ee16ac0028003001618840db801105d232d40f3823b03ee371c01980a918c500460098077001e0cb40018011001606dc3108183000a16ac014850306560b840878e2f1a223434672801518c61cfc1208075194a34d43c2803d022d00d63428e308007000c009800f065a01dc01a40038022003c196807700260b84087810308ee210404681d92186097c1f285d5054e000a054c9c3027a3392052c2c308e501de05481f705d2004408983b30022004c0078029015201dc00580b909a20cac19689d5043e02945bb8a4f165a2d2c59e84e1055503060d481bd140d02a6007832d0026023623b8fcc8113030409991ae80870e4c00989d5008608ac0f183c903ca0984191824a810f085c0d1407793aa14cc0fb90c314e2097c1678e77022101be1968013084d01ae330865f066e))) (q (q (ReplayFast.packedGroup 6 0x400e808f001900e65d5806116f62f041ea85910bc2336c8e08ce4804f2eec5c48be3120630ac6138c0107aa400c29487710ed61e943bf85b72372490200ec01d0042008c08983150002009c01c84eb088e43ec87e90e7073900e6010802305c200a44ea8063074e044c8788027062a395c07d832b065a002c00983e90212010c01f88ab15f62ad45718b01007a00e2021cb8f1866011c50f8c0d178e30dc23183d50a521dc465d87630f4a09c201fcfb91fb63ef41a2846313a6286c01ec77107aa444a01dc2d1007500e656b9003158d00d60fe800c80470ba40fe801c8043007401080230052176c2a881cf1b4e197451140238046008200bc017160900a60ee8035007208f41218029007742242ec818d051100a619685ab03ba00e401a82430052058a01cc00b00dd00d6005832d00263f32018c00b008900be1a289d3142e279401f8a12805b002c066402180160cb4066401795ee202c57d8ab5007e2b1a005c013002e027400581f700420ba4015cf4903120372010c0170026027400581f70042024c02580dc8053063470940218046005e00b81ab002e07f4009800b18a214b487885d300b2383400082e3013e0ba41218231048e014c0d180211b92288476f853b10a23d1421a861b0d5e0472010c3af028d006e71890b4802f004c00e801b002e168404d86030ba20a1418b800f0d0608745db4017803a005c00d8ea50536008417181ef13aa07ec0f38097002600a47798de9061a00ac016848509e23d9c1d38fc2805b038434487c70f36117c7bc8b648057006c00b8021003a3a9417182e513aa07ec0f780291de600446f484cb061a0a6c0f380970d0e004c01684ab0d1211bc3e383a701c22f4c23c40298042005c00e82e303de00941728dc701de03ec00d8ea5012e1a1c0098029220e054c0cf818b003e0dac285844d037a00aa014c01d002e006c752802105c607bc01282e51b8e03bc4ea81fb0062079c04b8013025200448cb83d1076600a406b802f0c8e10cc21882f701860bfc1848151120100be6e380ef01ae146475f84bd09d20e9407c856f0cba193c4ed823f01c60bda014c29b0d0e453401480e0805b37a448540298d121f1c3b6879b08be3de45f38b8b22fa2efa010c02d004207ec0f780290036174400b809705da0074343803b005e3bcc05b919713aa0b940a38f69020a00d448584ab007a0db40758038807b022c19e40399d7203cc01c402f803a005c01680970d0e06a42548d4d005e0074010802d002608fc01e402f8d0e007400b8029004200b40d482e501f60a6c0f3801b0ba2025c0098851006e1a243e3879b0eda00bc046403d8d0e12a402880e4807700b401081fb03de00a400d85d1002e025c00e8227044a00ec05b89d505ca3da404881050a72198c183807901d200d62e884cb006a10441f0817d0c0e13fa01dc021044e00b400b8097003a1a1c232402d803a37a40108017220e465c0fd81ef0052006c00e8687005a040401d89d507c604b401e8607014e15bc0399071049900f61f2812d0ba200d404c85c704c60f74061856f078a453425180d2807700b4080802101f6005c0fd81ef003600741108227044a00ec303810113aa0f941f191070ba23d643288fe1076600f426a8515086601c417b833c807b0f44073403b83f627541f283e3044a089c110910703de006c2e8801d002600d432785c7084a0f4c1d08303067a01c4242805a807313dc0b640358132020c1f28299006100a600d8017003a3a92010c01d05c5006e00e801b1de6033a00dc01b002e007400980210d06087404d85331ba2004c04d821d0d0614cc47a830b069a468c0da8485012e1a1c051803513aa0b8c27183571dc6453414880290b1a199c2ef811104f202040d640358a660874341861522c63b8c1e481372299008600d801d0026008401a842b007100a60b98b2a8043008400d80130ffd008600b86810036121400e910701460084080802905cd00e634381af026a202c3e483bb023604ba01bc9d502720be201ac013002e441c247402d803a0b92014c12b13fe08940b4401b802e0074009801b00521a0c10e809b0a6637a46e84029803a006c17181e7002e3bcc04b80130051007e17181ef004a036c10c92208037005c00e801f220e006c341821d234604c4185401b802e007400f82e303de079c95380fb220e004c4ea81c5005a025c00d81bd033e00ae01587c70eda048200dc09702720a6c00d402f8a863de432b876d08ba1162016c681228e0dbc1b8402ba05e40dc6144029805219a41a14029807a1a22010c2e313aa031a00dc01b14760cd48d5401b8d1a1f1c3cd8f790035007e009810c803b0c5400b400593aa043c08183e505c219fc30a80051dc6458c1188582802f003400040158a7219fc30a8ee322c6089c2c14007888e05ec00b8662800708f411182ee8003000c000800703d2003c1968001000e021c009800b13aa005410f81f700060b442ec828905d2062419e834d003a32dc1288b7716de02b45b4401d98562e246138c2f13ce300200ac0070026021c007832d0099001e4ea8003019e001c0fe85a503d5001e0678001001e0cb400a8113017200d400340158006033c00a81530026003c196802907820cac0d44015819e0004009800f13aa000c19685d1014a214400a84d31e66044c05c804903ce) (ReplayFast.packedGroup 4 0x6401580111de60b8c0fe800b1eda0b9407d8f6b002600dc00b85d110a201fa00bc017008200ba00ec67d0d2a089c4c54011803200ac0078f6d0016004c00e801905c63db4008802b001e07f40f3800b0026011433e80ff13b5007619080448023008400c802b001e0b8c0fd89d500220b94011867d06ae040400e402180320b8c0fd81ef05ca002c7b680290199004600c82e31eda0b940fe81e70026008c015800f064219f400880ab01e603fc19e401180560064171802305ca07bc0fd8f6d002200a4007803509ee19f419081fd002601440108225044e01ec02b8ab700b900d6529801c8057006401a82e280532754082830d07ca198c8e586790001008e00c8f6d005900860078051061d007633e8051133d0066014831500020cac196800b0026008401180fb05c2395c089810f13aa007401e803f005600e401d90bf0176005c04281c9003100e6266844702f60d041d1825d07b5006685f80850176009c00c8b8f181a30dc1ea804e8033015401c80190eea1db437d87910292399452b403f803a0c54000802100461df44ea8103021e00a40a983e5007e17440ac80b50c0a273416d856d0c9100fe010801d0046002c196802905c200f4089832b217e03ec0098017005f00bc7ea403da1e2023c0a9401d8042008c18a82e10052)) (q (ReplayFast.packedGroup 3 0x19fc4ea8003001a049c087800502f6133400383db03de00cc20e8152800b003c000867f0006275400681270cc6040c089801b08aa0024002801102a500160078005002a0b8a008c00f13aa06fc428801103fa00542ee4011801e21444ea81bf05c6019c00285dc801b0004007802d001300240064003801e000433f89d505ca0ba40f781f7000608f41118dc7002205e4271856b1dc60e84092401180260ba40fb8030801f006400882e305ca3dac0818017005600740074017803200ac007800b1eda0b8c0fe801105ca040c07d81ef1ed63bcc00980211b8e054c0cf8025003e062c013801706d6142c22683c08043) (ReplayFast.packedGroup 1 0x26002c0078001013a0c54341821d23460b94076898b220e055434c80448003003c0008003065a43d2001c00f0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28677 : (runProg 6 (evenMask 217) (s28677,get4 s28677 0) p28677).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4493 := (m.poolC true [35, 50] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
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
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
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
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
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
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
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
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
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
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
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
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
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
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h64 h80 h84 h90 h93 h100 h102 h107 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s28677 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4338,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u90 Z908 90),Z5289,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u7 Z1986 7),Z5826,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2851⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4778,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1123 u94 94),Z5497,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2210,Z6898,Z2210,Z2210⟩,(R u121 Z3057 121)⟩,⟨⟨(R u90 Z469 90),Z4888,(R u90 Z469 90),(R u90 Z469 90)⟩,⟨Z1384,Z5648,Z1384,Z1384⟩,⟨(R Z2453 u107 107),(R Z7465 u80 80),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3445⟩,⟨⟨Z647,Z5209,Z647,Z647⟩,⟨Z1637,(R Z5730 u102 102),Z1637,Z1637⟩,Z2659,Z3735⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4474 u36 36) u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z997 84),Z5311,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u71 Z2022 71),Z5850,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2872⟩,⟨⟨(R u7 Z312 7),Z4831,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1158 71),(R (R Z5596 u36 36) u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2287,Z7031,Z2287,Z2287⟩,Z3211⟩,⟨⟨Z503,Z4932,Z503,Z503⟩,⟨(R u84 Z1429 84),(R (R Z5664 u36 36) u100 100),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u57 Z2509 57),Z7628,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3506⟩,⟨⟨(R u7 Z714 7),Z5241,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1703 65),(R Z5760 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u84 Z2699 84),Z3782⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4508 u36 36) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1013 84),(R (R (R Z5445 u36 36) u100 100) u107 107),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u57 Z2086 57),Z6744,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z2908⟩,⟨⟨(R u71 Z332 71),(R (R Z4847 u36 36) u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1207 u20 20),Z5612,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2344 u125 125),Z7223,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3319⟩,⟨⟨Z553,(R Z4982 u107 107),Z553,Z553⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R Z5680 u36 36) u100 100),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7752 u28 28),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3613⟩,⟨⟨Z770,(R (R Z5257 u36 36) u100 100),Z770,Z770⟩,⟨(R Z1788 u36 36),Z5781,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2758,Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4666,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u93 Z1060 93),Z5469,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6879,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z370 71),(R Z4870 u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u90 Z1328 90),Z5629,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2413,Z7287,Z2413,Z2413⟩,Z3384⟩,⟨⟨Z592,(R (R Z5001 u36 36) u100 100),Z592,Z592⟩,⟨(R u93 Z1581 93),(R (R Z5696 u36 36) u100 100),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2623,Z7809,Z2623,Z2623⟩,Z3672⟩,⟨⟨(R u65 Z849 65),Z5273,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1914,(R Z5800 u107 107),Z1914,Z1914⟩,Z2826,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4424 u36 36) u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z935,Z5294,Z935,Z935⟩,⟨(R u7 Z1993 7),Z5833,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2855⟩,⟨⟨Z268,Z4782,Z268,Z268⟩,⟨(R Z1128 u94 94),Z5505,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2245,Z6909,Z2245,Z2245⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨Z479,Z4898,Z479,Z479⟩,⟨(R Z1388 u89 89),Z5652,(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨Z2463,(R Z7483 u80 80),Z2463,Z2463⟩,Z3469⟩,⟨⟨Z683,(R Z5213 u107 107),Z683,Z683⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z5741 u102 102),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,Z2663,Z3754⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4489 u36 36) u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1001 84),Z5433,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z2044,Z5856,Z2044,Z2044⟩,Z2876⟩,⟨⟨(R u7 Z317 7),Z4835,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1167 71),(R Z5600 u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2292 u100 100) u107 107),Z7049,(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z519,Z4936,Z519,Z519⟩,⟨(R u90 Z1433 90),(R (R Z5668 u36 36) u100 100),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u57 Z2518 57),(R Z7696 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3524⟩,⟨⟨(R u7 Z722 7),Z5245,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1729,Z5765,Z1729,Z1729⟩,(R u84 Z2710 84),Z3803⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4573,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1018 84),(R (R Z5449 u36 36) u100 100),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u57 Z2100 57),(R (R Z6783 u28 28) u80 80),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R Z2925 u128 128)⟩,⟨⟨(R u7 Z337 7),(R Z4857 u102 102),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1215 84),Z5616,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u126 Z2377 126),(R Z7253 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3335⟩,⟨⟨(R Z569 u28 28),Z4988,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5684 u36 36) u100 100),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2598,(R Z7759 u28 28),Z2598,Z2598⟩,Z3633⟩,⟨⟨Z777,(R Z5261 u102 102),Z777,Z777⟩,⟨(R (R Z1813 u100 100) u107 107),Z5787,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,(R Z2767 u125 125),Z3860⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4741,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1076,(R Z5473 u107 107),Z1076,Z1076⟩,⟨Z2175,(R Z6886 u80 80),Z2175,Z2175⟩,(R u57 Z3020 57)⟩,⟨⟨(R u1 Z392 1),(R Z4874 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),Z5633,(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩,⟨Z2429,Z7392,Z2429,Z2429⟩,Z3390⟩,⟨⟨Z596,(R Z5023 u107 107),Z596,Z596⟩,⟨Z1586,(R (R Z5700 u36 36) u100 100),Z1586,Z1586⟩,⟨Z2640,Z7823,Z2640,Z2640⟩,Z3696⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R Z5277 u107 107),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R Z1922 u102 102),(R Z5809 u107 107),(R Z1922 u102 102),(R Z1922 u102 102)⟩,Z2830,(R (R Z4002 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4431,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z942 u20 20),Z5299,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u71 Z2007 71),Z5837,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2859⟩,⟨⟨Z294,Z4803,Z294,Z294⟩,⟨(R u7 Z1137 7),(R (R Z5588 u36 36) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2252,(R Z6992 u28 28),Z2252,Z2252⟩,Z3117⟩,⟨⟨Z484,Z4902,Z484,Z484⟩,⟨(R Z1393 u89 89),(R (R (R Z5656 u36 36) u100 100) u102 102),(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7566,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3489⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z5218,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u1 Z1672 1),(R Z5752 u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2667,Z3759⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4493 u36 36) u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1005 84),Z5437,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z2064,Z5864,Z2064,Z2064⟩,Z2885⟩,⟨⟨(R u71 Z321 71),(R (R Z4839 u36 36) u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1174 71),(R Z5604 u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2310,Z7158,Z2310,Z2310⟩,Z3256⟩,⟨⟨(R Z541 u107 107),Z4956,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u84 Z1437 84),(R (R (R Z5672 u36 36) u100 100) u107 107),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u121 Z2542 121),Z7723,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3550⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5249 u36 36) u100 100) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1758,Z5770,Z1758,Z1758⟩,(R (R Z2740 u54 54) u61 61),Z3823⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4622,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1023,(R (R Z5453 u36 36) u100 100),Z1023,Z1023⟩,⟨(R u121 Z2126 121),Z6835,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z2930 u128 128)⟩,⟨⟨(R u7 Z342 7),Z4862,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1221 84),(R Z5620 u107 107),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u126 Z2390 126),Z7266,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3352⟩,⟨⟨Z574,(R (R (R Z4993 u36 36) u100 100) u107 107),Z574,Z574⟩,⟨Z1560,(R (R Z5688 u36 36) u100 100),Z1560,Z1560⟩,⟨(R Z2608 u122 122),(R Z7766 u28 28),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3645⟩,⟨⟨Z783,(R Z5265 u102 102),Z783,Z783⟩,⟨(R Z1817 u107 107),(R Z5792 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u126 Z2800 126),Z3864⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4769,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1082,(R Z5477 u107 107),Z1082,Z1082⟩,⟨(R Z2185 u122 122),Z6890,(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u65 Z422 65),Z4878,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1363 u28 28),Z5638,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2437,(R Z7440 u80 80),Z2437,Z2437⟩,Z3425⟩,⟨⟨(R Z620 u29 29),Z5031,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u93 Z1594 93),(R (R Z5704 u36 36) u100 100),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2647,Z7850,Z2647,Z2647⟩,Z3712⟩,⟨⟨(R u90 Z895 90),(R Z5281 u107 107),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1931,(R Z5815 u107 107),Z1931,Z1931⟩,Z2837,(R (R Z4076 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4461,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z948 84),Z5307,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u71 Z2016 71),Z5845,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2864⟩,⟨⟨(R u7 Z304 7),(R Z4827 u102 102),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1145 7),(R (R Z5592 u36 36) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2261,(R Z6997 u28 28),Z2261,Z2261⟩,(R Z3121 u122 122)⟩,⟨⟨Z493,(R Z4926 u102 102),Z493,Z493⟩,⟨(R u90 Z1424 90),(R (R (R Z5660 u36 36) u100 100) u102 102),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R (R Z2504 u80 80) u128 128),Z7612,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z3500⟩,⟨⟨Z705,(R Z5236 u102 102),Z705,Z705⟩,⟨(R u65 Z1695 65),(R Z5756 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2689 u20 20) u36 36),Z3775⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4498 u36 36) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1009 84),Z5441,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R (R Z2079 u100 100) u102 102),Z5871,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨(R u71 Z328 71),(R (R Z4843 u36 36) u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1197,(R Z5608 u107 107),Z1197,Z1197⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7198 u80 80),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z546,Z4961,Z546,Z546⟩,⟨(R u93 Z1487 93),(R (R (R Z5676 u36 36) u100 100) u107 107),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u121 Z2550 121),(R Z7742 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3602⟩,⟨⟨(R u71 Z751 71),(R (R Z5253 u36 36) u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1764 u100 100) u102 102),Z5775,(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,Z2748,Z3827⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4638,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1049 u29 29),(R Z5464 u107 107),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2145,(R Z6846 u28 28),Z2145,Z2145⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z363 71),Z4866,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1226 84),(R Z5624 u107 107),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2402,Z7278,Z2402,Z2402⟩,Z3359⟩,⟨⟨Z581,(R (R Z4997 u36 36) u100 100),Z581,Z581⟩,⟨(R Z1574 u29 29),(R (R Z5692 u36 36) u100 100),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2613,Z7797,Z2613,Z2613⟩,Z3661⟩,⟨⟨(R u1 Z819 1),Z5269,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1894,(R Z5796 u107 107),Z1894,Z1894⟩,(R u126 Z2813 126),Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4774,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1103,Z5486,Z1103,Z1103⟩,⟨Z2194,Z6894,Z2194,Z2194⟩,(R u121 Z3045 121)⟩,⟨⟨(R Z436 u89 89),Z4883,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨Z1374,Z5642,Z1374,Z1374⟩,⟨(R Z2449 u107 107),(R (R Z7450 u28 28) u80 80),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3437⟩,⟨⟨(R u93 Z631 93),Z5046,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u30 Z1608 30),(R (R Z5708 u102 102) u107 107),(R u30 Z1608 30),(R u30 Z1608 30)⟩,Z2655,Z3718⟩,⟨⟨(R u84 Z903 84),Z5285,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5819,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z2847,Z4222⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4421 u36 36) u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u90 Z910 90),Z5290,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u7 Z1987 7),Z5827,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2852⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4779,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1124 u94 94),Z5498,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2212,Z6899,Z2212,Z2212⟩,(R u121 Z3059 121)⟩,⟨⟨(R u90 Z472 90),Z4892,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1385,Z5649,Z1385,Z1385⟩,⟨Z2454,(R Z7470 u80 80),Z2454,Z2454⟩,Z3446⟩,⟨⟨Z652,(R (R Z5210 u36 36) u100 100),Z652,Z652⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5731 u102 102),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,Z2660,Z3737⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4478 u36 36) u100 100) u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z998 84),Z5312,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u71 Z2023 71),Z5851,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2873⟩,⟨⟨(R u7 Z314 7),Z4832,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1161 71),(R (R Z5597 u36 36) u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2289 u100 100) u107 107),Z7032,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,Z3231⟩,⟨⟨Z514,Z4933,Z514,Z514⟩,⟨Z1430,(R (R Z5665 u36 36) u100 100),Z1430,Z1430⟩,⟨(R u57 Z2512 57),(R Z7648 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3517⟩,⟨⟨(R u7 Z716 7),Z5242,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1704 65),Z5761,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u84 Z2701 84),Z3784⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4510 u36 36) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1014 84),(R (R Z5446 u36 36) u100 100),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u57 Z2089 57),Z6753,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z2910⟩,⟨⟨(R u71 Z333 71),(R (R Z4848 u36 36) u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u84 Z1209 84),Z5613,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2345 u125 125),Z7244,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3321⟩,⟨⟨Z555,Z4985,Z555,Z555⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R Z5681 u36 36) u100 100),(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7753 u28 28),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3619⟩,⟨⟨Z771,(R Z5258 u102 102),Z771,Z771⟩,⟨(R Z1790 u36 36),Z5784,(R Z1790 u36 36),(R Z1790 u36 36)⟩,Z2761,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4734,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u93 Z1064 93),Z5470,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6883,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩,⟨⟨(R Z386 u80 80),(R Z4871 u107 107),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),Z5630,(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,⟨Z2415,Z7288,Z2415,Z2415⟩,Z3385⟩,⟨⟨(R Z593 u80 80),Z5014,(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R u93 Z1582 93),(R (R Z5697 u36 36) u100 100),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2632,Z7812,Z2632,Z2632⟩,Z3675⟩,⟨⟨(R u65 Z856 65),Z5274,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1919 u102 102),(R Z5805 u107 107),(R Z1919 u102 102),(R Z1919 u102 102)⟩,Z2827,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4426 u102 102),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z938 u20 20),Z5296,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1995 7),Z5834,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2856⟩,⟨⟨Z269,Z4783,Z269,Z269⟩,⟨Z1129,Z5506,Z1129,Z1129⟩,⟨Z2246,Z6911,Z2246,Z2246⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u90 Z480 90),Z4899,(R u90 Z480 90),(R u90 Z480 90)⟩,⟨(R Z1389 u89 89),(R (R (R Z5653 u36 36) u100 100) u102 102),(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨Z2472,(R Z7484 u80 80),Z2472,Z2472⟩,Z3471⟩,⟨⟨Z685,Z5214,Z685,Z685⟩,⟨Z1659,(R Z5743 u102 102),Z1659,Z1659⟩,Z2664,Z3756⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4490 u36 36) u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1002 84),(R Z5434 u107 107),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z2052 u36 36),Z5858,(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z2877⟩,⟨⟨(R u71 Z318 71),Z4836,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1169 71),(R Z5601 u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2293 u100 100) u107 107),(R (R Z7072 u28 28) u80 80),(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z522,Z4953,Z522,Z522⟩,⟨(R u90 (R u84 Z1434 84) 90),(R (R Z5669 u36 36) u100 100),(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨(R u121 Z2535 121),Z7708,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3545⟩,⟨⟨(R u7 Z723 7),Z5246,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1734 u36 36),Z5766,(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R Z2713 u100 100),Z3805⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4575,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1019 84),(R (R Z5450 u36 36) u100 100),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u121 Z2115 121),(R Z6789 u80 80),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R Z2926 u128 128)⟩,⟨⟨(R u7 Z339 7),(R Z4859 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1217,(R Z5617 u107 107),Z1217,Z1217⟩,⟨(R u126 Z2380 126),(R Z7254 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3337⟩,⟨⟨(R Z570 u28 28),Z4990,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u30 (R (R Z1521 u26 26) u29 29) 30),(R (R Z5685 u36 36) u100 100),(R u30 (R (R Z1521 u26 26) u29 29) 30),(R u30 (R (R Z1521 u26 26) u29 29) 30)⟩,⟨Z2599,(R Z7763 u28 28),Z2599,Z2599⟩,Z3635⟩,⟨⟨Z779,(R Z5262 u102 102),Z779,Z779⟩,⟨(R Z1814 u100 100),Z5788,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R Z2769 u125 125),Z3861⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4742 u107 107),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1077,(R Z5474 u107 107),Z1077,Z1077⟩,⟨Z2177,Z6887,Z2177,Z2177⟩,(R u57 Z3021 57)⟩,⟨⟨(R u1 Z398 1),(R Z4875 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5634,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2430,(R Z7407 u80 80),Z2430,Z2430⟩,Z3415⟩,⟨⟨(R Z597 u80 80),(R Z5024 u107 107),(R Z597 u80 80),(R Z597 u80 80)⟩,⟨(R u93 Z1590 93),(R (R Z5701 u36 36) u100 100),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2644,Z7828,Z2644,Z2644⟩,Z3707⟩,⟨⟨(R (R Z886 u20 20) u26 26),(R Z5278 u107 107),(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨Z1923,(R Z5810 u107 107),Z1923,Z1923⟩,Z2833,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4434 u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z943,Z5301,Z943,Z943⟩,⟨(R u71 Z2010 71),Z5841,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2860⟩,⟨⟨(R Z295 u102 102),(R Z4804 u107 107),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u7 Z1139 7),(R (R (R Z5589 u36 36) u100 100) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2254,(R Z6993 u28 28),Z2254,Z2254⟩,(R (R Z3118 u122 122) u128 128)⟩,⟨⟨(R u90 Z485 90),Z4903,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u90 Z1421 90),(R (R (R Z5657 u36 36) u100 100) u102 102),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2485,(R Z7593 u28 28),Z2485,Z2485⟩,Z3491⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5219,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u65 Z1689 65),(R Z5753 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2668,Z3760⟩⟩,⟨⟨⟨Z35,(R (R Z4494 u36 36) u100 100),Z35,Z35⟩,⟨(R u84 Z1006 84),Z5438,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2076,Z5866,Z2076,Z2076⟩,Z2888⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4840 u36 36) u100 100) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1175 71),(R Z5605 u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7168,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3257⟩,⟨⟨(R Z543 u107 107),(R Z4957 u107 107),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u84 Z1438 84),(R (R (R Z5673 u36 36) u100 100) u107 107),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u121 Z2544 121),Z7727,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3551⟩,⟨⟨(R u71 Z746 71),(R (R Z5250 u36 36) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5771,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,(R (R Z2741 u54 54) u61 61),Z3824⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4626,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1027,(R (R Z5455 u102 102) u107 107),Z1027,Z1027⟩,⟨(R u121 Z2128 121),(R Z6839 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z343 7),Z4863,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1223,(R Z5621 u107 107),Z1223,Z1223⟩,⟨(R u126 Z2393 126),Z7267,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3353⟩,⟨⟨Z575,(R (R Z4994 u36 36) u100 100),Z575,Z575⟩,⟨Z1563,(R (R Z5689 u36 36) u100 100),Z1563,Z1563⟩,⟨(R Z2610 u122 122),(R Z7767 u28 28),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3647⟩,⟨⟨Z811,(R Z5266 u102 102),Z811,Z811⟩,⟨Z1871,(R Z5793 u107 107),Z1871,Z1871⟩,(R u126 Z2803 126),Z3866⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4771,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u30 Z1084 30),(R Z5480 u107 107),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R Z2186 u122 122),(R Z6891 u28 28),(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u65 Z424 65),Z4879,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1364 u28 28),Z5639,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2441,(R (R Z7444 u28 28) u80 80),Z2441,Z2441⟩,Z3427⟩,⟨⟨Z621,Z5037,Z621,Z621⟩,⟨(R u93 Z1595 93),(R (R Z5705 u36 36) u100 100),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2649,Z7851,Z2649,Z2649⟩,Z3713⟩,⟨⟨Z897,(R Z5282 u107 107),Z897,Z897⟩,⟨Z1937,(R Z5816 u107 107),Z1937,Z1937⟩,Z2838,(R (R Z4206 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4462,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z950 84),Z5308,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u71 Z2018 71),Z5846,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2865⟩,⟨⟨(R u7 Z305 7),Z4828,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1146 7),(R (R Z5593 u36 36) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2280,(R Z6998 u28 28),Z2280,Z2280⟩,(R (R Z3123 u122 122) u128 128)⟩,⟨⟨Z496,Z4927,Z496,Z496⟩,⟨(R u84 Z1425 84),(R (R (R Z5661 u36 36) u100 100) u102 102),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2505 u80 80) u128 128),Z7622,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,Z3501⟩,⟨⟨(R u7 Z707 7),Z5237,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1698 65),(R Z5757 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2693,Z3776⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4502 u36 36) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1010 84),Z5442,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z2081 u100 100),Z5872,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨(R u71 Z329 71),(R (R Z4844 u36 36) u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1202,Z5609,Z1202,Z1202⟩,⟨Z2325,Z7209,Z2325,Z2325⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z547,(R (R Z4979 u36 36) u100 100),Z547,Z547⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R Z5677 u36 36) u100 100) u107 107),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨(R u121 Z2551 121),(R Z7743 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3606⟩,⟨⟨Z764,(R (R Z5254 u36 36) u100 100),Z764,Z764⟩,⟨Z1765,Z5777,Z1765,Z1765⟩,Z2749,Z3828⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4654,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u93 Z1051 93),Z5465,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6847 u28 28),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u71 Z364 71),Z4867,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1227 84),Z5625,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2404,Z7281,Z2404,Z2404⟩,Z3373⟩,⟨⟨Z582,(R (R Z4998 u36 36) u100 100),Z582,Z582⟩,⟨(R Z1577 u29 29),(R (R Z5693 u36 36) u100 100),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2619,Z7799,Z2619,Z2619⟩,Z3663⟩,⟨⟨(R u1 Z823 1),Z5270,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1897,(R Z5797 u107 107),Z1897,Z1897⟩,(R u126 Z2816 126),Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4775 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1114,Z5487,Z1114,Z1114⟩,⟨Z2196,Z6895,Z2196,Z2196⟩,(R u121 Z3046 121)⟩,⟨⟨Z440,Z4885,Z440,Z440⟩,⟨Z1375,Z5645,Z1375,Z1375⟩,⟨(R Z2450 u107 107),(R (R Z7451 u28 28) u80 80),(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3439⟩,⟨⟨(R u93 Z635 93),Z5050,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1614,(R Z5715 u102 102),Z1614,Z1614⟩,Z2656,Z3719⟩,⟨⟨(R u90 (R u84 Z904 84) 90),Z5286,(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,⟨Z1977,Z5820,Z1977,Z1977⟩,Z2848,Z4246⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4422 u36 36) u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z917,Z5291,Z917,Z917⟩,⟨(R u7 Z1990 7),Z5831,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2853⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4780,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1126 u94 94),Z5502,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2242,Z6900,Z2242,Z2242⟩,(R Z3069 u107 107)⟩,⟨⟨(R u90 Z476 90),Z4893,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1386,Z5650,Z1386,Z1386⟩,⟨Z2459,(R Z7480 u80 80),Z2459,Z2459⟩,Z3447⟩,⟨⟨Z654,(R Z5211 u102 102),Z654,Z654⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z5736 u102 102),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,Z2661,Z3738⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4482 u36 36) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z999 84),(R (R Z5431 u36 36) u100 100),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2030,Z5852,Z2030,Z2030⟩,Z2874⟩,⟨⟨(R u7 Z315 7),Z4833,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1163 71),(R Z5598 u102 102),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2290 u100 100) u107 107),Z7036,(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z515,Z4934,Z515,Z515⟩,⟨(R u90 (R u84 Z1431 84) 90),(R (R Z5666 u36 36) u100 100),(R u90 (R u84 Z1431 84) 90),(R u90 (R u84 Z1431 84) 90)⟩,⟨(R u57 Z2515 57),(R Z7651 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3519⟩,⟨⟨(R u7 Z719 7),Z5243,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1706,Z5762,Z1706,Z1706⟩,(R u84 Z2705 84),Z3789⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4512 u36 36) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1015 84),(R (R Z5447 u36 36) u100 100),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u57 Z2095 57),(R Z6754 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z2911⟩,⟨⟨Z334,(R Z4849 u102 102),Z334,Z334⟩,⟨Z1212,Z5614,Z1212,Z1212⟩,⟨(R Z2346 u125 125),(R Z7248 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3322⟩,⟨⟨Z557,Z4986,Z557,Z557⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5682 u36 36) u100 100),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7754 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3620⟩,⟨⟨Z774,(R (R Z5259 u102 102) u107 107),Z774,Z774⟩,⟨Z1791,Z5785,Z1791,Z1791⟩,Z2764,Z3858⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4738,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u93 Z1067 93),Z5471,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2166,Z6884,Z2166,Z2166⟩,Z3018⟩,⟨⟨Z387,(R Z4872 u107 107),Z387,Z387⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),Z5631,(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨Z2425,Z7292,Z2425,Z2425⟩,Z3386⟩,⟨⟨(R Z594 u80 80),Z5015,(R Z594 u80 80),(R Z594 u80 80)⟩,⟨(R u93 Z1583 93),(R (R Z5698 u36 36) u100 100),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2634,Z7813,Z2634,Z2634⟩,Z3689⟩,⟨⟨(R Z859 u89 89),Z5275,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R Z1920 u102 102),(R Z5806 u107 107),(R Z1920 u102 102),(R Z1920 u102 102)⟩,Z2828,(R (R Z3927 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4429,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z940 u20 20),Z5297,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1996 7),Z5835,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2857⟩,⟨⟨Z287,Z4800,Z287,Z287⟩,⟨(R u7 Z1132 7),Z5507,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2248,Z6912,Z2248,Z2248⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u90 Z482 90),Z4900,(R u90 Z482 90),(R u90 Z482 90)⟩,⟨(R Z1390 u89 89),(R (R (R (R Z5654 u36 36) u100 100) u102 102) u107 107),(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7488 u80 80),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3472⟩,⟨⟨Z696,Z5215,Z696,Z696⟩,⟨(R u1 Z1663 1),(R Z5748 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2665,Z3757⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4491 u36 36) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1003 84),Z5435,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R Z2053 u36 36),Z5860,(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z2878⟩,⟨⟨(R u71 Z319 71),Z4837,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1171 71),(R Z5602 u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2294 u100 100),(R Z7078 u80 80),(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3254⟩,⟨⟨Z525,(R (R Z4954 u36 36) u100 100),Z525,Z525⟩,⟨(R u90 (R u84 Z1435 84) 90),(R (R Z5670 u36 36) u100 100),(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨(R u121 Z2538 121),Z7714,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3546⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5247 u36 36) u100 100) u102 102),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1735 u36 36),Z5767,(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2719,Z3806⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4598 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1021 84),(R (R Z5451 u36 36) u100 100),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u121 Z2117 121),(R Z6808 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R Z2928 u128 128)⟩,⟨⟨(R u7 Z340 7),Z4860,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1219 84),(R Z5618 u107 107),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u126 Z2384 126),(R Z7255 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3341⟩,⟨⟨(R Z571 u28 28),(R (R (R Z4991 u36 36) u100 100) u102 102),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1553,(R (R Z5686 u36 36) u100 100),Z1553,Z1553⟩,⟨Z2602,(R Z7764 u28 28),Z2602,Z2602⟩,Z3642⟩,⟨⟨Z780,(R Z5263 u102 102),Z780,Z780⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5790 u107 107),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,(R Z2770 u125 125),Z3862⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4747,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1079,(R Z5475 u107 107),Z1079,Z1079⟩,⟨Z2180,Z6888,Z2180,Z2180⟩,(R u57 Z3022 57)⟩,⟨⟨(R u65 Z415 65),Z4876,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1341,Z5636,Z1341,Z1341⟩,⟨Z2431,(R (R Z7413 u28 28) u80 80),Z2431,Z2431⟩,Z3422⟩,⟨⟨(R Z598 u80 80),(R Z5025 u107 107),(R Z598 u80 80),(R Z598 u80 80)⟩,⟨(R u93 Z1591 93),(R (R Z5702 u36 36) u100 100),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2645,Z7834,Z2645,Z2645⟩,Z3708⟩,⟨⟨(R Z887 u20 20),(R Z5279 u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1925,(R Z5812 u107 107),Z1925,Z1925⟩,Z2834,(R Z4014 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4437,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z944 84),Z5302,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u71 Z2012 71),Z5842,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2862⟩,⟨⟨(R Z296 u102 102),Z4811,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u7 Z1141 7),(R (R Z5590 u36 36) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2255,(R Z6995 u28 28),Z2255,Z2255⟩,(R (R Z3119 u122 122) u128 128)⟩,⟨⟨(R u90 Z486 90),Z4922,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u90 (R u84 Z1422 84) 90),(R (R (R Z5658 u36 36) u100 100) u102 102),(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨Z2491,(R Z7596 u28 28),Z2491,Z2491⟩,Z3493⟩,⟨⟨(R Z703 u94 94),Z5220,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1692 65),(R Z5754 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2671,Z3762⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4495 u36 36) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1007 84),Z5439,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z2077 u100 100) u102 102),Z5868,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,Z2897⟩,⟨⟨(R u71 Z325 71),(R (R Z4841 u36 36) u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1182,(R Z5606 u102 102),Z1182,Z1182⟩,⟨(R (R Z2318 u46 46) u61 61),Z7172,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R Z544 u107 107),Z4959,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1439,(R (R (R Z5674 u36 36) u100 100) u107 107),Z1439,Z1439⟩,⟨(R u121 Z2547 121),Z7732,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3572⟩,⟨⟨(R u71 Z748 71),(R (R Z5251 u36 36) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5772,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,(R (R Z2743 u54 54) u61 61),Z3825⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4630,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1044 u29 29),(R Z5458 u102 102),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z2131 u107 107),(R Z6844 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z344 7),Z4864,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1224,(R Z5622 u107 107),Z1224,Z1224⟩,⟨(R Z2396 u102 102),Z7268,(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3355⟩,⟨⟨Z576,(R (R Z4995 u36 36) u100 100),Z576,Z576⟩,⟨Z1571,(R (R Z5690 u36 36) u100 100),Z1571,Z1571⟩,⟨(R Z2611 u122 122),(R Z7768 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3649⟩,⟨⟨(R u1 Z814 1),(R Z5267 u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1879,(R Z5794 u107 107),Z1879,Z1879⟩,(R u126 Z2807 126),Z3868⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z4772 u36 36) u100 100),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1088,Z5482,Z1088,Z1088⟩,⟨(R Z2187 u122 122),Z6892,(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u65 Z428 65),Z4881,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1372,Z5640,Z1372,Z1372⟩,⟨Z2443,(R (R Z7448 u28 28) u80 80),Z2443,Z2443⟩,Z3428⟩,⟨⟨(R Z625 u29 29),Z5038,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1604,(R (R Z5706 u36 36) u100 100),Z1604,Z1604⟩,Z2651,Z3715⟩,⟨⟨(R u90 Z899 90),(R Z5283 u107 107),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5817,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z2839,(R Z4210 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4463,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z952 84),Z5309,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u71 Z2019 71),Z5848,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2866⟩,⟨⟨(R u7 Z306 7),(R Z4829 u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1148 7),(R (R Z5594 u36 36) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2281,(R Z7000 u28 28),Z2281,Z2281⟩,(R u126 Z3207 126)⟩,⟨⟨Z499,(R Z4928 u107 107),Z499,Z499⟩,⟨Z1427,(R (R (R Z5662 u36 36) u100 100) u102 102),Z1427,Z1427⟩,⟨(R (R Z2506 u80 80) u128 128),Z7623,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,Z3503⟩,⟨⟨(R u7 Z710 7),(R Z5238 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1700 65),(R Z5758 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u84 Z2696 84),Z3778⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4504 u36 36) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1011 84),(R (R (R Z5443 u36 36) u100 100) u102 102),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R (R Z2082 u100 100) u102 102),Z6713,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨(R u71 Z330 71),(R (R Z4845 u36 36) u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1203 u20 20),Z5610,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2336,Z7211,Z2336,Z2336⟩,Z3317⟩,⟨⟨Z548,(R Z4980 u102 102),Z548,Z548⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R Z5678 u36 36) u100 100) u107 107),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨Z2560,(R Z7745 u28 28),Z2560,Z2560⟩,Z3609⟩,⟨⟨Z765,(R (R Z5255 u36 36) u100 100),Z765,Z765⟩,⟨Z1782,Z5778,Z1782,Z1782⟩,Z2755,Z3829⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4658,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u93 Z1054 93),Z5466,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6859,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z366 71),(R Z4868 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1228,Z5626,Z1228,Z1228⟩,⟨Z2407,Z7283,Z2407,Z2407⟩,Z3375⟩,⟨⟨Z587,(R (R Z4999 u36 36) u100 100),Z587,Z587⟩,⟨Z1578,(R (R Z5694 u36 36) u100 100),Z1578,Z1578⟩,⟨Z2620,Z7804,Z2620,Z2620⟩,Z3665⟩,⟨⟨(R u65 Z840 65),Z5271,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1909,(R Z5798 u107 107),Z1909,Z1909⟩,(R Z2821 u102 102),Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4776,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1115,Z5488,Z1115,Z1115⟩,⟨Z2198,Z6896,Z2198,Z2198⟩,(R u121 Z3048 121)⟩,⟨⟨Z453,Z4886,Z453,Z453⟩,⟨Z1376,Z5646,Z1376,Z1376⟩,⟨Z2451,(R (R Z7452 u28 28) u80 80),Z2451,Z2451⟩,Z3441⟩,⟨⟨(R u93 Z641 93),Z5052,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u30 Z1620 30),(R (R Z5723 u102 102) u107 107),(R u30 Z1620 30),(R u30 Z1620 30)⟩,Z2657,Z3722⟩,⟨⟨(R u90 (R u84 Z905 84) 90),Z5287,(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,⟨(R u7 Z1981 7),Z5821,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2849,(R (R Z4322 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4423 u36 36) u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z932,Z5292,Z932,Z932⟩,⟨(R u7 Z1992 7),Z5832,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2854⟩,⟨⟨Z267,Z4781,Z267,Z267⟩,⟨(R Z1127 u94 94),Z5504,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2243,(R Z6907 u28 28),Z2243,Z2243⟩,Z3071⟩,⟨⟨(R u90 Z478 90),Z4896,(R u90 Z478 90),(R u90 Z478 90)⟩,⟨Z1387,Z5651,Z1387,Z1387⟩,⟨Z2461,(R Z7481 u80 80),Z2461,Z2461⟩,Z3449⟩,⟨⟨(R u30 Z655 30),Z5212,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5737 u102 102),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,Z2662,Z3739⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4486 u36 36) u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1000 84),(R Z5432 u102 102),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z2038,Z5855,Z2038,Z2038⟩,Z2875⟩,⟨⟨(R u7 Z316 7),Z4834,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1165 71),(R (R Z5599 u102 102) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2291 u107 107),(R Z7043 u28 28),(R Z2291 u107 107),(R Z2291 u107 107)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z518,Z4935,Z518,Z518⟩,⟨(R u90 Z1432 90),(R (R Z5667 u36 36) u100 100),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u57 Z2516 57),(R Z7693 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3521⟩,⟨⟨(R u7 Z720 7),Z5244,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1712,Z5764,Z1712,Z1712⟩,(R u84 Z2707 84),Z3799⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4553 u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1016 84),(R (R Z5448 u36 36) u100 100),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u57 Z2099 57),Z6760,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z2916⟩,⟨⟨(R u7 Z335 7),(R Z4855 u102 102),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1213 84),Z5615,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2347 u125 125),(R Z7249 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3326⟩,⟨⟨Z564,Z4987,Z564,Z564⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z5683 u36 36) u100 100),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7756 u28 28),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3632⟩,⟨⟨Z776,(R Z5260 u102 102),Z776,Z776⟩,⟨Z1803,Z5786,Z1803,Z1803⟩,(R Z2766 u125 125),Z3859⟩⟩,⟨⟨⟨Z141,(R (R Z4739 u36 36) u100 100),Z141,Z141⟩,⟨Z1072,Z5472,Z1072,Z1072⟩,⟨Z2171,Z6885,Z2171,Z2171⟩,(R u57 Z3019 57)⟩,⟨⟨(R u1 Z389 1),(R Z4873 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),Z5632,(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,⟨Z2427,Z7389,Z2427,Z2427⟩,Z3388⟩,⟨⟨(R Z595 u80 80),Z5017,(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1585,(R (R Z5699 u36 36) u100 100),Z1585,Z1585⟩,⟨Z2635,Z7822,Z2635,Z2635⟩,Z3691⟩,⟨⟨Z864,Z5276,Z864,Z864⟩,⟨(R Z1921 u102 102),(R Z5807 u107 107),(R Z1921 u102 102),(R Z1921 u102 102)⟩,Z2829,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4430,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z941 u20 20),Z5298,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u7 Z1997 7),Z5836,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2858⟩,⟨⟨Z290,(R (R Z4801 u36 36) u100 100),Z290,Z290⟩,⟨(R u7 Z1135 7),(R (R (R Z5587 u36 36) u100 100) u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2249,Z6913,Z2249,Z2249⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨(R u90 Z483 90),Z4901,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R Z1391 u89 89),(R (R (R Z5655 u36 36) u100 100) u102 102),(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7561,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3488⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5216,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u1 Z1666 1),(R Z5750 u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2666,Z3758⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4492 u36 36) u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1004 84),Z5436,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z2055 u36 36),Z5862,(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z2884⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4838 u36 36) u100 100) u102 102),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1172 71),(R Z5603 u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2295,(R Z7133 u28 28),Z2295,Z2295⟩,Z3255⟩,⟨⟨Z540,(R Z4955 u102 102),Z540,Z540⟩,⟨(R u90 Z1436 90),(R (R Z5671 u36 36) u100 100),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u121 Z2541 121),Z7719,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3547⟩,⟨⟨(R u71 Z742 71),(R (R Z5248 u36 36) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1746,Z5768,Z1746,Z1746⟩,Z2735,Z3818⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4619 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1022 84),(R (R Z5452 u36 36) u100 100),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u121 Z2119 121),Z6814,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R Z2929 u128 128)⟩,⟨⟨(R u7 Z341 7),Z4861,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1220 84),(R Z5619 u107 107),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u126 Z2386 126),(R Z7256 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3351⟩,⟨⟨(R Z572 u28 28),(R (R Z4992 u36 36) u100 100),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1558,(R (R Z5687 u36 36) u100 100),Z1558,Z1558⟩,⟨(R Z2607 u122 122),(R Z7765 u28 28),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3644⟩,⟨⟨Z782,(R Z5264 u102 102),Z782,Z782⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5791 u107 107),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,(R Z2771 u125 125),Z3863⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4750,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u30 Z1081 30),(R Z5476 u107 107),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R Z2183 u122 122),Z6889,(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u65 Z418 65),Z4877,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1358,Z5637,Z1358,Z1358⟩,⟨Z2435,(R Z7419 u80 80),Z2435,Z2435⟩,Z3424⟩,⟨⟨Z599,(R Z5026 u107 107),Z599,Z599⟩,⟨(R u93 Z1592 93),(R (R Z5703 u36 36) u100 100),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2646,Z7837,Z2646,Z2646⟩,Z3710⟩,⟨⟨(R u90 (R u84 Z892 84) 90),(R Z5280 u107 107),(R u90 (R u84 Z892 84) 90),(R u90 (R u84 Z892 84) 90)⟩,⟨Z1928,(R Z5814 u107 107),Z1928,Z1928⟩,Z2836,(R (R Z4074 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4439,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z947 84),Z5305,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u71 Z2013 71),Z5844,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2863⟩,⟨⟨(R Z298 u102 102),(R (R Z4826 u36 36) u100 100),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u7 Z1143 7),(R (R Z5591 u36 36) u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2258,(R Z6996 u28 28),Z2258,Z2258⟩,(R (R Z3120 u122 122) u128 128)⟩,⟨⟨Z488,(R (R Z4925 u36 36) u100 100),Z488,Z488⟩,⟨(R u90 Z1423 90),(R (R (R Z5659 u36 36) u100 100) u102 102),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R (R Z2503 u80 80) u128 128),Z7608,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3498⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z5235 u36 36) u100 100),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u65 Z1694 65),(R Z5755 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2677,Z3763⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4496 u36 36) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1008 84),Z5440,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z2078 u100 100) u102 102),Z5869,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨(R u71 Z326 71),(R (R Z4842 u36 36) u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1191,(R Z5607 u102 102),Z1191,Z1191⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z7192 u28 28) u80 80),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R Z545 u107 107),Z4960,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u84 Z1440 84),(R (R (R Z5675 u36 36) u100 100) u107 107),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u121 Z2548 121),(R Z7737 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3598⟩,⟨⟨(R u71 Z749 71),(R (R Z5252 u36 36) u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5773,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R (R Z2744 u54 54) u61 61),Z3826⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4634,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1046,(R Z5462 u102 102),Z1046,Z1046⟩,⟨Z2136,(R Z6845 u28 28),Z2136,Z2136⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z361 71),Z4865,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1225 84),(R Z5623 u107 107),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2401,Z7270,Z2401,Z2401⟩,Z3357⟩,⟨⟨Z580,(R (R Z4996 u36 36) u100 100),Z580,Z580⟩,⟨Z1572,(R (R Z5691 u36 36) u100 100),Z1572,Z1572⟩,⟨(R Z2612 u122 122),Z7796,(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3651⟩,⟨⟨(R u1 Z817 1),(R Z5268 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1893,(R Z5795 u107 107),Z1893,Z1893⟩,(R u126 Z2809 126),Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4773 u102 102),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u30 Z1093 30),Z5484,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R Z2188 u122 122),Z6893,(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u65 Z431 65),Z4882,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1373,Z5641,Z1373,Z1373⟩,⟨(R Z2448 u107 107),(R (R Z7449 u28 28) u80 80),(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3430⟩,⟨⟨(R u93 Z628 93),Z5041,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1606,(R (R Z5707 u36 36) u100 100),Z1606,Z1606⟩,Z2652,Z3716⟩,⟨⟨(R u90 (R u84 Z901 84) 90),(R Z5284 u107 107),(R u90 (R u84 Z901 84) 90),(R u90 (R u84 Z901 84) 90)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5818,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z2840,(R Z4218 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4470 u36 36) u100 100) u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z969,Z5310,Z969,Z969⟩,⟨(R u71 Z2021 71),Z5849,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2868⟩,⟨⟨(R u7 Z309 7),Z4830,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1149 7),(R (R Z5595 u36 36) u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2284,Z7028,Z2284,Z2284⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩,⟨⟨Z500,Z4931,Z500,Z500⟩,⟨(R u84 Z1428 84),(R (R (R Z5663 u36 36) u100 100) u107 107),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2507,Z7627,Z2507,Z2507⟩,Z3505⟩,⟨⟨(R u7 Z713 7),Z5239,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1701 65),(R Z5759 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2697,Z3780⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4506 u36 36) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1012 84),(R (R Z5444 u36 36) u100 100),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z2083,(R Z6738 u28 28),Z2083,Z2083⟩,Z2907⟩,⟨⟨(R u71 Z331 71),(R (R Z4846 u36 36) u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1205 u20 20),Z5611,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2342 u125 125),(R Z7217 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3318⟩,⟨⟨Z551,Z4981,Z551,Z551⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R Z5679 u36 36) u100 100) u107 107),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2576,(R Z7750 u28 28),Z2576,Z2576⟩,Z3611⟩,⟨⟨Z769,(R (R Z5256 u36 36) u100 100),Z769,Z769⟩,⟨(R Z1787 u36 36),Z5779,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2757,Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4662,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u93 Z1058 93),Z5467,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R Z2160 u58 58),Z6878,(R Z2160 u58 58),(R Z2160 u58 58)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z367 71),(R Z4869 u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1232,Z5628,Z1232,Z1232⟩,⟨Z2409,Z7284,Z2409,Z2409⟩,Z3382⟩,⟨⟨Z588,(R (R Z5000 u36 36) u100 100),Z588,Z588⟩,⟨(R u93 Z1580 93),(R (R Z5695 u36 36) u100 100),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2622,Z7808,Z2622,Z2622⟩,Z3670⟩,⟨⟨(R u65 Z843 65),Z5272,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1911,(R Z5799 u107 107),Z1911,Z1911⟩,Z2825,Z3883⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4777,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1118,Z5492,Z1118,Z1118⟩,⟨Z2207,Z6897,Z2207,Z2207⟩,(R u121 Z3055 121)⟩,⟨⟨(R Z461 u26 26),Z4887,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1377,Z5647,Z1377,Z1377⟩,⟨(R Z2452 u107 107),(R Z7464 u80 80),(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3443⟩,⟨⟨(R u93 Z644 93),Z5055,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5727 u102 102),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,Z2658,Z3733⟩,⟨⟨(R u90 Z907 90),Z5288,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u7 Z1984 7),Z5822,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2850,(R Z4334 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28677 ok28677)
