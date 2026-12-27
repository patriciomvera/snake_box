import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s43475 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3211543) (lf 155653) (lf 155653)) (node (lf 55528357404707) (lf 98967589650476) (lf 55528357404707) (lf 55528357404707)) (node (lf 11953940565911115702276) (lf 125358956118106) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 15101321433) (lf 972881979022753812) (lf 15101321433) (lf 15101321433))) (node (node (lf 647199) (lf 3342667) (lf 647199) (lf 647199)) (node (lf 1400875) (lf 136351522422836) (lf 1400875) (lf 1400875)) (node (lf 114362968260804) (lf 9372026978707803340900) (lf 114362968260804) (lf 114362968260804)) (node (lf 9076843046387410583718) (lf 7674593216869081333786) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 100615985488019) (lf 3408249) (lf 100615985488019) (lf 100615985488019)) (node (lf 1466419) (lf 112162400469046) (lf 1466419) (lf 1466419)) (node (lf 8043744303020015894674) (lf 7453277314084833198088) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8855513644349823500462) (lf 972878685588357156) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 88521223397517) (lf 8486457120597125791768) (lf 88521223397517) (lf 88521223397517)) (node (lf 4228341787) (lf 123159530176596) (lf 4228341787) (lf 4228341787)) (node (lf 1117015867454570708) (lf 7969759128750899150860) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 16712016057) (lf 7674728336952530599984) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 1409359877) (lf 3227941) (lf 1409359877) (lf 1409359877)) (node (lf 12148056197) (lf 117659287601196) (lf 12148056197) (lf 12148056197)) (node (lf 56630687883331) (lf 131956831289446) (lf 56630687883331) (lf 56630687883331)) (node (lf 15369789635) (lf 8781343815899115896854) (lf 15369789635) (lf 15369789635))) (node (node (lf 5435957257) (lf 3359063) (lf 5435957257) (lf 5435957257)) (node (lf 1053937981860438178) (lf 8634031088580233429044) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 14027448523) (lf 8781280757807751200776) (lf 14027448523) (lf 14027448523)) (node (lf 16712016101) (lf 8560172040397571784730) (lf 16712016101) (lf 16712016101))) (node (node (lf 18143619751945) (lf 6862891440528599253016) (lf 18143619751945) (lf 18143619751945)) (node (lf 1387137825643986964) (lf 117660227125306) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232775720983) (lf 7674755336560062316552) (lf 52232775720983) (lf 52232775720983)) (node (lf 16175194289) (lf 7453277330577507614758) (lf 16175194289) (lf 16175194289))) (node (node (lf 6375858207) (lf 9150666008041444212760) (lf 6375858207) (lf 6375858207)) (node (lf 483357) (lf 125358956118106) (lf 483357) (lf 483357)) (node (lf 120410684874907) (lf 8560172032700990390284) (lf 120410684874907) (lf 120410684874907)) (node (lf 140204310388959) (lf 972885284000301124) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 1122313) (lf 3244337) (lf 1122313) (lf 1122313)) (node (lf 15503515811) (lf 139649520484396) (lf 15503515811) (lf 15503515811)) (node (lf 50033081294923) (lf 9371954912317672259668) (lf 50033081294923) (lf 50033081294923)) (node (lf 125909316706469) (lf 8781415873493153955862) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1543675923) (lf 3375461) (lf 1543675923) (lf 1543675923)) (node (lf 95119232770189) (lf 8412724202890844700724) (lf 95119232770189) (lf 95119232770189)) (node (lf 62128917192721) (lf 6493929528659879837704) (lf 62128917192721) (lf 62128917192721)) (node (lf 130857655943338) (lf 7674638256163890004000) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 972878685320454294) (lf 8486313005409049673752) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 101717107957927) (lf 131953878499386) (lf 101717107957927) (lf 101717107957927)) (node (lf 122609976631495) (lf 792710503452540940) (lf 122609976631495) (lf 122609976631495)) (node (lf 1859763) (lf 7453376409769309945894) (lf 1859763) (lf 1859763))) (node (node (lf 53328528744465) (lf 9150395794262824747036) (lf 53328528744465) (lf 53328528744465)) (node (lf 140200551866543) (lf 139653278580836) (lf 140200551866543) (lf 140200551866543)) (node (lf 105785658228184424664121374) (lf 936831191234035732) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3227907) (lf 1071971072872398928) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9887797121271134789636) (lf 3309887) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 12416589989) (lf 102266661453876) (lf 12416589989) (lf 12416589989)) (node (lf 981897982156300482) (lf 9150593986731289870426) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 128108608643271) (lf 7453376400973216923670) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 83418980840616371656237060) (lf 3260783) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 16040583343) (lf 9372062981116543303732) (lf 16040583343) (lf 16040583343)) (node (lf 1728595) (lf 7674566185375712411656) (lf 1728595) (lf 1728595)) (node (lf 132507192090855) (lf 7674755349754201849888) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 120409073901723) (lf 128653061865496) (lf 120409073901723) (lf 120409073901723)) (node (lf 9076653869361651925142) (lf 1835104) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106603545) (lf 6125012663782550487052) (lf 48934106603545) (lf 48934106603545)) (node (lf 16712130775) (lf 8560172049193664806954) (lf 16712130775) (lf 16712130775))) (node (node (lf 1008894837687255184) (lf 128653330300956) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 97322144410151951708749891) (lf 117661971955796) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 140202699579551) (lf 1071946878649925652) (lf 140202699579551) (lf 140202699579551)) (node (lf 3195149) (lf 8781623061066245931070) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 548883) (lf 3326231) (lf 548883) (lf 548883)) (node (lf 10773348923200854310916) (lf 8412526040109193527340) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125908377247941) (lf 139652607492186) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101272273) (lf 999910174259494932) (lf 15101272273) (lf 15101272273))) (node (node (lf 1695889) (lf 3457357) (lf 1695889) (lf 1695889)) (node (lf 1342130966965354539) (lf 123157382692916) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 114362968211596) (lf 9372063008604333998182) (lf 114362968211596) (lf 114362968211596)) (node (lf 62129454243941) (lf 8781415875692177211418) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 819742003801809042) (lf 3506553) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12550840499) (lf 126456051843126) (lf 12550840499) (lf 12550840499)) (node (lf 48933972254741) (lf 936849886690279432) (lf 48933972254741) (lf 48933972254741)) (node (lf 1974385) (lf 7969849213937586257956) (lf 1974385) (lf 1974385))) (node (node (lf 10537353356) (lf 9371900836136794882072) (lf 10537353356) (lf 10537353356)) (node (lf 32439015923739) (lf 131955623329876) (lf 32439015923739) (lf 32439015923739)) (node (lf 1117015867454570648) (lf 7674638245168773726220) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 2089087) (lf 7969903263730184568880) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2483134469) (lf 3211559) (lf 2483134469) (lf 2483134469)) (node (lf 125906229502117) (lf 126455380754476) (lf 125906229502117) (lf 125906229502117)) (node (lf 1468229559387742274) (lf 136355146301546) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 15504007331) (lf 7969714098252183502870) (lf 15504007331) (lf 15504007331))) (node (node (lf 9731940489) (lf 3359067) (lf 9731940489) (lf 9731940489)) (node (lf 1417261) (lf 8043744285419708792884) (lf 1417261) (lf 1417261)) (node (lf 13893198023) (lf 765686706262409224) (lf 13893198023) (lf 13893198023)) (node (lf 61030076604459) (lf 8191264180520473935898) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 88520954929289) (lf 8486204919017992585240) (lf 88520954929289) (lf 88520954929289)) (node (lf 101167217918116) (lf 128655343566906) (lf 101167217918116) (lf 101167217918116)) (node (lf 52232641372183) (lf 8781559980984648679432) (lf 52232641372183) (lf 52232641372183)) (node (lf 16174948529) (lf 909828290939273254) (lf 16174948529) (lf 16174948529))) (node (node (lf 14966595743) (lf 9150359765465805717532) (lf 14966595743) (lf 14966595743)) (node (lf 1423169371576303644) (lf 136354072559706) (lf 1423169371576303644) (lf 1423169371576303644)) (node (lf 120410617757850) (lf 8560199054298754662412) (lf 120410617757850) (lf 120410617757850)) (node (lf 1148553160883421374) (lf 936857586492899398) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 145137145552900) (lf 3391797) (lf 145137145552900) (lf 145137145552900)) (node (lf 127005875298467) (lf 8412697176895033917484) (lf 127005875298467) (lf 127005875298467)) (node (lf 12175256455500821782594) (lf 9150566962934502342742) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 1044961022799544484) (lf 7969786155846221561878) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 10403111059) (lf 3506533) (lf 10403111059) (lf 10403111059)) (node (lf 96768634470540) (lf 9150593965840568942644) (lf 96768634470540) (lf 96768634470540)) (node (lf 12396716473473078771728) (lf 7674521149379438624776) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 62129856929895) (lf 936849888300892192) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 32437673631771) (lf 9371756720948718764056) (lf 32437673631771) (lf 32437673631771)) (node (lf 135802505339063) (lf 8043699252721969889338) (lf 135802505339063) (lf 135802505339063)) (node (lf 122609976533143) (lf 891789696731086860) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523817079) (lf 8560199068592405823526) (lf 8523817079) (lf 8523817079))) (node (node (lf 10625756950164884619280) (lf 7822257242551085383708) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 860289795624386718) (lf 139653412798566) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 123710025195727) (lf 101165404733460) (lf 123710025195727) (lf 123710025195727)) (node (lf 3318163) (lf 1044957171689521246) (lf 3318163) (lf 3318163)))) (node (node (node (lf 112710479126669) (lf 3227973) (lf 112710479126669) (lf 112710479126669)) (node (lf 15637880997) (lf 8412553066105004310580) (lf 15637880997) (lf 15637880997)) (node (lf 1053962173398212802) (lf 9371981937213971415130) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 135805324288199) (lf 8560199059796312801302) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 47832447000599) (lf 3375473) (lf 47832447000599) (lf 47832447000599)) (node (lf 167129056116752) (lf 1490998) (lf 167129056116752) (lf 167129056116752)) (node (lf 6107619411) (lf 7674584199774221926408) (lf 6107619411) (lf 6107619411)) (node (lf 140203907735783) (lf 8781559994178788212768) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 981886983952629915) (lf 112160387203096) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12416639157) (lf 1966192) (lf 12416639157) (lf 12416639157)) (node (lf 66526963769429) (lf 7453178237092054122508) (lf 66526963769429) (lf 66526963769429)) (node (lf 17114783927) (lf 8191264189316566958122) (lf 17114783927) (lf 17114783927))) (node (node (lf 2886000675) (lf 116558702215196) (lf 2886000675) (lf 2886000675)) (node (lf 15235326147) (lf 128657088397396) (lf 15235326147) (lf 15235326147)) (node (lf 9371954918371161129118) (lf 909820588183601172) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3162383) (lf 8191291225207982391364) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1335429) (lf 3277083) (lf 1335429) (lf 1335429)) (node (lf 12148056227) (lf 100067101294636) (lf 12148056227) (lf 12148056227)) (node (lf 1026937276964839618) (lf 136354475212896) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1013431976446263456) (lf 999913472794427412) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 113261375897744) (lf 3244369) (lf 113261375897744) (lf 113261375897744)) (node (lf 129204361732267) (lf 136351522422836) (lf 129204361732267) (lf 129204361732267)) (node (lf 6376005711) (lf 630578715964833800) (lf 6376005711) (lf 6376005711)) (node (lf 1621357445551800420) (lf 909828290133966874) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 963870386419851410) (lf 3416479) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12282388643) (lf 8486466144289054965814) (lf 12282388643) (lf 12282388643)) (node (lf 1531272257522401300) (lf 1071957875511640072) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 62129454063665) (lf 7453376408669798318116) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2214846487) (lf 8265123213309972791320) (lf 2214846487) (lf 2214846487)) (node (lf 105015911211163) (lf 123159664394326) (lf 105015911211163) (lf 105015911211163)) (node (lf 1558297154224275530) (lf 909828289194442764) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 1720444884563509310) (lf 7969930285327948841008) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 4630814725) (lf 3326247) (lf 4630814725) (lf 4630814725)) (node (lf 1368103) (lf 139649520484396) (lf 1368103) (lf 1368103)) (node (lf 127008023044291) (lf 139654620758136) (lf 127008023044291) (lf 127008023044291)) (node (lf 1876069) (lf 7969732112650693017622) (lf 1876069) (lf 1876069))) (node (node (lf 10805715081) (lf 3490139) (lf 10805715081) (lf 10805715081)) (node (lf 3020251173) (lf 9371909858729212428340) (lf 3020251173) (lf 3020251173)) (node (lf 16040714439) (lf 936823494652624904) (lf 16040714439) (lf 16040714439)) (node (lf 1630363545428901930) (lf 828752502127362080) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 119307280507017) (lf 9371648634557661675544) (lf 119307280507017) (lf 119307280507017)) (node (lf 34638307680295) (lf 112162668904506) (lf 34638307680295) (lf 34638307680295)) (node (lf 103367511432038939215052822) (lf 8781623031379431981064) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 811091) (lf 1044936279760633894) (lf 811091) (lf 811091))) (node (node (lf 12819095703) (lf 7527082315773431414812) (lf 12819095703) (lf 12819095703)) (node (lf 69823216672799) (lf 128657893703776) (lf 69823216672799) (lf 69823216672799)) (node (lf 53332690034767) (lf 693636807732150292) (lf 53332690034767) (lf 53332690034767)) (node (lf 2040049) (lf 936859785516154954) (lf 2040049) (lf 2040049)))) (node (node (node (lf 83572548509828) (lf 3424567) (lf 83572548509828) (lf 83572548509828)) (node (lf 11208532105) (lf 9150638997438796218412) (lf 11208532105) (lf 11208532105)) (node (lf 120410416455883) (lf 9150593984532266614870) (lf 120410416455883) (lf 120410416455883)) (node (lf 61029942616135) (lf 972878684648833046) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 14161240211) (lf 3342697) (lf 14161240211) (lf 14161240211)) (node (lf 11879702695) (lf 9150611980239078457396) (lf 11879702695) (lf 11879702695)) (node (lf 132505178579089) (lf 6125012661583527231496) (lf 132505178579089) (lf 132505178579089)) (node (lf 69826572574799) (lf 1071957877122252832) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10404369013426366930962) (lf 102264782405656) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 105015642841255) (lf 8855419042361449857082) (lf 105015642841255) (lf 105015642841255)) (node (lf 8191327264458147414166) (lf 999876089398591500) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8523800679) (lf 7674638261661448142890) (lf 8523800679) (lf 8523800679))) (node (node (lf 123705863938201) (lf 1277980) (lf 123705863938201) (lf 123705863938201)) (node (lf 1144019320927797406) (lf 136355548954736) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 123710025162911) (lf 101165807435796) (lf 123710025162911) (lf 123710025162911)) (node (lf 3383707) (lf 8560172060188781084734) (lf 3383707) (lf 3383707)))) (node (node (node (lf 112711552835717) (lf 3227975) (lf 112711552835717) (lf 112711552835717)) (node (lf 15637815433) (lf 116560312827956) (lf 15637815433) (lf 15637815433)) (node (lf 42336231399437) (lf 8855464099248444571744) (lf 42336231399437) (lf 42336231399437)) (node (lf 127008828350631) (lf 8781623039076013375510) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 10256777044238889312274) (lf 3359091) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 11879702701) (lf 119858981978166) (lf 11879702701) (lf 11879702701)) (node (lf 14698586323) (lf 828753600028393480) (lf 14698586323) (lf 14698586323)) (node (lf 131407411994831) (lf 8781623044573571514400) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 18143888236565) (lf 125354526933016) (lf 18143888236565) (lf 18143888236565)) (node (lf 16711622839) (lf 119860458373196) (lf 16711622839) (lf 16711622839)) (node (lf 12691792317210438565912) (lf 6493992581253686394892) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 9372063017957162926262) (lf 909828291610361904) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 15235063971) (lf 8412670146501176623132) (lf 15235063971) (lf 15235063971)) (node (lf 14161633475) (lf 119861129461846) (lf 14161633475) (lf 14161633475)) (node (lf 53332690018385) (lf 1071953475719790612) (lf 53332690018385) (lf 53332690018385)) (node (lf 3293455) (lf 8781695121958818873412) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1597603) (lf 3244321) (lf 1597603) (lf 1597603)) (node (lf 125906229436579) (lf 102266124582956) (lf 125906229436579) (lf 125906229436579)) (node (lf 1026937276964839556) (lf 131956697071716) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7181492323) (lf 1071984262045827092) (lf 7181492323) (lf 7181492323))) (node (node (lf 3288473613) (lf 3391829) (lf 3288473613) (lf 3288473613)) (node (lf 102816082649251) (lf 8043735278220454035508) (lf 102816082649251) (lf 102816082649251)) (node (lf 7449731147) (lf 6272523563778688778248) (lf 7449731147) (lf 7449731147)) (node (lf 15638257893) (lf 1044936278955327514) (lf 15638257893) (lf 15638257893))) (node (node (lf 48929945346069) (lf 3441023) (lf 48929945346069) (lf 48929945346069)) (node (lf 6863008549520194945170) (lf 9371999931821271629878) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14295908548) (lf 7453367386077380771848) (lf 14295908548) (lf 14295908548)) (node (lf 16175194345) (lf 8781559996377811468324) (lf 16175194345) (lf 16175194345))) (node (node (lf 4228112411) (lf 9371927857734559154200) (lf 4228112411) (lf 4228112411)) (node (lf 104466155389082) (lf 131955757547606) (lf 104466155389082) (lf 104466155389082)) (node (lf 12765570287405265141786) (lf 1044936278015803404) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 17114783935) (lf 972881985465417790) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 11074117765) (lf 3260715) (lf 11074117765) (lf 11074117765)) (node (lf 161635054829607) (lf 125355869110316) (lf 161635054829607) (lf 161635054829607)) (node (lf 126458200121538) (lf 9371909876321398472788) (lf 126458200121538) (lf 126458200121538)) (node (lf 1603338648727339044) (lf 8560036930209727168534) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 14027071633) (lf 3408225) (lf 14027071633) (lf 14027071633)) (node (lf 26941055082509) (lf 8634058110177997701172) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750412365) (lf 5682272789415183171592) (lf 53331750412365) (lf 53331750412365)) (node (lf 131407411765419) (lf 7969741125347505913888) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 119309428072601) (lf 9150359763266782461976) (lf 119309428072601) (lf 119309428072601)) (node (lf 65425170161687) (lf 123157785346106) (lf 65425170161687) (lf 65425170161687)) (node (lf 122610110881943) (lf 720652908340871180) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023651) (lf 7453367402570055188518) (lf 2023651) (lf 2023651))) (node (node (lf 53328528793625) (lf 8412526031313100505116) (lf 53328528793625) (lf 53328528793625)) (node (lf 11732696719070832541726) (lf 126459138850916) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 69825498701855) (lf 792716001010696212) (lf 69825498701855) (lf 69825498701855)) (node (lf 3162371) (lf 1071967774337515594) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9887652997286160605188) (lf 3162431) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 15637815463) (lf 8043600170231632674868) (lf 15637815463) (lf 15637815463)) (node (lf 129207314784459) (lf 9372062999808240975958) (lf 129207314784459) (lf 129207314784459)) (node (lf 61029808365607) (lf 7969849206241004863510) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 46732801155093) (lf 3457387) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819226795) (lf 8855491096656953032756) (lf 12819226795) (lf 12819226795)) (node (lf 1080978823360118928) (lf 7674539163777948139528) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 13503521126143666995278) (lf 7969876233336327274528) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 120407194837147) (lf 117657945423896) (lf 120407194837147) (lf 120407194837147)) (node (lf 135802505322647) (lf 1671244) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076798001593970114710) (lf 6272568601973985820684) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986798647) (lf 972878685991010346) (lf 7986798647) (lf 7986798647))) (node (node (lf 8264866511433774596240) (lf 119857237147676) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 5033730115) (lf 123158993305676) (lf 5033730115) (lf 5033730115)) (node (lf 122610245099679) (lf 999887084514967572) (lf 122610245099679) (lf 122610245099679)) (node (lf 3260681) (lf 7969903271426765963326) (lf 3260681) (lf 3260681)))) (node (node (node (lf 918828891648401540) (lf 3162443) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1044931881714614408) (lf 125356405981236) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 114912724082885) (lf 9371999954911015813216) (lf 114912724082885) (lf 114912724082885)) (node (lf 135805189808295) (lf 7453223280784909303834) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 118207768879251) (lf 3506547) (lf 118207768879251) (lf 118207768879251)) (node (lf 16174686381) (lf 128655075131446) (lf 16174686381) (lf 16174686381)) (node (lf 14430134467) (lf 7453250292487068925960) (lf 14430134467) (lf 14430134467)) (node (lf 140203773452495) (lf 7969759141945038684196) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1946378253) (lf 136349643374616) (lf 1946378253) (lf 1946378253)) (node (lf 136901614280857) (lf 136353133035596) (lf 136901614280857) (lf 136901614280857)) (node (lf 123709622509721) (lf 828753600296828940) (lf 123709622509721) (lf 123709622509721)) (node (lf 206716307161176) (lf 1044936280431722544) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 12013887651) (lf 9150539909450900865052) (lf 12013887651) (lf 12013887651)) (node (lf 46734412128323) (lf 131955757547606) (lf 46734412128323) (lf 46734412128323)) (node (lf 1585320401457315920) (lf 122058139484180) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3227925) (lf 8560262142076933308496) (lf 3227925) (lf 3227925)))))) (node (node (node (node (node (lf 286725) (lf 3227927) (lf 286725) (lf 286725)) (node (lf 55528357404677) (lf 98967589650476) (lf 55528357404677) (lf 55528357404677)) (node (lf 117111747289283) (lf 126458467762266) (lf 117111747289283) (lf 117111747289283)) (node (lf 123710025179297) (lf 909835981346619412) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 148439304486928) (lf 3375437) (lf 148439304486928) (lf 148439304486928)) (node (lf 58827831877675) (lf 139650057355316) (lf 58827831877675) (lf 58827831877675)) (node (lf 936861435992506508) (lf 9150639029324633423974) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 9076870068535266164902) (lf 8781397861293667696666) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 118208171532435) (lf 3424633) (lf 118208171532435) (lf 118208171532435)) (node (lf 3691421747) (lf 116560447045686) (lf 3691421747) (lf 3691421747)) (node (lf 1744981) (lf 8781442887394336833544) (lf 1744981) (lf 1744981)) (node (lf 9372026984762365821102) (lf 999900283352629284) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 87971467575436) (lf 8634031073187070640152) (lf 87971467575436) (lf 87971467575436)) (node (lf 3959775259) (lf 125358553464916) (lf 3959775259) (lf 3959775259)) (node (lf 1008925627905638552) (lf 828759097855049740) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 16711884985) (lf 8560172052492199690288) (lf 16711884985) (lf 16711884985)))) (node (node (node (lf 2483101701) (lf 3260709) (lf 2483101701) (lf 2483101701)) (node (lf 15369412773) (lf 119858310889516) (lf 15369412773) (lf 15369412773)) (node (lf 56630687948871) (lf 136354877866086) (lf 56630687948871) (lf 56630687948871)) (node (lf 15369789603) (lf 828750302432985110) (lf 15369789603) (lf 15369789603))) (node (node (lf 3288604689) (lf 3424599) (lf 3288604689) (lf 3288604689)) (node (lf 1053944579064430763) (lf 8855392017465150701620) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 14027448519) (lf 675614712372822024) (lf 14027448519) (lf 14027448519)) (node (lf 1117024664621465828) (lf 7453376403172240179226) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 48930482233365) (lf 85772107743256) (lf 48930482233365) (lf 48930482233365)) (node (lf 101716973740197) (lf 123157785346106) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106488855) (lf 7969903241739952013320) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507191877809) (lf 7674638259462424887334) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10805829787) (lf 6641602571436743295004) (lf 10805829787) (lf 10805829787)) (node (lf 434221) (lf 126458467762266) (lf 434221) (lf 434221)) (node (lf 122060489244874) (lf 7453376395475658784780) (lf 122060489244874) (lf 122060489244874)) (node (lf 140204310388927) (lf 999906881764573252) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1188963496839159812) (lf 3260721) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 12282355879) (lf 8043744281021662281772) (lf 12282355879) (lf 12282355879)) (node (lf 58829979623499) (lf 8412697199984778100822) (lf 58829979623499) (lf 58829979623499)) (node (lf 128108474179749) (lf 7231916392896497319958) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1812111379) (lf 3391845) (lf 1812111379) (lf 1812111379)) (node (lf 97318390243469) (lf 8486511179185817124916) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396644407632502292496) (lf 828744803935240200) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 129207784521898) (lf 7969786161343779700768) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 972878684850667656) (lf 8633886957998994522136) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 101717107957911) (lf 136351925076026) (lf 101717107957911) (lf 101717107957911)) (node (lf 122609976631447) (lf 101164465160204) (lf 122609976631447) (lf 122609976631447)) (node (lf 1728691) (lf 7674755353052736733222) (lf 1728691) (lf 1728691))) (node (node (lf 10625473221738958618640) (lf 9371756723147742019612) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 140200551866527) (lf 128658296356966) (lf 140200551866527) (lf 140200551866527)) (node (lf 105785658228184424395685918) (lf 972859988789870612) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3252619) (lf 999917876880851032) (lf 3252619) (lf 3252619)))) (node (node (node (lf 95117487743109) (lf 3350935) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879620745) (lf 102266661453876) (lf 11879620745) (lf 11879620745)) (node (lf 1053955576194228418) (lf 8855464095949909688410) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 128108608643239) (lf 7674755344256643710998) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1237015) (lf 3285391) (lf 1237015) (lf 1237015)) (node (lf 8781505959783715651750) (lf 102266795671606) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5839167571) (lf 7969714090555602108424) (lf 5839167571) (lf 5839167571)) (node (lf 140203907735787) (lf 7969903254934091546656) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 120409073868947) (lf 131951596797976) (lf 120409073868947) (lf 120409073868947)) (node (lf 9076626847213796245654) (lf 1867876) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526963769431) (lf 6272586616372495335436) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130743) (lf 7453376411968333201450) (lf 16712130743) (lf 16712130743))) (node (node (lf 1335331) (lf 131951865233436) (lf 1335331) (lf 1335331)) (node (lf 13356277955) (lf 119860995244116) (lf 13356277955) (lf 13356277955)) (node (lf 9371954918371161194702) (lf 909818389160312852) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3244301) (lf 8560181070686570725444) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 548899) (lf 3162395) (lf 548899) (lf 548899)) (node (lf 10773348927598900822020) (lf 8633886968994110799916) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 117111747289221) (lf 125359358771296) (lf 117111747289221) (lf 117111747289221)) (node (lf 123709622460577) (lf 1044946171204288532) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1433759) (lf 3490125) (lf 1433759) (lf 1433759)) (node (lf 1342130966965346338) (lf 126455917625396) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 1695823) (lf 9150666053121420951658) (lf 1695823) (lf 1695823)) (node (lf 66527500755045) (lf 7453277323980437848090) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 963857191877664914) (lf 3539321) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12148170915) (lf 131953610063926) (lf 12148170915) (lf 12148170915)) (node (lf 1531272257522516036) (lf 972878683709308936) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 62129856913489) (lf 8560145024297365651492) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10738704524) (lf 8043744270026546003992) (lf 10738704524) (lf 10738704524)) (node (lf 11584834533905444192282) (lf 136353669906516) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1117015867454554264) (lf 7969786150348663422988) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 69826438225983) (lf 8191264192615101841456) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 4630618117) (lf 3227943) (lf 4630618117) (lf 4630618117)) (node (lf 125905692565637) (lf 128654404042796) (lf 125905692565637) (lf 125905692565637)) (node (lf 1468229559387799623) (lf 139653681234026) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 15772442819) (lf 8560009908611962896406) (lf 15772442819) (lf 15772442819))) (node (node (lf 10805715085) (lf 3391835) (lf 10805715085) (lf 10805715085)) (node (lf 26941055131685) (lf 8486466143189543338036) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972619) (lf 792708304429285384) (lf 14966972619) (lf 14966972619)) (node (lf 58830516477995) (lf 8560199061995336056858) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 101715631349911) (lf 8633778871607937433624) (lf 101715631349911) (lf 101715631349911)) (node (lf 12148162724) (lf 131953878499386) (lf 12148162724) (lf 12148162724)) (node (lf 103367511432038939215151174) (lf 8560226073697495678984) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1085498367650955440) (lf 936849888703545382) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10671579287) (lf 6715425576528734748700) (lf 10671579287) (lf 10671579287)) (node (lf 1564735) (lf 139652607492186) (lf 1564735) (lf 1564735)) (node (lf 999919527894007962) (lf 8781559983183671934988) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2089209) (lf 972886383511928902) (lf 2089209) (lf 2089209)))) (node (node (node (lf 145137145610249) (lf 3424565) (lf 145137145610249) (lf 145137145610249)) (node (lf 1035927981531652258) (lf 8634058105779951190060) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12175328513094859710530) (lf 8412724221582542372950) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 125909249589412) (lf 8560081966206000955414) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 12013723795) (lf 3408231) (lf 12013723795) (lf 12013723795)) (node (lf 95119165653132) (lf 9371954894725486215220) (lf 95119165653132) (lf 95119165653132)) (node (lf 123709085573325) (lf 7969669054559328321544) (lf 123709085573325) (lf 123709085573325)) (node (lf 69826572574827) (lf 972878685319921696) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 50031738740763) (lf 100065759117336) (lf 50031738740763) (lf 50031738740763)) (node (lf 101717107859607) (lf 8265096210403906191418) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804653068439) (lf 909804095509004300) (lf 135804653068439) (lf 135804653068439)) (node (lf 8121147495) (lf 8781559997477323096102) (lf 8121147495) (lf 8121147495))) (node (node (lf 88521357631641) (lf 8264979100320919928860) (lf 88521357631641) (lf 88521357631641)) (node (lf 1144019321196298414) (lf 131957099724906) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 123710025195679) (lf 909811792090447892) (lf 123710025195679) (lf 123710025195679)) (node (lf 3482023) (lf 1071978769453793374) (lf 3482023) (lf 3482023)))) (node (node (node (lf 112711552868493) (lf 3342661) (lf 112711552868493) (lf 112711552868493)) (node (lf 15637717129) (lf 8633913994989921583156) (lf 15637717129) (lf 15637717129)) (node (lf 1679437) (lf 9371999951612480929882) (lf 1679437) (lf 1679437)) (node (lf 128108608413863) (lf 8781559988681230073878) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 47832447049751) (lf 3408241) (lf 47832447049751) (lf 47832447049751)) (node (lf 1369155862660481040) (lf 112162400469046) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 5839151123) (lf 7969732104954111623176) (lf 5839151123) (lf 5839151123)) (node (lf 132507192058063) (lf 8560226086891635212320) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 981886983818403986) (lf 116558433779736) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 101717107974297) (lf 2031736) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332287332377) (lf 8781343810401557757964) (lf 53332287332377) (lf 53332287332377)) (node (lf 16577781975) (lf 8560199070791429079082) (lf 16577781975) (lf 16577781975))) (node (node (lf 11208532131) (lf 126454307012636) (lf 11208532131) (lf 11208532131)) (node (lf 13624729795) (lf 131955623329876) (lf 13624729795) (lf 13624729795)) (node (lf 9371954918370892693662) (lf 1071950177184858132) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3211535) (lf 8560226106682844512324) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1597573) (lf 3293467) (lf 1597573) (lf 1597573)) (node (lf 15369281699) (lf 8412535047308448284716) (lf 15369281699) (lf 15369281699)) (node (lf 954875284410613892) (lf 139653010145376) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1859683) (lf 1071971067906097172) (lf 1859683) (lf 1859683))) (node (node (lf 1187857) (lf 3293521) (lf 1187857) (lf 1187857)) (node (lf 102815948431523) (lf 139650057355316) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449747535) (lf 5534653800828964536328) (lf 7449747535) (lf 7449747535)) (node (lf 1621361844068098150) (lf 936849887898239002) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 1253401) (lf 3359103) (lf 1253401) (lf 1253401)) (node (lf 12282388627) (lf 9371909859828724056118) (lf 12282388627) (lf 12282388627)) (node (lf 119311307530437) (lf 7453340364479616499720) (lf 119311307530437) (lf 119311307530437)) (node (lf 1657386792662138960) (lf 7674755351953225105444) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 4228128799) (lf 8486484142194890063896) (lf 4228128799) (lf 4228128799)) (node (lf 102816351084699) (lf 125358687682646) (lf 102816351084699) (lf 102816351084699)) (node (lf 1558297154224275482) (lf 936849886958714892) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 1720444884026638398) (lf 8781695110963702595632) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 9463472261) (lf 3162411) (lf 9463472261) (lf 9463472261)) (node (lf 161631833481250) (lf 112161729380396) (lf 161631833481250) (lf 161631833481250)) (node (lf 127008023109831) (lf 8043744303011894837332) (lf 127008023109831) (lf 127008023109831)) (node (lf 55531981545509) (lf 6494001593950499291158) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 11879456905) (lf 3277151) (lf 11879456905) (lf 11879456905)) (node (lf 24741897609229) (lf 8265123228703135580212) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040845519) (lf 972852292208459784) (lf 16040845519) (lf 16040845519)) (node (lf 1630361895557480490) (lf 7453223284083444187168) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 119309428007063) (lf 6641602569237720039448) (lf 119309428007063) (lf 119309428007063)) (node (lf 30239992635415) (lf 116560715481146) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441748167) (lf 8781695088973470040072) (lf 119311441748167) (lf 119311441748167)) (node (lf 811059) (lf 7453340380972290916390) (lf 811059) (lf 811059))) (node (node (lf 14966579351) (lf 7822230220953321111580) (lf 14966579351) (lf 14966579351)) (node (lf 1432179320012849182) (lf 131956428636256) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 69825498701915) (lf 738672804676943892) (lf 69825498701915) (lf 69825498701915)) (node (lf 2040033) (lf 972888582535184458) (lf 2040033) (lf 2040033)))) (node (node (node (lf 1155085) (lf 3522871) (lf 1155085) (lf 1155085)) (node (lf 15637733541) (lf 100067638165556) (lf 15637733541) (lf 15637733541)) (node (lf 129206509478091) (lf 9371972927815693402198) (lf 129206509478091) (lf 129206509478091)) (node (lf 61029942616103) (lf 999900282413105174) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 945853788618670227) (lf 3359083) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 12819243183) (lf 9371972909123995729972) (lf 12819243183) (lf 12819243183)) (node (lf 132506252353681) (lf 6272586614173472079880) (lf 132506252353681) (lf 132506252353681)) (node (lf 69826438324327) (lf 7453340377673756033056) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10404369013426501148690) (lf 1245208) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 100617327796375) (lf 8855473085556978401338) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571222) (lf 1044912086343385100) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8523800663) (lf 7969786166841337839658) (lf 8523800663) (lf 8523800663))) (node (node (lf 123705863938193) (lf 112160655638556) (lf 123705863938193) (lf 123705863938193)) (node (lf 9371806279240076607646) (lf 139654083887216) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 140202833862863) (lf 909815090625380372) (lf 140202833862863) (lf 140202833862863)) (node (lf 3178761) (lf 7453376422963449479230) (lf 3178761) (lf 3178761)))) (node (node (node (lf 112711552966797) (lf 3260743) (lf 112711552966797) (lf 112711552966797)) (node (lf 15637880969) (lf 117659824472116) (lf 15637880969) (lf 15637880969)) (node (lf 44535388872717) (lf 9150612004428334268512) (lf 44535388872717) (lf 44535388872717)) (node (lf 135805726941383) (lf 8781695096670051434518) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 10256777044239291973655) (lf 3391859) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 132503030849709) (lf 123157516910646) (lf 132503030849709) (lf 132503030849709)) (node (lf 14295916739) (lf 7453232278088559411208) (lf 14295916739) (lf 14295916739)) (node (lf 131407411994799) (lf 7453232293481722200100) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 18143888236557) (lf 126454038577176) (lf 18143888236557) (lf 18143888236557)) (node (lf 136901614297241) (lf 123158993305676) (lf 136901614297241) (lf 136901614297241)) (node (lf 123709622509781) (lf 7453223273088327909388) (lf 123709622509781) (lf 123709622509781)) (node (lf 2039929) (lf 936849889374634032) (lf 2039929) (lf 2039929))) (node (node (lf 11476983971) (lf 8486457122796149047324) (lf 11476983971) (lf 11476983971)) (node (lf 15235375299) (lf 123159664394326) (lf 15235375299) (lf 15235375299)) (node (lf 53332690018337) (lf 111063023042580) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326223) (lf 8191264204709729747014) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 106663500726404) (lf 3277089) (lf 106663500726404) (lf 106663500726404)) (node (lf 12148121765) (lf 1409068) (lf 12148121765) (lf 12148121765)) (node (lf 1630279) (lf 136354743648356) (lf 1630279) (lf 1630279)) (node (lf 6913024067) (lf 6272586621870053474326) (lf 6913024067) (lf 6913024067))) (node (node (lf 5435957261) (lf 3424597) (lf 5435957261) (lf 5435957261)) (node (lf 129205167055019) (lf 8265096207105371308084) (lf 129205167055019) (lf 129205167055019)) (node (lf 6375989319) (lf 6493884492663606050824) (lf 6375989319) (lf 6375989319)) (node (lf 16175145191) (lf 7453340374375221149722) (lf 16175145191) (lf 16175145191))) (node (node (lf 18143619768329) (lf 3473791) (lf 18143619768329) (lf 18143619768329)) (node (lf 1482805) (lf 1523770) (lf 1482805) (lf 1482805)) (node (lf 14497259716) (lf 7969876220142187741192) (lf 14497259716) (lf 14497259716)) (node (lf 132507192074449) (lf 7453250308979743342630) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 6375596059) (lf 9371954879332323426328) (lf 6375596059) (lf 6375596059)) (node (lf 102816283967642) (lf 136353804124246) (lf 102816283967642) (lf 102816283967642)) (node (lf 122610245066955) (lf 1071957875780075532) (lf 122610245066955) (lf 122610245066955)) (node (lf 17114718431) (lf 1044939579503476798) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 13221601413) (lf 3309867) (lf 13221601413) (lf 13221601413)) (node (lf 1324114369164140578) (lf 126455380754476) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 126458200178887) (lf 8265123246295321624660) (lf 126458200178887) (lf 126458200178887)) (node (lf 1603336999258325028) (lf 6494019608349008805910) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 14027202705) (lf 3440993) (lf 14027202705) (lf 14027202705)) (node (lf 3288702989) (lf 8855419039062914973748) (lf 3288702989) (lf 3288702989)) (node (lf 62127843434573) (lf 6051207670890045292552) (lf 62127843434573) (lf 62127843434573)) (node (lf 129207851638955) (lf 828755800662294560) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 119309428007049) (lf 98966247473176) (lf 119309428007049) (lf 119309428007049)) (node (lf 65424633159703) (lf 125356808634426) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415303) (lf 738667307118788620) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023635) (lf 7969876236634862157862) (lf 2023635) (lf 2023635))) (node (node (lf 18143888220177) (lf 8486313007608072929308) (lf 18143888220177) (lf 18143888220177)) (node (lf 105015911309487) (lf 128658162139236) (lf 105015911309487) (lf 105015911309487)) (node (lf 52232909938767) (lf 101165136265236) (lf 52232909938767) (lf 52232909938767)) (node (lf 3187075) (lf 972891881070067792) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9887797112474236461060) (lf 3211583) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 12416508041) (lf 8264961099116549947444) (lf 12416508041) (lf 12416508041)) (node (lf 129206509461699) (lf 8412724223781565628506) (lf 129206509461699) (lf 129206509461699)) (node (lf 61029808136231) (lf 7453367393773962166294) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 46732801187861) (lf 3506539) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040452267) (lf 9150639001836842729524) (lf 16040452267) (lf 16040452267)) (node (lf 8855446076609906966672) (lf 8781343808202534502408) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 13503584177088541573198) (lf 8191237162221244547104) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 102814874558611) (lf 119856968712216) (lf 102814874558611) (lf 102814874558611)) (node (lf 135801968320663) (lf 1736788) (lf 135801968320663) (lf 135801968320663)) (node (lf 1777753) (lf 6493929530858903093260) (lf 1777753) (lf 1777753)) (node (lf 7986667575) (lf 1044936280029069354) (lf 7986667575) (lf 7986667575))) (node (node (lf 1008894837821505688) (lf 123155772080156) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 5033746499) (lf 125358016593996) (lf 5033746499) (lf 5033746499)) (node (lf 140202699612367) (lf 1044923081459761172) (lf 140202699612367) (lf 140202699612367)) (node (lf 3293449) (lf 8191264200311683235902) (lf 3293449) (lf 3293449)))) (node (node (node (lf 918828892453732493) (lf 3195211) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1044936279761125512) (lf 126455917625396) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 114912724082829) (lf 9372026976508780085344) (lf 114912724082829) (lf 114912724082829)) (node (lf 9076870068535266394310) (lf 8781388854094412939290) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 100615985504407) (lf 3539315) (lf 100615985504407) (lf 100615985504407)) (node (lf 132503030833297) (lf 131953610063926) (lf 132503030833297) (lf 132503030833297)) (node (lf 14430134419) (lf 7674611221371986198536) (lf 14430134419) (lf 14430134419)) (node (lf 140203773452463) (lf 7453277329477995986980) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 18143888187405) (lf 139648178307096) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711622809) (lf 139651667968076) (lf 16711622809) (lf 16711622809)) (node (lf 136903762043033) (lf 7453232280287582666764) (lf 136903762043033) (lf 136903762043033)) (node (lf 206716307046488) (lf 7453340386469849055280) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 15235113123) (lf 9371900838335818137628) (lf 15235113123) (lf 15235113123)) (node (lf 55531042021443) (lf 136353804124246) (lf 55531042021443) (lf 55531042021443)) (node (lf 1585320401457315872) (lf 127555697704980) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3277077) (lf 8781695128555888640080) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 548869) (lf 3277079) (lf 548869) (lf 548869)) (node (lf 10773132750418740527108) (lf 7822230229749414133804) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125907840311491) (lf 131956025983066) (lf 125907840311491) (lf 125907840311491)) (node (lf 123710025113761) (lf 936859778536783892) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1302673) (lf 3391821) (lf 1302673) (lf 1302673)) (node (lf 1342104577746755618) (lf 116560312827956) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 114362968260748) (lf 9371999958209550696550) (lf 114362968260748) (lf 114362968260748)) (node (lf 9076870067985174806694) (lf 7453250302382673575962) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 118209782145171) (lf 3449251) (lf 118209782145171) (lf 118209782145171)) (node (lf 3959873587) (lf 119858981978166) (lf 3959873587) (lf 3959873587)) (node (lf 48933972369429) (lf 891813890416492552) (lf 48933972369429) (lf 48933972369429)) (node (lf 9372026984762097385646) (lf 1044936279626416164) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10738704538) (lf 8855392002071987912728) (lf 10738704538) (lf 10738704538)) (node (lf 34638576115755) (lf 126458065109076) (lf 34638576115755) (lf 34638576115755)) (node (lf 9150593986187843240088) (lf 7231916387398939181068) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 136904835801273) (lf 7453376415266868084784) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 4630585349) (lf 3309861) (lf 4630585349) (lf 4630585349)) (node (lf 15369281669) (lf 123156845821996) (lf 15369281669) (lf 15369281669)) (node (lf 1468220762757849154) (lf 139653412798566) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 15772475619) (lf 7453205264187376533526) (lf 15772475619) (lf 15772475619))) (node (node (lf 5436088337) (lf 3490135) (lf 5436088337) (lf 5436088337)) (node (lf 1053944578930204834) (lf 9150539922645040398388) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 14966989007) (lf 693629111150739464) (lf 14966989007) (lf 14966989007)) (node (lf 1925227) (lf 7674755346455666966554) (lf 1925227) (lf 1925227))) (node (node (lf 48929945329673) (lf 85772107743256) (lf 48929945329673) (lf 48929945329673)) (node (lf 101167217918116) (lf 125356808634426) (lf 101167217918116) (lf 101167217918116)) (node (lf 52232641470535) (lf 8191264170624869285896) (lf 52232641470535) (lf 52232641470535)) (node (lf 16175145169) (lf 7969786164642314584102) (lf 16175145169) (lf 16175145169))) (node (node (lf 10805829783) (lf 94568469331996) (lf 10805829783) (lf 10805829783)) (node (lf 434205) (lf 128657491050586) (lf 434205) (lf 434205)) (node (lf 122060489244826) (lf 7674755338759085572108) (lf 122060489244826) (lf 122060489244826)) (node (lf 140204310257855) (lf 1044942878038360132) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1188963496839159812) (lf 3309873) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 15503581351) (lf 8412679162496524402732) (lf 15503581351) (lf 15503581351)) (node (lf 58829979639883) (lf 8486484176279750525014) (lf 58829979639883) (lf 58829979639883)) (node (lf 127558718603460) (lf 7453277321781414592534) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 1812127763) (lf 3424613) (lf 1812127763) (lf 1812127763)) (node (lf 792728653582860428) (lf 8634085131775761973300) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12396716465226540220432) (lf 7231799291609604079624) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1071985919098699946) (lf 8781442900588476366880) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 972878685320454280) (lf 8855247886883911794712) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 105015777091751) (lf 139650460008506) (lf 105015777091751) (lf 105015777091751)) (node (lf 118211661586583) (lf 855760899175251980) (lf 118211661586583) (lf 118211661586583)) (node (lf 135255098540210) (lf 7969903258232626429990) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 87046200935750735069642768) (lf 100066027552796) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 140200551833775) (lf 131956831289446) (lf 140200551833775) (lf 140200551833775)) (node (lf 105785658223678075989245982) (lf 1044917583901540372) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3260675) (lf 1044953873154637912) (lf 3260675) (lf 3260675)))) (node (node (node (lf 112709673787525) (lf 3457347) (lf 112709673787525) (lf 112709673787525)) (node (lf 15637815461) (lf 7822257255745224917044) (lf 15637815461) (lf 15637815461)) (node (lf 1053962173398221003) (lf 9371972930014716657754) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 131407277777095) (lf 7969903249436533407766) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 30238650343447) (lf 3309935) (lf 30238650343447) (lf 30238650343447)) (node (lf 1450033) (lf 102266795671606) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 8560009900915381501960) (lf 6107603027) (lf 6107603027)) (node (lf 132507192090831) (lf 8191264183819008819232) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 837756402579759250) (lf 136349643374616) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 9076653869361651826838) (lf 1884262) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348761) (lf 6493947545257412608012) (lf 53332287348761) (lf 53332287348761)) (node (lf 17114783975) (lf 7674755355251759988778) (lf 17114783975) (lf 17114783975))) (node (node (lf 2617548835) (lf 136349911810076) (lf 2617548835) (lf 2617548835)) (node (lf 13624713411) (lf 123159530176596) (lf 13624713411) (lf 13624713411)) (node (lf 8265145767599913156766) (lf 972868784883023892) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3260685) (lf 8560199085085080240196) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1161964990027153412) (lf 3195163) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 10773348927599370608644) (lf 8855247897879028072492) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 125907840311429) (lf 128657893703776) (lf 125907840311429) (lf 125907840311429)) (node (lf 15101272225) (lf 1071967769371164692) (lf 15101272225) (lf 15101272225))) (node (node (lf 1695903) (lf 3178833) (lf 1695903) (lf 1695903)) (node (lf 96218878664867) (lf 128654940913716) (lf 96218878664867) (lf 96218878664867)) (node (lf 5436465227) (lf 9372063010803357253738) (lf 5436465227) (lf 5436465227)) (node (lf 66528037642343) (lf 7674638252865355120666) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 963870386017198226) (lf 3187075) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12148170899) (lf 136351656640566) (lf 12148170899) (lf 12148170899)) (node (lf 1531272257522515988) (lf 999900281473581064) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 62129856913457) (lf 8781505953182282924068) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1302559) (lf 8265105198911463276568) (lf 1302559) (lf 1302559)) (node (lf 105015911276715) (lf 139652204838996) (lf 105015911276715) (lf 105015911276715)) (node (lf 1794139) (lf 8781442889593360089100) (lf 1794139) (lf 1794139)) (node (lf 1720444884563640414) (lf 8560199074089963962416) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 2483200005) (lf 3260711) (lf 2483200005) (lf 2483200005)) (node (lf 125906229436549) (lf 131952938975276) (lf 125906229436549) (lf 125906229436549)) (node (lf 12027736550504854511682) (lf 136355548954736) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15772442787) (lf 6125057705276382412822) (lf 15772442787) (lf 15772442787))) (node (node (lf 11879456909) (lf 3440987) (lf 11879456909) (lf 11879456909)) (node (lf 3288703019) (lf 8855401024664405458996) (lf 3288703019) (lf 3288703019)) (node (lf 16040714443) (lf 101164196724744) (lf 16040714443) (lf 16040714443)) (node (lf 1630363545429098570) (lf 8781559990880253329434) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 119307817394327) (lf 8855139800492854706200) (lf 119307817394327) (lf 119307817394327)) (node (lf 12349513892) (lf 136351925076026) (lf 12349513892) (lf 12349513892)) (node (lf 103367511432038939215151126) (lf 8781587002582412951560) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974947) (lf 972878685722574886) (lf 974947) (lf 974947))) (node (node (lf 12819095707) (lf 98966515908636) (lf 12819095707) (lf 12819095707)) (node (lf 34638576148511) (lf 125359358771296) (lf 34638576148511) (lf 34638576148511)) (node (lf 1826911) (lf 8560262104693537964044) (lf 1826911) (lf 1826911)) (node (lf 2089201) (lf 999907981276201030) (lf 2089201) (lf 2089201)))) (node (node (node (lf 9731907717) (lf 3359031) (lf 9731907717) (lf 9731907717)) (node (lf 11879637157) (lf 8855419034664868462636) (lf 11879637157) (lf 11879637157)) (node (lf 12175328519692063703115) (lf 8486511197877514797142) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 127558718357668) (lf 909828289865531414) (lf 127558718357668) (lf 127558718357668))) (node (node (lf 14161207443) (lf 3457383) (lf 14161207443) (lf 14161207443)) (node (lf 96768634421388) (lf 8634103146174271488052) (lf 96768634421388) (lf 96768634421388)) (node (lf 132505178595533) (lf 8559964864919107715080) (lf 132505178595533) (lf 132505178595533)) (node (lf 69826572574823) (lf 999900283084193824) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10404224882845128286226) (lf 9150404799263056248856) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 135802102669479) (lf 8855392020763685584954) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116066455) (lf 936825693675880460) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147479) (lf 8781623047872106397734) (lf 8121147479) (lf 8121147479))) (node (node (lf 123705863954589) (lf 8412553052910864777244) (lf 123705863954589) (lf 123705863954589)) (node (lf 1144019321196298398) (lf 136355146301546) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 123710025162959) (lf 738678302235164692) (lf 123710025162959) (lf 123710025162959)) (node (lf 3514795) (lf 1071984267011932264) (lf 3514795) (lf 3514795)))) (node (node (node (lf 95118293049477) (lf 3162439) (lf 95118293049477) (lf 95118293049477)) (node (lf 12416589961) (lf 1474612) (lf 12416589961) (lf 12416589961)) (node (lf 44535388921925) (lf 9372026973210245202010) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407143526599) (lf 7969930271034297679894) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10256632915856673923090) (lf 3457393) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 1369155862660481040) (lf 116560447045686) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 6107586627) (lf 8781388844198808289288) (lf 6107586627) (lf 6107586627)) (node (lf 132507192058031) (lf 8781587015776552484896) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 981886983952621714) (lf 117657945423896) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 136901614297269) (lf 2080894) (lf 136901614297269) (lf 136901614297269)) (node (lf 66526426865689) (lf 828750301761896460) (lf 66526426865689) (lf 66526426865689)) (node (lf 16577781943) (lf 8781559999676346351658) (lf 16577781943) (lf 16577781943))) (node (node (lf 11476967587) (lf 131951865233436) (lf 11476967587) (lf 11476967587)) (node (lf 14161600707) (lf 136353669906516) (lf 14161600707) (lf 14161600707)) (node (lf 9371950412022486253726) (lf 909823886718533652) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3244303) (lf 8191327254005001420868) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1335443) (lf 3178785) (lf 1335443) (lf 1335443)) (node (lf 99517413499043) (lf 8855256905078282829868) (lf 99517413499043) (lf 99517413499043)) (node (lf 1026932878448541828) (lf 126459138850916) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 6913040483) (lf 999917870841004052) (lf 6913040483) (lf 6913040483))) (node (node (lf 1140957193) (lf 3342673) (lf 1140957193) (lf 1140957193)) (node (lf 129204227498147) (lf 7822338320538517733428) (lf 129204227498147) (lf 129204227498147)) (node (lf 5302214727) (lf 5682227753418909384712) (lf 5302214727) (lf 5302214727)) (node (lf 132506789404901) (lf 972878684917268506) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 18143619768341) (lf 3383707) (lf 18143619768341) (lf 18143619768341)) (node (lf 12550824099) (lf 9371927874227233570870) (lf 12550824099) (lf 12550824099)) (node (lf 118761551708356) (lf 7969849198544423469064) (lf 118761551708356) (lf 118761551708356)) (node (lf 1657386792662138928) (lf 7969903257133114802212) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 6375612447) (lf 8634058094784834912280) (lf 6375612447) (lf 6375612447)) (node (lf 104466155454634) (lf 126458199326806) (lf 104466155454634) (lf 104466155454634)) (node (lf 1558297154224209946) (lf 972878683977744396) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 17114783983) (lf 909831590682116158) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 11074084997) (lf 3195179) (lf 11074084997) (lf 11074084997)) (node (lf 161635054706722) (lf 116559775957036) (lf 161635054706722) (lf 161635054706722)) (node (lf 117661570228418) (lf 8265105231896812109908) (lf 117661570228418) (lf 117661570228418)) (node (lf 57731139018789) (lf 7453232285785140805654) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 14026940553) (lf 3318163) (lf 14026940553) (lf 14026940553)) (node (lf 3020251149) (lf 8412697181293080428596) (lf 3020251149) (lf 3020251149)) (node (lf 8781650092566125297862) (lf 1044909887320129544) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 131407411962059) (lf 7969732118148251156512) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 101715631349897) (lf 94568200896536) (lf 101715631349897) (lf 101715631349897)) (node (lf 34638307581975) (lf 117660227125306) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441748119) (lf 675616911396077580) (lf 119311441748119) (lf 119311441748119)) (node (lf 679987) (lf 7969849215037097885734) (lf 679987) (lf 679987))) (node (node (lf 14966841503) (lf 7896017197248293535772) (lf 14966841503) (lf 14966841503)) (node (lf 1432213954964701214) (lf 136354475212896) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 69825498701911) (lf 747680004065902612) (lf 69825498701911) (lf 69825498701911)) (node (lf 1974497) (lf 999910180299456586) (lf 1974497) (lf 1974497)))) (node (node (node (lf 42334217707533) (lf 3391803) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416589991) (lf 7822239241346715402292) (lf 12416589991) (lf 12416589991)) (node (lf 120410282221763) (lf 9371981935014948159574) (lf 120410282221763) (lf 120410282221763)) (node (lf 65427989127207) (lf 1044936278686892054) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 29139004497941) (lf 3391851) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040468655) (lf 8855473082258443518004) (lf 16040468655) (lf 16040468655)) (node (lf 1080987069898670284) (lf 6493947543058389352456) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 69826438324303) (lf 7969849211738563002400) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 87421711769747) (lf 112160387203096) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015642742935) (lf 9371981919621785370682) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076770979996205891734) (lf 1071933684510261260) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523800631) (lf 909828291207708714) (lf 8523800631) (lf 8523800631))) (node (node (lf 123705863905425) (lf 116558702215196) (lf 123705863905425) (lf 123705863905425)) (node (lf 1597507) (lf 139654620758136) (lf 1597507) (lf 1597507)) (node (lf 122610245099727) (lf 936836688792256532) (lf 122610245099727) (lf 122610245099727)) (node (lf 3211529) (lf 7969885257028256448574) (lf 3211529) (lf 3211529)))) (node (node (node (lf 774704907479523460) (lf 3293511) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 828759099600830600) (lf 119858847760436) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1495239061920104516) (lf 9371972933313251541088) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 135805726941351) (lf 828750302701420570) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 10256777044239291965458) (lf 3424627) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 16174686383) (lf 125356540198966) (lf 16174686383) (lf 16174686383)) (node (lf 14295916691) (lf 7674593206973476683784) (lf 14295916691) (lf 14295916691)) (node (lf 140203773485263) (lf 7969741127546529169444) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 2214830107) (lf 128653061865496) (lf 2214830107) (lf 2214830107)) (node (lf 12416622745) (lf 125358016593996) (lf 12416622745) (lf 12416622745)) (node (lf 136903762043093) (lf 7969732107153134878732) (lf 136903762043093) (lf 136903762043093)) (node (lf 1693419988264484952) (lf 972878686393663536) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 12013854883) (lf 8634031075386093895708) (lf 12013854883) (lf 12013854883)) (node (lf 8338874188302428700867) (lf 126458199326806) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332689952801) (lf 114361557975060) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178773) (lf 8191327257303536304202) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1089541) (lf 3178789) (lf 1089541) (lf 1089541)) (node (lf 11611185285) (lf 112161729380396) (lf 11611185285) (lf 11611185285)) (node (lf 47834057990211) (lf 139653278580836) (lf 47834057990211) (lf 47834057990211)) (node (lf 15504023779) (lf 6493947550754970746902) (lf 15504023779) (lf 15504023779))) (node (node (lf 2214731785) (lf 3473749) (lf 2214731785) (lf 2214731785)) (node (lf 129205167022243) (lf 8412670159695316156468) (lf 129205167022243) (lf 129205167022243)) (node (lf 7449731143) (lf 7453115184498247565320) (lf 7449731143) (lf 7449731143)) (node (lf 16712016103) (lf 7969849208440028119066) (lf 16712016103) (lf 16712016103))) (node (node (lf 48930482233367) (lf 3506559) (lf 48930482233367) (lf 48930482233367)) (node (lf 29140480991253) (lf 112162668904506) (lf 29140480991253) (lf 29140480991253)) (node (lf 1761367) (lf 7453376393276635529224) (lf 1761367) (lf 1761367)) (node (lf 132507192074417) (lf 7969759143044550311974) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 4228112407) (lf 8855464059666025971736) (lf 4228112407) (lf 4228112407)) (node (lf 483381) (lf 139652339056726) (lf 483381) (lf 483381)) (node (lf 122610245066907) (lf 7453340366678639755276) (lf 122610245066907) (lf 122610245066907)) (node (lf 17114718399) (lf 909834889216999492) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 13221798021) (lf 3178801) (lf 13221798021) (lf 13221798021)) (node (lf 11745419427) (lf 128654404042796) (lf 11745419427) (lf 11745419427)) (node (lf 1035945575865442498) (lf 9371927890719907987540) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1603338648727093284) (lf 7453250300183650320406) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 7674638256168252833928) (lf 3490145) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 97318390292645) (lf 9150566944242804670516) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192783) (lf 6124994647185017716744) (lf 62128917192783) (lf 62128917192783)) (node (lf 130857656139978) (lf 7453250305681208459296) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 828750302635278472) (lf 98966247473176) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11437512784544503578662) (lf 126456320278586) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 119311441649815) (lf 747674506507747340) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023603) (lf 8560172046994641551398) (lf 2023603) (lf 2023603))) (node (node (lf 53328528777241) (lf 8633886960198017777692) (lf 53328528777241) (lf 53328528777241)) (node (lf 105015911309471) (lf 131956697071716) (lf 105015911309471) (lf 105015911309471)) (node (lf 69825364451415) (lf 882787994900283412) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195139) (lf 999913478834339920) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9887797121270329483268) (lf 3244351) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 15637880999) (lf 8412535051706494795828) (lf 15637880999) (lf 15637880999)) (node (lf 129207314800843) (lf 8486511200076538052698) (lf 129207314800843) (lf 129207314800843)) (node (lf 108203214782563847118798918) (lf 7969876227838769135638) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 83417800140907063963435012) (lf 3162479) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819226791) (lf 9371999930721760002100) (lf 12819226791) (lf 12819226791)) (node (lf 1080987069898670224) (lf 828750301493461000) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 13503584177088541540430) (lf 8560172043696106668064) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 120407060603027) (lf 125354526933016) (lf 120407060603027) (lf 120407060603027)) (node (lf 7010591510958326464662) (lf 1753174) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287348821) (lf 7453160222693544607756) (lf 53332287348821) (lf 53332287348821)) (node (lf 17114800375) (lf 7453340383171314171946) (lf 17114800375) (lf 17114800375))) (node (node (lf 1008894837821505680) (lf 125354795368476) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 6644359235) (lf 131955086458956) (lf 6644359235) (lf 6644359235)) (node (lf 140202699612319) (lf 909817289648668692) (lf 140202699612319) (lf 140202699612319)) (node (lf 3326217) (lf 8560199081786545356862) (lf 3326217) (lf 3326217)))) (node (node (node (lf 253969) (lf 3244363) (lf 253969) (lf 253969)) (node (lf 1044936280432230536) (lf 128654940913716) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 112713566560397) (lf 9372063005305799114848) (lf 112713566560397) (lf 112713566560397)) (node (lf 9076870068535266394278) (lf 6494001596149522546714) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 118208171548823) (lf 3252619) (lf 118208171548823) (lf 118208171548823)) (node (lf 16174686353) (lf 136351656640566) (lf 16174686353) (lf 16174686353)) (node (lf 14698569923) (lf 7969759126551875895304) (lf 14698569923) (lf 14698569923)) (node (lf 9372026984762366017742) (lf 7969786163542802956324) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 2214830101) (lf 9150503878454858579992) (lf 2214830101) (lf 2214830101)) (node (lf 1116994424628740248) (lf 117661971955796) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 123709622493337) (lf 6494019602851450667020) (lf 123709622493337) (lf 123709622493337)) (node (lf 16712130793) (lf 7969849220534656024624) (lf 16712130793) (lf 16712130793))) (node (node (lf 8338730055520019054755) (lf 8486484144393913319452) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55531042086981) (lf 139652339056726) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401054597152) (lf 130854232637460) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3326229) (lf 8560289168072744091736) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 286739) (lf 3293463) (lf 286739) (lf 286739)) (node (lf 10773348927599370608674) (lf 8043591158634331406380) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 125908377182403) (lf 136354072559706) (lf 125908377182403) (lf 125908377182403)) (node (lf 15101321377) (lf 972888576092618772) (lf 15101321377) (lf 15101321377))) (node (node (lf 1433745) (lf 3440973) (lf 1433745) (lf 1433745)) (node (lf 1342130966025822242) (lf 117659824472116) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 112713499443340) (lf 9150666050922397696102) (lf 112713499443340) (lf 112713499443340)) (node (lf 1908841) (lf 7674611231267590848538) (lf 1908841) (lf 1908841))) (node (node (lf 118209782210711) (lf 3473785) (lf 118209782210711) (lf 118209782210711)) (node (lf 12282405043) (lf 125356540198966) (lf 12282405043) (lf 12282405043)) (node (lf 46734814781461) (lf 909828288926007304) (lf 46734814781461) (lf 46734814781461)) (node (lf 9372022478413690945710) (lf 7453340379872779288612) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 87971467575436) (lf 9150539907251877609496) (lf 87971467575436) (lf 87971467575436)) (node (lf 34638576050203) (lf 128657088397396) (lf 34638576050203) (lf 34638576050203)) (node (lf 1117012018962530456) (lf 7453277316283856453644) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 1121531562716496056) (lf 7674755358550294872112) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 1409392645) (lf 3162407) (lf 1409392645) (lf 1409392645)) (node (lf 99517413499013) (lf 125355869110316) (lf 99517413499013) (lf 99517413499013)) (node (lf 1468229558850871362) (lf 131957099724906) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 15504007363) (lf 7674566193072293806102) (lf 15504007363) (lf 15504007363))) (node (node (lf 5436219409) (lf 3342681) (lf 5436219409) (lf 5436219409)) (node (lf 1053944579064422562) (lf 9371900851529957670964) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 16040730831) (lf 720650709317615624) (lf 16040730831) (lf 16040730831)) (node (lf 61030076801099) (lf 7969903251635556663322) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 48930482233353) (lf 8412417942723020161048) (lf 48930482233353) (lf 48930482233353)) (node (lf 12349513906) (lf 126456320278586) (lf 12349513906) (lf 12349513906)) (node (lf 65427317907527) (lf 8560199052099731406856) (lf 65427317907527) (lf 65427317907527)) (node (lf 16175145137) (lf 8781442903887011250214) (lf 16175145137) (lf 16175145137))) (node (node (lf 12819112095) (lf 7822194192156302082076) (lf 12819112095) (lf 12819112095)) (node (lf 368669) (lf 131956025983066) (lf 368669) (lf 368669)) (node (lf 122060489179290) (lf 7969903243938975268876) (lf 122060489179290) (lf 122060489179290)) (node (lf 140203773386943) (lf 909835988728627270) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 145136608681988) (lf 3326257) (lf 145136608681988) (lf 145136608681988)) (node (lf 15503646887) (lf 9371909854331165917228) (lf 15503646887) (lf 15503646887)) (node (lf 58829979607107) (lf 8855419057754612645974) (lf 58829979607107) (lf 58829979607107)) (node (lf 127558718603428) (lf 7674638250666331865110) (lf 127558718603428) (lf 127558718603428))) (node (node (lf 5570256915) (lf 3457381) (lf 5570256915) (lf 5570256915)) (node (lf 96768634470564) (lf 8855446060660679245876) (lf 96768634470564) (lf 96768634470564)) (node (lf 101553901350691461298487312) (lf 7453160220494521352200) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1957999) (lf 909828290536620064) (lf 1957999) (lf 1957999))) (node (node (lf 1269787) (lf 9150395792063801491480) (lf 1269787) (lf 1269787)) (node (lf 105015777091735) (lf 7822338323837052616762) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804653068487) (lf 882782497342128140) (lf 135804653068487) (lf 135804653068487)) (node (lf 2023543) (lf 8191264187117543702566) (lf 2023543) (lf 2023543))) (node (node (lf 10625756950164884652048) (lf 102265050841116) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 140200551833759) (lf 136354877866086) (lf 140200551833759) (lf 140200551833759)) (node (lf 123710025195735) (lf 1071939182068416532) (lf 123710025195735) (lf 123710025195735)) (node (lf 3293443) (lf 1071975470918910040) (lf 3293443) (lf 3293443)))) (node (node (node (lf 95118293082253) (lf 3195205) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416491657) (lf 8264979113515059462196) (lf 12416491657) (lf 12416491657)) (node (lf 1053962173263995074) (lf 8634112174264247173210) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 131407277777063) (lf 8191264178321450680342) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 47830836387863) (lf 3342703) (lf 47830836387863) (lf 47830836387863)) (node (lf 62125695672337) (lf 8633913996089433210934) (lf 62125695672337) (lf 62125695672337)) (node (lf 5704933443) (lf 7453223270889304653832) (lf 5704933443) (lf 5704933443)) (node (lf 132507192090799) (lf 8560199065293870940192) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 981871590655615122) (lf 139648178307096) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 9076653868811560468630) (lf 1917034) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426882073) (lf 828747003226963980) (lf 66526426882073) (lf 66526426882073)) (node (lf 17114783959) (lf 7969903260431649685546) (lf 17114783959) (lf 17114783959))) (node (node (lf 2885984291) (lf 139648446742556) (lf 2885984291) (lf 2885984291)) (node (lf 14161584323) (lf 126458065109076) (lf 14161584323) (lf 14161584323)) (node (lf 9371954918371161194654) (lf 792726996127137812) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3293453) (lf 7969930296323065118788) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1204357) (lf 3244315) (lf 1204357) (lf 1204357)) (node (lf 11611185315) (lf 9150395803058917769260) (lf 11611185315) (lf 11611185315)) (node (lf 125908377182341) (lf 131956428636256) (lf 125908377182341) (lf 125908377182341)) (node (lf 15101206689) (lf 972891874627551252) (lf 15101206689) (lf 15101206689))) (node (node (lf 1695919) (lf 3211601) (lf 1695919) (lf 1695919)) (node (lf 102816082665643) (lf 131953475846196) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436465223) (lf 9372063014101892137072) (lf 5436465223) (lf 5436465223)) (node (lf 66528037642341) (lf 8781442897289941483546) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 963870386419859607) (lf 3219847) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12550856883) (lf 139650191573046) (lf 12550856883) (lf 12550856883)) (node (lf 1531270608053633044) (lf 1044936277747367944) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 62129856716849) (lf 7453367401470543560740) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2214846491) (lf 9371909843336049639448) (lf 2214846491) (lf 2214846491)) (node (lf 105015911276699) (lf 119861129461846) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232909840411) (lf 891813890684928012) (lf 52232909840411) (lf 52232909840411)) (node (lf 1720444884563640382) (lf 8781560002974881234992) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 4630683653) (lf 3309863) (lf 4630683653) (lf 4630683653)) (node (lf 8412526040113556504708) (lf 136350985551916) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127007486173379) (lf 139654083887216) (lf 127007486173379) (lf 127007486173379)) (node (lf 8634112179769926238370) (lf 7453223278585886048278) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 14026940557) (lf 3473755) (lf 14026940557) (lf 14026940557)) (node (lf 26941055131661) (lf 9150548929844295155764) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972615) (lf 909801896485748744) (lf 14966972615) (lf 14966972615)) (node (lf 1630363545429098538) (lf 8781587012478017601562) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 101715094462601) (lf 9150287705672744402968) (lf 101715094462601) (lf 101715094462601)) (node (lf 1499191) (lf 139650460008506) (lf 1499191) (lf 1499191)) (node (lf 103367511405016791359471638) (lf 8560262102494514708488) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 974931) (lf 999900283486847014) (lf 974931) (lf 974931))) (node (node (lf 14966579355) (lf 98966515908636) (lf 14966579355) (lf 14966579355)) (node (lf 69823216705591) (lf 126458870415456) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690034775) (lf 8781695091172493295628) (lf 53332690034775) (lf 53332690034775)) (node (lf 2089185) (lf 1044943977549987910) (lf 2089185) (lf 2089185)))) (node (node (node (lf 10268778629) (lf 3408183) (lf 10268778629) (lf 10268778629)) (node (lf 12416508069) (lf 8855491092258906521644) (lf 12416508069) (lf 12416508069)) (node (lf 12175328519692063694914) (lf 8855446079352376918102) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1892455) (lf 936849887629803542) (lf 1892455) (lf 1892455))) (node (node (lf 12013756563) (lf 3309929) (lf 12013756563) (lf 12013756563)) (node (lf 11879702699) (lf 8855464075059188760628) (lf 11879702699) (lf 11879702699)) (node (lf 123709085556881) (lf 8781325793804024987656) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129856897103) (lf 1044936279357980704) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10404368998033204142098) (lf 102264782405656) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 135802102669463) (lf 8265123232001670463546) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061571270) (lf 972854491231715340) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147447) (lf 7453277332776530870314) (lf 8121147447) (lf 8121147447))) (node (node (lf 88521223381137) (lf 8633913981795782049820) (lf 88521223381137) (lf 88521223381137)) (node (lf 1144019321196232862) (lf 139653681234026) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 140202833862871) (lf 747685501624123412) (lf 140202833862871) (lf 140202833862871)) (node (lf 3547567) (lf 7453367415764194721854) (lf 3547567) (lf 3547567)))) (node (node (node (lf 112710479093893) (lf 3211591) (lf 112710479093893) (lf 112710479093893)) (node (lf 15637881009) (lf 112162266251316) (lf 15637881009) (lf 15637881009)) (node (lf 44535388921869) (lf 9372063002007264231514) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407143526567) (lf 8560262110191096102934) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 10256777031044749778962) (lf 3482023) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 167133284016144) (lf 117659958689846) (lf 167133284016144) (lf 167133284016144)) (node (lf 14430150867) (lf 6494001586253917896712) (lf 14430150867) (lf 14430150867)) (node (lf 140203773485287) (lf 8560262115688654241824) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1286173) (lf 123155503644696) (lf 1286173) (lf 1286173)) (node (lf 12416639129) (lf 116561923440716) (lf 12416639129) (lf 12416639129)) (node (lf 66526963769369) (lf 7453205258689818394636) (lf 66526963769369) (lf 66526963769369)) (node (lf 16577650871) (lf 8781695107665167712298) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013838499) (lf 136349911810076) (lf 12013838499) (lf 12013838499)) (node (lf 15235342531) (lf 139652204838996) (lf 15235342531) (lf 15235342531)) (node (lf 1843297) (lf 936845484885409812) (lf 1843297) (lf 1843297)) (node (lf 3260687) (lf 8560289157077627813956) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1597587) (lf 3211553) (lf 1597587) (lf 1597587)) (node (lf 125905692565667) (lf 102266124582956) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026937276495052932) (lf 128658162139236) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7181475939) (lf 1044953867785797652) (lf 7181475939) (lf 7181475939))) (node (node (lf 2214731789) (lf 3375445) (lf 2214731789) (lf 2214731789)) (node (lf 129205167038635) (lf 8043699249423435006004) (lf 129205167038635) (lf 129205167038635)) (node (lf 6375989323) (lf 6124949611188743929864) (lf 6375989323) (lf 6375989323)) (node (lf 136904835916005) (lf 999900282681540634) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 13745439023113) (lf 3408255) (lf 13745439023113) (lf 13745439023113)) (node (lf 12550824083) (lf 9371981917422762115126) (lf 12550824083) (lf 12550824083)) (node (lf 14497259730) (lf 8781505937789120135176) (lf 14497259730) (lf 14497259730)) (node (lf 1657386792259289136) (lf 8191264186018032074788) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 2080595991) (lf 9150566928849641881624) (lf 2080595991) (lf 2080595991)) (node (lf 104466155454618) (lf 128657222615126) (lf 104466155454618) (lf 104466155454618)) (node (lf 1558295504352788506) (lf 999900281742016524) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 17114783967) (lf 936853188446388286) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 13221568645) (lf 3244331) (lf 13221568645) (lf 13221568645)) (node (lf 1324114369164140578) (lf 119858310889516) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 126457663250626) (lf 9150548947436481200212) (lf 126457663250626) (lf 126457663250626)) (node (lf 1603338648727339076) (lf 7674593214670058078230) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 11879587985) (lf 3342687) (lf 11879587985) (lf 11879587985)) (node (lf 3288703013) (lf 8486484157588052852788) (lf 3288703013) (lf 3288703013)) (node (lf 1712209) (lf 1071931485487005704) (lf 1712209) (lf 1712209)) (node (lf 131407411962027) (lf 7453232291282698944544) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 119307817394313) (lf 7822194189957278826520) (lf 119307817394313) (lf 119307817394313)) (node (lf 65425170161703) (lf 119859250413626) (lf 65425170161703) (lf 65425170161703)) (node (lf 122610110881991) (lf 693631310173995020) (lf 122610110881991) (lf 122610110881991)) (node (lf 1666396739890462770) (lf 8781505954281794551846) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1318945) (lf 8264952078723155656732) (lf 1318945) (lf 1318945)) (node (lf 1432213954964668446) (lf 139653010145376) (lf 1432213954964668446) (lf 1432213954964668446)) (node (lf 53332690001951) (lf 765694402843820052) (lf 53332690001951) (lf 53332690001951)) (node (lf 139654621692128) (lf 1044946176573243466) (lf 139654621692128) (lf 139654621692128)))) (node (node (node (lf 42334217674757) (lf 3277117) (lf 42334217674757) (lf 42334217674757)) (node (lf 11879637129) (lf 7896026217641687826484) (lf 11879637129) (lf 11879637129)) (node (lf 129206375243971) (lf 9372026971011221946454) (lf 129206375243971) (lf 129206375243971)) (node (lf 57731273252903) (lf 7453340372176197894166) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 46731190542357) (lf 3441003) (lf 46731190542357) (lf 46731190542357)) (node (lf 11745452199) (lf 9150620987438333214772) (lf 11745452199) (lf 11745452199)) (node (lf 1008921229322190992) (lf 7453178234893030866952) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 13503584177088541573222) (lf 7674728328156437577760) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 102815008792731) (lf 116558433779736) (lf 102815008792731) (lf 102815008792731)) (node (lf 135802505322663) (lf 9372026955618059157562) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798002144061472918) (lf 6124994649384040972300) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986798679) (lf 936849888971980842) (lf 7986798679) (lf 7986798679))) (node (node (lf 725166411895472272) (lf 117658213859356) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 4765294659) (lf 119860458373196) (lf 4765294659) (lf 4765294659)) (node (lf 140202699612375) (lf 972865486348091412) (lf 140202699612375) (lf 140202699612375)) (node (lf 3227913) (lf 7674755366246876266558) (lf 3227913) (lf 3227913)))) (node (node (node (lf 918820095555379332) (lf 3342663) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1044936280432230564) (lf 123157382692916) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1495237412451287052) (lf 9371981940512506298464) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 131407143297191) (lf 7453205266386399789082) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 100615582834835) (lf 3473779) (lf 100615582834835) (lf 100615582834835)) (node (lf 11879686289) (lf 126456051843126) (lf 11879686289) (lf 11879686289)) (node (lf 14698602707) (lf 6494019600652427411464) (lf 14698602707) (lf 14698602707)) (node (lf 140203773485231) (lf 7453250307880231714852) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 15944730714125) (lf 131951596797976) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711622837) (lf 126457528238156) (lf 16711622837) (lf 16711622837)) (node (lf 119311441764505) (lf 6494001588452941152268) (lf 119311441764505) (lf 119311441764505)) (node (lf 206716307161192) (lf 999900284157935664) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 15235080355) (lf 8855392004271011168284) (lf 15235080355) (lf 15235080355)) (node (lf 1613893) (lf 128657222615126) (lf 1613893) (lf 1613893)) (node (lf 53332287299617) (lf 118759604551700) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195157) (lf 8560262138778398425162) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 872488965) (lf 3195173) (lf 872488965) (lf 872488965)) (node (lf 15369347237) (lf 116559775957036) (lf 15369347237) (lf 15369347237)) (node (lf 56630151012419) (lf 128658296356966) (lf 56630151012419) (lf 56630151012419)) (node (lf 15772459235) (lf 7453178242589612261398) (lf 15772459235) (lf 15772459235))) (node (node (lf 3288473609) (lf 3490133) (lf 3288473609) (lf 3288473609)) (node (lf 837765199746654370) (lf 8486457135990288580660) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 7449862223) (lf 7674476113383164837896) (lf 7449862223) (lf 7449862223)) (node (lf 16175145189) (lf 7453367395972985421850) (lf 16175145189) (lf 16175145189))) (node (node (lf 48929945346057) (lf 6346382606463792283672) (lf 48929945346057) (lf 48929945346057)) (node (lf 3557072917) (lf 116560715481146) (lf 3557072917) (lf 3557072917)) (node (lf 52232775721031) (lf 8560181037701221892104) (lf 52232775721031) (lf 52232775721031)) (node (lf 16175194321) (lf 7231916401692590342182) (lf 16175194321) (lf 16175194321))) (node (node (lf 6375596055) (lf 9150638986443679940632) (lf 6375596055) (lf 6375596055)) (node (lf 483373) (lf 123159932829786) (lf 483373) (lf 483373)) (node (lf 122610245001371) (lf 7453367388276404027404) (lf 122610245001371) (lf 122610245001371)) (node (lf 17114587327) (lf 936856486981271620) (lf 17114587327) (lf 17114587327)))) (node (node (node (lf 882795696314450053) (lf 3211569) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 12282290339) (lf 131952938975276) (lf 12282290339) (lf 12282290339)) (node (lf 1663051) (lf 9150593983432754987092) (lf 1663051) (lf 1663051)) (node (lf 128108474425541) (lf 7674611229068567592982) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 1204243) (lf 3514795) (lf 1204243) (lf 1204243)) (node (lf 97318390292621) (lf 9371927873127721943092) (lf 97318390292621) (lf 97318390292621)) (node (lf 62128917192781) (lf 6272568599774962565128) (lf 62128917192781) (lf 62128917192781)) (node (lf 130857656139946) (lf 7453277327278972731424) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 972865490711134344) (lf 8412526029114077249560) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 11437512784544503578646) (lf 128655343566906) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135804250415255) (lf 765688905285664780) (lf 135804250415255) (lf 135804250415255)) (node (lf 1859795) (lf 8781532975879558823974) (lf 1859795) (lf 1859795))) (node (node (lf 53328528777233) (lf 8855247889082935050268) (lf 53328528777233) (lf 53328528777233)) (node (lf 140200551866551) (lf 136354743648356) (lf 140200551866551) (lf 140200551866551)) (node (lf 69825364451407) (lf 909809593067159572) (lf 69825364451407) (lf 69825364451407)) (node (lf 3219847) (lf 1044949475108126800) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9887797121271134814221) (lf 3277119) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 15637733513) (lf 8633895980591412068404) (lf 15637733513) (lf 15637733513)) (node (lf 129207314768067) (lf 8855446081551400173658) (lf 129207314768067) (lf 129207314768067)) (node (lf 108203214782563847118798886) (lf 8560172038198548529174) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 83418980732527781374738436) (lf 3244399) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040452263) (lf 9372026952319524274228) (lf 16040452263) (lf 16040452263)) (node (lf 1080987069898653840) (lf 7453205256490795139080) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 13503584176538450182222) (lf 7453376406470775062560) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 120409073885339) (lf 126454038577176) (lf 120409073885339) (lf 120409073885339)) (node (lf 9076653869361651925158) (lf 1785946) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426882133) (lf 8781325796003048243212) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712130791) (lf 7453367404769078444074) (lf 16712130791) (lf 16712130791))) (node (node (lf 1008894837821472912) (lf 126454307012636) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 5570650179) (lf 136353133035596) (lf 5570650179) (lf 5570650179)) (node (lf 140202699579599) (lf 972867685371379732) (lf 140202699579599) (lf 140202699579599)) (node (lf 3178765) (lf 8560262132181328658494) (lf 3178765) (lf 3178765)))) (node (node (node (lf 647185) (lf 3260747) (lf 647185) (lf 647185)) (node (lf 1044936280432214152) (lf 131953475846196) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 114912724033677) (lf 8855473108646722584676) (lf 114912724033677) (lf 114912724033677)) (node (lf 8781695141208057757862) (lf 7453232287984164061210) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 118209782161559) (lf 3375481) (lf 118209782161559) (lf 118209782161559)) (node (lf 1080961229026328720) (lf 139650191573046) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14698569875) (lf 8781415865796572561416) (lf 14698569875) (lf 14698569875)) (node (lf 9372026984762366017710) (lf 909828290805055524) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1946329101) (lf 8412670144302153367576) (lf 1946329101) (lf 1946329101)) (node (lf 1531963) (lf 119860995244116) (lf 1531963) (lf 1531963)) (node (lf 136903762026649) (lf 7453250294686092181516) (lf 136903762026649) (lf 136903762026649)) (node (lf 16712016089) (lf 7453367408067613327408) (lf 16712016089) (lf 16712016089))) (node (node (lf 1351717) (lf 6715425585324827770924) (lf 1351717) (lf 1351717)) (node (lf 11953940561512599404548) (lf 123159932829786) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 123710025179345) (lf 909831583300042772) (lf 123710025179345) (lf 123710025179345)) (node (lf 3162391) (lf 8781695132953935151192) (lf 3162391) (lf 3162391)))))))
set_option maxRecDepth 524288 in
private def p43475 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f0a8dac48d23670f6c21351b1813e126c32b87c2a35f223426250c7a18e020a3f9c7f3010546b63c583b8a357020c3f4890d0fa6011a8d4c11b01dd469e354844ea34b17d481f51a3a27622428d0c7e9010542e685c82eea183430411a518fa31e020a479c91111e61cda8cfc3870765467689d8840a3370f8c21a51998aba07128cbc0230085465608d809d21b1464e0128044a32317d426450d9a21e22d44178233000e000c86c510f8fb6201c8875101a20208e28c7c7ef10bf238c42f518da20a203a871c00d0106438c3de518b916a20ea8c4c1b30a72042a8c3c199230d21a647e886890ef218c43b5187876605344309185916a204a8c1c7eb010543961c3808321ca053281fc083099240fc3f45181a27a070a8bfc09522fb01648bdc04522f344ec3f15177818a03b28bac387050945ce27485af0b2545c616983cea2df0e745944855922221528b6d105103145ae4718838a2d30a1c4fac059130720ec45a87e6928702b41619124925724ac4a18aa101ae26f2495c92b01aa03644fa492b9306036c49550b389ca15b485947cd8f9a227a8b3c4df0bf545963a48776a2c7245c455c9111155240e4828902a2c31fc404148a5914a22fc48e489992222262833c83320ce0ba28afc1e92243448485f515d8ea616d43c8515b8d164092489c9151226429a8acc7f7121e1f528abc4a70121455625985e8a2a702a43e4515183620d1c084514f826a453605881d6a2970a1c8a4c08321c620d28a3c90d106545162ff8554a28707a432d823aa283020c88090bea27f23f4415513d903244ee47e87d6a27317bc0e351378236070a89ac083220603d25a9c0a701052b565a9839d15a944ce05c860b03bd44c61f28488a25f20d488582eaa25b008402147e1921e1f82895c7e91066020c894c14b0515433639b90cd1181449e0579125807201d2891c1e922264486143911f9052446e4878834a203440441547c9806601d23ddc827105e1eec3e487d310ea446a88ec7ed01051f0e04187e90fda1eec3e187d310e2446e87d8046a23323f44385117904e444a88ac82f116a21d2889c1e9046944461ed85290859443e021800101d943f687e8082a21b016417487e12217243c41f510989420242883d103010543fe87f8082a20b23f440151039006440647e87eca1ff1fbc82f80eca1fb1fc417688458f92211287dc005084d43e648687fea1ef008c04e811b21eb010c85bc083216e1f4a879c8e3102143c683482e8a1a7434c41350ef832e03b2876c90d104d43ae487880ca1d307b4153486d921a21b2873c08321cb2034871c90f0fd543863dd90df902a071286ec0a321b9431e86387f0a1bb070c04190b710291efe06280830fd21fac3f687bb0f7e1f0c40a880d100607140a785af01dd436e40288e31059436607690d7808643563ff90d3921a1f4a868c1c301ba205c867c90f0fed406e80d88ff219b245447850cb806643260948050a18f08cc862c7c9105d430e48b88d592222352860c82f01061f243f850bf83d208ca85ec0c902d942ee1748083217320f485bc90d0fd123b648d87150f971f2c47650b58152014280bc7490f1e405680a877490a712dc24047cf8aa6155425785e6879b1d2480b43cb879a022c1e541f78f9e214a0fac1f503ee1d12859c50d2163227c3bc87cd8f9a2422857d09d0fa31f4448950ad837a17ea855c0ff06c542a60348488a14f1d243c84849922221223e8c7d111fe1de2852c307064d428e0da83cf011e17aa850c7490ef1427e27785750a2d42763aa8790909b2454426437986120de4193509b839e061284cc4ef0aee145a84bc375212b0c24193509381d20cfa47ac8f50e6d226e482889aa123033c3a2508f912e22a648a88a8a11b22a448a88fea1171cdc456890511e9228648a88a0a1130e5c1cc83150541421e8438744909724144255087802a005c31750858eb61594074852ca1070b6414f508185ae0a8283fc459090141f63ba907b8bf2137e48189051175135626a808909bd41e6271850aa0ef003c00b8412a0eb0e5c1cd81ed20e70b64150506f895e41ba838c5490a82034a81dc3eb207541be29b904aa0db12a41f58468a0d70bac834c82720cf243441e485985da0ed441e890d10b14196044808d03b1418e21b876b08694186439905f91c6201282ec43720b719843348744a0b30c2419241f183de07c43a245518ed615442548436a0af12a421a5055895611a20f0c0b903c1414e05881a50252075a828c4b30121413e39c873f0aa54136252904b83521792824c75f0f0d411e05881e1826e01420edc1e1010a076a822c6052087129426e5041816e0bfa81fc90d11191d763ae87650d4540f616a8704a07712a423045578aae1cec2a8502f87ca40ba81cc4a30bcf0f8c21b45e38bce02342f150378946137281ac1a90c0a12942f45033894610da818c0b500a140be23c84a108c140b62518434a05708b410c801aa0531d3c2b78778a04f07cc14f50258eee18e4811c9011187244446150218e861cec1b7824706c5407e2218596a03b19dc802501b8c2e1cda80cc7490d021a1434386c7202f1ddc3c7901591fe404e48a8912a0231d342b38778a01f03440b3500d8e9e1de2805c9e307422caa804c3a71459401e27984f5003540160f982d70495400e2d784e90b2140065ae856316c1) (q (ReplayFast.packedGroup 6 0xbb408983388da33bcc2ddc2671e510ce601990b485db38d406281991e360e1c054881102de1f2489282a9106e20d441d88fd121e22d440187eb107e216c409917701de020c0a9833909d216ec2c888b1117e247417683b50da21e32408ce35018a06641c3814d101e204447e88e3100620e48bb828b244e079c3ffc2671de5076643081d91e663dec74d8f5d1a26395c8af8e5b0ffe37fa8f3c6430829445e3e9890d10160e0c0a647ff818a065c04f81e9004244b43e9890d0f721ffc413912b001a03bc11a848b07aa107c28e91171fa5396e04f8e5b1da6479c0b88dfea22f493c21e87d30c9e243488b524f808600948cd8fcea48b10ec7e95201a40217d43f4890d102a07228f3c11b018a065c0a7880f23b323f43eb804a9cb7396c8afc1171bfd396e0628197013e07a472d8287106e23f43eb912d1bfd44e600b84369cb702ac04f82a905563c1c6ff8039225a01d43e9816f121a202c0a741d990c2396c7908f1b19e639fc71a83870332031489c8153029a07640ba8eb683b305bc2c6809f0156449441b883511fa243c40187eb10b6457c0418f47091606a40ec80ef0a3a17b43c483b4a2bf20d448787eb106e23f4401809f231e044c8af512585160a240f382a9224a3bca8c7c837106a23f448788030fd649140775139813e0e1c407881111fa238c3eb88390516000c8f38de2877303140cc809f070e44e40a9814d02de0ee47a3918f02363adc05581d8a31f066404f838722ee1ffc48687d3221e22d441d91d905150766089811f03b23d121dcd18f226a03d42df880724560ee28c7c5bd0b76463c1dc5139901e23f44019177022e378a72dc861249e0cd470f8e45198e38f40cc809f070e07a41458837106a20ec47e890f116a1f5c41587eb102e20fc42d8813046a020c327848b24aa163472d8e6724b6389417783b505d21c24368878905520aac7358e2f0e0a00e4043808b00ea17a40b79138a4b7027c0cc80ab0352494c0eb8113225a36fa929c16f24a6053272dc09f0106480424d8e631cc240e472d8025008d496638d92578c16137292ac15324a7030c6df524fa49e335c7458e1f013e067486c9251822e372a927d19f03323d3c71e8cf9013e48e686c911f822e37a20ecc1a90c060762430d23910c2447c7908f1b19e639fc6bd8387013e007c1578289107622d43f38059246b05dc6f1515f813e020c90085bb1e8603bc08f81db0c163d1288fc335246a387a430d15f2472447c0cc88611e423c6c6798e351af60e1c04f80c5003e0abc1448837106a20ec47e890f116a200c42d87e722ee03d41dc80590226046c08f85bd02de3adc7a28f47249b180c0ed4861833221846808f4f1c8a361c1c381e9018a025400f828b106e20d447e890f0f82200c41587eb001a03d411d808324970f5420f851d0c9e122c924c43d1f092186430919f870e07a4837c28b106e23f441590be90c306642c68e3d19f2465404f8ebd21b2044c08f8f6710c206a4301919f03be41bc2f280b91ec614747b2848f2385218604f88611ed1491e05c84dca487441442e4861818a066492183b710ba218447e88b510061fc407a92458b76020a921c5bf0b7a470a91ccf331ef63d746898d9d03d2027c00f9237855e48cc143511fa472447c8afce7f1d1635a474282af22bd447e91c8199246e066488f8f4f1c8a0e1c0f480c52483054c914d16b0515467e24584af096644047b1865b1ed9447e0cc92292482027c8cf911f018a465486c8ebd0226047c0d48f670c06076c0ef816f0112053c91e880d0f12243c42d83b6a48333e41c3839915c548fe918880ea47b17a42f5923b89ee16a288fce3d1aba0e1c85f82af223e0a2291cd2391cfe0cd470f5239833248d491bcf211e3638d46bd8387018a0abc0a9828922d745ac4085235866a39146638e3d1aba027c1c381e9003e0a2c919c837246323f43eb8046a45f443c915c8b510c1467e0cc919f245642fa8c2d185105d48b60cc8387217e0ee4915c82b11fa2172914c5a715e1489e7949225866a3932911c19d21b1290e2da8a429103218c4405221921a202a90fd0bf050643c290ec8fd121e2084415883f21c3082411a868905d52d4e0518b530bee43843f4521b818204540765219835e47ca90bc017001e105a90ac1a524270d2c0845211834a0242907c0f701a548368a4828aa41700dc818520985b61c1a85cc0830e1e42e2903c11300a148161cf89c6a40702c40285201814e124404151ff84ce0b1a3f7c7ef010547f6097805096a712345a951fb826a01428fcc335220147de05d91f5894602428f9c0bb23e3129404851ef83ca08ca8f6c2f501211fee47187faa3d71c3c26251e98c0615528f3c1170085479643687d2a3c743ac43751e182de075a8efc36f06bd477615482e8919723cc46551dba2da07228d3c3db234d47660018042a203440404151d790de21ee487887aa3ab0b3c04851d381061fa448687d3008e000c86042fb85f60242881c78b0b8921c6041910301dd1fb604187e90fda243447e87d310e2474602291cf800a10928e6c0830fd21fb448688fd0fa621c48e4d1c90849472e1688090a27b012c89e81c8a38706648e151c9800a011a8e3c51d2269471619a90d8a38703148e0c335226946fe1458007029946f600f805ca37717bc2e151b9a27620da8dbc09f092a) (ReplayFast.packedGroup 6 0x4ac7ca47c99bfe3a6c1da8d1300423dec04f80c3034a3d740f48109021e005400780cd019647740b785a90f9202040cd8fdb0a72152c7ec8745024a44b43e987d5121a243c419912b0fee0a1c4ca80dd05520aac30f831b045e3c1a3e4c021013e1f240928fd90a7a14e47e992331fb51f2604f80c3222e44b21dac0ab2195020e0ec87c9076a020c7458f211e9e361c0cc838703d20a2c41d88b51026457c7b892730faf069409581088107020c3eb8e7f1ad23a1473b82af03d249723ebc1990fae1fac9388cf88087460402147eb870e07a442d828b106a243c41f8dd31a960abc8ff47d79e3633cc75b8d7b070e027c0b9801f055e27d2041c0831d0a35fc9358cf91bd20694087809f033200843eb812524d23d9a3ebc177013e066406187d68107020c6e58e7f19ae35a401081e9013e48da041c1a503320e1c40581e9051620dc47e80830212044c095926681070e1c0f4828b106a243c3f5883711fa20ac3e08199002e02fc8df916b013e020c889848b0c9e49d40bb8021001a107c21b8da2a4eb193c2458d4b003e003420f84371c0545ae65781771939202e6bd8de3055e030c0bb828922d605321dac1d9076a3a2c7908f4f03320e1c0f4828b107622d44098f71101649ce75f8ded23c3030c0b8814c901706940958109017e47821dac7c903b20ed47428cf90332202c938cebd24da37a289ec5f7227949be315801aa4db027c0908171230244b2405c80b24d704ac7aa480b834a47740d281091bd200840b780bf021e06649358f67024a202a935c09f24d314f429c8f631ed248ce24d91aa9017027c0cc87d7a25a1f4c486880b070205321dac7c903b248cc1da92690fd207a41c3885b051620dc47e87d7022632bc893c09f00950ed693483b50fd3335c73b8dcb0326027c0f48121225a1f4c3eb890d11fa1fa441988191082020c14381c903860bbc15482ab097a05bc73c91271d490ed61da885b83d20e1c145883711fa1f5c06191bf02e2337c04f88278042011a1dac1e9070e0a2c41a890f10b620fc3f5883711fa20ac0cc8caf013e020c88982ef076a122c32787090d9e1e247068705010e022c4138108a4d333cc73f8eb7013e06641c38de324c304840b8880d038548ce3e481d924c207a491981130256499c47e883705160e1c74852678fae341c6f99265813e44b2919c1e9034a042405f91e11b963a440d28cd70042027c0f480ab24660a1c1558e7903be183c1348eab1d4a1c443da8b68a3c302ac8f091bea4c31f240ec8cf31cfe4984931c12b1e5149861c38199034a02ac08480bf1bc6008404f81a503ae48fe0b7923f0299477605581d6904f02fc0078387051646fc41a816f121e01d441f91dc8f9307643e48e8b1e423d3c0cc838703d20a2c41d88b51026209c6c3915f23fa3afc04b817324a60acc77d82671ee147f60d281290211457e05f814d02ee37b2413d1fd1ee11f260ec915f0f92209c92a8f5524bf35fc6f480271d7a3a140b980a3221a0ae41338ef6a4ab47f47aa521d906e487441a47c983d2209c3e492551ad239dc157925d850e20d4487883f23fd49560f492551b223b1c04c82af02e6494a927d24f02e605c46a5525583d2495415782ab24b7099c6b95255870e0a2c41a890f107e47fc6b78099249e494e1c3828b107622d43f391bf00020162927cd6f02ee374a3e4c7c9248b47f474847c983d20e1c14587c9237e030c8fe8df2a40f16c47da47c9815205bc3e482a923fa481a914cec702e237ca903c835121e20fc76391ff81460ba28fec033015247f28fdc2af055635ca8dfc199070e461e914814ca2bf3c6c73f88271d6e205e051838722be3ca2406c81b102e238c4878839101a46fa8afc2671de6079c15590670515442e8858834904f06940948109001e209a4fac9f50511209e094920283b307644138f331ef63a6c7ae8e5703d2413476980a322be36741578173050e20ec45a87e700b200a48bb515f9f2a3a6c82684239da603140cb8803006602a405192070845200e15582671e0d108e0f48287224620dc41a864f11fa243c40187eb01de020c28e842309164912826d04d1b3a457c8bbcf0704ce3e528afc1e9055e0a1c41d88b50fce0264014805902ee37fa826cf95105f00cc05891fa904f209c7458f211e9e42d47224827900a41348af8e851c7a35fc0cc80c5066a10743f8cef704ce3d5220ec09903ca0ae40148233105e209c45a890d0fe21f1c3f38807107a020c006805d01ea0bac1ea841d097614747b1902d1ec9457e0f4915f1c3e35741c3828b106e20d447e890f104220ac41f8e4d055e02640f482671c5e00a488982eb04121a241398e68a2bf0cd40f490b5224335a41579120a16b0cd48cf504d9e3639fc71a8d7b03320e1c06282af051220ec45a8813246a0532402c0a900660bb472d8e851c7a481c19a8861100a238c4168f5504ce47bc77b4e5b9cb6387c19a81e9217e20ac47e8837050e0aac73c82671d21396e0f48387051620dc41d88fd116a20ac4098387033242fc913833524a602a48ff87c890c3066419a917685db00cc0548f1b1cfe38d41c3819905da029c0518f431d6e07847a28e5b240e218272dce35018a0e1c054828b224a079c0b78ef3230e099c9134861818a20dc41d88fd116a200c40980ef02a61474290858d1e8e2046302904c85db))) (q (ReplayFast.packedGroup 6 0x20dc89f82330eb220843fc918b005a487418e43fb81060aec1fd882f22424446154813702520aac01980ab00f237cc0d38eff1c9a444488b832f229e3ecc8af847f1f3a146c3e485090d822fa28afc6870f921b043958c26a22344448a7c26b1f6d44ae00a80cb064e08ba890c0ab1009445e85f90db1fb54456170809087f7440c15d431d805a0034102820901be186c18e83fb0c6e139c86651118e221c347d881d91f71443618f8204a20707a441546d186fe0f2215dc2bb1d6e1b4467987ff1bc543de1f18414a1df02bc23f8078a193079c011906f850e46e402247ff831e05c4090802100851b4615d8eb701461ffc6bd82af02e61b44833c02903ce45a2826c983050d1ffe75b83391e52044c0c7812f027638d46f18f45018a05c43ff80a30556079c0168287106e20e43fc91051036037c8cc80ee883b0aac0f3882a8577020c15d841c8b770cbc1a38e35022e3f6a20ecd7b01320abc0d3841d1de6378c0bb802700b21f8c3ef913b0b7633cc0228113022e04947948e351e8a0d1c08785390a7a3d1c7a0819b0936237220ec099055e00a40f38287106e462c41087e7040a0e9402c42bb883a020c15d8f289ef70fa41f3874485770cbc1a38e351bc60aec679809f022e00847a4c04521aa3f6a20ec41d1e513ce6387849309891f26170879d07a1107620e8cf3013e020c6f180ab034e030c0108f39022604ac09c80451c6a3d143e981970f9243e40b780ef03ba14843038f469e7302ac0d381d703be05bc3e48e350fd74544065839b0fd31ebc1e547c98042030c0cb8117222e011220ec0831bc60aec79443b589fa16a2176c821106d0aee05581a7026a099c1398ef31e920aac0f3802d0f920a1c41b911b104220fc10482eb0c6a029c79c920b1e85020e04182ed05763a2c7a78f7b03d20e1c197906e86cb05dc3f542bb876a0aec1b28f551d7a3a1492f904d19f10aee04182ed06ca3a141da8d7f083a0cbc3f482bb19f1415e05c84d6922b42dc93247f1922a042a15dc7f10575205e29e843a8577007c04c82bb22191fc60bb8de88fd31fc404c802903ca0ae411988290fc201640b79052883b3d741ae8e3d065e0664062841d19f2026491c441d84ce107477b436585da07a41da8083065e44840f4836505160a1c1c382af1b390ed61768083065e0ed440b442382363f6a1dac3b505da020c2118e8519f21fa475e904d900637a23f4c09f0fd249ac04f87e9034a3d740cc8de9004247740b7904d024a3d9c055809f235606940ef86030c163da42488f64a09b00840618f5d033249943e987d52442433c0a69045873a037241ac60f09b91fa67ae8199065e48e471e442385da0ed404184230fd2344c74d88351da51fa60f4832f217e20a488d828b070e1fa248ac76f06bd108e19784231a26027c85f90c50fb6209c6ff4423865e108c0d280ab03d242fc41490c5227e446c3ed828b070e335c04f8dcb24ca044c0928ea7122a44740d08ea91cb7180c0ef49158156077c30786031d4a1244754442383d242fc41490c522360a2c1c38cd71c3e027c0ce9251221d0ed61768083065e205c1768083065e0ed42119254900b00cc0284423884649123f5c0c3237d108e0f490bf1052446c1458287070e1faa1dac2ed076a020c402835d1cae3d742118e9a876b0bb4041832f076a205e7bd8e8b233e3d3a1b2c837227e08ca1aec35d0e7a0d921dac03301520ed47ae90c91009202e11c83b9a22a109a1dac3b505da396c8268e9a85db39fc7998f1b1e420e1c0cc880b1cfe3ccc78d83871e42020c19782ed19e6027c1dc8eb7122a378a1dcce7f077238d49318de31cfe0ee471a81a523ba008473f80c3013e06641c3923e85db39fc7998f1b1e4202a417688170066432475b5009814e480248ac18f24c124460cf918e8f7f066c3df490f814e47aa486c19121ed15462a88552920b12448c848fd893e440a47dc497222123e68008b6a91ef064490d48f5832246a2478c191232923be247842688eb12fc23a48e7a012278a472c12b2429238e48288f4914724144514851920a2142462c9051189221648888848f8323f43e0482191fa20823fcc8fd0ff1237648691a08f7324343dc48bf921a237243cc90d10f122f645f88bc916322fc458489f917e227a445c8bf11150f8647783e091b323bc46c48cd91de2332444c8ef1111231e47788c68f8f24543e348d3922a234a431c86311cd234643188d0916f218c45b48a790c6229a44ac863112921ae431886a916b22d447248cf916a233a412c8b510490ea647183a89167238c459481b91c6206a3dec90f0f79219e4878866903f243c40f473791f61cda432c8f90e6d215e47b87368f8f23c439b43e190ca0f821d4c857075100363e3800c8f8b1f1400647c18f8200323dec7bd00191ee63dc800c808702740215037870e06641d94fdb818a43ba7a5c18f23c127d60d3914e932b02d481b485b8172411241dc3eb20ad1fde01b90468f931c343888f4b1e8607661709156810707640418f331ef63a6c7ae81e90f923b4c05187f71b3a0abc0b98287107622d43f38059003e00a48bb8d128fef3dec3e48ed31d361fdc6898835900637fa419c819038520ae83382869007063c93647f7867204bc7ca47eb90063e523e4cf5d03d23a6c7bd8dff0f92367404c82af004e05dc8b447c98f92) (q (ReplayFast.packedGroup 6 0xa1c15482ab1a4e339c01c915f830a01d2693c1b72241048e051818f03d220dc88d918b227e460c119832f100a32bc08a8123198e348c0d8810f0a72457c692849f1a510fee0f483fb104f0ab414343fb8146063c0f488371072446c89f90f31036460c1199113065e2014657817101863d2c0e2814f063a0dfc2d88ce7079634943d38d290ca6349a0f0c3e3087905e60f484930e1e45848c7918b08d60a1c154807882930aec0f481e1013e05241fd8d6f055e007c143918b0fce05e21fdc14903c20aec04183fb010e209a0bcc17900b1209e0d3809f23b21f4c92288271a9549163e9809f247f007c02351d983d243b48a3906f84660a2c19786d09dc70abc00f906e9b4f0a1c6d1d1d9106d0fee0a481e105760fec0898ee30226027c0f4812b027246e41578d4b1aba369c061802124ca065c3e988dd21f243b43dc848b01de444c1ea851d0a46193c21e8da2a37307a414388372276449a1fdc14907f6020a771c1e91b2237cc157926523720a1a1fdc1a70312075a0a4c1e1013e020c1fd81491dc6374a91cc58d02de053a771c1130042045c0928e251d8e3b8c1a381b1021e14f429c8edf1dca066c91951a186fe461a759c37f029905261fd81e1221a3acc01c809f057607a40418dd30186499401087d30faa43b48a390cf04660a1c145832f055241141bf816f029201d446e8087010a02bc1e98ee10926124477487a71dc90fee0f082bb01060fec8d081130156069c6f981251f6618340ef51fb83e208ba8d0c1130156069c0ef87eb2342045c092860d1cc946866df811f0c1a381a6d2c4b10bcd0fee6d291a107f600e405591fa9e73027c79c51fb83d237cc061926500421f4c3ea9147219e0a1c14582a900ea05bc82251a187f600e404f812b2342478686287db0095468605581a7013e07a4119832f224e1f4c3ea9147219e0a1c14582a906fe01d41e4816f05c2468406180212089468691090f91b7e38340cb80c511ba03bc0a78493093e14742c68e05102238221fdd10d1dfe4434055809f03d204ac6cf83fb1bba38bc0b782a901864994010819700ea1f4c3dc88dd002600ec87c90ed09163c3c077911307ae3c4628e864f087a3c42886c09f055643226d2c0ab034e07a40ef91270fa643b48a3823305160cbc1bf87e89b3f07a41fd82ab1bba030c93280211ae71f4c3ea9147219e131e822828a87f7027c0f490c9050e377441b913b24c9078615d808303c20fec2638d6f19be0abc04c91e0898f044c26380a7013232746d2920b1b3e36440f4826723f635cc1438031106e208410486351b5309cc6d444c783d2468408980b1098e443491bc03500a147763d383cea21b47ec6c891dd1dfd131e05881e904ce27d48fd816f050e462c3f38051003a01646a58d191ae50fee0f0811307f60ce466f43fb83c2020c26380a707f6348405581a7022620aa7d3cfb70cae3e9a263c0ab0106078415d83fb195e34646738039221a0aa403c84c71a0d467e2f781dea2bf0b84048848b096645840cd8d24898f11ac05581a70226077c3078d21098e331c3f5c3470fd5131e2f781970232348c3018d2509222374446915f098d443605581a7022607a489781df1a0e457c3078d209a3307a4155802d050e20dc410910c87f702ac089880483c3020c1fd809903c235bc68c8c9ca2230f5c2134d19813236441dac18913e907861fd80a700fa024c15d81e119be3b848cf81e905560a1c41b8ec7220a2014097813b1ba6389477180c3005a03bc3e0851d0a460f548168ede83c3029c04982bb0106069c0f08d21222200e41da82a900f211fc4158d071a3232bc0d3812b0272331c691851b222e14241978b870f921b021dac083057607840538d2100fa024c0f49123050e193c41b9105076a341a90dc6db1a51485630781dc876b069c65780c3105604ac09c8cc71a4603bc28e85210a46349468e84a510220ed421e511183d2339c1559123195e339c1558287106e441432780a71a4201f4061802d1a0e1f041ea91110256331c077851d08423474900c4a3087944460d380931057183c0ef41e18066029c04982bb010620ac15482ab05ce01e40f08267222220120f0c0331bba3c4c0f0847f1e2a3c3c28d850917122e1c38f86c09057020c0d382bb03d2448c1438837227e08cc197882b04ce09ac8f5cfb70ca61f247dc482b83d20a1c41b91052246193c053807d105604a409b81351be639347d88eff1f66030c01680ef0a42148c3e0851d1f6a3e9c1ea84a5087920ae019809300a10fee15d83fb105547868ee919e905707a441591a1993a0abc143918b0fce32748b591a1195d47760bc9066a2071854812482b9056099c6c882af220546be17091a989620242415c1e9083a20ac1578d72a343009c02c43fb85760fec8d08cdea25f44bc14351a19ba6030c8d0915302de0c748cfd19f1d654686163919f84ce3b1a18ec1e90556448c18e8286a3330aa4890c18522a50fee15d808307f64484683519585c21e741e75191a27e2242890ccaf055a44828c7c8dd235d457e3888d2784d2349a890c0c3034e07a48918287106e446c8c59105227e20fc11982eb065e44840958139198e348c0cb80ef22c214843678d251a52453e3d382e107a144860f48287106e44fc119832f223620fc17580ab034e077c30787c91a421c3c694431d83d2) (ReplayFast.packedGroup 6 0x39fc15d8f1a801b020c00681231e423a2c7a78d0110d63afc41a87eb1f0e02bc41a809d031e07a41d58da7008a1f4c3ea922121da451c46e90cf217e444c145848b060a1d6448a8e45067e06c442780911bda22ac17080c302e2037c7c787b9029e139c24f8590922b031448a4da7815e07a400e80251efe11fc03c82a91b4d24560f480450fa643e487688dd0f7203bc9259112906b04846f647eb813a063c41a8e45036237b4010809d031e01143e987eb010e476241ac0c5106a00947bf89151c0f1f4c0254915a1f243b446e80ef2226122c247851d0c9e07847c2483583d201143e990f921da23743dc80ef2226122c24783d50a3a20d2435ce8b1e9e16c47228ded022e00840cb80c5034e07a402487d321f243b48ec87b901de444c04783d50a3a108441ac64f249120be25184d6902302ac41a47eb814201143e98ff311b9048e0068083024633e43f58de88ffb16a42f647eb9d0a1fac3ff8ebc8fd71fac7b280af1d0a030c04f81a70b6238f40cb811724ca1f4c87c922111ba03bc28e87fd1eda127c7b48605102248e40ee47fd891644523f5c09f1d0a1fac75e818f024249943e9922111ba3d2c78a849309220dfc04380851eda47747b447eb813e3a140558f150b6238f40cb8117122916c605581a7098f04ac3f581de82f320dc2d89105065e3f6a091c82f015e3c5c00681791c1620bc05781791e2e020c091818f014602bc0f484c702260484093811b1c0e36fc1a381b1021e14e429e8e091c06126c860865b03b23832263c86b007206dc05787fc82f3131c0bc482f905e02ac78b800d1cd2382c41780ab1cd23c5c04181231e26044c78c4f8d80321052789c18f012602147898f190242049c08d8e071b7e0d1c087853d0a3a380c24791cc9e33024c0428087009647643e94e69829239da417c82f1e2e00342638e0b105e131c0898f17024639a401c886a9cd3028c0db811303d239a46d34f1390063812263c1131e2e07a4006814919ae39dc886812b1cf2372c70f91b90072008493280c105521f4c3ea8075228e433c0b784c6905f3c5c0068179105e382e66b8dcb03d204846cfd2650fa6451c413482f82f23c5c0418123105e003c01c915110d6048408d8dbe905f20bc0c780a31b3e0484093811b1c0e36fc1a381b1021e497428e853d11ba1fcc70187d310ee47226cfc26910d744346cf81711bb920be41788031c1520be0c780a3036e07a43fe8121024e046c7038dbf068e06c4087925d0a7a430432b8e028ffb39a48dc41799e2e07a400680830292335c73b81a703be075c0b78dcb0fd6008470f8117018235cc932400d810605e40068f211e9e09cc7c68e8b067237b4061882f1d7e05c40978e4502763e24089818f006602a478982a900f211ac23f8f7f005e142413380df1df61ff431a886b08013c4e0f48287224620dc78c9105036a03bc2908f8a905f02a40d38135105500360bc80330152020c0068f1b1d0a20bc75e818f01460144089813b025e37a47b38e3d02e2030c1338ef704e607940168f6b1e223da40da84a501220b847b686531d4e08d4154882900f2433c23f80df0a123d7a788c5f30a4207148b680ee9d4f194c386906b04693a8e87c87f4801b05e401980a91e2e07a4788882f1cee0144089813b025e372c7898ea71c3e03041438191106e462c88280ef0a3a148c751902d04ce0f5473c802d00193c5e15d8e7e82f302a404181791d163e1c7f98339022604d409d8ebf1bda3e240c780a51e2d3fce2488ff3036a3e2a7fac52901e93fce245849301220b847c74f198ca6195c7c791af1f0905e6054808302f23a147b280a71e2a0ce4089813502763af46f48f67031e3c5e0b885f711ba437a78ac4911e2a06d47b44f158916124c04882e11ed905e67888e7f1d4a07a40bc4f138556099c73c4179814e09cc1338eab1cf21c440bc4f118082048a402c2e10e091b3e0198149036e0aec0418805022639a4051818f03d2448c143912f106e20e488d913f21e6206c8c18df304663d2c367817101860cbc1bf8fb9038a053c1e587a7240d048e0a482bb0246020a787d161218a462c837431d891612442498d2524aa34a20bcc2ab225d048e0c781e90246044c0bc80a9195e05c406191a1248905e609181130146063c0db81e902f232bc1fd81710186461c18e837f19ce00e478785b1831e20dc41c911b220a43cc40d9183029e0714245858d0b6217bc69283cb036a1e9c2f28d290a3a12740778d1d0a92331a787c2871cd30aa48af41798226028c0c781e9006604bc09d8e69050e0a2c15482ab06fe01d403c816f04ce37747178f150186445c19783cb02f23c4c23f8f0f005e142406f87f521f243b446e87b901de444c24583d5083e3c420bcc2ab014640240bc8f170f4e3c62734c0a3031e20dc41c911b220a44fc879881b2306444c245864f24be05c406181c5029e17bc2c685b1063a39a40da82671e2d39a6327809105c239a40778ff30a3a17947fa4e699c5e39ac13586531cd13fce077851d0a46179421d8ff2a4bf381c6df80c501de1474291843b1c0549762458e050922124c7048e0d24ab06d488a4123831e07a40918087010a02a465781710186461c1bf9245022a331c928c34707914916042808707f60f22693c4911a521e9c69243fb865e0d1c88b8cc6824706dc0f483fb0246)))) (q (q (ReplayFast.packedGroup 6 0xbfa7a1c09109163c3a794c26d2451244641c90f3018a24440a74f1b831e065c71244b98972432c7a34f0f83d23c3a25cc4b902de3d0c4fac1a705a607a40cb80c5230e0dfc406c3c9065e445a25cc1a705a627d472681e9032e36448a980910552122c8a542b580be07a400682b5016602b405b80bb19ae344c66f8c9d1e3634841c38173101a461c1458f29038a000488d87df230612e402d42b5801a0ad42ddc5bb19ad21ae47b8807218a42fa2ddc26d1d210ad602f81e9001a16ec4358f851f16344c15a92529f17382c131826d1dfd3e261318e2e9f0b014c927486b83d23d144358d1306ca32ba435ce0b22ee07a41c391bf051602fc41b913f1f0a21ac8fe4f4580a605bc8b58f4503d20e1c1458837227e414c7c2c26d244e42fa7a1c26d1c9916ee2dd805f03d23d0c7bfcd13237e030c6574f43801a09b42dd805f1b573e540f491bf018637ca2ddc00d00be16ec6d58ae71e863d1e1368d909e873c6c0b781e922a60aa4143911b23063d0c7a2c26d1f293d0e245809103d205bc8a982a9050e20dc89f803300ee250c7a1847f04da09c477f8fb71f3a18d401882ec9e873d0c0d9826d1f6a12447d84f43a17e09b49124dab8b7605bc02f81e91b56344c1c38199051620dc88d9105230621842459211198d36ae02f81e9001a36ac6ce838703320a2c41b911b220a460c430848b242235726d5c1e922a60aa41438837220a414c1368f9510c239322ddc16f00be00342dd8ae7249e05bc6d54f1b8332063c7694d7ba20a2182573ccdf02e232ba2ddc1e90b76022c90a45bb8116075c00682d515ce35ec6d58d130b7634a26d5c2f122a52b9e7eb8d21070e414c09a835d244e0e645734d7b9b3a36ac2ddc3870332124c906405f9cfe3c6c02f8cf30b7635ec91a8095003e01143ea87e1056a0162799c46b00b53bce04a801f00893ade04784d69c6b16340a94de38c0a07722ddc00d015a017c6798e7f1e3616ec75b809d1de63d0c79982d31c6a00846f14e35813a063c02287d30fb244ec87c9221103607147a28e35018a23d4211814d029e16bc197837f1e8e06d41e44f4583620244245911c9e873ca43e980450002000c8df4f29870e48848a38f41000e0a2a779c1711bc516ee2dd8f288587069c16980ad05860bfc3d68f4e8b773bcc02f8cf3001a378c01085bb1d671f4c02445bb9cfe030c78d90f924423d0479982d3034e16c42dd8e350792065c7594f41870e06640a64ef382de3ca400680ad1cfe3c6c02f8f7f1e66069c0eb82d319e6250c779802303ce16c409c8e351e8a065c0628f8501423d0c8fb80491e821f4c29190f901dd3e160228f490fa60cbc8a383c906fe0a2a7bfccf312863bcc01180ad070e44947b8c837227601227a7c3cf1e430f44187839a95cf1b04573405f80be3ca278cc2d3036a47ca78bc1b509750bb60f3828705da082278ac0b300a13c4e38287030c4a1b0a75fc3d708493a8e372809080bf09b4006c00d00be3dc2734c863106107660d881d89bdb448c88982a9218a01d43ed801d00912456327843690d70cbc85f405f801a017c7aa48579ef6105a41ac2350016109a15dc4b30575200e19782388fd7194c38686d887c30f8442b44bb85c241421dac61f0d85052602c80dd02471fe43f14083a1b608e202fc00d1d220ed4089812303d2020c157828723161f9c04c800d0292063c0b9886b22c2245402f802b1a0e3e749058fb1097644ba1dac00d1d22048c0f48083055e0a1c8c587e71072206c04c800d0292063c0b981c522c2245402f85ef091611ac25c8d071f6202d426b4083801a3a440068d910292003404183b51a0d1b3e1f18537095e10d21dac8031be50aee3d38804810702a4367800d8106003415d8f211d163d3c6c383b51d7e39a46808ded106a1faa734cd871d163afc0b980971c16099c77d4e0b8566419a1dacf4f1d16361c1da8d011bda02540d381e9018605dc3f58113024a045c7c48e45068e043c28e85390a7a3e2c7c2819b0936461c3f7837f11660f2c1e48789010e467c2e14d739d46037248ac01f012a45a23f5c1770186007c04a81e91ae6011215dc00d02460aec48a8e851ad207a46e580a302f6009c3f54915922a382c6bf8e69024237a2734c01f02e6063c0214e0b83d2382c00f886a9c17200c6a54e098c821d1248ac0a3122a35fc67c817304ce38240148ef69c1309cc1338f6b1dee079415c80590fc61f9c410913f108a43826d4d0bf1b4f0cbc1e44915814606dc48a8da7193a009c6574da7a49e369c92d802704ce37726d3c2ab20ce00b46a5491583d2028c4358c9d24b607a41558287243a36a2435c0a302e61fae15791688577048c006808305763a146b48e7703d20abc04c8287106e44ec3f5923f19ad1fae13389f51cf205bc83342bb8246003404181491afe3af404c81a7057633e400f87eb0226447c71e8347021e37a40bb81251ece14e429e8f691ec6066c8d8849b1ed623743ef805904d20ae477b47eb857633e400f81a7013201143ea87e1219e1fac71e834702561f5c0878de9002a003c05f80cd019605dc06e805906360aa415c837d1dee1d8411787450c3e25823f5c01f008a1f5486787e1018a37a4273c17701ba0e8c02c42bb8132099c4fa8ef702de079415c802900b21f8c3f38821227e2114104823505d61a241398f6a8247) (q (ReplayFast.packedGroup 6 0x3b1c01080c305a607a419d816f230e0dfc4888e25222e0cbc1e4808d1d6607a487c90ed0f7203bc88983d50a3a1084327833286770b4c024833b0fa638940d891d8867707a40248ded0fa6193c87c87b923b203bc1ea808d0a3a1084199c43d1dbd0b0e1618df306630b4c0d391d90fa60cc2161c2d3034e47643e9826105860cc60108048863b3dec20942c39bba008c02441d980f6071404e805f03d207647698dd3070e0084161420b82de461a0ecc07b038a017c00681d91be6008418e8f9483b3024c05081d904160ad60d2812b1055082e04980a103b2082c0618021063a395c15a81e900fa09bc7ee8331002600ec7e780490fa643e487687b901de444c1eb851d0c9e48047e9433181260cc4199860f0e520bfc15480732246136c32b84a31fa50cce049807500ee0aa423f82ed0c6a3f3a198c08f05ea204218ec1e9070e0b0e7b8828a841737fc1058dbe83b307a47eb8e05070e030c14591bf106e05bc88288611cc6107c7d841c5801a16ec03d805f001a0cc40f48093038a07648b58c9d012e337c4fa83fa83b309b40ec8d91012e3b1a0ecc26d03b2062482941d99b2212e44fa8e4c838b01f404981d9195e07145738d07012601f40e28cdf014a348406181e9230e0dfc169831d04c2331c673886b005a0cbc1e483cb011a06d43c48d25058644143e080ef07aa147429484351a390b0e03f8093106e237c14382a905fe1c24391921a838b341c1618ce7005a069c06185b1198e27d40b781d70272348c0f49117038a0cec199837f0516490441b9105227e1f0407791130c3613b429088e3115a16420ecc09307c209b416981e9097606c476380a51f6207648fb912105520a1c8918837107244fc87990bf065e0f241bf8f4b1c1a196c70144bb9d8e02947d882631dfe09c472681e9018a37cc01684bb106e466414344bb83d244fc3e0911307aa193c8198fa687c30f840b789f5034e0b4c7a7826d1c9a04a43d781de87c3069c13681e922a60aa41438837227e09c485f9113065e47aa198c05f001a01ec04983311b56017c0f4800d00f6024c198826d1efd0cc61f0922907c2341c0b78f4520a607a41988d9122a60aa414388371f2a35ec72643e187c209b457343e182de107c13683319a26331c105c335222d01ee006807b04160cc47aa8de91d0a030c01080450faa1f8486783e109ce35fa1f0c021008a1f548678e850186098477b83e1063e03721f0c0ad004201143e990f901860b4c0b78d2902e238f475e81971e9203bc0d3832f03ae07741e881391ece14847b485d301210cc603d8f5500f6017c105833100190cde099918886633a147ae84bb1afe007c02287d5219e1f840cc87d311ba43b41308ef703ca368c11a8331066e0f846f444bb9eba12ec7424da383ca465c86982329a5302b40b7841f1d7a05c46f444bb815a06648e28e3d04c209bc77b8f6b03ca008c8cb87d30faa43b446e881f046a122c32786530cae3db47b182d5012206cc7b484911eca1c8c81c8f5f0c6a082415482fe88030c1c192420b80f6003467c817984da3d5203dc05f001a05e403d84010416100474880ad05a6098473c919709761f4c0c691d889770b4c864919705521f4c17f88dd23b212ec0da8ea89a4f12bc21e440183d2368c1c1828a87f306c404843ad8c0a077a03dc17907f2003402f807b041735a40f48da3050e0acc73c82611d2101ee74d807b04161f4c02280211b95082e0f490ed228e42fc1d6828a80f7349c73b8e9100f646048cb82611cf101ee05681e902de250c73c90c9232e0aa43ea807b00ea207c433846b0076372c74f820b04de3aaa105c0230c6a082c06d84009a4f3a440568e9b03d2471470f81a50256077c6e58021008a1f4c8769147217e0a2c1d787af12cd2656022917900b520363ee88950991131e2638d90883f069420f43659aba0d946df47bf8366042220fc12b03ad0f8691083e087f3003402f817907f23e541fc82b5056243221fcc1e9070e368c14543e1818605dc3dc814f00b6037c30d841f09da0fe41f044c786ca37ca15ac2611e0d05e602f800d056a05e42dd44bb893e124475687231d4905e60f48179010a02cc05680b70176327466f8d2102e6063c25d8cc71a0e2444657837f0186461a25dc18f05a607a4062918706fe0f241e7832f1fb6417c3f784931a4d0716169880c82f307a40e2817907f7331c683831d83622444657837f051620e48798f4b098e337a0bccd07018a065c16981e9063a337c25d918706fe05e414382a905fe0fec1e481b51a4a1efc24f84911a521c8c69044bb95ce0c760cb82d3034e27d40b78f0f034e0c7490a8d20838b071425d826d1cc22652733c61f0c8939860b98ec6897709b425d905302de265670582631dfd12ee25c8e0b13ea3e2225cc1771be5071625c84bb038924460d882d324a112ee25c81b105a602442458911031e066c77284bb1e3212bc7748ee11dbe196c889883110c61b6438582711dcd24460d882d31e8507161368f1b05a607a479489111c4a3d0c0da8e67132a44748b087ef227e462c45a881b217e0a2c14381c5065e0dfc15485f507960bfc7d887890e121c8c36d8e6a932b06d4733808d05a6127c24d84911cd639847d88723132a1ebc789491184da3c6c16981e91d8e3d0c0da8fb50f7e244424f8491050e3ee47d882a90e46) (ReplayFast.packedGroup 6 0x1cf41808743075606046d880c7003a008c0128db31b7a07c41f1879f00360c5c1e540c7808a1f540f480450fa643b4889864f0eb2196419f884f11e6031c3de83d5086d0546197812b0e8604e439e85530fce0544282c79f07950f7e067816c8417008493281e90fa61f548a390ed219e444c3ac833f03ee209c352861920da082c3548e210e6e030c1ef87b88417387c73287370186141406f415182561d0c09c873d0aa6155425791a105b20b740d3914f026a044c1bf838f062e0c540a883c1192601f4053809f199232fc65c8cbd1ba6357406181e90415054618a8317071e0e341bf873d0e8604e409585550aa612bc09a8113034e468416e83c11926356400e8d191c8232fc70d80c3101a49940ee85e90fa605bc2c6922102a120362f786051c7e1c3c249880d008934663a1873d0aa615546ac81131aba34626acc4af00360fac6ac4d19803a00e46af88372276011465e8d191975357e145915303d238b26aec73d0e8615542a984af0d4a355e6ab8d598c0e48f26abc4af07d641b4231801b0b8e01bc0ee4c939926357c6ac8d5724ca07a43e9914705161a943548d5d20da46fe2e391b9831207728d0c1a701211f9e3a181390e7a04ac2a981a7065e021c3cf83d08513009c15791a1051220dc8c5913b0fce011402c81771971468615786a520da468466786a9198d468601380450faa1f848de805908de05dc70f519f9b6e328c157801f008a1f4c8a39181050a36cc0f4824f1b6946666aa8d371a9a065c0629187892621c26b4c6a50d5241b46b44e89818205dc73fc197029a46340774e7b804e030402287d30fb61f748a390f9108a22540778197230e39fc1278e831cf6460474451879d063a2415781e905093a0e3878f3905d611ac23782af20763a1273fce831e7211ac237903b1cfd3a3e01e801a9cfb22fc87c9147018203bc04081971d1e461c14586df03d2193c1258e7ca30f1a94354906d1d1546060f382b3050945de8bb83090fd145de3d9837ca2db189c3b68744a2d3022404387a70e05457e03582c8a2170ba48858284a2a7079c1558286a29712743288426a2631c3c177512f8a7a44960d580c90221448629b84af08753f5e2548fd6a20f064488380f2a23f06b41c882d90791445e1c89082a22b1abc1d5828107294436458891d115e236436586ad0e5a1e32870c573082516fe2df86d50f1942be1d790aea1bf01cc0c550d38c2a18e2865c4e30aba1432863c4e3218d43262ae85b522ba17ec45e891ca18f15748ae850d11362462837c377064d41ae10d8324a0cf0dd4193505389ee1692804c6cb0f1d3fce16c83d09fbb15d47ce4fd787d610da7e9c6871f9f18dc20cc8c511ad1046208801308313ee605780789f6f00ec23e8fb587ca104a7d3c7410c953e7627885169f2b226446186370e62142a2ccc5bd0b313e3e27885189f1708a41954f8984523e16184832a9dbf01cc76f4f7f80e63dc60af81889edb102428c4f6b81fe3da63b785589ecf1dbc1b04f6591b21aca7b1c73f0c8e191401e83e708253d7e27785169ebb10243254f558ede03fc1b04f4b852e0e6a358c6cb0d613d1e30f86bc9e8b11642d14f438ede03fc2bb85529e53057c2d24f1b8c46006a783c5b30b293bfe16c83ce9def24043bc4ee984360caa773c6230c42006a772c4b70bf13b8e2b4850b07ee3b7e0c58489036e12dc2fe4ed389e2168a17dc2f305f53b1e0e981cd01213af611183249d670a5c35f4eab8c3e191a754c29707293a7e18483949d370b6c748c1ed054139de35987751cd7240c46b4e638f4a0e5a730d1731caf22b4726c9030ef138be25284d30121389630b86b29c1b13942cb4e038ece1ea26ffd119223937ce24c88dc9bdb02ac04848cb9196197a6f4c03b00ed378e232913108d1377608980449ba702e46f14dab8fc221ba6cfc0a1012a027c6c44d9d87b636462138d7fa3ca011a6bdc4af03461504488859d03a617926b7c1a9017247c2694c52911f6418407a4d25804a348e04f80469a43189435e4d1da2c248ac1d94d13a3ca0112683c0c923f9337e2ea8ae789ee168a4fac1ab01920592488c59d201d21ae0448087100a189438148618e16194436c4839819e0c240b2482b8a6a168a408c19300851c8e1b781108c37067419a80ec8ba707a46cf45bb813e07a477145b189ee171c2d144ed8212044429c814489cf07a48b4402b813600ac239805c898f05940b480d10b4512ee15581e7225d12e60cc90c68843148407a42b58a7a043415a902c883f1c8c26e43fb8c5a49ba1f0c66d0ce61d121b2c64f08750cee31787448667098471742b586860d3c0e2c3ef07da1d120bcc877084901ee1c3920c80bf446c145400d801a017c03d8093038a05e467c809d01423af47b28e85056a3bdc1308f54856b37a401081e5056a0b4c0d391f71ec60ccc7b5826f1ea90cce32b80490663434c11a42b583ca3d740ec8e3d056a3d520ecc33510c2436c1194179801a05e40e2c07b00fa024c02f800d038a027405081d91cee3a946e5802106620b4c0d3833286633a6c1618e1f056a3a42161c335018242fc86d80ec83b301ec0e28095013a024c02f800d03b235bc6a580c305860cc46ce4333a3b23aca161c1e9070e46fc145816f106e44144308365083e131a0ecc07b038a017c00681d9013a01f404982c31ba6))) (q (ReplayFast.packedGroup 6 0x453c6ab80c71c8238f4249870f08de01148d184c4818f025419787430e7a154c8a78555095e0c041d580c705ba0a22063c2af012a007c1738dc7018e36d2173c095003e05dc8be42898e861cf42a98737229e15541e4837f0512467a105c1a70fce1d0c09c873d0256154c19785550e6e0544029850509b6174c2b88095003e0cbc0d3914f095e1ef4095813902260c041d582dd05a6082c6dc8e33101a38ea105c11304160b9c6e9420b9b8238fc71b817704150b9e04a801f022605bc8bd8095003e12bc02c82af05ce38fa2e9c7410e7a1d0c09c812b0aaa069c2a9914f095e1ef439b80530a0a355c08985d30256069c3a181390e7a154c39b914f1c421d042aa84af0f7a014c2828d571c3e025400f8ddd08de1f74453889505a63ce470e44db82a2025400f81a70e7a1d0c09c812b0aaa154c3f3832f0226209c26d846f091a01143ea87dd0fc2225402d816f03ba17bc26148a78e8604e439e812b0aa6069c39b857187a2173c8dc44db89b6025400f8741034e453c25787bd0e6e014c2828d570a3a372c7428ead008a1f4c3ed87dd228e211444a88a707a20f243c4837f062a15c473d82611cf9229e04a82d31d063a2a413c32f022604e43a1873d0256154c2aa87e702a2136c3a081a7229e12bc3de873700a614146ab85d38ba6209a427d17900b1209e0d3914f03ba374c2e78ea51d0e3abc1e886a905ba0b4c74085bb1d19174e02981888ae33a148c08e788a0b069c8df44db8a3a007c04a80c5032e435c07742e7812a007c6e9860509ae05bc7994151834e1cf43a18139025615542a984af0fce1ef41978737229e04d408987410a3a05442e98197018a03bc4008807223643ac45a82e7192e163464a8505193615c426d809f10e212642228deb1c26454c6498de089b7069c2578ded05a61ef48a78df11bce37bc24c86a91ba618146499035197a1e2403786db0e12136a2b8c113034e12bc6f68c9b05a603bc82f87d91012229c40390c51002433c010882724ca32644278f910ae23e0264dc0a1091a21c264cc1a7095e37b416987bd0226374c649903502de32f41e080dd0022003c18d8318909f213c01d83e3034e12bc6f682d30f7a32f47a889152225209e01081a7095e37b416982dd022603bc40488a71002433c88287bd229e32642b888270076326c7938499223a02847918c931979326e077905f0fb2326a413cf1f104e3cfa2b8c0210a12037c2b8816f0bde077264ccf251e9a209e04f849910e1141664a87410e7a1d0c09c812b0aaa0cbc0d38553095e1f9c3de85d302a2065c06281130a3a03bc40090eb192e163409a873705ce14143a081a7229e12bc3de8d571bda0b4c08980c5032e03bc82f87d9062e0c541e088271ab240d400e8c9b1df63e1c0509196992b0cbc0d3874302721cf40958553229e155425787e70f7a1d042e98151032e0314089851d01de20048758c970b1a355c09a873705ce37b416982dd100e22d488d9105192a340467c8cf303d214141bf83c1050a209c1558ce6992f069c0a9814f06fe05bc3f481dc992b069c2578ded05a60b740cb87bd065e453c09a8c9519de33dc68181e90d520a1c1cf828a992b069c2578ded05ba1ef48a78135192a44740538c9719ea33ec69686a922a61fac67482691a55325e3cf9034992b069c25787bd229e1264222848d1a5a33fc8a98c9319d91ef616c809085cf044c28e80c5032e03bc40388b5100243ac88d9105034e453c64f816f213239fc0a7837f0b1a0f241e582dd05a61e243de8c951a32328464b8c9903d2355c64e86a909320a1c36d82e72239355e35f906c9a3303140cb80ef100243ac0a7858d20be1f6404f8871193600940108d551a8e12648178d4a9937027c02247bd81de201c45a8801219e35dc6a08d8b1afa326c6c6802103d2037c3de850907aa361468c807f1b3e40e442d864f0e121b7268cc0ef20be1f644389197092612646b88d891b0e00f423c8412993f1474077905f0fb2069c8a781dd1ba6173c1e882d3192a35046c48c9b004202840224c9581de417c3ec8c951942327c0539186992b367c89691988ba71d0c09c873d0256154c3f38555095e04d42e982dd2341174e64a838d065e069c39b914f095e044c68c91bf0ba60b4c8d04d19862a0c5c1c681a70e6e453c25787411bda0f0435f8d56992b0cbc28245d39ac6359469b8c951ad635846b485d28e6f033c1c7816d0bae0f2a32cc0c1018a34da0a8c1a70e8604e439e812b0aa61f9c2aa84af02a2196439b8d5b05a6024239bc73d0e8604e409585550aa612bc09a8113034e0cbc6f682d305b2330472480210e6e02847238dd302de060470e80c3192632f401d8e430a1201248ac80de997b069c6e981810c0a0b1c3cf8fb908f648f2649c1a71ba60604427c79f104f00e43a1873d03e2069c1e583171ab11cde095873d0e8604e42aa81a70aa612bc6f682d305ba38cc09a8cc10fce008416c8e3b0226209c39b81dd0186060470e4827825604d439e8743027215540d38553095e37b41698cc100420cbc16c8e3b05ba38cc08987e9071e3874406c0c30e6f07a402287d321da1ee488983d5122919660d38db91a6a0b4c6f64151834e1d0c09c873d0256154c3f38555095e04d408991a105ba0b640a88db51a6a36dc651809f0cb2181c0ee4659865e069c8a78dc7095e) (q (ReplayFast.packedGroup 6 0x1dd4756c7c711fd3a9630e86469d1b1cfc39c85548d0721ec414467f8d061ce433f4e8b9a72064469a40df82f6037a744cdb70ef53a1e2778f6c9d0b1d243c64e8388b21af2740c335220d39fe03984889cfb07948604e7b87b61122657c197195d048e3d685ea81bf016c09180de9b23002c0018d909cf31e9c1b34e7387fe219c3ea4e658c2a18da724c0d90a21391e85b91969c8b342c08e8cc29c8704546614cc99992046c0908dba9993374408b8e229963332408a8cb09c83343472981171bf138fe0af81849b83046c0908dc09c7b45640224e3b9f4e0c9271bc61d0d0138ce06c90ca9c5b1f6443991d09c431ae435d867a8767064c1d947bb8f7608d270fc73f0e8607f270ec30f072d386e0f282349c3348c44484e13896210da6f8c08d011204b40ef4def8de2189433d4deb8112021c3d38706902711f43f2c3e508c116762ce816c818f0e1c15787e5029a000400380c68fcb204c879918b0fca45d400180589bcf163c0a94de1834246b26eec197018a03d26e5c19f22c13726055818100e9371e27c8dbf87e61d126dec59f207536e60668545022133de0ce80f493e3114466f497f99ee1b6249fc4ad0d6a0fcc2314927927e25fc49380d913e125fe06a80db12fd24fe49f89b901ae2a726dbc901118618da6dac74b0ee936ce2778db18ede1d126d7c51b09e610526cfc6170c6d36761b590a49b1b13dc2d18fd70ab136260d387bc9b0b16cc6c287310e5e361e35690c30f1936162d9910d1ab935fe3a487749afb1cc4283863a9aef11642434d71911623226b5c6470c8a00f47da4d698c3e0a4435f4d658ede153a6b1c4530909358636586171f9e1ab26afc30d065535762d985909ab71b2430c86ac9ab301cc1644d338afa3e72696c2e50e2934ae10d832c86630cc40234d1987b6438a681c7670aa53406809878e90cb219467fc89f0a1533ee480900c99f31b1c3c741739ba237240b98d4299ef22d48b04cf5875e0f32679c6170c7133be221859099db15ac674c4e50a19339e27185610a19336e22186b299b313c42d44cd7892a36720fbc33f03ee1dda485c6170d1e18e20fbc1f7121533560f487b899a716cc2c94cd1803e01148bc91bc999f238c48c4cc7a1aa03b2662c03b00f11f3e07f84ef0f9e1452660c1f903f61d1265fc74503f60e6a65ec49507b610b48eb844e9977180c2f54cb989320f6c32d842c996f196c2154caf818a21c2655d05308d132a624b88dc994b068488e4ca383ca0812650c11f01e5327e2f885c2993b32742f885f71db532767f685f51db132660d6839102c932563a8878e927302dc8d047e9816e06a404847e7896210ea39bc2cf057a01760f6829e80af01740d381df03ae1cdc3f387af034e1fa41be805707560f4416e82d305b20e6c0c0815b06561f5c0ff82670442084410d8223003632543da893919322d9264dc68f184132663a58c9719321ddc48088c321a62f0264cc74b0eee0f3448086cd1186434c5de4c978d1a1a2c60c493992722f1a64ac76b0c4e19f249ccbd51272306c3448c2c927324e43668bd092733e4c70c8daf1ce634cc7b782af022e24e2489c91311fd324e2728592932b1a3c31e88a7a0461dda413c4f71e5120362b98f5e8fcf069c3e447e18c2e18ea3efc46f08da351a39bc05d06fa015c2e9c269065515c673586ae8a0b1c543e5890680af0c2402b405d834e017226dcd1308490cce6a7811f1a690b9e8b18592851302e40558d4c8417123c6bf842a82a31aa425d40c7855e01644c1828480c319dc125405d8f66077a02bc1a707921fa404381de801b00341979177065e00340d381df010e0f24184832f010e0f4402ac7ab06f900363a0873d0e86069c1978135027204ac2a98555095e1f9c8a787370f7a054402985051aae031c0068cd7194a334c66d80270d52015445382dd05a6334466a81e901320abc826805c80ab12bc235846f05123362006c113026a04e409587430e7a154c2aa87e7065e069c8a7873702a2014c2828741095e1ef46ab80c7041614740cb80c501de200488d90eb192e00340018027195232dc65786a905ce015c143400d832e031407788010fc2014c0d384af0f7a0cbc8a78055066632bc67c916b1d1201841bf828307920b740064333832e03140778801219e0cbc1738e8902ee4112173c197018a03bc400887b223632a465b86a90932112c438800b01320a2c655837f05a60f2202ac1a7095e1ef42358055195e11bc65882898c0a135a02ac0c5032e3a240bb837f07920b74169805519ee33e404c844110e1015607788010fc2446c02a805910e20abc2208d0080ab015404c8d0119de110c0f482868417069c25787bd198e332c6518ccf197e32e401380c302ee1aa424c820b1992181481a878905120b9c23584d685cf016c0308099056633041308cba85131f8c3ef87f9117e037c36f85090c9e40e4662420b89321aa404d846f00b61f7c8a388790896113400591291be5031e3a0873d0e8604e40958555065e069c2a9914f095e1f9c3de873702a2014c2828d57026a044c00f809509b6174c10580c705120ccc23782e700890cce00f8e451b7e05dc8bf82b306650b9e3ee88950faa1f8404a801f00b605bc0bb81dd1b8e17bc24984c28513025400f8db71c7a05dc2378994818f025400f87410e7a1d0c2aa832f0aa6) (ReplayFast.packedGroup 6 0x278421f89db0756279c4f189d722ba430c3584e7788aa1eac1df9293074a27944ed89e113ae271400d85690e9a0c0c9458779203627723e8c3ab0f5a1ec494983a513ca276c4f389d70e9215a43e8915c955f16943a1839707560a4c27f873f20a61154140843f252239dc94287b314fa2a0c53f86b10d96236448d878f0e921d4c557528588aa39dc1d5928e9cef10fc3d787ab252629f400d928b14ee4a1453c8a8114fe29cc30b868f0e9a39da948c5a50e860e5c1d590530f6a1eb4947d29321932a0c863ca77135a29cc863817d21914a2e2068a678456192a393c72714ce4a6a7f4c90322c9299e149816308a211547f4801b099e01ac53350e98d9a325270ac1a30121299617282cc9393103424449b794ee24861d289da8e4f1c9c4db829302c62724228845512420a4c0b189c908a211542448fe914ca006a393c9c90e4d383e10f864a8e4f1c9c94d4e09920235fa4d9ce6b1b691df610f864c8833106431c47278526058c393845108aa26cc3be84dc9bb315a45b549b388a213447f449219fd21df66ec801a8e4f4a444d9929125164a244fa84890b42115494b8e090e7249fc3938e150efa4a3c3db87670ed2160470780d901b643a40a08920a1d30df410f813f059a09c43234e158e721df43db87670b02087c166864704e209bc09e8e1512791c9e87492a10e6e1c9c32352a1859a190c39550e98e420b6c87482cc8efb1ce43be929f843e191a94ec9010ee9382666082a7059e006c16680cf1c114a6e4e39280a53306f44ae4dd19bea37442fa8df8a52f4a2c20b52918526058c244845525224a56206801aa5231224228845525214a4e53883a513a94a4620b803d13963fa2947c55b0aa24a1a946c1f305ae0a9a945c011001e0a9c0458164a513021c04282a7002a0592943c5690aba2fea90ac55d12d938562b5921492430e744904dd9817608741664a678912299601e89cb85ee0b324e4c45108aa01c40358dd8936f26dc1d2839d139526de53383a1136d26ce4d9839d074a27224d9c9b307422992707cdd71c1e17d470a4dd9a50e37624e7c3a5073a273a943c9c71fd30a3c0b08090938f0e941ce89c69daf0e944f04e1185b61c0a6ecd28702c64a0264ec55b1c2217c42fb8c9d0a123762708ce111fd217cc76b528780360a4c94052858ad215745574a6b8ad22a424deca6b074226f2941ca8114fa29e45418d7f0c2e39ac3595281935a0e845304e118a1238442f98dd4a4ff068c0ee50af8eaa42ba8f3c03d23cd13b60d984ec9e23065478842b582660ad2872c19921c901ee0cc807aa27b028489e4db78d1636da716c0a11c5944c60539130993f124464f420b8142082a3e7c5770f9d34a60cf8d2890c3127443042c3833a0b0a297c74d0a5d36163658d849bcf066c6f34421833e1082651c023194532de24e8cb699371a2c64d493985a624e265dc1a9197516662748598920b0294482527d81460bba8d3c495234d23f60d088fc8893123422451a3835e468a894c1af225149c634490d280c30b7c030514f836a453a6e9c1a91ba516760d7859c922306bc488502785ae409a933d26724e201e293dc039045d49e634d8436a4ef119423184f124eb0f9428c527384da09cc3955065825a4192938c01100260a840478462a4df196c3dd526d82be169a935c15f24d316943a1839aa4cf021c04482a10032118a931c4b324c30b6c04850b1897e17e2673c74d2162339a92fc9030eed49760af91eaa4b70c3c1af4ce781b2339a92ace572005494e73587789b23364411b52518e821a02927c11b2389492e04f87baa4931d0c1b1524586120e5a920c3d7085148fe15591fea47312b416d86b90e011eee6c887baa46b12cc0da87a70bd148c60f4823aa453175c8295227873a24ea912cb1f0742275290ec3a113ad486e1fe87e08a5f157c271852e941f0e941d38a0ea42b332468547578eae1d343a98c88a41b481c61286c91855481e36686cb183d325e1cd82bd20e9308e344868f1845306e60d8c97182945fe00f917e8b3b03442ce52018bee13228f5c4f10b4947763a28f7b239318a400d50158e9240543c651bf87c640b2224c3d908da11228dec39b07a546e63328e12a10307cc84051ad835a0e4416c925087ff00c431a83fea34712ac2cf85e8a34303248a8519f8c56115c35e5199a3322e042af8bb4a33315742b18b8aa31b06c41e846ff83d6092a37ec6fd011e1bfa8c3c297058d46068c68152a2fb029c388903ea2f7207c41450e3807601d2062c0c5032e438a61fc5610aca159c61f5179806e01426dbc74b0c2a36dc3bb4ead9d5a1dda8bbc65b046945ae0c08076a2c7139428551598fa21e328a4c7a70c0217aa896c5ff0b1a17927f6c26f1fd944a62cf8166a21b06440518870a20f452414250d78a021d1285bc60b09ad41360cf90458a5203ba792c2b903ca41143f18821227e328c7928232a08b0ae402c45d38ba60df27f6c2610c8d037e013809701bd3ed63228fa78e7e14627c9c65701463e466ff8f87885a3e0600590c09edf162c2c48f6d89de14627a8c33511e13cfe3e980449e7318743224f33920e1dea793c32f22013c9618d832f06f93c8e3a687788f9b1f342854f1f813e237443887d30002011277dc1e921811f3e3b787ce9db70cbc1e84ed985d620fe40f883e9c3b0eac0af8e1c9d5f))))) (q (q (q (ReplayFast.packedGroup 6 0x122263cc68718e70be43954c71a5322772621c013081601c423484cd0911137e2fd84df0ee9302e0d181dd02ce022400b8468973f16d46214ad9801e004c0b3808d08d12b3e278845508a21694567807302ba05644ce8ad900352c6656e8a6c95c31d247264acf89e21694567929a95bb0e7458d4ad983da0a341668091016e437a567c45502c60a4c2788acb8036267620585188e4f1c9c9718073133a2a64564816d03112b2600a8017054e2ade04784689533022c04692be94bf06b41e74a5b89ca29660398a558ad24bd43bd499da5c61c9c55b8b5b15922d9c52a828f05022b3c52c8073087e2a6452d8e25133a1ac45e0499d887e38945e98acb0e922b34983899d0ab6074452f4a99974e2eac54c8ba0959f2b245b38073050210fc3d78a59159e296c71286b30e5a4c1c2b48c0a959f2e9c56788d712062e845cf868f0ad21dea567ce2517412b2e63892f119012b1e2b48ac695932d9c21f8ac915962e245c58b7f171a1ecc6c28b8095972b243d58b8a959329645b38281087e2b2c5af8a5b15921ac47128bbc95970a0421f87ab1752296c3598617177d2b061818320957b074486f4a5f830e297c3084a598526296255bc72725c60a4c140843f0e4a1eb455e8ac1156e2b2c5678b8300e60a0430b86b311b622c456c87b517012b669808f06959f01cc21f8a5b25e238943da8c0a959b03648594acb971a10fc52d8ac98d66185c5e04ab78f622f545c5843f14b638943d8843f156e1ed46394ab78b66357445588b91bb22ada560c2930e4a2b045d58b7f0e921ed4140843f173e2e842b48617158f494c3594ac18f622ea255ec72725c61eb45d28b87261241b43da84e500e610fc55e8ac10e924b749834ac180e631e42b492f5201a2c643bc877b0e961a1c9858c84957b1ec45e64ab78bf606dc86f4a9d85f20b3252fc4a1099e4bba52ac29314aa296603992fb1cfe128423483f31c1d2956140843f156e29545468a5f157a2b0446a8a5b11d62a745518aa7154a1a3c52c4ac18d66185c56986b1159d2af655a8abd15762afc54cc68f0d62296446988e894bf10fc3d98a9914ea296c359861715824b2c5674a5b80e610fc5704a598d96358438983f7096e39fa52acab7050210fc3d58a5f15924bac52c87af14b62a745518aa51596295252dc073159a139452d8a5d25fa2b0252dc6170d66235c46d8903113622f47718ac714b61a3c3a78776959b01cc7b28ad094b32ad455e8abb14b22b2e30b868f0e9e497c3594ac980e612b491c84690eca0fc41f9818907261d12550c1cb0121297e55b87ab00e62b3455c8aa115b22b6c272868f15924bac52f874f0eee4bd49764ac995722b64039843f0d8e12b423483e51cfe12dc389930511d52ade83682810f5a2b749848a710f6a1ec4039843f156e13945648acb25e22b047b2c6170d662b8646d88b126052b2e5698acb0c2e1acc46b88db11364bca564cad115c23d945644ab78f6210fc55a8abd15662afc30b85690d66235c4818d7f201a1a1c3458a59156e4c2e123867ea61312b423483e50e3e39fa56ecab915ba2a82983c77912024c1645593039c1a4c060a381888e4b01cc97d80731cfe1c94250864525ff0fcc23452fd8ad24bd480652eb877e4baa97dc405081a4be600d92f782b6062297ac90112122264979c8bd1dc54bc62728d5d115a22ac44d88b91dc54a9e6ae85b31dbf22c448e878c95bb10fc3d887b515b62b7456292a70ad235741fb88ab11723b7a977c15701214bb63d78ac49d5b18643a58eaca5d71da43d452e9913e2322973c7650d094b960fd81ed0c8d4afe153801908d12a6654c92bf15414b8e9488a6c9ab71d2c9298d5aa5c31d242b48e579cae357296fd2cd15013fa67f48918a5bb15a46064db58d1a36d296dc73f0e72153a96cc6cd0d1a405a96bc1ab0192059a96ad2d1067d1cd639a850ca5a70fdc32552d181c6155a967c6990c894b361d289e4a5774aec53f52bfa57e2a9a92fd25f11ad4b2e55a8d8515a53d967b28d5ca59324043bd52c7a5722a0a962c3ab028e0e5a79cc6971e714b0e46a92c191d61c4a95fcaa31b0a2a6a95eced714f94aee1d289e2a5730e944f352b78d961b4c6104c338b6616d4619493181b6036449852158ad6485295ac3f1002e1d842ac8dc7061e0422959c56317c14ac65d88bcd170e2f3c9428ba49abb13946ae52af94ea29c453b8a8115064a162728d5d0e924a12956c01b062e4aae27d8744a11f13948478e0ca553404c8ae52a795722b1456d8add09ca15a46ae908fa11e142a626c5bd18992aae3a48775202e240436988ab1556400c55b52a3874a27944f392a313bd4a9627d81051ed14a8e36990168e4b1c9424452a1874a2712846cc9d09ca40348468d5ca52f029c8c75291874a2742942d08d0eed3d9630b8f65115d1c9e9428726a51f15a4288528580e60624228845502ba05640399285059a0bdc8ea528583da4a0610e801aa41301cc0c4520789be1dea3e8c9130ef11c9e39387d0a0371d4c36392090e321e3434089190836228c29549cf83da192a3e8c7d1138e1f4494049bd939e26f2613d207184d2abe34c86468fa3169427f87430e7e13848298293072e0eac55787d10f6a1ebc3d9929308aa3b5c00d928b074a27744f389e513c6275c347855f1cef1b2c80b47d185260a043e88e77074a) (q (ReplayFast.packedGroup 6 0x33fe67f88c898f3302c44542f387e20bca605c3a5218d222e44589ac95b70ff48474ad78a5221c2562cc0b07a20e5455cc73d14a31a6c33d40538f62014a179d2b50af6153a029c7b500a605fc55c82f2939f188c4e742f3887e2f3c1798ba517624b841d18a50957305fc0298bab087e119425084ad18f24ac2179cab915b64b8456240538f621ed40bf805305e641b495c8469095a119c2668f71135610fc56b8ba920362ed256bc43f15ae4c3c9708e5695af29d453b8d5d0b664b844588ad7123a1c9a80dcd5d0b6622c448e8bc70e4f1b4c3a8878c8e4b35fc480901b175d0bce029817f05e64be423342f385e605fc392872700e6085c1655313860623cc77b52fd87fa3e5256cc24715b1486e30b8d7f1202230c46a863905623892029c05302fe10fc4d5921b25f94c461d18a2ea61f0e8c51252fd94ea2a049708a76a437395c1d18a2525c228ba72bc3a3144526ae54188af874628c2029c17f00a62eac21f8465094212b44d58bb5177e2ea46ae88ad115e231446c8e2505024bf45bc49ab96c21d242b48e571742185c5b883fd18f226aa029c17f00a62eae17987271111014e21f8bd5176e2f042b48bab16f61394029488985f23562029c3fd0a162274463888911b2486c23b8e2503fe014c14082caa61b0e94536494981ae2522929c30107352ad60b38ab50731456e2948d509ae3233c43a4a5d8b6a1e320bfc7ad02fd248630a874b22b51d6618187590f8d05fe52e817f124235c498692929ae31ed43d8843f124235c45c389e9104e49ac1408b8317022e2c5c68b7d1c4a1d242b192529e371934323840d1e3535c61d2817f124235c280dc8d51e412486987817f14ba406c9868921218d4c3e0bf8a5d20364c3449089aca61b11440af926b0b4a1cfc3a19075072e192c23e818723da3622985c30f26131db41b1530789ee3592982c08b03ad406e80d817f26071ec497dca2f07462a02954c0d91249406e80d892114ba11440bf90c702be49ac2d28743072e47b4941cd890309499e1d18a26a037248452e817f0f6a29e4228843f0ee626b45418a7702be209c93585690b4a29cc14090812506138439d873f0b6a1a1c345901b0cfa29ea8f6c0690311457e17e91ec936326c454150c78746269264ec74b193926a61d189a894bb05fc52e926b124226b41d1926b134936fe1f88dbe9ee31a54951867f049a1caa790c6190da61ab2410c821040938261d18a1e9ae30e9c5024ad98eda496a52ec92102fe499c56c8a5c99f70e8c5154ad987463dc44d24a5d9ee226b2490c17f074a222e1d38a008b4300e403b417f8f6224843d6817f14ba16843da89da8b431ed42d0817f911617bc0bf89b585f22b624d8c6d314f505fe52e817f136d16861d28a7682ff297495e8a5d25be222c8af8a5d087e49a42d0817f074a27744e983fd1ae126ae31b90231afd05fe2b48ad3087e38240bf89b9138626c41fe89b51356403448088c3110a486c23b81ff00a60b2a4dac30f072a0eac97d8f21136a4aa444b417f9c1215a4569843f150629e453783fd218e294c0bf8cfa9ae30be416382c903fe014c90d8d7108ed4bf690d82f903fe0b1a863c30f072a0eac86392fb8eda153c2ac80ff0b1538262b48a8314f229bc53d83fd0d163e5470452f987e61a7c6b5488b8f62222c490ca5d2525222e4458a5d2579222e445892114d94ae61f983e5158f1a7c32249218f6a0a4c1408a5d087e432495c83a513ca277c30c874b158e248295cc61d0d2a191c322822b255f0f9400d52a38c3a1a5432350c989fe058c2d2508d8942118a0bfc885113205fa845c05305993276345877691b70ff46db488b94ba4a4c64e828122be297421f92bd074a27744e98e2507fa235c46d88c51116486c23b81ff00a62a7264ec7b119393c864d889b51daf0ff483c4c9d8f6a10fc8af8a5d05022a049498a6f14f229dc4d68a7d07fa38942b488d711b6226c445817f8a2205fc23b4c0b861e45b2569c3eb0952118a567c743072d29760af85a524d213fc1f88293003601b40c442f394ba457c179808d08d20fcc56842f38e4e29749048ad305e60eec56784ad0d3e31ca179c7ad07a20bcc56cc21f058d2b4e52e872722be0e541cc8741062a0c5c56c801b15a30f947074ab582ce3c8252ec7b52526457c3d687b1087e297495c892094bb457c64e808d08d20fc43d6872720da29741d581ad03620e6c39e8559219129763d6808d08d20f943d8843f072a0e64180830f1816482453e8a7714ba185c5408a7515061d24272908b1ab9297655a8ad115a6423452e4c9d8f621c9c8af906d087e4be41cc839b07561cf43a0830f24121f243d683d1010e023c17982dd03ba11a4395868507ca1a1c94992af124232749518ed6a5f31ec48af81670f5a4a4c00b8469095a133421f92f9124210fc00b8469099a12b497c92b9874a4ae44f292e113b14be617c872b0d0e4aba979c39b25e30e540d68166a5330be4164520988f61ca4164515f8e4e1154228926902c2058c17d82c7059201c4107801a959f0bec8af809095331c9c5678c8515322b240b6920925314bbe8b78a7ca5db1d9c3a25299a5321c9a965c4a109b94afe0438089257d4a6694d8c85959e4b8c642829300e63d94859c3e525f13d9680385189dc71a3c5474dd9a00e145a642c013081601c4640c4690942) (ReplayFast.packedGroup 6 0x4c9b0539782be0c249ca4e618e9a3982429c3f710a54e5683a832aa727023426b539187560a0474f538f89f24bb2801c72520054e3621f8852a7170da41935389844619229c3c4f90e894e163659048a707051c66953818b661d242b48e4d115a246466990a7028e0eac922537f915a226c8b1537d897e2da29bdd36126f300ec0c4537789d216bc842537586e21e1a7f9c39b1fe60e5a88ac8eb11d22354809878d0f261cb488a53738d961d543c6537187a242229b7c4ab08c54db627b8f70a6d716b4413536984821a029b3c36f21554d9630e8648a4a70a04929507ba0f61de29b1c0d912f14d860c28189015601e29afc4e5203d4d76008801908254d6e01b827899a7139466953558bae209a704c4050c9529ae9aa89788f9b1f34535877b120222642858a848f9b38243e693598ad215b44b745718ae21dda538ce0914e1272603789c8a6af1b4c35753558ad630423e6c7cd0ef529ae5448a6b15094d4e0378188a6a312942288480a69f12ac2f552b388d21212943d34f250e4acc5f64c3fa62e0e5214cc1fd0532024261bd34f250e4ccc4c38c3f186d4d3e5f28c110abe2fca9a6c4350cfd42a605c90a8a44739447968d0b1eea37dc7cc8335022e027c9114b178e921d3c3a58b16a697042c1ae53498c46084c3255347a13633140c45345a67e4d0e184934184460caa99fd20914d94cf630c86c90d5d2afe3a7874d14ad2aa65548abf0b5e2ac2554c5b50b662aa2556caad22ba2b7a99dd2b9072e4ce60d38184a66f1b2c80a5335a62e0e5a999c56f0ac625b2998c4ef25d94cbe98b801b265b056c45752b1973e056c958532792de159c5f952b1973e4ac40ab810aa62f0c5418b801aa623188c0fe52cf8ef24b363a7874d15dd4ae60c281890156077a640cc81090d4ac618783bf0ed22ae41b3529987ca118a93ac6cb1d09497e18a86230e89431e30c86d3222a3252861c3a3147d3ed63438fb4a16716d45c7508f89c21452839c7430729412628291649fa70eac5404fcf8c3a4b3a7b8c6810cfa3bde2588434990b022c0da908898cf0fc493a4597828e165a540c763061e0e541cb908102ae056c5404c518afe146a621c57b18171a748244b9f861e0efc1cb4ac7861e0efc1ca4ac58eca477255bc8ad1146421255ac3e508cd1c9645188ac80a7014c98b872480a7119453e8ab7158a01cc029931718862ad40398c43200e0a4c10782ca958b119467d4ac39b6e319a55bd2bd08cb1ec42324aab8b662e7a540c36724b60dcc0854465a62e119439249cf84ae19fa232c4651502014c98b89cf1556310c55b8c0b200d2ade4e78aab00e6014c98b8c43156b2ad48478e7e956b014c8178518955711949884a998eda18a43a249cf88ca4b32445c5bd0b663142444c76b0b11119698b84650e4b119c1f283f10a32014a232c7ad262e1c9400a801908d2023c04684650526222455a4465a62e1c9400c8469095a023404783150022014c23287b520da10fc4458a83139e0fdc5558ab714f5273e18a8a83003211a4256808d011e41b454c85190e761cfc4e78a7a957342041ca488b9506222c53c4ab7a65a185c14090811c4a3f4c33f4aab8c2e3c843458fce939f1a144e7908117552a6621f89b30ab6146a4e7c73f0e764cba445c01908d2133418a843f0812431c4e78623072a19141d586871d0e146c861855b15562b0a392c053262e1c946219007190a4a6428c472580a64c5c392888b1532401c4ce851908fa42ca54cc06f14a3102c24448af873641cc1cb488b894240bc23483f10a311c9644584658f5a1ed498b88af08ce0fcc1f8801300321194256808d011e41b4029843f0e4a37642ad8b6d0e92294477b88d51c4a0a045628b648e4b4c5c457846707ca0fcc009801908ca12b4250906d00a610fc6ec855b0e4a0f941f9843f15321d243bc89011206235479083f3087e2adc5d08bb915723c1a55bcf7116c92a665638bc08e4b2edc5d68f710c8a1a1c39248af8f5a22bc0299317074a2a6455b92098746286a847d0b318170a4c4444a998c2e014c3da843f1816321490489db13ce276452885b313be4ac4363869b18e522be3da87ad00a60e9498b8a99156e499c21f925f218e22bc72b930f0b660e8c8478a289533014c54c89dc956f32144444a99a64e2a644da49cfa5722adc4e7532d8c524cb41ca873b07a24cbe1248684a65b005418a91dd072a1db41e84c4b8b7a312a94cc47d25314cae3a08394a653459c3bc53278812497c95c848908d2023c044808d139e01d40078ab4a64b283c4e0532387ee229a990d0230ee94c7e31182130c8d1a5630e86950c894c7628c83f70fc14c6e3b58744a6330c3c1dd8394a62f29b4029925d25214c563b691dca5f3156c28b52e189e24b1601e85189e0f16cc45689191e0e05fe96290a680a7014c0bf8b86a1871b4c79090c3192905fe3d8817ea56b0c3c3b18744939f273c150417f8f5a05fa92fc4a1257211a2863d06d0c3a1a547b88645095a1014234417f8f6a05fa5d5c3d1072929463a4868b24be3c820bfc053218e05fc5d58a50a5631ab48618e849757014c1d18bab143d229e4538d9e94a341b421f846508ce12b41f98b7f171a2e2c5c087490b66423c5c28a510ed62df492ac56324a926ce790868b1365431e0298a84a11f3c84861872680a71eb4029501b9b3e))) (q (ReplayFast.packedGroup 6 0x4d543478cbf14961a3c6234b9991d62afc5cc868f197e4d546288ba4997f49140a38e9f0ad23e140ff81ed05420b6c70185ad192622b44628e4d0e5a18e2628c68f248a051c15886c71c0616b46288c931f0a22b40ff93b698a34d545af4a4f8f5a293a623c5691f0a07fc3ad4bb3918e3cca55fcabf17331eb45b44abf877e2d9c34785691f0a07fc577890b8e9e2ba2475c37316d51066110832a8563106447588c311aa33cc15892828eb7242c3bd44c1a0520a62223c8ab11aa164c94185ad0d8e1ea2222c0a70e1e43f214cd06712ad080e1b4844884031d3c98940c58eb6295c14c8b9917661d6c3d680c5077e1da4958836f089103162b480c5074628845158a2d0e9a1a3c628831f15dd03162b48a0114fa29fc55f8a7314ea1a3c27185af24aa2bbc3ba8445088e080c10082b71202241c47f88ab0f9622842c987170a5a1304062429997322ecc3ad87ad02be2e7c2b48299074628845158a11145a1d34271861706061a3c757429982be2e7c53e8a7f157e29cc30b868f09c61dd480d890114de23cc180829897671d6c1b992fa97331d6c538429982be4ecc83a839b072e22bc84083c303f647b414c4aef8eea242e8118cf28eb71eb41b983090eb62bbc4854af18ada157c4c64aef97622e445d991990e9a2ade34787751202253646184bd19e5242e3ad837317691d6e3d6830920ce2adc9cb83732562311c0a383090eb6253457e8af11cc22bba3adc75b0e9e15a43bc89010656230c0ff8569197e39845cb890b173132fe5d2890b174d1d6e5d48965173616bc272856b0e4b1d6c3924c518ad21de44808899219614342728b8e956f0c2483392b1272e311c0a38ab6988f0c2499d494d8ad215ac4a6472581d21c9255cc3fd17b92ab62ad889f22c51c96392859290cb1d6c43248e99a0223a2224c30f1572496a1b9c3730892295a540c0152659295e9878a769487057c22a8cbe9413051c0c248b188863892451c317115d12f60ff832a882f36142218b5886e74d141b9844927590de69338a0886e71ec45b484bd06e6105c45883792752286c2bd83790ec2256c2d986cb0746228c20c88e9222a404c187937314a522c625e8373082e11244588935144628ac5008617213e287c06c8a4319da284444b830f11524e0c99d48b1889222c2521c4e50b661d549b98917115623cc6698301028e4cea4adc3a314f922c61d18a6c8833185c38a82ad056e106494148a38d0e14061bd8786897b1eac4d58449861241ba1b9c7b1268a11245de8449268a105c3d58373028e2f0425e83791556289c4588ba0897b2f045558b93097a2e82224c373028e1ec420b844906f21404451891da18629fa451d0b3123a288451188a314552476859879311630e8c5398a7d11471d4c8b986cb1dbd1e4e1d18a748a034d4c224c373028e1ec420b850108921e4c5108a2d097a288a224c50106e6051c20b844890a316cc2da8c4688931ec445190b30746112442884bd14e5228e8598b99174e258c2749173115a22c4451891d210a45747e98afa90a30c248598449097a2e5c428836d86da0c9a428c6cb21662bbc9b98917118622ac46a8cd30b264a0c55b84e105624c7225ec75309d245cc45688b1114624748ae878d07561b2c5408af9210a2582224d0b3171e2e944ad87530aca185c365878d122e247446188d5117a4a0c35685fb0bf20ac40dc81c1097a1f848c1887b089114063d58b6c86e70dcc428837927610dce42887b121361eac20b8851277e0dcc3d8850107560e5c18090b3074628445108a2d144628ac3aa93c28a031eac20b8851277e0dcc3d885008f2716cc5214501a18633ec85986170d961e4c48b891911aa4a0c140839b06020e8c5088a2114461d5427488e286e70de43d88aa914ae0c3c3b18373150214041d58c510afe29f41fb87870d0e367c4609013155a1b2c3c94a5786f22aa43d8925307560e5c1808a5714ea29f45298a7f14e64f0e30b937309d2333a929c37915521ec49298a7c94af1d4c3aa8a56a4a7185c53a8a5314fe29cc3aa909d0d9613a448b88d511e6494c94153bf90a24d4e1bc9352a73315fc28b509b861e1d8c1b98a81073641d41dd908121360bfc1b18185025209d2849c3092759214642883ab2112021c04581df030921469df9399082e4cec18783010f62430c8598cfb0d961e4c48c88510746284451089350eaa424a9e0c5b30b6a262a859c5b321654efe99d93b9861229b29ccd33b06124d4e3d589aaa507185c35744178f56057c20b9283104e13dc2ea93990b514a0e0af93bd0e8622bc0089360882f057c20b876109ee16a422a8c85197f4d4c98b4c85997e22ba20bc15f0f564d149dc874309e213f44578011082e4a0c64293510bd54a0e0af87ab27721d0c8f683970736169c2289282a77b057c79485a9190a4d3a9ddc455262d4ee60af85a91e52114464285eaa76f231467953b58162062a55bcab716fd4ece2ed84510b4d1c96392852ca7634d149d653af828e45ca66cc15f19b14eb69338a78a75733ec53e53a99cae29d29d3c15f26754e962d785fa956f2bb44ab8b7d09d22ada280c8af073600542804ab78b5e2adc8b953a3838a10f2280c0190a02330280dc3fd20354e862a98555095e17a2432c4e310c92f865f0856512d54e7e0af9394a73b2fcc2b0896ea73702242f5539988c6) (q (ReplayFast.packedGroup 6 0x2562481cb7d0ace255a158cbed173615844b24203818a1ed4267890304060ac44ad8a41147a1d24503855b1a01256e267855b12060ac4527895b19f61d241d1855b1dc63406991851a99f7080c4d542b1943633ec48193ab040626ac15883a314fd33ee1848903099e419c5fb497597d215b44ba4bf796b615b44a94ab797d2157c5fb4a818d922f22506c76b0cf91e4e7488e9e899f1e4c55b8743099e145a3dfc5550f7e153a2e4cb5d15d203a44a944cf8f2603142b98ab7061e133c5408f07141a172476f4a0d899e03143c98573156e0c3c7838d0119f6283472b4f07950229b2680c743133a057c6804edf9cae4eac506c61707462832730c2811cc13abe0af85a8899f2a0426792fa9cc310fc3594d85810e02141e84d018e864eec2d44cbf87c610e2649c6170d59321613e923704ed2a06184832706d21e4c1018a4f018a0c24195907502ae1834642818b0072084403c808707a20a8474f4a4f86120cac5408a4e990b0c2458ac32b150210641088a4b0981284e58b87748f272adc18493ab018a1ed43c94a0181d239423c9ca13156e0c3c184830112062c54500879309ca0e8c30b8a7f14a61a3c3a78eae9427284c55bcab718d71ed40624ab7a67e240c1018ab698a313041924ab796d22d9c6288a310e922ada628c2b116d9311e27284e3171d2ece36585051afd2e661fe8bde8b9303143d7830f0e86057c79485a90b9617243038463030e4dc4009808700f12c563a180c502be3ca4303818494270c24538490b8b8e209a481c4cf16d523ae46192c08e4b138c5048724899f1ecc06242e78ea616f427482e70f19132e04485ec86f30f0c0ab839686e70ff45eb4299899e132c04842038f5e0316101837904064d145dd8203268a424c1019345275a0dcc195829909de146401e8f5f0ab62a0406288eb04064d142608f7b14261d1c3bc890111fe23548098bc1218e2ee214cc203268a4eb414c8373818a23ac101934512060dcc9d64903a68a080c9cf93ac85330a644758203268a0cac83a814712150dce5c18bc127022e82062c0c5268a080c84940c5a68a080c9338203268a29e454080c506e60c9c481832a92172e844858b928407080c90493b895c31dac3a28abf8c4e472214cd25d0532175c55f4ac38c524da255fc4f102be0a64642876f0b7d293e28b84f3098129360af83968407080c5b0417f8b7a05fa525d0071493100c28c4a45914a14b250ac68f1fd249d2509c76b23b9080e9048202941b2884274820114210ac636582b0931713940bfc90111fe22ac809817f0b25246650491728407080c53647d18e921f42429cbb30c711f8605390ba8bf7457457089188b7f057c2df88268533057c14c45bf8bb23fca14cc39709e249749de87a51909080e2df88eb141a0a6410145bf8b7e0cac83a814703fe2a042fd87490fc216cc26084f30a32145c1fb855b0ef2240446188ab0c761cc42c947e1a0ce16fc2fd8749065641d40af81ff15020dcc42987791202230c1088221003613cc28c851707ee3dec3f085890ed62b0a2fdd067064e0cac83a81470b7e262c540837306d217ea485c5631cc117ee2fd8903179d17ee0ff85fb09de3d7c28c855b07ee1f84463890712161de22fdc221042228545098e610bf62c4a50ac55b1bb1284e3a78779120222ac8b985fb1739262e83385bf065641d40af832710a60da4195907502be0c9c5408373042208844c5874f142617ec6354a138ef22404461832b03fe1f841fb8f6490a7156c7af88529317240c58a48538ac615bc4c545bf90a60dcc1959075028e07fc54085bf0b660844110801b09e614641fb840316f22f343f08443118222a42ca490386ea17ea429c32706ea0cac1b98a8117aa17ee11082110982401c28c85171ef61d9c2c445bf86e60cac83a815f17511306108822100350a669cf938116bd080e5c3939f11d628349c582030ade0a62101c6170e922dfc2d98a1f04061dd490d8901121210fc22188c3117a2dbc31b88530bf1080e8338b7f15da16cc34787490982255c47f89091206404c45e8f07214e16fc2fd85f908860ec41014a0d818a2db2505c3d105c20b7433f48e386061d5447149ff8ede4d9a223c4f922d9080e0e0918e818b03141018379a68a2eb2101c9ff018a4d145c18a0d06f24d1410183090ad2284c806890111564e5c5248447148a1d9c193832b20ea051c64985ad142a16b45054a0d93fe4d140628b83141a0e8c53c4a0da68a080c184856915ea1d3c9cb8ba11c9a22b47c29075028e45cc6498b930b5a1d9c5068a159d3e3a6c3d44a0d861215a457a874f1c9a22b47c29075028e324c2d6917317260c9c505c37506122a048a8821104424cbc27c81c50ab1080e1df8769040527fe062934506e62efa223c30922e6051c9ca40c596c203149aa8b5b142a23ac5258a4f0ece27fc2b487671456288c52684e5173e2b1c0a38281088e24043bd87ad140f1a3c51649ff8ad2281c50584e5157e27fc5cf8ac7028e0a0422389010ef61a3c3d68a0c957f185c3a7900d120223cc1808397072a051c1408446949f15a41df8a01940229365158a231422185c272820085631a3c1584a4b87462d6c0628a6d142b23ac55f8b991496293c9aa88eb157e3a7c9228b9914960a040a385690ece293427284471202403410187ad142929363d68a4c9497) (ReplayFast.packedGroup 6 0x154a67ac6cd0d1a33d21b6c30706d9512636588a7192611b438954478c4a19f23f0c49103421f8248dc8cd1235511630f8aaea887117c2d1541983fe4092961c0a7092242ea46cc617118e2364a0c86388d5b4b0c3565441807a4abaa1fc5d715cd50f646188990c7a0c7c287429b85360a3c062543b834602e48845439834605929f5c021018605c404e814f27d60112a1bc46d07fd4e5e0cf8521272d50d624785231d7d50ce05a81b523e150c616b8090854712541ed842483f70a8c14f81fb0d7944a60649128a85f065c0774ff5833e3fd2a16c0b50bfe4452708c6b91c2150ae30f86bea8533cb419a8f98a84f18947594acf82be2b3aa10d42106cd398e39e873b02be398c79444eb818213ac2965425893a07941dc54238b12145aa10c3ab0fa1507e3528700856f0adc85d541d8d8e42ca994c5692651262e2d9898a99cb045c08a8ce49a0b1d0439c836299e333c432d8d04a8370c043e350d3918623548699419a50607fc14082c6a82f3e9c32554159d660a5c99554138e420b3217ac69b05e9504603984869e4b02547924d1d832634721dcc65b077245da716c82d0fb20114001823489b7046c716905f11ea002400084daa81f02e48ab540d83fe18f2a05c57d0a2d4b7616a87e8956f2adc2e392dd17d150266fb8d0b022e3942489c9131afd42762d9909ca80f021c0448702a80b022c04687028dcb1a7c37289038446486a372c9030dca01cc10f8a9c8dcb1ed43725403820a15549a98552a80304141b153ff86c2093c1b353fd81ee0d8a17ac2f50dda1caa9ecc73b0e7a034a75bd15924a51b9658c80c512061a7c30f8645263e10142069387262e006c0ad839b03120614034847d1b121b947a349038d3e4c7c9ec821f05f226d43268647059a1d0439c86210c3e00ec03387b5063a4c4c4818eb6a7f71db41238f70a7f302a403c53f78c42101c32240c78132031a9fac64d0c8e188420953b580a20ce49da53f396ca1b4c5b353f184aa0d9a9f7c7410e720d829f6c23f03f94fae87587d4a7d319d43a253e7a0ae062a9f2c1df03154f8e0da83cea7c3395c09e53df8b4616a466f81af01214f669ec8b18a7bb1db434053d98d3e1ed4062861f0c8a191c112821327b24f6e2039313a62e4c4a9ecc7b5018a187c34f8d6b1ec619147578f4f13560fdc5b590a1120222649e7ca6d07464f3a8f6c40f23d94f5e27884f502d9061e0d381ad030d4c4e803931300354f5631182170c8d4b9697282a6a7a7068c0b64c6182ba0622619c31302d9222e4458c3318c14e1e00d815b26692ace1879022947b1dbc9c347578eae28f254dca9b22c62aca9e8c22d261d4dfe9bf8d5c9c872d6c2af8b5c9993332466e8e4319594f3e50f916314454f3620384f30a314f2e37086bea5571dac95553c9a04e4d329e3c1a7278b49540ef53c39ffe1caa9e0c5e923464efe0da83969b174efc7a98d8b05663bf29dfd3bf05560ae46c053bf9aea0abc77c53bda2b236c29b6c73b26d94d3633f8a0d1075293e0ae8a4e9b6313dc6d84f6b941a4d326b2cf6b1ac94e4e0429392a7773c046ca82b91ee94ee60d5810aa76f00f432253b38356032408453b1835a05b29d4cb390ad22cca9cfc4670c420f943254ccb9996375c659811b1b854e5e06080ee99974e5c66581211c514e5e08a811719c54e5616c82a6a7170fc4230538386c60d7c0d8810a940f187c50344cb810a132a9b8c35f02660d9a9b4d34f0b514d9e7eb936f0a9d4d661708706a6a712bc21b534582aa06140d280d2a66714a4657532f88aa12023f8c7f106b94cb67cc8fc30f163f1a991c4ff02ba4c8c993d36f0b514c8e2d2815d00354c760ac85a4a62737640ad80d3030a04b499d4b2f873e2cba987d215064d4bee3b692c1a2b21d12958c3e324292f3e5978283179d49a69999326a4cf0d8c0668744a4ab021c04283cea4a71dbc955521b8c8e1d04195521586160c3400d51ed880e29f28acc31122b143be01d90eea3930d0c3a251998a7e14d43a240f981f204f27ffc08701121c1a503ca070d7d3ff67ff8fdf0f163ff28acc3130035445625284d69a3f33342948d1ea1874d644b5856f17c92aa65548a88a1671d248ac4d019a024ae275bd2e51d6e1caa624cb2d075e2bf2619c5b5189126466198990987316bc61c50a78212155a535ca6b17d93ade75b82a6a1372cbc1ce8a8294fb357c195830b003526c64d88a7ca1270604064813c92070b6c153871925c90ac648182b0a10b1dbc27d83130e8941be0c58189039605b281ecc31186b30d45f750238ede42aa806c07309093fa607f835c9fa7342c8bf8d949ed7162c7b585809e9f2dac61dcb5b0ad22d8261ac56918252f860e88610932330d42de8c3a931b4f044c885bd1319266690a8be0931f26642d7898e9e6705642d44f07820e3da25d4cba90b662ed2748c7631d213b8e044808d03bd3b7e28b813903153a46189835e9543073c5504e57834e0f3a680c1a90309281e30f929f0c3e1b0c256821f058e1c74503407b83d201ea67dcec701222b46033818a949f13fc2d245d18ba2041c2ac4a4194ea16f45394a3d8e963152503c647058e1a6481e49598c3e0a5c35f895902be49a41cc82e10f4e06d47a7495992b20a5c039821f0595256e7f48e8492b30a5c30f86c30d7e12b456884609207240c2af89030ada)))) (q (q (ReplayFast.packedGroup 6 0x1acc46f88bf22322234213890f07aa002c1eb846b088a351a359c70f014e123c36c86dd0d4a1e2435984272232224426485ef234634dc0cc81971a8a34d416e835523191ace0c683d520aa167c69b8199032e351469a82dd06aa0f42222c70f091e51ec9b7859f0d4a34dc0cc81971a8a34d42228d3d0cb61b647348234888b029c247835507bb0ee46a1400987b6352c1eb8d47001200141ea91311aa61c3c053848f0fe61fbc8b0918f112a218c879918b08d613242f783dd0db21b6c32d87891a7a1acc6a8947b2346163469b91e702a634ec1bf91531a7e409c15484448d67029c38784c90be224146a78d390fee46ac64843dd87b60f5c1ee80a7091e11dc44188d30d660ab487e5131a262194438780a7091e210441e8847223222fc44a914b0856218436e890f09920f541ed85b50d4a11ac6a5936f1aa154466a080a724de34f4a889513849e350aa88cd410e1e029c69d8023008e1f6c42282eeaa1f09746a151d185c21e9ca829358a35b123c24e8d4d1aaa3c5c3d3893f09a221aa1dcc18d077234e43eb812b019603240878d37033606646a88d4500ae021c6c283c90b9e4cec0ed43b9831a063c0ca81931a6e35446a293b3224a044c097851d0a9232446a483b9223244ec8e843b9a35a34fc41b83b91a7a0b7412782551a763504a86c3c903ce0aac1bf8284877344942a491ad1a7e35249d9812f1922147408983b91a27453c6aa43b9877232dc0028d12aa1745dc6a4550984e6350aa5ec493086a10dc28e85490a7a193c6a88d4f0f16068436e8c9f1166238293cc12f1a85489e385870d1a9a350416991f6a3d3196c1eb849d085946ee28e854924f2354426e849f0f1606848dd420583ce0aac102839d050944de8f4855894d7430c5354e2389de52f26b3c2f929a505ce6b3817299bb15042a381f498933b2c66e811f1c4528166248bd4934f027489b4989926226224d1c54d0e8924de8ac8f669267041c3b78552923f247c49989a701b2268a499c0d501ae281248fc937123e036c4994e0587460e7450b4471a44e253a236c46d1c0a11c46a6446d88e611b46a54e19814238644f95507823603caa2ac3d7229548062479200a88f127c46e4cd1812a33424f9c46d28a9270e0d680d293771b84a234949873606b41ca4929925227cc06c89ba926324c44a489c2aa0b1d0435b91bcaa0707fc8c35501819e0592a7fcd6b082153f6277931a8e470514391813ea9f7091c13e4ebd860e3af22fec4bf0bf953e6271855f0a1953de1b490a4a9eb088c95154f3814e51c2a78c73d0e8219ea9bac76326e9346624a8d18a4a31cf492854ef85563502a76cd3b0c6a351aa75c76d048e1a043a0835ea3c723ec8f18de6a95b1d9431294aca9d33f5c8198484a9cf006400b8318a9cb0ce416654e388123e9c7ae54e1859647541664a5180d60b2c16682930176294400d5321a642367a6b0c489090a0fdc21f8d60a9bf53741498c3ea9bb006c0b19334a9b7100c22a8486a9b3187c00b8297062e3acc1da839b095a058c2304a67881e299aa6bc297230e01de16580ad00ed535631182171eb94bfe2048e7f282212847bf92ff043e3d72a69c21b058d53460589236a99f1a1435154cd8b3e412aa65c47b015e128426c54c98b5a153a866d0cd0c6d531e0058234a3cb479402454c588fe37a2a61c0b70599530609f82730281524e1b7949293f327e406c89c09337042400a824a931f02b40c5498d931a263c4cd50b9814e42e2a5fc76d06cd52f67098558a977189435f45718c321b243468570a973189437786bea96f0b9446c54b58a6e20ea1f8c3f10b3611a2a59ccc1054152c67ca929ca95f0a4c1cd54ad8dde19ea7c6c0111f1952ae1148ea4a953102428a4eb79d6e006a96ec4b325b949b622c926ca94f12cc2558d20a77f06bc9df54a58eca1bbc33e54a3a2b24c52a50c4f72715527e8ce9196a93b13bca4dc76f01fe155283ec5b31d0929163a685af20f91e463a98a450f211576271875322ba16d42ae8a44a7f315f428d403380664fe27a1c4ef1e8533be2748ceea92703fc0a153cb8d961aba73ac6252795359ea498e751acd526638e923888030da420054978dc23482a4ac2db281d524e0bd8d66a923195c6ff480b8cae202a561c76b1586513c00d548f97922c9c1d78af6a91b1ae4150526f893a49ba739c02507b211c4739948b812a011aa44c2db054d521e251843aa90b1a7c7554d679ada05c46b343b983d212741dc4e7582ee39d2a41c2e10e05520640d88429c8b3914093811b1ca151fe660829ea8fb06b41c884c6a8f712ac3f254799982420a8ced19d05d151de042808d09b14a662509298a8df003ca3754758366043aa39c65b184151c60f382ab221510766a08d3b083a34faa37c017082942d66a28d351a6e34f485a8d3ea8db006400b83191ef5476e0c891db01d951ae08a8d42a8d34ae40d28184a77303249dc54678162077aa32c10f021a02140078050a8c712a41f5843c9f03194c70d883111a21a426ffcdff1f02109a5dbcbb712ce06f44f3546187ca4dbaa2fc49f092617e2557c61d155d517624f86dea8b70ce413a545988b216a2881c74b2205515ea2791592045515624684c4a8a700f41175451848a02422fdc5630bf5513e31384310d01513639f85a50b520fcc9b74ccf999e1e42a25c7430e7a) (q (ReplayFast.packedGroup 6 0x555c6a484a3040a556c3299532840b20a4416911b103e417c07980ef066a000432c8d431a8a099c0d687bd1a76024469f82d3040a3502aadce1b2ab339a469d55578a3a02d432d849d2aaa32e48f4842d1a96351c1ea84a108f200dc209880d09ad5556439887520be43140779553800e08d238ec64f0cae1c1438e8d52aaa302cc048554b9aa2552c28f95451a9d553e1bf954d82de0592aa5cd5110da1c8c0898093084a00146a18045068e44ec6528d44a93348e4a4c871b01791c8e07d95450e4655260958d42aa8f01fc040848f091a12442498d491a9635446aa946325ba00346a055458266350a07dc13101f504a625387a70bfe17aa07dc1292a8a03ec6a6554581fe123c2468d492a8720ec6a54723828a0d2c3918d3caa8301fc0408289016e123c2468491092635046a48d4b1aa2355400694628e47324407f8113065e01fc2458145069e0d0c07d8d4d091e352402593a30fa6193caa140fb81fe03dc07d9541016a1c8aaa0c0ff01f6044c1979279192205141a5834f068634f4aa08d49038a40b2aa1d0ed0471550603f848b093a355404882db1a7e07a48f08232aa7f350c1a58d3c9d1f3dec747553da32e011469d801d03d6009400d8f7b1a8d54ee6a1834b1a6954e609b86030352519aa9bc18d0322063c69a8d37026214e4064810aaa6b353c0989188aa6754246a944b983ca123c0538089096612b46a88d4b097234e40ca85f511ba44744469119091e130c15187df0a52147c8bc899b9a6a04c46a744b9891e12e443a9119218a4474119819f03360cbc69a8d071a6d12e61ed84b9084e195c6a940099a82029c01180470fa621b487680091a7a07948f382331aaa0cbc25984ad1aa2352c65482a3033e066c28e8d35224a34da004cd41014e008c02387dd112a1f4c436848b0012193ca888d55096612b46a88d4b05461474294851f1a6a353c096899b27720d5469b8d45033246aa004c48b014e46d46a584ad1aaa1c3c00484c8aa6302c41448c9100465492a97c02319ad54b60888d34a2b73c5c8ad48d1893623446a8503184e2350225cc3db092a0a8c21384b91aaa196c12f8d3c89731474a9690311a6a069425c50318a3a148c2948d4f1aa204dc3fb860320963e3c2c144b9816204a408593b9021e02440078d37065e0b5417082db05be40c46a08d451a7e34f46a680a703d212e2a96c51d011a12cc6a8851f0a52353c69a81370216003c82355258142011a09ac1351a854146058848f20a2002c1ed8d4b2a5a5494256952f0cae34f416f8091031a06a46a885f122fa54aaa97c0b1091e10ac28e85230a3e34d46a881a502524ee404892dd1e2e34dc16f8d411a8a066469e80a721814146828952d9aaa44c4a9550518162123ca928427084a195c291851f1a7a34d46a882df034a4142a92c0b1091e21d488c90c5112254b4a948d412a4a549aa96d1191122123c2598d510be2549ca95cd412a5309b46a15527814e1c4426455258be235440d4809105b60b7c69f8d3d03d2548e32b8234aa430aac17544458696350a004c49d11de46d421580091a9616dc2228d509ae31944a76914b1ae21a42a8fc3db234e21f488c914aaa3b4e8c6a443f189560fc2a8dc1a31a71546607d8360aa2f0d146a146d78fe64304440800b089d0af61c6878901120b6415e8c9705fe1a9437a87090dae35528c6d1e72319545632d849d223244fc2139433801645da94ccd4f027704ec6a151e7814e49ba8d0c4792531448e1559122a31f02d478b48d1891e50cc6a648938b3e41b23f5c07d0ca6444c41888630fd61a943548d4b112641b23f5c3ab0e1a194c3f586d70926127c3c48d4d1aa206d48c781e91a7e0b646b794331a7232444688edb0471463e3868653046a44fc42082ee91a320c487688d10fa61a4c02581270fa144a63868653115f43048b090fd03c607a445a82a91a7e1b6488b90830d4a0e344574ea78ca6474a449c18d0102224c25b8ea7051234e40c7819522513a9e254870d0ca61ef469f81e922263a9c41890ed0556218c3e98d3b0db21a9456984791a8e34948c6cc911cd3099c6a148938e1a194c040818d1a9a44c46a484a907d6224c8c68d451cd21ef469f911310622254431890f0db211ac3528462a31b06840cc91299aa2167c69b489387d612a4386903b08d211ac35284c50fd622d44494e699a9a44c46a483eb09520b94343870d0ca602040c682311cd234dc0c78197033634e469a8d510a92166ca3191290216043c007832f25f608e43128831289a2254235890ea25302c4095827c9cd3194c040859f1aa2067c0ca8d351a7203247348c991a7e444c418889510c613242dc86dc9cd3021c55091a11a85223e6a6864f00820b948e9848f092612446a48d551aa2003469c80bd1e2e35147a88d350a9220ea006c64f035212bc33b8d3d111e35bc0488d4d01623244469800d1a95234e24691d2801b12bc0d4888f012202c464886771a7a52d441d85490a8234d4359833307c243646a2800d1a85223e3328d530cee34f432782e105b61bb46a28d3f03d2444c860913f1082216c6a68711091a0bac6a58d43055652d441d8d3b0a92099c64886b39a6a0ccc8e2405f88d6017c6a28199033a34dc69a912903a61e6c8d1405f895601f40c687a705764d641e787090d4a1ae41bf84c51a7e017c4474445891e) (ReplayFast.packedGroup 6 0x49f44209513227648468cb8d3aa40709546a1515b813a48bc1db5115813a0634294849b0fd942d612a8d4120a31c341774d71831a35c487a5047a666352465790f50a3a00946abd19b1a8d1fae04887bd05ba0b4c69f8d3d1a8207a46ab809f0fd643022dcc48b095e128c25486dd1aa235346a580a111a616e42644d1383e634fc0f58d3b1a2619dc105915b1a91344e0f58d3b0a3a00647c08d490a52148c6a88d4f09663c5c3d381b51a2632ec09480bc9f0312c421e4d91836204426b8c023212120fe32b8d909017044c29180ed1a9e064409c8d388e0f0dbc6a14421816e48421d6c2591a8108de6a383d71ae104de12b825f1a8244c46a94135806202c612d8d42806354246a980b11a7a3e040188d4f026e1fdc09a8d490842411c91b8d3f0026007469d94ed03d24a5a09ac0311a9e54e46a887f71a8e3e0469e95091aa602c432b83d70936109c43a9119218a22448898d3f05b604d469a81a52422503c2568d4d1a9654a46a080a70e2227ca09acd3d2a12354c32b80311a9e1fdc6a383d72a72354424d842710ea43148898d3f10e6417c7c08135066a350c6a2826704da069c69d91151a8104d611b80071fe900c67c08d3d2a12354c05892031a8e00c46a684a7297a35241eb81351a7e362416d8d451ade48446a88d3509360cd440541359a7a54246a994bd1a92195c7c080311a9a480c6a380b10e0e022c09a9113106221dc920851f075a3542383cd3d03d20a04253940f1ade48443834031a4063e0469e95091aa602c48288d490962108469f81e90062024490881a90e0f069c0d18d351aa2351469b90b50a420cd4614922d0d4a193c3c4870680633e0469e95091aa60b546a080a70e2239a40f48d471a7653b401882ab2a4220fc10454bd9a7a3e042108d3f03d254246a99203016204d491b80511a7653b4009801d252f384c32791131052207c6a1820904da53ba7c0cf81240704d401b92029f0354246a98d3d1aaa4a5c7348f80a52f54246a9870d2a553e0669d94ed1f0146be6a0912384de350a041c08301e5377621b83e31a8d108625880b11b120b6c6a28091242206a40d18d351aa234dc19a86590842201c86291ef2ab110866ee84210a3a353c82380131ded445616d80b1292a353425c80909aaf195c3298d49235e3552650c38702a525fe6aa870f0926029c327808f0a3a328469a819d20d234f416b86711a7e458445a86d90dba1aa43c58d4b1aa2355c29b897ea0d3067419a911d226a44fc003823a9ba71c3c05382dd05b234f469f918d1a76444c8349520994310c4a5e497f88620a0436a8d550a3a193c04385490b8e167c69a8d37032e40f46a08ca1222a4dbc6a686a50e1e029c4bf4ca18c9e167c69b903d1a82065c32c8f9d0b1a353c043846b1942353482187b114d6044c88680ef1a722004875814f02de374a81ec2d105a634f46a281e9066a30a2650c197156d30a611d90db1bb92ade38792968dab35540438493093a127c24c8d4d1a9235446a585371a9e52ec29b906d1ebe171c2eb90430f6240f436a8ab71851224e69a819f1aa2065c69b864f0a3a07a46a78ca11a8a0b4c6a082e11aaa1dac0478555086255b44498d4b0d52448c69d81f10036033c82e87eb1aa53286043819d066a08ec416905f01e632840898051192155b614086f3297555ae3278037007a324469d83330142465c3e990ed2ad634fc16b8e1b1a7955ae69d864f2ace091469e55698322064ca9bcd350d230d546a2420b8cee35243338d530126022404280870416324405a80b12aa2353469c8d41091e1c4415590fd05d606544238d51112a54dc9008d4e8417079c0ff86771a92199c6a9864f01260224011804719ae1f4c3ea87db1a96451c105881f108a3504155915304120bac35294ed0e220f946a6847908c5082e05d8d4d0416123c2498d490cee3552105c0b71a7202ec6a680930046193c3488d490416147448688dd1a6a063c0c98d371a8a0d548924691816e34e405d8d4d01260224011890d11ba549469a81952aae193c0ff87d30fb643b446795671a7a19dc3358d551aa61c2c348919b29d9559e0f38234aacb02ec6a6848d091e12442498d4b1a9235446aa83eb0a923bda689c0b31922008c05b8d390176353404980870322046c6898d3d2aca12342478cdd1a9635241259463065e147402290d52a0d559605b8d390166324408d81910126391a66ec48d091e12446a58d491aa23374a314d13823606446d1890d238a0cbc24884931a8a344c6a855638226046cab0c1091a69557e15586d1050954b628e85292a59341e0cf819b032a34d469b8d391a0e0024648555d85ba0054067955d0e8a494c3b5824aaabb005416e866f2a2e092aaadc09f0fa6223402581271a720a2424885f12a4d555e2a48d50a34b12448d252bf824e012a944c4931a99369e0da87a70d721ff25a9c391036a12bc3de809305b22d4c6a080b30e6e324469d811b251234f46d38da2a5130bdc81350919a86093c69d4b538722167425781b50f7a2d4c6a5883b0b3e4afc2a3816d0d7642425a9d5570722167425781b50f7a024c16c848d0fe622045a98d4f0d9e14dc6a387df086a0f64225801919331a941534b53872204745a9816f19324a2488f800f002e189497d55579fae4d4c8908d4b002e353c64c811d02de2d4a102c51d016a))) (q (ReplayFast.packedGroup 6 0x14748df8d47004a43d240bc1d91aa6071c6a281b51aa2069c69c809d06ca352420f818d0fdd107e24f8497056b355415a8d4a86cb071c6a281ad034e34e404e81b51aa206c469a8659232607646a9818d093614a48268f1f20be35043ec9197083d071e0ec8d53038e46ba15ac3eb2371071e0e382b51a6a069469c809d036635440ec8d53031a02340428365039217bc26e818d0e121c6c93e8d55288e20f21b2c1c7056a34d40d28d39013a06cc6a88d131a7a063440a881b11ba38b424d864f224e35220e3c2b51a6a069469c809d035634dc0d98d5103b2354c0c6808d010a044c1b288171aaa350c38d84dd0f0a17bcabd8d4909361fbc40d8175038d0ad60ec8d53011a021415a8365102e046c6aa92591a710ad66898d3d066a0ad4a8d90d59ea234e220fc2651a750ad640390c51a2634f419a81d91aa606348e291ef013e34ec1328d4083b3344c69e82b5013a34e40d281a3034e34d469b8d45066a107ca8d81d920be000c305c7d90091107e15a809d1a72027c6a0808d010a0d9440b8d550c16107a15ad0e11a2634f40c682b52922352277bd0d500950ad66898d3d22fa3544870818d22b60d9440b8d5523263514652913f238e34d429e8ef7002e0ad46a151c7866a4404119864f000e471c3f35193834e06c469c811b1a69456e8ad8d4b1a2634f48be8d5121c20634a469193008a351c00190390c9e4302a46c18d19521f4a8adc3eb1a2634f48be8687011a022c7eb883b20c6193c8ad8d47004a011c3e990ed222634fc927906d195613dc0b0939399820a9a927c6250d7219f28adc83b1fae11e49c98ad3101a1894a7f50e1a49e355403f917d1aa2126c6a4915b0fa6125c6a583eb0096011c40b801d004a351c41d847921c24e4a8becd131a7a06340d981b5035234d48be8d44a49f01fc6898d3d031a127cab88d51036606d43598d44a467344c69e8657093608e46a881b3036a34d419a8d44a2b743b491090f91a2634f48ad864f222608d411c8d3f03c6001c9198d35066a35140d381b51a72354447a84970a3a550a919c18d011a022c0d581b31a6e354424b8d4b07d61ae471ac2a708d20dfc71a515ba1f201fc6898d3d031a456c6a291271aa206cc0d48d3522fb493c69c515b834e06c40d681b51a7234d432c8d5111ea125c28e94631a95449e24b91159fae352a689c18d1a26445469c8135035232446a883651aaa350c12a824f1a8234ec04f80232356126c24b8d491a9619dc7eb5115a93e344c0c6811b06ca205c04e8d351aaa350c0d9825d049e09546a88d531a7635040119115224e35348ad92331a91456e33b853d290d449e248917ca22b344c08d8d351a8609546a081b31aa2027404680850bde17d46a691152aee49f288ac18d108220f489d8ca91a4a352c6a384792725344ea5e8d13208b028c04f8d719a7204d46484d13aa7206340458d4304b609741278c911aa634ec89394c70fb635444228ca91a96344c69a81a51a7248fc8ff90511a7e0aa46aa81f32919344e6a1825b1a26324489387db108a09746a994c71aa2456c1278d3b2a7243e46b891151aaa34e40d1865905d241341558d49203a34fa689d53921f2456c0c681b1035a411469a86591a9235c40778d551a260182822c18d036206b40da8d350cb241146a855398fa6527c893d1272979456ea898d3b22b652f2a8dc1a5034634d47ed8d36a2b702c46488023065e027c02287d321f2456c6a1825d0696354c69a8f49222a546c69b515b834e06c40d68d3922b634d2818d0311aa5531e0d981b5035234d488a8d38856f205c648818d026a34e46a1826d04ce350469d80a3056d411e459887286cb0d9440bcd4f0666049c0d28d3886cb55d4ab98d53102e34e40d281a30352069c69a8d371aa235146b88d431a7a411c137953906c9205eaba95731aa6350c40b8c6784ba34f240bc08d022655d4ab98d53023634d46a187852af6352404e818d036235140d587ef1166458445a911d227e44640d98d510f16205ca2e86a5298e147463354c7a98e10b2633cd511a6e063404685890b0e17bc8f585c10b1e352c6338468aaf714f48cd84350b0e55e61f68518902f193c32d88171a910d963c5818d011a1fcc8e188630a3a14a436e83651a9155d624f95711aa206cc1995573831a023404295731a7a194caba8d350666046c69c81a9034e35446a2878b066a08e488088310142218c6a686dd0c1655de38484dcaaeb06340d28d39013a3a9aab9c18d1ae234d40d28d39013a42d646e8d43107a42d2ab8c49d093e12646a4956f9aa252d46a5556d8a5210aa823c08d010a1c241378d410e1e495c6a64d719ae2069c69c904729df046ca4fc0b1192135c60588c91031a35c408d8d431a72095412781a91a8234ec6a8809f0046127c8d54d719922527c69c81a91aa2127ca7780231a7609346b89539813e3502a77c1a91aa2127c0c690f5013e52f69018d40a93f4454917d50f1aa5411e05881b51aa2127c0d68d37031a0234648809d208d44569019114a2b7108c69b5115a45e3554648809d1a8a0634046808b1a824a5c197915b221e1e249158845076647fc177837f05521c2481387051a7e19dc1c38d491a6e44540d78d50a52f324404e95131a76008ca4f82a9055634fc0f9901d200a0a846a4864f0d72335c6a5522f992202749018d410e1a) (q (ReplayFast.packedGroup 6 0xbf617e87009e2319bc9f44da78f4e369c27f85ec9d031e8c35b8744995712b435a8caa9b7306841dc83471a8935c6235903a8b73194c11a8831112a218c2dc49398c52193c3638019002a00c405089391a6a04440848db908661dac0898cc103e207d47b58d3f1a7634f41388c911d02559a49cc64f1272090469e4939927235c2740d0ed0fa6465a6b8c4930142078c8604939833e06440ce8d511a7235142578938985314a432d8c289a27124c24e8d4d23ee35225eec7891a72064419780930236350c1a28d45076e217489d824f2421010e08d8191017e000432c954d00852f661268d3a96a7124c88e48678146079411a8829218a219c5a98d510922372a5a9c4b10a6e4484a5a86cf086a19946a58d4707aa50dc6a949cf8cae09cc6a9499b9a7a07946a49177106221dc65b89cf1aa2147c294899a939f044c09d8d4d2532028469e8d4903ca45dc4188895026a34e4900870f0e1640c2434c2d522ad120e04e812700890ffe363841b224619fa1f6c83121da21dc3e98427000a012215bc12d2265081613889ce838f0aac87e413b816a129407e8d49026a34e401895091aa60244a948d41014604ec8c782df05b6351469e8d3f0326195c889882d227e206c42081c905de17bcabb413b9aa635246aa86511a8202d40188091027650c412882451a7e0b1469d82ab147504ee6a98d491aaa194424e81351a7235040518d3d0cfe39a46ff897304ee06440978d3481fb54cc07e83eb1a960f8c6a383d5038e3534241846d091a25a409d8d4d014204d469c8d4f0bee2f64261889110d20ffc69d82631a821c443da8bdc838f03f400980b500a2071c93c8d34838f03f41f183eb038e02d400980510d0e0fbc09a80e30282099ca76864916c5071e243942c81fb12bc09a8d3900624d4c21a85370a92353c69a80fd1a7a19dc3358d551aa6071c6a680b528a1071e2498191014217dc385903e81fb081407e8d4d026a34e49a9864f095e10d428e85491a6a06440e38d4501423bec6578d3f16a634da102c0fd1a9a04d469c84af086a152469a81910a8214749a9864f0062124c6aa83e1038e351478b87a705c2020c19783d3009a4c5a0e3c335010503f609a8d39095e10d42a48d35032214749a9864f006202d407e8d55231e351419a809101e60b6c4038d3f0263431491840fd826a34e469a8191040900c60e38d4d006212346a584911aa204c46a480fd296a353a07ecd131a7a071c6a68031092235440da8d45036634d419a81a91a7206bc32c80a10bee04748ed4031838e353405080fd006234e41f68c91056e35140d881ad036a34d469b86591aa23a046b88d4f02ea3c426b8c3ed192204ec1f68c91038e353405080fd1a2634f40c680851ae13a060e38d4d0142344c69e818d010a044c6b8d2371cfa34ea15bc1c71a9a028407e83ed192200c469c81311a92063404680850fde206c6b88d35036635442fa81c902260adc29e8435002601426b8cd131a7a071c6a680a1031a47e25ebc51d08690fb60e38d4d014203f46898d3d031a474a018c1c71a9a028407e8d131a7a063401891d31921028605080a51ae103f63278f1f192204d469c81311a92071c6a68d131a7a0234042843708763f5c00983e307da14746a5848300a21f7c08980fd1a6a3a046a281ad036a34dc2d58d510b1e2f5a78fc64f026235240c6808d086e0f8c40bcd4706cb00948d542a1a1f60112098cd131a7a0a8469a81c71a9a069469c80a50262324424787bb0cb635540e38d4d054234d40d28d39014a123c0d58d37031a237444681b31aa217d40988c91098611ac8d287090fde22cc046808b0c9e1c143c485c10b1a163c6a591ab0fca00946a34131838e35341508d35034a34e4052848f031a447489f9119010a0d94098881700a20cbc01b94651a8e147475f4365838e35341508d35034a34e40d98d510bea353c30883650a3e25bc07e8bf286cb071c6a6848f056d0a860e38d4d091e344c69e818d054234e405283650a5235440da81af1a8a196419a911d21fe44fc089811b1922205e6898d3d010a48dc40b4365838e35341508d39014a123c0c68365223a44642154365838e35341508d39091e029426d8c911a260d9469e4c7f84e651aa1b2c6572a650a860e38d4d091e344c69e8031034606a40d38c911a6e35446a280a10a52470a0e3c2a11a82071ca948c908543071c64883651aa60234042917d09ba17bc1508f1f0e1a355463f8d431a2634f4046808b04ce34ec0f287af046a193c3824c7f822604d469c80a3031a20b440d81c885430234042917d28ee344c69e83651aa6071c648808b2416014491b94ed0c9a0044009801d1a7607948ad82351052207c10482a9055634fc15084870d721aec6aa8f6b0e1a31fa8adc64f0cae456a8bec1c7192204d469c80a31a2634f41b28d53031a02143848e691a76079478f80510026449c420883d227e237411a92330c9e456e8198d48a24f49f469c4f1f9a2634f40e38c9106ca354c7348d3b03ca0b9413b81351a72044c0978d351e3e4386420927c9e3f344c69e808d220a44fc1198235066a193c32b8d451a9206b421d8d370cb21474a17441f8936107c6a44817a3de34ea1b2c1c703b3542464841c7831a07646a981c71a8a069c0d881ad036a464c69c8d350cb2354404e83651a92107c40b905f11ea) (ReplayFast.packedGroup 6 0x34f40648d37092a37fc0c78d39026a1eec64845ab833644043f7832f21e60f4c1bf8de687ff00c40c18091012601ec6a2886f1a7a032469b80cd019602fc00b80150f121e8c3d387451aa2066c1ff8d4b092e163c3f791610fe643cc45990c51102379c2e2837f0a3a152c1538da91a7d152e3528625089e3e041ed8d4887ff1ad447042ef868e350a0ddc7a306b246f20c1c86f1a7a060c1778d3f091601ec6a280c91a6e00c40dd8d49095e12a42588d511a9635540cd86a91e1d06ee4378d3d03060bbc69f848b019234dc05f81bb1aaa12cc2568d511a96066c3f790f30706379a0ddc1e90916032469b91770cb620c477d88770336152c6a883db0956352a0c1c86f1a7a032469b80cd01420a846a68d55094612942508d491aa216ac6a5865b0b1e060c648809f1a820ffc60141839a6e02846a684a11a9612946a8858f0946355409a8d390306028c6a081bb04e219fa0ddc1351a72028c6a08d3d014235342518d490cb627f40dd82631326266c69d42ef891601ec6a282ef1a860d1c1dc42ef891621bc69e80c91a6e1fbc8b0911d0fe643cc8629119110206fc6aa82ef0952352432d94330a97122c21342ef819234dc245886f1a7a1fbc87987f3110206fc6aa911d223202fc00a8d4b05de0a9c1bf8de70a950bbe6a58d5509161fcc440911d22321a947a382ef0b1e152e6a884af1a92196c8d942ef8916005c007844f089a0f6423584151a8d06fe24580bf002a12c425984ad1a9235446a5858f1bce0f6c64c407b819234dc06580bf002a0eac0cc81bf05420bbc879807b091612c425984ad0fe635246a88d4b1102163c6f383db070e1704227407b85de43cc0df82a1019234dc0cc83ab10de34f406680cb002a00c403d864f07c2352443f8d3f23f2152c35286b91aa2352c24d858f0dad21fe0cc80bf002e07a41c38efb2226054c24a88290b1a352c88d84690d4a0a2a2a5d1f90d6e1ae43a285a90a9501ee018809105de43cc0df82a1019234dc0cc83ab10de34f406680cb017e005c00a84d3134601ec6a5887f23f2415469f858d194101ee00b81bf1346210c6a482a1019234dc0cc886f1a7a032c06680310122134c3f9888122c2462c1d580bf002a0f6c03d91f91a7e07a487283a722e901ee01886a5089e16342a587450d6e01ea2a5c7a10a9617b24d1c1bf0542032469b819910de34f400b80cb019a00c404884d30fe6220417790f3075602fc00a8d511346352c2c78de7070e34fc8fc86b70d4a1d1422783db1a9215347c049a39a6e21fc470c5a508d121fe35286b900f701ec69f44d389a6354424d84971a92352c371cf811956268a269c031108635242478d4d09a612546a544d39e4e1344269936f127e1b8c3a2854b0bd5210e2a48f8085df06fc15080c91a6e066406680cb002e1fbc4708d5105de123c2468d491a9615241f0946285df005c06580cd037e032469b819910de34f415087ef0062122c4708d51108620b41d580151a9a47cc6a082ef0e1221fc6a484951a963c9c32791131a7e1ae48fc4f278e021c1435a8d278f421d12470c49b1a9221fe1f08e12854300c404980a10122129c6a641bf819234dc0cc83ab10de34f406580bf002a00c46aa82a1012602840488d4d094612942508d491aa2352c32d878b0b1e349c28f8d4f037e238443f945d234e170635291f91a7d06fe0508d4d094a35442508d4b0b1e01fc87988b3029e17040b785ef037e419469c4d279972411c47e42a19aaa032469b819910de34f491992530fde44744599119054214746938d490cb63e1a693c51d019234dc0cc80170a9214f46a88d4f0f16327c8198d4c8543032469b819910de34f49299161116a005c1508d511a4e196c21c8d489a4f1e2ca2e86a524210a8692980171a4e35246a1886f1a7a196c0648d370332447489d91191e4e51d4089812f05423242793c86f1a7a196c0648d3703323c9a929c0cb0192127c24e84991aa235246a5907128c548ce6aa80c9002e00c432792330ed61d943b6810f2422494c249849d1a9a40b46a452538d4a193c6aa8d37033245843f788b510361b7c3c58d51294e044c0cc8031012217ac2f781d5039234e2908c0c91a6e06641d5886f1a7a032c00a9210a467193c6aa80c91a6e06641d5886f1a7a033406580150e8a1894908d1f91a7e3bec900c0cb0192005c24f8493093a35446a68d4920e240b28fcc397054d21be222886ea327127409b8c912a2209643e186511aa521be06680cb002a092c4378d490cf319c433c874490df0334065801504963c446aa864f019234dc20d91930162324443791f90336354425584a51a963534102951090df127405f80150142027c6a68d410942129412c8d4b1aa2354c1ed858f084e547c4378d3f21d621ec6f38c99889e0dfc64c51f99e2202c46488d55093a193c3e15193819a032c00a824b1e22355401880912326324409b80b51a99464e018809101260334065801504963c446aa849d0c9e032469b91930f85471e6a991af84a634ea8c9c0310122066c0c78d511a720a248c7c7e92a2145f60188ff501da03d46a8851d0a4617ac6a7860329de34e28adcd4d051202d469c8c910236012a102cd490496093432782051a7654bc64850fb802e005403086770d6a0c4c9298f80a0c30e4469b503f816a47d2818cde71a953c7e07a90610545)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x184339866d1a7a0cd46a282e101220f24956954081df03bc03f804a81df005c24580bf010201ec69a87d321f22f5c07744d380f634d401884d280af005c02b843689a73c6405d8d4523960cd469e423b8e121c3c15d8d54837700940508e19098a352c2358dbc81e30e4469f405781060cbc03d8d35017e005c0078015011e022424584af0946092c6a88d4d1a7a067c05083351a8a350c0788871022610e402880571922046c69c40f1802e147421c408380f634d405f80170106122c25784a31aa235340cf80a1226a147421c8083095e354403d8d350916067c2518d4d014202fc89a87f3112a458445a90c50962355432780f11aa619ac11c8d3c81e31c2c26485b50db9020e03d8d35002e003c0188435086e147432781bb1a9a03c46488135207e02d469c80510322091408980831a7903c611d8d410376353400b843509f6147421b807b1a6a02fc01880f10a6e35440cf80f520be134c089811b226634e2269d0450c9e01ec69a8e2d1a7a19e433b80cf1aaa34dc24f8cae81e308ec6a09045002e10d427d906300f6154c1998ef701e108ee0dd8d4d002e10dc21a803109a602ec8fb886923aa1b520ddc017086e193c21a807b1a6a02843d18d510a6e353c4218c910ffa03c41998d41100e417c0dd90c50fb234f402280030475210e09a80fd023a34e23fec017086a1e8c6a8853700f603c482f83330fb21b8a3d1c0a1002e10d428e807b1a6a02fc0cf849122691b8e822804a837700c426982d1239647dc68981bb1a991b5e36b80468dbf348c36bc003046503c603d8d35017e147429b833301e1134e03d8d35017e005c26982d105a60b3c69e8d451a7e10d421b851d0c9e33dc2e0d0db2461134e03d8d35017e00c40489551012602dc6488d390236064487f42fda40634f20ddc48d1aaa352c33b90fb05f9060e05b8d3902364362065c4af095235442c78d4a8193203c89f81e9066a08ca03dc0bf002e032406580cd1a6e01ec0c181bb1aaa0b5417082db1a82351469f9045070e17042698d49108635443718d4b1bce125c87344d380f606ec6aa82df1a7a134c16d8d3f03d20b546a082350cae354c1708d451a86032469b8387208a09a4a388d3a89a701ec0dd8d5505be34f40648d3705c2351416d8d3f070e07a416a8d41208a060c04780bf002e20a489f911b21d644741458153092a1a9426945c180f606ec6aa82df1a7a0b6c69f81e905aa350482282e11a8a023c0648d37019a032c32783e11a9221fc8c28234837701ec0dd8d41059e0b4469f8d3d0b8220a436b864f22251b5e2e0882900f606ec6a082d11a7a0b3c69f81e92a1601ec04791388b83032469b807b037635041698d45059e34fc1c382d11a7a07a40c1808f017e005c88d90eb0516054c35286a909a716342348d4a8377134c6a481bb1a7a01ec0478017048a10da269c1bb1a7a032469b807b05ba351416b8d3f070e41140c1849d22c22114822947120a2471a0ddd045030601ec04780170376354424f84d3192216ac6a48915208a152a2d5d0450cb6152e73e955889a7060c88e911922c2431401884d31a92196c8bb91010016000c197842d21ea1474089810e89a7060c03d808f0843474c8d5864f06b300946ee41bb802e06ec249849d1a9a152c6a441bba08a060c88e807b011e005c0dd95151a91060e03d808f010e032469b80cd0196005c03e80810336063c0cc8d511a72351478b813505ba35546488d3d030649bc6a4418380621fac2a48d5320b610f203dc0c91a6e005c0c184d31a9201ec0cd8d510377152421a407b8062060c04883591a720a240dd8d55084235043878493012601ec6a2886f1a7a16ac45743598376355490083588a9715248164359819234dc0c785ab06b2352c0dd8d550062060c048809310de34f405f8017002a1fbc8b090f3116a152c77d86df1a7e1a9471a45ab89a635240c180171229152e0648d37031e060c2698d49002e1e2448a886f1a7a032469b8031030602440499161116a1fbc87984d31a920d646a581bb1aaa01ec6a280cd019602fc00b91011df60cbc69f83d306fe054c2c684690d4a1aec36c8745244e15346a986690879134e0dd8d550062060c048809310de34f40648d370cb6127426943598376355401881830122024c4378d3d019234dc24c83591a92196c269c4d31a72063c6ff44d381260ffe09a926f19210d660c18017086a0d643c481bb1aaa126401881830122024c0648d37019614748388d510336163c3f788b30b890d660dd8d55093200c40c18091012601ec6a280c91a6e032c05f83591a920ffc082907107a635441bf819b21ce379a1ffc3591a9206ec6aa8499087e00c40c18091012601ec6a2886f1a7a032469b80cd017e005c21e864f0b561ff46a84359837635544378d3d0cb617020ddc03103060244049807b1a8a21bc69e80c91a6e0334065801707fe1b5c35281bb1a961e8c1ac84d30e8a1adca828d3f065e04140f490bf105244fc88d887b223a0a2c0a5854a86b30ffc018807b1a8a0d641e847a38062032406580cd00f6351436b81bb1a96193c1f085c11a9106ee35a86b903761d1236bc3ff0062060c048809300f635144378d3d019a032c064801726b21c0c32783e10e1235242e08d4b11c2118c23584d1229e3534197848f098a464411c45c18062060c048809310de) (q (ReplayFast.packedGroup 6 0x411432780c91aa214a424d8f90819303bc6a2854b1a8203240189045085a02440a680fd1aaa020c69e807b028e4f6402b8d491a6a005c00787a70b8a125424788d11a9635341448c91235a34e434088f10e360cbc70883868b8b03f46aa80ef1a8a1e9c2a58d41019200c4822842d012201ec69a8197028e02fc00b800f230643ac2e2832f07a60dfc98b815301a6163427d84ca8b8b020c69e807b1a6a065c2a58d41208a05342d5c64f220103be2a58d41010634f403d8d35066a03ba2a5c0fd1aaa020c69e807b1a6a065c02b8d49017e00c416a82a1085a0244aa880b70176324469c8d4d0236123c99990ff1aa20cbc19a844fa29e3512216c0fd1aaa01ec69a819700ae352424584ad09661fcc6a58d5110ee113a0a6c0fd1aaa01ec69a819700ae35246a09045085a1fcc43b814d095a12cc6a58d51089f0f6c2948424829b350403d8d35010634f40a683351a8a0cbc0648147002e003c018844f070e03f43ce8d54889f015c6a4807b1a6a00c40a393d901fa35546a080c9029a0cbc0418d3d066a35142278d510a5202448228197085a1fcc45b918321d602fc00b854b0f1217142c6858f1a961ae4234454b80623ffc1e986b906fe40c2227c091002e003c00a87a71bd647441e99317255a369c1cd442d80f634d40418d3d029a0cd46a2832f1a82032407e8d55028e015c6a48017001e00c4245849b092a02446a88d4b0f4e37ac35c838787a64c5c8de414d9a8203240418d3d00ae352403d8d35006203bc6a2814d0916123c4688091037f0a2464888f11a7105366a080ef1a8a411407e8d5500f634d40cb80571a9202fc01891350a3a14a42918d511a9e12cc8a440ef8192411407e8d55010634f403d8d35032e015c6a4801500620e1c8c19161238603bc0a690eb10f648ac28e85291a7e0dfc6a881bf054e024435286b91a960f6c227858d09961e241db438780ae352403d8d350062122c24780911a9a02d414490d51921032682280fd1aaa020c69e807b028e4f6469a819700ae352405f80170062023c17082db1a8a34fc19a8387019203bc0a9849b092a123c2c68d511a96353423486f70bda455427d914481fb020c69e807b1a6a065c02b8d490cb61274216854b1a824114334833501fa35122a5c42d011e015c6a480831a7a196c03d8d35032e02fc01882cf05a634fc6a281e9207a0e1c19a8c290a3a148c8a186691aa2353c41480a121d635348968152885b015c6a480831a7a196c03d8d35017e00c42a5842d0126028415e80911a9a0cd425284a11a8a35446a586d123c510b602b8d49093a020c69e865b00f634d40cb91610fe6431443b86690ce635042d591771922002c001842d01d243d2339c07b1a6a020c69e8d4300ae352424e819722c2431432d82611c3634ea334c0571a92127403d8d35032e020c69e86618cb644022a5c0571a9212740418d3d0cb601ec69a8197065e440415ec0571a9201ec69a80bf0062024c05080911a9a12942508d511a52352a041c0571a9201ec69a80bf002a00c404182bd012602848228d4d1a820b448e5886923e6092c2508d551aa20cbc12c8d4b1aa6194469442bd828e020c15e807b1a6a065c02b8d490a9635546a1825d04b6354c64886510f85152e03d8d35032e051c04182bd0fde417c8b0922b00ae352405f801505be092c1978ff51aa212cc8be87890f4e0edc6a242bd80ae352403d8d35002a00c4245849d0936123c6aa8d511a9a0b7ca07824b01220c4c05a80d3192213fc27d8bdd0995020e041922e829b015c6a4807b1a6a065c05f91350a46353c2948d5121fe044c8c190eb1a3a053469c816f249903be02b8d4900f634d40cb80bf226a148c6a785291aa243fc089918321d63d041c3816f1a3a493469c4083828e015c6a4807b1a6a00c4343808305be0a84077848b091e02446a6828922b602ec05a8d390fa6350464890f90846046c197929681df01ec02b81470d0e020c16f82a10c9e01ec69a819700ae35246a1825b0f863242041d3d929e219ec39f80d280af01ec69a805701de020c69e86770cd635546a982bd1a6e065c85a8057010634f412280310126028404884a31a990af606780d10cf1020e2a58c9100ae193c041832f00f634d419a82bd1a8a01f40cb80e51a6e447c69f91e122250af600b800f00f634d404183351a8a015c32780ef01fa0cbc01886611a820f2498b91f71a9a02841e88efb1a7e447c06984fb218245840f288b51a760af421a466180ae19843368673096203bc327807b1a6a020c19a8d4501fa0cbc00b800f002a00c41e492ad0869198682280ef00ae193c03d8d3501060cd46a280fd1aaa44a46a988af00ae19a43308d5501060cbc00b800f002a00c43878d4d205a4ab41e440fd85a60b6407e8d408a97020c03d8d350ffa1f64018805701de01ec69a81351a7206443d1903f1a9a0284327854a8f47193c169824505b2350469e80fd9a7e411477d40ef81de3244041807b1a6a1e8c07e87fd9a8a0cd43ecc0b11a7903f60778c910916015c00b803101fa02443de82e10daa3554816928881fb02d407e8d4d092235423d1c0ef192204d469c80570c9e01ec69a800f02260474a3580511a9e09b412d8267016a55c46a08d3d1a7635344338d5481df122c02b8083065e01ec69a8017001e005401880ef0666046cab88d391aaa) (ReplayFast.packedGroup 6 0x35446a58d4d0b3e11a423086b50e8a1e8481a91a31a7217fc14c8d4f05be0b8408e8d3d1a8a04ec7a88c9080bf020c69b807b1a6a02fc01880c91aa203ac07a81291aaa12cc048805f1a9a0a2490c80b51a723504648811b2219017e07a80c91aa20a8407581371a7a015c6a4807b1a6a02fc02f8d390322136c7c888711922273ca35405f81ea04a46aa80c91aa20a8407581371a7a015c6a4807b1a6a04d496e8c911a82473402f887510ee43143ee86df01ca012a02fc0571a9204dc69e81291aaa03246a892dd1a8204d4648924b0c9e03ac07a82a1239a00c42598091010634dc00b82a3084a352c005859f00be1182094c0f50192354402b8d49026e34f432d82a101d601ec69a8f9103220ffc69c40f581d604dc69e80571a9201ec69a812901ea08146aa865b20d2351416982d91a8234fc6e991131a9a20c443b8cb923d2352c8178d4681eb023c07581371a7a03246a880571a9201ec69a80bf00fa02848228d4d1a82134c16a82cf01ea355469f88070cb604c2102c0eb026e34f403d8d35017e0af2094c0eb026e34f403d8d35017e04a41028d55057b0b846a2819d2381081609480831a6e03246a8859f1a96163407581371a7a015c6a4807b1a6a196c8348cbd1a8a1aa416c8d3e8253023c07580c91aa201ec69a80bf00fa02848228d4d1a82134c16a82cf01ea355469f880110f60af2075c1371a7a03246a880571a9201ec69a80310a3a148c6a780eb014241141508d4d1a82023c2ff84d305aa0b3c2f28d551a7e196c9188683057903ae02b8d4900f634d42918d4f0a3a04dc69e80c91aa2020c69b80bf025206440ce80eb1a72351409a86030a9632442168d551a96196c1ed82051ade35348f388ef1a8221cc3f4905f1dc6202c6a142058c06021c047904b02ba49fa094c07b1a6a04dc69e812901d20cbc2e28d4500ae352488e913b040a04dc69e80831a6e3bec88f8d3e840b195c02581d983b2354a094c5c51a8a015c6a4807b1a6a148c6a7851d026e34f40648d51017e00c410283871aaa12cc094854b0f4e3c5c87f85c11a721c74a3589cf0179171602b8d4900f634d409b8d3d066a447489d913f0b82195c6a991ef0dae0edc69d45c1826e440469e43b784d632421c3c1371a7a015c3308d48840b04dc69e911d227e08146aa82db217e34fa102c0571a92196c11c41378192354409b82d71a7e0b7c6aa82d11a82411403d8d3505ba35140ce87f311020af446e881522c248ac88e9105011e02fc01882051a720e1c43888f528d6096c6484387833a14742f285ed0bde1e240e480e9076d0af60418d3700ae35242c6859f234e352a102c13705ae34fc1688d41208a01ec69a82dd1a8a06743f9888105be355404780c91aa2020c69b80571a92081428e85231a9e180c216904b1a9616348d34205826a324409b82d11a82411403d8d3505ba35140ce80870192354405f803110e2044c72d8332826f03246a880831a6e0344067807b1a6a02fc00a80310542081409b8d551e2212cc1258091065e44d40ce8d450f4e55742658163079d04de15e81371922015c6a492032a21081615e80c91aa20a8402b8d4900f634d410280e7070e464c6aa438780f634d410280e701d20af425b80c91aa20a840418d3701a2033c02b8d49017e00540188f110966092c46e87ef01221f4c82f917d0f4e1da49ff83611a76095412d95310179081615e80c91aa20a840418d3701a2033c03d8d35017e00541028c91026a34e40c881371aaa3c44125832f21fd04de02b81371a91081602b8d4900f634d42918d4f0a3a0af40648d510542020c69b80bf002a0e1c0c8819d1a723514301842d1a96152c2e08089040a178c0b18e56840b03246a88603010634dc06880cf002a00c43d28745040a092c38381de840b355402b8d49057a03246a882a1002a198c6a99517226208146a045c18a3a015c6a4807b1a6a148c6a7854b231e35522a5c4b30f4e32ea216c4ab29990e1e87f87f321ea0cbc43b80050496193c47742bd81923544150807b1a6a00c46a68d6f094a34e4048819111ba1f4c8ad42a18062024c0508091094a3532064c0c91a7a01ec69a819f240635046a1904504b6093c648814d9a76008c8d540c9857a34e40648d4100ae35241508d550cb601ec69a8d43070e02740a642bd8192350402b8d490542355432d85c100f634d4018854b085a0af41978335079235122e0c0571a9201ec69a80bf059e0b4c69f8d45066a17047fa454b854235540648d41010634dc02b8d4900f634d405f837f02b6152c1698d45066a37849218ff48a9703246a080b700ae35241508d550cb601ec69a819f0a52020c69b8031085a02846a6943b1a9623ec0eb81132aa910b602b8d490542355432d807b1a6a0e1e0cf85291f210a860648d4100f634d40cf80571a9214a40418d37017e00c416a82a110e244d41c38113065e0cd469c8d45016e0f240ad81d6870f03246a082d5054201ec69a819f00ae352429480bf10e2046ca35814d84da3242064c07b1a6a067c02b8d490a5202fc82280c9192204d469c8f931aa631fc43840fd8d725222077c65b1f210326822807b1a6a067c02b8d490a523e4432b8d5300f634d40cf8d4300ae352429480831a6e033c05f8871226a044c199832f0f0a174a041c0571a9201ec69a8197010634f42a58d41029a))) (q (ReplayFast.packedGroup 6 0x1a421d9c08f00620e1c68341519a821c4482284b1095235546a583b303d607cc69d81511a7d0ece2548d4b095e35442588d55208a015c125838706b6527a1c3c19f034254da1adc48b156e46ac3ef801d07c6006a09bd2032242353c25780311a820d6c21e85491a6a0ccc371913b070e04dc048438781420b7416f8d451aaa06745a9435b87c6351c01283eb1a9612bc05080471c321c3c6aa82df070d010e2e09569065e350482280570062545c6a2835b1a860d2c1a683411a6a54f40218cc686b71704ab4832f208a015c1bf830f07662174915913b221e54f41ad8d348b83046ca9d453f89da354209bc53f0ab6015c0188d411a8603cc0899213066503ce1278d3b0fb621143e9914700ae17046a280f31a6a0d2c4728137032634e2079c7d3228e17046a2824f1a761f6c42290f90112067409b832f069a0d04079851d0a46547209bc093010e04dc125900519ba34fc144923f1a711706043824f1a7600c41a2824b200a078caaf8d3e8a7f424429ac02309b7024c02344d38ab6015c089833322a2350a241d04500ae00c489d913f00961b7c0898333085b0cbc084441f87c64114a9384c91aa61c3c8dc8d5487df12dc822864f11a6223c6a543ed9aa619946aa43d39a8e009411d8e1922290eb669a819d0d650e1e3ee88950fa621e424685e71a8e1f7c0128e1907b2243c2258709283e355219bd0391a8d070e30f864a81eb354c253871b054235048228d43075a34e41c38087016a324412e8d3d04d234ec01183371a9e049c0e1804b0e021f4c3ed86a5228e21148a983ed1a7e3514a4c82bb1a9603d46a84337816a324469d8087075a34e438d84a700ae00c43c2833707de35241e9864f0e021a8c30f841f08590fbe33285e723721a8c1f7864a883f04cc08581090a6a14fc8e443d383ca411402b8031046a43b43e991970226046cab18d35068e042c6a2851d03263e4219bc057083e354403d83371a69070e6a986651a92193c1c380b519220a846a08d43075a097469e8d39208a049c0258e2d24961f6c40d8081108a070a1c3cd431aa6319c6a982a11a82350c1d68d39208a1c6c018827304d2324469d802303ca0e1c6a781271b46465c19787d30fb6451c8768845046a0f4c1f6864f1a8a0aecaaf8d511a7e03d491c8d4a870f0eb469c90450e36129c26e85ff1aa2107c1c3842d921a34d21c3c4a7006204cc1c383ffa4c234fa0e1c2e9074e070a1f6c12723fe0e9c40843d385b634fc15691fe875b10b46a780b9208a1c6c25383d307fe34fc3e9914707da34f416f83ac885b02e438d84a724ad0ffe09a8c9101721c6c25380570062156c025804702260ccc00e802500461f5c0858d471a760d3c1a1864310ae203426e43ed80ae00c48769113217e193c19787d71a6a0cd46a282e10e021a948ec43d3806252521d6c0310cce50c412987011a7e34ec3529152870f015c018918902123544197841f032a450215bc3e323710a868918d528083027469c9549054241146a080a11a9a00c4020807f23ee352404988691aaa19448f9868700ae042c084876f0a9e1cfc33d89728543027469c80a11a9a00c415b429980ae00c428e851f021604b46a740eda08a35040508d4d0062010403f80ed23e63542076c0ed1a6a41146a080a11a9a00c4020807f23ee3524102887310ee417c3ee8299209903b604e8d390142353401882a080ff324404e8d39208a35040508d4d00fe024c02b8031011e0b5416882cf1aaa34f469f8653222620c443b80ed1a92452c65b83ed07b60f5c28e81131a96351c0858479216e0cca076cc91208a35041688d3d05aa355432982cf1a7e444c41688b310be0b4c6a2809d1a7203b4aa482bd80ae00c408581090a3a15241978d510f16378447e922d06fe163409840ed813a34e40508d4d006234d407682a1822644cc19940eda08a35041688d3d05a6351419a82d51aaa194c1678d3f222643b43e9882d20be01f4076829980020122102c031012602846a690451a8221a46aa91f701223524250914b07b6352a09bc6ff1c8e34ea094d147026e04a469f413789320eb40f982e5208a04dc129900506aa34d446e81971a6e04ee1669116826f21b4327866b23663522094c6a902520eb2098c16d1a6d04a68a991ae823b00c43ed88450122472c16f8d411aaa411482840f5832a32a2075c5f30391032605d88688107471469e407b806201ec16a91f280f734e46488d4100be046c03f8081091600c404880831a7a01ec6a280eb065e2f7406485ef0bfe476c0e48d4f0002206489d848281930cbc69c8c9100be038c040848b006217ac2f480c90a3a1dbc2c684f70cb234dca8381f51002201c875922b02a640dc1bf8d3f054e1adc6d883411a8503ae648805f02364a5a064c48b006217ac2f491a31a9612546a486770a6e03ac382407b9a7232440418d3d091600c402f80e30f4e03242f5923500f6468c6a584951a9219dc29b880501d7353c09f8f9d0f6229aa03dc0310f4e017c32c8d3700f60dfca8b83d2819334e4648811b01c6122c01885ff053238bc6a7813f057619dc33a8d49092a148c4b68d4b29421552041c8f11ea20cbc227407b8f4e020424585eb246a14742c6918111e9017e16f82e11a7a3d446a240578062005c03d8d3500ae35240418d37019e034402f848b093a126c24a848f1aaa) (q (ReplayFast.packedGroup 6 0x3534018910900123534020811d1a7a02c4648904524de355407a82db0cae34fc889883121da21dc3e98429000a348a120cf171a8904a669a8041023a34f40588c91208a04a46aa865b093a03bc860910111ba000c0748f3e825334d40048d4d0082047469e80b1192200c407a84a70cae492c8db91b11a96354403d8605292a34fc88990ed0fa634946a3847909ad002620d8041023a34f40588c910062479c0048d5502520ffa102c8dd223a46ac8e687d3227e000c02580e9046504a608e8d3d01623244020848f208a1eec32b8d530c9e479c6aa841b001204a46a282e1040a09041fc8d348483067c6a887190575081608e8d3d03d2123c0588c910082411402b803111ba44748e687d3227e14740258233022603a40a84129823a34f40f4848f01623244020904500ae00c409488dd223a47343e9913f0a3a012c1198113066a05460858d348253123c0588c910082047469e904500ae00c40ce8d35025208cc41890ed0fa6348c02580050226042c28e81788253067469a8041208a0cbc1ee411d80820b940588c9102520b7c6aa81511a9a0474a888d48823b543c094804105ae34fc82280b11922354c10282451a763f5c08e420580460aac8ce804682a304a416b8d3f05be3554020904501623244a878d530e1a544c69d84bb2a421a9435488411a9644ec8d08d251a8d04760f580410162324409482d71a7e0b7c6aa808f00ae352c354811d1a4a351c01e801b07c60fa46a486c50ca2091460f412f81da39d48d04129806204bc6a691091a9605440948d4882a304bc6a6803123e904a60978d4d006204a48f88d50825312540978d4d008241140588c9102a2354c07a8d55025246ac01191ae825302c4648805700620e1c0d0819f1a8a34d409481090fa6071e089804a82a312540209045016232440188091094e355432891b7026b04d46a1412f80820b940588c910062543c6a98091025e05446a491311aaa071c25984ad049635446a5832f070e54ec2948f1f0546000443b87dd2a4904be0588c911aa601048228057006208146a48677095e12a42198d551aa2352c1238241022204bc1ad42058c9e122c0588c9100821c4482280312262355425984ad1aa2352c8da911910ee22443ee9527120a012c2f78d390226077a0cdc2a905d504d66dc812f833e34d2020c0411a8103b623c84d88083010415040a1896e11b470c83d92a4a1b243e98879089501feab18d38809307940119525041220943ed404185fa010401886530cae35546a482d5235101060978d550d0e02c46488031026a012469e867f008247540488d3f00fe0b4c8898d45105a43b442f88b30fa6012c08982bd1a6a0ccc0ce83352ae24402024c135025e35540588c9100ae00c48e582051a9202846a684a11a960f6c8a588770fba091c1268d3b0046066c02480ed046f044c08440a18142066c5ec420589160b4402b803123ee12bc21784331a9a3544102801d0036092449c420581623244168803123ee353438580a12a4a1f6c3ee88cf112a1a4c48284c90ee634e42f785f11a9e16240968d35033e46aa09ac13505f9066e0588c910046122c02b803119ae011c6a587d3095621b46a8842b2ada54eca964135825e35540588c91006201048ea80911a7e01fc88990ed0fa604d46a4849d0f7504d60588c9106b2011a020c0b1192200c4047848b00821eec6a491f7095e12a46a68d511a961c2c46985b9033606840f48d371a8a34fc1c8873703ca34ea020c0b11922015c01880ed040a010443a8113218a200c084412f8162324401880c905aa353404880a1091612c425684b31a92352c6a891b510ea44648628cd7004634ec1268d3d194a444c0978d451a7e1bd439b8391071a325a097c0b1192200c4652883f1db6351207dd5571a6902d61f183eb1a8e27cc6a540b1aa5639a40588d551a761f64a848d530e1a04d469c865303ca08d489f90e08163542407d8d4d016a00c405884a301224114172805705be0b6c1708d3d1a7e35147348d3b04ee1074a38921f065e0cd469a812f021102c607d8d4d016a04d469c80311a920e140588d55094e024416f82db1a7a34fc889913f108248fcaac40b19a9203ec6a695091aa61c347348d3b046e482c058899a870b02d4a848d530062195c3288d3d1aaa0b7c8ab40fb8fb254246a98711026a34e402b8031076634d41c283b71a9210b442388952a4e24146a88549022203ec085442d826a449a1dbc48f0cae549c4489119227e20d21d9d0452a12354c09a8d3903220ecc6a4848f29210ece09a8d39032254246a98711208a0ecc6a783b722c2211493e43b7891a1244ab743b3826a34e40c895091aa61c4482291a5108635421c2c1351a72015c2fa85f72a6a354214cc1651a6d076624791108013352469e82991a7600246aa91e72262076214cc0a10916015c018918d1aaa12b42598d4b1aa20f6c14c8dff22c2237488e8657218a1f4c88c8d53084a54b419786d7076d0a6602b8031032a067c69c8d35026a0a6464882a310ea21dc86287dd00961b5c089842c80130b942598d510142122c04780310972324401180092356065469c41c785ca35542568d4b096635441ed81e30142122c02b8031046207ac0f98d3b1a7e0aac1d981c722c244748838711231644648a98425084e1aaca9685270a4a14a44658d35070a) (ReplayFast.packedGroup 6 0x12746a38d552342082c35c8d3e8013015c01881112a7e01046a080091a92015c018811102161c8c0898007012602240588c910462017c32d80f51aaa02f40ea82a1039e04ac02584830fa6552c2f587a70ed244746a2925b03320a6202fc0b1192200246a48057006204440858723000e024c3dd404180ae00c4088804105de3512020c0070012352402b80310222042c3918113065e024c0588c91008234f46d18d3b0142195c02f40a1800e024c05b8d390326440202fc2651aa5010602b8031088a0442004c0570062042caa28057006204440858723065e001c0498089016200241448d39028a0d2c020400980ae00c4088810b0e460cbc0038093011202c40048d41016e34e40a2825500830d1c1a783431a7a35149d181930b5500362b1856916f9002605884b700ae00c4085800705ca552405e4007808241140048d49001a001c02f84af026a354202fc0091a9202c46488041000e028469a819d1a8a0034018819f1aa23c5c6aa87eb1aa6017c6a6870f0f7a34fc82280fb0fb62114a908d4304d234ea050c0cb00be353400680091a92047469e80b11922015c0188111065e03ec3e990ed217e08cc11c8d3f0006193ca3181e10122352c6a382db0142355207dc0cb00be35340048d49016232440918d56819700246a480b11922010408e8d3d208a00c40658d450f7a34fc07d864f222643b43e981290a7a353c269804a825302c4648811d1a7a017c6a68031001235240658d450f7a34fc07d864f222643b43e981231a8e001c69a819f1aa2150429b80912ad6224a07dc0cb1a8a001c02f8d4d001235240588c91008203ec69a819f1aa2179c1e940fb80be353400680091a92047469e8041208a02c4648853d0a92353c6a885f11fae120c6a588910986107c3ef40cb800e00246a4819d034203ea003c00d008202c46489045102e00340048d49008241141f1911d025e34fc02f8d4d001235240208031000e10dc3de8091086a351416d897e800f44fc02f8d4d001a00246a48041023a34f482284b11aaa1c3c00384390c9e04a44578d44800f0104822800d023a34f40048d49230643ac047812f1a7e00c428e81311a8a05443c483d11dfe0cbc1bf8391046634dc00380cb02a5054628e8041208a00340048d490fe6218c45b805f1a9a12c46aa870f21fa0aa42578d51011e04bc69f8c9f0db6353c35285330a7652ca098c041208a00340048d490952352c3f988b7095e3544654883d00be35342588d550e1e1e2c93e8c9f0b86350c69c8d4f0bde04e4771412f80be353400680091a92010408e8d3d016232448228efb223a193c89d81231a8e0f8c70990b91aa9048e012952480bf00340048d490082047469e80b11922411401884a300be024416d8d3f0246447477d913b0c9e349419b412380be00246a484a300620244170812280bf00246a484a301623244020811d1a7a4114018812f02461ef469f81310c9e40e46a3802500be21f489d913f008a039485f405f8012352425181310c9e10dc1ea948700be352c6aa8031025e048c3de8d3f0d520034225846b105e05446a881950c1e34e20a8c5490c0a3a2a0a5c1911a7104c602f8d4b1aaa00246a484a3006204bc09187bd1a7e1aa408e8d3d03d2003402b9113105220c488d887b10c60a2c36c837f0e121364235844d0b1a052c098412f8082047469e90450162324400680091a92128c2104129801a010408e8d3d016232448228057006243048808003065e0cd487a82371a69048e6a284a3006206740d081931a6a354469c854910b61814091405f801235247eb864f023a00246a480411aaa017c6a2800d1a7a02c46489045107614748348d350a9235440d081291d4e354a094c05f1a8a00246a4883b001a0104822811d1a7a14748348d350a8a0fac25180b1192241740778e2d116646ea077c0570062044c08483431a85017e0048d49094602c46488041023a34f401887bd1a7e3f5c327812f2226351c87680250fa6348a006c0091a9200346a6812902a2355424c9114801b017c6a88041023a34f482280b1192203bc00683ad1a8a124c78b8d5482a300c40048d490252355424c8d4b2212122c020811d1a7a41140588c9101de00341d68d450f7a1b5441d412980be3544020811d1a7a41140588c9101de00341d6824080bf010408e8d3d208a02c464880ef001a0eb46a280310922127c24b8d4d1aaa352c1709108801b03bc69a848b001235240588c91006255c46aa800d1aa2124424b8d4d1a9644247eb805f0dda495c69c400daae235540778d35010200246a48041208a02c429b81291a9a01ec00687e6825302c4648808100123524020811d1a7a12346a583ef28c503be0048d4901623244020811d1a7a015c01880ef0212042c19785450a923544248849f092e35346aa8d4b07d6442416d8d3f217e43b43e98d231a4a00746a39159262a40e2077c081001235240588c910082047469e904500ae00c40898723022214f42a48d4f1aa2120c40c8d43025603ac69c400980ae00c40048081025203bc28e810b0e460442004c11d1a7a00246a680f5008202c464890450f75039619780570062044c072956081cf044c02b80310a3a039c0a842a1825a042a07ac65b01e903be07784950542352a077c0091a9a010408e8d3d208a3e4407780f58cae03d46aa42a18012)))) (q (q (ReplayFast.packedGroup 6 0x40e48df864f0a3a38b482f88f480af42440048d350162324408d80311a82001c04991970fb6211402b923f1a7d015e3ed884500623504021800b00963524802901d0cd635546a9870d24f900c6021800b0102002469a80070126021c0588c91006202ec05b8d131a9a34e46aa849100aa046c6a88d3d229e47146a24043801602040048d35000e024c0588c91065e010c69e818300160cbc0218d3d00ae12446a884b70096352404080091a6a001c04980b1192202f4aa390d90a6e0cca02bc0091a6a001c05881be8087001c0588c9100aa353414480bb008634e202ac04b1a9202c46488491092635446aa8677026d012e0048d35000e02c4247849d0936353414480419aaa01ec6a8400b80be34f40058007010e00c402081131a860d141278d8507923e1402a4041801234d403f814b00fe012c3ed88450fa621b48a380091a6a067c6a881971a6e002c02f8d3d01063504003828901420d441ab80b51a92010469d80571a7e07cc09d4057800e024c8a995210d4a1c2438791691aa901060038289001234d40588c9100ae01046a383d7286a10946a7851d2a22152c6aa40b5800e0a240048d35033e35440cb8d370162324409b8d7b0cf10286003807f00961f4c8a380091a6a065c69b800b00be34f40418d41010e00c488f8d3f2a1a424202fc0b1192200c402f8d3b03ca001c0498087001602843e990ed04660cbc05a914701063504aaf8d3f001234d488f8e47032e34da05ac05f1a76079405087d321da08cc003809301ca2372050c05f1a7602c464880230141017e06580eb0fa6017c418913f218a21dc0588c91000e002469a811b1a720a240918d470666024c88e8dcb01ce35443678d49239e549202fc007001234d40588c910196046c69c828901d61f4c077888d016e35040058d43012608d4119864f01ca03a4134805f1aa635248948711016a384c6aa40ef81623244001952481d7002c0048d350196001c04990ed11ba03940cb819f217e34dc6a88d3f07221e7c92a40cb8106350400580091a6a001c04380b1192200c403f8197033e064469b8d511a720a2402587d30fba43b444a80cb1a92479c6aa914f0f4e0cbc1e790bf01e1032e00380091a6a064469c8289033e35440cb8d37001602240588c9100ae35ec0658d4703761c4438783ed0475032e01e83e30036078c0f882350a8e193c0f0404b800e024c058804b192101fe03f80068107002469a8007016e34e40c8807f812602c464888dd1c0d002e0048d35000e024c0588c911a8a06740058d41016e34e408d8083297a002e0038093016232440048d351a8a067488e913f11ba1f4c0058d3d066a1b7a005c00b001234d46a2819d01623244003809311ba1f4c0308d4700fe00740118d3b03d6001c04380b11922015c125864f00364abc1f18d4b236e352203fc0091a6a35140ce8007012623743e980ca80c302c46488025000e024c0588c9100ae00c40918045051201fa005cd450016018469e40cb81623244050c4db000d018619780091a6a067400380930162324446e911d0fa6205488280a100c2048c6a340a1801234d40ce8007012602c4648805700620a2469c84231a3a34dcaa789a680c3002469a819d01623244003809300ae350c1a0834d029a01060f58e8e8017002469a8d45033a001c04980b1192247140048d351a8a06740038093011202c4648804106ca351c8cd800a808302c46488007001234d419982311a8a06740498057006214743b791c320d20d9c69b864f061e05b402085371b1901060588c91000e002469a8093001708146a44009800e024c0588c9100ae00c400580b71a72010407580092ac6350c1a38d4503262372004c0a11a7a01048768061065e42fc69f80070016032c004876f01d602dc69c8093016232446d18d3b04c2237492d818f20c103ae00395650015032e0508d3d008243b4030832f217e34fc003800b012602c464887371b4634ea050c44500c3001c00580b71a7202ec6a68009016232440308d490a7a15246a78d51032a44f2030c007001602dc69c80bb1a9a002428e80930162324402b848f0fda06541dc853e80831f4c003800b016e34e405d8d4d0012147404980b119224afc6a7853d0a7235246a8848f032a017a005c009001635242a48d510a7a353c0588c911a82010469e80070126120c40c889100c2353424885f10986132420f95270fbe1c3c15a8d5280c300240058d490a92354429e8d4f016232440038093017234e4093819501d5002e0208d3d0012147403087d310da43b405080f5046a002c21440a18012147403087d310da010469e80b1000e43b402b8d4d017a123c212800b04660cbc3eb8d4280c302c464880070126015c0188061038e0422030c0b1192235040208d3d00121474003809300ae0cbc3b780611aa2150c29a8047009634ec01280ef03e23a3c6a3406181623244003849b00be065469c82892a4a1b7c00281791061017e003809301624734648404180ae00c40208445021101066a08009000e021c0588c91006203fc0208d490a7a15142a685491a9e07d46a8824b00c2193c3358d551aa6127caad870d117e1b743c4878b07a23512020c113000e024c0588c911c0e00240898d410a3a001c04980b11922015c4368d4311ca04cc12780bd0546353c69d8d4b232e03cc327842b2482) (q (ReplayFast.packedGroup 6 0x438c24045e580e632020fec29503f9178622c8d208ba752a439f8f5c8ba30c4c907416b82d605a496b80d1002e023421b85588b9706bc0b445c581fe0dbc7b345c1895a11822dfc931131227ec06a8aa68b73027c7a445b785221b022d5c10501a516869a98e8c85d31bcc69041c9841e4a02051c0a305d252040e445618ac227e406b80d5154915864c3892f01b6251a2a6c0d3157d152e6ed8ce51c55151e2a38ec10e1a3bb22a3c7110e163b122a2c4f724fe07742ec85a48927187c350929e85bf124c5d8424ba00a092c16f942a8a871a7c3be45418e7a1d0c9c9453f8e9e1d24589453b8076146229ac88b18dd14ce07b94a2869b063c1a645278ea6297225ec015097912ee39f84ba818f06640634495892a39ea247c48f1d7d0dee1bd8c4282871dac0a1452586ea34aa284c6252949141600f948a8a0315dca4e44eb85a6395a26dc76b289d046608c939689471dcc25141ab835642f2057c0af2989134e2b08724899312ac9e044c589ee4f7a261c31324cd0bce1f582f2897b003c99144bb89fa4db225cd3550b7d129e007912a89471d243ab44658ede1742215c56915e1109e1888a9887b71a9423242a587c655e20eccbf1181216d45ff419b815637a203ec0ab22d5001e14f8239054a023c7b58436800b001c0028d94800f07948bb90ed0fa620c443b913f0cb61274014809b2a4a4304685807d1f8a0ae41388f74800b07948bb883110ee196c0ec8fa1227e2104414881f03fe08c41ed8fb308fa03b4318819b015a50940038005055208220cdcf7504ea029c387819b00650f6e1ed942481db00ec1f2847d0829001e32d8e1b21da1f4c4188877227e12740ec8fa1284a00141ed95251f66342c00382711b2a3f1404d8dff28aa3e8446f807d1f7602ec2158709084e0f6c7d984a101d910aea2a8fa10db21a948d091b31f6501f603e88df11221c2c43084c50992109c21586a508d611bc2db83d51f664dbc7e1449f8b3e415224cc73b24910a6639c87410531108630a868b0abe108224bc4bd0c79124e4b081bd13c112361fe85692961122e2b792072159120e2fc938d0b2111ce0748e6c88db0ebc96c444fa2ce3c8a226cad30b451086210907882eb45cc0ba93a4814b138c3a685690ef24ca448088ff1212226445088bd29f241e429684eb0bf200bc0c8811501ba02943fc883288971a842804249849207f2222c30111e510f60e88184886b090c1238700885f14143bb442d89ca28242c944298c3a3d72212c1ad02d1108e2b38a0088434ba431b441f883e321c3698c8a883f1b2c3668c82883b322464786c919190ae615c809921e10a96152829f0c4a023c21b43ff8b4211640b44193832a064c48943f988b21b0c360873f0f36168a1f9d3df08ba02441f7c5d926390fb63778d2087bb057c9b043d98d9623ac6cf43d78d861af416d870487a723a438943b993324e745f243b78c3a4c6a1d9c0b703bd0eb61ce8a02871b1b34874891b0cbd0e1e14e81fc85bb0b741254385860a23ca1b5c5d709ee3d121b2c6130e5a33e435f435b80aa19f21acc3fb0d850d5e29c93b886a32ae45f5434d82424faa1a5c53928e90d0690289a4866f0e9c512415189560542199ce011b8632cc6eb8f511bc90cc6043930485fb11cc31a8bda85df24a417780d701b62502177c98101aa2a7a175c6cb25050b5e1d78b6c81c3142407042d18072062215ec5cd0c22128c2ab42b5852e53644ac92f285573b9c114864a854308a453e4299838a10e2145cbb703b63b2a144d2150e8900d63b5824721563fa407f8ab30e861d042a9855524aa12bc0da843101224bec169804f006a09d2132c6c3059612b44094241911631f211dc5cb263908e600c829f054a0b6c8cf42378a922b9a119c3750659082e14b82ca840b12fc38941f587e6119a0f0c21d1539075627784f327f5071ea4b8e75207638820dfc6e1284d06ee3738ea283070ff431b417f860e0dac19441438c4e10c433d4035806a050a0bcc72f0a19054e10d840082a30f94234414d844e3e120a5c7af17fd04ee2f08f06826f04dc06b80d9137d04de4fb80d5154504d67278df5022e3422099cb57073a2b7a098c5af18ad04be62285b518b904ae62f885118d904a60d7816c824b0c3c619411fa812047c6dd81251985047e08f81191959049e39d874306c1048e9dc85890ec60d8208ec6250c3e1a8a088ce45189103ee27887491f3a14642ad83f7264103d63d686e481e713bca5440f1861a3e2a077c30f010503ae274817e81cf008c19840e588be1af2065c3f7087e504205ac55f1dad02c639e873b0a320cac1fb940c81073ca40418eae8143185c1004083a77e4d3a040c1b50bd501fe14b86c280f7006c316829d00bd01869708f8480bf116436140579496006a02ac7410e720d7a025c21f155d010e23d8fb900264232020cc1b1936308c616403180764aba005c6fd0e0a12b4361400980de4e1a003c47d198900060048007012602c4648800b0096352402180010512551c248849300aa35446aa8d3d0a6e0eb42274001801602c40188007017a01046a58d39009635240048d351922015c69e80010fa643e4876883b1fae1474327955311e901060048d350162126424b8040800334e402b8d3d001234d40588c91023600c400380bd0086002c0258d490126011403080011a8e) (ReplayFast.packedGroup 6 0x11641c883590d823c5c268806509091a4e14b932b00fd1a460af8cd908be4cd2341c40f0a3119d65678eae8ce71d0c757466b86ea4162333c66707225162334c4b32479199e22c805f0d82189415d41ed9e8a49b439f866680c30184278815f03da51641ee45f38be63e72333c45900be51f42d34665866a510c00d46619f0a0c240af926d05a23d2c9b0407b882a51640b1807a8cb30fec3a246578dde509a294c14d0a51194e1fe8b5a8bdb019c0b8441f883e17b2294d26b1e520a4c19a42b3a7a6062a02cc39102d100a601482b303ce01644c19174805714a40154651802a0a4c9e9461b84520b32305d2c30e25181627183848a0b1414195453f8a7e0caa217c68d085d180e10d8f848bff1ed42c445f981d238a2217c74b0d9210ba227c563089d17de03982cc8be7180c71f45dba85239422e2c30914991686347874f085d166e36487128af71854344863683db057c2b88f4b03da3aba2b8c743066a0a741cd4555852e3d2c1cc8741061e06d43e48eb28a9b176c8f5453f8e86145a291c253299d14761cf8a3885b71af436182db28fd14163a18518889715ec3b0844a89ff035ca7c44eda4be4ab2275c3130b8907ae31181eb0c8d063e94682c68137063c5a140998132364c0538d828133026404d8f72895b12a4a50883a893b166c255938a892b1d3429f448f947a3ada226c745066b13fc19a43d5814e1c3c42c433589fa006a16ec73f0a9905e644c817885871d2c3648c9d055e440c217890728e21f2c0538712855f1d2c2b842a380fe12b4759423785ca540a0f6c45f262d063e1d0839d138105ee3ed884523fd05de3d78588808f18b414a86be8003011c2828021000105c614b82c8829f1cfc22692da8293058c08ac4ff01a500ae2478dab005503860d6838f2a010376042808d09b9031e6258c74818716cc2d78bfc815736d4735933c81531684827409786aa0b72049c4f70aa501d602086a31f89016e41d8684805f04dc49680db1289009e1e593171fe500966fa8025212a01d44fa8e93063642941968327061a00bc7b989430e6e09346c98f571e56009c0bb81e900b60f54260405b81861f043e2880f0ff63d0406e8f97022606c4084402f865a086c8528327061a01d402d8f9703620424089873d0e860cb46fa8025212a27d474980c3063600bca3c8d931eae009c0bb8099055e052202dc327061a0cb48528df5004a425403a89f51d26030c18d81991a5600bc6c9802702ee02640638f5700ba022c16d81091f82044c06e87f50ff2488446e8df30fc6053c24e8fb100b616346b88fa880eb01d4196821b005d01d6196821b1bea024c727909500ea3dcc39b824d1eae3cac04b80a905863e5a054c1a705a613ac1e483070ed20d8a04bc263026901d66fa8d93004e024c7278025212a0c6c03a81ed204e01748418f2b01163e5c19a80a91d2605dc04b80c11ae63f6a054c02510720c9a03acd931bea024c012909506363d5c03a81771d2650e40678326812f044c8a6813480eb0abc04c8df5004e393c06080590fc61fe406e811329a204d2017c025007200bc03a40939bea393c7648025212a0c6c19680931b2600e4017821b00e9024e08a80c1004e05ec04b80dd0ff21f8c9028058805f00940558ec91bea02a468481210042024c84a831b005e393c4fa8e93018605c40c790d0805f02ac7648df5015234240908021012602140c88df501820c6c19388391d2605c48684025864e0c3419690a502de37d418d8221004a1fd411b80e123fa09441358e4f01820a8c7cf802f01ba044ca6842a39f7e3cac727873d0e861fdc9588fbb1f52155492885230cae2fd211bc0250fa60cb410d8327061a1d0c85290951bea3b240f78d0904a217e47958033098208e40c28f57046e393c08a82c31f2e4ec41e584550f3e168a11bc46b035644942c684550a3a3ec411b84951f5107be010809d02420112012c327061a0cb40f790a502de42546fa831b05463b242f98d090042027409080450faa433c06e80c10186393c74993b30356449427681450a3a3ef4573912f28823ea47cf849b004917ce876832d0442086c193830d212a094413585f91e563efc01984c104723d5c0f495231f524ac41f58480854743b4196822104360c9c18690a5212a37d407091fd04a209ac2fc8e4f1e563efc01980c1098208e41ea8f5703d21ee4a91802f0bed03860b78df50636342401080e11c9e04d406080dd0ff6182a070cdf500420c9c186832d03de42940b7831b0be64ecc8928181022604b428e8d931f763bcc3e987d510da433c0708f9f288200f495882a31f6117ce193830d214a37d42ff81130be517fe84a8df51d26030c0108327061a0cb40f7816f063603743fa85ff012a027c6c98f730072093439b801b1e563d5c1ea8cd48bff37d418d802102de3a4c0618e3d01b90a8e1518fa88bf30c9c1868d93212a37d418d816f214a0cb419387430e7a17e472791fd031517e61318f730bf2044c08a94d11d9117e60608099004e03743fa87f921f21f8c02c82af1eae409ca3c8f2b0c363e5a2fbcfa925623e7a2f9c1210212069476445658176137220fc51d24d230442b28978800b3f1c7808fbb1f560014796441d883e1072012cebf004a479224ac49523ae0a8a2f8c74309e613d4260832a8bdb49a45fd45eb8e7a1d0433e45e7890a))) (q (ReplayFast.packedGroup 6 0xb4ca6981f90297052c5a1402580121ebc29186cf0792021c04782d905a613741748799004a1d0c27a84f327ae0cac168801b042a0dca012d09902261b3c28c919b004a419c185830d033e00ec01e8edf0659067e02b92af268e3b4c0b640259ab20b1c164806d082a005c7bd8d910646009472a8fc91ef237ec7d78491014e067c0608ad685d3002436783c9011e021c3d792b903be4f5c9d9818b0a2e146401d80ed0ab6162476987670ab24ec415284371abe0ba420a81ff21be07e459d8b430eb62cfa291c6cf0eba17c4a7b851907924654043808f0da24264833823323361d0429146d18a32145c2c492b903be4ecc0c5855900760a94958905c83ab1cfc0ea447788ee2d0a367c1ad26711b1606b92a88d6f0314359459d83fe19aa004c7ad00122d6a05dcd9f19e60fdc0ff80ba81b7195c5b340d781b6035c49e40098f5600222cbc15f173d1646315938e87f30ff44b44119a7720d82004c00913a21acc1d28a6d0232054c5744119823200244e883a514da0c245b18b690f5e3d3c5b585970e9e16744e883a514da1acc1fc8b6a89070c241ba906a80131ebc2c8811926aa165c5b18b6916d606647a78b6116be13940048a6d14b24822004c11926aa1d9c362830926aa2d7c27284830e961d3c5b28ae9088e0efc563829d00122952241c30906f24d545af84e50eea393448092f5115a22ec4618f9500d23e141fb81ff090649c42d686b716c91b161018309029a215ca088dc70bc91ade37783ed2972380c22987bc8b232d745b581190b222d8c2cb87af250e1d3497183090d660fe45b4859d8d1e1dd4480894d16cd0fe618482971e963a7c1fc8949201e1e643ce8745284e0cac3098041283116465ae87af0b2204645b192870b3a2daa35ac79d1d651676271874d0b3a0c2435b820300e61b1460792f50d691b16347877512024bd44a68c0c8b3b2da4347877514da2d842ce92088d6f2da4184831b0e9a05bc34787751202230c19581ff24e2214c3098b6116ca029437785af1d062d7a2c8c59116c51ad6833901112ed1ace4e883a7143504663d68118816b02d45ac46ab8742274205ac0b516b904663d581188d5319b42ac45f583fe33ca263c4c70b4d046608c8b6a8b8701cc86f8e7f282250ec0c4411982322da22cec07325e9159614082e51ab104663d78b630d1e04642ce8b1b1e9e15942eb81f907422d6c5b08b5d13a2138c3a6807325ea1dd22b2cb5b02322c6c5b1859d0f5e1a3c0fc83a116c227443bd807312024bd44618f9509c21cc41fb85a30c7239fc22881ff0aca0b320c1c72d0e9e060c58043838d1e0e0a2cecb5b0b2f2d8c3d7859196b22dac7a7819916c2163e1fe848d0e5a1cbc67f86368af74bf494e4521a7522d0a287c3a113dd11de1ce8a90888301cca088189087e165a08cc7ad0f5604621d6c39f075910861d18a6282972cec3478b4082332d6c5af8b63033204640a58b1a871301cc16543518f9652dc38a419996d21a3c5b540bb9cfe50442fb80bb2595052e27283a103f22dac4e880730f5e29545b041198f5a1eac5ac8b5b16d22d7c08c8b6309ca2d9c5b5868f20361ebc7a741198f562d645ad814b02322d8c0cc8b5f028e2c640fc852507da1ebc535843f15b506661a8811996b22d6c0a586a3008206ac0a384110f122d8c1fe8e5f03320ff46028c21023239920ccc1ab07fa051c0cc859d01a23fbc0b693d328ee1ebc76e8feb0bea2d8208cc8c9113e230445484e51c1a458c2c9850f088214840cf8119101222dc2e18c9f0bde13547f5419996ca15ec46088c916d62d7c454889f084213942c9916316ba156c2d68d0282971eac0a581990dde0fb439f873b271640ec24e808f011a4b9c3d4824707910d460fd868716762ccc5a1835107074bf496443518f5e4ea20fdd4ad20760fb20cccb5916b62d8c5b588db16c9052e3d58b59033240ec0a586250dde4b9ca568687048e52e43d7835117fe30045f18c0703f62c121a8cb5b0c4a1bbc97394ad04b21d94291843f204e1ebc5b183fd06a2422c23b435189ca221c441889b1152458c2c8855b29924a1a0fdc74f0919052e0cc903b008207ec6008be3180e300c3a5848d029507ee5ad858f0d46010420884e503f62d046168c2118320d443a586151d423d841c490cc83f7163c351804108222d8c1fe8ea11ec20e0c1fe8b43167a07ec210857b166a23243b38aad0a9d163e35d8b5b008213942c78c2d184230641a884210c2a1d2c5fc90cd06024bb22c7c6a3008210445b183fd0f5e13547f5851d897e2d820ccc7ab03310dce58d81f9873e286a0ccc19903f107ee1fe8b43167a1d2c24684211672173c59a41f987da1b045ac8b5f0d4601042088b6316b60ff43cd81fa83331eac0fc819906e60f56598839f14650dce0fc819906e62cdc1cf8a3686e70fb420880410d460d641b9838196660e7c51a437387fa07ec8138f3d0f5e1e5c3cd84d528fe0b6c7f88feb011e0b3c31584371f063f8c387947286b3147459d419996b20fb435180410822066459b8c0117c60dcc7e883811d4106661f686a3008210445b18b5b05521e241fe8fd11d423f940fd81990f5e1e6c26a8ff11fd611bc6d082bf1f060e041ea41fb9fde3f942c78ea083f30b641ac829f03f607e474043598f3a1af43a08ee9163101ee201840b00f50196a2c81631e8a) (q (ReplayFast.packedGroup 6 0x2c62f8851680bb137c02e8b18804b009403981b880bb0174574874f09a62d8c058839f023a156c29f851b004a06e40ff83f700e6265451f411d96d20ebc182831b0d1e35fc4898e77120223fc2d688c310aa404c08e8b5f09e247ac7698519028e0f941fb838b0c7a125c0f38287242a20dc00e8820823b42742de8b61101a2d72058c05d15d2134c5b1874f00122d040a5833f0ab635fc08e8901166e230c27880b10a320fdc7328637167a184c39980c909e214641fb8d7f11fe213448088850e9e405c4898421067a1b1c2d68b3104623b4c342843f107611d44068b38867f14fc28d81ff0a99047600480c91afe23fc8098913213a16f459c880d1669017602e8b1881cf4a1c21e82b080bb137c5b5811d00ba0cfc236855b1c863d3c21680e688db0e7c2698d7f12022154283850f16062fac51a8305075e11b473b901712262f9c26c8be88a1f2ba45b483af202e1b1c3a4857b08da39dc5ac8b650bc22d9a283cd7f1202215460c8b0714720c141d7846d1cee405c4898c15182e136636385ad2976011c52782810cca0e2c036930089a700245b6433f80122cec599833f0ab615b42af93a912a22cd4216c1d10b8e16c40c594cb0c210cfe572874f168a2d046bf857b12022cc47ca83f7067d108673b901725b22cfc36385e116790cfe5a280c906e639dc0398d77167d017626f811d00b9060e363814280bb060c02e414183a206140d5814083070dcc29280e796b6254c2b68b6a80bb0dcc00480c90796017410d8f0b16c62d6c5b5877b067e24044618f95065618cc2838301061a23cc03080730305017600480c907960174073838280bb01741c1cd2b06e50cfe3bd890111320b5e6748b5e80bb1a8c1ba826f04ba09a42c5805d001203241b98b630bee2dac3bd890111fe22ac42682d70e9e1dac195874306021d04186833f00c2038c0368a7d0862156480c91370b5a2fbc2168c0885af2c0c58583831601017602e84de84db1bc4379809080bb0b5c1ba800901920f2c02e826d20ce0c341198375001207440c281ab02da04f4a02825104d617ac0208f9a85af002406483cb0562161c7cc80e71fbe04760cc8b6281930474574405d819200241ba805d04db4a1c2c083cb15d204747cc405da0ce0c3411982210a4a0dd40e8906f261e06140d583df027a022c046803300ba115c789919e819303241b940e78d4609bc12e827304d2193c7be8f351a2a3c240f2809f01cd047616b8b1a819300243db82b10b0e34ac08e850f05ee0bc412a826d0b92437c00482b115d2161c26984210c2251dc06484d90942062c15f86c08b930734763810f0b92010431286f1269a34822e4c5c91cdd143e00482b10b0e2ba408e821b0bee534c166829100ce0ce413c900509a6143c210861109b212843788d2088430f2c2d694750841143e763850f0951134e15884d289531bc46f784a91a41047600487b7043634ac13785f7023a143e39e832a89a725ac4bb84d312e1047608e86a30436161c137825d29a60b34148806700b61bc467d8ec709b218440d7818489a725e41c189688843108416b8e591a2a046c76a442196662cd42698b3680b7016c69043ad8a1e2d0a113ca8b074628ea06dc3ad084100263d687ab001227449868227212e2d8c0cc8b6b0012274411380db12a61ebc0ed8b61037a15bc7778ecb04d23e122a6c3f71329148e2778ae081b700241138b630f5606645b589d10ab61dec48088c3074a1acc5368f8503fe248467980db16c9089e00484de842b146428284f509e6089c10a801a89cf0bc417b809089bf1aac58d42898e861d04524899d05110ace3b286ef0f5100ae7d78d991f923efc72a802b1f49075e044808d03ad06e67ce851709ea01861598188804b3e7428b851b09ea13cc20a852300760aca004c7ab0012009403084e703721ebc06286d521322d8c5b5819916ba23e45b08b5f0e9a16bc3ba84df120206dc455891880c30094273800903721ebc062909916c22d8c5b5819916ba23e45ac937d148a48245af806114d9139e004802503721ebc84c8b6111f22d8c5b5819916ba1d343ba89011156139c0398f7f03124ebc5af44e796b2139c9be8a4516bd139e0af925d19b215342aa92768373002401281b916c62dac4a9819914360e8c53687af16c215bc27346d588b23362273c77b1202230c18480b1065607fc429863d0c260fdc3a2851b09de16220dcc02502de0aa45b18b6916d6254c0cc87af16c215bc3bd8901118606e45ac807301762d9c105817104c2139a0dcc56f0ef6242445e89070f964df410285fd0e2e517c0dc81c1838242ea273c2a90d4a082c0b88657052e098c12680410d463d6c6878f311b32007c04a84e68da3156c7af841e8cef51b420a40258f56009458c4523a6f21052210c4211431009601287af001217c428b8373043614941958d010b1206bc2eb83de89230a9492843c98a323e34a2080ed03160ba6a6181de804b009458c42d9a2f209d215bc27b04ee00dc78a4025a9ee00920cfd3b928d1009600485f100121ebc01282b70a32419c185830d05b208cc110944100ae067c769808500f241ba16cc0090f5e009429282b78be2145c28c85890ece380c0fc8559054a0adc70983e10cee4ac401d803d006e4de40c58279096202dc37d8e1483f34ecca3440258d9e53dc1e4802505b2) (ReplayFast.packedGroup 6 0x510474783e7061e0b6a26dc91d0d1a089a112c6870c3a091c26d90850dd9084e112821300351bb63438aaf263e089400d46e9a00e502a190c77912022264424873506411b8e30e86870c8d10ae30e840f08551b7e2078fb48dbb1b9463c46db8d0e09e413f8345270e4a3236cc61f210917a60da85e88dab02bc36a46d794460e9c4ec46d59bd202b49e1400d801a2e442af8b808ce3001c33886ab86d23af2338c7730ce2001a33ac76f280519c637292e28c7b144c3a24633a6de014a305c6870c9a191c2078ee68bf7342c6fb81211d9517ce20286448bc31a1c2e4c64d080a3c6a2e2c599091103ce2bb80f28b431884054459989a213340484595811202340ee455194f60e74593454d94520e7c593454985f2461a003c00716c514c61d38a28800f001c3458b648a1f13bc2ac40c7818e316a1f7c4f707dd0d6e1ad8362892f02149cd447b8076062a231c4f10e8910ae80392fa82730fdc83c412d827204b41b143e185260b1a1a0c341074e0e8450b43bd87760ef404843538e860d4c2ac435b860e0d1c193417f8a2e401c205851a829f1cfc28b4119861e04641cb404f8e7e19c42ac40078a9a05fc0038a6d009e1eb424b40078a9a05fc027800712a615bc3da8b60800f15343d6831b08562db42a6817f009e1a1c3b6824713761dcc5b083e1141a17ac33f873f0a92001c2c5853d06ce0eac3e885b316be3b4c1ad8ad305ea11e47b740078eda091c0bf854d009e1a1c1f085eb0cfe15242198a0d0c521cfc5b089bb0aa624cc082915f157e1cac25b846316be053c00384d1068e3212231c7490b6641ea003c72b0e7e053c2d1847b09a2014c88482e303c2001a1f0cb610a9a05fc02790a111fe404c3a48687048e136c3b986c70f1e42cc83e83ab0b5a2d7c27b83e10b16143c23143e189ee1a1c12384db0eda154c1f09159068614c22a4c5ad0a9250821f0c4f707c24c1a231c4ef0dd61a1c12384db0eda26ec76983e108c64a944ce8ac28a7f00f49ad45318dda1bac123868706ba041c048915f009a53ea287d1590d0e091c928876d13763b4c4ce8ad2809f091c3b6868701fe0dbc4ff94571fd24c2c2f5804f0dd21bb49f04497848e1db4343849682ff15343d687b502fd10ae3da854c86b7168c2d2805314bd05fe123876d0d0e10ac0bf835b0a1e125e1838369092d143e9348687150e143c544435ba9ee2a4a0bfc42b048e0dbc0bf8a93150e2a24343835a8857091c343842b24d22db45b08b5d0a1f428447f88a120261d242fd85270b6a0eac36385eb0a1e19fa295c43f1da5143e20d94bf01c614c2215c31b0ee610ac343824706de23e45b68b5d16b6143c0ea8b5f25c603bc58c44d989e21362216c9dd074e289a215c54d0f5a10ac216836914d910ae295842b0a7e4284480889916c2254c7198b5c885b14ac123876d0d0e10b41838497892e0d7c1b19255036245c4642442d8d0e10b229fc96719ce2e72295c54d0f5a0dbc123868716c22d7429f8b6c885b2a24549853f150d05fe1b782470eda141c343817e806b0dbc01a417f860e05fc55f842c8a1f13a43b6850f0b7a1d04295454d96c61a3c5b4453f89c616d42b1876d0a561d0402a83630756038c2ae452b8e921db49ee867d08361b1c29588a51d0914a6595839d14fd14862e39306887b10f44dc839d1399143e2de84e906be0d8c1d580e30f21141e18993fc89f3057408a43c98df61be4048435b8eda17ec1e486c707560d6a26cd2e123f511b62368b24892f41641108153061e1a1c3b6824706c6129c6288abf038a4f72236c39d14f110f61d083a514d110b69ee81c527f51086261938282ff08840bf43c98b6a158c859439589820e2e27c8ae0867f23fc809890111aa0bac9c89008867b27ac1d28a8a851301b420a4215a9e61c4a0ccc3fd114d039e07392e301ce2ba43a781b909a62d8c0cc8b690d66459448088d505120eac74f8281052e0bac5b340e796c6066410a80e716c6134c574874f001206e48b2833d120222ac5b48b5f14da0e8c50d828907560ec41c5833f16cd0e2e1d19165120e1f2c3658a150c16168219fc2970d260e641ca843f0f6e051c3a185950b32502c2d68b5d276615cca25421581ce2d8c2698ae9037208540cc833d82be1d3c8b2890111aa2da453683a314360a241d58675073210fc14082971c4a2d9a144d16511fe404c1e690e920121b1c5b2942716cd08560cc9165120222ac5af8b5b14da13941d1943d14360fdc1fe844116b1039e5b181b900120c24144815f042a039a144cb63033206e41848b6309a62ba43a791651202230c5b48b5f01d62d747c281ff24e240945b286130ed61d1427c84fb09810a1e2f8851881cf17140f384b91fe6039c0da8661099d0856278925d061217cc25c808283cf057c18485c50a5206d47f941b982962daa049c5c70125052e01284de80bb07642d985bd17e5009602e8b1b00120324574814b09a60dcc58c8b610bf6009410a8b5d0ab615dc28990af1dd216b42d9873d061a2d7c573931d05120f220a5cae90012032426981b900ba0dcc58c8f4f16c242bc2fd85ad0b662d745af905309ee2b9c292814a80bb1ed402e41b980ba002406484d30f6a148459c87d10bf616b42d98b35166e13dc8298ae702960dcc2928b188297162c9d985570aa210c47eb411d84ae0b1a02ec05d16d5))))) (q (q (q (ReplayFast.packedGroup 6 0xf72214c15b09810f760c183dd067f1d4c0508791067e10b21eec22308510cfe3da88e706b64b343ba833f0f5e040a0c1c35b0ea602840c187a3099e1e9c9668775120222ac27f830916ea2e0c7c2822120ea0f740a3935f174113fe34c84fe8f4f02849668bbb170e2e5c3ba86990c3a24049c4889902711e8e1ad80a10f461e5c966857b0f4b287c1d389d486b70c243b6824706d20d6c92d418386121d4c3d085f10656088c1109075212a14640ad8269049e105456282a503063a6c33f47a3a68610b23d0c7530d651e5e4e983a714391e4651583a713c11e3e3b9855b01620ac23c4c77300491d4e30187528f0b03ac5d2477d80d6272a340c3f50e761a023aec949175510c63b58741086248523abc2cd05960bc4153475382a6012c375406f80de00fa20cc41910ad1a165fe855f17dd10c621886848beb1dcc2ad8517056108ce2fa823282a341b40a885588e6f088419643af8612215c1108f84842b1d3c3ba89070f96240446a8aef0c2e39dc3658bb327960ebc10a43c187860f04048444187ee1102171c28f05c51cd65c994f91705149e0628358845b1b2c29342198a0a146411682188e6706247718e148e5f06b43e4429ba48a3a7c0ab829b012105860b0872f0b4e1d0c9df472f82c216a20c7c18f04f11cb69df8ff28a571d2c295412f825e16cc626472598d6036a298c53113bd1c8e0b188a282930c5c0a4471d8612431a38dc39f16451c465e78a308e1f0cb4110930e8dff036c26793ac8dbf08cc19586db8e860c343df46d5965e28c2368cae3073e2842358c0c501b5040e4f383a71461028605081030db51a3694f85438e823e2a081c7b50d1a02840818543000e1dcc34380c512060092346c10301421acc2a1c0070d0e09de6b3821b05f24014166827904ee0dd419c452b8e9a1d3c58841e182b64e1c0c4839b030a034c033860d1be236220a1c2f90a86087c16687ad0da9040e081868d01422d92081d2e30ee603d40508b650d162d8a052c0db18d631e2050c0070ee61a1c05280a129561c42050c0a5000e1dcc05087b50096039a050c0a1014a4b8c58c852b0286083c10e900703fe001c5b18b670c2e040c97c8519259e0fdc48088c30c75040e2958b6100122db40f080070ee6039c84c81030da250720f0c5ad0b6649745af4143814202949718b190a56050c003877301ce0be434382c7059a0a04149806d09724c4c80390990a324b3497c83e50ef2336448088d516c62d9c5ac88b116bd050e0038773014202949718b190a56039c17c800900e617dc0f0820f2626100c0a184890e3e040a295c68727aa1b7c9fb9312814b02840038773014a039c99f82230a55086610c90068a571a1c8f69364829749d435885ad0a5502960a592a304461dcc052814b8f6a001c3b986b702951bb611182328287100ca6d84870bc6014a081c76b0dda087410784ef05f2001c3b9868702861cac0e49317255a42641be81030df7105428c41038d0e09143b584d10b32321408193bf009d1bb617c80070ee61a1c166909909711b7663285af18a5176627785a30b52118c2ec95008143028402586dc8dc728b41cf8b2a8dbb4cfc05082230dc513fe1118ea4892b16b425b8be083cf458c55d41839d3e41d40d68a0a814b1eb436e40a18012001c3b980e703061dcc05087b5250d02865b18b5b16da001c0c186ed0ee6052c24a80a106361c3c27f816f03ce1ed402e8b5d014a2d8227fc779120222645ae89d109fe254a050c00715d22d745368b6709c60282376c6fb0dfe0d620c1c00903061bb400387198ee61c46301814a8e1f001c3b9848302951c3616684b986720df413f418396da060c003877301ce1ed47a7418396c6001c5748773000e4284480814b01ce1d243438b5b14da2d9c1d283030c2e274447984e109ca2d7c4138eaf097216b452190b3030618ca376c6ed17ee001c3b986fb06b2039c37fca2718d60e9c4ee4245810e091464246fb800e1dcc0a584cf0d651bb699f9097000e1bae3b9814a8ce31bac219867e8c7b190431e4007800e19c43d686db96ca1a363468b68844b0f1ca8c4007800e18743388769044a091c343825b0c891b66a1583b50dea118212dc61d1c6e0f8c7b842258dfe0894003825b0d561bb226dc27f068a09e212dc31b0ce21da400386d909b61bec207840722b236cc31186411dce0414904870d0f3e0d9c49b825b04aa0b1c36d92e28e1b089400384db0df619c4207840722b236cc77381050ed20c6c71192eb1631141e2eb8d8c89b719c43d786fb000e089418d86ff0a0e1c3410f84da8e1b1dcc2c580070d0e1c3432393f50c4200ec3b9858b000e1b6433887690d0e191c7b185a126ce041ca1f84db05960b3417882f725ca077c5cf818b25ad1c3620285e10e1713ec33a4507800e141c383c21f2411141e07f836f0dfe1bec00386d9044a0c6c33887690e0e103420285e1126e141c1df928d09b60e244e34707800e1b64338868701fe0dbc3b4864727ea3d8c9f7803700760f141df813d04fe4e4c16590408dff1eb433846fb800e1a1c32686450e82188410986710ed204149ff83bf043e3812215c4070855089611280068ddb2a3c3468a8a8ce3001c35586710dda001c37cc04b267d19c63388b688ddb1a345b245218b622b4c29046d98ede1a1c30f8eab1cce1b6494f931f0426) (q (ReplayFast.packedGroup 6 0x241c46689011132040c31880e9043e012c25c82e503c61abc104828514fe2f145e9839d046a1c9c9b58b2a850b0b145d98bc8846b258c5668ba684131d3c3d786af05521dcc2c58f011f8a09c412c8d0b1e5a008c0f28209104615441bf9355055205bc1d4831f05ad078e050877306fa03a4081821f009612e417b82a90e9e0b0c3ba8907119a18c4282840f00a2108c37e87b70ae63c047e28d0b1bb23f1c12c802303c626c41ce8f2d041220748a390ed050a08d47ac86c9052614a2211c04b043e1dcc1be87670f5e108c2a8c529058a1542357cb89058a2e12211c4ef0a0a497c20793da8587040c34f89030ee6040c39282158d3e087c025921b0f1d040e10a8423085a02840818423042a31e40c183410a62239c1bf82c2884708540818423144e2ef437f8183177202ac156842e86a30c145304283850602aa081c351042a028463c818318f21d3c004877511fe404c48088d5068214c438e810286a308543a780a106a2060c3d684230eea240447f88d520262ee45e0871d06b1108e10a86ae86a31bfc10acb630e9e028421181830e32002410a82f90eea1ee448342158e9e1dd447f90131202235448387bb042a2a041a847bb978a2f4c38e900a8e33108c10d87190e9e02841ca82f90bee1e9e2bd8b5888471d3c05087730eea24044618cf303fe1eec050874f0eea24044618cf303fe03a438c87730f4e108c3c7c37d0f1d108e3a78775120e0cf421192ba8f4f1d3c3ba8901118633cc0ff8d9f07ee235444c88ff0af6185c2008a6f12aa2ddc06c875919d20e742708b71163a3abc9aa843f13662dea38ccb5b0f4e1c6435980a101d21d3c38c87751202230c143880d07ee03146cf83588f7323649f98b6c8f4f1e9c37f8c788f4f02843dc80a10ee61e9c3ddc3950e1b0be434d870c8f4f1dcc1be87a70f7307fc3a78aef16c51e9e1ca878f85f212e2074c0e916cd0b7e5848b0b085e0b7c99e478b8502534a13bc69f04ed1c265848009160e434c3698b0e8d8b133c58340d781ae1b144d74331866237b2357c773099e06e22fccaef0c2e4c842f8c1ff07ee1002211c6c906a10b7e14082e529a503a657482df0ee602842c380e903060df47e2869b0d320e52074c0e916b9043e111869f243503a64a982df259a02843ba88ff0be21dcc2c380e90846043c1348b5b09c62d949668775120218641c28f851635043e737810f28ca069470b8d2f02423bba2f8c7730b0e0df4211895712be24ec27185f0884717e4a3284228c0b0ab488545f98846043c0d285fa8be318643ac452ba00e0a4c70f42df85be2ba2282c21f282d0b7e16f933f0ee617c424585170bfe0e52245c2230f1d0b7e16f86050a5602843ba8907119a1dcc5b38b6516ba254c245837d0a0a15961ca8b69043e0b12245c7730436122c3c783948a0b1dcc3da858903f2108a157c2af0aca10ba25cc2c7059a4014a2d448b8be21ed4a1142df85be1aca19fc7b507290b7e30287730a0a0be416f821f0d3e0b3413b84b885bf181429580a10eea2404461877309160df42fc81db0b123b2c16f87a1067e185c6cf83f72542423c10045f98f6a1412245c50505f20aa4302852b01421dd448088d50ee60c6c10d8d670502401416683390e121ed40ed858909162bdc2fc87ad0f1517e675a8eb919c6328c8bd91ee8917141410d82f90ee61ed42c4831b0c0a359c80287091abe0434140852b01421dd448088d50916186435786d30f5a076c3c589670bf22e723c5c61926ae2eda1d0cccb0741122e3d688ff2026241c4ef8b9517722ebc4af8bc911b2122c3c5915c8e130b3419c870905521ed40ed858905be3ad47618eb919c6328c04f8ed88a0b1dcc282837d072a181429592bd2576087c0508775120e23343d1c33d058b186415786c9085e0a0432f82e5058a08c4a2d4505872a0a8610f8505080e103c15047a198e22eb23c8c3f70a091ac63588c788b4318742d0404f8e72013a1a9c73d06a5163e2b4858e8f1f47b410c4059835a016225ec01709791e260048c1c8be718842f9475389e62922132c2650d7d007e00f8f2487e713dc1f942f38ec20bca37cd3d106591816302877303060df4050869b0bfe3f1235bc3a3142118160c186f9072910061c48e6128210e563b980e6867f26b449d81bd14ed060e3b981830a4a0cfc1a086ed1b3a009219fd09703071d4c0c187a1018a0dca0c1c183067e20345fb433f8ea602841ca833f080207fc111875b06b110063a98395068210045578358880310043188788872b1d4c0c183090c0a3e14110907502b60e52302c7530f2202847c281ff04461d6c21643dd8f5e2bfa0c1c0a10ea60f743a981830d6d14be1ad87a48a5b27141d38a10866f0cdc4ed449b94420e9c4eb435b8c2e0d6a1d0c9230742253a20dd21d1641060e050875303060f7619f94f70f1e4b343ba890111320f741ac86990c3a088c9c483f723da106c1cf8b1f20f22c8220dca1f20f228821eed2cd0eea23fc48086d126422bbc30b83f703fe14141ee839f163e0d6c59043dd943e28843028a1686b7138ca0d894c867f28ac1cf8b2883071e3c1ad83090ea6193c050818309fe0cfc10192cd17062e4c4ae8af50eea138c07488ff114214bc2968f85212a106c24d907504d2093c1338261276638e468f924b1c950cfe27f833e8307060c1848753162a) (ReplayFast.packedGroup 6 0xcb205ac00d0d66003414180b502723e2420d4139816a0a0c006874f014240043ba890102ea08a48008775120222647c58f850e82489409c864a82eb0a84455849b05420d0419b83091f0a41d40a391730dae058c9e6902a829b4f342079214816b02843a790010eea240410a8b5d001a23fc14182c316ba0e54006821501420a0c3a7900105561dd44808899016a05345d6873502fa0824227414d8eea242445e88ff2026240445588a706b60fdc5c0922502ea05345bf87ad171a45742da83ab20f6537c25b932e842b1d3c141800d20020284162821508590b1629280a6842b185c453821510a50b0e297842c85571ddc47f890113ae27741ad89d48507003497142098b6a1eb45e0420180320be40e483e0804b07440c5806d21be502c2be8dae801b0034053874f01421ddc480802505061bb40e8818503161dcc07a80fb1c862264104891d01b638fc623850b07ee1ebc4d593371f9e29041138619040108263a7806d043e2d7444c84e320f24b4c3098ee711e6056c104428396b603ee0e8940b0afa062c0c2851b224a103c204813f200e00cca6093d4804b1d3c0508777120222ac461800d014e03ec7218025016903ee0e8940b0afa34cc270818b030a146c0a383f71b3e2e8480f859316ea16b423f8be0801b2d8414180a101f62d6c00682ab00e629542718b5c85570aac053400d814e0a0c37680fb001a0284053828316b605bc5ae874f0eea240444c811309c641e41fb874f0eea242445e89070f960654536869506063ab45b242ad8e362892155c6ed0d610a1637680a6850702843a780fb001a0a141418775120202d65b18899016a2d6a142c0a10e9e00343ba890111aa230c5c08b91175a15ec27186171b3e33cc5b9838507ee07fc5918401099d0a0e050800d0eea23fc4808283018a1ac4293838106b62c841cf8a2085071dd448088d50bf201cc5c18b9309c6295207dd00101f508d6278932723d508560ff879081f72d840538773042a03ec10cc6e50f6d03ee05382150e9e03ec012c0a10eea240446a8773004a2d8c2fc84ce81f71d3c0508775120222ac5ae8b6316b22db42da80fb19de2d7a10ac0a100124f343d68215081208647c785e50d6108563a78775121222f448387cb02de044c0cacb6916b24df42fe820521621c5c0ca945f21b9029e5b38ae9014e08520f4c3a31275029e0f48235126a029c2ad83a3016224ea11ac0a70ade159c0f4855b16c2203451083a3016229ca10acbf7014d07a6053855b03d202c45fb41e983d2254a104c30306a107a6053856f0ee60df43a780a103d2087c025878f0eee241c466856516c907a619f8b6083c7101499741c18b161efa0bcd05500a503a60ad86cf004d02ee73f92af2019029e0538af9014e03a405d852c81d30284053817901d2060c10d8af715f636d436480ab120e0a043e58d2d058d05e607480a703d103a605380bb2542294a05dc0a70176060c0bc80e903c6088c7c281c083c7029c07486c50da107065088afb15ee0a0c57140e982f202ec0748183014e02843d78a131202235416f41798f6a03a605381c1042a05e405380bb030603a405087730436082457d8af70e9602ac0f182810711085605381c1014e02ec0f4c183014209dc17c87ad14261c2448041e395e62bb457a848d15d505e605d848b072a029c05080bb030605e20e0c0c50da105e614383f709161eb457a8b17264102ee05380bb02071adc52940bb8552029c0508a531296070457d877b120e23fc3e5901301760f743658bb31cee49d43f087128177028457d877b121222f448387cb1202235444c82a915e602ec57680d9251e05e4190850d02060fdc0ff873108022baa05dc0a10ef6242445e89070f9624044618af315f60aa41ce810315c62bac97f80bb15e907063b9821515ea185c3b9885303fe1c343c7413787ee0aaa053c0a716cd040e85884bf040a17f40ca871728be0702053c103014e078c11181371f0a0d0209bc2350206078c07480a10e9e04dc3ba88ff2026240446a80a7050a1a34111818301421ebc3dd8d2b1f0a09bc3c581e8850b1dcc34682230b160a14155c5430c950a166958f8b04de1cf436d861b048b00ec958423582060a840f141e9a67a07a209bc1e3021e040a017c02f026e26120f1c0a718f2028405381030ee6087c025878f0e9e1dd448388cd06fa1e8c95d40a781421d3c1618775120e1f2c480810301d2029c0c182230916078c11a8f850dc61534055842f0e220ab467a8a16846b1ebc05080c50e9e1b8c1c0854d0c321b246ad80ab0e2a10fc156943f142e288c272838483c7122c111874f0eea23fc80989070f96240446a88990ee60aa490d81e3041208d4122826f06590916078848b0c36534c036828105560fdc7db91630b622e9c99e8ba2846b2e345c48b85176639dc93a83b12586166a104c7b703c7088c90d848b0ece1ebc2c581e304de38ec37c832507c61b6a0f1c0f10916088c30d85f700da0aac20983e30dbd029e16181030e9e078c10480a683d32f24a478e76814f1dcc1be80a10eea23fc80989070f962334074891d01b626ac1bf86cb176639dc93a871305ca0eac2d680a703d2089c34c876b048a3f3484494070e064ecc6428433210241cc2ac41e98c3202ac32f81e90c0908263d786b103c71dcc1be80a10e9e0b0c3ba88ff2026))) (q (ReplayFast.packedGroup 6 0x39e3018023041a0ddc00683a680470834001869b0dc2525c312934d049e3e12001c20d06ee03c40068bd1041a0ddc078847d091a0f2c0738223041a0ddc078800d140a03ec20e86fd1e1a18c418d84870552486c001868704ba09cc40e881f1e6e345c87687d523de008c3aa952507a503ee27f80e681e32da41068377091a03ec07384450882088c755827304ba09bc1ba80f105420e0a078ca050796187c23984950706186c07885f71f6e01b42098f4707ae0f9c04684b30212168c0b68f8b0e7a15642c382b1089e3cd40f28f08892b0e0c30d8fb71e8e108c0798de881f7123407384450882187c239820d04463aac137868706ea2c5c3bb89011132126c24a848b0daa186c07885f71f6e01b42098f4707ae2e341f3808d0966042407d8f8b0e7a15645fe449581ce123424a820d01ce11141118eab091a09bc22083410c363edc01d8f47084637a42028a7c893708340738445162e088c75586870eee23fc809848d088209bc245849b0c363edc7a386c701920f3224dc54d019243a224ac2a1068112369a180e6890f00341c144838612057c3968660830f2e0c5d09381175901e67c2822104220c24260938702b636147f98079030d0cde3bb890111ce10b419b8530872f4ecc7f981b1072d11f60068bd4874f27941d38a2e88e73f5c6d286bc88af43bc307818a81cf039c106837716d5039e106837701cd113e68a8f7d1e12380472c8fd91d3a3f5404f80230182065c68c42ab8fee062a08dc11b055632d21c1c383145d0fe64b583f912e10d2e9d9834b23d511161119444873f4b2c243412b84360c34030812b26c201e4042816c87070e7c596435b8dc61a3c1ac420da12a0e0a103c15f09fa117c2d4411182220d6a001c20700060832220c223038510be39e82da84731c3c31582390679108e04380890e09106e313868088030b5417f43f59f724f9a1f0cc2518621a2c3c443dd97521e321edc45f07e901de03b82c68763070c95782da8753151c5e8438b837a2ed21c2c75f111102ce05982cc82570c2490a823902550dfe34d8e750c4a525c37093c886b7176c4a543518116021417f412b8e820cf490a40c7818e04aa19fc29f001504be2f1812e867b115c3614337918649c2120d3690b4904be1208fc2818f031c097868915561b72097c12f18d216bc62a40c7866e1a240634337825e31da120c88b048214d42d78c58864311f416486bb1591046e2a5812102363712185c62525560e2c00d42df8fca0f5a16bc62529f90b1621984b4858713544bc8bfb161a11cc157cc2d17be12fc60842ab99ca3332119c97712d212fc4b74075883e01d2098c13104650a161ca8978846b30945fa85bd180507660e192af0769066e079819b0c35002e00586be8187021c9c9405d80ba07640618c128263483411a412b826204aa11ad2b7185d04ae6278c7b0b7a04aa098c851026204aa119cc27185508a677391591b6508562078f8e841333147dc84cb0c21065630c86d30e4e147c32e414189e208d41f285a8826f1b2c161927481f7157c09b40a7a13203ea006c00d15d102960af944c8087538c20494d504563d92006c00d16cd00ce2209162801b00341428032801b02940068341001a0294216874f014e00cc05087771202230c2ce8cf2801b0294019800d014e06542bc81d10316010c84b83750281065605280a700661d3c05087771202230c119852681e708a419580f30e823822079c229065629f43a0928a814b029c2928033806631e401980a5001a029c16286b100674b8c0538033157a1dcc05280f305561eda079c0a1014e003401980a504120854079804b03290aae01980a7001a082405283ef24520aac0e78ad0855701cc4f8815d09ba53844e48217017508560798b89055e012c5c24209814a0e520ccc617114e17c467941958e9e1ddc47f8215055e2e8c52d8bae814b02943da8195014e0034019874f014203cc3b980f5136e4a4c2b48775120223fc809929b03321eb49638209250a139483e898b0d4e1112104ca75074a27620ccc4f70f5a4b1c0cc90150b5a0f6c2d141998da6012c19e41958142029c006803325c61d3c84c87b5032a1ddc4808199175a2e8452d8b82833323543b98f4f0bf106561f789f105f617dc0ff874f0eee24044618cf31efe11b2019c0a7001a065415582d7006620340cc40338af207443d7818b030a00cc09f804303563e1401c8079010e36143c940438af216c42e3804317c106663a780a10f4a1e5c0cc820908590b163d785790e9e02844d5891d058a1dda155c0a705560b5c24184de85af4b8c155c195001a1d3c05380a10ee60aac07a87770af21ebc0508b6916da0b1647f9013120e1f2c3659373058712543894215971229fc5d3821517890aae5ac82ab0e9e02845b18653114d0aae0ca880d001906560ca80a7001a426461d42158c3213943ac420984120d020cac0a7042a1bb40ca92e285072dbc8b18b70832b085405080a716c21d3c3ba8909117a241c3e5816f02261dcc07a8194842b028410a874f16b61e9c5b14215814e42640064209844619aa09bc229026d05f63a0830d0616192c2029294826f04dc83c40e9a70e03a400d4143950a157c543413980961a7c0a140b58ee603d2006c00d016a0a0c0538375044641641a08375027105d62748b5e816b0cfc05a41398452) (q (ReplayFast.packedGroup 6 0xc1c00f8369088e1c3a02dc0690006016c0258008803f007c031c3770419007e031801f1a560e0a031c1b700c60794095406386d20dd4034801f03ca043c1808323016230dc5c58b7900b6012c0318bbf179a0ff430b8afd10ca2e6a087cee900b5018e034836900061d9437794bb021e34840c1924f08ba117c031415380761d5a087c6ef03f6060ca5d406980d20db403487ab000501a6a7b80030f5a054c3018153044605f400f806904062efa07ec6c9133d01a60a9806900061ebc111830920ce07e40be810f1f0a088484a933b04ce056c1fd84c1067a467c07e83910f2a0a6c1d790a904e60a12087c309021e0caa111c153029b180c0a6417d82fa01a20a9c01f05da054c001417d844605f419542ed836e01a43d7812b80b6086c292812a820304044e193fe844b1da411242db830e192a161c62b018901a6034820c85630b84078415382a60e0a156c5a503660902150c33f011e0b7a13bc23f04860cfa07dc0fb0035091639f862b0df5043636c83e5076901a61b48003021a01a410d921b001101a61b4800300d2088c00440b186ea0ddc2c480b083833704658410d86d2000c3d6810c83373e347bd862e821b09a4137836900060dd41bb819b065609dc3d781c1003e0da41bb8375000609a40cd832b061a09dc3d7810c83830c343a0873d0e861a8c0e0861b048a192a13bc37705421a8a139c58b14d6332a086c58b14d6043416142558e721e5435e41b7803e0eb20cdc26900d33e14034414d803e0e9a034c37700b7007c1c140118026004437b86f5053e1184361401f803e34ac00f8153001a000c03486ef043605348cf805b0a120954166807114f9016e0a6801f02a6003400180690dde011c3128765043609bc12e805b059a01c4218830a829b007c0a9800d000601a41f686ef29761d9410d81830a1252b425481fb07d6018e03182550599018e37794bb065629f43a18063286217740a6418387da18943b286ef04ba016c973903b095a175c0a6c2b3223e1692095c77d00e617dc1788733031503f622d86f50d7901a600f821b1f0a1dcc0348153037101a600f80f3003e086c0a9800d1d561a1c30f844108e60fdca4280030ee634ac29282a11f1609bc139935d20ee1d0c39e861b29a600c41488f470dea01a43d7806714d60704048877b021a2404483890911321f2c45e8f330ee60a842c58a6b001a3d1c3638eab0d0e2da438980fd199608ca07ec1b7050617f45b04069801a0a8483b861b1f161cf43a1861f08e61dcc0cd8de9010a04240a682a11f0a1dcc2c382b10741007e034801f088a060a00fc0690d5601a40068441003e101420692152681007e03482231f0a01a4006861f088211cc001877302560dd400f80fd26ba41dc13b87670d7e1af43d7829f0382023ca504277a0ee4d743b386f70dea0a7c1da94a1029b1ebc0e040fd829a4cc200fc12b06ea01a4006844100061dcc1a0848b20ee161c158810d0882088c245907726ba1ebc755827304ba09bc1ba861f0c620cac3a1873d05b60ec47db801d003e1afc14f808701164f9200fc32b0e7a1d0c16d816f0d4a03f46c5801f05da377c6758efd1c6235d477a81170b75007e78e8d811ea633f400f8ef884733bc47a68d311ce23d447f041879ef6435a095c06904460034220812b029a0c92095c06904460ca40068069044611049ae90770c3e1d0c39e8737076103ee19a83da80d303ec03440f194be4f8c2d240e587f6039400d406981e201a407dc307030e0c9a034c0030f5e061c006877300d204ac11c80fa825700343b98069030e0ab413b832d064e1cdc09542ad89e200343b98069030e1c3c193862b08be10ba13bc00d0ee609da143c7670a0d09de034834083cb0da43d78002830f0da400187ad06d20e5207dc35b055a0d641c0858f07a901a600187ad00d103c63d6800280d342540018f8503fe008c07d80691f0a043c001802304d2099c7c2822103fe0c2483393a7218603c4490868f170a2e8c4af8baf0ef6163c2728b7725ea4cec0fc8dc9023503c618490671f0a4e9c0018ba1175a2bd44ae902911fe22849bb8b930b2203c2087c22104220c24833800301624c4c2c8858881f72ef44908bc480f3398c0af85710e8901a684a8003085a239c347852d0e9e3e140ff8337004709a41278508800708341bb8003004601a41119485001a0e0c034800329ea09da034c20d00460ddc0dc40238c06000c08780030d6631ac3598023041a0c24001837709061ed4034832b050e02c40ff8211044203a41fb83e91ef60f942ad87470d7a1b1c03c8bbf01f6245c1ee8c3081f7230c31d8615178d01e60f2877911fe404c3c48ba120fa2eb2034c0030f6a08341ba837714d6061c10683770d6601a424180030f6a008c1ba8309072e162c20880790d8e1b9c5c5875d200a2efc5cc8e5d1e7603ec7c282671a36045c4bc40fb8a222f1c44e88970c2a231c809863707c219541ee406980d203ea0c3c6b300061ed401184831f0a07fc0c381e592422d920c3c1870f1101a618480030dce1d7435c820d06ee0dd43da858b00460e5c38f8481090a10646d280690ee206ec9df855680f31acc00187b5041a03ec7c2822104d2098403c872b0c560fd425086bc81f7000c3da8309041a0dd48cf8f8501e310a499d40e792ca0e2c4f240238c06039c001802318d5) (ReplayFast.packedGroup 6 0xc3c1394143830e016c3b7809305b2000c06d82110c96193439f87410c4618843ab806d0036041433a8601254a10dc047808d02860f3c163825906cd0846108876f20ee0184036841307ce0f8c232816d030a1834303854e842312f429085b10c1a0c0432586231dce01b43ab418780b61dbc05a809305b207ec18782230616156c098821b0c961cfc31081870cea08441018ee700da2994824421b816a024c16c81fb0ee60c7403682cd04360b944ba8211270a080a185c2d91216024c111939f00b61dbc15e864b05be192c310873f0c9a18c430686751dce01b4166826f04e2342c6ca8fb31ce63e82184c64b05be0b62106c26f04190b7e0c2818b02b601b477342bd816a07ec04982d900b60c3c37e831d00da4de416582cd03160e44306860716da3ff4137932c8447016c1878093000607ec111827317ee061c15e864884e726ac3bd822791fe404c48088d52756431c1134223816a024c16c890b00b60c3c3b786fd000607ec1fb831d156a00ec0c581d117ee088c27087450c7e115c30686070b423fdc6d68fc51ff20d1c2378ffd16f5088e3bd89011132088a05ac0b505b1024e3d782d900b6000c0498b19014f070c203840f22b2187c4ac82df014d024e139809317ed09ce139830580062c62180cfb7031509ce3b982d90dca07ec0e1805b00062564180877b120222641fb827286032564187877b120222641fb861f0ede1d1427082238a1629c2049c7af0ee60b6430f86e500b6070c0e880930602088c721430185b2070c3b9861f0dca016c0e880930446000c0fd83f716321dec480889912b209ce4d58a71123a089c8b1907925b238745c7422383a2103c699857d0dd2088c104818a81271dbc07f8579012609ca0cacb6d16ba2d9c0ca8b6485db1da41b791df0f3a00120a0c163028109262bb824883fb08fc0fe42df847e0e1a16ecbfd0ace25ea16cc00325c50b4630f85d709ee11cc6b242bb8576127435e40119fd23d5418783530bae004215ec36f156615e412f9492854f4a342a082a7002a1fc2150c4ef080e19d414ec40f0537101c1144265997e2ad425a424989de3d0c2809353080e145211ecc130ac62ff210cc4f104ca118a10ac00f00c10836325864d04b20152102c5a928c216920fbc3110491079e11f9310836709fc9fa80370c99061e07f85790b4105662f1805d1f85040e0d991ea80b700340018b1900b607dc00189590205016e02d800c82870a9c9ae934880f34c5c6ec900703c2006a02dc07903ee016c3a7800303f61dcc0e1895907ee03d43bb852916360e7453b820514dd043615e815880f3003402d81f70006070c0a18079021a061c207840701b60a749894187838601e40fd874f0ee6016ca428777120222641fb800314ae24747a78205050501e60a181c30c3e07dc0018187042a101c06d931700f1061e0a181c303ee000c9ae907701b6057c9bc80688287016c0fb80e98ee60862064c90111322a6c14d820503cd029e20784070036056c9bd405b801a029c0fb87af05da156c168874f000607ec3b981c30c3e2564111877711fe21340748aaf05be11cc0a190770192016c18c81870606173496a414394ce376202dc55b0192298c0a1805b0b9a4b42074c0a703ee1ebc5038291044625640e182ed0ab6000c3b98aaf01d22fdc0e8830481d308546ec40a7801a1ebc0fb861f03860b7416880030ee603a4557823d05be0a84047808926ba0bfc053837d05b103a60fb877305a2187c0e182dd05da156c0748aaf20ee0b7c0448cc51c86070c30f8aaf08e6086c10642dd85ba0032176c00d05da07dc3d782d112b22b74180430595a206140c583f302ba01b43b8946d00350c060018a7f155e29845418cf514f50bb600687af03ee0b4400182ed01b603a60e1840f080e4c5c074861f070e2abc11e42ed85ba070c1fb81fb0e9e1dd4480889900064f3a16ec1f70386000c06d815f040e1ebc9bc93350ae208ec01342d1816a07da15ec90111320af41028b4922c62d1a15ecb4f22c62d2a0accb5122c62d32023c18503162b440ae815900da02c4023806883cf079c551429f94124d7a102c9070f962404442820485372a548b18a96847b187c802824b047a002a106c61f05be0234084820d0aae12cc7a34265aa0209020fbc00d155e52140fb86b30c3e0a6c13284591d0601fc1eb84b3011a131a132c00d0c3e070c13286b28537003430f81c303ee1014359928b050a099626f829704c90a1622c8e8300be0a5400d83350b523d140678d2684430a5402383b50de211820fbc00d03861acc26f81d9a9ae00ec10540118386187c9ae907703ee1bdc008829f03b1081623a8205087e0882139c2bd05bd093e30884b51d8d088e14a8a0684431b1c7a3421b831607443db421192ee15b45f5420d85be51ec04690a6830f1dc40c3420397de15b44bd41fb8d0e3aac05041f7a8563d1c14f808f0fc907960b692b8838b3dec09541b7878e0d9a0c1c997088625f20becfd71c261b020a6c73f0ece1aa43d4412b83e20cea087c2d126c102c637b86f5012101a6332879b01c9018e697917f1b59016e3a7830503ed008e3a082dc803f1164a2c85a70e7e1e6c7414003a9ee000c3d5806900061d9400f8309212a3e14108821b004609a4127907500b6056c2608e8f038a36fc20d405b829a007e031806900b6)))) (q (q (ReplayFast.packedGroup 6 0x3e9a109c7630d2e3ce4752861d048e38dc26183e304250a9e3228647007a123a150c7630aea05dc10d829fa8a6146214dc7630aea13640bb822f24f60852146c405081a4562141c40f0a26101c9604273941e26a2136ce7f201a0fdc21f937e81970f6406586ac84cb0e7c26a4069861e3aa40fd8f4b0776090403482f70bd9093e34488ed192901563b1824718161a741ae8e9100aa53ac33e853d280a042a120c62b02b60fec0e4806d041508ee9b18a90846b0c4ca004227820e06a40938f68844b4de428c42239d224d2a110d3b90481083e123820f27720ab410dc76304231cfc3a1842083db067c1074103a772040c0f6420f848e0836985930906ba126415885ea80f713c402f8f4528b21d0424b93b920860d8403d90a284131d8c605869d048e189433e84210e864f74258919b0a32160a102c99d262508061878ea883cb1db412381e4815318ac05441fd884610020fdc30f077e3aa20fbc2010035017e7a28e8300be516424b81af24c507b6278824083cf15fc9ba40a7933a029a037c40b00dd079634d89ba83c309ec13f824305fe41044c741d98e5212120e1c4fb0b5506ee0388f64836f07242488e8e834301b410a40358ede15e407f90210aa6173c01a419589aa18c420883f904663f9a0c3c27104d617da0bbc015062208fc9c1414b8266052c16c800d00e60be40b886310dd504ce001933e825b083c10e8f64803f007c099873f0259052e3188394803f057c00f4143949e1992099c4591d5d04b622c8e8324da057c0b08668816302c4a0a40319f1a51bc018411d82be1a449bc8f8e821b0a5c105807100d602d498b8c3f12920f0405884530d8103be22c84f713e248ec7a281af01de12140358091037616da077c71f0b6e166203dc4f100f641fa032c45900fe1a4c39f806481d30a5ca1386f30eb9032600b870a816f18a40fb40b58c560cf2055c01503c1029e00191fa80cb019433381ec8147165c0774093852e535c0ec800f00263e3c03c874125e23d2a03cc07f05461182034c2971d662524136800a80c71874533840700c60884215406389e24bea02dcaaf0021011e3b7810509f64e82008c09305b2016c0518769002202d426a804700c6505c207840700d2456403c80a70ab60a846ec9269002a079c11f836f00c20a348ef822500ce02443cf879d04c9029e3b9800300b60b640518011016a024c26a804700c6505c207840700f245643b4806903f602ac28987450c4618fc7738757268a019c05381770672077c082811b08e1029e2899345241e029c1b79093251a0472055c40f080e456426a87690542376465f8015047e0bb40cf81b703c9029e3b4909926e204b41e2879f0f3a2b44132809080f32b1c149807880c71dcc0498f4f05b2011c051805b0006018c58c864b0c424d2432683bf270e01b410682cc80c70b6402380a30126016c00181fb0ee62c64154876902de0c3c1df8379063a01b401b82cd031602dc0ef811306de477c7aa82590b02018a034c407081e456425e8ee708c5011e008809300061ac2008c05b01461da40e1861f014e0044207840722b21d140fe900680230b6405380930146070c30f84730ee61eb400883f7000607ec9ae9077015629ac3bd80c9038601a4023806d26f2068c17440ab838641dc9ae80a70ee6016c16c80a30f5a187c239809306de02ac086855b01d24a1a086c1c300221eb41fb800303f61dec064c0c9073a240444c810c81d303fca4d85570576049a055c36f02260aa40e1816f05a201a42c0928700da00dc7e940a785b2024c05181c30c3e11cc1b9801180b6070c3b983f70c3e1da400181fb061e25642cb83bf014e1d1483b84e105b61f341b780108147024c07482d881271ebc02d82d9012602d40518003030e0684a0b82050266426c0fd800309461ddc48388cd11fe404c294819503f6128c3bb88ff2026000c977927517660b941638281015608d2099c0b503f6016c04980a305b2050c0c381a1282e0814251877711fe404c48088d5197e103c20391590dfa000c25e84f104763b9c00d823f26220a041468eff054e3fb416680671f3a17d404886090c0212d421f813325de052c0558a93073a2d52099c4a30eee240446a813317963c8456a4205880e103c27785730cea0a6a0d0c30f282e103c20380790c460a4c9f6418786e6016c04981a103f6000c0c341a1901a028a0a1c6fd03a24264699940b0afa4f3427a851b0872119c207818b04121ba40c28143047e14aa0c3c4a30eee0c3c11389aa8147000c0518b18828705b40459477035e093a051c1431c86061c04982d900b60c3c102939f028602d437e87730342161c051864b0532086c0e681d30c1e181c25a82108437061c18480a38ee607ec05a81a10286161c0c3809305b2016c1878205273e1bf42f782bd197e1ce432380a3039a074c307860704ca084612783bd09ce090c17140a38ee6128c1fb85870552061456893b922f2332c3bb8901113222ac5b482830dfa028c1a4825d026208e20d0c2d9030e07440d082df0c95068616c8093016a050c25181fb0eee240444c88ab030e016c187820503a20fdc5b4836f02260aa42f7828301471bf40988ed1014630ac5f7829f1811028e1e6895b20920684051420582be51341cd864b052608149bc8334830f000c06d81fb0126050c721805b0006) (q (ReplayFast.packedGroup 6 0x19c40e1815522bd02363d6899d048e1a6c00187b504f208142c4822f0202041416894be810b1cfc4ce93b480f71a6c0ea899d14924bea018c1e50dc2525c34d803106fe0be439584a100f617dc23c812c80f71ed426b905715a100c600186250d361eb403d94970dc218c43b987b50296021484c883b0cf653c439d8519010600c4a3d8edf00ba3f22042d4971cea0df47e283850b12071c7108537104d01ee34d855b0c4a1b84a4b8e7500f6145c7ce873b038d01ee0bf81f3269901d63d880f480df3d2c3a0807e80bf13bc203840f09d901563b08786808b0e3c18c403f85220b2a017c18b05760622016cee3248d00a6004802d0ee61624934800700523cb4022811f00aa49a43b985891bee145c06c80a3007e00ba02ac02d000e49a43b9858900523cb402281db005d01167e2832f067209c41358d951eea0844780403f807e4f1c1ae403f834a0882017cdf71d960cbc68581ef0fa643e447b80451ca100b6004803f005a302c20f812f1f3a37dc2b0802f0d3607b2017cc0b0f6d00b601f8029005e107c016812e805f1ec410d93750a2e0ee46fb802f067209c4135804d27760b3448f402f8a2e0ee46fb80d9005e067c0c680a306ba3dd416980f0805f0ee46858df701b216340ed802f124e3b2c2fd8fc7069a065437e8e9500be4ee4682403f805216242c187b1007e082402a869d041e1a743b181770436146415b82a1036e005c189946f261204049dc806f04fa321419c920b01124aca037cc9722e100fe0148589043600fc037858306720aac28c406f807e00a463c83390b12086c3b185830a3201bc1319237010a088c168830f02e20712037c5890b06086c28c877f056d00fe01485890b0600fc3b18177043614640cf835d1a0a0d8c36792b509864ae48519171024a3b4ca208274807f00a42c4821b0b0600fc3b1810306ba34141b180e1256a428c2d2403f80ea076c0148589043601ec3b181770f62160c2f1803f0ea6267400d91591d220b8c1b193b903623d2c1e782e100dd01d60148589043601ec3d887630b0601d408184d91a0a09d495a8351043101ee14c843b256a023c04683cf044501d62f181db0b121d8c014821b0f62160c01f80a704ea07f4037c05d013900a612380290ee601d43d680290ee6162493480071f8a097c12c806f1eea06347ce815880df1dcc2c49269000e3f1412c825f03b60a2c76581931d963dd46858df7018201169dc87ff1d2900a601487ad005201bc17c80450f62162420f82f91eea04bc7ce8df7031a1582037d303005100b67ce8df704762fb2014c24700ea00a43d5806f013200b4971824700ea4dd42c1819f00f613c40518b18813300b4123807504be096497180990b060ee40c68f748133067c03d877f1f3901ee2f182e5046500fe0ed85e3046601746868df902423b32016c24700ea090c11f802d26ea00fc971406f84ae011612894e4807f01cc2c1818b0312170c3a9803f034604942059313024500fe03a876300f613c41718aca805b096412985f703b6097c154803f0b060ee47658df70bf63c046858f75005a027c0bd8044807f094c12f823f00de06ec01f406f848e01d411f840b200e1dfc28b4029848e01d411f8099005201bc9ba80bf0b060ce412884d5018e3e3c2f1805d1f923c0c6cb8fa305fa3ef2063c03728de105402892af07d2022424b83d71da60b6a05fc24700ea4dd42c18c7926ea091c121823f03c2067c14d829f021e049c08580c480df01bc04cc2470f5601d2014c06f01ba0ce4014804d831606240d194668053037419c824700ea4dd42c1823f00523d94244804d04c900a6123807526ea160c3a981db01ba0ce412882570a061d8c2358243047e08c401b920b0a26014400d9159090a02640428497017e0b8c3a284590d4a184c35d802902320eac06d80c70f422edc06f89e313be1a2415840df837a295a063cecf018e3b3206dc98d01b500a60ed8123079e05cc06f87a113be00a434489ec80533c146cc8f5b1d3200a47cd40dd848e01d49ba858301ba1d8c9ba82470486078414d80a7061e031499d811902171cfc1c8800a80df097c12c806f0b060ee47ba810b031b37dc0cf80d91ca203040cb818d0322067474a8ecb1f32057c9e2410b83b617ec6fb81e9123d01d62c4807481bb1d8c123875303b6090c11f82c3014e136493d94530e7e320424482770016037408c8391021605cc664892485874dd43b1824708d6140c121823f04fe0bfc0568497007e102c289801b017e0b8c03d805d1a1a37e4766812101b5037e7588ebb1c1635b206dcdf91b2e037c766406f84a6097c11f80db200e31e403784f10466178c02e819f1c81036e12386a30ec6097c06d82c318f2028c08c85e304660d54172c05d1c8108ce2f184d5046626347de42c3848e1a8c95a823f18f20b0c10242e38626421a091ca5f0245004600882df8812193215cd4e3002100fe01f8f6484230ae48f740d98bc63f0c4c68aa901b2264461e8c39188102766868ecd1e5e3f2c7d6809d24dd047e39d821081833944685832f023e37dc93280c1198d042e253810a805f00bc2df86cd05dd0b6e2f186fd026201747e542d19dfe45c416442838f6e0a0c2c042bda7aa006c11585c88577068c1d942358ede08d2141c7690c7e0a0a158c75107190156104805483870c4c0e142ad8c7e) (ReplayFast.packedGroup 6 0x190424740bf8a820b22054c68916d1016e80087af0152390c0068d9d2002156c5ae933f00b64b1c0e8940b27f213cc06690df08f6105202dce430ab602fc10f805a817f02a4721800d1b3a40042ad80d128161ed469993f907ee1d0c050874d0eee02fc546878522dd02fe050874d0eee02fc060846d01d6318a068c00d0152367497140cd89ea13cc04c805a8183459448388ff0f96404c09b40a992a6159c5ae409789e23e3c07685a880c301840c081d680e3000c1be4063800e1dda014c371000615d4014405b8ba6016a030c1a3018100160028632808b033c022405d834e089a02ac625015100de20480628043187c122401d8b9605aa000cae916c600045b592910636012c99f400195ba0c3c3d986a10ec60dc49ba931f0002187c7558e67256a007c153844d0c7a3a3c066858300ba178c26180d1022637e47298251049a3a5c6868f77004216e2000c37104261ec435087b302620184383864d0002015430582df02820b6a000c0710d421c1c32687b30f620dc410981310dfa191c154800120ee004c18d8dfd0086112c07b814905b50006773801d007600dc6cd8d11074a0002038c6a10e0e191c32687b106e2084c09880610dfa4c7c3b187b30636031422483bb01b201c477385e1006e37f40d9827b0086410404b813c80e3031437e8131063601c416d8dfd0896010a06cc13100c20154305807105b500ce44c88ab006501863d5806081af0dc410940d58ece388c04ad4e70b21000604a884f000103060c08330817b400c9bb4005800a05e2040c183133d007e9db8646800b000c00287b5003e31e2038c0150e45014e9dc8357105500160018005010203040b0805300ca1ec4039806b01224c6400692de80a70be402984b30102337c9a884cd011e00143d687b5018201c405e807302c201ac0ee87b10e560b1c13580d507a24494a6f840304d2094c9438581027e044206ac7b10f6a02040608071017a01cc0298005099a12cc39582c726a2190c001806b04d6337c0b1816103ba072413484030b020514014400581021eb43da80c100e202f40b1807300a624440b0806b03ba01943d88293051e02e41c982bf0582498c00d85990122078c9978cdf095e100c7bd80030e56001434d8770800b1604943872b22da001412e927306de0d3c11c833305de24ac36985be800b00a4002825f028902f62d48743295e0cd2040c2f9010211540e482cd058e01c4149801a81033dfc22c805307e21154228859f002a003c18b94dd277e0e6c3de82fb051e01ac26882cd0b8a1eb43da802701aa02049de876f020a02f4320812b04ce094498540d5862e4efc3d6800f002a537401387b50ba2076a029c0532192168c27e80c100e207da060c161090a0764060859880a7019400180528197057c36582eb19260a0421f8673073501d6365807480ab15d402a404b8026012a05fc0a1114d00ce2728032817706bc05f801a81730e449ca40758c2e01cc6b084b70195018637e8fcc809b057c14b80d88097087c02d4049848e27c429c853d1e8a19fca4194ea803f007c062404381ae25ac4f480d5150900b66e68dd51b9e01246534013a1be012c03a80dd00e606240d180f30026010c02580750c3e4a2c4ac802d0f6e0a1403083df03560054068874525da1da43b287990f2a09541258d6908a62a8402683b30b0a30dc1be92228097004c03987af0c1e281c6b182911d8d00b624980138026072c0e7802d1392087c0398189090a0e242fb91d508a219443ab815b017500b605c802d00e6087c35093d501b60af2016c0b900e603d4025802d0312087c0c393d5057a056c3ab404b802607440e78073031201cc10f836f071217dc132911f059e09bc20692e527aa4e1a016c01303a203d405c81cf022601cc0b782a90096037c01685f729c60964132828d20460a0c9438fd2809701cc9ea82bd0312056c10f8756805b003400980b90396044c039846b0552037c1c485f7059e47dc12c804b178e52540168d1119a2366a016ccf119a200b206fc0730c86026463085e4817310143108e0e805b363c32d8d78802700b405c8019002e004c30780ba817300b4307821f0172005403980dba5ee1d5a05cc073090a00b44e480b908a2026400d83890ca2062205cc1d3039a378c3038a4f01325382016c07500e63b8c05c80db0f5603742348043005a29ac2c580df18c20af206fce7f00e6190c2fb82f104de0964025870129d2001206ec0730032005c0098405017642a413240db80ea1edc03a8ee301721a842f980dc8173403405c80da81bb037c77180dd08d1037e35082bc81bb01cc63040db89ba403206cc55524d5034e91a84c90d81031e03394c315a1030614782c880173aa414b8741001502fe39f874101a5029e1399324813f000c543409d86e22b6204cc22b042e006a03dc7390e824fc49f74031806200343b6807a810b00f40a9407b80f6146434d803103aa003203dc031001a091c34d807b010a19f434d8031001a091c04293dd0c6243dc390853e811b1a6c12393dd07c6457c29f92fa810b1cfc28c83f7029e156c3098e8880f700c4006807b0e7e1464018800d00f61cfc4ce8627048e02141b785331a0902163b986310062003403d80850e7e267431386290e82091c34d8003029e2afc046807324f6026413c408d811a02662ff82470d36))) (q (q (ReplayFast.packedGroup 6 0x154976401d8012137a00cc0030129002600a82970cae1eac3d78767000a13bc0048059021a02d40f892c5187e05f484c93130f3e00742874009802a0a5c0048f4b07321d0435a4009802a00249aa800f0f5e1eb426a87ab0cae256402086a3000a4264038800305524ecc0ab80190e82011403c8eb300fe02c41f2879b2076019c015401980120054277824125d9002600a8657000a024c7af801900460ad400440238ece13bc0f880150e820c5c03f94410a31007614b92d71e960e6418b83c3021100662bb834b050d00563d58005002300345b5400f803218b414a8016800b003c0028011003a00543b784ef038a1462007c005043a00746d9876f000a13bc0f8916d005a00ec123810506ce08d40078011213e005440685190046011c0d6803d02c6013c3db943f01da0984164404f8f5a0b441e7847f05e900f60d68235020a1dbc0a88169158e4c643db8599090a01ac1de82690ce1003e082800f003a13bc6ec80ab09f2015201dc01d0a4500b6277801d22da004437d400f803a1f3c28084ef0cf227fa002cf6d007a007400a876f09de001416382cd007633048ee8247008d00162778517000a00f415f80b7002203b401d80ad00a20074406909f0ede13bc6d9916d23ba105408281c308fe01cc029800f005a02ec29b91cb0cfd00b600e8db30ede3b4c027802d084a0d9a007c00f0589014e3b7866d0cde156473c80d8800b13bc28b8051007a0074195880d213e00543b782cb059e36cc8b6939300a600143db8b9f077e127c0a692eb020a041c49f8a510791014e3b782cf2726109c0298247005b1dbc33f853d0059014e336866f2826011c3db813b07922e7ca1f80c702cd014601e801d09de45b4008805105960b1c02982d900af0a2428c4053803a36cc331876f09de3db44ce91dd04de08d2028c03d003a36cc33184ef084e0054023852300a2014c05c822505b1014e3b7826f06bd0146277853b0599011e3b78105038602e41b3403d901a004484f801d002a1dbc277803d0ea636cc3178cc1058e002406c403d8022007400a876f09de36cc0cd8518805b10cc1b382f7077900460088105053a3db2008c01d1b6600f410f80110c4613bc1db8631213e005415485a10ae63a1c15c8505081e18fc14e8047038601441a280b9035a136c03b89b50766057426a82af03ea00b40e08964805b00b47138ce11dc2045c04040518ede007427783b71b66188c01e821f0b42141414e81c3081e011c31f82b91d0e15cc310909f002a01ec1b382cd031e01f498980af0272039c6f482af01123bac21a83a8807b03fc2bb85a0802313bc341801d09de0edc6d98621043e08a40648573020a3d9c11a8249008e427c00a803d04b20be400882df0f6e2f1c15784d50f3a04d47e080fd134100f610f82ad04fd00767b683070626018414e80650f620be402e831100360f8c2808339255e0fdc02b830f0e8200543b784ef007a17641f78f9d012e337c033855b00a602440468243014e007413c868708ee1dec48088c300a236dc236405196c6367c5e1401d8f6209a4238801d023500f602e83110626006c1f1805709de01440c2803c80cb0c3c183929b101a0174188831300360f8c280830f09de01941f78f0702523402032c05d06220c4c40692af061e01940b6909f287e1eda032c057030901867af8311061e015c0c5855b0aea00543ab81ff043e0c3c183809b061e0c1c003843d0eb626f202ec311061e00540424057802a0c3c1888057010a3db202bc80d22b242640ed8061061e00542778753054a015c02e807d03be0ecc04380be80c30c4c188830f002a13bc00d909900ca076c3ab8061054a015a032c343061e00543b784ef2132076c3a982a50ab2015c13081a900fa0b2406181de802f1afc2e086c2802b005c00a830f05b200fe036821525c2031c01f83f2802f203400a831306221d04277801700363db495783e30d86140414882d9018e131402880579a023c1c95c405186260c3c0948f0702d9011e19c80b300a1005e00a874106220c4c187801709be13bc28c8189255e0b04361403d861e137a00bc01506260c44277801b002e06bc78383e30a31005e00a831106260c3c001816502da050c7ee80e50b5a175c3638017003b001c23b401788ee256c84d40158ede13bc6d982d70c5a18ac4068047002e07ec14b820102fa4b1400d8105002a4a9200bc0471ebe15d400b880d1b6618ac31682d70ede13bc28c803d0042016402a801d0386006a02ac4ef0a32203403990df00ae4d1489983b306421212023cf5f0aea005c4068db30c56187c16b876f09de011c32c81c31eda105402a8059003a437c2fb9345076501661b580ef0f6d01560fd85490f6d011e6d984ef0a3200ec105803f05961aec16c80c7098a085200bcdb301fe15dc02a401589de00547a5829701a6057c0b180651f1e196401e8092802b06d41e78eff05a249548b8808f05c20b1c2f486c1039204540ae83fe801f070c0d785cd0baa177c0b484a5095e12cc25580890626003c00a8595002e140483b921701823e1402384eb13fe016412b82c718f1011e1b780f8802f011c082800f00a2005c3c180a79992254a00bc047038605a42c580d1002e179ca37401789f60c4c1db801705723e1405340d985f21eda068cc730f6d005e00b800f002a190475b40c1851a) (ReplayFast.packedGroup 5 0x2e5b2800785b2006c003800b003a2d9a005c0050f66001c00d8b6900160034010cb6716be105c5b0400d803613545b4800d000a003c003864f003604c437e8fc10f023fec099801b000e02a45b1868d253e029458c401d96d2002c099801316c602a403a4007800e002e0078b6c800f006c5b486cd0266008418d800721d2245c58c92e3118625645b19271046e093a003c0210636007400d8b690d9a04cc007864f07562c642f78005052e002c75494150d260e6404582d50e820c5c18a8fd72346051c8c38171288200e407d8c3f16be0bcc0034021800629b200ec0050f662d8200dc7b1000900662728cce801f1eac002400d8a3a2d62003c2e716b900165b5800f000a23fc8098901118604cc001801905b200345b58b19052e25645b1800f0402006c1d5820b06ca07fc0038638801f0b64006813300062c644ac800f16d5006e033806d04020c3c1de8f4b0546056c1fd400d8006006400692e28033006431884d2801b000c58c8003267e2dac00c800d000a23fc809890111aa2d9c18790c70e92230c0508d9f120e1f2c0cc8b5916ca5124329803116d100665b18003267e000c971804b16d5003e0078b62800b0064003877b000a016c031874d00360e8c1ce8a2103f62c8200dc063000a1d3404f4019800e1dec8b280050d0a000c002800722ca018c3a68ab10746291c00c877b05ba08f401292c68033018c3a5800722ca1d340028c550ef6016c2ad8037019a1452002c0190006001499f4019800e1dec61d87af00c61d2c00391651792001c3bd9165003200d41014019800e1dec8b28c34802f466429e886b0cfd0056019826d11723b92008c15f040e13c400a811d044a0fbc013400f8c621dcc16c800d02960044099800f0a3251bc7c681b9002e03b4a20820a802f0a5c349806f0e5e1b02007c73f09ea13c4279800f00f2068400d40118022052c5ac800d0c62194c6db83950dd6286c0df8b64802b13c4103815f0106089498b4011855204ca004c0050012427c0084009a13e00142778519101a00243db86e5002a005c1f283e900fe06e200bc4ef0a32105402b803f258a082a00ac009213e20343db86e521320014039802f02e206e2004c0050f5e00540048019003a4264011802b276600bc01f8073057e0084a5c8287002d00ae00e8015000a002484c87af0ece000c0154023803a42643d78015000a00243b38003004600ae0fc92b91a021b3c15980d50f51008e27785190046007400a8005001200643b38003007e008433b9331019e0c6404c8295058d008e00e90990f5e0054002800900321eac3b384ef00b217dc4ce807303e2376400d8189019e)) (q (ReplayFast.packedGroup 4 0x35c002400d801e00240028371000a003400480d7001a18c40048003065e001c0008a8a801b000c98684d316c2001c5b280031632002412380050d3a083407184bb013a0eac0068b5d014615744f4400d8012091c002869d09764ad4312809d061e083460587b100062acc0248539002e1354052854500863742004c2d9001600143af800314da00345ad800916c63ce434b861d003e101c1ce8b1b00be4c4c0f5825a8013000c58c800d16b62ba40018a6d0606003c5b6875516c200143d88b6900222d9c06286170d9600245ae85b5045a361c48b843f11e633640ba4011801600345ad800314da2ba45b0800f000a18940088b5f24120024074807f16ba1d0c21f9399017a254a006c00314da2ba45b0800f16da002c182801316c648241818755001a212c011400d803a22b446b802516be13940068d5d19a61f1c1d5843f028e230444b83990d2600641408b670c76336c1fb941116b1009600287b1009a2da40658b6680471d54904801d118a226c47180191afa2b0200ec6130c2e2d9c026942700fe2d7c363843f254d00662818005063e432c5ae837b12a615ac6768e4916be194c31a87b1009a2d645b4807516cd004e1828503000629b40078b6d0016001434b861d241200143d88b69002625640108f631ad63aba006c5b30031) (ReplayFast.packedGroup 2 0x287b3000e2d9400780010012001400581e70005002e34e800480070dc40148c0a80032d8400084d316b600345af82d90006006c5b4813300160034004800506e2302c2ad80210b660052001c0050f62000c97181330012000c0348b188003001c007800900062a2c1978631000a1eac000400f8012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43475 : (runProg 6 (evenMask 217) (s43475,get4 s43475 0) p43475).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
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
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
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
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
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
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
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
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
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
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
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
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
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
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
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
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h23 h28 h30 h32 h36 h64 h74 h84 h96 h100 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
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
  have u3 := (R (R (R (R Z4421 u32 32) u36 36) u96 96) u100 100)
  have u67 := (R (R (R (R Z4422 u32 32) u36 36) u96 96) u100 100)
  have u5 := (R (R (R (R Z4423 u32 32) u36 36) u96 96) u100 100)
  have u69 := (R (R (R (R Z4424 u32 32) u36 36) u96 96) u100 100)
  have good : Claims4 f s43475 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3424,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z871,(R (R Z5195 u32 32) u96 96),Z871,Z871⟩,⟨(R Z1738 u36 36),(R (R Z5681 u36 36) u100 100),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u128 Z2486 128),(R Z7141 u74 74),(R u128 Z2486 128),(R u128 Z2486 128)⟩⟩,⟨⟨(R u7 Z315 7),Z3670,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1023,(R (R Z5350 u32 32) u96 96),Z1023,Z1023⟩,⟨(R (R Z1971 u110 110) u118 118),Z5861,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2663,Z7327,Z2663,Z2663⟩⟩,⟨⟨Z531,Z3859,Z531,Z531⟩,⟨Z1235,(R (R Z5443 u36 36) u100 100),Z1235,Z1235⟩,⟨Z2131,Z6833,Z2131,Z2131⟩,⟨Z2874,(R Z7527 u28 28),Z2874,Z2874⟩⟩,⟨⟨Z680,Z4863,Z680,Z680⟩,⟨(R u30 Z1450 30),(R (R Z5610 u32 32) u96 96),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R Z2289 u100 100),Z6978,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u128 Z3115 128),Z7707,(R u128 Z3115 128),(R u128 Z3115 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3491,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z904 84),(R (R Z5238 u32 32) u96 96),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1779,(R (R Z5699 u36 36) u100 100),Z1779,Z1779⟩,⟨(R u121 Z2541 121),Z7187,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z341 7),Z3716,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1072 u69 69),Z5378,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u71 Z2007 71),Z6730,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u84 Z2707 84),Z7375,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z557,Z4737,Z557,Z557⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5512 u32 32) u96 96),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2196,Z6869,Z2196,Z2196⟩,⟨(R u128 Z2913 128),Z7582,(R u128 Z2913 128),(R u128 Z2913 128)⟩⟩,⟨⟨(R u7 Z725 7),Z4901,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z5626 u32 32) u96 96),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2339,Z7014,Z2339,Z2339⟩,⟨Z3254,(R Z7744 u28 28),Z3254,Z3254⟩⟩⟩,⟨⟨⟨Z141,Z3547,Z141,Z141⟩,⟨(R u84 Z947 84),(R (R Z5257 u36 36) u100 100),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1873,Z5773,Z1873,Z1873⟩,⟨Z2596,Z7237,Z2596,Z2596⟩⟩,⟨⟨(R u1 Z389 1),Z3775,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1108,Z5397,Z1108,Z1108⟩,⟨Z2050,Z6753,Z2050,Z2050⟩,⟨(R (R Z2769 u118 118) u125 125),Z7439,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R Z595 u74 74),Z4794,(R Z595 u74 74),(R Z595 u74 74)⟩,⟨Z1369,(R (R Z5529 u36 36) u100 100),Z1369,Z1369⟩,⟨Z2226,(R Z6890 u74 74),Z2226,Z2226⟩,⟨(R u121 Z2962 121),Z7612,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z776,Z4950,Z776,Z776⟩,⟨Z1594,(R (R Z5642 u32 32) u96 96),Z1594,Z1594⟩,⟨Z2425,(R Z7048 u74 74),Z2425,Z2425⟩,⟨Z3321,(R Z7762 u28 28),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3611,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u84 Z1007 84),(R (R Z5327 u32 32) u96 96),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1919 u69 69),Z5821,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2642,Z7272,Z2642,Z2642⟩⟩,⟨⟨Z466,Z3822,Z466,Z466⟩,⟨(R u71 Z1175 71),Z5417,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2083,Z6788,Z2083,Z2083⟩,⟨Z2852,Z7474,Z2852,Z2852⟩⟩,⟨⟨Z641,(R (R Z4834 u32 32) u96 96),Z641,Z641⟩,⟨Z1390,(R (R (R (R Z5591 u32 32) u36 36) u96 96) u100 100),Z1390,Z1390⟩,⟨Z2246,Z6919,Z2246,Z2246⟩,⟨(R u121 Z3047 121),Z7665,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z810 u96 96),(R (R Z4987 u32 32) u96 96),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1680,(R (R Z5663 u36 36) u100 100),Z1680,Z1680⟩,⟨Z2446,(R Z7094 u74 74),Z2446,Z2446⟩,⟨Z3373,Z7793,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3430,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z887 u20 20),Z5202,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1755,(R (R Z5686 u36 36) u100 100),Z1755,Z1755⟩,⟨(R u128 Z2497 128),(R Z7160 u74 74),(R u128 Z2497 128),(R u128 Z2497 128)⟩⟩,⟨⟨(R u71 Z322 71),Z3675,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1047 u5 5) u23 23),(R (R Z5356 u36 36) u100 100),(R (R Z1047 u5 5) u23 23),(R (R Z1047 u5 5) u23 23)⟩,⟨(R (R Z1976 u110 110) u118 118),Z5868,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2667,Z7342,Z2667,Z2667⟩⟩,⟨⟨(R Z540 u67 67),Z3863,(R Z540 u67 67),(R Z540 u67 67)⟩,⟨(R u121 Z1268 121),(R (R Z5449 u36 36) u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2151,(R Z6843 u28 28),Z2151,Z2151⟩,⟨Z2878,Z7535,Z2878,Z2878⟩⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),Z4867,(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨Z1464,(R (R Z5614 u32 32) u96 96),Z1464,Z1464⟩,⟨(R Z2293 u100 100),Z6987,(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨Z3211,Z7719,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3500,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z908,(R (R Z5242 u32 32) u96 96),Z908,Z908⟩,⟨(R (R Z1789 u3 3) u36 36),(R (R Z5703 u36 36) u100 100),(R (R Z1789 u3 3) u36 36),(R (R Z1789 u3 3) u36 36)⟩,⟨(R u121 Z2548 121),Z7198,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z361 71),Z3733,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1076,Z5382,Z1076,Z1076⟩,⟨(R u71 Z2016 71),(R Z6736 u74 74),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2735,Z7385,Z2735,Z2735⟩⟩,⟨⟨Z577,Z4746,Z577,Z577⟩,⟨(R (R Z1338 u74 74) u122 122),(R (R Z5517 u32 32) u96 96),(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨Z2207,Z6873,Z2207,Z2207⟩,⟨(R u128 Z2924 128),(R Z7591 u28 28),(R u128 Z2924 128),(R u128 Z2924 128)⟩⟩,⟨⟨(R u71 Z740 71),Z4935,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R u30 Z1521 30) u32 32),(R (R Z5630 u32 32) u96 96),(R (R u30 Z1521 30) u32 32),(R (R u30 Z1521 30) u32 32)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7025,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨(R Z3263 u125 125),(R Z7749 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u20 20) u36 36),Z3564,(R (R (R Z165 u3 3) u20 20) u36 36),(R (R (R Z165 u3 3) u20 20) u36 36)⟩,⟨Z958,Z5286,Z958,Z958⟩,⟨(R Z1893 u5 5),Z5794,(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨(R Z2610 u122 122),Z7244,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u65 Z424 65),Z3782,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5401,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R Z2055 u36 36),Z6759,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2826,(R Z7448 u28 28),Z2826,Z2826⟩⟩,⟨⟨Z602,Z4798,Z602,Z602⟩,⟨Z1374,Z5534,Z1374,Z1374⟩,⟨Z2233,(R Z6894 u74 74),Z2233,Z2233⟩,⟨(R u57 Z3019 57),Z7621,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z783 u32 32),Z4969,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R Z1600 u96 96),(R (R Z5646 u32 32) u96 96),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2429,(R (R Z7058 u28 28) u74 74),Z2429,Z2429⟩,⟨Z3326,(R Z7766 u28 28),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z288,Z3635,Z288,Z288⟩,⟨(R u84 Z1011 84),Z5334,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R Z1923 u69 69),Z5831,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2647,Z7281,Z2647,Z2647⟩⟩,⟨⟨Z503,Z3826,Z503,Z503⟩,⟨(R (R (R Z1203 u20 20) u23 23) u32 32),(R (R (R (R Z5431 u32 32) u36 36) u96 96) u100 100),(R (R (R Z1203 u20 20) u23 23) u32 32),(R (R (R Z1203 u20 20) u23 23) u32 32)⟩,⟨(R u57 Z2095 57),Z6801,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2856,Z7478,Z2856,Z2856⟩⟩,⟨⟨(R Z649 u69 69),(R (R Z4838 u36 36) u100 100),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u84 Z1422 84),(R (R (R (R Z5595 u32 32) u36 36) u96 96) u100 100),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2254,Z6926,Z2254,Z2254⟩,⟨(R u121 Z3057 121),Z7675,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4992 u36 36) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1695 65),(R (R Z5668 u36 36) u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2451,(R Z7112 u74 74),Z2451,Z2451⟩,⟨Z3382,Z7809,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3446,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z892 84),(R (R Z5209 u32 32) u96 96),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1759 u100 100),(R (R Z5691 u36 36) u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2502 u110 110),(R Z7164 u74 74),(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z3691,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1053,(R (R Z5361 u36 36) u100 100),Z1053,Z1053⟩,⟨(R u7 Z1986 7),(R Z6713 u74 74),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2689 u20 20) u36 36),(R Z7356 u28 28),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨(R Z545 u67 67),Z3875,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R u121 Z1276 121),Z5476,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6847 u28 28),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z2897,Z7546,Z2897,Z2897⟩⟩,⟨⟨(R u7 Z710 7),Z4876,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1487,(R (R Z5618 u32 32) u96 96),Z1487,Z1487⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6995 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7723,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3506,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z917,(R (R Z5246 u32 32) u96 96),Z917,Z917⟩,⟨Z1805,(R (R Z5707 u36 36) u100 100),Z1805,Z1805⟩,⟨Z2560,Z7211,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z365 71),Z3739,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u30 Z1081 30),Z5389,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u71 Z2022 71),(R Z6743 u74 74),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7401 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z581,Z4750,Z581,Z581⟩,⟨Z1352,(R (R Z5521 u36 36) u100 100),Z1352,Z1352⟩,⟨Z2214,Z6880,Z2214,Z2214⟩,⟨(R u57 Z2945 57),(R Z7595 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z748 71),Z4941,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1572,(R (R Z5634 u32 32) u96 96),Z1572,Z1572⟩,⟨Z2403,(R Z7037 u74 74),Z2403,Z2403⟩,⟨(R u128 (R u126 Z3301 126) 128),(R Z7754 u28 28),(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),Z3575,(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,⟨(R u84 Z999 84),Z5308,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1899,Z5800,Z1899,Z1899⟩,⟨Z2619,(R Z7253 u28 28),Z2619,Z2619⟩⟩,⟨⟨(R u65 Z431 65),Z3800,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1161 71),Z5406,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2072,Z6766,Z2072,Z2072⟩,⟨Z2833,(R Z7452 u28 28),Z2833,Z2833⟩⟩,⟨⟨(R Z624 u5 5),(R (R Z4814 u36 36) u100 100),(R Z624 u5 5),(R Z624 u5 5)⟩,⟨Z1378,Z5563,Z1378,Z1378⟩,⟨Z2237,(R Z6898 u74 74),Z2237,Z2237⟩,⟨(R u57 Z3029 57),Z7638,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z797,(R (R (R (R Z4979 u32 32) u36 36) u96 96) u100 100),Z797,Z797⟩,⟨(R Z1604 u96 96),(R (R Z5650 u32 32) u96 96),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2434,(R (R Z7072 u28 28) u74 74),Z2434,Z2434⟩,⟨Z3341,Z7774,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z292,Z3645,Z292,Z292⟩,⟨(R u84 Z1015 84),(R (R Z5342 u32 32) u96 96),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1931,Z5840,Z1931,Z1931⟩,⟨Z2655,Z7289,Z2655,Z2655⟩⟩,⟨⟨(R Z517 u3 3),Z3833,(R Z517 u3 3),(R Z517 u3 3)⟩,⟨(R u84 Z1209 84),(R (R Z5435 u32 32) u96 96),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2115 121),(R Z6808 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2863,Z7485,Z2863,Z2863⟩⟩,⟨⟨Z653,(R (R Z4843 u36 36) u100 100),Z653,Z653⟩,⟨(R u84 Z1429 84),(R (R Z5600 u32 32) u96 96),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2264 u36 36),Z6948,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3069,(R Z7691 u28 28),Z3069,Z3069⟩⟩,⟨⟨(R u65 Z847 65),Z5015,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1703 65),(R (R Z5672 u36 36) u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2459,(R Z7127 u74 74),Z2459,Z2459⟩,⟨Z3388,Z7817,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3471,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z899,(R (R Z5223 u36 36) u100 100),Z899,Z899⟩,⟨(R Z1764 u100 100),(R (R Z5695 u36 36) u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u57 Z2518 57),(R Z7172 u74 74),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z337 7),Z3708,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1060,Z5374,Z1060,Z1060⟩,⟨(R u7 Z1993 7),Z6719,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u84 Z2696 84),(R Z7360 u28 28),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨Z550,Z3883,Z550,Z550⟩,⟨Z1282,Z5505,Z1282,Z1282⟩,⟨(R (R (R Z2187 u74 74) u110 110) u122 122),Z6857,(R (R (R Z2187 u74 74) u110 110) u122 122),(R (R (R Z2187 u74 74) u110 110) u122 122)⟩,⟨(R u128 Z2909 128),Z7556,(R u128 Z2909 128),(R u128 Z2909 128)⟩⟩,⟨⟨(R u7 Z719 7),Z4882,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5622 u32 32) u96 96),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2321 u61 61),(R Z6999 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u128 Z3244 128),(R Z7737 u28 28),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3522,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z942 u3 3) u20 20) u23 23),(R (R Z5252 u36 36) u100 100),(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨(R (R Z1815 u67 67) u100 100),Z5760,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7225,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z369 71),Z3759,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1088,Z5393,Z1088,Z1088⟩,⟨Z2032,Z6748,Z2032,Z2032⟩,⟨Z2761,Z7419,Z2761,Z2761⟩⟩,⟨⟨Z591,Z4782,Z591,Z591⟩,⟨Z1360,(R (R Z5525 u36 36) u100 100),Z1360,Z1360⟩,⟨Z2222,(R Z6886 u74 74),Z2222,Z2222⟩,⟨(R u121 Z2955 121),Z7606,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z765,Z4946,Z765,Z765⟩,⟨(R Z1579 u23 23),(R (R Z5638 u32 32) u96 96),(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨Z2411,(R Z7042 u74 74),Z2411,Z2411⟩,⟨Z3317,(R Z7758 u28 28),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3606,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u84 Z1003 84),Z5319,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1905,Z5816,Z1905,Z1905⟩,⟨Z2626,Z7261,Z2626,Z2626⟩⟩,⟨⟨Z456,Z3806,Z456,Z456⟩,⟨(R u71 Z1169 71),Z5412,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2079 u100 100),Z6774,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R Z2848 u23 23),Z7464,(R Z2848 u23 23),(R Z2848 u23 23)⟩⟩,⟨⟨Z629,(R (R Z4829 u32 32) u96 96),Z629,Z629⟩,⟨Z1386,(R (R (R (R Z5587 u32 32) u36 36) u96 96) u100 100),Z1386,Z1386⟩,⟨Z2241,Z6905,Z2241,Z2241⟩,⟨(R u57 Z3033 57),(R Z7648 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z806,(R (R Z4983 u32 32) u96 96),Z806,Z806⟩,⟨(R u1 Z1666 1),(R (R Z5656 u36 36) u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2440,(R Z7079 u74 74),Z2440,Z2440⟩,⟨Z3355,Z7783,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3661,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u84 Z1019 84),(R (R Z5346 u32 32) u96 96),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1951,Z5849,Z1951,Z1951⟩,⟨Z2659,Z7314,Z2659,Z2659⟩⟩,⟨⟨Z523,Z3840,Z523,Z523⟩,⟨(R u84 Z1221 84),(R (R Z5439 u32 32) u96 96),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u121 Z2123 121),Z6823,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2868,Z7508,Z2868,Z2868⟩⟩,⟨⟨(R u30 Z660 30),(R (R Z4847 u36 36) u100 100),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1436,(R (R Z5606 u32 32) u96 96),Z1436,Z1436⟩,⟨Z2275,(R Z6961 u28 28),Z2275,Z2275⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7695 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z854 65),Z5019,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1717,(R (R Z5677 u36 36) u100 100),Z1717,Z1717⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z7134 u28 28) u74 74),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3415,Z7844,Z3415,Z3415⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3425,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z883,(R (R Z5196 u36 36) u100 100),Z883,Z883⟩,⟨Z1743,(R (R Z5682 u36 36) u100 100),Z1743,Z1743⟩,⟨Z2487,(R Z7152 u74 74),Z2487,Z2487⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u23 23),Z3671,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u23 23),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u23 23)⟩,⟨Z1032,(R (R Z5351 u32 32) u96 96),Z1032,Z1032⟩,⟨(R Z1973 u118 118),Z5864,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2664,Z7331,Z2664,Z2664⟩⟩,⟨⟨Z532,Z3860,Z532,Z532⟩,⟨(R u57 Z1239 57),(R (R Z5444 u36 36) u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2136,Z6838,Z2136,Z2136⟩,⟨Z2875,(R Z7528 u28 28),Z2875,Z2875⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z4864,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨(R u30 Z1455 30),(R (R Z5611 u32 32) u96 96),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R Z2290 u100 100),(R Z6982 u28 28),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨(R u128 Z3116 128),Z7710,(R u128 Z3116 128),(R u128 Z3116 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3493,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z905 84),(R (R Z5239 u32 32) u96 96),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1782,(R (R Z5700 u36 36) u100 100),Z1782,Z1782⟩,⟨(R u121 Z2542 121),(R Z7192 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z342 7),Z3719,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1073 u69 69),Z5379,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u71 Z2010 71),(R Z6731 u74 74),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2713 u100 100),Z7377,(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨Z559,(R (R Z4738 u32 32) u96 96),Z559,Z559⟩,⟨Z1316,(R (R Z5514 u32 32) u96 96),Z1316,Z1316⟩,⟨Z2198,Z6870,Z2198,Z2198⟩,⟨Z2914,Z7583,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z733 71),Z4921,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5627 u32 32) u96 96),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7016,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3255,(R Z7745 u28 28),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z3548,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,⟨(R u84 Z948 84),Z5277,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1879,Z5790,Z1879,Z1879⟩,⟨Z2602,Z7240,Z2602,Z2602⟩⟩,⟨⟨(R u1 Z392 1),Z3776,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1114,Z5398,Z1114,Z1114⟩,⟨(R Z2052 u36 36),(R Z6754 u28 28),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7440,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R Z596 u74 74),Z4795,(R Z596 u74 74),(R Z596 u74 74)⟩,⟨Z1370,(R (R Z5530 u36 36) u100 100),Z1370,Z1370⟩,⟨Z2228,(R (R Z6891 u28 28) u74 74),Z2228,Z2228⟩,⟨(R u121 Z2963 121),Z7618,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z779 u32 32),Z4951,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1595,(R (R Z5643 u32 32) u96 96),Z1595,Z1595⟩,⟨Z2426,(R Z7049 u74 74),Z2426,Z2426⟩,⟨Z3322,(R Z7763 u28 28),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z285,Z3613,Z285,Z285⟩,⟨(R u84 Z1008 84),(R (R Z5328 u36 36) u100 100),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1920 u69 69),Z5825,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2643,Z7278,Z2643,Z2643⟩⟩,⟨⟨Z493,Z3823,Z493,Z493⟩,⟨Z1177,(R (R Z5418 u32 32) u96 96),Z1177,Z1177⟩,⟨(R u57 Z2086 57),Z6789,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2853,Z7475,Z2853,Z2853⟩⟩,⟨⟨Z644,(R (R Z4835 u32 32) u96 96),Z644,Z644⟩,⟨Z1391,(R (R (R (R Z5592 u32 32) u36 36) u96 96) u100 100),Z1391,Z1391⟩,⟨Z2248,Z6920,Z2248,Z2248⟩,⟨(R u121 Z3048 121),Z7667,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z811,(R (R Z4988 u32 32) u96 96),Z811,Z811⟩,⟨(R u65 Z1689 65),(R (R Z5664 u36 36) u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2448,(R Z7101 u74 74),Z2448,Z2448⟩,⟨Z3375,Z7801,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3441,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z888 u20 20),Z5204,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1756,(R (R Z5687 u36 36) u100 100),Z1756,Z1756⟩,⟨Z2498,(R Z7161 u74 74),Z2498,Z2498⟩⟩,⟨⟨(R u71 Z330 71),Z3677,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1049 u5 5) u23 23),(R (R Z5358 u36 36) u100 100),(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨Z1977,Z5869,Z1977,Z1977⟩,⟨Z2668,Z7347,Z2668,Z2668⟩⟩,⟨⟨(R Z541 u67 67),Z3864,(R Z541 u67 67),(R Z541 u67 67)⟩,⟨(R u121 Z1270 121),(R (R Z5451 u36 36) u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6844 u28 28),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z2884,Z7537,Z2884,Z2884⟩⟩,⟨⟨(R (R (R Z704 u74 74) u94 94) u110 110),Z4868,(R (R (R Z704 u74 74) u94 94) u110 110),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,⟨(R Z1473 u61 61),(R (R Z5615 u32 32) u96 96),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2294 u100 100),Z6988,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3231,Z7720,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3501,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z909,(R (R Z5243 u32 32) u96 96),Z909,Z909⟩,⟨(R (R Z1790 u3 3) u36 36),(R (R Z5704 u36 36) u100 100),(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,⟨(R u121 Z2550 121),Z7200,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z362 71),Z3735,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1077,Z5385,Z1077,Z1077⟩,⟨(R u71 Z2018 71),(R Z6737 u74 74),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2738,Z7386,Z2738,Z2738⟩⟩,⟨⟨Z578,Z4747,Z578,Z578⟩,⟨(R (R (R Z1339 u74 74) u94 94) u122 122),(R (R Z5518 u32 32) u96 96),(R (R (R Z1339 u74 74) u94 94) u122 122),(R (R (R Z1339 u74 74) u94 94) u122 122)⟩,⟨Z2210,Z6876,Z2210,Z2210⟩,⟨(R Z2927 u118 118),(R Z7592 u28 28),(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨(R u71 Z742 71),Z4937,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1553,(R (R Z5631 u32 32) u96 96),Z1553,Z1553⟩,⟨(R Z2347 u125 125),Z7026,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R u128 (R u126 Z3291 126) 128),(R Z7750 u28 28),(R u128 (R u126 Z3291 126) 128),(R u128 (R u126 Z3291 126) 128)⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u20 20) u36 36),Z3566,(R (R (R Z166 u3 3) u20 20) u36 36),(R (R (R Z166 u3 3) u20 20) u36 36)⟩,⟨(R Z969 u67 67),Z5288,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R Z1894 u5 5),Z5796,(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7246,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u65 Z427 65),Z3786,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5402,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2058,Z6760,Z2058,Z2058⟩,⟨Z2827,(R Z7449 u28 28),Z2827,Z2827⟩⟩,⟨⟨Z615,(R (R Z4800 u32 32) u96 96),Z615,Z615⟩,⟨Z1375,Z5544,Z1375,Z1375⟩,⟨Z2234,(R Z6895 u74 74),Z2234,Z2234⟩,⟨(R u57 Z3020 57),Z7622,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z785,Z4972,Z785,Z785⟩,⟨(R Z1601 u96 96),(R (R Z5647 u32 32) u96 96),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2431,(R Z7062 u74 74),Z2431,Z2431⟩,⟨Z3335,(R Z7767 u28 28),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z289,Z3641,Z289,Z289⟩,⟨(R u84 Z1012 84),Z5336,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1924,Z5834,Z1924,Z1924⟩,⟨Z2649,Z7282,Z2649,Z2649⟩⟩,⟨⟨Z512,Z3827,Z512,Z512⟩,⟨(R (R Z1205 u20 20) u23 23),(R (R Z5432 u32 32) u96 96),(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,⟨(R u57 Z2099 57),Z6802,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2857,Z7481,Z2857,Z2857⟩⟩,⟨⟨(R Z650 u69 69),(R (R Z4839 u36 36) u100 100),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1423,(R (R (R (R Z5596 u32 32) u36 36) u96 96) u100 100),Z1423,Z1423⟩,⟨Z2255,Z6931,Z2255,Z2255⟩,⟨(R u121 Z3058 121),Z7676,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4997 u36 36) u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1698 65),(R (R Z5669 u36 36) u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2452,(R Z7117 u74 74),Z2452,Z2452⟩,⟨Z3384,Z7810,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3447,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z894 84),Z5216,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1760 u100 100),(R (R Z5692 u36 36) u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2507,(R Z7166 u74 74),Z2507,Z2507⟩⟩,⟨⟨Z334,Z3694,Z334,Z334⟩,⟨Z1054,(R (R Z5362 u36 36) u100 100),Z1054,Z1054⟩,⟨(R u7 Z1987 7),Z6714,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2691 u20 20) u36 36),(R Z7357 u28 28),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨Z546,Z3880,Z546,Z546⟩,⟨(R u121 Z1277 121),Z5480,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2164,Z6850,Z2164,Z2164⟩,⟨(R (R Z2899 u54 54) u64 64),Z7552,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z713 7),Z4878,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1490,(R (R Z5619 u32 32) u96 96),Z1490,Z1490⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6996 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7732,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3517,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R (R Z5247 u36 36) u100 100),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨Z1808,Z5753,Z1808,Z1808⟩,⟨Z2570,Z7216,Z2570,Z2570⟩⟩,⟨⟨(R u71 Z366 71),Z3754,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1082,Z5390,Z1082,Z1082⟩,⟨(R u71 Z2023 71),(R Z6744 u74 74),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7405,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z582,Z4768,Z582,Z582⟩,⟨Z1355,(R (R Z5522 u36 36) u100 100),Z1355,Z1355⟩,⟨Z2217,Z6883,Z2217,Z2217⟩,⟨(R u57 Z2946 57),Z7599,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z749 71),Z4942,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1574 u23 23) u32 32),(R (R Z5635 u32 32) u96 96),(R (R Z1574 u23 23) u32 32),(R (R Z1574 u23 23) u32 32)⟩,⟨Z2404,(R Z7039 u74 74),Z2404,Z2404⟩,⟨(R u128 (R u126 Z3302 126) 128),(R Z7755 u28 28),(R u128 (R u126 Z3302 126) 128),(R u128 (R u126 Z3302 126) 128)⟩⟩⟩,⟨⟨⟨Z247,Z3579,Z247,Z247⟩,⟨(R u84 Z1000 84),(R (R Z5314 u32 32) u96 96),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1900,Z5806,Z1900,Z1900⟩,⟨Z2620,(R Z7254 u28 28),Z2620,Z2620⟩⟩,⟨⟨(R Z436 u74 74),Z3801,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u71 Z1163 71),Z5407,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2076,Z6767,Z2076,Z2076⟩,⟨Z2836,Z7455,Z2836,Z2836⟩⟩,⟨⟨(R Z625 u5 5),(R (R (R (R Z4826 u32 32) u36 36) u96 96) u100 100),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨Z1381,Z5578,Z1381,Z1381⟩,⟨Z2238,(R Z6899 u74 74),Z2238,Z2238⟩,⟨(R u57 Z3030 57),Z7639,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z799,(R (R Z4980 u32 32) u96 96),Z799,Z799⟩,⟨Z1605,(R (R Z5651 u32 32) u96 96),Z1605,Z1605⟩,⟨Z2435,(R Z7076 u74 74),Z2435,Z2435⟩,⟨Z3351,Z7776,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z293,Z3647,Z293,Z293⟩,⟨(R u84 Z1016 84),(R (R Z5343 u32 32) u96 96),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1937,Z5841,Z1937,Z1937⟩,⟨Z2656,Z7292,Z2656,Z2656⟩⟩,⟨⟨(R Z518 u3 3),Z3835,(R Z518 u3 3),(R Z518 u3 3)⟩,⟨Z1212,(R (R Z5436 u32 32) u96 96),Z1212,Z1212⟩,⟨(R u121 Z2117 121),Z6812,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2864,Z7495,Z2864,Z2864⟩⟩,⟨⟨Z654,(R (R Z4844 u36 36) u100 100),Z654,Z654⟩,⟨Z1430,(R (R Z5601 u32 32) u96 96),Z1430,Z1430⟩,⟨Z2269,Z6953,Z2269,Z2269⟩,⟨Z3071,(R Z7692 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z849 65),Z5016,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1704 65),(R (R Z5673 u36 36) u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2461,(R (R Z7131 u28 28) u74 74),Z2461,Z2461⟩,⟨Z3390,Z7820,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3472,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u84 Z901 84),(R (R (R (R Z5235 u32 32) u36 36) u96 96) u100 100),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1765,(R (R Z5696 u36 36) u100 100),Z1765,Z1765⟩,⟨(R u57 Z2521 57),Z7176,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z338 7),Z3710,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1064,Z5375,Z1064,Z1064⟩,⟨(R u7 Z1995 7),Z6720,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u84 Z2699 84),Z7364,(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨Z551,Z3884,Z551,Z551⟩,⟨Z1288,(R (R (R (R Z5509 u32 32) u36 36) u96 96) u100 100),Z1288,Z1288⟩,⟨(R (R (R Z2188 u74 74) u110 110) u122 122),Z6859,(R (R (R Z2188 u74 74) u110 110) u122 122),(R (R (R Z2188 u74 74) u110 110) u122 122)⟩,⟨Z2910,Z7572,Z2910,Z2910⟩⟩,⟨⟨(R u7 Z720 7),Z4888,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5623 u32 32) u96 96),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2332,(R Z7000 u28 28),Z2332,Z2332⟩,⟨(R u128 Z3245 128),(R Z7739 u28 28),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3524,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z943 u3 3) u23 23),(R (R Z5253 u36 36) u100 100),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨(R (R Z1816 u67 67) u100 100),Z5761,(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7227,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z370 71),Z3760,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u30 Z1090 30),Z5394,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2033,Z6750,Z2033,Z2033⟩,⟨Z2764,(R Z7424 u28 28),Z2764,Z2764⟩⟩,⟨⟨Z592,(R (R Z4786 u32 32) u96 96),Z592,Z592⟩,⟨Z1361,(R (R Z5526 u36 36) u100 100),Z1361,Z1361⟩,⟨Z2223,(R Z6887 u74 74),Z2223,Z2223⟩,⟨(R u121 Z2956 121),Z7608,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z769,Z4947,Z769,Z769⟩,⟨Z1590,(R (R Z5639 u32 32) u96 96),Z1590,Z1590⟩,⟨Z2412,(R (R Z7043 u28 28) u74 74),Z2412,Z2412⟩,⟨Z3318,(R Z7759 u28 28),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3608,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u84 Z1004 84),Z5320,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1909,Z5817,Z1909,Z1909⟩,⟨Z2632,Z7266,Z2632,Z2632⟩⟩,⟨⟨Z459,Z3808,Z459,Z459⟩,⟨(R u71 Z1171 71),Z5413,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2080,Z6778,Z2080,Z2080⟩,⟨(R Z2849 u23 23),Z7465,(R Z2849 u23 23),(R Z2849 u23 23)⟩⟩,⟨⟨Z631,(R (R Z4830 u32 32) u96 96),Z631,Z631⟩,⟨Z1387,(R (R (R (R Z5588 u32 32) u36 36) u96 96) u100 100),Z1387,Z1387⟩,⟨Z2242,Z6906,Z2242,Z2242⟩,⟨(R u57 Z3034 57),(R Z7650 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z807 u96 96),(R (R Z4984 u32 32) u96 96),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u1 Z1672 1),(R (R Z5657 u36 36) u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2441,(R Z7080 u74 74),Z2441,Z2441⟩,⟨Z3357,Z7784,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3663,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u84 Z1020 84),(R (R Z5347 u32 32) u96 96),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1954,Z5851,Z1954,Z1954⟩,⟨Z2660,Z7319,Z2660,Z2660⟩⟩,⟨⟨Z525,Z3841,Z525,Z525⟩,⟨Z1224,(R (R Z5440 u32 32) u96 96),Z1224,Z1224⟩,⟨(R u121 Z2125 121),Z6824,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2869,Z7516,Z2869,Z2869⟩⟩,⟨⟨Z663,(R (R Z4848 u36 36) u100 100),Z663,Z663⟩,⟨(R u84 Z1440 84),(R (R Z5607 u32 32) u96 96),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2278,Z6965,Z2278,Z2278⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7699,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z856 65),Z5020,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1720,(R (R Z5678 u36 36) u100 100),Z1720,Z1720⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z7135 u28 28) u74 74),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3417,Z7848,Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3427,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z885 u20 20),Z5198,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1744,(R (R Z5684 u36 36) u100 100),Z1744,Z1744⟩,⟨Z2489,(R Z7158 u74 74),Z2489,Z2489⟩⟩,⟨⟨(R u71 Z320 71),Z3672,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1044 u5 5) u23 23),(R (R Z5353 u36 36) u100 100),(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5865,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2665,Z7337,Z2665,Z2665⟩⟩,⟨⟨Z535,Z3861,Z535,Z535⟩,⟨(R u57 Z1248 57),(R (R Z5446 u36 36) u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2140,(R Z6841 u28 28),Z2140,Z2140⟩,⟨Z2876,(R Z7529 u28 28),Z2876,Z2876⟩⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),Z4865,(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,⟨Z1458,(R (R Z5612 u32 32) u96 96),Z1458,Z1458⟩,⟨Z2291,Z6984,Z2291,Z2291⟩,⟨Z3117,Z7712,Z3117,Z3117⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3495,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z906 84),(R (R Z5240 u32 32) u96 96),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1787 u3 3) u36 36),(R (R Z5701 u36 36) u100 100),(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,⟨(R u121 Z2544 121),Z7196,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z343 7),Z3722,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1074 u69 69),Z5380,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u71 Z2012 71),(R Z6732 u74 74),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2719,Z7383,Z2719,Z2719⟩⟩,⟨⟨Z561,(R (R Z4739 u36 36) u100 100),Z561,Z561⟩,⟨(R (R Z1336 u94 94) u122 122),(R (R Z5515 u32 32) u96 96),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2200,Z6871,Z2200,Z2200⟩,⟨(R u128 Z2921 128),Z7584,(R u128 Z2921 128),(R u128 Z2921 128)⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4924 u32 32) u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5628 u32 32) u96 96),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7022,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3256,(R Z7746 u28 28),Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),Z3550,(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,⟨(R u84 Z950 84),Z5279,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1885,Z5791,Z1885,Z1885⟩,⟨(R (R Z2607 u118 118) u122 122),Z7242,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩⟩,⟨⟨(R u1 Z398 1),Z3778,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1123 u94 94),Z5399,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2053 u36 36),Z6756,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R Z2771 u125 125),Z7443,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R Z598 u74 74),Z4796,(R Z598 u74 74),(R Z598 u74 74)⟩,⟨Z1372,(R (R Z5531 u36 36) u100 100),Z1372,Z1372⟩,⟨Z2230,(R Z6892 u74 74),Z2230,Z2230⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7619,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z780,(R (R Z4953 u32 32) u96 96),Z780,Z780⟩,⟨Z1597,(R (R Z5644 u32 32) u96 96),Z1597,Z1597⟩,⟨Z2427,(R Z7051 u74 74),Z2427,Z2427⟩,⟨Z3323,(R Z7764 u28 28),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z286,Z3627,Z286,Z286⟩,⟨(R u84 Z1009 84),Z5330,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R Z1921 u69 69),Z5827,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2645,Z7279,Z2645,Z2645⟩⟩,⟨⟨Z499,Z3824,Z499,Z499⟩,⟨Z1182,(R (R Z5419 u36 36) u100 100),Z1182,Z1182⟩,⟨(R u57 Z2089 57),Z6791,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2854,Z7476,Z2854,Z2854⟩⟩,⟨⟨(R Z646 u69 69),(R (R Z4836 u32 32) u96 96),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1392,(R (R (R (R Z5593 u32 32) u36 36) u96 96) u100 100),Z1392,Z1392⟩,⟨Z2249,Z6921,Z2249,Z2249⟩,⟨(R u121 Z3055 121),Z7673,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4989 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1692 65),(R (R Z5665 u36 36) u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2449,(R Z7103 u74 74),Z2449,Z2449⟩,⟨Z3376,Z7806,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3443,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R Z890 u20 20),Z5205,(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1757,(R (R Z5689 u36 36) u100 100),Z1757,Z1757⟩,⟨(R u128 Z2499 128),(R Z7162 u74 74),(R u128 Z2499 128),(R u128 Z2499 128)⟩⟩,⟨⟨(R u71 Z331 71),Z3689,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1050,(R (R Z5359 u36 36) u100 100),Z1050,Z1050⟩,⟨(R u7 Z1981 7),Z5871,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2671,Z7348,Z2671,Z2671⟩⟩,⟨⟨(R Z543 u67 67),Z3866,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u121 Z1271 121),(R (R Z5452 u36 36) u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6845 u28 28),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z2885,Z7538,Z2885,Z2885⟩⟩,⟨⟨Z705,Z4869,Z705,Z705⟩,⟨Z1484,(R (R Z5616 u32 32) u96 96),Z1484,Z1484⟩,⟨Z2295,Z6991,Z2295,Z2295⟩,⟨(R (R Z3232 u61 61) u64 64),Z7721,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3503,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z910,(R (R Z5244 u32 32) u96 96),Z910,Z910⟩,⟨(R Z1791 u3 3),(R (R Z5705 u36 36) u100 100),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R u121 Z2551 121),Z7202,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z363 71),Z3737,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u30 Z1078 30),Z5387,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u71 Z2019 71),(R (R Z6738 u28 28) u74 74),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7387,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z579,Z4748,Z579,Z579⟩,⟨(R (R (R Z1340 u74 74) u94 94) u122 122),(R (R Z5519 u32 32) u96 96),(R (R (R Z1340 u74 74) u94 94) u122 122),(R (R (R Z1340 u74 74) u94 94) u122 122)⟩,⟨Z2212,Z6877,Z2212,Z2212⟩,⟨(R u57 Z2939 57),(R Z7593 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4939 u32 32) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1565,(R (R Z5632 u32 32) u96 96),Z1565,Z1565⟩,⟨Z2401,Z7032,Z2401,Z2401⟩,⟨(R u128 (R u126 Z3292 126) 128),(R Z7751 u28 28),(R u128 (R u126 Z3292 126) 128),(R u128 (R u126 Z3292 126) 128)⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3572,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z997 84),Z5289,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1895 u5 5),Z5797,(R Z1895 u5 5),(R Z1895 u5 5)⟩,⟨(R (R Z2612 u118 118) u122 122),(R Z7251 u28 28),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩⟩,⟨⟨(R u65 Z428 65),Z3789,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5404,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2059,Z6762,Z2059,Z2059⟩,⟨Z2830,(R Z7450 u28 28),Z2830,Z2830⟩⟩,⟨⟨(R Z620 u5 5),Z4811,(R Z620 u5 5),(R Z620 u5 5)⟩,⟨Z1376,Z5548,Z1376,Z1376⟩,⟨Z2235,(R Z6896 u74 74),Z2235,Z2235⟩,⟨(R u57 Z3021 57),Z7629,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z788,Z4973,Z788,Z788⟩,⟨(R Z1602 u96 96),(R (R Z5648 u32 32) u96 96),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2432,(R Z7068 u74 74),Z2432,Z2432⟩,⟨Z3337,(R Z7768 u28 28),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z290,Z3642,Z290,Z290⟩,⟨(R u84 Z1013 84),(R (R (R (R Z5340 u32 32) u36 36) u96 96) u100 100),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1925,Z5836,Z1925,Z1925⟩,⟨Z2651,Z7283,Z2651,Z2651⟩⟩,⟨⟨(R Z514 u3 3),Z3829,(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R (R Z1206 u23 23) u32 32),(R (R Z5433 u32 32) u96 96),(R (R Z1206 u23 23) u32 32),(R (R Z1206 u23 23) u32 32)⟩,⟨(R u57 Z2100 57),Z6805,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2858,Z7482,Z2858,Z2858⟩⟩,⟨⟨(R Z651 u69 69),(R (R Z4840 u36 36) u100 100),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1424,(R (R (R (R Z5597 u32 32) u36 36) u96 96) u100 100),Z1424,Z1424⟩,⟨Z2258,(R Z6936 u28 28),Z2258,Z2258⟩,⟨(R u121 Z3059 121),Z7677,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4999 u36 36) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1700 65),(R (R Z5670 u36 36) u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2453,(R Z7122 u74 74),Z2453,Z2453⟩,⟨Z3385,Z7812,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3469,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z895,Z5219,Z895,Z895⟩,⟨(R Z1761 u100 100),(R (R Z5693 u36 36) u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u57 Z2509 57),(R Z7167 u74 74),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z335 7),Z3696,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1056,Z5363,Z1056,Z1056⟩,⟨(R u7 Z1990 7),Z6715,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2693,(R Z7358 u28 28),Z2693,Z2693⟩⟩,⟨⟨Z547,Z3881,Z547,Z547⟩,⟨(R u121 Z1279 121),Z5487,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2183 u110 110) u122 122),Z6852,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7553,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z714 7),Z4879,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5620 u32 32) u96 96),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6997 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R u128 Z3242 128),(R Z7735 u28 28),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3519,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R (R Z5248 u36 36) u100 100),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨(R (R Z1813 u67 67) u100 100),Z5754,(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,⟨Z2576,Z7221,Z2576,Z2576⟩⟩,⟨⟨(R u71 Z367 71),Z3756,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u30 Z1084 30),Z5391,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2024,(R Z6746 u74 74),Z2024,Z2024⟩,⟨Z2757,Z7407,Z2757,Z2757⟩⟩,⟨⟨Z589,(R (R Z4771 u32 32) u96 96),Z589,Z589⟩,⟨Z1358,(R (R Z5523 u36 36) u100 100),Z1358,Z1358⟩,⟨Z2219,(R Z6884 u74 74),Z2219,Z2219⟩,⟨(R u57 Z2947 57),Z7601,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z751 71),Z4943,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1577 u23 23) u32 32),(R (R Z5636 u32 32) u96 96),(R (R Z1577 u23 23) u32 32),(R (R Z1577 u23 23) u32 32)⟩,⟨Z2407,(R Z7040 u74 74),Z2407,Z2407⟩,⟨(R u128 (R u126 Z3304 126) 128),(R Z7756 u28 28),(R u128 (R u126 Z3304 126) 128),(R u128 (R u126 Z3304 126) 128)⟩⟩⟩,⟨⟨⟨Z263,Z3591,Z263,Z263⟩,⟨(R u84 Z1001 84),Z5317,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1902,Z5810,Z1902,Z1902⟩,⟨Z2622,(R Z7255 u28 28),Z2622,Z2622⟩⟩,⟨⟨Z452,Z3803,Z452,Z452⟩,⟨(R u71 Z1165 71),Z5409,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2077 u100 100),Z6768,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z2839,Z7457,Z2839,Z2839⟩⟩,⟨⟨Z626,(R (R Z4827 u32 32) u96 96),Z626,Z626⟩,⟨Z1384,Z5580,Z1384,Z1384⟩,⟨Z2239,(R Z6900 u74 74),Z2239,Z2239⟩,⟨(R u57 Z3031 57),(R Z7646 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z802,(R (R Z4981 u32 32) u96 96),Z802,Z802⟩,⟨Z1659,(R (R Z5652 u32 32) u96 96),Z1659,Z1659⟩,⟨Z2438,(R Z7077 u74 74),Z2438,Z2438⟩,⟨Z3352,Z7778,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3649,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u84 Z1017 84),(R (R Z5344 u32 32) u96 96),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5842,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2657,(R Z7297 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R Z519 u3 3),Z3837,(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R u84 Z1215 84),(R (R Z5437 u32 32) u96 96),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u121 Z2119 121),Z6813,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2865,Z7497,Z2865,Z2865⟩⟩,⟨⟨(R u30 Z655 30),(R (R Z4845 u36 36) u100 100),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u84 Z1434 84),(R (R Z5602 u32 32) u96 96),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2271,Z6955,Z2271,Z2271⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7693 u28 28),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z851 65),Z5017,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1706,(R (R Z5675 u36 36) u100 100),Z1706,Z1706⟩,⟨Z2463,(R (R Z7132 u28 28) u74 74),Z2463,Z2463⟩,⟨Z3412,Z7837,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3488,Z35,Z35⟩,⟨(R u84 Z902 84),(R (R Z5236 u32 32) u96 96),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1776,(R (R Z5697 u36 36) u100 100),Z1776,Z1776⟩,⟨(R u121 Z2535 121),Z7177,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z339 7),Z3712,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1067,Z5376,Z1067,Z1067⟩,⟨(R u7 Z1996 7),Z6725,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u84 Z2701 84),Z7366,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z553,Z3885,Z553,Z553⟩,⟨Z1296,(R (R Z5510 u32 32) u96 96),Z1296,Z1296⟩,⟨Z2189,Z6863,Z2189,Z2189⟩,⟨Z2911,Z7574,Z2911,Z2911⟩⟩,⟨⟨(R u7 Z722 7),Z4891,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z5624 u32 32) u96 96),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2334,Z7003,Z2334,Z2334⟩,⟨(R u128 Z3246 128),(R Z7742 u28 28),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3545,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z944 84),(R (R Z5254 u36 36) u100 100),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1817 u67 67),Z5767,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7232,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨Z386,Z3762,Z386,Z386⟩,⟨Z1103,Z5395,Z1103,Z1103⟩,⟨Z2038,Z6751,Z2038,Z2038⟩,⟨(R (R Z2766 u118 118) u125 125),Z7428,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R Z593 u74 74),(R (R Z4787 u36 36) u100 100),(R Z593 u74 74),(R Z593 u74 74)⟩,⟨(R Z1363 u28 28),(R (R Z5527 u36 36) u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2224,(R Z6888 u74 74),Z2224,Z2224⟩,⟨(R u121 Z2957 121),Z7610,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z771,Z4948,Z771,Z771⟩,⟨Z1591,(R (R Z5640 u32 32) u96 96),Z1591,Z1591⟩,⟨Z2413,(R Z7045 u74 74),Z2413,Z2413⟩,⟨Z3319,(R Z7760 u28 28),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3609,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u84 Z1005 84),Z5321,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1911,Z5818,Z1911,Z1911⟩,⟨Z2634,Z7268,Z2634,Z2634⟩⟩,⟨⟨Z461,Z3818,Z461,Z461⟩,⟨(R u71 Z1172 71),Z5414,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2081 u100 100),(R Z6783 u28 28),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R Z2850 u23 23),Z7466,(R Z2850 u23 23),(R Z2850 u23 23)⟩⟩,⟨⟨Z632,(R (R Z4832 u32 32) u96 96),Z632,Z632⟩,⟨Z1388,(R (R (R (R Z5589 u32 32) u36 36) u96 96) u100 100),Z1388,Z1388⟩,⟨Z2243,Z6911,Z2243,Z2243⟩,⟨(R u121 Z3045 121),Z7654,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z808 u96 96),(R (R Z4985 u32 32) u96 96),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u1 Z1675 1),(R (R Z5660 u36 36) u100 100),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2443,(R Z7089 u74 74),Z2443,Z2443⟩,⟨Z3359,Z7785,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3665,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1021 84),(R (R Z5348 u32 32) u96 96),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1957,Z5852,Z1957,Z1957⟩,⟨Z2661,Z7321,Z2661,Z2661⟩⟩,⟨⟨Z526,Z3854,Z526,Z526⟩,⟨(R u84 Z1227 84),(R (R Z5441 u32 32) u96 96),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u121 Z2126 121),Z6825,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2872,Z7518,Z2872,Z2872⟩⟩,⟨⟨(R u30 Z664 30),Z4857,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R Z1443 u96 96),(R (R Z5608 u32 32) u96 96),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2281,Z6971,Z2281,Z2281⟩,⟨(R u128 Z3102 128),Z7701,(R u128 Z3102 128),(R u128 Z3102 128)⟩⟩,⟨⟨Z859,Z5031,Z859,Z859⟩,⟨Z1729,(R (R Z5679 u36 36) u100 100),Z1729,Z1729⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z7136 u28 28) u74 74),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3420,Z7849,Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3428,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z886 u20 20),Z5200,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1746,(R (R Z5685 u36 36) u100 100),Z1746,Z1746⟩,⟨(R u128 Z2490 128),(R Z7159 u74 74),(R u128 Z2490 128),(R u128 Z2490 128)⟩⟩,⟨⟨(R u71 Z321 71),Z3674,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1046 u5 5) u23 23),(R (R Z5354 u36 36) u100 100),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5866,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2666,Z7338,Z2666,Z2666⟩⟩,⟨⟨Z538,Z3862,Z538,Z538⟩,⟨(R u121 Z1265 121),(R (R Z5448 u36 36) u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2145,(R Z6842 u28 28),Z2145,Z2145⟩,⟨Z2877,Z7533,Z2877,Z2877⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4866,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1461,(R (R Z5613 u32 32) u96 96),Z1461,Z1461⟩,⟨(R Z2292 u100 100),Z6986,(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨(R Z3121 u122 122),Z7718,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3498,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z907,(R (R Z5241 u32 32) u96 96),Z907,Z907⟩,⟨(R (R Z1788 u3 3) u36 36),(R (R Z5702 u36 36) u100 100),(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,⟨(R u121 Z2547 121),Z7197,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z344 7),Z3732,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1075 u69 69),Z5381,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u71 Z2013 71),(R Z6733 u74 74),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2731,Z7384,Z2731,Z2731⟩⟩,⟨⟨Z564,Z4745,Z564,Z564⟩,⟨(R (R (R Z1337 u74 74) u94 94) u122 122),(R (R Z5516 u32 32) u96 96),(R (R (R Z1337 u74 74) u94 94) u122 122),(R (R (R Z1337 u74 74) u94 94) u122 122)⟩,⟨Z2206,Z6872,Z2206,Z2206⟩,⟨(R u128 Z2922 128),Z7587,(R u128 Z2922 128),(R u128 Z2922 128)⟩⟩,⟨⟨(R u71 Z739 71),Z4927,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5629 u32 32) u96 96),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7023,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3257,(R Z7748 u28 28),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u20 20) u36 36),Z3551,(R (R (R Z164 u3 3) u20 20) u36 36),(R (R (R Z164 u3 3) u20 20) u36 36)⟩,⟨(R u84 Z952 84),Z5284,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1888,Z5793,Z1888,Z1888⟩,⟨(R (R Z2608 u118 118) u122 122),Z7243,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩⟩,⟨⟨(R u1 Z405 1),Z3780,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5400,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2054,Z6758,Z2054,Z2054⟩,⟨Z2825,(R Z7447 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z599,Z4797,Z599,Z599⟩,⟨Z1373,Z5532,Z1373,Z1373⟩,⟨Z2232,(R Z6893 u74 74),Z2232,Z2232⟩,⟨Z3018,Z7620,Z3018,Z3018⟩⟩,⟨⟨(R Z782 u32 32),(R (R Z4966 u32 32) u96 96),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1598,(R (R Z5645 u32 32) u96 96),Z1598,Z1598⟩,⟨Z2428,(R Z7052 u74 74),Z2428,Z2428⟩,⟨Z3325,(R Z7765 u28 28),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z287,Z3633,Z287,Z287⟩,⟨(R u84 Z1010 84),Z5333,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1922 u69 69),Z5828,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2646,Z7280,Z2646,Z2646⟩⟩,⟨⟨Z500,Z3825,Z500,Z500⟩,⟨Z1198,Z5427,Z1198,Z1198⟩,⟨(R u57 Z2091 57),Z6800,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2855,Z7477,Z2855,Z2855⟩⟩,⟨⟨(R Z647 u69 69),(R (R Z4837 u32 32) u96 96),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1393,(R (R (R (R Z5594 u32 32) u36 36) u96 96) u100 100),Z1393,Z1393⟩,⟨Z2252,(R Z6922 u28 28),Z2252,Z2252⟩,⟨(R u121 Z3056 121),Z7674,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4990 u32 32) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1694 65),(R (R Z5667 u36 36) u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2450,(R Z7107 u74 74),Z2450,Z2450⟩,⟨Z3378,Z7808,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3445,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z891 84),Z5206,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1758,(R (R Z5690 u36 36) u100 100),Z1758,Z1758⟩,⟨(R u128 Z2500 128),(R Z7163 u74 74),(R u128 Z2500 128),(R u128 Z2500 128)⟩⟩,⟨⟨(R u71 Z332 71),Z3690,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1051,(R (R Z5360 u36 36) u100 100),Z1051,Z1051⟩,⟨(R u7 Z1984 7),Z5872,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2677,Z7352,Z2677,Z2677⟩⟩,⟨⟨(R Z544 u67 67),Z3868,(R Z544 u67 67),(R Z544 u67 67)⟩,⟨(R u121 Z1274 121),(R (R Z5453 u36 36) u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6846 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z2888,Z7540,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z707 7),Z4875,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1485,(R (R Z5617 u32 32) u96 96),Z1485,Z1485⟩,⟨Z2310,(R Z6994 u28 28),Z2310,Z2310⟩,⟨(R (R Z3233 u61 61) u64 64),Z7722,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3505,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z915,(R (R Z5245 u32 32) u96 96),Z915,Z915⟩,⟨Z1803,(R (R Z5706 u36 36) u100 100),Z1803,Z1803⟩,⟨Z2556,Z7209,Z2556,Z2556⟩⟩,⟨⟨(R u71 Z364 71),Z3738,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1079,Z5388,Z1079,Z1079⟩,⟨(R u71 Z2021 71),(R Z6742 u74 74),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7391,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z580,Z4749,Z580,Z580⟩,⟨Z1341,(R (R Z5520 u32 32) u96 96),Z1341,Z1341⟩,⟨Z2213,Z6879,Z2213,Z2213⟩,⟨(R u57 Z2940 57),(R Z7594 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4940 u36 36) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1566,(R (R Z5633 u32 32) u96 96),Z1566,Z1566⟩,⟨Z2402,Z7036,Z2402,Z2402⟩,⟨(R u128 (R u126 Z3293 126) 128),(R Z7752 u28 28),(R u128 (R u126 Z3293 126) 128),(R u128 (R u126 Z3293 126) 128)⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3574,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z998 84),Z5307,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1897 u5 5),Z5799,(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨Z2613,(R Z7252 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u65 Z430 65),Z3799,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1158 71),Z5405,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2071,Z6763,Z2071,Z2071⟩,⟨Z2831,(R Z7451 u28 28),Z2831,Z2831⟩⟩,⟨⟨(R Z621 u5 5),(R (R Z4813 u32 32) u96 96),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1377,Z5559,Z1377,Z1377⟩,⟨Z2236,(R Z6897 u74 74),Z2236,Z2236⟩,⟨(R u57 Z3022 57),Z7637,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z795,Z4975,Z795,Z795⟩,⟨(R Z1603 u96 96),(R (R Z5649 u32 32) u96 96),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2433,(R Z7069 u74 74),Z2433,Z2433⟩,⟨Z3339,Z7770,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z291,Z3644,Z291,Z291⟩,⟨(R u84 Z1014 84),(R (R Z5341 u32 32) u96 96),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1928,Z5837,Z1928,Z1928⟩,⟨Z2652,Z7288,Z2652,Z2652⟩⟩,⟨⟨(R Z515 u3 3),Z3830,(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R (R (R Z1207 u20 20) u23 23) u32 32),(R (R Z5434 u32 32) u96 96),(R (R (R Z1207 u20 20) u23 23) u32 32),(R (R (R Z1207 u20 20) u23 23) u32 32)⟩,⟨(R u121 Z2112 121),Z6807,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2862,Z7484,Z2862,Z2862⟩⟩,⟨⟨Z652,(R (R Z4842 u36 36) u100 100),Z652,Z652⟩,⟨(R u84 Z1428 84),(R (R Z5598 u32 32) u96 96),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2261,Z6940,Z2261,Z2261⟩,⟨(R u121 Z3060 121),Z7687,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5000 u36 36) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1701 65),(R (R Z5671 u36 36) u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2454,(R Z7123 u74 74),Z2454,Z2454⟩,⟨Z3386,Z7815,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3470,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z897,(R (R Z5222 u32 32) u96 96),Z897,Z897⟩,⟨(R Z1762 u100 100),(R (R Z5694 u36 36) u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u57 Z2512 57),(R Z7168 u74 74),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z336 7),Z3707,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1058,Z5365,Z1058,Z1058⟩,⟨(R u7 Z1992 7),Z6718,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2694,(R Z7359 u28 28),Z2694,Z2694⟩⟩,⟨⟨Z548,Z3882,Z548,Z548⟩,⟨(R u121 Z1280 121),Z5502,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2185 u74 74) u110 110) u122 122),Z6855,(R (R (R Z2185 u74 74) u110 110) u122 122),(R (R (R Z2185 u74 74) u110 110) u122 122)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7554,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z716 7),Z4881,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5621 u32 32) u96 96),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6998 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u128 Z3243 128),(R Z7736 u28 28),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3521,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z941 u3 3) u20 20),(R (R Z5250 u36 36) u100 100),(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨(R (R Z1814 u67 67) u100 100),Z5759,(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7222,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z368 71),Z3757,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u30 Z1087 30),Z5392,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2030,(R Z6747 u74 74),Z2030,Z2030⟩,⟨Z2758,Z7417,Z2758,Z2758⟩⟩,⟨⟨Z590,Z4774,Z590,Z590⟩,⟨Z1359,(R (R Z5524 u36 36) u100 100),Z1359,Z1359⟩,⟨Z2220,(R Z6885 u74 74),Z2220,Z2220⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7604,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z758,Z4945,Z758,Z758⟩,⟨(R (R Z1578 u23 23) u32 32),(R (R Z5637 u32 32) u96 96),(R (R Z1578 u23 23) u32 32),(R (R Z1578 u23 23) u32 32)⟩,⟨Z2408,(R Z7041 u74 74),Z2408,Z2408⟩,⟨(R u128 (R Z3315 u96 96) 128),(R Z7757 u28 28),(R u128 (R Z3315 u96 96) 128),(R u128 (R Z3315 u96 96) 128)⟩⟩⟩,⟨⟨⟨Z266,Z3602,Z266,Z266⟩,⟨(R u84 Z1002 84),Z5318,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1903,Z5815,Z1903,Z1903⟩,⟨Z2623,Z7259,Z2623,Z2623⟩⟩,⟨⟨Z453,Z3805,Z453,Z453⟩,⟨(R u71 Z1167 71),Z5410,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2078 u100 100),Z6773,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R Z2847 u23 23),Z7463,(R Z2847 u23 23),(R Z2847 u23 23)⟩⟩,⟨⟨Z628,(R (R Z4828 u32 32) u96 96),Z628,Z628⟩,⟨Z1385,Z5585,Z1385,Z1385⟩,⟨Z2240,Z6904,Z2240,Z2240⟩,⟨(R u57 Z3032 57),(R Z7647 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z805 u96 96),(R (R Z4982 u32 32) u96 96),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u1 Z1663 1),(R (R Z5655 u36 36) u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2439,(R Z7078 u74 74),Z2439,Z2439⟩,⟨Z3353,Z7782,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3651,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u84 Z1018 84),(R (R Z5345 u32 32) u96 96),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5846,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2658,Z7301,Z2658,Z2658⟩⟩,⟨⟨Z522,Z3839,Z522,Z522⟩,⟨(R u84 Z1220 84),(R (R Z5438 u32 32) u96 96),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2121 121),Z6818,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2866,Z7506,Z2866,Z2866⟩⟩,⟨⟨Z657,(R (R Z4846 u36 36) u100 100),Z657,Z657⟩,⟨(R u84 Z1435 84),(R (R Z5603 u32 32) u96 96),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2272,Z6960,Z2272,Z2272⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7694 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z853 65),Z5018,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1712,(R (R Z5676 u36 36) u100 100),Z1712,Z1712⟩,⟨Z2472,(R (R Z7133 u28 28) u74 74),Z2472,Z2472⟩,⟨Z3413,Z7838,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3489,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z903 84),(R (R Z5237 u32 32) u96 96),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1777,(R (R Z5698 u36 36) u100 100),Z1777,Z1777⟩,⟨(R u121 Z2538 121),Z7182,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z340 7),Z3713,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1070 u69 69),Z5377,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u7 Z1997 7),Z6726,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u84 Z2705 84),Z7371,(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨Z555,Z4734,Z555,Z555⟩,⟨(R u30 Z1305 30),(R (R Z5511 u32 32) u96 96),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2194,Z6867,Z2194,Z2194⟩,⟨(R u128 Z2912 128),Z7580,(R u128 Z2912 128),(R u128 Z2912 128)⟩⟩,⟨⟨(R u7 Z723 7),Z4899,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5625 u32 32) u96 96),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2336,Z7010,Z2336,Z2336⟩,⟨(R u128 Z3247 128),(R Z7743 u28 28),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3546,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u84 Z945 84),(R (R Z5255 u36 36) u100 100),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1871,Z5772,Z1871,Z1871⟩,⟨Z2589,Z7233,Z2589,Z2589⟩⟩,⟨⟨Z387,Z3763,Z387,Z387⟩,⟨Z1105,Z5396,Z1105,Z1105⟩,⟨Z2044,Z6752,Z2044,Z2044⟩,⟨(R (R Z2767 u118 118) u125 125),Z7438,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R Z594 u74 74),Z4793,(R Z594 u74 74),(R Z594 u74 74)⟩,⟨(R Z1364 u28 28),(R (R Z5528 u36 36) u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2225,(R Z6889 u74 74),Z2225,Z2225⟩,⟨(R u121 Z2961 121),Z7611,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z773,Z4949,Z773,Z773⟩,⟨Z1592,(R (R Z5641 u32 32) u96 96),Z1592,Z1592⟩,⟨Z2415,(R Z7047 u74 74),Z2415,Z2415⟩,⟨Z3320,(R Z7761 u28 28),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R Z271 u5 5),Z3610,(R Z271 u5 5),(R Z271 u5 5)⟩,⟨(R u84 Z1006 84),Z5323,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1914,Z5820,Z1914,Z1914⟩,⟨Z2635,Z7270,Z2635,Z2635⟩⟩,⟨⟨Z462,Z3821,Z462,Z462⟩,⟨(R u71 Z1174 71),Z5416,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2082 u100 100),Z6787,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R Z2851 u23 23),Z7468,(R Z2851 u23 23),(R Z2851 u23 23)⟩⟩,⟨⟨Z635,(R (R Z4833 u32 32) u96 96),Z635,Z635⟩,⟨Z1389,(R (R (R (R Z5590 u32 32) u36 36) u96 96) u100 100),Z1389,Z1389⟩,⟨Z2245,Z6916,Z2245,Z2245⟩,⟨(R u121 Z3046 121),Z7661,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z809 u96 96),(R (R Z4986 u32 32) u96 96),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u1 Z1677 1),(R (R Z5661 u36 36) u100 100),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2444,(R Z7091 u74 74),Z2444,Z2444⟩,⟨Z3372,Z7792,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3666,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1022 84),(R (R Z5349 u32 32) u96 96),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1963,Z5854,Z1963,Z1963⟩,⟨Z2662,Z7326,Z2662,Z2662⟩⟩,⟨⟨Z529,Z3858,Z529,Z529⟩,⟨(R Z1232 u96 96),(R (R Z5442 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u121 Z2128 121),Z6828,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2873,(R Z7525 u28 28),Z2873,Z2873⟩⟩,⟨⟨(R u30 Z669 30),Z4862,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1447,(R (R Z5609 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2284,Z6976,Z2284,Z2284⟩,⟨(R u128 Z3114 128),Z7706,(R u128 Z3114 128),(R u128 Z3114 128)⟩⟩,⟨⟨Z864,Z5193,Z864,Z864⟩,⟨(R Z1735 u36 36),(R (R Z5680 u36 36) u100 100),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2485,(R Z7139 u74 74),Z2485,Z2485⟩,⟨Z3422,Z7851,Z3422,Z3422⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43475 ok43475)
