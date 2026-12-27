import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s28851 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 963869285364187188) (lf 155653) (lf 155653)) (node (lf 15369281669) (lf 1117018065336041544) (lf 15369281669) (lf 15369281669)) (node (lf 127008023060679) (lf 1130511271360757822) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906676909) (lf 7010591498306157215776) (lf 15906676909) (lf 15906676909))) (node (node (lf 1155085) (lf 16644833415) (lf 1155085) (lf 1155085)) (node (lf 103915728511147) (lf 16644866148) (lf 103915728511147) (lf 103915728511147)) (node (lf 5302214727) (lf 74772696449032) (lf 5302214727) (lf 5302214727)) (node (lf 2056427) (lf 891813888269008952) (lf 2056427) (lf 2056427))) (node (node (lf 99516339626117) (lf 98967589650476) (lf 99516339626117) (lf 99516339626117)) (node (lf 1387139475112869908) (lf 1130494775867523092) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1761367) (lf 6051198665889813790732) (lf 1761367) (lf 1761367)) (lf 3440941)) (node (node (lf 86322065875085) (lf 1117021362528796724) (lf 86322065875085) (lf 86322065875085)) (node (lf 11732412989545260630046) (lf 1130496975964553252) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15772459235) (lf 828743701202665492) (lf 15772459235) (lf 15772459235)) (lf 3342697))) (node (node (node (lf 1597575) (lf 1026920777309929483) (lf 1597575) (lf 1597575)) (node (lf 127005875298467) (lf 128656551526476) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933166948361) (lf 1130534361507938372) (lf 48933166948361) (lf 48933166948361)) (node (lf 8855513644349823500462) (lf 7453376408669798318116) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7527046280383705464964) (lf 131957099675659) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288719399) (lf 1103472077786349576) (lf 3288719399) (lf 3288719399)) (node (lf 15101190349) (lf 6125057697579801018376) (lf 15101190349) (lf 15101190349)) (node (lf 3227907) (lf 1071961172301643838) (lf 3227907) (lf 3227907))) (node (node (lf 2214780937) (lf 8486466138791496826924) (lf 2214780937) (lf 2214780937)) (node (lf 34638441930775) (lf 137999715434518) (lf 34638441930775) (lf 34638441930775)) (node (lf 5973401685) (lf 792710503452557324) (lf 5973401685) (lf 5973401685)) (lf 3359035)) (node (node (lf 2214846487) (lf 117659958689846) (lf 2214846487) (lf 2214846487)) (node (lf 1597507) (lf 1130504672680280102) (lf 1597507) (lf 1597507)) (node (lf 1099008066820260036) (lf 87967909806102) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3187075))) (node (node (node (lf 2483200005) (lf 12483354682) (lf 2483200005) (lf 2483200005)) (node (lf 101166882259080) (lf 16644735060) (lf 101166882259080) (lf 101166882259080)) (node (lf 99739700883462732043010058) (lf 16442523736) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007219) (lf 8191210143922015158310) (lf 2007219) (lf 2007219))) (node (node (lf 1140957193) (lf 98966515908636) (lf 1140957193) (lf 1140957193)) (node (lf 12819226791) (lf 137997836812296) (lf 12819226791) (lf 12819226791)) (node (lf 1080977173958426768) (lf 765686709349597192) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 3211535) (lf 130849266532440) (lf 3211535) (lf 3211535))) (node (node (lf 10330573028833030750228) (lf 16644407340) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 466997) (lf 16845176854) (lf 466997) (lf 466997)) (node (lf 9224371956382669815962) (lf 7305676342096147333132) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3162443)) (node (node (lf 15033704592) (lf 109963645616186) (lf 15033704592) (lf 15033704592)) (node (lf 55531042054213) (lf 1130507971483648042) (lf 55531042054213) (lf 55531042054213)) (node (lf 1108016365720846534) (lf 855785088431357974) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 1026906486276390940))) (node (node (node (lf 1122439) (lf 963886874261880843) (lf 1122439) (lf 1122439)) (node (lf 129205167022243) (lf 16107913306) (lf 129205167022243) (lf 129205167022243)) (node (lf 42336231399437) (lf 630578720528236552) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023543) (lf 7453340383171314171946) (lf 2023543) (lf 2023543))) (node (node (lf 1204243) (lf 1117009266290098204) (lf 1204243) (lf 1204243)) (node (lf 3691421747) (lf 1130504670935449612) (lf 3691421747) (lf 3691421747)) (node (lf 14698569923) (lf 882780299661443080) (lf 14698569923) (lf 14698569923)) (lf 3490077)) (node (node (lf 981886983818403978) (lf 7896161325630509187124) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 105015911276715) (lf 1130493677161185312) (lf 105015911276715) (lf 105015911276715)) (node (lf 123710025195727) (lf 6125012668180596998164) (lf 123710025195727) (lf 123710025195727)) (lf 3473755)) (node (node (lf 29140078338083) (lf 8634112156672061128762) (lf 29140078338083) (lf 29140078338083)) (node (lf 8412670172896167502018) (lf 138000521166896) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 131407411962027) (lf 6789149501329412243482) (lf 131407411962027) (lf 131407411962027)) (lf 1026915282369413164)))) (node (node (node (node (lf 286739) (lf 1035926879402246196) (lf 286739) (lf 286739)) (node (lf 8412526040113556504708) (lf 16107765832) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486430125394151096454) (lf 138001460691006) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1648378493627318318) (lf 882793494874718240) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 80999653353768227677749252) (lf 1053967664244621323) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390243469) (lf 16108011622) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731143) (lf 7010456377123196321800) (lf 7449731143) (lf 7449731143)) (node (lf 2056413) (lf 882809986475393086) (lf 2056413) (lf 2056413))) (node (node (lf 810733704834072708) (lf 100067101294636) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 103915996995733) (lf 1130504671472320532) (lf 103915996995733) (lf 103915996995733)) (node (lf 52232641372183) (lf 6789068428839538032652) (lf 52232641372183) (lf 52232641372183)) (lf 3178801)) (node (node (lf 88521223348365) (lf 16644472884) (lf 88521223348365) (lf 88521223348365)) (node (lf 12819316910) (lf 1130507971080994852) (lf 12819316910) (lf 12819316910)) (node (lf 15504007363) (lf 8191237155624174780436) (lf 15504007363) (lf 15504007363)) (lf 3506539))) (node (node (node (lf 1335443) (lf 136351656796214) (lf 1335443) (lf 1335443)) (node (lf 11208532105) (lf 1117010369559838804) (lf 11208532105) (lf 11208532105)) (node (lf 110514274869385) (lf 1130525565549002822) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175194349) (lf 7305676356389798494246) (lf 16175194349) (lf 16175194349))) (node (node (lf 81605370723245044590002182) (lf 1966215) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243499) (lf 1103475376321282056) (lf 4228243499) (lf 4228243499)) (node (lf 16175079631) (lf 738665111585325064) (lf 16175079631) (lf 16175079631)) (node (lf 3318163) (lf 107759119564868) (lf 3318163) (lf 3318163))) (node (node (lf 5972877321) (lf 1117012565898772524) (lf 5972877321) (lf 5972877321)) (node (lf 93696104703966975552176150) (lf 138000520839190) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 52232909840411) (lf 6272613637970259607564) (lf 52232909840411) (lf 52232909840411)) (lf 3522875)) (node (node (lf 6375596059) (lf 119858981978166) (lf 6375596059) (lf 6375596059)) (node (lf 13624713411) (lf 1130512369261789222) (lf 13624713411) (lf 13624713411)) (node (lf 1099008066820014244) (lf 765703198936973334) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 16644136967))) (node (node (node (lf 13221568645) (lf 123158725189704) (lf 13221568645) (lf 13221568645)) (node (lf 58827831861283) (lf 15034138710) (lf 58827831861283) (lf 58827831861283)) (node (lf 129206509478091) (lf 138003608305758) (lf 129206509478091) (lf 129206509478091)) (node (lf 2023603) (lf 891803991590617126) (lf 2023603) (lf 2023603))) (node (node (lf 3288473609) (lf 8043618171436002656284) (lf 3288473609) (lf 3288473609)) (node (lf 1450033) (lf 1103512759717183496) (lf 1450033) (lf 1450033)) (node (lf 5839167571) (lf 7453277314084833198088) (lf 5839167571) (lf 5839167571)) (lf 3326223)) (node (node (lf 50031738724379) (lf 100067638165556) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711622837) (lf 1130494776270176282) (lf 16711622837) (lf 16711622837)) (node (lf 14832853149) (lf 7305793435686459179020) (lf 14832853149) (lf 14832853149)) (lf 3440973)) (node (node (lf 2886000675) (lf 112162668904506) (lf 2886000675) (lf 2886000675)) (node (lf 117111747289283) (lf 1130514568553513002) (lf 117111747289283) (lf 117111747289283)) (node (lf 1108016365720617126) (lf 909831583300042774) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 10469212171))) (node (node (node (lf 9740205138888510980100) (lf 123159664713814) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8633913990596238000266) (lf 15436873830) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 182524098150412) (lf 6789068426640514777096) (lf 182524098150412) (lf 182524098150412)) (node (lf 16712130791) (lf 882798991359115306) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013707411) (lf 1117012564825030684) (lf 12013707411) (lf 12013707411)) (node (lf 12550840499) (lf 1130512367516958732) (lf 12550840499) (lf 12550840499)) (node (lf 1531272257522515988) (lf 8191246156226359771144) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3162407)) (node (node (lf 18143888236565) (lf 116560312827956) (lf 18143888236565) (lf 18143888236565)) (node (lf 9224227824150619963546) (lf 1130504672277626912) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123160269373654) (lf 6125039689778361270292) (lf 123160269373654) (lf 123160269373654)) (lf 3318163)) (node (node (lf 10773132750418740527108) (lf 16107651130) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8412670172895966150788) (lf 1103486374658949176) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9224444023324234498218) (lf 8191210137324945391642) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 1053936880133685292)))) (node (node (node (node (lf 1106053) (lf 136351522578484) (lf 1106053) (lf 1106053)) (node (lf 10847144912193109417990) (lf 1117010369022967884) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1646665) (lf 1103490773510832196) (lf 1646665) (lf 1646665)) (node (lf 132507192090855) (lf 87967910264864) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 95117487743109) (lf 136354743804004) (lf 95117487743109) (lf 95117487743109)) (node (lf 6936768500368374268044) (lf 2031856) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1827023) (lf 6272613635771236352008) (lf 1827023) (lf 1827023)) (node (lf 2007229) (lf 891817186803892286) (lf 2007229) (lf 2007229))) (node (node (lf 7822230220957683957892) (lf 1117002670293975084) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 103915996881045) (lf 1130514567077117972) (lf 103915996881045) (lf 103915996881045)) (node (lf 122609976631495) (lf 666609716570521612) (lf 122609976631495) (lf 122609976631495)) (lf 3391797)) (node (node (lf 121506840682637) (lf 1116994974383554614) (lf 121506840682637) (lf 121506840682637)) (node (lf 4228325409) (lf 1130514568150859812) (lf 4228325409) (lf 4228325409)) (node (lf 8634112179769926238370) (lf 855768595756695574) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3309935))) (node (node (node (lf 1089541) (lf 900822189384204346) (lf 1089541) (lf 1089541)) (node (lf 12416589989) (lf 15034122324) (lf 12416589989) (lf 12416589989)) (node (lf 1663051) (lf 1130534361642156102) (lf 1663051) (lf 1663051)) (node (lf 974899) (lf 7305739406784581795878) (lf 974899) (lf 974899))) (node (node (lf 1695889) (lf 2031751) (lf 1695889) (lf 1695889)) (node (lf 7449600047) (lf 1130504670667014152) (lf 7449600047) (lf 7449600047)) (node (lf 15101173905) (lf 7305658325498614562824) (lf 15101173905) (lf 15101173905)) (node (lf 3227913) (lf 999907975236354118) (lf 3227913) (lf 3227913))) (node (node (lf 5972959253) (lf 1117018063456993324) (lf 5972959253) (lf 5972959253)) (node (lf 1107989974287311026) (lf 134703328296982) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 121510733439179) (lf 720652912099065868) (lf 121510733439179) (lf 121510733439179)) (lf 3375425)) (node (node (lf 1318945) (lf 8634112154473037873206) (lf 1318945) (lf 1318945)) (node (lf 14161600707) (lf 1130525563401519142) (lf 14161600707) (lf 14161600707)) (node (lf 57731273252903) (lf 91265370996758) (lf 57731273252903) (lf 57731273252903)) (lf 810733704162213916))) (node (node (node (lf 11074183301) (lf 13422878792) (lf 11074183301) (lf 11074183301)) (node (lf 90068884532267569981440010) (lf 1117021364810498134) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 120410416439491) (lf 5460866824533992112136) (lf 120410416439491) (lf 120410416439491)) (node (lf 1859795) (lf 999890383050309670) (lf 1859795) (lf 1859795))) (node (node (lf 11879456909) (lf 7896107269240841109532) (lf 11879456909) (lf 11879456909)) (node (lf 132503030849709) (lf 1130491476795719692) (lf 132503030849709) (lf 132503030849709)) (node (lf 5839151123) (lf 7305739390291907379208) (lf 5839151123) (lf 5839151123)) (lf 3408153)) (node (node (lf 85232590957989897477251082) (lf 7822320306140008218676) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1414164371814629418) (lf 1130507970409906202) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14832804045) (lf 999876089399148556) (lf 14832804045) (lf 14832804045)) (lf 3375445)) (node (node (lf 15235063971) (lf 1117009268303364154) (lf 15235063971) (lf 15235063971)) (node (lf 125907840344261) (lf 138000118644778) (lf 125907840344261) (lf 125907840344261)) (node (lf 197919140266056) (lf 108858631045142) (lf 197919140266056) (lf 197919140266056)) (lf 819749699509993516))) (node (node (node (lf 106507) (lf 136353804279894) (lf 106507) (lf 106507)) (node (lf 26941055131661) (lf 2031840) (lf 26941055131661) (lf 26941055131661)) (node (lf 121509793849485) (lf 666607517547266056) (lf 121509793849485) (lf 121509793849485)) (node (lf 16577781943) (lf 8191246178216592326704) (lf 16577781943) (lf 16577781943))) (node (node (lf 1220629) (lf 125354795368476) (lf 1220629) (lf 1220629)) (node (lf 12282388643) (lf 134699570495500) (lf 12282388643) (lf 12282388643)) (node (lf 121510330785941) (lf 909801898499457032) (lf 121510330785941) (lf 121510330785941)) (lf 3309863)) (node (node (lf 10477894764999764770828) (lf 119858847760436) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12685107373) (lf 1130514567882424352) (lf 12685107373) (lf 12685107373)) (node (lf 15101321437) (lf 7305631310497920057364) (lf 15101321437) (lf 15101321437)) (lf 3424613)) (node (node (lf 15369281699) (lf 1008922878185996360) (lf 15369281699) (lf 15369281699)) (node (lf 56630687899719) (lf 1130512370469748792) (lf 56630687899719) (lf 56630687899719)) (node (lf 16175177963) (lf 84669375381530) (lf 16175177963) (lf 16175177963)) (lf 11543863340)))) (node (node (node (node (lf 1597573) (lf 837769595577647158) (lf 1597573) (lf 1597573)) (node (lf 15503515811) (lf 15034056780) (lf 15503515811) (lf 15503515811)) (node (lf 57730333745223) (lf 134703328460868) (lf 57730333745223) (lf 57730333745223)) (node (lf 132507192058031) (lf 855774095059959844) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 112711552835717) (lf 136354878021734) (lf 112711552835717) (lf 112711552835717)) (node (lf 8707709974640019669132) (lf 1130484879457419272) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040714443) (lf 7231844327605877866504) (lf 16040714443) (lf 16040714443)) (node (lf 1126034063100707004) (lf 999903577189843006) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 2214780949) (lf 8412670155297269645356) (lf 2214780949) (lf 2214780949)) (node (lf 9002857884217955877012) (lf 137998642249748) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135254360342726) (lf 720652908340887564) (lf 135254360342726) (lf 135254360342726)) (lf 3522869)) (node (node (lf 8117414157133615939724) (lf 112162400469046) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 3825606689) (lf 1130534359360454692) (lf 3825606689) (lf 3825606689)) (node (lf 1603338648727339044) (lf 855771894291628054) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3424627))) (node (node (node (lf 4630585349) (lf 981886982677020730) (lf 4630585349) (lf 4630585349)) (node (lf 101166882275492) (lf 1117021364676280404) (lf 101166882275492) (lf 101166882275492)) (node (lf 58829979623499) (lf 138002266128458) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023669) (lf 828753597881057318) (lf 2023669) (lf 2023669))) (node (node (lf 1695879) (lf 94568469331996) (lf 1695879) (lf 1695879)) (node (lf 16040468655) (lf 1130512367248523272) (lf 16040468655) (lf 16040468655)) (node (lf 16174882961) (lf 6494019600652427411464) (lf 16174882961) (lf 16174882961)) (node (lf 3195149) (lf 8781650087062056714310) (lf 3195149) (lf 3195149))) (node (node (lf 3825475593) (lf 1117021361991925804) (lf 3825475593) (lf 3825475593)) (node (lf 1515577) (lf 16845045782) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675210) (lf 8191093036038052151308) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3211591)) (node (node (lf 10805805200) (lf 16107618358) (lf 10805805200) (lf 10805805200)) (node (lf 8338874188302428700867) (lf 1130534359494672422) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 127008828350631) (lf 93464394285078) (lf 127008828350631) (lf 127008828350631)) (lf 954848892238331932))) (node (node (node (lf 73735) (lf 1053954470104891403) (lf 73735) (lf 73735)) (node (lf 129204227498147) (lf 8634112174264247173210) (lf 129204227498147) (lf 129204227498147)) (node (lf 8634058124478226456714) (lf 6493884492663606050824) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 2040053) (lf 7010555475006696325162) (lf 2040053) (lf 2040053))) (node (node (lf 1187977) (lf 1117004868243521564) (lf 1187977) (lf 1187977)) (node (lf 132503030833297) (lf 1103475376589717516) (lf 132503030833297) (lf 132503030833297)) (node (lf 14295916691) (lf 7453340364479616499720) (lf 14295916691) (lf 14295916691)) (lf 3277083)) (node (node (lf 120409073885339) (lf 7822338320538517733428) (lf 120409073885339) (lf 120409073885339)) (node (lf 105016045559963) (lf 137999044771866) (lf 105016045559963) (lf 105016045559963)) (node (lf 12913148743045081579550) (lf 738671705165316116) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3539285)) (node (node (lf 12013887651) (lf 119859250413626) (lf 12013887651) (lf 12013887651)) (node (lf 125908377247941) (lf 1130511270421233712) (lf 125908377247941) (lf 125908377247941)) (node (lf 1630363545429098570) (lf 130849266401302) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 954857688331354156))) (node (node (node (lf 1155211) (lf 136354072715354) (lf 1155211) (lf 1155211)) (node (lf 1351106279510458380) (lf 1117021365750022244) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14832738445) (lf 828737101985136648) (lf 14832738445) (lf 14832738445)) (node (lf 136905708437688) (lf 7453340390867895566392) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 46732801187861) (lf 16644276252) (lf 46732801187861) (lf 46732801187861)) (node (lf 6863008549520194945170) (lf 137998641578004) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1098999269653364884) (lf 999873891047030792) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3244331)) (node (node (lf 1279039888305586188) (lf 15033860148) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12684992669) (lf 137999447556128) (lf 12684992669) (lf 12684992669)) (node (lf 6913040483) (lf 8191093040436098662420) (lf 6913040483) (lf 6913040483)) (lf 3359079)) (node (node (lf 11611185285) (lf 117661166649416) (lf 11611185285) (lf 11611185285)) (node (lf 98531217821732469624815622) (lf 134702523285560) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175177957) (lf 6272640670563140157472) (lf 16175177957) (lf 16175177957)) (lf 900818886352863243))))) (node (node (node (node (node (lf 286725) (lf 963869282075574283) (lf 286725) (lf 286725)) (node (lf 125906229502117) (lf 125357748158536) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023044291) (lf 1130512370872401982) (lf 127008023044291) (lf 127008023044291)) (node (lf 15906480301) (lf 828750298272432160) (lf 15906480301) (lf 15906480301))) (node (node (lf 24740152582149) (lf 16644833419) (lf 24740152582149) (lf 24740152582149)) (node (lf 97318390292621) (lf 1080992568865276006) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989323) (lf 999873890375352328) (lf 6375989323) (lf 6375989323)) (node (lf 2056411) (lf 909828285704781880) (lf 2056411) (lf 2056411))) (node (node (lf 117108525670533) (lf 1008906383632285740) (lf 117108525670533) (lf 117108525670533)) (node (lf 1387137825643986964) (lf 1130496974890811412) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232775721031) (lf 6124985642184786214924) (lf 52232775721031) (lf 52232775721031)) (lf 3457325)) (node (node (lf 103914386186389) (lf 128654940913716) (lf 103914386186389) (lf 103914386186389)) (node (lf 105015911309487) (lf 1103478676735262756) (lf 105015911309487) (lf 105015911309487)) (node (lf 15369789635) (lf 7231979442191768993812) (lf 15369789635) (lf 15369789635)) (lf 3359083))) (node (node (node (lf 1204363) (lf 1035927979182309430) (lf 1204363) (lf 1204363)) (node (lf 8486322024707295297670) (lf 16644669516) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259970569) (lf 1130514570432561222) (lf 57729259970569) (lf 57729259970569)) (node (lf 1080995317913600174) (lf 891802892078989348) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 7527046286980976582794) (lf 136355146457194) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4228259887) (lf 1130493675550572552) (lf 4228259887) (lf 4228259887)) (node (lf 16174932173) (lf 6272631650169745866760) (lf 16174932173) (lf 16174932173)) (node (lf 3252619) (lf 891820484265033796) (lf 3252619) (lf 3252619))) (node (node (lf 3825475607) (lf 1117010366875484204) (lf 3825475607) (lf 3825475607)) (node (lf 31339772698647) (lf 137999849668630) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973401673) (lf 76971719704588) (lf 5973401673) (lf 5973401673)) (lf 3440955)) (node (node (lf 4228128799) (lf 8486484158687564480566) (lf 4228128799) (lf 4228128799)) (node (lf 4765294659) (lf 1130507971215212582) (lf 4765294659) (lf 4765294659)) (node (lf 1099008066820260004) (lf 747687700647411734) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3219847))) (node (node (node (lf 9463472261) (lf 12482723851) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 1117012568717344854) (lf 1400875) (lf 1400875)) (node (lf 99740291233317385855918090) (lf 16845176920) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2056439) (lf 855775195645329446) (lf 2056439) (lf 2056439))) (node (node (lf 2214731789) (lf 1008906382558543900) (lf 2214731789) (lf 2214731789)) (node (lf 16040452263) (lf 1130525561388253192) (lf 16040452263) (lf 16040452263)) (node (lf 1080987069697294480) (lf 6789194527430081380360) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 3244303) (lf 1071978764487688286) (lf 3244303) (lf 3244303))) (node (node (lf 10330573028832359645192) (lf 1008906384169156660) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 12416639157) (lf 138004682096662) (lf 12416639157) (lf 12416639157)) (node (lf 15101305051) (lf 7453250294686092181516) (lf 15101305051) (lf 15101305051)) (lf 3195211)) (node (node (lf 1335331) (lf 8043699252721969889338) (lf 1335331) (lf 1335331)) (node (lf 55531042086981) (lf 1103489672254357546) (lf 55531042086981) (lf 55531042086981)) (node (lf 1108016365720846502) (lf 909828284765110294) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 1035913685262712860))) (node (node (node (lf 1368199) (lf 136353670062164) (lf 1368199) (lf 1368199)) (node (lf 6862972516324592599178) (lf 16644784218) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 182524098199620) (lf 630578721601978376) (lf 182524098199620) (lf 182524098199620)) (node (lf 7986798679) (lf 855777393594843178) (lf 7986798679) (lf 7986798679))) (node (node (lf 1812111379) (lf 116558702215196) (lf 1812111379) (lf 1812111379)) (node (lf 3959857203) (lf 1130507969470382092) (lf 3959857203) (lf 3959857203)) (node (lf 14698569875) (lf 882780300735184904) (lf 14698569875) (lf 14698569875)) (lf 3522845)) (node (node (lf 8043618171440365453450) (lf 8412670159695316156468) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105015911211163) (lf 1130494776672829472) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025162959) (lf 6272586620770541846548) (lf 123710025162959) (lf 123710025162959)) (lf 3490139)) (node (node (lf 55528894275619) (lf 1080990366889197626) (lf 55528894275619) (lf 55528894275619)) (node (lf 7822338331541218279556) (lf 1130525564072607792) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407411765419) (lf 7010510430214329516058) (lf 131407411765419) (lf 131407411765419)) (lf 1035922481355735084)))) (node (node (node (node (lf 548883) (lf 1053941275965161483) (lf 548883) (lf 548883)) (node (lf 10846928735012479320070) (lf 16644636744) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8486466154191170060422) (lf 1130525565012131902) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13503516619794991923246) (lf 891800693055733792) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 81000833945388945089052676) (lf 131956696973323) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130304007577741) (lf 16644882534) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449862223) (lf 7305604282303086018568) (lf 7449862223) (lf 7449862223)) (node (lf 2056381) (lf 882809987549134910) (lf 2056381) (lf 2056381))) (node (node (lf 954848892909928580) (lf 8043618180232095678508) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 99517816152213) (lf 1130507970007253012) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038939215151174) (lf 7010429357724455305228) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3211569)) (node (node (lf 103914654638229) (lf 8043618185729653817398) (lf 103914654638229) (lf 103914654638229)) (node (lf 12819284142) (lf 1103489671851704356) (lf 12819284142) (lf 12819284142)) (node (lf 15504007331) (lf 891794095985967124) (lf 15504007331) (lf 15504007331)) (lf 3539307))) (node (node (node (lf 1597587) (lf 12214255627) (lf 1597587) (lf 1597587)) (node (lf 12416589991) (lf 117661971955796) (lf 12416589991) (lf 12416589991)) (node (lf 13490512009) (lf 134703462809670) (lf 13490512009) (lf 13490512009)) (node (lf 16175194289) (lf 8781415882289246978086) (lf 16175194289) (lf 16175194289))) (node (node (lf 1187979) (lf 1966091) (lf 1187979) (lf 1187979)) (node (lf 7449468971) (lf 1130496974085505032) (lf 7449468971) (lf 7449468971)) (node (lf 15101173961) (lf 6272640657369000624136) (lf 15101173961) (lf 15101173961)) (node (lf 3326211) (lf 909835982286176326) (lf 3326211) (lf 3326211))) (node (node (lf 5973155863) (lf 119858310889516) (lf 5973155863) (lf 5973155863)) (node (lf 135802505339063) (lf 138001057775638) (lf 135802505339063) (lf 135802505339063)) (node (lf 1558297154224275482) (lf 7231844329804901122060) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3244351)) (node (node (lf 4228112407) (lf 15033876534) (lf 4228112407) (lf 4228112407)) (node (lf 14161584323) (lf 1130514568285077542) (lf 14161584323) (lf 14161584323)) (node (lf 1892455) (lf 828753594659684374) (lf 1892455) (lf 1892455)) (lf 774704900767711243))) (node (node (node (lf 10000375941) (lf 1026930675532202056) (lf 10000375941) (lf 10000375941)) (node (lf 90067113590792198824411146) (lf 1117018066275565654) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 120410282221763) (lf 1130534363252768862) (lf 120410282221763) (lf 120410282221763)) (node (lf 2056419) (lf 8191246172719034187814) (lf 2056419) (lf 2056419))) (node (node (lf 3288604689) (lf 8633913981795782049820) (lf 3288604689) (lf 3288604689)) (node (lf 3288702993) (lf 1130534357481406472) (lf 3288702993) (lf 3288702993)) (node (lf 6107603027) (lf 792708307113869320) (lf 6107603027) (lf 6107603027)) (lf 3227927)) (node (node (lf 50031738740763) (lf 1008908583192444980) (lf 50031738740763) (lf 50031738740763)) (node (lf 136351858475188) (lf 1130496975293464602) (lf 136351858475188) (lf 136351858475188)) (node (lf 15101305045) (lf 891789697939456012) (lf 15101305045) (lf 15101305045)) (lf 3457357)) (node (node (lf 11208532131) (lf 8043735281518988918842) (lf 11208532131) (lf 11208532131)) (node (lf 125907840311491) (lf 138000118513706) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870067985174806694) (lf 104459510726678) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 10470121500))) (node (node (node (lf 13490069641) (lf 1026938371845161046) (lf 13490069641) (lf 13490069641)) (node (lf 8633913991695749628042) (lf 15705309290) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13758980293) (lf 7010429355525432049672) (lf 13758980293) (lf 13758980293)) (node (lf 16712130775) (lf 8781541985277836836906) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161191059) (lf 1026943870812586012) (lf 14161191059) (lf 14161191059)) (node (lf 12148170915) (lf 1130514566540247052) (lf 12148170915) (lf 12148170915)) (node (lf 12544182333624451366932) (lf 891787499989942280) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3211559)) (node (node (lf 18143888236557) (lf 1117010367412355124) (lf 18143888236557) (lf 18143888236557)) (node (lf 9224218816401005428890) (lf 1130507970812559392) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123160269373646) (lf 6272613642368306118676) (lf 123160269373646) (lf 123160269373646)) (lf 3514795)) (node (node (lf 10773348923200854310916) (lf 16644522042) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8412670172896167501956) (lf 1130507972423172152) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 9224444023324234301610) (lf 855768598575562778) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 131952938418187)))) (node (node (node (node (lf 1138821) (lf 12080021515) (lf 1138821) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 117661435084876) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166964805) (lf 1130512371275055172) (lf 48933166964805) (lf 48933166964805)) (node (lf 132507192090831) (lf 7010528450110397169700) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 95118293082253) (lf 15301640203) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707709976289488486564) (lf 1103458883646619656) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1958095) (lf 6493974564656153624584) (lf 1958095) (lf 1958095)) (node (lf 1941725) (lf 8781541996272953114686) (lf 1941725) (lf 1941725))) (node (node (lf 954862087519248516) (lf 109962706092076) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 9002857885867424759972) (lf 134700107235348) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108007568553951430) (lf 8191020978444014092300) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3424565)) (node (node (lf 6936696433977169445004) (lf 102266795671606) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 4228259873) (lf 134701180977188) (lf 4228259873) (lf 4228259873)) (node (lf 1876069) (lf 999883785980035094) (lf 1876069) (lf 1876069)) (lf 3342703))) (node (node (node (lf 872488965) (lf 954865381221548043) (lf 872488965) (lf 872488965)) (node (lf 11879620745) (lf 1117018066141347924) (lf 11879620745) (lf 11879620745)) (node (lf 50033081294923) (lf 134703731114058) (lf 50033081294923) (lf 50033081294923)) (node (lf 811059) (lf 7453313359374526644262) (lf 811059) (lf 811059))) (node (node (lf 1433739) (lf 2031627) (lf 1433739) (lf 1433739)) (node (lf 11879702699) (lf 1130507969201946632) (lf 11879702699) (lf 11879702699)) (node (lf 16174915729) (lf 7453232278088559411208) (lf 16174915729) (lf 16174915729)) (node (lf 3293449) (lf 108858631192646) (lf 3293449) (lf 3293449))) (node (node (lf 3825377289) (lf 125355869110316) (lf 3825377289) (lf 3825377289)) (node (lf 1107986675685277862) (lf 138001997414422) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 121510733373595) (lf 8191075021639542636556) (lf 121510733373595) (lf 121510733373595)) (lf 3522881)) (node (node (lf 270365) (lf 126456051843126) (lf 270365) (lf 270365)) (node (lf 15235342531) (lf 134701315325990) (lf 15235342531) (lf 15235342531)) (node (lf 61029808136231) (lf 999890383049900054) (lf 61029808136231) (lf 61029808136231)) (lf 819740903416971292))) (node (node (node (lf 13221666949) (lf 963882479503720524) (lf 13221666949) (lf 13221666949)) (node (lf 102816082665643) (lf 16107880534) (lf 102816082665643) (lf 102816082665643)) (node (lf 129207314768067) (lf 5903588682303826657288) (lf 129207314768067) (lf 129207314768067)) (node (lf 1859763) (lf 91266445148198) (lf 1859763) (lf 1859763))) (node (node (lf 1187981) (lf 8043681221830785957916) (lf 1187981) (lf 1187981)) (node (lf 16174686383) (lf 1103472078054785036) (lf 16174686383) (lf 16174686383)) (node (lf 14430150867) (lf 828737104132898824) (lf 14430150867) (lf 14430150867)) (lf 3522841)) (node (node (lf 85232590957989897410068490) (lf 8412616116499787612212) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1414164371814629402) (lf 1130511268944838682) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14832803997) (lf 76972793987084) (lf 14832803997) (lf 14832803997)) (lf 3424597)) (node (node (lf 11476983971) (lf 117660227125306) (lf 11476983971) (lf 11476983971)) (node (lf 125908377215173) (lf 1130534359763107882) (lf 125908377215173) (lf 125908377215173)) (node (lf 197919140249672) (lf 1071965570347876374) (lf 197919140249672) (lf 197919140249672)) (lf 837764092583575559))) (node (node (node (lf 221195) (lf 14362001419) (lf 221195) (lf 221195)) (node (lf 24741897609229) (lf 8634112179761805312100) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832738501) (lf 666607518621007880) (lf 14832738501) (lf 14832738501)) (node (lf 16577650871) (lf 96764003287088) (lf 16577650871) (lf 16577650871))) (node (node (lf 3557007381) (lf 1117021360918183964) (lf 3557007381) (lf 3557007381)) (node (lf 12282388627) (lf 137998105378828) (lf 12282388627) (lf 12282388627)) (node (lf 117112149942421) (lf 999873890375893000) (lf 117112149942421) (lf 117112149942421)) (lf 3326247)) (node (node (lf 1279039888305635348) (lf 1026943872423198772) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12685107357) (lf 137999447425056) (lf 12685107357) (lf 12685107357)) (node (lf 15101321377) (lf 720657310145576980) (lf 15101321377) (lf 15101321377)) (lf 3457381)) (node (node (lf 125905692565667) (lf 1117009269242888264) (lf 125905692565667) (lf 125905692565667)) (node (lf 56630687948871) (lf 1130514569493037112) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906726117) (lf 6125057710773940551712) (lf 15906726117) (lf 15906726117)) (lf 819754091852234763)))) (node (node (node (node (lf 1138823) (lf 918834388870463542) (lf 1138823) (lf 1138823)) (node (lf 12282355879) (lf 1117018065604477004) (lf 12282355879) (lf 12282355879)) (node (lf 48933166964745) (lf 1130525565414785092) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407411994799) (lf 855774096133701668) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 112711552966797) (lf 15436144742) (lf 112711552966797) (lf 112711552966797)) (node (lf 8707709976289488437388) (lf 137997836271624) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14966972615) (lf 7305631303900850290696) (lf 14966972615) (lf 14966972615)) (node (lf 3187075) (lf 104460584681534) (lf 3187075) (lf 3187075))) (node (node (lf 1543675913) (lf 1117009267363840044) (lf 1543675913) (lf 1543675913)) (node (lf 9002857885867424645268) (lf 1130534358286712852) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135254830145734) (lf 738667307118805004) (lf 135254830145734) (lf 135254830145734)) (lf 3359031)) (node (node (lf 8117414155484147122316) (lf 116560447045686) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 466977) (lf 1130496976098770982) (lf 466977) (lf 466977)) (node (lf 1603336999258325028) (lf 891800691847462934) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3506547))) (node (node (node (lf 1409392645) (lf 1053944576446644282) (lf 1409392645) (lf 1409392645)) (node (lf 96768164659336) (lf 128657088397396) (lf 96768164659336) (lf 96768164659336)) (node (lf 58829174300739) (lf 1130534361910591562) (lf 58829174300739) (lf 58829174300739)) (node (lf 2056437) (lf 7305766428382346068006) (lf 2056437) (lf 2056437))) (node (node (lf 1695919) (lf 7822230220953321111580) (lf 1695919) (lf 1695919)) (node (lf 11745452199) (lf 1103492968507588616) (lf 11745452199) (lf 11745452199)) (node (lf 16175079569) (lf 6789167505832317108232) (lf 16175079569) (lf 16175079569)) (node (lf 3244301) (lf 111057654448202) (lf 3244301) (lf 3244301))) (node (node (lf 5972959241) (lf 128654404042796) (lf 5972959241) (lf 5972959241)) (node (lf 3825655861) (lf 134705073340438) (lf 3825655861) (lf 3825655861)) (node (lf 9224371956933029675162) (lf 6789149493632830849036) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3227975)) (node (node (lf 123156108116112) (lf 16644489270) (lf 123156108116112) (lf 123156108116112)) (node (lf 1613893) (lf 1103478677137915946) (lf 1613893) (lf 1613893)) (node (lf 135805726941351) (lf 891809487940616214) (lf 135805726941351) (lf 135805726941351)) (lf 963856091493089308))) (node (node (node (lf 188423) (lf 131955086163979) (lf 188423) (lf 188423)) (node (lf 129205167038635) (lf 126458467762266) (lf 129205167038635) (lf 129205167038635)) (node (lf 8634058123378647646346) (lf 6789032397843495747592) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2007269) (lf 828755795830571050) (lf 2007269) (lf 2007269))) (node (node (lf 11879587985) (lf 112160655638556) (lf 11879587985) (lf 11879587985)) (node (lf 16174686353) (lf 1130496974353940492) (lf 16174686353) (lf 16174686353)) (node (lf 14698602707) (lf 855758701897170952) (lf 14698602707) (lf 14698602707)) (lf 3375389)) (node (node (lf 120409073868947) (lf 8412634130898297126964) (lf 120409073868947) (lf 120409073868947)) (node (lf 103916399648939) (lf 1130525562596212762) (lf 103916399648939) (lf 103916399648939)) (node (lf 1576312102422429726) (lf 828743699054903316) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3408215)) (node (node (lf 15235113123) (lf 15033909306) (lf 15235113123) (lf 15235113123)) (node (lf 117111747289221) (lf 1130512369932877872) (lf 117111747289221) (lf 117111747289221)) (node (lf 1630363545429098538) (lf 122052770775062) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 963864887317676076))) (node (node (node (lf 1269899) (lf 14630838362) (lf 1269899) (lf 1269899)) (node (lf 1351104630041640972) (lf 128658162139236) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 15906480269) (lf 855758700152012808) (lf 15906480269) (lf 15906480269)) (node (lf 136905708437688) (lf 855785090176237624) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 99516339626131) (lf 6715425585324827770924) (lf 99516339626131) (lf 99516339626131)) (node (lf 1482805) (lf 1130488178797658132) (lf 1482805) (lf 1482805)) (node (lf 1098995421161226388) (lf 666609712141336588) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3260715)) (node (node (lf 88521223397525) (lf 125356405981236) (lf 88521223397525) (lf 88521223397525)) (node (lf 851282596235411612) (lf 1130534359092019232) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 7181475939) (lf 6789149498030877360148) (lf 7181475939) (lf 7181475939)) (lf 3178857)) (node (node (lf 15369347237) (lf 119860189937736) (lf 15369347237) (lf 15369347237)) (node (lf 98531217821735768226848774) (lf 138001058168888) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16175177933) (lf 6789149504627947126816) (lf 16175177933) (lf 16175177933)) (lf 918833285130780683))))) (node (node (node (node (node (lf 548869) (lf 981883680853491723) (lf 548869) (lf 548869)) (node (lf 125905692565637) (lf 126457259802696) (lf 125905692565637) (lf 125905692565637)) (node (lf 127008023109831) (lf 1130514569895690302) (lf 127008023109831) (lf 127008023109831)) (node (lf 8855504637150434525356) (lf 855771896036704288) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 42333143932933) (lf 1835143) (lf 42333143932933) (lf 42333143932933)) (node (lf 103915460059301) (lf 1117021365884239974) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449731147) (lf 74773770190856) (lf 7449731147) (lf 7449731147)) (node (lf 2056379) (lf 999900278654959672) (lf 2056379) (lf 2056379))) (node (node (lf 117110136348821) (lf 8486322023603420708908) (lf 117110136348821) (lf 117110136348821)) (node (lf 1387139475112755220) (lf 1103478675661520916) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 52232775720983) (lf 6272559594774731063308) (lf 52232775720983) (lf 52232775720983)) (lf 3506477)) (node (node (lf 121506572230805) (lf 136355549446196) (lf 121506572230805) (lf 121506572230805)) (node (lf 105015844192430) (lf 1130500274499485732) (lf 105015844192430) (lf 105015844192430)) (node (lf 15369789603) (lf 7305793440084505690132) (lf 15369789603) (lf 15369789603)) (lf 3441003))) (node (node (node (lf 1335435) (lf 131953609588747) (lf 1335435) (lf 1335435)) (node (lf 11879637157) (lf 1008923978502946900) (lf 11879637157) (lf 11879637157)) (node (lf 57730333745161) (lf 134703462678598) (lf 57730333745161) (lf 57730333745161)) (node (lf 1080995317645164718) (lf 8191246171619522560036) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 7527046286980775231620) (lf 15704612970) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449485359) (lf 1103473177297993736) (lf 7449485359) (lf 7449485359)) (node (lf 15101190345) (lf 6493992579054663139336) (lf 15101190345) (lf 15101190345)) (node (lf 3260675) (lf 891820485338775620) (lf 3260675) (lf 3260675))) (node (node (lf 5972959255) (lf 117659287601196) (lf 5972959255) (lf 5972959255)) (node (lf 34638307581975) (lf 138000118136854) (lf 34638307581975) (lf 34638307581975)) (node (lf 5973385289) (lf 6272586616372495335436) (lf 5973385289) (lf 5973385289)) (lf 3473723)) (node (node (lf 2080595991) (lf 8634058111277509328950) (lf 2080595991) (lf 2080595991)) (node (lf 5033746499) (lf 1130511269750145062) (lf 5033746499) (lf 5033746499)) (node (lf 1099004218327990436) (lf 765702099425329174) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3416479))) (node (node (node (lf 10000343173) (lf 12483387450) (lf 10000343173) (lf 10000343173)) (node (lf 58827831877675) (lf 119861129461846) (lf 58827831877675) (lf 58827831877675)) (node (lf 99740291233317385788735498) (lf 138004682096728) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023651) (lf 8781505954281794551846) (lf 2023651) (lf 2023651))) (node (node (lf 3288473613) (lf 1116992773615435804) (lf 3288473613) (lf 3288473613)) (node (lf 16040583343) (lf 134699302060040) (lf 16040583343) (lf 16040583343)) (node (lf 1080987069563076752) (lf 7010555456314998652936) (lf 1080987069563076752) (lf 1080987069563076752)) (lf 3260687)) (node (node (lf 1269787) (lf 8486322028001467220020) (lf 1269787) (lf 1269787)) (node (lf 136901614297269) (lf 1130491477735243802) (lf 136901614297269) (lf 136901614297269)) (node (lf 14832853205) (lf 828739303156154380) (lf 14832853205) (lf 14832853205)) (lf 3342667)) (node (node (lf 2617548835) (lf 8633995063081749282874) (lf 2617548835) (lf 2617548835)) (node (lf 117111478853827) (lf 1130511270018580522) (lf 117111478853827) (lf 117111478853827)) (node (lf 1071983720075411622) (lf 101160975794198) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 131951864545291))) (node (node (node (lf 1630343) (lf 14227767307) (lf 1630343) (lf 1630343)) (node (lf 8633859947400709554314) (lf 136354744500324) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 182524098199564) (lf 666607513118081032) (lf 182524098199564) (lf 182524098199564)) (node (lf 7986798647) (lf 855777394668585002) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812127763) (lf 1008923974744850460) (lf 1812127763) (lf 1812127763)) (node (lf 3959873587) (lf 1103489670241091596) (lf 3959873587) (lf 3959873587)) (node (lf 48933972254741) (lf 7453376393276635529224) (lf 48933972254741) (lf 48933972254741)) (lf 3195173)) (node (node (lf 981886983751221386) (lf 1080980470881746996) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 9224227824150620029098) (lf 1130496975696117792) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122610245099727) (lf 7305604288900155785236) (lf 122610245099727) (lf 122610245099727)) (lf 3539291)) (node (node (lf 55528894341157) (lf 126456320278586) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412634141899923931268) (lf 138000521297968) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 129207851638955) (lf 828746999737548826) (lf 129207851638955) (lf 129207851638955)) (lf 1035922481624170540)))) (node (node (node (node (lf 548899) (lf 131953475354635) (lf 548899) (lf 548899)) (node (lf 10847144907794593103878) (lf 1117009269511323724) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8486466157489772093574) (lf 138001460822078) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1648378493627121710) (lf 891800694129475616) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 81000834017446539126980612) (lf 131956697292900) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915460010125) (lf 16108044394) (lf 103915460010125) (lf 103915460010125)) (node (lf 1695947) (lf 693629115311538184) (lf 1695947) (lf 1695947)) (node (lf 2007277) (lf 891817185730150462) (lf 2007277) (lf 2007277))) (node (node (lf 954862087519248530) (lf 8633913990591875072044) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 103916265447573) (lf 1103489670777962516) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511432038939215151126) (lf 7231790286609372577804) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3244337)) (node (node (lf 121506840682645) (lf 8486340043499488362550) (lf 121506840682645) (lf 121506840682645)) (node (lf 105015844192430) (lf 1130512369127571492) (lf 105015844192430) (lf 105015844192430)) (node (lf 15772442819) (lf 891794097059708948) (lf 15772442819) (lf 15772442819)) (lf 3162479))) (node (node (node (lf 1597603) (lf 12214951990) (lf 1597603) (lf 1597603)) (node (lf 11879637129) (lf 119860995244116) (lf 11879637129) (lf 11879637129)) (node (lf 13490495625) (lf 138001997692998) (lf 13490495625) (lf 13490495625)) (node (lf 16175177905) (lf 7010591501604692099110) (lf 16175177905) (lf 16175177905))) (node (node (lf 1187975) (lf 1966219) (lf 1187975) (lf 1187975)) (node (lf 4228243495) (lf 1130500272620437512) (lf 4228243495) (lf 4228243495)) (node (lf 16174915785) (lf 6789149491433807593480) (lf 16174915785) (lf 16174915785)) (node (lf 3178761) (lf 909835983359918150) (lf 3178761) (lf 3178761))) (node (node (lf 2214764553) (lf 136354475638828) (lf 2214764553) (lf 2214764553)) (node (lf 855785096552530086) (lf 134702925594646) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1558295504352788506) (lf 7305631306099873546252) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3326271)) (node (node (lf 6375596055) (lf 8486529194683838267446) (lf 6375596055) (lf 6375596055)) (node (lf 15235326147) (lf 134701315194918) (lf 15235326147) (lf 15235326147)) (node (lf 61029942616135) (lf 891803990382395414) (lf 61029942616135) (lf 61029942616135)) (lf 774704907143184412))) (node (node (node (lf 11074117765) (lf 136352864723016) (lf 11074117765) (lf 11074117765)) (node (lf 90068884478223274941366282) (lf 125358687682646) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129206375243971) (lf 134706147213416) (lf 129206375243971) (lf 129206375243971)) (node (lf 2056403) (lf 909818391173873702) (lf 2056403) (lf 2056403))) (node (node (lf 9731940489) (lf 1080966175619760156) (lf 9731940489) (lf 9731940489)) (node (lf 1369121227842879504) (lf 1130484879725854732) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 6107619411) (lf 792708308187611144) (lf 6107619411) (lf 6107619411)) (lf 3277079)) (node (node (lf 85231410240267290920763402) (lf 102266661453876) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1531963) (lf 1130500273828397082) (lf 1531963) (lf 1531963)) (node (lf 15101305037) (lf 891789699013197836) (lf 15101305037) (lf 15101305037)) (lf 3490125)) (node (node (lf 11476967587) (lf 8412670162993851039802) (lf 11476967587) (lf 11476967587)) (node (lf 125908377182403) (lf 1130525563669954602) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731273498697) (lf 999903577189629974) (lf 57731273498697) (lf 57731273498697)) (lf 810742494416699403))) (node (node (node (lf 900799099506311300) (lf 1035945571099918422) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1417261) (lf 16644964576) (lf 1417261) (lf 1417261)) (node (lf 13758980237) (lf 7231790284410349322248) (lf 13758980237) (lf 13758980237)) (node (lf 16712130743) (lf 855780692129726512) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161240211) (lf 136354475507740) (lf 14161240211) (lf 14161240211)) (node (lf 12148170899) (lf 134699570364428) (lf 12148170899) (lf 12148170899)) (node (lf 1531270608053633044) (lf 8781541966586139164680) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3227943)) (node (node (lf 15944730714125) (lf 117659824472116) (lf 15944730714125) (lf 15944730714125)) (node (lf 9224227823600260169882) (lf 1103489671583268896) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123160269340878) (lf 6789122476433113088020) (lf 123160269340878) (lf 123160269340878)) (lf 3375461)) (node (node (lf 11611185315) (lf 1117004871196311624) (lf 11611185315) (lf 11611185315)) (node (lf 1630279) (lf 1103489673193881656) (lf 1630279) (lf 1630279)) (node (lf 9224435015574619766954) (lf 891797394520850458) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 136350985674796)))) (node (node (node (node (lf 1204357) (lf 12080734260) (lf 1204357) (lf 1204357)) (node (lf 11745419427) (lf 119860458373196) (lf 11745419427) (lf 11745419427)) (node (lf 57729259987013) (lf 1103492972534120516) (lf 57729259987013) (lf 57729259987013)) (node (lf 132507192090799) (lf 765702102512386084) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 112710479126669) (lf 1053968765970890854) (lf 112710479126669) (lf 112710479126669)) (node (lf 8707655931444491223180) (lf 1130480481410842632) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13893198023) (lf 6789122469836043321352) (lf 13893198023) (lf 13893198023)) (node (lf 1941693) (lf 909831584239665214) (lf 1941693) (lf 1941693))) (node (node (lf 5838921751) (lf 1117004869317263404) (lf 5838921751) (lf 5838921751)) (node (lf 9002857885867424759956) (lf 1130525562193559572) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122060220809414) (lf 666609717644263436) (lf 122060220809414) (lf 122060220809414)) (lf 3473717)) (node (node (lf 8117288054694580748428) (lf 109963377180726) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 516145) (lf 134701181108260) (lf 516145) (lf 516145)) (node (lf 57731139018789) (lf 792721498568917014) (lf 57731139018789) (lf 57731139018789)) (lf 3482023))) (node (node (node (lf 1409359877) (lf 963872580610506763) (lf 1409359877) (lf 1409359877)) (node (lf 12416491657) (lf 125358553464916) (lf 12416491657) (lf 12416491657)) (node (lf 58829174317131) (lf 138002265997386) (lf 58829174317131) (lf 58829174317131)) (node (lf 679987) (lf 828753596807315494) (lf 679987) (lf 679987))) (node (node (lf 1695883) (lf 2031755) (lf 1695883) (lf 1695883)) (node (lf 11879702695) (lf 1103489669972656136) (lf 11879702695) (lf 11879702695)) (node (lf 16175079625) (lf 747672310840082440) (lf 16175079625) (lf 16175079625)) (node (lf 3326217) (lf 1071965570348023878) (lf 3326217) (lf 3326217))) (node (node (lf 5972860937) (lf 126455380754476) (lf 5972860937) (lf 5972860937)) (node (lf 1107989974287311014) (lf 138002265882646) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 122610245066907) (lf 7305649320498383061004) (lf 122610245066907) (lf 122610245066907)) (lf 3547567)) (node (node (lf 270353) (lf 1117021362663014454) (lf 270353) (lf 270353)) (node (lf 14161633475) (lf 137999850209318) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118798918) (lf 792726996127137814) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 900805692213133323))) (node (node (node (lf 13221798021) (lf 963882479772155980) (lf 13221798021) (lf 13221798021)) (node (lf 129204361732267) (lf 16644751446) (lf 129204361732267) (lf 129204361732267)) (node (lf 8043708269824413548682) (lf 6051162634893771505672) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1728691) (lf 999890383721447462) (lf 1728691) (lf 1728691))) (node (node (lf 10805715081) (lf 1117002669220233244) (lf 10805715081) (lf 10805715081)) (node (lf 11879686289) (lf 1130493675819008012) (lf 11879686289) (lf 11879686289)) (node (lf 14698586323) (lf 828737105206640648) (lf 14698586323) (lf 14698586323)) (lf 3195163)) (node (node (lf 102814874558611) (lf 1117002670830846004) (lf 102814874558611) (lf 102814874558611)) (node (lf 1414162721943142426) (lf 1130512368456482842) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14832738461) (lf 693635708220522516) (lf 14832738461) (lf 14832738461)) (lf 3473749)) (node (node (lf 12013854883) (lf 8634058113476532584506) (lf 12013854883) (lf 12013854883)) (node (lf 117111478853765) (lf 1130504673351368752) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925227) (lf 122052099637270) (lf 1925227) (lf 1925227)) (lf 837764098019508268))) (node (node (node (lf 352267) (lf 14362435670) (lf 352267) (lf 352267)) (node (lf 26941055082509) (lf 1080990369707769956) (lf 26941055082509) (lf 26941055082509)) (node (lf 15906480325) (lf 720650709317632008) (lf 15906480325) (lf 15906480325)) (node (lf 1117028512710705334) (lf 7231979461982978293816) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 5704491029) (lf 128653330300956) (lf 5704491029) (lf 5704491029)) (node (lf 12550824099) (lf 1130534357749841932) (lf 12550824099) (lf 12550824099)) (node (lf 121510330671253) (lf 74773770731528) (lf 121510330671253) (lf 121510330671253)) (lf 3162411)) (node (node (lf 1279039888305635340) (lf 1053965470187470900) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12685058221) (lf 1130525562998865952) (lf 12685058221) (lf 12685058221)) (node (lf 15101304993) (lf 7305649324896429572116) (lf 15101304993) (lf 15101304993)) (lf 3506533)) (node (node (lf 125906229436579) (lf 116561655005256) (lf 125906229436579) (lf 125906229436579)) (node (lf 98530627489893313900199942) (lf 134702523154488) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906726093) (lf 6272631663363885400096) (lf 15906726093) (lf 15906726093)) (lf 819754097556504628)))) (node (node (node (node (lf 1204359) (lf 954863182198259723) (lf 1204359) (lf 1204359)) (node (lf 15503581351) (lf 125358016593996) (lf 15503581351) (lf 15503581351)) (node (lf 57729259986953) (lf 134703328591940) (lf 57729259986953) (lf 57729259986953)) (node (lf 1080995317913796814) (lf 7305793448880598712356) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 6346382602072256233604) (lf 15435874315) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1433647) (lf 1130488177992351752) (lf 1433647) (lf 1433647)) (node (lf 16040714439) (lf 720650713075810312) (lf 16040714439) (lf 16040714439)) (node (lf 3195139) (lf 999903577860980798) (lf 3195139) (lf 3195139))) (node (node (lf 3825393685) (lf 116559775957036) (lf 3825393685) (lf 3825393685)) (node (lf 1499191) (lf 137999044263958) (lf 1499191) (lf 1499191)) (node (lf 1108007568553951430) (lf 747674506507763724) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3408183)) (node (node (lf 8117414157133615890572) (lf 8043744286519220420662) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 401441) (lf 1130500274633703462) (lf 401441) (lf 401441)) (node (lf 1603338648727093284) (lf 87966836064278) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3252619))) (node (node (node (lf 2483134469) (lf 1053944576715079738) (lf 2483134469) (lf 2483134469)) (node (lf 101166211170440) (lf 136355549708372) (lf 101166211170440) (lf 101166211170440)) (node (lf 58829979639883) (lf 134705073340504) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007267) (lf 7453340380972290916390) (lf 2007267) (lf 2007267))) (node (node (lf 927837190414745734) (lf 1080962877084827676) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 12819226795) (lf 1130514566271811592) (lf 12819226795) (lf 12819226795)) (node (lf 1080987069697327304) (lf 7010528434717234380808) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 3293453) (lf 1071967769371410506) (lf 3293453) (lf 3293453))) (node (node (lf 5973155873) (lf 136355549380652) (lf 5973155873) (lf 5973155873)) (node (lf 3825655861) (lf 138003608223766) (lf 3825655861) (lf 3825655861)) (node (lf 9224371956933029609626) (lf 747674509863337996) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3293511)) (node (node (lf 15033704604) (lf 8043681238323460374586) (lf 15033704604) (lf 15033704604)) (node (lf 46734412161093) (lf 1130500274902138922) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407143297191) (lf 96762929217558) (lf 131407143297191) (lf 131407143297191)) (lf 123155771523083))) (node (node (node (lf 319495) (lf 136353133191244) (lf 319495) (lf 319495)) (node (lf 102816082649251) (lf 1117021365078933594) (lf 102816082649251) (lf 102816082649251)) (node (lf 8634058124478159274122) (lf 7010393326728413020168) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2007253) (lf 7231979454286396899370) (lf 2007253) (lf 2007253))) (node (node (lf 1319057) (lf 7896161312436369653788) (lf 1319057) (lf 1319057)) (node (lf 1080961229026328720) (lf 1103478675124649996) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14430134467) (lf 855758702970912776) (lf 14430134467) (lf 14430134467)) (lf 3440925)) (node (node (lf 837755303000948874) (lf 1117004869854134324) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 103916399648923) (lf 137999044902938) (lf 103916399648923) (lf 103916399648923)) (node (lf 12913148743045081579550) (lf 855765297221779476) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3359067)) (node (node (lf 8338730055520019054755) (lf 1117018064396517434) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907840311429) (lf 1130514568956166192) (lf 125907840311429) (lf 125907840311429)) (node (lf 1630361895557480490) (lf 6272613645666841002010) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 963864887586111532))) (node (node (node (lf 1400971) (lf 14630469643) (lf 1400971) (lf 1400971)) (node (lf 1351106279510409228) (lf 136355549839460) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 8707854107422429315212) (lf 891787497707847688) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136905708437688) (lf 882806687940509752) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 117108525670547) (lf 8633886968994110799916) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339638464533) (lf 1130491477332590612) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002017000365523092) (lf 5682263784414951669772) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3309867)) (node (node (lf 88521223397517) (lf 1117019163505508404) (lf 88521223397517) (lf 88521223397517)) (node (lf 1564735) (lf 1130494776941264932) (lf 1564735) (lf 1564735)) (node (lf 7181492323) (lf 765693306419363860) (lf 7181492323) (lf 7181492323)) (lf 3228009)) (node (node (lf 12148056197) (lf 136354475868232) (lf 12148056197) (lf 12148056197)) (node (lf 98531217821735768159698950) (lf 1130534360702631992) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175177901) (lf 6494019613846566944800) (lf 16175177901) (lf 16175177901)) (lf 954862082686615563))))) (node (node (node (node (node (lf 286731) (lf 1026919677798285323) (lf 286731) (lf 286731)) (node (lf 125906229436549) (lf 136355549610056) (lf 125906229436549) (lf 125906229436549)) (node (lf 7896134315035445444742) (lf 134702925807678) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1957999) (lf 7305793446681575456800) (lf 1957999) (lf 1957999))) (node (node (lf 42334217805837) (lf 1835019) (lf 42334217805837) (lf 42334217805837)) (node (lf 95119232770189) (lf 136355549855846) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989319) (lf 6125012661583527231496) (lf 6375989319) (lf 6375989319)) (node (lf 2056429) (lf 101162049798200) (lf 2056429) (lf 2056429))) (node (node (lf 117110136283269) (lf 8633895976193365557292) (lf 117110136283269) (lf 117110136283269)) (node (lf 103915996995749) (lf 1130500273425743892) (lf 103915996995749) (lf 103915996995749)) (node (lf 48934106488855) (lf 6493920523659648335884) (lf 48934106488855) (lf 48934106488855)) (lf 3522861)) (node (node (lf 103914386186381) (lf 16107601972) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819316918) (lf 1130504672546062372) (lf 12819316918) (lf 12819316918)) (node (lf 15772475619) (lf 882786896731209748) (lf 15772475619) (lf 15772475619)) (lf 3457387))) (node (node (node (lf 1597579) (lf 131953610285110) (lf 1597579) (lf 1597579)) (node (lf 12416508069) (lf 8412679184486756958292) (lf 12416508069) (lf 12416508069)) (node (lf 13490512069) (lf 138001997561926) (lf 13490512069) (lf 13490512069)) (node (lf 1076488969238724782) (lf 7010528451209908797478) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 385041) (lf 16644964491) (lf 385041) (lf 385041)) (node (lf 3154468903) (lf 1130494775062216712) (lf 3154468903) (lf 3154468903)) (node (lf 16174932169) (lf 7305649318299359805448) (lf 16174932169) (lf 16174932169)) (node (lf 3293443) (lf 999906875724726340) (lf 3293443) (lf 3293443))) (node (node (lf 3825393673) (lf 8412697176895033917484) (lf 3825393673) (lf 3825393673)) (node (lf 93696104730989123407855638) (lf 134701985955862) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1794139) (lf 7453178237092054122508) (lf 1794139) (lf 1794139)) (lf 3506491)) (node (node (lf 4228112411) (lf 1117012566569861174) (lf 4228112411) (lf 4228112411)) (node (lf 13356277955) (lf 1103490771497566246) (lf 13356277955) (lf 13356277955)) (node (lf 9003074083391570215076) (lf 792723697592205334) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3383707))) (node (node (node (lf 11074084997) (lf 981894679258415176) (lf 11074084997) (lf 11074084997)) (node (lf 58827831894059) (lf 136354475982934) (lf 58827831894059) (lf 58827831894059)) (node (lf 120410416455883) (lf 134705073422430) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023635) (lf 7453376409769309945894) (lf 2023635) (lf 2023635))) (node (node (lf 2214731785) (lf 7527109337371195686940) (lf 2214731785) (lf 2214731785)) (node (lf 8781505959783715651750) (lf 137997836943368) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728595) (lf 7305703361494888349704) (lf 1728595) (lf 1728595)) (lf 3293455)) (node (node (lf 50029725442067) (lf 1116992775226048564) (lf 50029725442067) (lf 50029725442067)) (node (lf 16711622839) (lf 1130493676758532122) (lf 16711622839) (lf 16711622839)) (node (lf 14832853197) (lf 855760901994168332) (lf 14832853197) (lf 14832853197)) (lf 3375437)) (node (node (lf 2885984291) (lf 1117004870256787514) (lf 2885984291) (lf 2885984291)) (node (lf 125907571876035) (lf 1130512369530224682) (lf 125907571876035) (lf 125907571876035)) (node (lf 1108012517094375590) (lf 891817184522125334) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 136349911965724))) (node (node (node (lf 1122313) (lf 981902375571374166) (lf 1122313) (lf 1122313)) (node (lf 8633913991695816810634) (lf 15302656100) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1495237412451287052) (lf 5903624711100845686792) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 7986667575) (lf 7453367404769078444074) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403094675) (lf 117658213859356) (lf 10403094675) (lf 10403094675)) (node (lf 12282405043) (lf 1103490769752735756) (lf 12282405043) (lf 12282405043)) (node (lf 1531272257522516036) (lf 891787498916200456) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3227941)) (node (node (lf 1286173) (lf 1117009267900710964) (lf 1286173) (lf 1286173)) (node (lf 9224227824150620029082) (lf 1130500274231050272) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1008928926708973774) (lf 693635712381304852) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3277151)) (node (node (lf 55528894275589) (lf 128655343566906) (lf 55528894275589) (lf 55528894275589)) (node (lf 8412670170696942895236) (lf 1130534360165761072) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9224444023324234498250) (lf 7305766421785276301338) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 1053936877918584843)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136351522545716) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144912192639614982) (lf 116561923440716) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8486466157489704943750) (lf 1130534361105285182) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1648378493358686254) (lf 999887084515426336) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 81000834017453136398098442) (lf 136354743771236) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 130303739076749) (lf 16644915306) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695943) (lf 693629116385280008) (lf 1695943) (lf 1695943)) (node (lf 2007261) (lf 8191246185913173721150) (lf 2007261) (lf 2007261))) (node (node (lf 954862087049461892) (lf 102266124582956) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101716973625493) (lf 1130512368053829652) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511405016791359471638) (lf 7305577262904345001996) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3375413)) (node (node (lf 103914654638221) (lf 8633913996089433210934) (lf 103914654638221) (lf 103914654638221)) (node (lf 4228325425) (lf 1103492970386636836) (lf 4228325425) (lf 4228325425)) (node (lf 15772442787) (lf 81370840498196) (lf 15772442787) (lf 15772442787)) (lf 3285391))) (node (node (node (lf 7158066364012550996100) (lf 900822184887795723) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416508041) (lf 136354475966548) (lf 12416508041) (lf 12416508041)) (node (lf 110514207752328) (lf 1103512763877933126) (lf 110514207752328) (lf 110514207752328)) (node (lf 132507124990128) (lf 7231952430489609371686) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1433745) (lf 2031623) (lf 1433745) (lf 1433745)) (node (lf 7449468967) (lf 1103483072902791176) (lf 7449468967) (lf 7449468967)) (node (lf 16175079629) (lf 7010510420318724866056) (lf 16175079629) (lf 16175079629)) (node (lf 3211529) (lf 8781560015069509140550) (lf 3211529) (lf 3211529))) (node (node (lf 3825475605) (lf 15033794604) (lf 3825475605) (lf 3825475605)) (node (lf 9076653869361651925158) (lf 138001460477974) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610379350171) (lf 7453205258689818394636) (lf 122610379350171) (lf 122610379350171)) (lf 3350935)) (node (node (lf 6375858207) (lf 125356540198966) (lf 6375858207) (lf 6375858207)) (node (lf 13624729795) (lf 137999850078246) (lf 13624729795) (lf 13624729795)) (node (lf 61029942616103) (lf 909818389160312854) (lf 61029942616103) (lf 61029942616103)) (lf 810733698323546123))) (node (node (node (lf 13221601413) (lf 136352864755784) (lf 13221601413) (lf 13221601413)) (node (lf 90068884532266470469812234) (lf 126458199326806) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 129207314784459) (lf 138004682096744) (lf 129207314784459) (lf 129207314784459)) (node (lf 2056371) (lf 8781559997477323096102) (lf 2056371) (lf 2056371))) (node (node (lf 10805715085) (lf 7822320292945868685340) (lf 10805715085) (lf 10805715085)) (node (lf 11879702701) (lf 1130488178260787212) (lf 11879702701) (lf 11879702701)) (node (lf 5839151171) (lf 7010591485112017682440) (lf 5839151171) (lf 5839151171)) (lf 3293463)) (node (node (lf 85232590831888008332066826) (lf 7527172400960118521908) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638576050203) (lf 1130504671874973722) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101304989) (lf 909804097522712588) (lf 15101304989) (lf 15101304989)) (lf 3539277)) (node (node (lf 12013838499) (lf 8634031091878768312378) (lf 12013838499) (lf 12013838499)) (node (lf 117111747322053) (lf 134701583761450) (lf 117111747322053) (lf 117111747322053)) (node (lf 1621353597059760200) (lf 108857557303318) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 819749693805658123))) (node (node (node (lf 1138699) (lf 131955757768790) (lf 1138699) (lf 1138699)) (node (lf 26941055131685) (lf 1966304) (lf 26941055131685) (lf 26941055131685)) (node (lf 112713566560397) (lf 7305577260705321746440) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577781975) (lf 891809489148756016) (lf 16577781975) (lf 16577781975))) (node (node (lf 945853788618653843) (lf 15033663516) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 12550856883) (lf 1130525561656688652) (lf 12550856883) (lf 12550856883)) (node (lf 1531272257522401300) (lf 909801897425715208) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3260711)) (node (node (lf 18143888187405) (lf 1117012566435643444) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685107381) (lf 1130512368859136032) (lf 12685107381) (lf 12685107381)) (node (lf 122610177982670) (lf 7010483405318030360596) (lf 122610177982670) (lf 122610177982670)) (lf 3391845)) (node (node (lf 12148056227) (lf 112163608428616) (lf 12148056227) (lf 12148056227)) (node (lf 47834058006599) (lf 1103490772705525816) (lf 47834058006599) (lf 47834058006599)) (node (lf 9224444022773874507946) (lf 891797395594592282) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 136350985707564)))) (node (node (node (node (lf 1335429) (lf 837769590141796359) (lf 1335429) (lf 1335429)) (node (lf 12282290339) (lf 136354475901004) (lf 12282290339) (lf 12282290339)) (node (lf 40136939708425) (lf 1130514570298343492) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507192058063) (lf 828752497295687716) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 95118293049477) (lf 131956831510630) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709976289488486540) (lf 1103463281693196296) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14966972619) (lf 7010483398720960593928) (lf 14966972619) (lf 14966972619)) (node (lf 1810621) (lf 909831585313407038) (lf 1810621) (lf 1810621))) (node (node (lf 84023517546408279781031942) (lf 112161729380396) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9002839869819446395028) (lf 134700107366420) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135254830145746) (lf 8781316788803793485836) (lf 135254830145746) (lf 135254830145746)) (lf 3506485)) (node (node (lf 8117414157133615939732) (lf 1008918478931460150) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 516129) (lf 137999715991588) (lf 516129) (lf 516129)) (node (lf 1603338648727339076) (lf 828750296124751894) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3359091))) (node (node (node (lf 2483101701) (lf 981886982408585274) (lf 2483101701) (lf 2483101701)) (node (lf 12416589961) (lf 126458065109076) (lf 12416589961) (lf 12416589961)) (node (lf 50032947060803) (lf 1130525565817438282) (lf 50032947060803) (lf 50032947060803)) (node (lf 1666396739890462770) (lf 8191183122324250886182) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1433735) (lf 6862963500321660567580) (lf 1433735) (lf 1433735)) (node (lf 12819243183) (lf 1103490769484300296) (lf 12819243183) (lf 12819243183)) (node (lf 15101141137) (lf 8781397851398063046664) (lf 15101141137) (lf 15101141137)) (node (lf 3178765) (lf 999907975907491910) (lf 3178765) (lf 3178765))) (node (node (lf 5973155861) (lf 1080992564972961836) (lf 5973155861) (lf 5973155861)) (node (lf 1107989974220161190) (lf 16442392598) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 122610245001371) (lf 738667310608580620) (lf 122610245001371) (lf 122610245001371)) (lf 3162439)) (node (node (lf 123705863938193) (lf 128655075131446) (lf 123705863938193) (lf 123705863938193)) (node (lf 15235375299) (lf 1103512761730449446) (lf 15235375299) (lf 15235375299)) (node (lf 131407143526567) (lf 855777391849848854) (lf 131407143526567) (lf 131407143526567)) (lf 900805696709787676))) (node (node (node (lf 1105927) (lf 1026932871938015243) (lf 1105927) (lf 1105927)) (node (lf 102815948431523) (lf 15034171482) (lf 102815948431523) (lf 102815948431523)) (node (lf 8634004080183119200394) (lf 6272523563778688778248) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9224480056518695862450) (lf 8781650069469870669862) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 11879456905) (lf 109961632350236) (lf 11879456905) (lf 11879456905)) (node (lf 16174686381) (lf 1130494775330652172) (lf 16174686381) (lf 16174686381)) (node (lf 14295916739) (lf 7305766411889671651336) (lf 14295916739) (lf 14295916739)) (lf 3244315)) (node (node (lf 120407060603027) (lf 109963242962996) (lf 120407060603027) (lf 120407060603027)) (node (lf 105016045559979) (lf 1130514567479771162) (lf 105016045559979) (lf 105016045559979)) (node (lf 1826911) (lf 720657306387398676) (lf 1826911) (lf 1826911)) (lf 3490133)) (node (node (lf 15235080355) (lf 1117012566838296634) (lf 15235080355) (lf 15235080355)) (node (lf 125907571875973) (lf 1130507971886301232) (lf 125907571875973) (lf 125907571875973)) (node (lf 61030076604459) (lf 6980042774) (lf 61030076604459) (lf 61030076604459)) (lf 918828887084204043))) (node (node (node (lf 614411) (lf 1053962168901124186) (lf 614411) (lf 614411)) (node (lf 1351106279510458404) (lf 126459138850916) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 13758931085) (lf 792708304429301768) (lf 13758931085) (lf 13758931085)) (node (lf 16712122612) (lf 7305766438277950718008) (lf 16712122612) (lf 16712122612))) (node (node (lf 5704687637) (lf 16107405340) (lf 5704687637) (lf 5704687637)) (node (lf 12550824083) (lf 134700106694676) (lf 12550824083) (lf 12550824083)) (node (lf 1098999269653364932) (lf 1071931485487562760) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3195179)) (node (node (lf 1279038238836817932) (lf 136354475704372) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12685058205) (lf 134700912672800) (lf 12685058205) (lf 12685058205)) (node (lf 123709958095008) (lf 738671708655091732) (lf 123709958095008) (lf 123709958095008)) (lf 3539301)) (node (node (lf 12148121765) (lf 1008923977697640520) (lf 12148121765) (lf 12148121765)) (node (lf 98531217785703672605851654) (lf 1130525564609478712) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906726061) (lf 6493992592248802672672) (lf 15906726061) (lf 15906726061)) (lf 837768490630152203)))) (node (node (node (node (lf 1335431) (lf 123157516566539) (lf 1335431) (lf 1335431)) (node (lf 15503646887) (lf 1117021364139409484) (lf 15503646887) (lf 15503646887)) (node (lf 57730333745221) (lf 138001863475268) (lf 57730333745221) (lf 57730333745221)) (node (lf 1080995317913796782) (lf 8191237164420267802660) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 7526974222789667537028) (lf 15436177510) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3288719403) (lf 1130491476527284232) (lf 3288719403) (lf 3288719403)) (node (lf 16040845519) (lf 720650714149552136) (lf 16040845519) (lf 16040845519)) (node (lf 3219847) (lf 8781650082664010203198) (lf 3219847) (lf 3219847))) (node (node (lf 5972877333) (lf 1008923975818592300) (lf 5972877333) (lf 5972877333)) (node (lf 34638441930791) (lf 137999446966294) (lf 34638441930791) (lf 34638441930791)) (node (lf 48934106603593) (lf 765688905285681164) (lf 48934106603593) (lf 48934106603593)) (lf 3424567)) (node (node (lf 2214846491) (lf 8412679167994082541622) (lf 2214846491) (lf 2214846491)) (node (lf 1441185969377509408) (lf 1103483074916057126) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 125909316706469) (lf 999887084514967574) (lf 125909316706469) (lf 125909316706469)) (lf 3449251))) (node (node (node (lf 4630618117) (lf 136351925231674) (lf 4630618117) (lf 4630618117)) (node (lf 101166882275464) (lf 16107864148) (lf 101166882275464) (lf 101166882275464)) (node (lf 58829979607107) (lf 138003608223832) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007251) (lf 855775194571587622) (lf 2007251) (lf 2007251))) (node (node (lf 1187857) (lf 1116991674103791644) (lf 1187857) (lf 1187857)) (node (lf 16040452267) (lf 134699301928968) (lf 16040452267) (lf 16040452267)) (node (lf 1008919579920498832) (lf 7305676339897124077576) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 3162383) (lf 122052770775128) (lf 3162383) (lf 3162383))) (node (node (lf 5973155849) (lf 16107536428) (lf 5973155849) (lf 5973155849)) (node (lf 466999) (lf 16442523670) (lf 466999) (lf 466999)) (node (lf 9224362949183415074970) (lf 7010528436916257636364) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3342663)) (node (node (lf 123156108116112) (lf 1080973874214535226) (lf 123156108116112) (lf 123156108116112)) (node (lf 55530505183301) (lf 1130504672948715562) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805189808295) (lf 999895880608120854) (lf 135805189808295) (lf 135805189808295)) (lf 1026906483658555403))) (node (node (node (lf 581639) (lf 963886877550231636) (lf 581639) (lf 581639)) (node (lf 129205167055019) (lf 128657491050586) (lf 129205167055019) (lf 129205167055019)) (node (lf 1679437) (lf 7305541231908302716936) (lf 1679437) (lf 1679437)) (node (lf 2007221) (lf 7305766430581369323562) (lf 2007221) (lf 2007221))) (node (node (lf 1450129) (lf 1080980469271134236) (lf 1450129) (lf 1450129)) (node (lf 1466419) (lf 1130500272888872972) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 7305793433487435923464) (lf 14430134419) (lf 14430134419)) (lf 3473693)) (node (node (lf 981870491076804746) (lf 112162266251316) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 103916399583387) (lf 1130534358689366042) (lf 103916399583387) (lf 103916399583387)) (node (lf 123710025195735) (lf 81369766215700) (lf 123710025195735) (lf 123710025195735)) (lf 3440987)) (node (node (lf 1351717) (lf 125356808634426) (lf 1351717) (lf 1351717)) (node (lf 125908377182341) (lf 134701986283568) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407546245347) (lf 7305649328194964455450) (lf 131407546245347) (lf 131407546245347)) (lf 981879286095626284))) (node (node (node (lf 1663115) (lf 14630871130) (lf 1663115) (lf 1663115)) (node (lf 97318390292645) (lf 16107995236) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695823) (lf 909801896485765128) (lf 1695823) (lf 1695823)) (node (lf 16712106168) (lf 891813887195267128) (lf 16712106168) (lf 16712106168))) (node (node (lf 117110136283283) (lf 1116991675177533484) (lf 117110136283283) (lf 117110136283283)) (node (lf 1387139475112869924) (lf 1103472078591655956) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1098999269653250196) (lf 5903624713299868942348) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3375405)) (node (node (lf 103914654638235) (lf 126455917625396) (lf 103914654638235) (lf 103914654638235)) (node (lf 4228341815) (lf 1103475378200330276) (lf 4228341815) (lf 4228341815)) (node (lf 15504023779) (lf 7010591491709087449108) (lf 15504023779) (lf 15504023779)) (lf 3309929)) (node (node (lf 15369412773) (lf 15034024008) (lf 15369412773) (lf 15369412773)) (node (lf 118211393167559) (lf 1103489673596534846) (lf 118211393167559) (lf 118211393167559)) (node (lf 15906676941) (lf 792721501253402656) (lf 15906676941) (lf 15906676941)) (lf 954862086377865268))))))
set_option maxRecDepth 524288 in
private def p28851 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d047b78fd900ba0a24242807712420a94345868704da3df47c48293046a2aac0648f4d03423e447c58b649fbf06840d28b4496833f641448f9516823e245924b418bae2d02385c70b05992d0634386810c96190c31785c316823f762d78a829fb709bc56a4f03808a3c0a7ecc2891f2a3e245cd85d70d0e1a043178a8c9faf2eac2d98c229fab1e8c35c4f4d9e9a0b327e9c0c514e62b5a7e8c5b30b5e30b27e7c6830d022d245ab85b31e162d527e6c685049a1bdc34f86eb1f0d3d7631b8f5d0ed93f2e069804d01393f2603a805d03923d6412686eb1f8f1e8c37b4fc580ba3d624f1c6850d02278c5414f0997562af47ac80c91e113f0e0cf816b0152022c7e0c6bf0f421ada7dfc41b17953ef603c804301393e663458689008601140cd4a73891a29ca354c4850912308a34dc6e90de21a6c35486ad0e7a3e627ddc6a31f731b0c0544fb781521afc361869b0d461ab439d8f999f3201a27dac79d0e753e4e37887690e793d660e4820c94e701e434186811eb124867c980bf12422ca45398aad018e2d9c08d8b07031206e2539cf95051224847c48f93017e3e040218b9d177a01e434586870c96190c31d82350b862f945c285a3052616bc53980a093c709144f14a738d0211dc2368bd917ba16542eb8a729f5f0e9428483fc9f27248403c8f95173a0a247da8f931f5d3ed6342868100e601d45a68bbd1e8a0af47d8c02904d53ebe7d582af00ba1a1405486c30d461bb47d8831d071a0af45de81c91f5d3ec602e86850d02082c7a781c3177a0af41354f939f623e4c7d9cf8b16cd24863428921070d3ec60d08b289f5f08347d6c5af17c93e9e32586430b8524867ca82890c96190c2e18b9d1efa3d6c5de81c9055e017418e820b0dda1a8c3618adf00e23eac341864f0c9a190c7d380a9018603045b38aad1dc22f8c1998b29046a2e145f282730b5e2f8428b850512413eae3418681090a12245ee8f0b17b53ea67708b669f4f2ca47c98f4501ce2c1c08f8be09f4b3c2c6144fa381c203947a28b4a9f432d547858b568e171e8c3854f9f891a02f25f8cb6f07322fc27cec6cb0f3a1b0a7cdc1a503522cf27ccc00507ed3e5e039807516953e561608f609f272d340d28b289f232d2c0d28b249e9701e40c48f4a8db31e3c36c4f718d0a1a040e9826a9ebf109c1f242899ee20a247af868b0d0e0b247c7c2931f130af47b04f879e9e0c741c34f818d0a3e1c1c34f7385820cca144cf811f122b2c1448b7b1ee606e40c48f8d9636046c5a14f8b82fa3da27c4c685070e08d41148f878c9e190c19942899f0e0a245654f8782422d0a144cf811ebe0a245f3823507322ff27c2c7a10dd13e0e3d186d49f033d7c7bb8f7d8d161a1c3428681052e0a6c03e82bd1ef93dfe14d8f7d839a09aa39bc7a10e6d3dee05486d51ef31e8c3604f778d0a3dd615b83889ee71a147a34f719ec20adc5f34f5f9ebe3dbe7b286850c9e190c7b6c3331ed70b041c44f698d0a1a0c7b3c07b02c13d9634283869ebf3d7c7b0c68507113d7e05780b31eb62f4c7af82b717ce09bc5cc827115ea013404e8b43046a2b2c0908b7b03123d827b1c20b0d9a1e3c3774f61963608d408d8aca9ebf1a141c482c1070e193c3218333068e25027aec7a70f2d3d6e34286811ea301f47a84f5988da116277ec07f1df93d5e36781c904163d5635486f09ea71bc405486a90d8d3d4615e82669e9f07241054f4d81521c243d086be9e97012c04e4f498d061a04243848318623c2c61d4f47815e0e227a2c6850d063d0e03d81649e83193432184090816126c28b4f3f8d0a0b141c44f3d8cba0f3c2a884f69e6f3cdc39041d78cba19ea0eac1d503ae195a3d2c14902e51c463d287109e77197c17383149e73073c017471b8f4e1c6a79bc7a70e1d3cd626584e89e67045419347998f3218da798c6dd0ea71e7c3a9475d8eba1e9c36d4f2f8cb219e2796c7630ed61c9a3a8c7511e571e9c3ae4f298cb219da793c68506ce0da417a82649e4b1b74389c79f0e253c8e014802b0b213c862aa8095036e066278fc1db057e099278ec2bd04c53c6e15d8264898b191431e8676897b12f405884c49e33196c2d0869309ed3c5e28f8f158992139a789c01500560f8a788c3671e0e01f40e682bd04c93c3e0e6828504c53c3618580e902113bbe1d78eee9e1701fc24a83af08b93c2616686e90f421c221b5c68506e20daa783c68506d53c1603284090cde101a781c06101aa01b2780c36f05d20c4a0e8c0b5017200ba0e7c1cf03a2195a28ac66f0a2a019424a84089dff019424a84069dfb125c22e4efb861e042277cc0650cee19a4335840e9def127c05e4ef58c8a194428b45678922159a33ec6690cf93bce2938ee11dd119fe32c867e9de31a0434289e69ddf01fc24a84548a37146c32385149ddb15d434c4eeb8ae21a62774cabd0a522b0a773c65f03fe16a2772c5170a2a19bc7714ed980fe0ea476c4ee3891e019421383a708113b862b98edf892215aa76ec061091e10ac2044edb80c20364216806c9db311ac246845483eb081c0fa802e9daf180c326863f0aaa0de434c4ed58aaa1a62769c1d304c51dbe3d2876e9da3153434c4ecf843e0cca766c4390a593b2e25284b701793b26076815e9d8f135c26c802e9d3f0b941bf83509c833a7c74785b31c813b160e982bb0445) (q (ReplayFast.packedGroup 6 0x1a27fcc0891ff21bc27fdc79d1ff54086341868520420dfc4ec50358d621c32819cbd3201e2e62818c07500e201dc817cadb205b29cc5e4502b85520a7c5eb50298b7a189a813c2b117a54096343862f0b7a2f6c5b783931805408e20b83f69e93122c7a450218d0626a280fcb711e162dba80ecbd7064a2ca27bcc00f01523de434e46fd8d8e092c3b486fca037406c5af500f839a403a80dc34f17a540661598b9a8e7f1cbc39f501780f21a04342828304cd3f067e080a8a02b1b04054501380fa3f92808c3c703e9403e340868500fa09fc1344b3996e62ce27fac64b0c861a047fa500d8d621aea805c34f0495402603a824aa00b185c32586432009401e7a280e70339401624785c0a0031a2c34386810d0a0a6c14c8fff856609aa7f2c6810d0a3f927fec6fd1ff31da435e4fe583a60aec13546a78ed21a9a0b1c015008606740b14b7396e62c7c09d8a9a96e704a40928a9e96732ce45b9812115813dc63158622920f1b1c05448fd892215ba385c2e306011bd6171835282c33f947fb8fe31ffa3dc459786f516d6068402d8bd71ffe1a2c34486830d021a140b281610052007401580e7033a241c5e0870b11fa303c7fc847f090a11746024ff9853e01d40658f4c91fb124c06980bc8e172f5c5e0829f00ea032c7ff86830d0202ec22e8c0511fa0b0c5d181c9049a1c2c37b48fd97ae2f0414f8075019623f46074907965e0684065805b0d061a043428ff104d6026c05d829d057e11646078c0500ee23f62428f4c8deb3ffc7b88b2f00b62f5c34186810d0a05940b08f8b005200ac073816715c62c2c03880c50076022435c86b70f461e8436086f511fa09ac05d829d057e11746078c05090a02a477081ad181523f6571807117ae1a2c31d864f0c861a1c3408bc1052e0a7c12681c9038e2e8c5c4822706622fac18a8907067623f27b8cfff0d16193c3218687200226dc19b833104363dc47fc4ffd9fc62d447fe89b7936e3bc27fecffd1fc6193c321900384360cda7fecfe31fee3f947fe8fff1ee22d345a8868b0d0e40041498227169f0e3c5a750018d0224ea7ffc68b0d0e1a0403e8079052e1fa27fecfe316922d4432786430d021a1458e8337064a26dc4c74ffb8dda082a7fcc22705253fde7f28ff6936f0dfc34089b69fef1a0449d82d715193fd62e185c7093a188a7f2cef11fc63f927f4c2e305fd3f967f48b5104da3fc47f28bc09fe730142428c0e9fe301ec340868504d23fbe0148f449fdb108c01c80689fd30dfc1be864f0c861a044db8331068e2a3a7f2cfe91fc609b45a88ab3165e3fac57180cd1f7a3f940be8b0b02322daa7f5c27304e22e241198bd69fd31a0c3428fe316a201ec5978fe782ca039c08d8b0a9fcb01ec341868501ce06040b14fe39ec23f8616282b705493d2e0678f4a9fbf2d2c2eb8b569dd33ba454e4fdd8d061a0449d892b124a245c284843918453f6e3418ee09fb3192c32186811fa7171c3134fcd892602f27d1c49f0ad53e7679f82a49f2303347de4afb81ce3d12566cf9115f62b340b48ace95f705bc0b58afa9f232bf45a2816d15a13e3e79f82c905493e1e7ef8b1d033e2c7a7c0c0a91ef21bda7bec7a10de924864908fdb15b53dbe341868117923c2c5e34f098d061a0422c8a8308be00cc0454b9780ba3d3c10885b3178d2de63ce86ec94eb2c947f38b0293c703240628a94924309d41388b808d631e7435846a38d061a04242848917563c2c5d4469f80b602a47ce8116854b3e5414486850d061a0449082a50d3e278c5d58b231fa601fc785805b175212247c48b9b00ea0e1c18e8f61017611740158f451692069407280a90d861a8c36581170a0214242b78bb093c73e547c0805d0d3e0a2449082a51f2a1a1c325864314ea08d431785c316f230e42d78f61057a2f244f18f088e431e9c3904b798d021a0c7858fd1151129d634f89211f2a0a2434586870c96190c31785c314ea2e5c7c485af05262e044f1893494eb192c31d86870b4608ec3458f6f16f23e24149807f127e09bc13a8bc715b62f442d980cd008629d4050859508de2f125bcc68b0d0e3f5c5bc8f8f12693dbe03086830d023c2c61c8b790b5e24fc53a8f7d0b2a03340218c17085201b27adc12918692de6136826f1eb62f225a0c41b18692a0e341868100fe3c2c22c846d15d11a7e5418fd91ede072414485d700ba01dc49082a50d0a0e1c18e8f4f0dd61a7c37b82cb04992a0e1448f6f0bae2d047ec848500ee24841528f951f0e06840d28f9104e22de434386810c96190c31785c3150616bc5798f8b16b93e460e4805d1f992de634386810c96190c31785c31fba2de27c3c05d054a1a1405486c30d461bb47c34f6f96823dbc7ec805d0512121403b8921054a3f847ad8fe51f222d940d080a90d861a8c3768121155608d45e88b810b5e07141064f918512248403b84851fb23dbc5a08fe11fca3f8c7ad8fa300ba0a943428f61015e02ec1c3831d0372059c7c88f8b02f62b6c5818275170208d47f3c11b15553e4603b86831f222d2c05486c10d861a7c35186d50d96053c08b85290a0215bc5e64fe59eb602fc06580c9018a2d945558adb00c2010c0368079014212ac0e04fe39eb63f940d08f911fc62d927f2c05d054a3d327f1cf5b1e8a039c5818f6902ce0a947c58adb0076022438586b89fc3) (ReplayFast.packedGroup 6 0x40b4135801f1f3d1cae0a5837d208a1a0434186c700fe3d240d4807300b21a1405486bf0f421adc3958841186b09ac0168c2d891a117260bc033011921060a58f4900e606a41be904500b202a435f87a10d6e190c34086830d8e3c2c32585cb00fe1a148348b9b0b6627940a4902d091a00cc831808a8e5701fc03986830d021a145e9826704d609b401681cd08b62e6422f846d006e023457a46c78a522104845852910821b1c15a909c8d8f14a43638bc9069e210414e81a91756072460b805907023fec3954c17864a41ba363c14b1e9201cc0d48841053a016429482b317ba032405486bf0f421ab40598fe51876183c2d58fd71dc6305c01c8069084230d2307c0a90d8e1da43c8860e9083052c2948c3b1e9206a40398059185a2f2415590051082301484880a90d861e743768f951de142460649090908321045e45005829614a461d8c2d17920aac7a481a900e6016484a80a901922f747bb8c05069e42642478c230d0a401461c85ad13c942560a58529185a2f2436387690f2230ec1558f49091e308c61d860f206f16b461c4c2d829614a461d8f49035201cc84a8c2d206d425606480c117ba405c575508b9fc23012778c2ab0d0a2eac4208c05071a0c7477848418d0a0d3c1cb884510822dc405e80db213940de02c86810d0a01f47f2826b1756007c01681c3039a0abc5c880a9006e1afc7a987a10b5640dc7eb4ef180b23d3a616c0b5029614a461d8f49035201cc02c86810d0a3f941358bab03860abc05486c30f3a1bb4105831d071a41bc1928c04829701cc02c86830d02052c6168ef100fe3c2c24c908908ba30a45e683a9183600e420b8a7315de03047cd829d05720b0c5f18bb104e2072412580690d621be27cdc07f09321a0c340845d0042422c3114ef1985a052c0398059186e3e6c14e82b905860b1415f8be31762302c5e680c90392069c84a8c29213e10f4778509f80b202a47a986bf0b561e8477186ad18363fb4624509589023d4c2d88c489f37124c6168c37029601cc34086230c562f8c7e18c49179a3e6c14f80c90d02189c2d5805920b630a48148bb103923d647a986ed087a1e7437c8250a0b703242409056985b01cc0d4905b053a0ae416182c5185a41ac5eb8ba321363032616d05b017602cc294814b0d061a0484f8f0b08b211ac84c84ad212a307c60984231859307e20e8417183d429602c84871f764282851c0c901822b7a850c0590e761bb41fb84171eb22e9284bc529035201cc02c902d1ede2f140608033090e425a84fc2b9213b0e545ee509b8192121c2d89056a1331a144f45097882e419283cc4171f6d416e29486810d0a41e4249862320b6423e3418681211d425634289c0a1233ddc5ee50798a52052c34186810926188c313862b0b563f0c83c87d5211f01fc22e802121151f5624986810c4618ac7e1908f0faa02f403180651fb11f565ee868b0d0e1a143ea50798a5206a40398f6f205a41e45e8848701820a8c82b4fc38d021a1403e826b003e3f0a3eac07915d60a5c13887d4a11f2f7406e908d87262dc2845c6830d0201fc84784589f871a2c34386810d0a01f4133826b017a0734845414b82963f0c05b82c5211a302a7e1c6851f860e246054fc38d021a141a7908d179a007c00d826a829705240a5807300b23f0c848829d05720b1415f90511782412c5eb80c1006609c47e08088a123124c34186810c46424403f845908ba12cc849c021017942467e185290d0a416e1c48c049f8714a434186810d0a0d3c7e1801f0036008405b80b904d6416a846c68b0d0e1a04342834f179a01f415f826704d60734249908ca11f12cc05e4fc38a521a2c34386810d0a0d3c7e1906900fa0afc133826b039a4224611848f211b188c05e862b2117034c14d50898d0a01f434082bf04d600b4341849908b9421e2d58f529f870d3c2948149029601cc02c86830d020fb42438fc301ba124c8428bc9205a01fc22c80c1006602f422f808b053a3f027e1c48707da14a403980590d061a04249908517922d94816807f08b2031c019845f1f860a7415190790c454216249864b0c861a0403e8fe521070afc7e950818d02188c814862b17b541fe6258509168541f65398aeea0f729cc57a505198162b8c2949050a05b2f3456d8529205941e63158bbca0ef40f46025075869e054a839cb6f0d5205ac5415071965e2cd482c84448d931b2405449e7869e1a0434289e6a0df2cf42948b34a0db2d0c2428b34a0cf409c833506b8d061a046018c0b1e1614a460250699ede14a45e6506797820aac607506581521afc3d086ad00d1418e22f8458a0c305847ef8b5e888b175c22250278552409a82fc6bf0f421ab402c905d8072105c034505b88ba2f224f3c5d713cd40a63409028a0b30aa41a7800b001a054c21f8250a0af10747dbc0591f6d41567858c368d531aa461884811875414e35f80a8a0a329cc602504fa0560a8c5e0504d9e9a0e4c5e0826f17113e8634186810906121c7d0504b8d061a042418487180a41267858c02a08f0b5c1335045a08a0abc1588ba2a08b2ee41568c0e9f4b3e9461b50378d5a40da821c683179214a452d504180e62e9456b803902d6022a811c5b3204540fe28b840e9ea73d4c106503d8bae297a80fc6830d021214244901ea077175c5e050398c0e0a9281bc4090822))) (q (q (ReplayFast.packedGroup 6 0x1a0c24b856f0a0201fc340845d07520e840168f0b06fa016434284371fca42241359045056602a435f86c30f421e74356873b1f3e2e3402c83f507fa105c2d98ba4886f1a0c24b807f0d0211741d0843100b23dbc21b873b0f3a1b0c054829d1f36409a1cac14b0d063e248028395090a41b4770812116e10e561ca8b21a0263dc2363d013074a124421bc0590d0615bc2808fbf07e90e5680282b1034e052c7dd84370d8e052c0d38073072a1c265918129175d0e5603e82b100b202a435f87a10e121a043428395016e2e347e18b2104d209b41664b218d861e7437686bf0f421ab402c802d03860734106820b0b560c947a08b210822303a7e1cbe102522ca25c6cbdb0d060e4c7708b6e872b0e5424d8fc2872b0e545ed46c7856201cc0d3805901521b0c3ce86ed07da1b1c5d58fd704220c9459a46c780e6016405486c30f3a1cec34183a50d8e405c05d856f0a022e341fa501780fa1afc3d086ad00b21a04342826b039a2df401b8069171b106c5d746c7874a01f402c80a90d861e7439d86830d021a142d983fd0a0215bc05d826b03863d4a21bc07d00e60164054814b0d021a14159900f182e099c135826d003e070c3638ad5086e308a56ac49b01be02f221bc6c10f461a7435f87a10d6e01cc02c8b8d15d200dc21b46c780e6016405486c10f461a7435f87a10d6e2b5401b82ab17562b5c1d286c6855701641554ad58d821e8c34e86bf0f421adc039805917222b541d280330d8f1b1c0444fbb856201cc0d3805901521b0c3ce873b0d062f245cd9017178e126c7dd8b24a02f016434183a50b660ff428088fca00b052c7c486831ff72d0c770812116f53eee2b780e5064a140434f4fb7883631127cac6c30f3a1bb45e9807d1fca2ee41be904500b240cc0e2820b064a2d0a7c4c49f13c22f147b8cbcb02522c925cbc3ed09022e5a778c2a3055a2e725e2c2bf1f852e5e8428bc893c3127c41dc68105723dc2307c0e5064a1a7a0a5c14b0c1e20ec4f08213178a302a155c5b31ea5084e1558073034e084a155c0c120f9084e62582ab0d021a0c7858c29091201fc02c80a90d7e1e8435b821317c629cc2468c3515dd084e34086831e16312c61484890556016405486c30f3a1bb47b58c4b055630a402c8bb1039216cc1098325167927860a5860f18961a04341883b1e1630a4244807f00e62f347f28bb1055e16cc5cb8f891816069c4f04b978c1e2f3441d80c91de20acc5f149e193c21a043418f0b1f6e30a24f0c6810d063c2c61484171db2306a41dc14b0c1e312c039864b0c861a043428c37172e02fc06480c117c62bbc7bb80791816305c5e685d7069e20ec7ca82b5017a123c61485c1189216b44f04f9581922f8c0608aef182e2f340538c4b1762072412886f90f3a1bb47ca85af18913e5605380591eb1313e2d989e0982f0acc80b4b978c1e30dc5cb8c0b02962f167bb82a4972f052c3078c4b172e404c4f38bcc972f052c3078c4b090a01cc0d38059056202a436087a30dee2ec45cb8bcd0bae0d3c0e48250972f183c0a58c4b090a01cc0d38059056202a45cb839517c52e5e03e86c10f461a7435f87a10d6e183c03980590d021a14159901704ce09ac577826d038600cc21bcc17011210dc363c147001d183e0a586c70c1e2f145cb8c4f01823e548284c4f8c1e052c3638bc5172e0a24155807f1e9206a403980590d061a0405486bf0f421adc7dd8f9517ae313c8284c3584e230d27ddc6c7178a3dae15a8840972f0d3c5cb82b50d0a1a1c31789e8989f09c42468c35a0c6305a607c03700d12f1630786c702962f146078c350182414415b8ffa986b052c363860f178a303c144807f0d061a0405d845d07520e8414e8f0b1e9206a4039805901521afc36187a10f3a1ab439d8c4f056e30d485285b320ba2e92627c14b051201648358ba320463002607c24306fa0d3c163868505a627a25e2c6c7178a303c06090511eee3fea607c60f02962f1414482ab0d021a0c3638f0b00fe3d240d4807300b202a435f86c30f421e7435b8c0f186a29cc76c848d08b2117422f8021074202f485080dd0b6641045b14c35854a300a607c8410d8d2f16363860f069e2e5e34289e9091a423a420c6810d0601fc24680df21261172395c5b1189d183e342860f0e56404c7b58bc08e57052c30782890d8e01fc7a481a900e61a0c340872b108202ec14e82bd056611748358ba317ae0ea42d980c920f23002420c72b0d8e1a0c340807f0d0a30d2144c289181d1cae30786810d061b1c785814b1e9206a4039805917a62e6c5e082af10823bc47dd872a9083052c5e98b9b055e1b1c03f86830d0202ec22e83a9212d1cae37682af0d0a0e3418e8b968c1f1b1c03f814b1e9206a403980590d061a0439580bb053a11741d4860f20260ad48348bc5177a00e420b80c920c9183e363807f0d061a0439580bb08ba00b414e868510820acc134860f1ff729cc851460f84da052c34086830d8e3c2c03f845d075211647a481a900e6016434280a90d7e1e843568f9f14e6183c4f484af13b5183e039805901521afc3d086b70d0201fc341845908be05240478f0915ae16cc3074f9f80b230c482e8c209083052c5e98841018240b2395c6c702963d240d4807300b21a0c778872b202641a481380a91db2417c5e24ef180fe1a0434280bf0182) (ReplayFast.packedGroup 6 0x1cc02c855d20262ebc41d90670ab52ebe2ae901300e601645d7849320ce02a460f84911815307e36087a30e86124c2ae90130922084a5d7c55d2026124c8338bae98272f04144884111a630125d7c07300b2156e05486c50f1e1d9c2ad4b738a3215ba4f0c9bd18092766361879d0e761b043d187430daa1574809814700e6016434182130ade14047b583f50d8e002c83a4213828e01cc6258bcd042630dc469c3a508891b1e361879d0e76404c3638bc88d47069c0d48c0a8abb1a147ba81470d061a042ae86a308fe20ec7f988d320911a8e2ae86a316e6302a351c55d01be051c341868103521a8c41d828911a6300c0328f0b180a26f405e82b31f5126f6341868100fa40ec43b48d385122e8c43dc6830c96190c1f685b30b96296a351c55d174601cc02c848d091e124c6028c03208a0a241d285b301521b0c3ce873b07ee1074606455d828e1a0c32786430d02157443d89e1137a1164785833720da3114351832513511166341847f0ad6051c0a2868b0d121a04354807f08b229cc76c8ee1095606646099073184e108446949bd8d0611fc2b58147028a1a0434283ed09121aa403f845910823b6425582b3183e406c4de487b88fe1a0c340887b1e92312c244848520aa3eda43dc47f107515762ae868300ce2ce22aec1470d061a142ae8baf01be276443d887f017a0d3c80c4baf834e01cc02c855d1076411405486c50f1e1d9c0a386830d0a2ebc80b80651f2a2f3406f900c9f2b069c2adc1470ab52ebe0a386830c96190c2e58fb7204a3e522aec493208a15742478f9e8abb069c039805901521b143c78767028e192c32183ed0b96408c5d88baf0ab9408e0a38683204640962d98a5aa047069c039805901523e560a386830d0a3e5480bc34f13b1403603e82b30179401603f84589fa7036c05e4fb78d061a144ec887b069e29845e382b31f6d3eee02c80a90d7e1e84356806900063d4a7dbc6810d0a01f413382d985b202f27d4d03d17813e7e05d80b5028e1a0c340868513b20d3c5e3904714c13e1e5cd8c1715ad3c265718c1717812ebe2818bae988702c40e04147828e310c81c8f771885051e0a38c431e7e0a225b9c68300ce30247708b729887051c597812918112d963418b6496e30fb47ec4b6f8c96190c340829d1fa5001605486bf0d861e843ce86ad0e7600141fa4b659dc22daa4e4c1451f0d26fe341856f119b190c326851884a31a0c340814b80fe11720a3c14b0d06193c32186810d0a0df40a380bf018e032406088cd086e0d3c4df807904a212445b28a831dc22dc45b78b6300ca272419b8b1f16f6308619285d7131d09460a58147018e03044df80790192233421b834f017e310c5b28a7304a12d9603182b5017926fe3418ee115a109461f686830c96190c340868504a2172c7708b7116f62d8c2eb8c4e919b1a0c7d444378d063b845b28c1715a10e565e98c1715e9094632586430d0230820a3c14b0d061a041ca834f04a23c2c0a38437119a3dac5c648cd80fe1a0c340814b092e1174785856b0042090c0a2868b0d121a1c34288cd13922f6c541808104e23b8414b8b6f033205ac45b48cd8d0201fc341849708b23c2c0a2868b0d121a1454180811dc212bc8398199119910de0a58251086e0e52384c2c31f3510de03f86830d02125c22e83a90ad611641a78685095e12ac60f89be828f1a0c0a58251092e15bc280807f0d0211741d483a108b2117c78583950552069c039805901521afc36187a10f3a1adc39d8437182600e40a387091ed62f6c54182710119051e128807f0d061a040a5849708ba0ea478583a10ade14041ca82a900e6069c02c80a90d7e1e84361879d0e7610dc60980390d821e8c34e86b70392003c0a38f08886f016460f83f484a3094421b4ad5858640a2128c14b072a0944341847f0ad60d3c3408685090a10cc21e89c51f3e2b546224b399dc22ce256ac2c315a93e7e1be864f0c863d6e19b89b695ab1a0425786229393192c32186810572189c56a85c684a30e5412889e7086f3d6c59a4251886e0e54154837d02961a0c7a0856f0a0231144e4870904a2183c59a49c98d020b0c311862713923f6c8124c45968604a462249c9856a0b2484042518d06052c7a0856b0ade14041ca82a900e6069c02c80a90d821e8c37b834f0d021a1438481c904a210e43078b431ee2187425789c89ee30164843460f834e01cc3074f418936127c6184437872a0aa403981a700b202a4361879d0e76052c341843713ce310c2b78501168240dc1fd4c438922052a002c00500d110de21b909d072a0aa403981a700b202a4361879d0e761b043d186f70daa052c3419059092215bc28083f5083a106c6214437872a0d3c21b82b51e821f5461d4f41872a0aa403981a700b202a4361879d0e761b043d186f70daa052c82c83fc886f0fb40a5864b0c861a0421b8c3b093e308615c8fd2886f0e541548073034e016405486c30f3a1cec36087a30dee1b540a5868320b212441fe856f057214047db83f487fb01643418681092215bc28083f507fa106c2d5862718890e560d3814b00e61a0c3408685072a01fc785849708b2117422f802d075210dc607908904d609a4159826d171a1a043418f0b0912308483d8f9f007240340464c0f8d0610c47b7848917a63e6c77082b9174b2d941c98bbc886f)) (q (ReplayFast.packedGroup 6 0x1fc785845d16aa00ac0b2469f8ab60544155869f086e0acc341868500f6059407386a913b21cae341868500f60594073800102c2175c4e146a98d061a1403d816501ce3e3234fc0010d021a145aa83fd00ca01f4159826705aa02f22adc2ab0d06156c2b783ed1199156e32181510c960fb42e590450556000402c86830d02002c2ad843100fe117401583a107523d145a98b5f1f9e105c24483f7113a1cec3ce86c3015203045398ace8ab7190c0a8864b07da172c82282ab00020584327864d0d52156c21b83370a3a0acc41b80750d3e175c7eb8c3713c22cd234fc6830d0a01ec0b280e100162d0c83f8bb9064a1a7c06380c110f5156e321864b07da172c0008b5f16920ff406f85b300fa0acc44d80bc886f1a2c34486830d0a10da1fec00120c10aae000816101760aac809872b07fa156a395c0bb0172054480988410d061a1405a816500521cac325864307da1702420c00102c22d7c4208fde8557000424880bb016a058434186810d0a0aac2ad8a5902ca00a413583fd87fa175c420848f184529662478b54855702ec42082aa93c3142452742ab8016054482280bb016a1a0c34086850556059401480e704d6278241bc6430c960fb42e5883b106d0aae23f80bb016a00040b086810d0a2d7c5a48b571fbe01dc60b826b159e070c06082aa93c300040b089c31f1a175c4eccb3502362c424eac11b1635270e0338a7491a7175c592487b96f63e2c57a483b97a616cc5cd483797362c943eac32513651cae3278643044608ac198455d855a2e6a22cc5b116b910de03d8f6902ca007407380bd01a2036c0ce44358e6e1ab20a8c4931075051e00086830d021a145a88bc100f63ec40b2400b835606bc59e400180023e747bb8001800203240a381510aba05440a3800b0d06192c3218681086a018c15a8841086e0a244f08c05091e27642eb8c0d0b8216b452c443782a20d3c0a384350d0a1a0c31d8643045619e44eb443582a2051c00080c100161a0c34088d315c60a245399076872b2ee43958c3084270cbc8104151828e0004064800b0d0605448518be7177a01e47f28b9d04263eb452d4213800203240a8800b214601e45de8fe51f4d05460a380010182002c063864b0c860e5421b8f0902a2018c80982b5179a2104609848f16822f442e085ad2085054600080c11f0e002c1ca8147017e1a0c0a8887b1f6e019443f80bd05a629820a8c14700161a0c3258643091e172c8128f9e801700040648147092620ec5eb9021092620ec00080c900162f5c1a78685028e1a0c05f90a300f220dc05e82c3150500061098001054a3cfc000c1470d061a140a89017000210d47a486830d023fcc1448c0b1e16122422c443582a2000423f8ae900c62b541618f9b086a300c2408c04886b1a0423f86231f36051c3418685069e1f544ea8839086a02f425989c295d30004033868311a6412c59c8c0a9507193c3218336937b09c448548d3828e1d0e32786430d8f0cdc81041518002084c341868102a23d242218445091212143638ee108b2407c785839318091b1e34186811f4911163418ffb1895110e7d58be682a3000410981511782110c7b784831f122f32221c487172e303c5e6415188fe2f12005cbc5177900061098001054a3cfc000cbaf0426051c03980590d061a0435180012026413c05486c10f461b5437b874315d22bcc36381510512300c7858c05137a175c22284430016003422f814f049a059c136827115c6034c05141519682413c35180730d061a141a7883902a6054400480e301ca059c125826d04e209bc541907116411b1e5798ae90d4601cc02c8baf04260004809904f01521b043d187430d7e1e8435b81470d061a04363828911a6301403f8a73091a30d457146c78d8e2bca590cb1b15ea2e640288b7c95e72c840004ae98d4601cc02c8baf04260004809904f01521b043d186f70daa1a041618c1f15d2124c3138ad50b56300c82b8c0c95d30b0c031814700e61a0c3408685069e20e40a98009049609c42498f9b0c4e02f43ea85ab01a62bcc56a905b15d1307e16190130d02124c3138ad50b562f1c82b8bd08003000410981470d061a1c3178a6096fb034c04e4b6f84d22b5e1368f4c80031a8c109807300b22b5c000902b01521afc3d086ad0d8e300c5d181c91ee23b8c6008fed18191b1e0a386c68003124c1098001178a2f02000c6a309262ebc10982a3178a00045e8842517951a8e0d3819f16ca1a8a56bcb6f042640ac5d7814700e60164341868501521b043d186d50dee307c5d1834f1072054c0a8800902ce092c136827104de2b5c7e58b7c983f1b0c3ce86ed00b23d3c7ac831d0b6240846064b6f87da124c8428b6f1782069c7df8000975f084c7e1400180e6016405486c30f3a1bb436087a30daa1afc3d086ad028e2e6c5e080690002000c0a9837f041527263418a608abb1b1c5eb4213828e1a0c2ae8063056a084c23f8bae8427084c4e48f771fb61a8a109c55d056a1a141c482130aba0ad48098063028e2d0460949e18512037c42089e10179304e3418baf81be21fc05e4b4187fa1b1c4ecc48f18051b1e3418685202d156e249848f18610ff62478bc684273ddc2ae82b52026051c0398059175e20ec83380a90d821b0c3d1879d0e861cec609855b13b2084c7b586c716820e9446983fc8ab7) (ReplayFast.packedGroup 6 0x1a1c14b86830d0a2b7c57785291216248411a82138c9e190c10940838d021a14041807d056609ac00f855d074205445af8b4916a2193c32586430b962d542d983370faa2c721d0c68501061a0403e82b304d6007c2ae808304861214784900f171200f45d1805d02a23fcc1448c0500e64114342868100fa0acc13581c318060e942d98b2f01ca0694007869d0f461b0439c80a91f5e030c1d044858d0a020c340807d056609ac00f84850abb037c24780bc890b1a14041868100fa0acc135801f086e193c321833702a2192c2e5848517562cd461d8fd70fa912160a886430c9e0cdc24286a520411216321864b0b961a0c2428bb917522ec45da85290b5a268a242c64d0c8614743418485134626747e8907f186112162948c4b1fa226ca21bc0df072b124405e408d9f820232041c0830d46226c5a84083886e3e5c000864f0c860cdc0a890610aba0e540418ab3180a2e8c1448b2f0bae1214072805d07da1a0c34089a520d6126c2b785011eae045a041c64f0c860cdc342834f01062eac59a83251325020e3278643066e10dc1f6834f0d3e035c04186a9064a279c5a146a58a5241bc1928bb081070d3c34186810d0a205c40c898b131e10f429486cf0bae10fc0728bb918963d040e4856f0a02183c08b86cd0d961e3c3ce86a50df61b5c007824b029a00c4041826d02ce027457a43958aba05443278643066e000432586810b960e545598c051746300c1448b2f0b66175c24289b0872b190c0a8864b0b961574830864f066e1a141a7839517562cd461d8fd7064a26321cac55d02a241843278643066e0d3c1ca86430c96172c3618bb90dd3175c4db46c38d021a141928b3316861b3c62746a993ce2ee21cac6430c96172c3408685131e26342eb83948d3f00043408685154e2a6c6108aca8abb0544830864f0c860cdc21b80010d062aac5e08b9b164a017407283250aba0fb434f849b0ade140408b86cd0f1e1bbc1198b81038a082a34fc68320d226a22aec64b0c862f1c2e5883b1365156e1a78844890b0c8c11b8bea88ff2c8c18f8b2a88b30b4c05e44458a5200043418685202e2aca21bc43705520a9c5d144378aba2f02004c24b001207240a98bab0a522ec20a3cff50c3d00060008fe10d0a0e24000c001028e2cbc5a886830d0a01ec7f343fd88fe120456a8c0287432d946054147828e1a0c34083fd1e1610dc80982ab0e12116434086831e1601fc0008685074211145aa43a18d021a0c03f8685088a000402c8683169a2c747cb8b5f0192122405486c30f3a1cec246825107420ea45a9841707ea1404284856f16b510de340868307fa3c2c21b84598016125c35444378d021a0c1fe8f0b00fe0004342843716aa0594073887a886f051c1fe86810d0601fc3428437088b05940158c2c886f3bc421b8431000201645af8b4d16923f3c24480c9091a09441d48b53082e3eec34d8007041910de34086831e16000402c84992112094401583a91e8a2d4c5a68b5516922d2c01c8417019201a435687a10dd211647ac43fd886e111480983fd0d061a1403d816501ce276421b844520260ff4341868500f60594073800102c2404c42044458d061a7c0a38437208a1bb4341868500f6059407389d9086e41140a386ed0e56156c24184850889156e7f886830d0a01ec0b280e70ab6234c03b805915ad234e594811b160d1cae341868500f60594073872b1f191bb60008b5f07fa2d345ab8b4900ee1214376889b83562c72376c0c900fa000402c86810d0a02a4361879d0dda2c74192820b03862dba420c6cf1082175c4ea484182362c0a367c8d3168511765ee8bbd0bae2f9a21bc0010d061a14249843708ba018c1618ad516aa01ec7b48165017a039c420445d8d06117434fc1ab0346002c7708b1e88bb117403d86830d0a0594073869f09261a0c4f0856b086e117403d868502ca0074073802b0d021b3c30e887b096a1022367c4930d0627842b78501028e117403d8f690ab61a140b2801d01ce226c15f80e11de201642d589c31eb201d40e486f11ee21da43678a59166a0c9408b4a598c9e190c19b800102c210f481049e188ba01ec341868502ca039c34f8147092610dc22e807b1ed2156c341868502ca0074073889b057e00ac77889c310f629644f089d894b3190c326903e93c3072403a8f7109062cf408d8b149137210405e487b9666046c58748418d161a24420445d80022c740948b58886f124c34586890d061a1421b807b1ed2059400e80e708ba0b0c05e884181ba034c0ce445d89260fb421b86a9028e156c341868500f605940738b71057e11744ec46a98d06190c3268b730015156e06380c91f66428a22ec3a5090201dc77886830d0a01ec0b280e700b202a436086c30f461e7434e86ed08ba156c34fcb2302362c022adc6830d0a01ec0b280e701c201640e4800f006a2be41928f4e88bb1a0c342807b02ca039c4e144378926051c00086830d022d345ab82a300ee10dc16186270b562d7482d81a300163b845a24437828e00045a6843716b21a0c0008ee102762d1221bc001169201dc151800b16b6426c5ae42aba056413c5de41478002058434186810d0a05441558b51051201ec0b2802b028e175c6168c04828f0aac0a382b317810aae0a882ab08ba404c15a84371081117615580010d061a04342855b0d3e)))) (q (q (q (ReplayFast.packedGroup 6 0x2a72041c00920260004345863b0d06190c343819f01062acc6028bc1022e2f5c11782290cf22e24149826f125214a47ed8c0a822f000408b4083833e002431d86830c86020c12582cb045e19e42228ee1036911165ee838f17e506d61a78445036a0e3c5fb444597c606d629481b48597092c1a78083033e00248098001155a11141658227071e2ac2165c001155a1a2c34186870d0a2a8c14982ca888b0004779424b8012404c041800115562ef4117838f177d06d6341868513ad067e00490131f2e06d41258c051782067c14485d720262f045eb800115661a2c3438681045218bc5c4829304de24da0cfcbd716d6032c0cf80011566404c155800b07fa300c02f82292099092e0da8213036a0024809864f0c861a8c2228485045e0cc412586e907262dea242d0131749111600481b50d161a8c0d3901305563e5c34386810586002c2498623090a2e941a784e5045e08a4149869d0d3e111433d86a516ce031456846a58196030c56f469f89022e3234ec05f17e22f6a222c0d90d06190c3268079014212bc222467b81521afc3d086b70cf62d9c5c28adf02d600f413980888cf724847a644e58d121a0c34386810d0a01140218f9900922b3423e88c9119610e446344858586124c06c901300c61a9403c80bc836b0024000811701070024000808302a2002411681b4888b14642b44391880214620dad01300022b2c4f38aaa822f08b45594083845a2af2005c49d15a9002634181171dc2045c0048b5700ee020c5a88b4d00162d3c0008a9d0c76192c343823508862d1c3178b5d0b462d4c2ca8a7e80172d345a88b4f16922d342498b5b1f42002c0008a9d1de208d45a38391018a06d45674391838a01743408f531e9a16ac1378627057e2d2a08bc00901062d445a683931689002604186830012301408b8ee107221a0c7708c0b0a5211145f5864f0c860cbc2948ba30c761a0c33d89a706462cba222c00115660354030863b0c961a1c3408685046a110c60085a7088a01f415f908504d610ac00b806c888b2e245eb868b0d061a1c5e0829304de249c2ca8c0c8887012476d41178012045a1c8c3911815045e08b8b6a88670afc31341179812049459740098d06045c7708009010610cc61d8bab0c96190c343844288670024041844507222ec432586430d0e18bc2e1843318910e463438390888b193c32186c71895110e31785c3187210ce2d78a88872318bc29489c8859709bc485424b88ba26da08bc0830426020c00480010d06092c08b86c307220e4c54f806100860334248856f059623321c8cef10d060b1c05d856f0a020e4c5b18b7b203e2b4406286d6859710ac03641179de2069c3418b9d16ce110c02e82cb17c60e44248856f0a0210cc594901d01ca3d8c08b443380fa1a0434281c3038a09a41438b848743017410643918d062b7c06182c7017615bc2808390858f01f434586870d021a147bf82668497020c00482c707421b2c34f8061049601e406683948497020c00483a10d52020c778824a87432ef44f38be68013020c34586870d021a14004807d057e099c135801f039a0a6c1d080cf1f990e8604180090d0e1a2c340807d057e1a14133826b039a0a6c00f843307421a7a219c001155a0e860668fcc859714a43a14009810600245e4834f04260b2c0008abd036b010c24980d500c201b40da81c085972f245ee868b0d0e1a1414b8aeb04e2243a109d08d17b906d632586430d0210ac25a869c8013020c34586830c96190c3438681092606d477080dd0d8a1bec1d08079088a018402180090dde084a004c6fb069e03743418ee11de2069c039868b0d0e1a142948bb100ba00243d186c1086602a41c782cb0dda2fda219c6831dc230fc344863b0d021a143268481087a10cc61489c5085611dc7818c1b09fa2c5427289ce801301cc36a86f7090a0022222c6831dc200042228ac287430d3c0418ef1034e01cc34586830d0e1a0434282970e120e8413880c512161f4c4868529087a2ec405481c90df91c2600086830d0a3ba44de8a948df70d3c06e86831dc2000434586870d0a19345568be300c214a41098839046a0a4c5c2890b04e62b7c02180a11e9601b476d8f3d160e2f645f084e513951b1606e86831dc2124c77881a700021a2c32586430d0e1a045558bbd17362f34030805d090614a410986c500f2010c377c06d046a10ac14985c7014212b430e46c58d063b845e6807315b6031405486c50f1e1d9c2ac8bcb0a0a2c920dac083036a2e74354c39316c506d6345808309263bc434186870d0a1b2c2b78501174a0d3c0da869f0e860e4c35486d7071e0b2c5b486ed921e08d414946d78c1e2c7a0dac0830d963bc424986830ade14045b387430d5206d41c846a98c9e190c21e8f5a8723183c594424b80ba069c039868b0d121a1c3408685052e06645d2834f03920e44354839315a209c4062890d049610f47c0469f80021a7a1c8c34f00021a145568b6715be05ac45b827307222e1411a8bd48d9b1b1405446cb81061b2c361c6c30e851b2e327864317c61b1e29486c68d4b1a2c3448687052e06645d2834f0d4a1aa4361c52907262dd2354c6830d0a242c1c9827115a11a96341868516ce2b7c5f1816b0a522322351c001155a1a7e1c98a9e8d3b171c30e448584da3ef47a58167162a038c0a643a18d16) (ReplayFast.packedGroup 6 0xfea107c05d041d084602e8210888301dc220408b80e2022a047c071011d045e32c81168de31e7c3cc46ef8f3e1c7a376c79f0ee119e63ce86788dd31e743be46e78f3a1b9a372c7a120a51b8e3d0878c8dc31e843a046d78e6a1cca36ac7350e511b4e39a87188d9f1cd438346cb8e6a1b8a363c7350da51b163b587628d871dac3ab46c18ed61d3235fc76b0dc11af63ca87868d731e543a546ab8f2a1dca33dc7a70cf51aa63d387828d4f1e9c3bc46a58e5e1e4a351c72f0f011a863b487908d3f1da43bf469d8f1e1d9a33ec7a30dc918de3cd86368cf71e5c31b400f8d56003a33cc6a1001d075e33581d68cef01f478f463b80fa3c6a2f7c07d1e3917b632c867c8bd7014478645e980fa3c3a22ac07f08a9029603c80a4814301e405045a38cb6168a18bc65f062d0c6632f831888af01fc22b445b80fe116a2f3c6810bd1088e031822284d701f4135426380fa098a132c07d04c9099e03e82668b5301f4769426980fa09a21b3c68506cd13e632e84f88a771a0c29d45a78d0217b229ec6830a7914fe341853e8a731a0c29c440980ca1022036c06100d9027e03c809e813b01e404e40a380f2028a2d0c65b0b41169632d85a88acf196c2d245418cb6169a27fc65d09fd13ee32e84fa89ef197427b44fd8cba13f2242c6810bd511fe34085ee88f71a042f343158cbe0c5218dc65f06350c4e32f831286db1a141b643698d0a0da21b2c68506c9117603d8ec882bf01ec0af415d80f60572222c6830a81102e032840a881b0194206440780ca101a21fc431007506d603e81b4887b19a4794443b8cbe3c02207c3af1dfd0ff60318ec487330004560432180022af217ec00115710b2e0008ab085570004556428980022a7a109c001158d08361468698833f0b147e641958b1a00ba0c9c5f50d31059638a87950e05058e23d8eec82c3065434b8192828f0dd43018292822f19ac33b40a98ae6159a046c065081d020e2b5856d09b614fa020c0dd098100f601e8daf064238ca01ec325063e370a01dcf770011002e39787448013020c01e8009088a3012004c009028a193c321803d06620584041807b00021a0c3428077022e3e2c7b4816502ce05ec014801d00822cbc5598bd715c62c2c02d80d5018a00ec04690131782175c138828901120b0c00583fd0d7602f41118c030f3a127c2d5873b1f5e302a046c009022e3e2c0208ae31ed205ec585803b165e016c0418bd7007a2fac341868500f60594014816700ee193c32183310d0e1a045d18323011a2f0413582bf0c5e26e2046c2a1018a3d3c1388ff88083045c0048f6902f63e2c03b81450c9e190c01e833102c2020c34586870152408421e8439028e404c155829702c6016c0d5819f045224844848321170e2c245708041018a02320cfc0090106045c0a28161028e404c05480d50d061a1403d8165003a11741618fcc82c72cac1c78b28828f00240a2864f0c8600f419881610106045c0548f8b0d121a1c0a38163088611f208bc03d0106045c5b58beb07322f5a08bc009010600f41658f4501ce045c1c98b69023a2bf208bcbd5023a2c1a01ec0830012000408b8abd180a2f7459a822f046a3bc402d8bab17220c940e2820b0de21da435e819f1f163da4575816700e2031413a803d0111067e0048083022e084c60241178d1618ec3278643022e08bc11a8337033e3da40bd83190c76190c33b834a833f067c08b82fd165e2e8c5b58bd7181a2e240d080cb1e8a07141508077028a058401580e101ce2c2c020843f1ea6083421d847e887f16ac2d88edd18050bf63278643066e01dc0a28161204210fc0cf8ef1059601ec341868502ca038407382fd16c62d8457e8325038a0104105847f801e1a9c37842fd8d061a1403d816501ce0e4c08c8b0685972c7c1c98b28822f00045598117015301dc7b4817b02ce3e2c0008683155a2a6c4f18a9515320a8c02d81ab00760b2c04486b90f461b0405484831dc22b0a165c00104da09c47f88aaa822f000454d8a9f15f6046454c4083801205140418ff7045a020c8098116849700ac1f4415180f610da041c00900f60004345863b0d06193c3218685066e020c7c58f6902ca05ec01481b502a22cbc5598ba315c62c2c5e0823704663fac5f5831517124004191824a82a301ec341868502ca00a40da802b1ed205ec7c5814502c21a2431d864b0c861a1c3268117046640042d181510b863b8476e851709f2121417e847d05962cd45758b91186e09cc7ee42fd8056005421683e684970bf447d41b58d021a147ff4163849640820a3c1b508fd045e0008abd1556175c0a88aca810700240cf814502c200040418b2f156630145d18b6b034201dc1198b89181a071408b82431fe20acc78482d70186051c82282891fe616bc7a941179782175c0a882888107002403d86810d0a020c004864f0c860cdc08b823702a2035c57d816300c205140b0806d085619e45f98b35023a2c4233cc6cf090a175c58d811d17f91396073802e82c7011403d868b0d121a0c3428162890b20dc5e342cba0421b3c21c8999064a2e6c2eb8bb8828f1a040a3424b887226620dac321064a2e820cfc05b00ba2c8a08bc14502c201ec00086810d0a2af40a88acb0bae2aac041c2b31fde09aa004c0010012020c5a88a9d022e2d341178b4e822f020c0048001045a)) (q (ReplayFast.packedGroup 6 0x2ff61b98ed482a714a40a94381835e0ac41c04bf789ba2fce1db865697e314dc7774283856a0a0c0e9826497cf0de40cc898d01ce3d0a5f1c6bd0ec11d763ae817482f3021c0bc4be189a62f763398656852b0a542174bdb89ae0f925ecc66d068e3cba5ebc3c117ab15ec2cb4bd3889e11f25e8c57f0b412f362e685790b2e2f2e2318bc98d821dd2570c5a30b4201545704bc786f2180c04d8296878f0f1c1eb802e82f305e479884ec849700541254bc5809e02925e0c57b0b322b5656a8776840701e403e860104060a625dfcf2f177b02d4059807f00fa1914334847e977303d45c34bb5902203e43e34445816a01fc03d86470ada11125d8c637175f1b0c2734bab8d8618da5d4c5f90d3111fe2d3847f0be218925d2c6110c5d2dae5b58716974716645cec6ab0e292e6e0fd829097330b840798300972f0b8418043918cde0e425c8c54b15852dd66a382731c352dbe03e8b6f16ea05ac0b68d6a96eb2dbc03c807d1a0a05a469447ff80fe01ec2a28b748f731ee407a80f30ffd1ee63d880f70f712e366aa8cfb02d6355a5c4c6671e652e1e264852109d12e162bd8245170310e42ee4b7d86022dee369875890f701e4011801300f621ec0b04b7589aa14fa5b9c5fd052d2dc635e872496df01e403e807b1a4a37740b78d62934712044d14b6b8d8613a25b4c3d904112d9e03f807b09b614fa395c0b307090c9e395832696cb19ac7974b63809e02820ecc1d903b6195a5b0c65703b63c1a5aecae306f2027a5adc07709061b925acc2ad035e3ee2065c0c50196314a0f4c1c503d12d4e1b1815c96a312742064b4f856609fc0e68262969b011c0364a9b89b62a6a5a3c54f136f134c4db4b458af6166a5a1cb2b017a01ec7834b418ea61e1259ecd11025233ea59cc0650a352cd66e88dd30b5e36b2599c1c71b452cbe028810e965701f415e80bc96530adc1c54b2584e20b32591c055005d2c860e3827320112c7e2c486710cad0a7e05880af0c45093614f81c704de093257ac49515e92c76173837706292c6e1b185ee8dbf19b41a28f2e88d3021c23486df02ed0a2e14580d101412c562bc85988d4f1a9c3b64b118a9e15da587c54b0d312c2e2a584f6961319b47974b0789b614ea089c0e702b90436089801502192c0e32885a096030af41c54afd8ac2115a57dc4d509ed2be62f8869895eb0ebc2044af38e261c2a577c6431e512ba61a4867e953f16140f985a287d72a7c23343e187c200641f54ae381a60282570c3a907c52b7e7948ad78c8a168a56ac6d305fd2b462a284d509f12b3e1748f06959b080c18c4acb8ce61472563c4d309f50eae32885a30b4201541d583e29587134c27c4ac185ce0c5a55ec6a90dfd2ae679b870a956719cc1984ab184b60daa556c7530e452aae2c0847a954f151c22785389547152454d4a9f8d521d1a54ec6730a2d2a6e0ac853a95330f4c78c4a958b0a00ba541c5850b0600ba53ac4d50a710b6616882d894b30dc434c41b7836e02f24f3c1050631278e07c817693c31d3c4ecc6cf04f5275e0ff831293ab1c8436d49cf84b6179a4e5c5810b45272612d8364938b0b8c1aa4937839a0992493c07700ea26f201ec937007a249c71e49c3892212ec05e49bd8af617724dbc10509f126c6265852c8dbf1ae436f473d80ba1cf47da8f551f72001c1d049a78a8e14fa4d2c04f013d06ae0d581a5134906ae0d58d91035a37a20d5c1ab034e06bc6c947a181ba1e824d2c1a9034e37324d1c3a5083a0fde1fb8435886a01a24cec0dd0729264e01c80c9084601a24c7c58708f526362a7819c9317010c04f4621857218ac2498620926f00f46e44927864a0c8c73c49218c0611f229ac53508b9243605880af0ed6161c311490b89b6150c2af853891f7039c0bd815c8e5f0a9c0e4872e8f2317cc3c840ed82ba3d9c0768538832b163c0ca48d38b22195a466c5530d31232e1d983b10cad23261bb8312918f3bb40de48b7851e0f8a44dc48f081121ee08785530331210626984f687f70fec107483b85ce0c4a41bc5f50b4d20662c085a08f3f0e241c583730f3d205e31582dc8fab18b434c47d38af2166a3d3c0bb097d1e8e06d84bf098218b477647a18ae606fa3cfc2ef1e0d1e76085811301d20c4a3cdc6250c46161c2d3479989a63cf23cbc61301791e5624f876a8f270b1477b47918b02169a1fdcf9307f51e3e2c385c68f1b17c42d3478785c60d423c1c55109f11e0624784068eff123c25f477d815e0e2a3bcc3a707c51dce01683e48ee3196434c476b858a18923b4c5510d311d9e0e782088ec712741d384088eaf197c32c834a8e9b19ec3874295891e0232148c2950d2a0a42146c0eb1e79027602680cf051a063c04e474b858a0e2a3a2c2c501791d0e1d383e48e83034c23b80a08e770e9c1f3473581a60272399c5f7052d1cbe0448ffd04990a3e1d683ab0cad0836147820c8e571c6c387472981ba12fa19ac57303810cb6196864906691c7e1088f9307ed1c6602e8f528e130a8484d469b80be1a6a28ac5150a2d1c1e03a900a8c1f0ab4307470389063eba37ec6591df11bee3428f108abb01942ae46f7854e3f22034c05900d10536039814c84170174105424f80ea093a126c0750499053e039814e82a701cc0a943f980be0fe21fbc05f07ed0226038808887eb017c1fa43fb80be) (ReplayFast.packedGroup 6 0x37420d6c1a1087e0bf42e480570002155c2088065025204846c58c251c1618c477688090fb5015e2ab8b390e06104405c80ad097e117c031806100ae0074008873d083a12246c78e731ca6375c235847701920a840d68ebb1aa62d6c019823b0d6e022c187816702111cf62ab8b390e06104405c80ad097e117c032806300ae00740088d8b1cde373c72487db019206b4150846b08ee3aac6a5807709062d6c0198f4d0d6e022c13a81671df6388a381c4111ba917264df82fd80ca0184641843f0342155c59c841105fa375420880b9015a12fc032806300c2015c6658ce7190232d424381ad19ea10542d88ce108d611dc6778c610e06031439e42fd8342019403082fd19ce2afc1cc85570b9218c42088cf5082a3384404869885fb06842ab85c90c6210440308c4f19d2202417e841904261a6217ec411189e33a4032806105fa1a623f1c419083e337a3e1cf61001118c63e185768b9301940308630887f0194030843f0b9218c66378c7318e1172621f8d8d00ca172221fc1a1087e019443486310aae2ce420880b9015a019403187c30aee130c31585c50fc6107420d8e531bae3b0428485b310d91f8e03287e3084a2da2434c5571672104405c80ad00ca018465487c30aee130c3158cd119ce31f4282886899a3018c03285c50aae2ce40308cd1190232d46ee850910d933462818868995301940308c8399a2334c20c8cd4937f0194318443f887e06823edc7db1d46109475247db8842108c759443f8822019421f8ce91daa1e8e2448c2508423042244c417083a106c754443f887e155c2088699091215dc6b54489887e1a6405c80b7015a1e8c3ea860305b906862088ec3190606843ed8417083626fc24485711d4d26fe7618c8303421f6c20d89bf195210747088ccd8242375a590c2a7164132a62b987c31d0916765ce859c937f104420b841b137e30d66748c18937f106c20e84170002104434c88091d511f6e64181a10fb601942b989bf16d3373c0908e0a96bb0a9c7e249bf8342109464187db0ae61f8e03287e31c19202605c80ad08ea394426047e380ca04846e847db80ca3ac42128eb68f870074008830d03160422244c021002213d41f7c54d07c5068664187db0ae636bc6418ec30fb615cc032806116d206841f7841918fa049464d43ef834215cc0308c85024a327a0f0cceb0826338a0d0c06500c2339c7748061137e15c405684110172130455f8b5d18c2008400883e519ea26fc2b88ef3061a00740088ec900c6018465a806519ce16c44df85711de615cc64e80c300e232040d083ef199a18ac2e28cf704621f8c40482af091232a40f0871887df018c0308cb500ca339c2d88695018601c464081a1016e007c16482a10c5e0fbc1388cc104c609941af83730c2232340b587c287df015c3f18f4d186a0fba779c061157e019467384110d3233d4728841519c12d76056801116ba2b8c76ec5fd0d312da6032806116d23b74778cce71dd3338420a8cf49dbb2da4627c06500c2313c66f841f19d53b6e1c28cd6989f01846274ed580ca018455f8ab708262ad2769cabf08322ada627c4130832338a5b4cc831d861f6c4df841108ea33a4775830d189e0074008801f1cae2da40844c4f9d86320c3ed8475082233a44df8eeb061a12bc05b80ad003a00446278ccd05ba3b261bc8108999b01940308ccc989f018c0308c4e937f02e403289be999b33346638419199533a601080110cba196c1f347db80c201946748cf3083233e221fc0b900c200841288321887e0c821f7c3ef0fb531162ff8c449d8b0c3434c4c8399062202761cec300c201942e48c6e9d8736340308ec318e710646394ec380c231c25b4c37916d13ae62bf85a29d03194432285189caf0074008810f0216197c6224d8d883a106c6c745c99b1a10946c545c58b9219142e246318c62109420d8e808c6339fc20e8e868a1718d4318850a9cab04846af4c358cde30d2618c1c51861394601080110bf617e41f2488f86e60e22407c3a508811fb63f6880f03ca223a725c1e50b390fde006800307ed38f62fc85a09c3715e42cb4e0f8c021a6261cc66d068a30e26f4c66b1ba53776032806119ee16cc6734d9fa06a0b32641cc831b3e3ca26eac8690a4621226e9c0651b93134c28c4d9f817219ac2b64c839b3e37546e48c83015a07040908e0e9b3f37246e98c83015a070409d8d9e9ba737240948c8380ca01846798c830a0e33a26e4c0650a3621a26d9ce510a0e36ca6d7cdaf00c232746e1cc75025632526d7c0611b5e334c0928c789b5f018409e81231901368e0918c649b27046463c4d6d9ada04e4090812d1ab535b66c98d6d024e355a6c9c11b0266365a6c8c0ad038135ae05c80ad098617ec25f4d639ac6395472585ad1cad358e6b18eb70b5e3ae26b1c5b10b663b0a6aac7110601351e0ef8c4f859208ea625c5b11b3531261b78698988b0ddc76a4c3f8a921a6261dc0f70e161c5c3618b869873018c61bc2e7066530d603280630bcb15fc2e345e38bc617942e0473d85421cf2618c2a10e311a6e34d83a0985b194432a81dc98530bbc613c37106cd308e1d1841307e930860e282af0741307e08781091837154c27b4c17808603340364c1380320084013802d1d8e13ea607c1d10811303624e8408981702c40578626981311bc602c3a908a9))) (q (q (ReplayFast.packedGroup 6 0x10f4534857d0cc617743c286f105c22f644d54ce18d0a25e42a6877113113356597810f0536005c159826a99a300a4015826b0176052a636c02b0032043a4e2c4dd005d26c60a489b11e5a27125f0cc6d0c5e0acc2468be099531b0c3ba4c6d89320afc5f04be7876e0ea42d042bb85660aea5f0c26b005a052a5e9c57f16b12eae0fd85a496d319ac2894b598cd217025abc23705352d4e32c86850cae309c336838a969700bc17b897389be195a440c4cb13621d44273444b8c721a62140c6830a8e0a041bc844b12961a62225c44b0a8e2202225c07f0896111c4b9809b06f2055c5a5826b16a60acc5ac4b4b803e073416c829a92e7151c0ac88819dae14ea140c281147e0a162578a3085030a144b981d30a8e14ec27186510c8e18fc2638b07088e112c03f843116ae2da41408b4b11020d545a981cd0a820eec1e884070b96294c4f48a0915120b8c78b857d0cc62eaa440c24313d2294c53f82e30b8615ec54485dd0cc622025e6c6f10f0a1772140c6830a8e074c223844b0d320a042568407210618ba5b4c98716bf12bc4bc4b5794d612bc5464b5384d62bce05b802e92eb0ce479749738a8e250e29d863f0d06296236ac33b172d0d561ee82050a810a161428447048601fc36a835516d2074c2578b53028a27a451f88f71286271407c832d0e460ce4579494393d226e451f88f705c6271419d894292971964548494381f21c8c389830086ab111c03f84af11520d52440c6f10f091b56257898686ab12c45ab42858a8e1a0c44083550cb61a64142846b0b490d5603f844716d22d4c0e98145048610c41aa8a6b14ce15ec2ee878b0daa27144ed4355929625cc4ba857b0bba1e2c36a835505be0b944a183370cda25da440c5470d060dc434c825702b60dc42368447089601fc5af865911012e1e07c84ef1e6205ca0d0c1a109dd0aee15f862e83a7074c15d826a96d302bc135802902b92d7e5ab802f01be2d660fc829a96af094c05e4b53857a2d4c00e80bc96ab196c34c4b4b857e188a5a4c54f17cd2aae1df8bcc953701745ac4853892215b233bc6530ced1f6e03c885287df17dc1f7448989121f6a0a9c1a902a5272e2a38bd28e0f19745f042a985521c1a493c54918d9215e2a28856888b19ac22240cb8192032a445c5491535216e2fc89ca8f8701cc340868300ee2d5c7858b5500ea2d2c8098b4921122d7c325864310b502e634080b700421a0c05c814b0f851fae1748b688fcf17cc5554057857a015a101c375040516a615d85a88faf2e1c64180a08e0b1f9c2f885f311161ff43eb807100ee01d42fb87050fd51f9e3f388aa9127401422b84d5075213f23f3c5f90ffa1f9c3eb807700e211943a386a9124e224a641c017003231ce13280bb08ad31b60ac853c989f123422b48a18d2a1a4c444c1590a76195478347e78fae01dc038807511421f9c2fc88890e0b079413d87050d821192622c07300ea27125c3c0af016209940168456957b127c4ecc2bf0179216e2d985cb11391f9e45085fd0fcd21660f2827a90af056440047d78fae17e42ff885a8faf1f5c42b85fb11151f5e0388075170e1f5c2fd85f511421fac49381e513b21e2a3ebcb8700e201d442d87d70be2079442c827b157a249a5c3c5fd0c06216a405c0f7170d1ff63fe880c900b1bb42cc47fd8be2202c2fc8807124e1e24360807700e217ec3fd84670bfa1f3403a878b0d9e1ff42ca827a8ffb17e440385f11016249c3c286ed0af617ec3fd85970f121b14349807300ee0eec1e187fd100a13da61ac6471e51201626384d50a5a20125b4c36f06c919de1b3836d06e219da5adc6530b8d2ce62c085f30b4526fe174836f06cd0fe61d183f88d37034c05143f787ee1a6a4c5c051022121b61e18b4490d7152c27c48698cc62a2a42fc13718c9214e03080cd0f252026066898a9003135429d47038cae0a3c373c58b005d18ee1d387808c63074c31d461f8a9e0de476e461d8396088a2f4c61d0176187a1f7c25b05250e6663881271abd082e2908a2e8003082c0008399083610746eb439980c2320420c8c8486af154427e40ad8996139a02bc3570bd10006000811b0002047c0308abf0732082c00080f1015a046464e805719c207040dc85750ae613fc59c8cf30a12217c1de80f70782214c4008c4510d5015e208820b00c200040788119193a018455f8399015a1b9c4048cef1b220fbc2b98eed167233cc28481b902fe015c646420b800218c408d820a8dcf0084008846b1db22b441f1420b80ca1c0a0f4c275038a0a8443486bb0dce2de40f4820b05f60c741a5486984ea0222433c2310b451cf62118c108c630194030800119ce0184032811f18f917262a98ac287df0084008854b07dd11ce03280630cde171a21fc2451d3d0bf603286510c8a14720d6c01d1e860dcc0af41a18eb21b4c18240578a7a14a4433400180021044010801d0022015c2a6854f0a960f8c0d0810b0359068600e80110216019403081a118de10846c241a18836104c6364057800206842ab8b39082202e405684bf08e6015c6ea81ad80ca01846388d8b082e361a02bc0010d121a4c20880b9015a12fc2a88e5680030bf40d6841d0836375c20881a1087e0bf400085c900ae06b420b841d083630d42ab8ea91b1e20243188eed024238420d6c2fd00ca06b4381cdcf084a) (ReplayFast.packedGroup 6 0xa0604a82810e9f2f9c67042818e8e0a0456a874e85030254140867a914309941b2474f96be1d1e04a867b891a4012233c6390c7a170204ac467147602542fe85fb0cf6119c4718747012a119c218874f0af622840f288db010e22241df88f492670ce433f48f5946223c625a89f491b717ec50748a18bfa24723a7c5f914691d1e23389688a67090c4de4467812a17ec2fe84310cf6119c47a85fb0d26260c3a3874f0a6628823a7c5f914f51d1e2fe893a88cf10c4233874711421d3c0f283c3179621b23a7c0950bfa17ec33d85f90e9e23c23a9cb7d09dd1d3e04a869308ce1d1c4508431010e1d3c1de85f90ea5228604a85fd0bf619ec46d84670e8e02542fd85f9143a079445083c113de12d450c48a181f233a45a2474981ee14c629887748e8f02543a385fd087a25023a3c7470e9217f449a85fd086224bc25a8aab12251d262fd85fd122d1d1e2fc85fd1265119e04a85fd0bf619ec4608431012a17f42fc85fb0cf622843a4897b152a0f0c2bd808708ce1d1c35485d90c0e17ec4a189891b162d623a4ca9516a623041e1808708ce25e43a484b50dda25fa5a9c5f912f52a562fd895e914302542fe89008cf71a4c3eb88a088cb0b843a686d486b30b84332867a850b16942d183dd1529025604a828506b1094e5ce8304812b0d641298b8716a631cc1b9854719d6111c0ac84650a76194432a86fb06ce150415e83dd04ca025400f8b2a9907194c37d4b5386b212bc5a94bf384360cb25b5c8671e5d2d4e1ac84ad14e225e408b89ff01f229245ec84c90a3e2dac5a94b8786b2151c5c38bf318e712bc4774bf38d0a0dcc0ac8ddc812b02547114b8786b22e1c2578a6a970f094c1ac8b5f15ab2e1c5f98c7303ca12bc07c8b530e2a1aac5a283c115a931ce257892e97e72f643784bc996fa202a5c3c4af14cd2b5625689fe8d8f04543ac86c7028125fe4bf89570b9a2f5a22cc2db08b12496170833b05fd239e170833b03ca0bfa45cc1e50af20b8419d8ad50b3522262338bc90b3514ce1e180870e9d139e2338bc917a90d66639846506b2238c72884e6814b013405244e786b2094c639896908ca283c520891d146a021c0f28943091a115c0168019076a02941048b691a7234d451585031a6d0d66639846506b223d4728825318e611941ac88c11172236c4a188f911e212340f283c308ae21b40168019076a0ea43ba820916d2387470f86c311ce132428184e688cb15241b9888886b339441298359130610c4510893b010e29ec1e1874f0a8629aa1cdc5430ee10e5e1da8bf286b339441ac843118e6320c07c83970d2e150c2998f0705be192450c80870736249418087150d721192492c3391cad0e5e1ac843104a6320c07c816719d60e5c043839b0e9e0ef43a9ca03096a299a1cbc943144628740f2848d08ae00b400c83b516d204441048a131aea35e42818d7686b310c41298c73190603e448b83590d2e14cc78382df0c92250449983c312ea0c0438a86b908c50d666418ceb04a6245c07c816712861a144a089330ee20f0c246845700320ed41d481110a762da46c28d89028a0d6449285031b060e5c5c3474f81f2119c3a4874f0ea61b2c27689e3098e051429d439b83ca0f0c1cd4e579e5e2a02641cc831ca32f9c6274c8384a6059c4a18431131225e44bd857b12be0f0c480808708ce1d243a386ed0d52165c2ec8607091a1a6c25a845707c20edc6a48b590b5a25fa4d8c08708cd1f5e4d88c830fae0dcc0ac8e23821e066a6eec53b1bab18fc34c4daf83ca021c13d4d8d8da60c0a6afc2e1060531ce129848d08ae00b415dc2bb04c926c6014802b18e511c6026809e84a70dc434289b108e2094c6af87710a660da478382ef1b1a0e2a6afca411362094c54784711abd363e5ce83029abf0dc453889891abe196c6c78d9181f223e26c7ca2315020f0c6c7886d19d31dd43bb86d30d8633a41814d8f83be0b5c1494d8d815e02ec1688457052e006404f478585260a5c02687849ad70b5c0fd829299d318d4276478581a6027a298c6c309dd0e6e4368bc908cd094e1298a410cb2357c518425384ae26c423883710d0a0e6c32c87711abe14c42998ce914d625e4477843d01f210c41218a67137a1e1438982570f16094c5a9c6d51355094e12982ef16a51e2e1db859087370e6c32d8d5f14e10e6e5478243136211c42188a710a86357c31f853b028a262451188f901f22a044de83c30f0a1e2c38987530d9613b40b9863507360c02674cd6b19d209fc2d18d8b876e313a6c3c6450b4135ae6b5802b189d35ae2bf85a30b4208141d481d108ad357e2a18a5899d7138c0ad853a99d318bc246843297c319bc2e04943875e125422b44718a9205644a1428185020dc4238837117c111c62388ce893630dc43428547136133a616b829694b31a1452c4ce380fe3b1c27b84f9075203f40174ce1891a052a272c07f09ee13e41d484e499ab0ea427b48fb81ce04222eec8fb0aed0a0614085dd0aaa0de404d8ce119a23d0c66a819a99c30de42aa86850d321964548855506f22f8634289b18d3223de32c86f1895e29c22eec6f1147e1bc42ee82430862261c47b8a61136227a2378cbe10bbb17741b88685146215343b88a408bbb0dc434285dd1522196434c854d14dd17761b8824319c212bc5358a710862045c52b8a490996)) (q (ReplayFast.packedGroup 6 0x7944364567923a283c7908ecd0ebe1bb45a283bf11e10d160cb83730a9e1bec6708ef90ace0d141894a1d943a2a360cb8a7b895e2a42250c4a10add28763428373032e153c13d8a8d14f61a141b981970a9e09ec7aa84cb1e5219a42558a09143a2a227aac68506e6065c2a7827b147d3c860ef81e512d20d241894eff816215ba53dc68506e6065c2a7827b1dfe29ec1c18f2114c13bfe0cb83730a9e1a1477f827b14c13c861b98ec9032e05646708f21003e02f42238561124d3d4e1e089ec8acb199c2b288e6943b0f042e68a1c9e9f132c2668a288ec304043b044b18962128405e4f4b8aa613e25f1cbe31d991a7634e82fe9b1f07946c78b448a3b3d0428e4f1d8806170276ec6511d83135c69c4ea98cde195c373c5890dcd395e2c582190b8d361e7638d77879213f2295c6350a552f263768713060a0bfc07886331dba13f2535c1ef03fa0d0c7604a1983de07f40174197832e29c249ac4dd163d1b8637086b68ec307f418c474d8bf625fa17ec761168907d6170833d1791065e0fa8a67022e0bf40cb8a6b17b21d3234ecb9d16890bf608b82e906e624d453582e90d3a0dcc17e8a491462148450c4ca999522d1249ac1051aed0bf61b9815905f921b649a886c8d3b0dcc342855504f629ba17ec2e906920bf20cbc1971b0d1566366869d0ab1286652b8a190a6628c23a6ca570e9a24ba6f4c3730052395a3a6c57b135629244bc81e505c21334333874d12492d9e24d85c48acb0b843a6419791160dcc32c84db02b219ac5b082f705de0ba42b285490d0a020c5b38f1d015e3aa40cb8de91e95065e0e081969e9719ac4a185189de7154c4204de98cd6155432c837309a621046f481031de62d8276ec3bb0b3509ee2fd877082cb079413d81650609361e76e865509aa361a5b0c68516c233823ebc54902b21f5c29e4edd8a9205645518edd0a7d361e2a4815906e61bec6c3843b068a2c02725c1e51c9609ec7a4c6cf0eed3bfe0ac8ef986e62c02779c3c91c453ba638886d09b0f0dcc7748ce09aef0d2418a4d758b9a2c52440c43908c514ce21c83c3015a22043aa81450d7a14cc78349bf8aa6041427f831900aa0a3c1f247619e561db20fac1f514e11ae624d856a8acf005c0148f3283eb34d46bb83730d0a29ac5378a311aea152452b84cb143210e42b381f5028a3b343b086b91df2118a0fac1f50ace29bc1b98eff0c923bcc79741f58ace29ac342837314de35d42a48a571a6a286421c85f91aee28c44df81f513ee05144408f290776361a2b3ca6b0d0a0dcc5378d750a92295c69a8a1917b235dc51885671e9205142658ecd0ebe1c4c4bc8a6f0bf22b7c0ef892513553d2677f8c838c923ca22b3c37305d226fc641820702aa007c01085669de717e469a8d7706e63bcc77f85a305ee2cbc10082310c5e2b8c24984bf01ba05820cbc1970332012c0874f2795c626740cc49f78a4a14844fb49bf937e0dcc1748f07057a1bec21d834507153bfe2fc8efe9d0b03740e04c8386e60ba476482071d0a17e46418e3d1e4e168a7a0c49720093c9e0aa90109873137432b42fd8df60c4a0fac37305d2081c6bb8f2702aa3b2417e8f4103ea007c2b3cc391d8107d61f181f50acd3d0626e8f409d830dcc1748ec9005e3b0405b838b0fd53d0632d86850cd60bf432b42078202081c18c4f33821e3c32798cf0d1e5b013c0cd4f279de6338437d8017005a0f8c2b34f1f8c923cba580cf0716020d9a774c01700523ba25e4c0f717913c761c58f269e37125c22b4c838bf23bfc64182f505ee0f1a787c66f1e1d3c663388f0e9e2f17e475c4f118bf21692787c4010b8d3c360cb819b019e0282784c017005a0f8a780c04904753bfe77986fb0b453bee10085a49df328641de89fe9d0b16142c18e849def16140f8854093fb14944fe42fd82aa056403d85850b06074417e8e849de7194c2c28ce09dd3043c7544edd892e15b200dc07b00363a9a76bce2306c93b0e7618a2e9d833b047424ed5880e1712764c07b004a3382761c9fd0a3e291a17ec56b05f93b0605b82649d530dcc6c54ea786ce0da403e8e229d4b01ec03e83689d4702ac0e0887a9d0b0dcc711802f1caf05546704e2385ea0bdc0174e1f80f601e40cd4ddd8382066228ecf0b0a39362e0cb819b019e07026c4c2b304c92ea632d8ba89b0b0ea422b4d798cb61a1417a85850cad35de2a983730cb61a1434c85f914dd35d62fc87709907168464185a49a73171c2e18d37893a101a69ac65b0bfe25fa53dc66d05de0dcc1b28631066d288653d83c3144133561d4845a96d3134c5b44c738bfa29620a5c68518e5025604a8d350cf61544246814b076a335269ac09509aa151469a8cd5189d34d604a846b15f7151457d4ceb87b213da670cf0706ce0af41324c7385de1c1a5fec65306c92f5e2a284d509ee2b445eac3a900a60f925e8c58503e2168a5e5c5f917a12ebe337865684a7094c5a24b878a8a13545bec05500a213f2140c5f917cd0256140809511b628c25afc5f917ce116a5acc6490b8d2d4e1c5836495ab0bbc1b64a9585ae0a6a50ec93517a927be1e08bd7126b2ebc3ba474f8996132452147478bf21d3a140c095050217ec33d4281812a236c49a865905021d1c477897f8d0a2ff249ac09511b629c247ac05507cd0a06140809514d6236e24684af2009) (ReplayFast.packedGroup 6 0x9c0108f7f02a23a0e25481b682a3153c2bb815102c139fe16985f90cb63ae42d1864b0ca619142c288b7044601241a5823c90b717e42c08ae110b51de62fc8eb90afe087c7c582010ef10a9e7438e7f1cb635146698e831c6a120420e85b101820a9c1fb4f8b8ce2171a69ac65b0bf234d2424c00110913e26329864514293e1e308861904d52d561bc85f90aaa2d527c0c0af03813dfe029810e9eeb40140044ea7805e05547534c398ce630e26c9c29905360b441354277848a09da583c55f160d06864c481a1148132566b68c951b2631a2155cf8f055519ee33d80089ee31a141b9884c9edf0fc452a4f6b8c22179a4b9c66f12e53d8e7b185830b453b262d4892890b73b2442d4ddd80f601f47834c718bf2168a495c0ab1bb91d1e03f8c7085031d1c1408f1b0bf20eac495848d1eb13d8e1bb85a30b4a194c10383e29ec30dfc4a449298b8a159c207415782ae24a2159c2b304cd2f7626d8bdc9dab159c76a4f5b810614f27acc28108ad3d5e15982b90bcd2d3e2c085f91d7218445a785e69eab2874605862e9ea717e45d24f3f839a09a2521cec914863cca6e2ccd31b02046c6e24a5185d20c52521c613091a1f9a1ccc39902660474640476194861d845284e55a00e0662638c3a9005d1cb624684548d4b04b46b98e5518e1183630686a50e593cce1408454825b0464640812d1b39046608c811b19393c9e15e826a84a3094400443b5876a1152790c4af15c53846162862699eb126c2044ccd9c22333467a4c839906250277cc9eb06fe26ea764c5810bf21f9c2d381cd15f9385e1738bdc9bd3074425f4d878a92361a6c7c4df01dd361e27181571b0e3c6c29f4d878a9224ac29d845702ae074269ac68506e626d2671c67114be195a01ec9bb151e288c5318439007932a635485da99072a3c12289ea96f719cc4b94b438b46194c1894afd8b4e18541314aa38b46194c2c1858506322a1e07d802e94d70bac176802e94bf0bc452f4741809e1d0252fc2f3005d297624884be94772134517c62f14433cfc0044a1d897e124c31749fd93fa28ba50ac389065d2846082831a941f19cc26f82f30cad26fe2a98ec7005e03f427c49b58d32153c53849838ce60cca4c0c341131125c602983e3021e0b9c147496f8a9e1dc24aec0e901d6195a49dc5f70d021a6249cc555124124ae2a485389253138c29d492386f216042fb825b0bce248c0ac8369058a1e7a491cd350b0217dc12d85e70b4e126422a83a903f61502478c5f706f21a04426c54f0d311fb642685250fd92136515852313e91fb629089f88e9b2f64548434580460d122cec5251415159e33785c288eb246c2908922815b167417f401f8ace02b432e81970a9e11d43a6801f0caa0b7c32482f505de13e427b80f102060eec79482090696213470b87ed11e2338c7418917125224e40f28980925310e44b78d8f1251245e0ac853e803f02b432e819708ea1d342a78685003e2e44269810309ee245c339828f1331245e2b380ad032e007c5c8854f09a613dc08b895d06962134701844319a6215e0908dc4803f02b432e819708ea1d3442b856712e2260c5478989125626d400f886b122e131c0a284b51275007e0cb837302f60d9c6708383003e222a4dac1970cba1d3442b89710a9e25741a5884d10d613fc70b84d700aa266625a83e49307065c23a80ad128e19743a6885712e22f644ae4971832e153c2bb84a90add11d623a8a9090af065c1b984d502b23384016885692bb0dcc2b2c17b160111d66418474894314fc2b7447597b2065c1b9854f0d0a1dc430280ad094211d442044a1832e02b41b9854f0d0a1dc43028ef90aca05642504947986a21aa49dca631416288c1df82fd85fa3b3242bc54f10ae2bf429f492b83ca250248bc1970a9e0dcc67080171e1915962a7856502f615da478c91503ca2572473c3a70815222e25484bb168521361a0884c90db08fc5a68238909b0cfc4a347d78b9a2a1a2b3c0ad0ace19740cb874d06e60ba4082868510d6191c25a89be8ec310e45084567815a0dcc0cb865d0a9e1a1434c860505d20dcc0828319062a37a476481970a9e1d842b3802114d51d7e000884c8acf07bc6c38a188acb11d427f430394320c4a056c303190602b42b3453387863d4a056c6410e9a0bbc1748565148226240568a631282079429986ed8786288a056c939143e29744da83c30159159e1818c831521159617482f70caa065c2a7837302b22a8c29f856108ae006479943458026043c70f40ad91ce2dec05643038606045c54786ed0606159408b81970ace0dcc1a246ed8606045c52045678abe222a2b2c303022e2a32299cca901590cae1a38b6486072874181832a868b0d14531432b86e629041958a63151e0d162998a2286572a3c1b9815916020d141958a40868b0dcc0cb854f02b2338400b83671e0e0af400f8ec91e4e1f5a195c37302b20d9c78382bd19c2007c00b86fb1d92197c189832b16c2131c1b981970a9e056478680f1048613a43aa86bd137a10c4793892686070d140ac856515d2297c51d8a211276260c05681e50eaa1d6435586d30b3618cc07b83028acb0d140ac819706e6153c34287710c0a2ba43768565145614cc5094565899a15ec1a28145032e0dcc2b38533122e257c2b28bd913311bb65228a15125628b44b883c30992))))) (q (q (q (q (ReplayFast.packedGroup 6 0x169275ec0e701d614ea757c55309f920ee1a1883a931f18444c7431f863e3aba73bc07d057e1d7a716ce770b6238b2757c2ad04211c7e2d882ad0e3d393e06080689c9b0afc1354e47891e10326b9c55109fd35c61df85969ad303742bb4d679aca393475685b31d7935966b28e470b5a393a6b2c5b10b5e3aba479c8f3087223a26b0cd611a1d334e6698d028f1f188c3c7862482d734446b3816b1ae535866b8816b1ac9334e6b0816b1ad1215e1628622827b215c09e81250246334a09ec85718f204f46404857827604e442b4c7798ee04ec0908dbc98ef31dc0928cca9f1b00a40844f89804e0f92076c36301d93dae2a585769ec7149c0af4f55875a0f92646cc8d083610646474c8d991a10746f843f78b620fda799c4270c7536162468d849b470054799435385ca0d4a097c12f036235b46d18c94853f17ec2fa829e9e6700ac1f242f9805a00ac17c828e9e3f0de42fb896e9df701140874c2181aa070224ac495075e02322e7c5af18421bcc35185ce9def06cc4774ef187523c6a6c0c5f31b013b5622789a69aab03dc6aa4eb185861872364c34903fe3c7c18986950d913a1e1b783189d070c4c34a85a29cff162420185c69cfb194429d853f076e3c6a72dc49708a937a632a86490a2d216e2d08afd08d6216a6f2c5870b85371676384f695af1a5c27c46c995ae3cba220c4df0a31023e02a874680170e94240805f00ee0694364901500163f1c7ea844120120524047400f8e7e003a6c3c05920c9308e2438c22872b0364030839487eb12041d283f483b7099c13181db08f536062c085e6900315144004d458b0e273a69acf2502e52f861b9836696f7140c6d84b5f813e0a6a4e4c37113912d0e4e7825b17f9273e2fb89ce960f17c47b54939813624e248bc549122d081e1bb820686ab180c1aa4af38c022eaa1f7c37107dd272e2fa89ca953f150c58341578a92055a528c601153d290e1b78a5083d303040f44a159ee2065a495c0531e26042a45bc04500d921c61ba81f70625212607c870a8ef30dd434c475f81ba3f32357c3991b89004632d85f900220ddc0ff8b430b460ce43258653109a081c18c81051ec61554357884915451abe03d8079125500463788010856701e403f847c854f01ec03f853e8503122477841dd8a3233d428b41ad8ce23b3a0d3cebf1d62107467941a194be2dea049c4050c2e2f8200ec5f907ba3bea00dc37300f601f4059879f003500462fc8bd10cb600441bc81fb05ae35ac2d285a3053601f432586530c8a160c0278093109a22dc6f4801d137d00464c0801081c719c410f8d38816f160c1e685a080c72954505851f148100f62d285a30b060f8a008c5f917a2004401e8151016e2f2c2bf83cd14e212ec45a89bf00c601947c5814c816f00440a88553007a17e45e88a710c5e12a405b85a10ca2160c2c084fd0c4e03f40598af2816f29c401e85f9095218bc008815117a20f340718627016602dc4df40e380220f340a88a71007a17e4254862f1a6a2f442c08afd01c63cca0a8c5f907be3bea01ec0110aa617e401e8bcb1d7215fc1e683df03e208940a88d390c8e13e407e81d10c563b520a8c62b0acd00f669a81a1056600f40a8858503e2085c17881dc82a317e469a82d3007a0544008855314e20f7c1e681a10cb6069c07e84f303a2303c7ac81ad0316060c2bb853f0ade072e3398518835b00ec42641a78bf234d4169803d14e2004443586470ca219542d18225046228520a8c5a50b4208941188f888143194c3228330807b00442a985f9007a168432884f6807b069c1198231059617e432d8a71109a080400885531a6a08940f8838703420f3405080fd09e6060c0e88f590a7e00f2050c1cb00220f340d3823304620b2c2fc865b14e2213416d8201014207c41698b9110d62b4426c81d102a21d7c0db88710a46213a0a8c161035a05420e5c1a700220f34119823105b60804050822503e234d40d082b31b8a03f40e88c0f1eb20a9a0d3c2d305b600442fc85a50b460f7c2c28223069601b411e41a1802234d42fc85810b42168c1e683df03e2290c071c75f0ffe26fa008cd350bf2216c0088bcb0b42194c32280e30342069c31784a90c4e384480141a79a6a216c2fc80111796038c7aa41a194e218bc60584a90c4e0b0c0a6c34b10d9038e2fc80110b42191432985a51a6a0b4c1128231142a17e400885a10b062f2c071889b1d021fb2071c5f900221684325865b1a6a216c77b8efb179616942c18a71109a0b6c0508231044a08cc13480e3021e361c5af889b054d038e1c38167192a05fc73e8cd31d0e396c6a28e7b1b0237940608033084601a41a780e3034e05347c186ae80233c4c7bf8a710bf234d40e587791dc61d0478983ab002206842b98acb0fd906862a781610aee3d0c2af87ec802300440e58d3510b629c42fc84a90c5e1de4313821b088608ec0ef83bb0341072e53885f9002212a43178d3510b60a0478983ab0cb6110c1c3834b001208fc12081cb0586167c17c862716c716ec32b4021899613b2008c01114e23c4c69a82db1cfe2d8c7c6868b1efe3a0a008c01100420f8a741c2d30bf2196c0a883891f26168c3298645116e004c7414f93844a08c419641a19312290407b81a09f1b153c2fc865b0d32192c570803a9cff0b6c5b182d314e23c4c73f820107c6) (ReplayFast.packedGroup 6 0x1c2c3338115064d0aa61a0833f0fe9091e01380130362045c5ec801b0cfe3ca419c8669177a1114422824704930dfc4164247816600941118067105a2054452887510fe227c398857d02d713341ac412d815606e40b58067026a04b20b5c013004604243e5807900f605ac0948b8c834b20e4122887682db05b42d785ad1c5105b673585b11c55002e413800a810b2f64453400b82da002c31188b480170694395816d0016021460880b50166189c2ad87bb1eb906960b680ab0166069400582dd0bf2021403e807b0f661f041b686490ca62daa0d2c16d0016021416b855b112d021603e807b010a080c7d482370ca619141b581a4810b02cc0128223182201f41198237010a1b243db882911461fbc41f88990e5609141bf8e2d1b6e0c8c7134085816602ac16e85f90b46194c3228085034b3cbc0598385004a088c4148811107e226419d837f1c590216059807d00f60e2c1b6400b8f66002a037c46100de31541378c5880df09c41398ca4801705b4608807f00f201bc03e807b0f5a1ee43d4882911461f0433b883f05520dfc6448cbd18ba33646628c7b048e091412480c509020e940d280e500161b347bc84390db202140a746779052304403c807d00f61edc1b487d10cee204434a87ef06763ae41138cbb18b609c466147c18ab622623dcc16d0f5a304405a80b30c46189c2ad88970bf218ba2adc0b302da304405a8627004a088c67688470ab5188e60880b501662f4c3dc85f90c451eee0b68c111062211c2ad8894855301f403d8cbf0552322a2adc5b10ab51ee62bf86690b8e3ae41138f2e8f5b22d43dc882d0f761eb43f847bb86fe3044452807900fa091474f8d3f1cb21c8c13a87131c2624940ff88148f73211403e807b06da0da432486530d2a3cbc11a85a28f5b01e403e8b9a82db05b441387ad11691ece059838a8f6319245ad46778b8a01f403d836d0cee2d623d6cae90cfe004c055806d115a008c3d687b11df63ca42a98647085a13da3d8c013015601b403c807b02c212d461047ad80fa08dc03c8235052208bc00980ab00da045c2088023037204243d687b91e52191c21684fa8f5b004c0118109111a1ecc3e087b10f5a1eec0f281151ab1223603c807b16de334c6b085b116ba174435186f290df09bc68348559a021654686444580fe01ec32384451097150c29f416d82da209e5ec88b482db209c0b688471096156e0598025044602d403e807b1956321c42a862708fe194c1c58caf06da156a42ac0b3004a088c65b85ad1e522262423c64501660e2c41888a508ff02d4059807f00fa11fa418c0b3004a088c05a807d0baa189c4188847109716c444f48479956175c65b483181660094111807f19b231fc6598d65064a208a413c43d1169206e05a81170add1f4603e807b06e20da23dbc07d00f60dbc567446198ae328c13a8cb885530d3c66b416d82da22d43348f2f0cd20d241a384610b5601ec645807d197e02cc00980251962171c0e48b5d0ca61bac7e387b7194e0824136836b05523b6a3dbc07d197e072403d8c8b00f2317c059827316420aa41a68eda88c30d1c63e807d197e01e41158227198e0a44653826f0fa2045408b87dc82db02ac0138013113e22d47c3816d08c231f43db8c9b038212bc4cc47b7824a339a230cf87068e209c63e8115022e21ba0b6c07918be01fc672801300fa009466f8461103605b42ca8ca7069208c41048f9f124105b60b687b7085e212a3dbc5cd111905b603f807918be339466f8461103617ec25682b30d2e151c2aa816d083e0a020b6c07b191601e462f884b108e1edc2ca814902da329c4188c6f0bd6377240dc347022e206c42a811518f93e1e79780b5016600945de866d0c4e088c676cced0b5e32c27aecc1100fa32fc03f8ce519da175c4518bd311290a162ff82849d0719143248e829e9317fc2d04d47843e0b5c2fe823b182e0a4431780d91f0e005c03647718bfa1dc260ac5810056096c17b89cf0f220dac24c815b08a9304603e807f0f210fbe12d837107de28f614c80d1013d27f61ba81f7052509f613e8f490b351dae24c876a841f0714107498d8c660bfa0b7c16f023e2cfa2cbcf5d0b2d261623b89a492ab109c60e48d98d1a18ba431c65f0cb225dc32d892d03ca29920b7cfb3130a25547da865b0cb219743468863147a1064212841f13fa12a425d84af07c2304455a806d182e006444d816f1f62236405e416f95ca03c4348898d02dd23ce32d865d0e752366169862e82df12bc4318fb50d1e1964346857716da157c4e1816f1dde0b4c46c8c150c5e18544794a3d8cb2282a4aac6590cba28f407b86590cbe14944aa49858cb2197c6a389850cb2197451e4d478cb2197425a8a410cb2197c07b8976930b03dc4c248e18cb229c245fc8e101ee22fa398c70f0e6224946a3839e976b1244289486381e21a3c34886590cba197c70f8bb510c53ed631c863f00ca14627d9c65914a93ec630c875e9f5f18643174fad8cba0de44664fab84ae0daa3b9c0170ee53ea60fd86010b4533ae2a88cea834306840174927889e249a7d3c34b04713e9626d83b480b7016402d805f18f9072e26981ca9f43197434185450d313e7e3498697052d37162a98dc49f3b09441d480089f37134c54e4f999722152c7cbc05309ed3e5624f8856960f161c5834f938bfe)) (q (ReplayFast.packedGroup 6 0xd8c1b9819d093e15bc7d1879f076a0bbc3468935053e396c05f86730a020d340b384d3072a037c25b84bb12e23e542ea8827005e00c4028821f0b560c741998bd9038e02240f488571a3a1b6437b41e99a56314c69784351a590226044820e838f093c0f481c6849f34a442b8d1e83d3083c12781211bf207a46fe424f9922049466041c79946385409d8df4811302240e3872f04e231dc6fb41c7994204846f9408984e6071c0448ffd049d083e42380890d761adc5bc8f7d041e1cbc599824e841f36941078da890af04840928c60904f0884616882706650ed6162854910be0e240ac8fa30e96127c2b7836300f6215c2c385a7096219cc1da8bf10a31215e162854910be0e240ac8fa3093e01ec4e1885690bf223c0cc45498a92153c7d1479f858a127c3c98b2b00f61e7a42ac6ff0b223c8c00b8108815b0b8c056484f8b0211cc2ff81c913960134143873487a30f447c9484781021b646d282751b6921164658406907b005c014810a907302bc0dc4285805200b4784828507cd20c64a9882d929e0f0c4a84829820203ec3734827861e2cba411c0cf014510d620b843490370144026819a886b10d41fa481781d627122edc5db16e20d4240ac4331c220d92408c0cf0feb012c04f47e581e60cf40a08ee9172d1f7e2d38299093230223ebca070fae29f23e5c5f704b60dc414c47c18bf63b423ddc5fd03f22a52071c4d309ae038a2f1c5f1131e2c1c77785e28f731a0457c47978c2235123bcc6150f2d1cfe1ed83568e3f100410f85c48b13162478e471986ea07dc41d46ff8056006408446f38de603d407b88bc8de7237c07989648417082c52346af81ce057a1ccc6af07321bcc6ad813518f11bce094811f18d11bae32d8e0e8dc717c43f38f5508f504f609e86fe8d43134c675467d86ea0bb407d8acc8c17197c3bc43cf879e35ca2e7c6450c8e2a622dfc37713cd16e616b862e8a5f17dc12d85a688e7113c41b43fb86e61a1432e88cc87330e64095813f10bd0fe615c8816874317a431284990b4d0c961748e8686470e9c203431f9d0211ca157c52f02bd07262c0854081df037c0e440618ca203ba001ccfb000601820a9c15309063dea108c5b90b7e195a0f5c5b716c5072615c8fcc8007000c67f81251a21071631584c2801b0c942d8841d0a121c7c00683fa814f07641354061967a314202ec54b09f9000e67d8003045e182c68440039a22000c6818d150016035403084431a1a107c249805d1a1e0e8c0538d0516560afc685899d1a2633ec24383250e3d029e6818d1500ba343c2d884431a1a107c06a8b5d0de61cfc1fc8503066a344a02ec42b19f6340c00181c51a0a072468a844301aa2d340368d0110aa00640188c0d0b562d74375812b0cfa34240f5823710dd000e2218d151a06345c2d782af1a1a344420f8211046608d46838d090ba21dec7c286e3063e0e840538d0b0006175402e42119a0221542e741c5893a0354030807d13b1029e05382110742071468082351a120c8c67d460b82563442304c06101ae02f2166c28f1645015e2358d84800f17ec31740038b5e002c15081c3000e000c0e48d05057a0994135826d06c60b3467e870d0d6201a462886091a26122c0d480568c130af41ca405d8b5e0a8430440578542017438c890718623d340e181c90d4234041368d050c16015c58d85ef0baa0d8467047b385b6036412047ad86263cec028810a8f5317f416b89fc8f3727941bf89b28e6326bc1bf89de8e5724241bf890e8dff1bfc64e8e03024e367237fcdc3025204fc6cb46fd825204d409d8d568db31b64139826f1a411b6668d82711b4d1b3652f8ab28d6b12d453843e980aa0fa2351c0c1053119de33b85af0b6230ba33bcbb70b5a2e9a311c04f11e517b63088de48b4703dc07a88c08afb15ac03380bc8ab708ac31744e981b222da230c46111ba149446844618a46148446743a593a60dfc4d0436b9e520e945de836b0c8a270c222c5f11eae185431743a58cd6214a097cd6d192a04bc633811d18e90e1657083e086d72144499800085bb04141bb85531c3d04b600980250412030409642c980fe01f43c642a9982209e605a80b30c4d092626580f509d10696122807f00f201f403d80871a86349421c8149107905b60ff8f168183004c01280c0825b0de416e410f80f201f439940c185ae0822033c683016a01fc03d8f5a8017002c05a80270dfa22d2005c0c117b2220c08787b700160dac0608bd9107e0d0c17388710fde2264033812d182207fc45182411192091416480850f8e09e4257808710b904b61b588991122173415488a68183043c3db80c115d220fa060c36b021e002c03380c1116a02cc3db8385004a088c05a807f00fa01ec1a4823d049207dc0968f2f0cd62ef4222856f0c4e359c0b68e410a5206943ef40c18166043c3db838506d60094111800b00ce2264411834906fe08f406081f70fca09145df889486d7043c45a8359869217b2060c07900fa34fc01980c100fe01f473089a31cbd0c9e01985d31c9e1a8c35a42798afa01e403e82791a821bfc2d68ca8821f002c08788b485bb01e403e8b72855312d442742478f3612120b0ce0102423702096cde70b62378a087c0790046004c03d812d048e21ec0b0837301e2043c5ec87ff10362da4154882d102a21d442282e506fe) (ReplayFast.packedGroup 6 0x405e4aad80023b2a017c001005d2a9e0008ec6953f197c54f484f8a9e0dcc30f87b9003d1e565a084ec8c17180c305457d8992198c2bc8bb084bf197c1bb87b8849305241248aad06a5064e32d825f0c8e064a12fc001154e113c2a385f1095e12cc2be877904be12122f9c0011daa2a9c22785f106c61214259879287bb096c5fe852e86b70d6c1b18ed486b717d42278473090a161c3ca40ed954e249c32880ec832700042f983dd182216040c9835b109d0f761b98c3e81db151c227847301da14f21adc47307ba09841ad84e2940327cc2998a009667195c0cac00103290c0e00083028327151c0c94b2f82f606e2146c81103120424146810c950f00040808a868b7f04142df865509f12cae3dc8196964717dc2f34b218cb617cc34c4b1d8caa21aa458cc931b2a04a46ff48a98a4e1152442c65509f921460ff8b38801b121c006400191620ce400088a9110a214258dcc75023e319a587cea11c8a16c47494afd820a29f257cc3790525279e4f38dcc95d30eec57d4ae18c060a6a442c4b511092b3e08283771d5e195418a48b18cfe22c2566c5fd0c152af62848dd89547279c6e54a9f86de1f0254cc2611e0d2a560298f2c8afb128c259857c94fb154c27f4a759d423a5c2eb8e6494b3196c3428d791695258e32e895d09e621ba4adc1d3052520c64188963077a256a523cf65001128b603880771a4d28963db8388940f0dc41b249fd80ea01c403b8d4293ef3b1c27e41a1987206824f8c5070a0a39c24f3c9e70a12141474649e79d1e141c74c49e58bfa18ba271c6830cae138627184e1005d04764f28ccf023a31aa4f2c11b024e35fa099cd5d1b8204cc63d473386e2096c39949df8b523d4419749d980fa2af24eac0c91b3e264a3b4c65d0ed1274e04a88cc930b261477a46b795ea19bc28b44c381be130a1e3c6010d6e29441e349cb84b636024e2c3431639268e28185051b8d07a6266814903d1268634a85b88aaf1a542ab498f8b9a15e46b84845908a172a4a9c4d90211155e16b81fb167218bc1bc869503f62eac528855682e7045c0b98a708c9b1b5479b89348677134c27b81cb1f360e9c67a430180263e22172ced908f505ce1bc8375022e05cc0788b91117d05ce0b9898f06fe0b9408b895306f20dd44c4833b06021c3c390864d06a521260fd82d71e2218bc5288b390aaf22b42ec417382e6045c4dd41738aae2684257843d0ce605cc269819f17221b6c6e988490fca072a424c8b51091268633981730db63b8c6e441738d2e0de40b9899d8f4225924b8cc6b025235720b9c6970aee263c4a9837906ea25c41958172933304946324971822e266235bc9710b41155e08b8a9082e7155c4c088f9036605cc53186b7131105ce4b481731459168e2d188e301e625a24ccc37906ea22fa4c7c117131d04460158019022101863298060931f0dc44f5498d86f223e24c2ccf51d0125fe1d381ca90931a443458f170afe0f344ae886e8d6f05244248f250d6d25c654182050b4905ce0a481728d9b02cc52f86cc8ab301cc29484830ab1259e0f681f9005d1b363398f730d991bde77086f690af215c69146db89a62c2a295c41100d105ce0b986dd0db61c4c795852b060125966b481b90aed22fe45f80f501e6259a4a9c94f0abe242c08b84db0a2e146c3378af512a312d454845dd8bba2e424a7c11714e125367b0894c926b0dfc1a9451589b61452490c6970d2a150405f8e7c8a2b145429c490f845e0cda28ac4db0a29177654f855f0bb9243632486410c9e1954053490982ba14fa483c66713750b7616e8ea2803f164c00f480f8902203a0e2c0df03891626337858887f3037c1fc48df8aa235da46ec6811e3d23463378e7e919f140c611401b804e006a466c54514e920460c48810903317cc40c48bd8be2263a0cfc4d31f3102e606e80b9033e002c7bb8f8f17c922b60698984914b300c34180090d023c2a44fc54b09fd22667898970912f0ddc551489586e63a9a448c5f115f9223e2fe8d92911b1a2c72a4119823e046200dc013003521fe32f8e1690ef1a0c5ee48758c0235aa1d8c3a7076213f23bfc4270efd21be0288f3890bf10ac274446f80a200bc0848b2f04120f346e242af809e0ea423783e4830b039c0c282ae908f14dc77e4827820603f437347e5874e3d7a3d2c5fd1f591e7e19f837f0edd1dc61bc87708edf0b945c4474b88021cbe33784d30a251c463018a588def134c7728b0a8db3197458741798786132407a81788d7735a4260429f853e0ff41b246b781f205ca326ca63029223e20b0c161199d071624981c48bb30a6c14883711c9915262d3847b0a230afc31244f193ee27c42918a24896f154427b4435908e1b6468f43b580ae242a1cac57f175d0ca608a8328863f04543f2429f8582088a127c14903660dfc3d289d506a5083e32c86470c9a13c47628f2e83d310e45f185d88393134c56184f700a60f941d38518838f17d44bf40bf8be60722044c1e50ede1c444c6859880cb06543c640318a920b141c4837310be056424f856f00623ed40448065063d022624f87950f723842018c2c50a92217c1c481591f4601ec01889c30f2900c63cf874b093e0b142a4885f071205642b786730d0a0bbc1da868d0112195c2888030811318a448640318a920b1442f807b0e960e24342815902aa))) (q (q (ReplayFast.packedGroup 6 0x39e2093cdcb19b6049c73d46bb8f721aea09fc2230ded04ae095813f18f5275e64489d6939b1954655440987922732111cbd7185d058633f8a70827302bc111412382c2102409c812318f510266cc8127192d076e2048c0d15ea02ec0ed4cff960e161c45e86111d9122462f8889108f51b8e3a388910dc533c6015854508a62422462c15f16010cfe19f88c484c7098c1d0424994c626ec1248a4082f329545118a81148205e447c424991f209244f54c6f88fe0682119c6810bd20a941198212906f163467081d10c491136226883697572d34036804506352c0e465851893e72eac46449ed8db60a3c5f14911805631ba3c8c44d0f210b06160838c91ab124426047e38fc623523bfc0df0efd1f8e4f689f316062442244c52919e10a0631784b309461d120f0c28109121f8c0f0467b8d0619ea67ecc050a9133ee01583e699db2a0c6384ce78cea0a3a672c55108f9338e6718e35025236aa671c13f024e36c21d0c3a10bcd33862f3848500fe065266fc05307cd16f62de8b50943f28e41de8a1e99b300ac00c810a99af123c26140a7813e02bc05341e189120782535c4910aed2736535830292332734122891899a7091448d479d8f3a0c6a5b3ca8314be1c1a1dac3b50db5185e2b7861716cd31f658f86e716c50e3e2fe82d7043e31f213bc38f04ed333e03e807905311a8e2fe807d00f21a8c14b4cc598e6330e1c38008997f05cc7d04c3f8d0630fa65ec61f152132ee08180fd15052b363418543159931e636d8a70856b0ad41114c5d8bf23b9a62bc5f9112f081c44b467d8cbe3172101c2030cfa0f1a539c5fd03ee0b5c1ba829b0cba152c36c8c73070e29cc00448eb836623aa535c65514d52ebe2bf8c5697330d0c5d745dd8a861772142c02505090cf619e8b9887bb0dc41ee433581ba0cd2446c689111928b62c18c7891bf01cc51644d789ae237a0dac68b0d0e0a6c0da829890b717e442d400580be00123efc7df0bcd072633581c88f5b0b9c3d643f7883a0fda142c01705090fbe2fb83ee96b33a945ac4cb986e22d4a3cec0530f3932de2fe86d89967042c0738b00892f3a4466e84171d15115e14d8299059e09aa089cc2f08ae044c24b44d98caa136426b8a19062d32a66548b0a9963197c2698b91033e03fc5b54a1186ee2842512c0b3144932be173867106863b3a535c2eb17a61cfc5354cab89ae0c0a654c3d5078a2f4c553886a936f154c4db4c2d985a2a9a0bac14502e9329e1e98af2994b002c3238e57154d30b612b8c2c994737040948cce886b1a1421a49e585ae2792650c84716011eee30f8a70812f0de404b87ba92b7256c11d4b5f802e07b45af4a87801607fc44b48c9919207f40f78a86985b086461648c986ee232418d810114d52a1e1bb8a8714d60c5263fc38b06cb0ba41b7843b126e0d92068c2eb01a11ea61ba85fd0f5207dc16b83fd18fb31fc14d4b03810e31f22ffc5ff160521262fe884888e311c41494c95915a0a6a067c0cf052d322e6178ad08ed3180c3b44c89879a0bac5e94c878832335a5cdc65d173531fe60b823a98fb03d4001486d815e087443648758aae21d263cc3cb1e9125764ae810a8bcb15fc2f283a71a7131be26f81dc98d72a9c27b4c6983fe20ea632c20103e200ba62ec37710990b6e16d877885570aac00441dd8ce60772238c471052d316e33984d306412c0e1ec8b0319d5315e2c1898498ab12cc25180bc837f02c40df4a3b85ae187c2fe83790d021a0c46d8a3a98a71a144274a9f8d0a2a7a507cf23141d314622c823a98730f144df4c318a861a6224bc801092e30ba0edc1db090930be26a85451212039c29f43218cba195c34484f885570c841554c23894e12e405e4c2180960a6a604c383017913965f884e497a7041c5e94c038aa6194441384f897fb12ec05e4bf19f2e13e25f2c6930c5d2f8e0cf83e50db52f7602a8f00977f13545df4bdb9fc609425e9c0ff005d08861108f8a977f19743418b870ecd2ede07e89f69763087c78c4baf842e07bc11e4b4386e22d0a5d5c4dd16d5178e33785e28d6f1adc28d460b8a9a182a4e0c9c106fe26525d3cdcb19b604847024b2b83b209a221ac7a50cba154c21a475d8eba14b221ac373165501be21a812900dd2e6e2698b6a972f0b3c16a80bc971b368c1664b79815e06fa5b9c0b1037129f608289c48b7f154c08285bf14fa21ac02a8bda96e30be41f24b6f847a211411c4963847a08e4024884581ae01b2071c65101c50c6632886551089034641e831881470344051431f83660c7a000c00112c527de00089f693b300044ec44e38002138a270c00109c1068600081a094b3000452c486f800221ba4b3c00112cd0f1e00083c68d9b000436648278002209a237c00108dd1166000845880cb0004032428580020a1240bc001102d1b9e00086e696d700047544829800220a23bcc0010ef10b3600082cc811f000404740ef800203ba3a2c0010e892d8e0008ce2950700045414b5d800237125adc0011ced2d660008ed68ebf00043af48958002225244bc001112d1d1e0008746937f00044df4a6b800229aa258c0010961222e000888a94bf000452f4a19800228625a5c0011c45139600084e48e0700043814b418002403259ec0011fa50b6600082d8836f00040db49c38002270a3c9c0010f2510de0008436817b) (ReplayFast.packedGroup 6 0x17140a381970a9e03ec1a4816d056a0c3c20588d107621fb400f8a80856b065c54f85c51286153c174836f0f6e0c9441485650ace170c3238577122e185a107c4430475051e0a3820303d712d41eb414784ae080c17487b70d0a197c10782b503ee0b5c2fe81470bb20c9460b804b047616ec0f585b7185a257215ac36f05d2080c107861916a6095c342893704ca03441eb86290db1083e10189e504ae080c174836f0f6e1a1432f831b0b8a0f5c54f82b50db232c42fc820f075f152c5858bf10e850ad6174825706de0c6c2e280fb056a0f443f6830f046a0ee441c86a4856b0ba41b7865f0cde095c101831b0ace19445b083d7075e242c07d8349153e1abc4628325002a3c8411a87e3056a149452043d781f60d2453843d185d20dbc19280d119b20c1c20343af8b8a095c1b782e912520ebc2078ca11de9095e10180fb06921ad410185870c2222f42f880fb0ab624a2101c0fb06922a42053c1ff07a2197c1ba860104062bcc7d48a5107ae19443228457014e11420a3c25703ee0c94174836f19723c1c05782cf028e0a440c087f488170c94174836f0f6e28640aa8b00842b08545a94185830a2c021dcc93716a50d6646688c4867f0cfc09d812518f50cfe64b81291b310c6e10e863116a50c661e28bd282f323e44a081b302f10c5657a876308f5054657a8e471136242c0a84309972e08ea183c0bb0716228215acef50f421a92107c6510c8e0c6424785ca83b7150c15a416189f22b0c3238edc82a300ac462413f8b9a386a09bcaf503b60476016878081f719fc18186f10606083c09b811d088603ec1f08f0903fe08f207dc67f026e03ec34a8303023a054418084430ee608f432f868b1b460c1c166813f14e22e4433a415183fe05440b041378cfe0c0c35a830318ba19fc184813f060603ec1b78a71095e282c77c8387077a39d46c181371d110c2609f80fb0d2e13fa11fcb751cc904fe181813f041f19fc35a413f8cfe13a407d869506060474188813f00a6058453884af0ee608f20b0cbd10f6601b411e413f8606058425a80fb06220c0c09f80450f6601b209fc0fb06220ddc09f883d023a08f209fc0fb06220c0c08e810702c212d410786db14161ecc036823d005a102c0f0411d8606047425a86ba823b03ec1ac83030d2a0474538813f047e0c22189c04900d908fe0ff823e86133ae411fc4af07c104fe07d836f06ee0c0c1ac811d14e23be41c38c5d141604fc257823e84c712ec5a6423f9df20e1c1de8d831cea290407a833e827f31741ba836f19fe0d641bb883d04d212bc1de8c831cb9047607d835906de3be41c3823f027e110c08e423f8d7603ec1ac836f06ea0c0c67f8ef9070e1a5c36d8a0b061208fc13180270156002c3538d37169a125a184c311020e1ecc0368126827f03ec1ba830306de33fc1ac83770d16197c184831100a603fc27987b312c604fc03682190d4e00bc3a38b9b079230bc37b430b84c613f40f781fd07310bb64a08a8f13d610fc4dd42eb820e31aa107c695041e2c2a131c885062d08fe26c84fc827f07ac5b7413993ba0914498413387ca368c3a3858d04c504060ca85df00fa338207dc65f027e05842a783030f7203ec6398c7f096a0ba421d82d3015e07bc5d5823e81f7058418184af02c20c0c25a8161027e153c32f83030f7204040ff81f701f63cfc33f83871df216fc09940fb82c20c0c25a8161060612bc0b08b65020207fc505813f0a9e197c18187b91df22d1c0fb8f3f03fa077c1c383e1077a397441b8139062a03c407d82eb077a2a0436487750d86149427742eb9802197c745800b13e504e60fe81f70a9e195432482ed061621b47a18f0c820304fc0b083030a9e197c3dc83870626193c3e08ba90c923cbc77c81011422187c32a8b2b096a04ce1f08a0b0fda135a080c13f02c2153c18183130c9e2ea450886491e5e197c3dc8ef90f8219541c3886d0a3a2a0452084b5062619543248f2f05d6194c18d810114220f84505853302720ee474584030016232208ec11d026504e611e8b6f02722eaa449c3e103c121b62a782a71216157c46483af0a250e2e05d838a8d4f002c03f807d070e228c77c8a748b6b15e42da86a70b3120de51c8cd313a11e762d785ad1c7518964ed837f1355098e2a480bb04c5178605780b10c49177e2f481950bc2177c059883687732b3c1dc83bd1192002c74547818b1a2242271c019005a01fc1cb84e30d0240123b0c66b14e1114651e8292877b11441de8a328a2b12d467f42b58abe145211ec241056a08f226bce8909ae398a364c4511aea2d1454244d7943e114448c83bd877a0f0450d4451877e0f04506412b89ae1514678890908a2224a093c1270256328a35dc35914e104fe09f81610cfe25422b7caa719510e66328847f154d04fe09f80d917550c0e33f8a90827f19fc09f82e9148610ec0fe8cb3027e10ec0f782e910e2058432f854b15221ee463f82d3047f08fc436829e827f04fc05581b9027904fe1cc813f06061b240ff879d1e222a42181c13f19b2337c33f8a0b027e33641c3813d16e61e8412883030f020782181c65f1bd23bd428d830312e6226a204c683186104fe0b0813f163a0c5209fc1610a96197c07f8107139a13dc20489d707ca088c1d4813d16e604fc2b786bb0cfe1bde1c38a0b1df2049c291812b0ec2)) (q (ReplayFast.packedGroup 6 0x93a085c133014a029c07d80a1107a04dc0fe810a826f029c07d8719026602945488cd9107a07ac124823e814b029c0508b65014e03ec38c8ac1014a028479d8695026605b41f08a910616097c09b87e3045207820b6c0a701f60284339813303fe0b9c18b8c690d160d22099c0a701f60284269813317b222d40b686db1dbe2a720b6c0fb09a605b418c842d173104ce05080a703ae04cc05380fb01421c64173865f034a065414f8a90832b134c63483530d1621fa099c0a701f6028433982e70cbe1a04428813313da1c1c07f81070b1a163c60781d10ad62da453840a1814e03ec36f81950142029c07d8719042a0c940ff82ea86b31bb452042eb81e20baa192c2150142029c07d8719032a03c419282eb85d60c6e35a8a9085d72a0418d8a4105d61d3c3ca4325814e03ec1738324842b028405380fb0e3206940ca8107042a07bc1ac856f14e10d66050821503fe2a0405380fb0e32077c18d833386621db435482eb951e298c5118439190626f210aca910d6a029c07d8719014206940ca821510761a5c199821705d50cce0ca8107014e2dba18dca8114460efc5054215814e03ec0508719034a065407f8107152233b41dd8a8106360854545431b91f22a3c5318a230872139c0438940832b029c07d86df0142029c07d8719158207fc54881950d6a0c2e79f83e1060629c446d824e86070ef4500424f951e298c51184391906399a0cac0a701f6028438c81a50569028605380fb0e3221440508bd902f1061605383028143029c07d82e70cbe061412780ff020e02840ca831b0cda1ad405380fb0cbe0b9c127810701fe02840ca831b0cda2a42127c0a701f62b040f781fd17b20e644358a70830b029c07d868105ce197c09980ff020e02840ca824f0be22f6418d830b0622061218dc6810666195c10b83988617029c07d883b0d2e1c64428824f0266041c07f80a1032a191c18586e309ed0c2e3b984f6849f12f42a5831a8267029c07d871910a23cec56086950d2e07bc0fe830b049e04ca1a9c1ff0b0616145e98ac080f71a54490854100f62a0a09cc13914f1069645187c7107e1fbc42e81a510f10d2663486950cbe2264773434389ba2c0a198c59b168a15e4542425984b21142197c773051e1642196c8170a2d0c967418f6d06610c6e4b28eff11a90c3e42b8d30861b19c410f85ec860f0e0c44542ed9e8e0cba164c65f1e762b043458a0f14310ad626c816c853f29c433985dd0db612d466a89ed04d33f8c004415190ee1e2c485410b82a2042a12fc2e71305054632f82e70d0231bc2c6815084af0b9c0a887ac849f0f946d187470f01092627481f6848310ac28c423f8be21cb424242078be21a0443f88910bce184c7d2420384360e2455941f787f209020f5c5a90bde0cb20a3c1470591028651280a108fd05b656b8f3a82a3005455986cd071105265f98364828f194415340a78686007e0a4814703fe080c638864b167205b400f80a70f51052607d8349003e080c0a381ff16723be463886530bf22f44788838704d205241eb84af178a250447c8c831446021c69f414983fe225c1038a8700f208fc3f74147828e007c07d83491df1051e1eb801f070e080c07d8349029217f45668a73096a051c0a882488293080c1eb801f070e03ec1a4833913d62a044dd89410292153c0a3825f0bf6320c1768a8f14461c8c39286ef0d7a1dbc4de8b8514aa10c40fb414981f60d244dd801f13d60ce447c81eb19060bb454787230e4a1bbc35e876f137a2954218814903ef242c53141eb81f60d2447c81b3128226ec00f89eb04060e1c19c865f0be212bc51180870292298c204830d03d603d45688a4083d735bc41180028293093c078824f029203d41a98a410e462e44377876f14a9051e2a7865f06ee1ee433e8c3f11b60022068c6db1481027e0d988ec803f03ec1a4801f013e080c32f86850f75027e00f81f7064a0dbc10185fd05ae0a6c02583d7153e12ec04f401f85d21edc10180d1003e07fc62b401f81a2007c174868501f60d2432f8147032e07ac0828afd168e339c20541eb840603440a38197096a051c07d8349040603440cb865f0d0a2a0442781518b3a29020a3c0d101f60dbc34282030692197c2f889b481a3007c0a380d110a20542068c2e906de205405d83070932127c1dc802906b203420a8c0fb0692080c2f8836f0d0a05440c2c6d914e1054610181eb01f60d240a382e90406181c00f86850cbe0f5c54f83e102a20c940ef8235014a1f8c54081e107da226c4658661151617342da415184060dbc32f83d70f7217c42048a9f01f60d240a3801f05d203c466c8185181a05445408a4114c62a2c2998f350eaa1aac70d82158b9a282a0a8c51b0fd9051e07d834904061ad400f82e906de1edc10180fb028e05440ff85f916722f4414f415181f6080c0a3801f06de0ba43db86850692197c12b83d7153e085418781ef03fa08c40528be502a20ad45c889f70cea2e3215ac8930fc50856101801f05d20dbc3db8685053e034410a86d90c5a08ea10ac3fd04290a7e14f830718a1095e07d8203028e007c1b78685069217c41eb8a9f0db218bc1f08231064a336444d81e11415051e11a84e90649007e07d868504060d2432f81470f76051c10182570cbe28543148203028e095c0cb84b504060ba412b836f0636) (ReplayFast.packedGroup 6 0xfc19a8156807f3b7c71a851b0cfe082a007c4991bf605ec6f08e2f0746017c71a81351a7600fc038830b1de62bec0e180a91c6e36ac46780e5001d03ae086810901d613da09bc6930d2e0634463411f823e38d209ac135093237ec183817d0312063c0c88d8a826b12646fd8307031235ec0c7819102fa2e7c5d081631dda38d409b8135195a010c1458238860f130c60b80431012007c71a8307021a13666bd811f823e36aa26bc5291c65130e6718cac893338d40928daa892f2c6458b8698891707942cc8b9d1fd10bae175819688f3192c7d440ed924603b2239cf5708e111763dc8f750d3107ae0f5801085330a64551408b8dc2022a1c0c4111c8d0d562fe8af8856b131463842b1803e2622147c0171f1900c63ed8030832b0ac4245860d070103b62c083550cb60dc4076825b139e14bc3c88b5916961dac55882b508ba0a3a0c2c553039102fe30085811246096c05f819508e60612163c2c7178d081628185091bad0406009810083e708140f9802e83ff07fc48044619186021c48143859c7e336c7468e991d361c24736436b86d617e42308e5086d717e47288819091a160459c8c05070a13541b588010a8a11e2098c1311cdd11fe72485051b5911e60f884e486d71604230807f08f20dac5384479888a270a230c58100fe1114611445180be01dc2408fb8889b06740cc80e71df5112e34b869316ad03ee02a80fa887f23e40438a22887704940948c9e83c3226c0f04407880e10542118c9a86a308c433f42e5839a007c10442c986e61a0c2fa82e5124e18fc775424f86e216044e5825b06aa093c5ac8b4b058a0b2213bc1e50fa509160f282e3048a2d1434e876d0eee1c84367827706a10fde0b9829b0faa130a150c1730ed1083606482a107ed04de1068136826327c46df85031b75046635286fd087604640988c7488771bf44cc8c66867f0cfc5d342999346279a12ac2550531102e6be8cc1023636e2203ce07083a32621f7c38707de148c1d243fd98861ca21f7c971026a047c63d43ed802a33ea1ebcc3509f502be05787a687a32a9c27d43b98d4a1bf423081b3163507ae1e981eb0b41068652f802f03423da41dc43cf8dfe304a067c0cf08e10ee61798d8e803b17e45e8801d145a00ba1d0c58107410ec62c0885a87331d2470d43898caa0bc41798bf109f20c2c084438386ca0c2a1bbc55302062a54757436582060f547574361878225621adc3590cda25d21acc01f13010d061a0896a86a70d044be43498f060f9427d41ad85e606b219dc4c90a3e27ba199c2ef13910cc648981e512ad01360268734864b1b0c2754319881e18ec23e43178b1a2612188c1d908a102860508a8a851f1a0414742b38026009c1f382b2861730e45ae43079e7a254c1e742ed83da07e45db896685d717d42aa868106e6375417242e98c86112a172c44f122d0986130889485a33a442d98e428593096c5a9426184c22d62076c44f0a5e0f7432880ec856b096c6a2861b16a50a7e0b9837a82f305e422b4297878613b2147c58716c50a362f88ba484bf021c21c8d4e84af13e45f884f71b4604220c9cc110325093e2c6844c8493173c794423f8d061a04785803a8453007c7d34223803e1d9a0c9c681032508560d48558840f012c14640ed8be60d6c076420386c2222a0ffc8c1010e257a0fec84906f505e6025817883ef152c19d41ef99fa124c17241eb8ca232ec75741dd87be0f345b3411399162b4457d83a90225075e2698ac30dfe07720e8c1451e610696249843281af035c14d419586e2096c3ef418587de013c3e5417988a21fd4057826a82db1a045994151851e04e20a4c025004e164209cc1cf11a504de40d8f0c8267021c085c4391111041e2fe80af05a20af42388479052d01863628ecc803f007c657806081f7013c22b4061803e2f6403040a78de22a42030ca910de20182050cf6f141501ee3ad850e80c3029c03d80a701f60284174887100c20ddc083819702920c1c548410780c202843428a910be219f453840a1814e03ec58480a081ff08a4176806c814329c432f80a1014e03ec38c82e700c20ddc6348a7d138a03c441d81df03de3cfc4a8830301fe041c0a88a70820f0ccc5404101815601b207fc3e10fda0c0c7348837027214c419840a1814e028405280fa814301841bb80a70cbe153c3dc80a101f5018605380fb00c202965ec8a7080c3018405387b701f6061425d84a9017a30245f940a196122a42030c0a700c201ee5ec80fa80c30c6c05380fb17b2029c03080fb05ce080c12f4061814e03ec38c807b02f201ec0308683014e03ec17381ff18d20c5c34a892b0a8219141a4407b80c20284111810701fe018405380fb03fe21446348113079a01ea050c0610ffe029c15a80fa80c3029c07d8bd9014e03ec05086730216086c0308719034a02945568a7080c3029c07d80610266028466c81010622095a080c0a701f61c6405086730266018408585a919b220f40528a91040e08fc0fb842b1d01018609980a701f60284339871905ce197c79d8ac10d1607bc0ff806113be06945408a0f05920b345fb8359049d018605380fb158207f40f78f3b0d161a5405280a105ce197c63786b502023d9c030410b986e03ea052c0a1014e2d940b6813307c20c0c08580a701f61c64050867305ce277c0528cd908b6)))) (q (q (q (ReplayFast.packedGroup 6 0x134c32e810f02da040c0d641c381fa019c0d041ad8bee043c34086ff10de308408441a18db6134c3398441153a2bec35c402380ce00ac00a80230052196c2cf81a080cf19cc2208427035a19cc2208911002a23cc00f810d004600ac26f8029065a126c1798bdb00ce088c1508da2835b007c08684f50886007c08681d70ce611040d68023002a00a4196849b043e0d1c11d8459152104ee666843b027506ae3398427088103fe20080fe8353241c52a413b990a04ec6d041a787c20f9c0278ae0834b124c288419387d20a520c8c11507e2148c0c1c3811b9d05fe00f898682fb003454841698d2a1a2c7d681bd0d2e26720afc29103a608ea0adcad111d1054e37a81690e1505362c08b23074217842394147803e0d2a01dc407007504ae2fb82548223161c18b40c589aa0312075c0dd01d503fe2c58220808f011c07f40c5805604aa05ec1fb056902e613f81a50c5d023e2c08c110a5e023c1278c14803b1e5c00e40b78bf207aa051c4d3070502765628c2b082e3072026c8ff01ee246a01dce0d1c12105c64f402d8a9a1c42006c4b5007617e425780c5013a212c2a185390ac20a9c48581470cb61024341800d009a028c016802b0032160c05b8909007a16841b7835d13160b3422c862f1386186433a867f046a0ee2051c03b0a8617e425780c5013a14e42b0884b054e051c32d8409003e155c22c862f13860b0c0518bd1029a2f74017409d8bf22f9c05c404d8076150c2fc84af018a0a9c0a3865b0812013400f8bd10aae2f6404e82bb0d3612ec254819102b602f422c821b029a2f7401780b70222250445f843f000505362d285a10b063192008cbd90021051e32d85f90076102402684af001a12d425480111eb20314425818315be19fc11a8118823f3a547368cdb1d1a38fc240820c818b13541d540b9895e013462740a382b60dea04acd331a5a142468c403b8076003458880a3003e043404a800d0231028e01d800d1ed5027600f81fc812b12d413184431e2100ee25a88fd0bf22f4400f84af009a196c08b85630022212415d803b0c5e12ec2b88095017a1e4c30c845d013a24440af8191053d027608b85f9007618bc25d8563012a02f4161801f0299025625781170022013401d85f90c5e007c0098023004e09e45e583e302122e4201dc04d095e045c00888490ac63d0422c80a300161fbc3e388a310ba097c43c400d8bf212bc0268e51001a17e432d8eed018a02e401d862e801b02540fd809d096a003400f837a801b0034008409d897617e432d8f710371020e2828eb6801b17e4257804d1ca202542ba8f2905d2027421e84a9098a19fc08b84b50ae6196c433862f086627f43368eb11c2208d42d08f330b2625947b8818b02fe06ac0068299070a020c4fc400d83561e6c1d289c107de102c1f8800d069e37b204ac5f915be0252072c66314a9031632d85f9081212bc254857508b9025625a8011097606e2026c4af009a30442fc862f09761de2041c083084a106c7484083990e337202dc05b1a9a106c631405b8832109462f400d91be0e14041805b1a4600346a8405b80b60254679405b80b6047c06284870a1236c4640820d1b7903167378dcf1d5637b415180c501ca054a08fc9f9023e39bc75581471bd9047e646841d196a33bc66582ad023d051e151811f818a085204ac1a7064d00366308d4b001a34f2041cdf11ce63aec6a98e531bae3acc75f80c509020814307404d86d6304416d87e6803b2d3c7a9400782fa17ec003804d0039019e32d8394809b151c34182eb02b20dcc1648066803b001c34185470bf6020c0be801d089e051c0c982e5026a2e1c02640678d32190437d401d80ce0254003817d0d06151c2fd8083003a04d44238447031a047a0c8cc0915a906360e682ba812b019c0be801d000e1a0c2a385fb010604d425784a3009a2efc3b0856c80cf001c0be86830a8e17ec041801d026a02544e9804d8bf612b447a804d08f900762fd817d000e07c415d85470402007427084af00cd007651680070402151c2fd82a7169600740ad89a706da111c22c8280800f001c0a3818c831f19041ae8698828f17ec2a3844f028e121430a8c54831b12bc2a38067031a0b4c62a418d82fa17ec003818f0a8e063425780670c5e3154161823b1f22083c23e418f82b2063c50a418d800e1a0c2a385fb0106111c04a8537023f063404a807f0bf619241b684590322047c31741918bf6315422c8fae831f1a443208f06831b3ca437840838cbe3122003c17d000e113c2fd82bb04ba01f462a40078a8e17ec00386830d320d7c25784a30a8e14f43418082800f18fc2a38539094612cc5a089d9000d05f62a383710d0609ec378416388c2265a0abc93306b1053e60b844c826f009403e801300fe08242fb85a6826b00b400c8208823f127c70840ef86c63c9a075c57314b903861bc893a815303bc23d405f8a4e3b6201fc01f0211003e2618443093237ec01f8575001e017c27f8045003e03aa02fc00f007e017c25a801f021a1bcc6bd405f9c6a13a426c400f9c6a13640b384991bf600fc2b98e370aea38d42218e2f09d201140bd842b0956007c6f08e391c6206a400588cf001e1ce477d8c6d1f06038475e872d09ae053a01fc443093237ec5cf8ba1023e35ec27480450856007c71c8e31001604dc075800f1df6) (ReplayFast.packedGroup 6 0xfc0b98a470ed100fe0b6803b18f213d45ea8a711522005c0b9865d198a32da00dc01b1722253a00dc01b02e600ec2a9805109a60ddc02a8117002e051c1c38ef9024d006e2698c1b01fa05cc0288377002e05cc00d803f074e14643248b0080ab3c0c03680cd033101462a985c9030205ec028888d0095014654885c901fa17f47a28fac809705cc3b4803b0dd6072201dc117007605cc4a78cb71521011e07880f31e96056a01fc02f16963eaa01dc799002e1a1434086830d12210466a8cc2802f134c33980a900a2029400b803f0f32011c02a83c50096192c341832108b6002401d801f03da0264051812d001608ca025c03f015201440528017008e19cc269865d07220542023c841158e3bcc033403f810a00fc00b80a506560144054867306b6134c32e8047013e08c408481510d0e012c44687d7055e28ba04fc047007e005c052832b00a202a4339835b09a6197404f81510d0e012c11887d70c5e015c510409f808e02142a9801700a219cc0b984d30cba1b6c75782dd1f02310c0c482ed0462027c1cb83b7058e138a04fc9390e51011e0428017014a134c2a98b7d0cba19cc0288047039e02a401f81510e0e05245ae4085807e005c052832b00a202a433984d30cba021409c8151003e0f3a042c67303ee06f40238235013e0a22023c68506b6011c165404b97f608d4109403f802e07e402581730ed200fc32e804b065605cc0678698807f134c028865d00962c7c05283e50aa602140d0803e810b134c028865d00962c7c05283e5158d012e0e5868909a6100c20284f70096002c08082128097007c26980170d122df405283e504a21a0c025856b09a6005c3448b7d0c960144339832103da0cb2025c4d3002e1a245be8b910962026415b82bd178d005e0528051015219cc269865d018a005c0128079029206d432b4017802e021477983c509a60d9402580fd005e085c2698017010a3bcc06b8acb07fe10a418440d781ae0b3c21b40d789a6005c04280a906561e640258ef3078a0d9407e802f0cba19cc778826903b20d5454840c5802e021477983c509a60d9402580fd018a03fc01740c5802e100404289b7014a19cc0b980b3016a1a8c38f821f0f1d021600b804b09a6021427b8bf10221021600b804b014a014405480678d12152c2a2870700ce007c42a40679dbe1d2a025c799014a0144054867302e6134c32e8ac3026e2b1c62d8f4b0d261a241ea81ab199e2e6c042403b8c962ec200bc017065605cc1c78a90802f05cc01d8769002e134c01d873f014a0cac05481730d0a0314025403b82e6014400b8b91014a0cac054867309a6197403385fd01f63abc27e868914161c1c04280190766231c06b809f007503ee03385fd002e02941958051015205cc3b9810f0d0a012c07d80c4821f19cc32e832f0e0d019e00b8b910979012e0b984d30d0e1a2410984fd0092035a00bc0170656033a00bc0a500a202a4339817309a619746678067002e0064025829b08ae06d40a5859103960844202833705aa3022033c0a500a202a433984d30cba043c383812b00ce07542c882110a31019e0958051021e1c1c0b980d700ce029405481cb02f216441c786db19ae08ea0bcc051021e1c1c095858b130904ae028810f0ce619741a1410f80ce134c087406782e6333c05280510ce6134c28c8a9d074e126c67a83e500ce1a0c11f825105260af4258856a80cf134c32e870718fa209c0334111803e0262087c68909ed031606287d682131b6c1958a70814b014423c8707194e2eba04cc067021102162c88139002e0c42028c32b010a029404c810305e20b9c0b9887b00a22d72062c5fd05ae035c4ad40a581320b9c17982f105de02a40b981090bd6012c4478a9081332b1c028c05105e20bcc04c807912fe00ba04cc051010a0bcc17782e7015202945c883b516920422028c2f105de02a4028408585e20bbc054808500a303140b984d30c06026439f805108ad03160b984d317e21a4c2a980fb158e17ac0bc408585e60bc4173864f02e619743b48085005e03145c886db0a960e2437f81dd039232f2062c2f1010a193c0b98769018a17f430081bd0146061454840cf8bfa2a42062c0850c9e05cc3b482ef01523eb45bc81bf121a2cf40674085810a1ffc05a84d30ad62a72042c64f02e619742a586990bfa0212054c0a9021e0bcc2fb801f018a1a047d68108815303142fb86810cba014c028804b033e02a43cc855119ca11241fb40a9818a043c02885f70ca6012c088817305360064009872d015103162fb81731f4204ac08780c50ca6134c39f8b910bee3bbc56383d5062a22f408b8a6c825703140fc80c50256013c563412b818a17dc0b9812b0536004c2698437159504462fb8cbe818b17dc3408fad021e0bc417981730bee0314667802f0222194c3a3847b026e2e442fb81c51929035e60b80d700d9044608782f102e617dc0628ccf07a103160878653003e04440624137878a2b1a088cc11026d031608782f107a2043c17882f3005e2e4417786530222066c0628f9b0bee1d1c7d1847a833717dc0b984d30aa63abc0cd8747050e169a0b6cb9114e1044608782f305de17dc3408fad02b9043e08784d3158e1a043838581003e19cc0b9865d022206ac1ea811702da1a8c453410f8ce6007c0e1810f05ae0cac548410f82e6)) (q (ReplayFast.packedGroup 6 0x3064028c4231881009601280d7007601443a0809d00ff01fc39e8ab680ff105420e8ab480a32bc4573841d15250096116807f0049009e0218050804b18e431e85c701ae196c32c802501ae00ec5788c2b0e82009a03fc22d01ae030431e86391c8e0fe42e1407d87e20d4a013cc1d08263102012c7d7019e2a2a009c0d70cb6197432f802500fa004c013807907ce02ac104807f01d202d457240e981ae197432d868d0d1e0acc32c8302816b2e2c1398bc280ff02ac32e80d70cb61a3403e863d00fe169c005803b01821f843f487dd06761f62055c0b501ae197432d868d0d1e0acc05582d70981035e47084b51295030632c8a910cb6197c16b80d700fa01e400580c1172a2f3c57882730fe1035e31c863f05a611642ae8bb4819f0b5c1fc8676819712d447040c580a61cea05fcaa5156e16cc564408f896a00ea02acef9070e051c5f48beb0c3d00ee505843d140a282c01d803d141100ee00f895713fe00ec501857914161964504808f06622f6408b8a3b132a27e446b866503ea03cc23289f5098e0152047ca030af2282c5ec8117132a27e449281f50e2a1c3c4fa86ab02d6166c5748074807727fc2578a08805f00bc1b8803a802b294400a80bf011e2062061c2f5153102f609a819281773aec75f85291be102e647a81a6807b00f4006811710a502562818abc80b70a6452780c5161d00f601e85f906a22b7a01ec5f90c5e124c05e800d15be10f408b8f290cfe08d432386451c7a1d04771805b031a3844605862700ae070414e803d012a287467584f0812b164c208833f0276174c3bd8737017202541c98d210242316204ac0951a5a0fd469740b98ba61ba438683270172324464980cb164902e60d18393018633242288cc6807b17e421e8f290c8a38f4771867f15be08d4317805b001a302c0e080570926384405e8741044e164c187803d199a02e4208832719960e4c64e40b997b217e4317843d00b6003460581c10cfe2b7c11384931c2208d479486451c7a015c771803d003e191c154820117a228741e58ceb0172225431240b9821a046202dc5f9087a3ca43228e3d1dc602f43a0867f0c5e0aa456f8201046a045c5ec8bd1003e003422280b9019e035c237802b017617fc4df875f00b60c3c53488ef01d206440b140e99426021c48f405b8a46016c509891f010e239206bcf290c8a11142fc843d0cfe18bc1548adf046a1d7c08c40cf817200344ff40bb817a196c1f183b1038e043205ccf290c8a11142fc862f087a0aa4611403d823e3a6a00ac01110ea0b5c0fd81d3045100467d488490ca600441b88ddd0b06294404b889480230dc43298ddd019e0e2c424803d002a0f1c008403d819e003442484350d0a2d542bf80bb06e2194c6ee86011506055478380b9184600f2067c57f06e2194c40a86010b7103362388b5f1c9903163ce82d080130dcc130400580120012059c0091b0d02a60048a9a814b002437240a3801219e204fcc771161026e1c5856c810b20b41df836080ef07945d1892480eb295c03a89fb096a298203aca63022e10f45ec8a4514b60fc403a89a9022a060a03ac52314c6045c522407380e609cc13a8bba80e72dfc1388b8280e316ac2e840678ca21e3202ac54b04ad012e0be8a708077096c076814c801300ec0258009003e1f32004c04b00760024459807300e206cc07981710dba1c4c19e8bd90f9d012e025801f12f200240d9804b116601cc03880f302e21b74389833d17b2207a025c04b001222cc039807100ea06cc0ab80f302ca05c436e8713067a01545ec800d104101565ec8824809722cc5ec801f11661fcc406800d022e201c40184b5022a1fe4291843d113a17346eb40098012012c00f87ae8097012c00487c5007600243d588b300e201d400684b5087a1efc3da889d10b207942e68579100a1c02025c0090f7900ee01d800900e601dc038887d0f92012c43284cb03661d72025c8b3110e00243e4803b10fa0154039807700e2152c0258873099a14b43ae876503621b2c0bb80f100cd00ee443803b10262b34455403b910e00ec421837105f622cc00480550e0a0e6a01dc0090f920d344598659001201540428545110e2b44078803b10260dd4305893b022500ee039803b0c9a0d6c415408580e601c4432809b0e4e1afc4f1808481373114042c01f1025019e2a5889f10d622b476c85770a6a237a004c8b30012221a028c46d15c50026042837911ba002400f8050801301dc03880750d0a1a0c3e1800915b6019c57540098f863fbc3418685013640c4077826b001202ec802408580ee01c403a80850f863fc48174085803e021425a88aa810b02143fe87f912de0dcc3fb809f0ff612bc406409f80e6027c403843d113a263c3b6872117b224d43f9409f801a2032042c05106e6027c08b837302ae021405180a5106a148c41740a5814610f41b9882f106a01cc038889d1c8e0fc46a581871bd9028e01d80f1128d027e409815701ee00ec421408590c220cc62287230dde1e7c5ec881c80cf33447a240559ed21f0a028c70512dd00ee55c8c44805f01f403f80b3016a091a00bc65d02e600ec00d86db1722067c02886010d420f3400680170d02160401780e912e6076c0f7402f982218040f98259005d005e2a5805102e6005c35086db076a335452386ea80a300fc36d846b002e) (ReplayFast.packedGroup 6 0x1e0038a7081c315ec21c8b81077e0faa003c2d70bfa01341b88035020e001c101878481af0cf40798d3481ab173401d40cf9bd63a742948e96805f135403a40158bee005401740cb83c200ea064c53900e9031640080748183007c4bd400986fa002439840bf8a9e00d454840bd8a3e00ea05cc0f51772148436340b5800e29c2059c3250e2d02ae0f28304814b387413a8d48813b0cfc04f83931c16366c0948c9a811f17f45778fac800b0014478408b800a2dc203fc00501c101f6002840880f3001451d4073800a314a038c0050c3d01ae00287c080d300145b54059800a1ee2028c00505f101360028f70808700144264035800a31ca019c0050e0500c60028698805300a461a8f3c805b199c1944029895629c2013c54700e900960028b7d0445004e1df808e801f0f0401d4007805a001605e8005000e08d40038005001e004c11780248027004c0b785010cb202ac548400f801e10ac0024013801e001c0028013045e10ac012cbad188218f431c865900663092009c00500261a3c34886590cba1a3432f80250536009c086844d005211d45ad80728053003c002868f0d22197c32e806b000e08bc77d8029021a0d1402286390c820cb43c983370ead009e34680130d22009414d800f0cb200c449684b51279009632c800f000e0014009865b0c7a1a4432e868d045e0134249803500a2009457f85951466299429084b514963c3c2f481a50a920a4c0134025800a010c03c800f0d1e18e432c865d0cbe04341038efb00520094196857704150146007868f0d221a3432f8497040e2ddc0928b3e809b110c0024035801e197c586820716da0494598403180262bfc58282750005003e01a8007000a004c34786910cb2197432f8235182e053c45f800f045e083c0184035800e001400986910cb21974346865f01aa08d4781806d0202305c024829b0062013403982bf0ebd00c634680130d220a6c347865b0cb2125c57f8b05161a000c2ca82751261009600380050c721904018890f0ead003e32e865f0219001e0ab800f000e2fd400286390cb2197431f82410415003e002863d0c721964003842b17f22fbc012800f0067171c03e4025800e2fe400582c31559001e002803b17f2001c5f68049004a2fbc20c8bf4800f2fe401d841f17e900164a580cb000a0144003894b095e00ca002c005007600d400340518c72001432e86591d8618fc01d80070a3200d6212807e800f00ec00380e91569001e002894b0cb618e432c865d0c7e0f842578ec3017e14640628a96800b2afc32d865d000a001c60c83a719be2cdc08d8b12800f014401d40058076196c32e8005000d00ce01d865b0cba001e1f087a2800b00ec3d18c250cb619741f6845f000a252c009868f0c7e2f7c257846b08ee03246198aed00663b7c29380071212203c0b3808a800b252c32d865d016a001401d80350f4623dc1f04035800a00ec05a894b0cb6197401a84af07c2027201ac005007602d404e80050026196c348865d074e337c47a80b910c62e4c05f8afe800b252c31f863900e2144c05580b300e2252c2568411016a0164009865b0cba197c61e8bdf180e309406482a3035e121c05286ad085e092c0348005006a14247bf8af6817b004c46c894a8167252c25a84a70972004c32c868d11061d1431740719296004c346862f00e20b1405980bd12a902ce31c863f0a2e12b425a865b0cb219740608c41188e02cc59f40c180261a3431782c5017b002c61140718c7218fc28b8427129612b425a80b50cb6196432e80c100e22cb45ff80b3180d01c621380b500e22cc40948c1880e302d40388c4102522cfa038c94b016a030431c863f0a2e12b425a80130cb6196432e8071164e2f7c059c50514ca285c1e18a2880e302d401c894b018206bc31c863f0a2e12b425a84110cb6197432f80c90546264c4ea80b30d6609b4241869f00e202f424a8b8f0b2a299a060cb3b025230f205fc6590cba3b0c280816e816b252c31c863f157e145c055c6590cba082c25a87ec80e7004c0398add15a609bc56c407f891e1a3c348868d007602ac19180250a02014c0b7849680fb16c454540258cb61974213873a8027035c0608025016a00ec009807d00fe127419180cf156902d6060807f01ae01f469b8019108901f603e801300fe035c32d863d0c7219642e3862b0fad01f6009807f004a035c01d80c10b7a08b47694013802600941168ac4802701fc01280d70182004c5a88ac5185608dc5fc80d70076030432c865f00fa0d02009c07f05720094009863d0c72171c562849d0c1101fe076802501ae00ec32e80bf044a08b411580b5158a2abc03f835b050a08f205fc0ed01ae030472380ed0cb202fc33b8a8a817f02fc11b80ed0cb2197c6158c4d17662fe42d98352817f03b401280d7018219645458e47017d03b631e86390b86119c05ac68d0c7a030406b840f08f60094347865b0cb21974116822515922b1455080b506320f841818ab4816b009406080d7081e2aec32d86590c460a0c55a8aa90b2a175c53c402581da0094009848f172d009607680d701821a3434780b50632020401240b58cb6197406b83e1016903b606b803b01da30ac20d8c4081db035c01d8425083a3092074cac5019f107c55f402581ae03040128f33016b00ec04ec09d015710942108c1c813b))) (q (q (ReplayFast.packedGroup 6 0x6600f800107be2a041ed8019003602741dd819f004600fc06b84d3016e2fc2011c491091e1cba000c0230d6a007c04e86f1006219bc01980010c9615fc04540018d6a008c378803100660274337801f012600041f2808b11a20b047ce40018062027404986b500461bc4019866f001600341e68f17015e1ca425f838d01b23e7400080248067027433784d3001600cc1e6857f14b100ce34284d3013a002c6d1877307ca1f94373874700d2162404986190c522ff401980ef0e5d00ce34280b7031e039a018ca71001a027435a86f10ee6368c3a388bd151e12a42a58f33194a006c1dd803110d603c4019815d094100ce0068a81006a250451188f9009e03142344031813a1ad43788a71001a1dcc6d18747117a2a3c540854b1e66329400d83bb006200cc01a804f8af625040748a23026623e2019c09d1e66329435a86f114e200343b98da30e8e00c454088bd151e15ec00f8023077606a44c4806b14aa288c26688810d8218da018c0b70191008e00d86b5003e0274071803100460f641e4803301320d22019c09d0d6a006c07180310046002c10f8f330b8a186462a4023843e19c400580231e6617942e287b11b46124c30c8fd90065008e10f800b11a20f9478b802318c900c610f80e307b60f7c5ee80fd075e1dfa00dc6b5013a154c00d801907b6040c04b8051009e087c0188bdd1e66067c3bf405180ae040467f80d106e63cc2027c01b012e013c024810307b6154c35a809d001622f40388f3301fa08740418373032e01440ce40fd8b8a18ac5ee4083813a002c10e808280e3040c0cf83fd004b051c097401b8016027400d821d043e086401286430c9226fc1d488bd00e20994041837316a5020e77c83870106110c0a38122810729c4028c4a9036d009604e801b043e087400580830d6a007c028802518aa0f92012c0250b11014604e801b0432087c00f800b1e6626fc01283ad0b810096308862900ae0fec523805080371ad404e801b0c8e19442698ec08037002c04185530d6a00c424783a71e663c143f2801b08d6110c155802518a100c62a986b5013a171424986190c523f64018809d0aa6002c60181611f16062c22181470279035e45488bd151e15ec4bb88f91282285c04381e5021503160a280e6813b031404e8a70818b044c088810f01fa129c08b8109013a0eec5348579003e25e445c892f011e3bdc477833d01ae1c3c0a2816b0ada0312089c117013a2922088c0fd007a0274533410f81fa00f404e8a6701aa29a2084cbd9013a26aa07ec09d14dd027e078802f016e13e204ecee30776027421683d301fa027c25a817e813f12d42528a91022e29fc4a380f10cfe0ce45298a890af203fc49f80f10daa1c3c38d82e1001605ac0878b97013e04545c4802d0726312a07fc0ab173a09da07ec09d096a1d3425a89b8813b3b8c084894709d2045c794866d0c8630d400f854b0016027400684af04ae368c3b9877108de003407e80ff01ea04444a289ad120a01cc0f283870f363862088c0d5135d03fe52780d5133d03f607e8a4f01aa293204ec109022e251c794866d09d23b8c04e8a4f136603f607a81151b9e03fc640409d8212045c4a38f290cda19242a58ee301aa03f404e857301ba2cbc020896507162f8452989e913720dfc14c40fd87b229fa04eca6b09d213042f0809d01fa16b407f8cf6821f15cc06e80df965e031204ec4e91dc629ac26080df0efa0272084c17d020f2a2c06a8a8082031234454403b883600ea07fc41d007503f620c803a81f7105401d40f98a4a00ea07ac523007503ce1f8803a81df149c2b540ed8a4e116a03ac53b00e9039e29f807481c3114c03a40d182b201d205bc54500e902962a1807481371a0c03a409980a60262041c03d016d01c60388a70805700ac11b867e808b1cfc27e8693143900ae2218bd9003e00f4794867f07ae2bec3238649046a08bc42f84e9008a307c25b84f71616306c34d84a70056039c22a869701060df41b38624810714042b48083013629a2041c5010ad201d40988083125e02940688e211c4a14a46ef40d1837a09d42ca88eb1a59026e06885b1040a376c2838ebe81073a447598dd10136020a068cdb30a122dea04ac09501c2034459a40e18b5a081204ac095166a141475a40d188fe14142d78eb28197271c4af89150af2122a040c3bf007501f60028a8080d70b8c170899080cb0a540654021951600345408aab0075005e4c68cb6800b2a440028021002e2a3c5a287750d82019403a86f11102288a032c01714e212bc538890b086200840028a8f168a1dd436084631445005e0108a710636005c48584db0abe1ada010ca71063600ec1dd83c101a1005e0028a71063600ec0108a41002e12bc035401794e21ddc36784af14e2005c4a086810be21b640cf86db0636164c5118ed917c6368c180811d00ca0dbc0268243131236bc47c402180ea17c40028a71063600ec00f8989004203e447c8359095e013403587770da63fa44f5406b9aea178c545402199d200842cd87590c663632002ca71063600ec2c980810d022a442f880e9128205cc00b800500fa01ac52088f900ea0ef415880e9128203e401082d7051a1d5454586ab027d02065488a8f03be29c418d803b01d225042fe817300fa01d416b82930536090c04080e1095e288a074c1e50561) (ReplayFast.packedGroup 6 0x12402983bb0002037400c833500662cbc0188035003e06e40ab80f1000a009c0c5807f137e030c1c380cf0f3600244a680ff0e5500060058047000208ac06d8b2f004e0cd401986210c9200c40258b29003e309c1b68be1051e3622000c0070052204400a8049008e009c06e8019066a2cbc05d80330062006c25384b5037a3e0421a804f020a000431380cf0e560134133806e803700a401980310c920cd406e8049008e3a1459781b90016009c2f488110316010c3028b0102be089c02540158c8600ca003cf03002a0f641e680070d02026c07682aa800f014c00f801b002a00f41ec804103160f3478184f3000e03ac02f803a800f0014590800680832dcc020401b82f623ea00ac0511e0613cc06e846b00320cd4597801b00290146781801f09e600145ea825702f6039c075803b8032006e05d801b00763ab475b85291bdd013e3be81c0809b04d430e808d00970e1c02d879b074a02546b14001811e000201ec03d000101261248000807f30d40004035977a0002019cf29000100c63368000805f19ac000402b804622ea013c43d0001008e5188a3f003e25a4010899b003a12d407a831e80432f64000401d808e28aa00bc0851061005601380e68027148451840058a9629bc2a9854b037a001427a844302310016000801f000a3ca433485530a96011c1e7806500562922002c0010aa63ca432380050a9606f4008c443001b006409d40058002011c27b8c1b096e007c00583cf000a3ca433480651012112a005c67f0001001600082351e5219a40324001809629c454884b514e2029c0088a81001a011c548800500160df477c82b106b60054010867b002e32dc254800100260b8c511808100460072000c00d0016001477c854b020e038c00084f68043003454880150d02005c2a58059000a002c77c8011008e0c342548107003b10340d981691c190056002800b1df20d6c18e82b1006a007c54880a700222a044a081e5002a175407a8cff1516041c0188033019602243bb80810eb61b4c05682ff032a142a00ac941151e001415880a71502288c4f580810489002e00f89891522004c1ac8005014e2a0451180810016250400e8245015a2a3c28a810680172a440058a81014e288c040801305c600341ac80050a9601fc3d28055151e026c01184390041004e00289ea8017001400f898913d6007c4c08005003e2a44006854b014e2a04511808100160dec4a08059048a2a3a005ca91115e2a040538a23010223e40238a5505c60b5c00585d5051a2a2c08388690af202b470d859703c6079c3b6877709a2133c39086d70da6028c0a987870df209341cf400b952200140058a81014e288c04088f9001a011c52a82e3151e15ec34e81df0026181c4d0401385ae176c0f48243005e0a4406987f5134a0172005c2d70bfa00342a580a7002232dc02c88a5054a3d1c0664005803e26244c08a81007e079400580a715220014511808111f226ec17088b90d3a2a2c00a8a8e800b2a0401f81e5001a001400580a70a9623e451180870102004c1218daf1c961c0408380e3179100fe0028940802700345408a9100260794053803f151e013c04f8252807f003400981e5160e2a2c2bc80ff111203c4218806710d500d60238a548067004454080471516041c07285b4806300c4540401194e20ac401a82e3002200cc00583591502011c548805514f6288c00984b50046028201ac011001627aa019c011001627ac18d82b105c62a044a081e506b22a440198a8f0d3a03ec5e04033808e0284008800b19fd00c65458107162900460088a910bfa011c53888b505ae12d425480a10c5e18645fe40239a8e0c340ef803e8023029c0088a90803b25040748a80802323e44a08a23010e00340238a55150229c4074854b00260044017801d151e15ec5a2888904fa1dd4218839d0d7e05d4073401d950229c400980e9008e005425a80a0802b021c00a4011950229c400980e9010e013c54780111516005645e8b070862090c4f089b0802312d4079400d9522005400f898914e22904008800d13021d6454086d3003a27ac002800b1282008c055401d806230ec52a401194e200c452a80111e2900565208a71001a2a0425a800e802312d405e400781ce3c6c03a40059522001453880a5006900160248145002a2a3c548800700222a041b88685003a1fac12180b5144615ec5c08a71000a1e2465b8f4f00c10076024814500222a0400a8a8f152200cc00e88bf016a00c47a78a4114460a5c3a88ecc803b2a441b8868500390126548800706e20da4121836705be30a40088a81002a2a3c2bd868514e2001405a8cb703523d3c511843917990056548800700662d0c30987d10ef20b6400a8732803b32dc538401584b6281c17b837106d20f740488f6301c22d2a008ca910066001c008801d06660052018c005006229c2023c11700fa045c025403f8d3a2a3a005ca71003e01340238a8113120d64548803f03ca288c019837300e6002c00284b500c5002e2a78059151e004c129869d01e2002c31a889f03a20bf2023c0330bea2a3201fc941006702fc5384031801a2a02012c0bd001e15f2011cd911311006e67c8489191d0066000843d0139002e017804680032a4400d80010092014c00580b1095206ec08c400b813a000400c8f3301fa08740058bfd14e1)) (q (ReplayFast.packedGroup 4 0x451a85211499003e0008011001e03e407a8047144d003e0008011146a000c0058011001e011c526400f8cca0b84264811501e6006403d400b804200444d78021001600044cd400b8016001400784b501f1003e0008005006600bc00784f080170014005800f804212d44d5400b8006003c06a8398800f003c014400392f200040158007021a005c34d85a303fe000a003c005095e00d4023800b000a00f400380730181001e0008005007a00d400383e1008e002c010894d070e3a22015c00500f200040238021005625244b688c1036600c201ac979004712d40024017895e0012008c03d00090036000802311c5001600f8001130e001407b8a3e8017000407c80f512c10016002817e800f000400b4005800a00844dc4005800228fc36a87170d86202c0238a5280030004002803f00222c2a002c00b000e001401f84e901b2110c1ab84be8017001c002803f016201b418988b70e7e002c02284bc800f00d4002c001000a00fc00684f68003009c01f8047000a13dc27c800111ce001a01ac005085a00fc27b40018002001401f84f88003009c771842d000100c60ab80b8805b055c016402982ae1d4a00dc157171100660ab8d54802b055c0a0400b846e002a004c1570285000600080dd066a037a000c007078a00a40808007078a) (ReplayFast.packedGroup 3 0x27000600040118a688007007c0024001803e0044013800500020084001800514ee001c4d94001800228da002c00300160b84007800901aa004c01280010af2001403b800d123a01e451840138026000400e4013801e00240058003000f03dc07c82e1000d00260028047002e00040028009096a004a004c0050016000c00a8009008e005e25a8a48802b000400284b51461003e000800b0022000c0078047002e293451a800981ee199417084c9022a0064368871d0eb6002400a801b005a143428780c707e602a4358852b006e00e40598d5e802f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28851 : (runProg 6 (evenMask 217) (s28851,get4 s28851 0) p28851).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h32 h64 h75 h79 h84 h96 h104 h108 h116 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u62 (R u32 Z3268 32) 62) 64)
  have u60 := (R u64 (R u62 (R u32 Z3277 32) 62) 64)
  have u56 := (R u64 (R u62 (R u32 Z3279 32) 62) 64)
  have u48 := (R u64 (R u62 (R u32 Z3280 32) 62) 64)
  have good : Claims4 f s28851 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4278,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z906 84),(R Z5696 u60 60),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1799,Z6572,Z1799,Z1799⟩,⟨(R u126 Z2816 126),Z7444,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z247,(R (R Z4666 u48 48) u60 60),Z247,Z247⟩,⟨Z1104,(R (R (R Z5862 u60 60) u63 63) u127 127),Z1104,Z1104⟩,⟨(R u7 Z1990 7),(R (R Z6760 u75 75) u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7752 u116 116),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z483,(R (R Z5207 u63 63) u127 127),Z483,Z483⟩,⟨(R (R Z1311 u30 30) u58 58),Z6120,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2189,Z6887,Z2189,Z2189⟩,Z3530⟩,⟨⟨Z683,(R Z5413 u60 60),Z683,Z683⟩,⟨(R Z1579 u63 63),Z6356,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u121 Z2538 121),(R Z7133 u108 108),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4347,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z958,(R (R Z5749 u63 63) u127 127),Z958,Z958⟩,⟨Z1833,Z6628,Z1833,Z1833⟩,⟨Z2874,Z7546,Z2874,Z2874⟩⟩,⟨⟨Z296,(R Z4711 u56 56),Z296,Z296⟩,⟨(R u7 Z1135 7),Z5974,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 Z2058 104),Z6793,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z3321,(R Z7796 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u12 Z551 12),Z5280,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1347,(R Z6180 u75 75),Z1347,Z1347⟩,⟨(R u12 Z2246 12),(R Z6906 u75 75),(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3589⟩,⟨⟨(R u7 Z710 7),(R (R Z5480 u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1659,Z6412,Z1659,Z1659⟩,⟨(R Z2607 u116 116),(R (R Z7200 u75 75) u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4418 u63 63) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R (R Z5788 u60 60) u63 63) u127 127),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1893,(R (R Z6694 u108 108) u116 116),Z1893,Z1893⟩,⟨(R u121 Z2953 121),Z7602,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4951 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1172 71),(R Z6016 u108 108),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u104 Z2079 104),(R Z6825 u108 108),(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨Z3384,(R (R Z7851 u108 108) u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u12 Z569 12),(R (R (R Z5312 u60 60) u63 63) u127 127),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u32 (R u12 Z1406 12) 32),(R (R Z6228 u75 75) u116 116),(R u32 (R u12 Z1406 12) 32),(R u32 (R u12 Z1406 12) 32)⟩,⟨Z2347,Z6975,Z2347,Z2347⟩,Z3661⟩,⟨⟨(R (R (R Z809 u76 76) u79 79) u96 96),(R (R Z5531 u63 63) u127 127),(R (R (R Z809 u76 76) u79 79) u96 96),(R (R (R Z809 u76 76) u79 79) u96 96)⟩,⟨Z1726,Z6460,Z1726,Z1726⟩,⟨(R Z2660 u116 116),(R Z7248 u75 75),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z4100⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4555,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1067,(R (R (R Z5836 u56 56) u63 63) u127 127),Z1067,Z1067⟩,⟨Z1931,(R Z6727 u108 108),Z1931,Z1931⟩,⟨Z3018,Z7654,Z3018,Z3018⟩⟩,⟨⟨Z387,(R Z5019 u60 60),Z387,Z387⟩,⟨(R u57 Z1239 57),Z6064,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2126 121),(R Z6859 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3456⟩,⟨⟨(R Z649 u79 79),Z5373,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨Z1484,Z6296,Z1484,Z1484⟩,⟨Z2429,Z7055,Z2429,Z2429⟩,Z3738⟩,⟨⟨Z869,Z5577,Z869,Z869⟩,⟨Z1759,(R Z6520 u108 108),Z1759,Z1759⟩,⟨Z2758,Z7322,Z2758,Z2758⟩,Z4232⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4294,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z915,(R (R (R Z5706 u56 56) u63 63) u127 127),Z915,Z915⟩,⟨Z1814,(R Z6588 u108 108),Z1814,Z1814⟩,⟨(R (R Z2847 u56 56) u63 63),(R Z7466 u116 116),(R (R Z2847 u56 56) u63 63),(R (R Z2847 u56 56) u63 63)⟩⟩,⟨⟨Z268,Z4679,Z268,Z268⟩,⟨Z1114,(R (R (R Z5867 u56 56) u63 63) u127 127),Z1114,Z1114⟩,⟨(R u7 Z1996 7),Z6770,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3198 126),(R Z7772 u108 108),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z5221 u63 63) u127 127),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1320,Z6132,Z1320,Z1320⟩,⟨Z2207,Z6891,Z2207,Z2207⟩,Z3545⟩,⟨⟨Z689,(R (R (R Z5417 u60 60) u63 63) u127 127),Z689,Z689⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),Z6368,(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,⟨(R u121 Z2547 121),Z7149,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4364 u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z999 84),(R Z5759 u60 60),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1848,Z6644,Z1848,Z1848⟩,⟨(R u104 Z2907 104),Z7571,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4726 u56 56) u63 63) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1143 7),Z5982,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u104 Z2064 104),(R Z6802 u108 108),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z3326,(R (R Z7813 u108 108) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u12 Z555 12),(R Z5290 u60 60),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1365,(R Z6192 u75 75),Z1365,Z1365⟩,⟨Z2310,Z6934,Z2310,Z2310⟩,Z3596⟩,⟨⟨(R u7 Z720 7),(R (R Z5487 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1692 65),Z6424,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2612 u116 116),(R Z7215 u75 75),(R Z2612 u116 116),(R Z2612 u116 116)⟩,(R Z3966 u60 60)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4486 u48 48),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1041,(R (R (R Z5801 u48 48) u63 63) u127 127),Z1041,Z1041⟩,⟨Z1900,(R Z6704 u116 116),Z1900,Z1900⟩,⟨(R u121 Z2957 121),(R Z7614 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4971,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1182,Z6026,Z1182,Z1182⟩,⟨(R u57 Z2086 57),Z6833,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3390⟩,⟨⟨Z609,(R (R Z5326 u63 63) u127 127),Z609,Z609⟩,⟨(R u84 Z1435 84),Z6244,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u126 Z2384 126),Z7009,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3674⟩,⟨⟨(R u1 Z823 1),(R (R Z5541 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1743,Z6472,Z1743,Z1743⟩,⟨(R Z2664 u116 116),(R Z7259 u75 75),(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R (R Z4119 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4594 u48 48),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1074,(R (R (R Z5846 u48 48) u63 63) u127 127),Z1074,Z1074⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6738,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z3046 121),(R Z7663 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z5034 u60 60),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1268 121),Z6076,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6866,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3498⟩,⟨⟨Z653,(R (R Z5381 u63 63) u127 127),Z653,Z653⟩,⟨Z1497,Z6312,Z1497,Z1497⟩,⟨(R (R Z2450 u79 79) u127 127),Z7069,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3756⟩,⟨⟨(R Z885 u20 20),(R (R (R Z5585 u56 56) u63 63) u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1763,Z6534,Z1763,Z1763⟩,⟨Z2767,Z7367,Z2767,Z2767⟩,Z4240⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4308 u60 60),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z942 u20 20),(R Z5723 u60 60),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1818,Z6602,Z1818,Z1818⟩,⟨Z2852,(R (R Z7484 u108 108) u116 116),Z2852,Z2852⟩⟩,⟨⟨Z285,(R Z4688 u60 60),Z285,Z285⟩,⟨Z1123,(R (R (R (R Z5872 u56 56) u60 60) u63 63) u127 127),Z1123,Z1123⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6781,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u126 Z3206 126),(R Z7780 u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z491,(R Z5256 u60 60),Z491,Z491⟩,⟨Z1331,Z6148,Z1331,Z1331⟩,⟨Z2226,(R Z6897 u108 108),Z2226,Z2226⟩,Z3564⟩,⟨⟨Z693,(R Z5429 u60 60),Z693,Z693⟩,⟨(R u32 Z1612 32),Z6380,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2556,(R Z7179 u75 75),Z2556,Z2556⟩,Z3824⟩⟩,⟨⟨⟨Z35,Z4376,Z35,Z35⟩,⟨(R u84 Z1007 84),(R (R (R Z5773 u48 48) u63 63) u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1871,Z6652,Z1871,Z1871⟩,⟨(R u57 Z2941 57),Z7590,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4730 u60 60) u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1149 7),Z5992,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 Z2071 104),Z6811,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3353,(R Z7827 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u12 Z559 12),(R Z5301 u60 60),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R Z1390 u75 75),(R Z6202 u75 75),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2326,(R Z6942 u108 108),Z2326,Z2326⟩,Z3614⟩,⟨⟨Z758,Z5499,Z758,Z758⟩,⟨(R u65 Z1700 65),Z6440,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2623,(R (R Z7223 u75 75) u108 108),Z2623,Z2623⟩,Z4060⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4510 u63 63) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1049,(R Z5812 u60 60),Z1049,Z1049⟩,⟨Z1908,Z6713,Z1908,Z1908⟩,⟨(R u121 Z2961 121),(R Z7627 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4993,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1212,Z6044,Z1212,Z1212⟩,⟨(R u57 Z2099 57),Z6841,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3433⟩,⟨⟨Z623,Z5353,Z623,Z623⟩,⟨(R (R Z1469 u30 30) u61 61),Z6260,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2391 126),(R Z7031 u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3707⟩,⟨⟨(R u65 Z847 65),(R Z5549 u60 60),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1750,(R Z6488 u116 116),Z1750,Z1750⟩,⟨(R (R (R Z2691 u20 20) u56 56) u60 60),(R (R Z7276 u75 75) u116 116),(R (R (R Z2691 u20 20) u56 56) u60 60),(R (R (R Z2691 u20 20) u56 56) u60 60)⟩,Z4196⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4616 u60 60),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1079,(R (R (R (R Z5852 u48 48) u60 60) u63 63) u127 127),Z1079,Z1079⟩,⟨Z1959,(R Z6744 u108 108),Z1959,Z1959⟩,⟨(R u121 Z3059 121),Z7715,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z440,(R (R Z5046 u63 63) u127 127),Z440,Z440⟩,⟨(R u121 Z1276 121),(R Z6094 u116 116),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2169,(R Z6872 u116 116),Z2169,Z2169⟩,Z3505⟩,⟨⟨(R Z673 u30 30),(R (R Z5396 u63 63) u127 127),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u126 Z1535 126),Z6328,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u104 Z2482 104),Z7075,(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3778⟩,⟨⟨(R u84 Z894 84),(R Z5665 u48 48),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1773,Z6544,Z1773,Z1773⟩,⟨(R u126 Z2800 126),(R (R Z7393 u108 108) u116 116),(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R (R Z4252 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4316,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z947 84),(R (R (R Z5737 u48 48) u63 63) u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1826,(R Z6614 u108 108),Z1826,Z1826⟩,⟨Z2858,(R Z7535 u108 108),Z2858,Z2858⟩⟩,⟨⟨Z292,(R Z4704 u60 60),Z292,Z292⟩,⟨Z1127,Z5960,Z1127,Z1127⟩,⟨(R u71 Z2019 71),Z6785,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z7791 u108 108),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u12 Z547 12),Z5271,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1339,(R Z6164 u116 116),Z1339,Z1339⟩,⟨(R (R Z2239 u75 75) u108 108),(R Z6902 u75 75),(R (R Z2239 u75 75) u108 108),(R (R Z2239 u75 75) u108 108)⟩,Z3570⟩,⟨⟨Z702,(R (R Z5463 u63 63) u127 127),Z702,Z702⟩,⟨(R u32 Z1623 32),Z6400,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7193 u75 75),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3837⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4392,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5784 u60 60),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1879,(R Z6668 u116 116),Z1879,Z1879⟩,⟨(R u121 Z2949 121),(R Z7595 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4936 u63 63) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1165 71),Z6004,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u104 Z2075 104),Z6818,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z3373,Z7831,Z3373,Z3373⟩⟩,⟨⟨(R u12 Z563 12),(R Z5308 u60 60),(R u12 Z563 12),(R u12 Z563 12)⟩,⟨Z1394,(R (R Z6220 u75 75) u108 108),Z1394,Z1394⟩,⟨Z2342,Z6956,Z2342,Z2342⟩,Z3644⟩,⟨⟨(R (R (R Z805 u76 76) u79 79) u96 96),(R (R (R Z5507 u56 56) u63 63) u127 127),(R (R (R Z805 u76 76) u79 79) u96 96),(R (R (R Z805 u76 76) u79 79) u96 96)⟩,⟨Z1706,Z6448,Z1706,Z1706⟩,⟨Z2655,(R (R Z7234 u75 75) u108 108),Z2655,Z2655⟩,Z4084⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4539,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1056,Z5828,Z1056,Z1056⟩,⟨Z1921,Z6720,Z1921,Z1921⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7634,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z5010 u60 60),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1224,Z6054,Z1224,Z1224⟩,⟨(R u121 Z2119 121),Z6850,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3446⟩,⟨⟨Z635,Z5363,Z635,Z635⟩,⟨Z1476,(R Z6280 u108 108),Z1476,Z1476⟩,⟨(R Z2423 u48 48),(R Z7039 u75 75),(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3715⟩,⟨⟨(R u65 Z854 65),(R (R Z5565 u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1755,Z6504,Z1755,Z1755⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z7289 u75 75) u108 108),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4216⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4644 u60 60),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5858 u60 60),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u104 Z1965 104),(R Z6754 u75 75),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R (R Z3119 u116 116) u128 128),Z7735,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z459,(R (R (R Z5056 u60 60) u63 63) u127 127),Z459,Z459⟩,⟨Z1282,(R Z6104 u75 75),Z1282,Z1282⟩,⟨(R Z2185 u108 108),(R Z6881 u116 116),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3521⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z5402 u48 48) u63 63) u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u126 Z1546 126),(R Z6344 u116 116),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2509 57),Z7092,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3784⟩,⟨⟨(R u84 Z902 84),(R (R Z5679 u63 63) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1789,(R Z6562 u116 116),Z1789,Z1789⟩,⟨(R u126 Z2809 126),Z7411,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4267⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4279,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z908,(R (R Z5697 u63 63) u127 127),Z908,Z908⟩,⟨Z1805,Z6576,Z1805,Z1805⟩,⟨(R u126 Z2818 126),(R Z7449 u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z259,(R (R Z4668 u48 48) u60 60),Z259,Z259⟩,⟨Z1105,(R Z5863 u56 56),Z1105,Z1105⟩,⟨(R u7 Z1992 7),(R Z6761 u75 75),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7755 u108 108),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z484,(R Z5215 u48 48),Z484,Z484⟩,⟨(R (R Z1313 u30 30) u58 58),Z6124,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2194,Z6888,Z2194,Z2194⟩,Z3531⟩,⟨⟨Z684,(R (R Z5414 u63 63) u127 127),Z684,Z684⟩,⟨Z1590,Z6358,Z1590,Z1590⟩,⟨(R u121 Z2541 121),Z7137,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4352,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z969,(R (R (R Z5752 u60 60) u63 63) u127 127),Z969,Z969⟩,⟨Z1834,Z6632,Z1834,Z1834⟩,⟨(R Z2875 u127 127),(R Z7548 u108 108),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z297,(R Z4716 u60 60),Z297,Z297⟩,⟨(R u7 Z1137 7),Z5976,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 Z2059 104),Z6794,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨Z3322,(R Z7799 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u12 Z552 12),(R Z5283 u60 60),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨Z1349,(R Z6184 u75 75),Z1349,Z1349⟩,⟨(R u12 Z2251 12),(R (R Z6913 u75 75) u108 108),(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3593⟩,⟨⟨(R u7 Z713 7),Z5483,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1663 1),Z6416,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2608 u116 116),(R Z7202 u75 75),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4419 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1023,(R Z5794 u60 60),Z1023,Z1023⟩,⟨Z1895,(R (R Z6696 u108 108) u116 116),Z1895,Z1895⟩,⟨(R u121 Z2954 121),(R Z7603 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4959 u48 48),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1174 71),Z6020,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u104 Z2081 104),Z6829,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z3385,(R Z7852 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u12 Z570 12),(R Z5320 u48 48),(R u12 Z570 12),(R u12 Z570 12)⟩,⟨(R u84 Z1422 84),(R Z6232 u75 75),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u126 Z2377 126),Z6976,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3663⟩,⟨⟨Z811,Z5534,Z811,Z811⟩,⟨Z1729,Z6462,Z1729,Z1729⟩,⟨(R Z2661 u116 116),(R Z7251 u75 75),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z4102⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4584 u60 60),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1070,(R (R (R Z5837 u60 60) u63 63) u127 127),Z1070,Z1070⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z6729 u116 116),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z3032 57),(R Z7656 u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5020 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1242 57),Z6068,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2128 121),(R Z6861 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3458⟩,⟨⟨Z650,Z5376,Z650,Z650⟩,⟨Z1487,Z6300,Z1487,Z1487⟩,⟨Z2432,Z7056,Z2432,Z2432⟩,Z3739⟩,⟨⟨Z873,(R Z5578 u56 56),Z873,Z873⟩,⟨Z1760,Z6524,Z1760,Z1760⟩,⟨Z2761,Z7323,Z2761,Z2761⟩,Z4234⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4299,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z938 u20 20),(R (R (R Z5707 u60 60) u63 63) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1815,Z6592,Z1815,Z1815⟩,⟨(R Z2848 u56 56),(R Z7470 u108 108),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z269,(R Z4683 u56 56),Z269,Z269⟩,⟨Z1118,(R (R (R Z5868 u60 60) u63 63) u127 127),Z1118,Z1118⟩,⟨(R u7 Z1997 7),Z6772,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3199 126),(R Z7774 u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z488 u76 76),Z5227,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1322,Z6136,Z1322,Z1322⟩,⟨Z2210,Z6892,Z2210,Z2210⟩,Z3546⟩,⟨⟨Z690,Z5423,Z690,Z690⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),Z6370,(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,⟨(R u121 Z2548 121),(R Z7154 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3809⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4367 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1001 84),(R (R Z5760 u63 63) u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u104 Z1851 104),(R Z6646 u116 116),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u104 Z2914 104),Z7577,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4727 u56 56) u63 63) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1145 7),Z5984,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u104 Z2067 104),Z6806,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z3327,(R Z7819 u108 108),Z3327,Z3327⟩⟩,⟨⟨(R u12 Z556 12),(R (R Z5291 u63 63) u127 127),(R u12 Z556 12),(R u12 Z556 12)⟩,⟨Z1374,(R Z6196 u75 75),Z1374,Z1374⟩,⟨(R (R Z2318 u46 46) u61 61),Z6938,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3609⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5493 u48 48) u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1694 65),Z6428,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2613,(R Z7217 u75 75),Z2613,Z2613⟩,Z4055⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4492,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1044,(R Z5805 u60 60),Z1044,Z1044⟩,⟨Z1902,Z6708,Z1902,Z1902⟩,⟨(R u121 Z2958 121),Z7615,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4975,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u32 Z1196 32),Z6028,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u57 Z2089 57),(R Z6835 u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3425⟩,⟨⟨Z615,(R Z5333 u48 48),Z615,Z615⟩,⟨(R (R Z1443 u76 76) u96 96),Z6248,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u126 Z2386 126),(R Z7018 u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3675⟩,⟨⟨(R u65 Z840 65),Z5543,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1744,(R Z6480 u108 108),Z1744,Z1744⟩,⟨Z2665,(R (R Z7261 u75 75) u108 108),Z2665,Z2665⟩,(R (R Z4120 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4598,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1075,(R (R (R Z5849 u48 48) u63 63) u127 127),Z1075,Z1075⟩,⟨(R u104 Z1951 104),Z6739,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z3047 121),Z7672,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z5036 u48 48),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1270 121),Z6080,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2160 u58 58),(R Z6867 u116 116),(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3500⟩,⟨⟨Z654,(R Z5388 u60 60),Z654,Z654⟩,⟨Z1498,Z6316,Z1498,Z1498⟩,⟨(R (R Z2451 u79 79) u127 127),Z7070,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,Z3763⟩,⟨⟨(R Z887 u20 20),(R (R (R Z5586 u60 60) u63 63) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1764,Z6536,Z1764,Z1764⟩,⟨Z2769,(R Z7368 u116 116),Z2769,Z2769⟩,(R Z4243 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4311 u63 63) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z943,(R (R Z5724 u63 63) u127 127),Z943,Z943⟩,⟨Z1820,Z6604,Z1820,Z1820⟩,⟨Z2854,Z7503,Z2854,Z2854⟩⟩,⟨⟨Z287,(R (R Z4691 u63 63) u127 127),Z287,Z287⟩,⟨Z1124,Z5954,Z1124,Z1124⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6782,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u126 Z3207 126),Z7781,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z5257 u63 63) u127 127),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1336,(R Z6154 u108 108),Z1336,Z1336⟩,⟨(R Z2236 u108 108),Z6898,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3566⟩,⟨⟨Z699,(R (R Z5430 u63 63) u127 127),Z699,Z699⟩,⟨(R u32 Z1614 32),(R Z6386 u108 108),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2560,(R Z7185 u75 75),Z2560,Z2560⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4383,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1008 84),(R Z5777 u60 60),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1873,(R Z6658 u108 108),Z1873,Z1873⟩,⟨(R u57 Z2946 57),Z7591,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4731 u60 60) u63 63) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1158 71),Z5996,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u104 Z2072 104),Z6812,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z3357,(R (R Z7828 u108 108) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u12 Z560 12),(R (R Z5302 u63 63) u127 127),(R u12 Z560 12),(R u12 Z560 12)⟩,⟨(R Z1391 u75 75),(R Z6208 u75 75),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2330,Z6943,Z2330,Z2330⟩,Z3619⟩,⟨⟨(R u32 (R u12 Z770 12) 32),(R (R Z5502 u63 63) u127 127),(R u32 (R u12 Z770 12) 32),(R u32 (R u12 Z770 12) 32)⟩,⟨(R u65 Z1701 65),(R Z6442 u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2632,(R Z7224 u75 75),Z2632,Z2632⟩,Z4064⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4518,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1051,(R (R (R Z5815 u56 56) u63 63) u127 127),Z1051,Z1051⟩,⟨Z1914,Z6716,Z1914,Z1914⟩,⟨(R u121 Z2962 121),(R (R Z7628 u108 108) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4994,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u84 Z1215 84),Z6046,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u121 Z2112 121),(R Z6844 u108 108),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3439⟩,⟨⟨Z625,Z5357,Z625,Z625⟩,⟨(R (R Z1470 u30 30) u61 61),Z6264,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2393 126),(R (R Z7032 u108 108) u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3710⟩,⟨⟨(R u65 Z849 65),(R (R Z5558 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1752,Z6492,Z1752,Z1752⟩,⟨(R (R (R Z2692 u20 20) u56 56) u60 60),(R Z7277 u75 75),(R (R (R Z2692 u20 20) u56 56) u60 60),(R (R (R Z2692 u20 20) u56 56) u60 60)⟩,Z4197⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4619 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1082,Z5853,Z1082,Z1082⟩,⟨(R u104 Z1961 104),(R Z6746 u116 116),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u121 Z3060 121),(R (R Z7728 u108 108) u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u12 Z452 12),(R Z5052 u60 60),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u121 Z1277 121),(R Z6096 u116 116),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2171,(R Z6878 u108 108),Z2171,Z2171⟩,Z3506⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5397 u48 48),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u126 Z1536 126),(R Z6336 u108 108),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u104 Z2489 104),(R Z7078 u108 108),(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3780⟩,⟨⟨Z897,(R Z5670 u60 60),Z897,Z897⟩,⟨Z1782,Z6548,Z1782,Z1782⟩,⟨(R u126 Z2803 126),Z7398,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z4255⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4328,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z948 84),(R Z5741 u60 60),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1827,Z6620,Z1827,Z1827⟩,⟨Z2864,(R Z7537 u116 116),Z2864,Z2864⟩⟩,⟨⟨Z293,(R (R Z4706 u63 63) u127 127),Z293,Z293⟩,⟨Z1128,(R Z5964 u75 75),Z1128,Z1128⟩,⟨(R u71 Z2021 71),Z6786,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3318,(R (R Z7792 u108 108) u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u12 Z548 12),(R Z5275 u60 60),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1340,Z6168,Z1340,Z1340⟩,⟨(R (R Z2240 u75 75) u108 108),(R Z6903 u75 75),(R (R Z2240 u75 75) u108 108),(R (R Z2240 u75 75) u108 108)⟩,Z3572⟩,⟨⟨Z703,(R (R Z5472 u63 63) u127 127),Z703,Z703⟩,⟨(R u64 (R u32 Z1625 32) 64),Z6404,(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7195 u75 75),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3840⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4406,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5785 u63 63) u127 127),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1883,Z6672,Z1883,Z1883⟩,⟨(R u121 Z2950 121),Z7598,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4942,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1167 71),Z6006,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u104 Z2076 104),Z6819,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3375,(R (R Z7838 u108 108) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u12 Z564 12),(R (R Z5309 u63 63) u127 127),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u32 Z1395 32),(R Z6222 u75 75),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2344,Z6961,Z2344,Z2344⟩,Z3645⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R (R (R Z5508 u60 60) u63 63) u127 127),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨Z1712,Z6450,Z1712,Z1712⟩,⟨Z2657,(R Z7241 u75 75),Z2657,Z2657⟩,Z4088⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4543 u56 56),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1058,(R (R Z5831 u63 63) u127 127),Z1058,Z1058⟩,⟨Z1922,Z6721,Z1922,Z1922⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7648 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z5011 u63 63) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1227 84),Z6056,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u121 Z2121 121),(R Z6852 u108 108),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3451⟩,⟨⟨Z644,Z5367,Z644,Z644⟩,⟨Z1478,Z6284,Z1478,Z1478⟩,⟨(R (R Z2425 u48 48) u63 63),(R Z7043 u75 75),(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,Z3718⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5571 u48 48) u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1756,Z6508,Z1756,Z1756⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z7290 u75 75) u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4218⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4646 u63 63) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5859 u63 63) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u104 Z1966 104),(R Z6755 u75 75),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R (R Z3120 u108 108) u128 128),(R Z7737 u108 108),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨Z472,Z5193,Z472,Z472⟩,⟨Z1288,Z6108,Z1288,Z1288⟩,⟨(R Z2186 u108 108),(R Z6884 u75 75),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3522⟩,⟨⟨Z679,(R (R Z5407 u63 63) u127 127),Z679,Z679⟩,⟨(R Z1547 u96 96),Z6348,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R u57 Z2512 57),Z7097,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3793⟩,⟨⟨(R u84 Z903 84),(R (R Z5686 u63 63) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1790,(R Z6564 u116 116),Z1790,Z1790⟩,⟨(R u126 Z2812 126),Z7413,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4271⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4283,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z909,(R (R Z5701 u63 63) u127 127),Z909,Z909⟩,⟨Z1808,Z6580,Z1808,Z1808⟩,⟨Z2821,(R Z7457 u108 108),Z2821,Z2821⟩⟩,⟨⟨Z265,(R (R (R Z4670 u48 48) u63 63) u127 127),Z265,Z265⟩,⟨Z1107,(R Z5864 u60 60),Z1107,Z1107⟩,⟨(R u7 Z1993 7),(R (R Z6762 u75 75) u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7763 u108 108),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z485,Z5217,Z485,Z485⟩,⟨(R (R Z1314 u30 30) u58 58),Z6126,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2196,Z6889,Z2196,Z2196⟩,Z3533⟩,⟨⟨Z685,(R (R Z5415 u56 56) u60 60),Z685,Z685⟩,⟨(R (R Z1600 u79 79) u96 96),Z6360,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u121 Z2542 121),Z7145,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4359 u56 56),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z997 84),(R Z5754 u48 48),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1838,(R Z6638 u108 108),Z1838,Z1838⟩,⟨(R Z2876 u127 127),Z7549,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z298,(R (R Z4720 u63 63) u127 127),Z298,Z298⟩,⟨(R u7 Z1139 7),Z5978,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 Z2061 104),Z6795,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z3323,(R Z7801 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u12 Z553 12),(R (R Z5284 u63 63) u127 127),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1358,(R Z6188 u75 75),Z1358,Z1358⟩,⟨(R u12 Z2257 12),Z6920,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3594⟩,⟨⟨(R u7 Z716 7),Z5484,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1672 1),Z6420,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2610 u116 116),(R Z7203 u75 75),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4420 u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1032,(R (R Z5795 u63 63) u127 127),Z1032,Z1032⟩,⟨Z1897,(R Z6700 u108 108),Z1897,Z1897⟩,⟨(R u121 Z2955 121),Z7604,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4964 u60 60),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1175 71),(R Z6022 u116 116),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u104 Z2082 104),Z6830,(R u104 Z2082 104),(R u104 Z2082 104)⟩,Z3386⟩,⟨⟨Z599,Z5322,Z599,Z599⟩,⟨Z1424,Z6236,Z1424,Z1424⟩,⟨(R u126 Z2380 126),(R Z6997 u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3670⟩,⟨⟨(R u1 Z814 1),Z5538,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1740,Z6464,Z1740,Z1740⟩,⟨(R Z2662 u116 116),(R (R Z7253 u75 75) u108 108),(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R Z4111 u56 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4587 u63 63) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1072,(R (R Z5841 u48 48) u60 60),Z1072,Z1072⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z6731 u75 75),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z3033 57),(R Z7658 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z5022 u48 48),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1248 57),Z6070,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2151,Z6863,Z2151,Z2151⟩,Z3489⟩,⟨⟨(R Z651 u79 79),(R Z5379 u56 56),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1495,Z6304,Z1495,Z1495⟩,⟨Z2438,Z7061,Z2438,Z2438⟩,Z3741⟩,⟨⟨Z882,(R (R Z5580 u63 63) u127 127),Z882,Z882⟩,⟨Z1761,(R Z6528 u116 116),Z1761,Z1761⟩,⟨Z2764,(R Z7358 u108 108),Z2764,Z2764⟩,Z4236⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4303 u56 56),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z940 u20 20),(R Z5715 u60 60),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1816,(R Z6596 u116 116),Z1816,Z1816⟩,⟨(R (R Z2849 u56 56) u63 63),(R Z7472 u116 116),(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨Z270,(R Z4684 u56 56),Z270,Z270⟩,⟨Z1119,(R (R (R Z5870 u56 56) u63 63) u127 127),Z1119,Z1119⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z6775 u108 108),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u126 Z3204 126),(R Z7778 u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z489 u76 76),Z5231,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1326,Z6138,Z1326,Z1326⟩,⟨Z2212,Z6893,Z2212,Z2212⟩,Z3547⟩,⟨⟨Z691,Z5426,Z691,Z691⟩,⟨(R (R Z1605 u79 79) u127 127),Z6376,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R u121 Z2550 121),(R Z7156 u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4368 u63 63) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1002 84),(R (R Z5767 u63 63) u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u104 Z1857 104),(R Z6648 u116 116),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u104 Z2920 104),Z7588,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4728 u56 56) u63 63) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1146 7),Z5988,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 Z2068 104),Z6808,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z3351,(R Z7821 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u12 Z557 12),(R (R Z5296 u48 48) u60 60),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R Z1388 u75 75),(R Z6198 u75 75),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6939,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3612⟩,⟨⟨(R u7 Z723 7),Z5494,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1695 65),(R Z6434 u108 108),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2619,(R Z7220 u75 75),Z2619,Z2619⟩,Z4056⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4506 u60 60),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1046,(R (R Z5806 u63 63) u127 127),Z1046,Z1046⟩,⟨Z1903,(R Z6710 u116 116),Z1903,Z1903⟩,⟨(R u121 Z2959 121),(R Z7621 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4976 u56 56),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1205 u20 20) u56 56),Z6032,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u57 Z2095 57),(R Z6837 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3427⟩,⟨⟨Z620,(R (R Z5339 u63 63) u127 127),Z620,Z620⟩,⟨Z1447,Z6252,Z1447,Z1447⟩,⟨(R u126 Z2388 126),(R Z7020 u116 116),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3677⟩,⟨⟨(R u65 Z843 65),Z5545,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1746,Z6484,Z1746,Z1746⟩,⟨Z2669,(R Z7262 u75 75),Z2669,Z2669⟩,Z4191⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4602,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1076,(R (R (R Z5850 u48 48) u56 56) u60 60),Z1076,Z1076⟩,⟨(R u104 Z1954 104),Z6740,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z3048 121),(R Z7701 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5040 u48 48) u60 60),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1271 121),(R Z6086 u108 108),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6868,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3501⟩,⟨⟨Z657,(R (R Z5389 u63 63) u127 127),Z657,Z657⟩,⟨Z1499,Z6318,Z1499,Z1499⟩,⟨(R (R Z2452 u79 79) u127 127),Z7072,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3775⟩,⟨⟨(R u84 Z891 84),(R Z5661 u60 60),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1765,Z6538,Z1765,Z1765⟩,⟨Z2770,(R Z7379 u108 108),Z2770,Z2770⟩,(R Z4246 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4312 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z944 84),(R (R Z5731 u63 63) u127 127),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1821,Z6606,Z1821,Z1821⟩,⟨Z2855,(R Z7508 u108 108),Z2855,Z2855⟩⟩,⟨⟨Z288,Z4696,Z288,Z288⟩,⟨Z1125,Z5956,Z1125,Z1125⟩,⟨(R u71 Z2016 71),Z6783,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3208 126),(R Z7783 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u12 Z503 12),(R Z5266 u60 60),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1337,Z6160,Z1337,Z1337⟩,⟨(R (R Z2237 u75 75) u108 108),(R Z6899 u116 116),(R (R Z2237 u75 75) u108 108),(R (R Z2237 u75 75) u108 108)⟩,Z3568⟩,⟨⟨Z700,(R (R Z5453 u63 63) u127 127),Z700,Z700⟩,⟨(R u64 (R u32 Z1615 32) 64),(R Z6394 u116 116),(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨Z2576,(R Z7191 u75 75),Z2576,Z2576⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4387,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1010 84),(R (R Z5778 u63 63) u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1874,(R Z6660 u108 108),Z1874,Z1874⟩,⟨(R u57 Z2947 57),(R Z7593 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4732 u60 60) u63 63) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1161 71),Z5998,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u104 Z2073 104),(R Z6814 u108 108),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z3359,(R Z7829 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u12 Z561 12),(R (R Z5306 u63 63) u127 127),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R Z1392 u75 75),(R Z6212 u75 75),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2334,Z6952,Z2334,Z2334⟩,Z3620⟩,⟨⟨(R u32 (R u12 Z775 12) 32),(R Z5504 u60 60),(R u32 (R u12 Z775 12) 32),(R u32 (R u12 Z775 12) 32)⟩,⟨(R u65 Z1703 65),(R Z6444 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2634,(R Z7227 u75 75),Z2634,Z2634⟩,Z4075⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4520,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1053,(R (R (R Z5816 u60 60) u63 63) u127 127),Z1053,Z1053⟩,⟨Z1919,Z6717,Z1919,Z1919⟩,⟨(R u121 Z2963 121),(R Z7630 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z365 71),(R Z5000 u60 60),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1220 84),Z6048,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2115 121),(R Z6846 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3443⟩,⟨⟨Z631,(R Z5361 u60 60),Z631,Z631⟩,⟨(R (R Z1472 u30 30) u61 61),Z6268,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2394 126),(R Z7037 u75 75),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3712⟩,⟨⟨(R u65 Z851 65),Z5562,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1753,Z6496,Z1753,Z1753⟩,⟨Z2719,(R (R Z7287 u75 75) u108 108),Z2719,Z2719⟩,Z4200⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4620 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1088,(R Z5854 u56 56),Z1088,Z1088⟩,⟨(R u104 Z1962 104),(R Z6749 u75 75),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R Z3069 u127 127),Z7733,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z5053 u63 63) u127 127),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u121 Z1279 121),Z6100,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2180,(R (R Z6879 u108 108) u116 116),Z2180,Z2180⟩,Z3517⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5399 u48 48),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u126 Z1544 126),Z6340,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u104 Z2495 104),Z7088,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3782⟩,⟨⟨Z899,(R (R Z5671 u63 63) u127 127),Z899,Z899⟩,⟨Z1787,(R Z6554 u108 108),Z1787,Z1787⟩,⟨(R u126 Z2806 126),Z7399,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4256⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4331,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z950 84),(R (R Z5742 u63 63) u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1828,(R Z6622 u116 116),Z1828,Z1828⟩,⟨(R Z2872 u127 127),Z7539,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z294,(R (R Z4707 u63 63) u127 127),Z294,Z294⟩,⟨Z1129,Z5968,Z1129,Z1129⟩,⟨(R u71 Z2022 71),(R Z6789 u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3319,(R Z7794 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u12 Z549 12),(R (R Z5276 u63 63) u127 127),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨Z1341,(R Z6172 u75 75),Z1341,Z1341⟩,⟨(R Z2241 u75 75),(R Z6904 u75 75),(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3574⟩,⟨⟨Z704,Z5473,Z704,Z704⟩,⟨(R u64 (R u32 Z1626 32) 64),Z6408,(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R Z7198 u75 75) u108 108),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4408,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5786 u56 56) u60 60),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1885,(R Z6690 u108 108),Z1885,Z1885⟩,⟨(R u121 Z2951 121),Z7599,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4949 u56 56),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u71 Z1169 71),Z6008,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u104 Z2077 104),Z6820,(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨Z3378,(R Z7842 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u12 Z565 12),(R (R Z5310 u56 56) u60 60),(R u12 Z565 12),(R u12 Z565 12)⟩,⟨(R u12 Z1397 12),(R Z6224 u75 75),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2345,(R Z6967 u108 108),Z2345,Z2345⟩,Z3649⟩,⟨⟨(R (R (R Z807 u76 76) u79 79) u96 96),Z5524,(R (R (R Z807 u76 76) u79 79) u96 96),(R (R (R Z807 u76 76) u79 79) u96 96)⟩,⟨Z1723,Z6452,Z1723,Z1723⟩,⟨Z2658,(R (R Z7244 u75 75) u108 108),Z2658,Z2658⟩,(R Z4095 u48 48)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4548 u60 60),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1060,(R Z5833 u60 60),Z1060,Z1060⟩,⟨Z1923,Z6722,Z1923,Z1923⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7652,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z5012,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R Z1232 u96 96),Z6058,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u121 Z2123 121),(R Z6854 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3454⟩,⟨⟨(R Z646 u79 79),(R Z5371 u60 60),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1479,(R Z6288 u116 116),Z1479,Z1479⟩,⟨(R Z2427 u63 63),(R Z7044 u75 75),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3733⟩,⟨⟨Z859,(R Z5575 u60 60),Z859,Z859⟩,⟨Z1757,Z6512,Z1757,Z1757⟩,⟨(R (R Z2744 u54 54) u61 61),Z7295,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4220⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4647 u63 63) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5860 u56 56) u60 60),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1975,(R Z6757 u75 75),Z1975,Z1975⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z7744 u108 108),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z473,Z5204,Z473,Z473⟩,⟨Z1302,Z6112,Z1302,Z1302⟩,⟨Z2187,Z6885,Z2187,Z2187⟩,Z3524⟩,⟨⟨Z680,(R Z5410 u60 60),Z680,Z680⟩,⟨Z1553,Z6352,Z1553,Z1553⟩,⟨(R u57 Z2518 57),(R Z7114 u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3795⟩,⟨⟨(R u84 Z904 84),(R (R Z5691 u48 48) u60 60),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1791,Z6568,Z1791,Z1791⟩,⟨(R u126 Z2813 126),Z7423,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4275⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4291,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z910,(R (R Z5705 u56 56) u60 60),Z910,Z910⟩,⟨Z1813,(R Z6586 u108 108),Z1813,Z1813⟩,⟨Z2825,Z7461,Z2825,Z2825⟩⟩,⟨⟨Z267,(R (R (R Z4671 u48 48) u63 63) u127 127),Z267,Z267⟩,⟨Z1108,(R (R Z5866 u56 56) u60 60),Z1108,Z1108⟩,⟨(R u7 Z1995 7),Z6766,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3197 126),(R (R Z7764 u108 108) u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z486,Z5218,Z486,Z486⟩,⟨Z1319,Z6128,Z1319,Z1319⟩,⟨Z2198,Z6890,Z2198,Z2198⟩,Z3534⟩,⟨⟨Z686,(R (R (R Z5416 u56 56) u63 63) u127 127),Z686,Z686⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),Z6364,(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨(R u121 Z2544 121),(R Z7148 u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4360 u56 56),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z998 84),Z5755,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u104 Z1845 104),(R Z6640 u108 108),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2877 u127 127),Z7569,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4724 u56 56) u60 60),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1141 7),Z5980,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 Z2062 104),Z6799,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z3325,(R Z7812 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u12 Z554 12),Z5286,(R u12 Z554 12),(R u12 Z554 12)⟩,⟨Z1364,(R Z6190 u75 75),Z1364,Z1364⟩,⟨Z2295,Z6926,Z2295,Z2295⟩,Z3595⟩,⟨⟨(R u7 Z719 7),(R Z5486 u60 60),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1689 65),Z6422,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2611,(R Z7204 u75 75),Z2611,Z2611⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4484,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1038,(R (R Z5800 u48 48) u60 60),Z1038,Z1038⟩,⟨Z1899,(R Z6702 u116 116),Z1899,Z1899⟩,⟨(R u121 Z2956 121),Z7612,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4968,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1177,(R Z6024 u116 116),Z1177,Z1177⟩,⟨Z2083,Z6832,Z2083,Z2083⟩,Z3388⟩,⟨⟨Z606,(R Z5325 u60 60),Z606,Z606⟩,⟨(R u84 Z1429 84),Z6240,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u126 Z2382 126),(R Z7007 u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3671⟩,⟨⟨(R u1 Z817 1),(R Z5540 u60 60),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1741,Z6468,Z1741,Z1741⟩,⟨(R Z2663 u116 116),(R Z7258 u75 75),(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R Z4116 u60 60)⟩⟩,⟨⟨⟨Z141,Z4590,Z141,Z141⟩,⟨Z1073,(R (R (R Z5842 u48 48) u63 63) u127 127),Z1073,Z1073⟩,⟨(R (R Z1949 u46 46) u54 54),Z6733,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z3034 57),Z7661,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5028 u63 63) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1265 121),Z6074,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6865 u108 108),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3491⟩,⟨⟨Z652,(R Z5380 u60 60),Z652,Z652⟩,⟨Z1496,Z6308,Z1496,Z1496⟩,⟨(R Z2449 u79 79),(R Z7064 u108 108),(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3754⟩,⟨⟨Z884,(R (R Z5583 u63 63) u127 127),Z884,Z884⟩,⟨Z1762,Z6532,Z1762,Z1762⟩,⟨Z2766,Z7363,Z2766,Z2766⟩,Z4239⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4306 u60 60),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z941 u20 20),(R (R Z5716 u63 63) u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1817,Z6600,Z1817,Z1817⟩,⟨(R (R Z2850 u56 56) u63 63),(R Z7483 u108 108),(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨Z271,(R Z4686 u60 60),Z271,Z271⟩,⟨Z1121,(R (R (R Z5871 u60 60) u63 63) u127 127),Z1121,Z1121⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z6777 u116 116),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u126 Z3205 126),Z7779,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z5234 u63 63) u127 127),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1328,Z6144,Z1328,Z1328⟩,⟨Z2213,Z6894,Z2213,Z2213⟩,Z3563⟩,⟨⟨Z692,Z5427,Z692,Z692⟩,⟨(R u32 Z1611 32),Z6378,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u121 Z2551 121),(R (R Z7168 u108 108) u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4375,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1004 84),(R (R Z5772 u48 48) u60 60),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1868 u108 108) u116 116),Z6650,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R (R Z2926 u116 116) u128 128),Z7589,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4729 u60 60) u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1148 7),Z5990,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u104 Z2070 104),Z6809,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z3352,Z7822,Z3352,Z3352⟩⟩,⟨⟨(R u12 Z558 12),(R (R (R Z5297 u48 48) u63 63) u127 127),(R u12 Z558 12),(R u12 Z558 12)⟩,⟨Z1389,(R Z6200 u75 75),Z1389,Z1389⟩,⟨Z2325,Z6940,Z2325,Z2325⟩,Z3613⟩,⟨⟨(R u7 Z725 7),(R (R Z5498 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1698 65),(R Z6436 u108 108),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2620,(R Z7221 u75 75),Z2620,Z2620⟩,Z4059⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4508 u60 60),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1048,(R (R Z5810 u63 63) u127 127),Z1048,Z1048⟩,⟨Z1905,(R Z6712 u116 116),Z1905,Z1905⟩,⟨(R u121 Z2960 121),Z7622,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4992,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1209 84),Z6040,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u57 Z2097 57),Z6839,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3428⟩,⟨⟨Z621,Z5352,Z621,Z621⟩,⟨Z1461,Z6256,Z1461,Z1461⟩,⟨(R u126 Z2390 126),(R Z7025 u116 116),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3679⟩,⟨⟨(R u65 Z845 65),Z5547,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1749,(R Z6486 u116 116),Z1749,Z1749⟩,⟨(R (R Z2689 u20 20) u56 56),(R (R Z7274 u75 75) u108 108),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,Z4195⟩⟩,⟨⟨⟨Z194,(R Z4612 u56 56),Z194,Z194⟩,⟨Z1077,(R (R (R (R Z5851 u48 48) u56 56) u63 63) u127 127),Z1077,Z1077⟩,⟨Z1957,Z6741,Z1957,Z1957⟩,⟨(R u121 Z3058 121),(R Z7714 u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z436 u75 75),(R (R (R Z5041 u48 48) u63 63) u127 127),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R u121 Z1274 121),Z6092,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6870 u108 108),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3503⟩,⟨⟨Z663,(R Z5395 u60 60),Z663,Z663⟩,⟨(R u126 Z1533 126),Z6324,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R Z2453 u79 79) u127 127),Z7073,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,Z3776⟩,⟨⟨(R u84 Z892 84),(R (R Z5662 u63 63) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1770,Z6542,Z1770,Z1770⟩,⟨Z2771,(R Z7381 u116 116),Z2771,Z2771⟩,(R Z4248 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4313,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z945 84),(R (R Z5736 u48 48) u60 60),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1822,Z6608,Z1822,Z1822⟩,⟨Z2857,(R Z7527 u108 108),Z2857,Z2857⟩⟩,⟨⟨Z290,(R Z4700 u56 56),Z290,Z290⟩,⟨Z1126,Z5958,Z1126,Z1126⟩,⟨(R u71 Z2018 71),Z6784,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3209 126),(R Z7785 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z519,(R (R Z5267 u63 63) u127 127),Z519,Z519⟩,⟨Z1338,(R Z6162 u116 116),Z1338,Z1338⟩,⟨(R (R Z2238 u75 75) u108 108),Z6900,(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,Z3569⟩,⟨⟨Z701,(R Z5457 u48 48),Z701,Z701⟩,⟨(R u64 (R u32 Z1616 32) 64),(R Z6396 u116 116),(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7192 u75 75),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4390,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1013 84),(R (R Z5782 u63 63) u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1876,Z6664,Z1876,Z1876⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7594,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z328 71),Z4923,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1163 71),Z6002,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u104 Z2074 104),Z6817,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3372,(R Z7830 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u12 Z562 12),(R Z5307 u56 56),(R u12 Z562 12),(R u12 Z562 12)⟩,⟨(R Z1393 u75 75),(R (R Z6218 u75 75) u108 108),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2336,(R Z6955 u108 108),Z2336,Z2336⟩,Z3642⟩,⟨⟨Z799,(R (R Z5505 u63 63) u127 127),Z799,Z799⟩,⟨(R u65 Z1704 65),Z6446,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2652,(R Z7229 u75 75),Z2652,Z2652⟩,Z4076⟩⟩,⟨⟨⟨Z88,Z4531,Z88,Z88⟩,⟨Z1054,(R (R (R Z5822 u48 48) u63 63) u127 127),Z1054,Z1054⟩,⟨Z1920,Z6719,Z1920,Z1920⟩,⟨(R u121 Z2964 121),Z7631,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z5001 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1221 84),Z6052,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u121 Z2117 121),Z6849,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3445⟩,⟨⟨Z632,(R (R Z5362 u63 63) u127 127),Z632,Z632⟩,⟨Z1475,Z6272,Z1475,Z1475⟩,⟨Z2401,(R Z7038 u75 75),Z2401,Z2401⟩,Z3713⟩,⟨⟨(R u65 Z853 65),(R Z5564 u60 60),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1754,Z6500,Z1754,Z1754⟩,⟨Z2735,(R (R (R Z7288 u75 75) u108 108) u116 116),Z2735,Z2735⟩,Z4211⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4636,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5856 u63 63) u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u104 Z1963 104),(R Z6753 u75 75),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),Z7734,(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z456 12),(R (R (R Z5055 u56 56) u63 63) u127 127),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u121 Z1280 121),(R Z6102 u75 75),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2183 u108 108),(R Z6880 u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3519⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5401 u48 48) u60 60),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 Z1545 126),(R Z6342 u116 116),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2503 u108 108) u128 128),(R Z7091 u108 108),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,Z3783⟩,⟨⟨(R u84 Z901 84),(R Z5673 u48 48),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1788,Z6560,Z1788,Z1788⟩,⟨(R u126 Z2807 126),Z7400,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4259⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4343 u48 48),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z952 84),(R Z5748 u60 60),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1832,(R Z6624 u116 116),Z1832,Z1832⟩,⟨(R Z2873 u127 127),Z7543,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z295,(R (R Z4708 u63 63) u127 127),Z295,Z295⟩,⟨(R u7 Z1132 7),Z5972,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2023 71),(R Z6791 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3320,Z7795,Z3320,Z3320⟩⟩,⟨⟨(R u12 Z550 12),(R Z5278 u48 48),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1346,(R Z6176 u75 75),Z1346,Z1346⟩,⟨Z2244,(R Z6905 u75 75),Z2244,Z2244⟩,Z3575⟩,⟨⟨(R u7 Z707 7),Z5475,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u32 (R Z1627 u30 30) 32),Z6410,(R u32 (R Z1627 u30 30) 32),(R u32 (R Z1627 u30 30) 32)⟩,⟨Z2596,(R Z7199 u75 75),Z2596,Z2596⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4416 u60 60),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R (R Z5787 u56 56) u63 63) u127 127),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1888,(R Z6692 u108 108),Z1888,Z1888⟩,⟨(R u121 Z2952 121),(R Z7601 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z334,(R Z4950 u60 60),Z334,Z334⟩,⟨(R u71 Z1171 71),(R Z6014 u108 108),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u104 Z2078 104),Z6822,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z3382,(R (R Z7849 u108 108) u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u12 Z566 12),(R (R (R Z5311 u56 56) u63 63) u127 127),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R u32 (R u12 Z1400 12) 32),(R (R Z6226 u75 75) u116 116),(R u32 (R u12 Z1400 12) 32),(R u32 (R u12 Z1400 12) 32)⟩,⟨Z2346,Z6973,Z2346,Z2346⟩,Z3651⟩,⟨⟨(R (R Z808 u79 79) u96 96),(R Z5529 u56 56),(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨Z1724,Z6456,Z1724,Z1724⟩,⟨Z2659,(R Z7245 u75 75),Z2659,Z2659⟩,Z4099⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4554,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1064,(R (R Z5834 u63 63) u127 127),Z1064,Z1064⟩,⟨Z1924,Z6724,Z1924,Z1924⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7653,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z5018 u56 56),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1235,Z6060,Z1235,Z1235⟩,⟨(R u121 Z2125 121),Z6856,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3455⟩,⟨⟨(R Z647 u79 79),(R (R Z5372 u63 63) u127 127),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1481,Z6292,Z1481,Z1481⟩,⟨Z2428,(R (R Z7049 u75 75) u108 108),Z2428,Z2428⟩,Z3737⟩,⟨⟨Z864,(R (R Z5576 u63 63) u127 127),Z864,Z864⟩,⟨Z1758,(R Z6518 u108 108),Z1758,Z1758⟩,⟨Z2746,Z7313,Z2746,Z2746⟩,Z4224⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4648 u63 63) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1103,(R (R (R Z5861 u56 56) u63 63) u127 127),Z1103,Z1103⟩,⟨Z1977,(R Z6758 u75 75),Z1977,Z1977⟩,⟨(R (R (R Z3123 u108 108) u116 116) u128 128),(R Z7750 u108 108),(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R (R Z3123 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z476,(R Z5206 u60 60),Z476,Z476⟩,⟨(R (R Z1310 u30 30) u58 58),Z6114,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R Z2188 u108 108),Z6886,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3527⟩,⟨⟨Z681,(R (R Z5411 u63 63) u127 127),Z681,Z681⟩,⟨(R u32 Z1554 32),Z6354,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u121 Z2535 121),Z7128,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3799⟩,⟨⟨(R u84 Z905 84),(R (R (R Z5692 u48 48) u63 63) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1796,Z6570,Z1796,Z1796⟩,⟨(R u126 Z2815 126),(R Z7440 u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4276⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28851 ok28851)
