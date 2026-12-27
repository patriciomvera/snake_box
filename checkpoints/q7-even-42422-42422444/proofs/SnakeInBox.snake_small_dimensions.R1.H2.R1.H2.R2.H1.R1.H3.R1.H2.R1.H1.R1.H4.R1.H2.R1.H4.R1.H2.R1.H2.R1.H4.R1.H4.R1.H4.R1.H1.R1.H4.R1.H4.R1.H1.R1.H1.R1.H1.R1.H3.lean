import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s43783 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195163) (lf 7674674284960909033504) (lf 57349)) (node (lf 2617548835) (lf 1117004865827602456) (lf 2617548835) (lf 2617548835)) (node (lf 1564735) (lf 1116994970222854202) (lf 1564735) (lf 1564735)) (node (lf 122610245066955) (lf 1130517866417356832) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 81000834017453136398098442) (lf 3195205) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 101166882259080) (lf 9150503880653881835548) (lf 101166882259080) (lf 101166882259080)) (node (lf 125908377215173) (lf 119853210615872) (lf 125908377215173) (lf 125908377215173)) (node (lf 125909316706469) (lf 7453115184498247565320) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 14161240211) (lf 3342703) (lf 14161240211) (lf 14161240211)) (node (lf 16040452263) (lf 9150566939844758159404) (lf 16040452263) (lf 16040452263)) (node (lf 1053962173398221003) (lf 9150566961834990714964) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1949904) (lf 5903651734897633214476) (lf 1949904) (lf 1949904))) (node (node (lf 981886983818403986) (lf 819740897712504856) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 101717107957911) (lf 7822257256844736544822) (lf 101717107957911) (lf 101717107957911)) (node (lf 14698586323) (lf 1130525561388253192) (lf 14698586323) (lf 14698586323)) (node (lf 137455329837244) (lf 792714905257377812) (lf 137455329837244) (lf 137455329837244)))) (node (node (node (lf 1597587) (lf 3178789) (lf 7231952430489609371686) (lf 1597587)) (node (lf 55528894275589) (lf 126450683084824) (lf 55528894275589) (lf 55528894275589)) (node (lf 140200551866551) (lf 9150548933142830039098) (lf 140200551866551) (lf 140200551866551)) (node (lf 1826911) (lf 1130504672680280102) (lf 1826911) (lf 1826911))) (node (node (lf 385041) (lf 3342673) (lf 385041) (lf 385041)) (node (lf 129204361715875) (lf 9371972895929856196636) (lf 129204361715875) (lf 129204361715875)) (node (lf 15503843529) (lf 1117019159478976576) (lf 15503843529) (lf 15503843529)) (node (lf 1108016365720846502) (lf 7674539163777948139528) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 117110136348821) (lf 3219847) (lf 117110136348821) (lf 117110136348821)) (node (lf 1466419) (lf 9371765743541136310324) (lf 1466419) (lf 1466419)) (node (lf 121509793849485) (lf 1053959967663194198) (lf 121509793849485) (lf 121509793849485)) (node (lf 2007219) (lf 6272631652368769122316) (lf 2007219) (lf 2007219))) (node (node (lf 103914386186389) (lf 981879282806915096) (lf 103914386186389) (lf 103914386186389)) (node (lf 9076653869361651826838) (lf 1035927976698970166) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14295916741) (lf 1130525561656688652) (lf 14295916741) (lf 14295916741)) (node (lf 1040481) (lf 7453205264187376533526) (lf 1040481) (lf 1040481)))) (node (node (node (lf 11074084997) (lf 3178801) (lf 7674701319752812838968) (lf 11074084997)) (node (lf 125906229436549) (lf 7379508363183486566428) (lf 125906229436549) (lf 125906229436549)) (node (lf 1597507) (lf 918844280247222336) (lf 1597507) (lf 1597507)) (node (lf 140202699579599) (lf 1130504673351368752) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 3288473613) (lf 3539291) (lf 3288473613) (lf 3288473613)) (node (lf 97318390292645) (lf 9150404810258172526636) (lf 97318390292645) (lf 97318390292645)) (node (lf 12101532530700077006856) (lf 1026930672914923592) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1126030764498763978) (lf 8191210127429340741640) (lf 1126030764498763978) (lf 1126030764498763978))) (node (node (lf 84023517546408279781031942) (lf 1144013269854748683) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1482805) (lf 1144013269854847028) (lf 1482805) (lf 1482805)) (node (lf 14027448523) (lf 9150621008329054142554) (lf 14027448523) (lf 14027448523)) (node (lf 2023543) (lf 7453340366678639755276) (lf 2023543) (lf 2023543))) (node (node (lf 8117414157133615890572) (lf 900819985864507416) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 136901614297269) (lf 9371900852629469298742) (lf 136901614297269) (lf 136901614297269)) (node (lf 14967038103) (lf 1130488178931875862) (lf 14967038103) (lf 14967038103)) (node (lf 3383707) (lf 8781505945485701529622) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9740205143286557491204) (lf 3227961) (lf 909834883848290372) (lf 9740205143286557491204)) (node (lf 1035927981531652258) (lf 9150422815860589019164) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 55530505183301) (lf 1144026463994478656) (lf 55530505183301) (lf 55530505183301)) (node (lf 15772459235) (lf 138001460822078) (lf 15772459235) (lf 15772459235))) (node (node (lf 14027071633) (lf 3539301) (lf 14027071633) (lf 14027071633)) (node (lf 4228259887) (lf 1035922479140831276) (lf 4228259887) (lf 4228259887)) (node (lf 58829979607107) (lf 9371927886321861476428) (lf 58829979607107) (lf 58829979607107)) (node (lf 17114718443) (lf 6272559594774731063308) (lf 17114718443) (lf 17114718443))) (node (node (lf 10330428900450345598996) (lf 128649974513671) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 103915996881045) (lf 8486484157588052852788) (lf 103915996881045) (lf 103915996881045)) (node (lf 12396644407632502292496) (lf 9371999958209550696550) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16577781975) (lf 6493974571253223391252) (lf 16577781975) (lf 16577781975))) (node (node (lf 35736342732825) (lf 117653516058648) (lf 35736342732825) (lf 35736342732825)) (node (lf 105015911276715) (lf 9150611981338590085174) (lf 105015911276715) (lf 105015911276715)) (node (lf 14363033800) (lf 1130500273828397082) (lf 14363033800) (lf 14363033800)) (node (lf 3260687) (lf 6789167515727921758234) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 548869) (lf 3326235) (lf 855771897110446112) (lf 548869)) (node (lf 11476967587) (lf 1035944469373550616) (lf 11476967587) (lf 11476967587)) (node (lf 69823350956087) (lf 8043681238323460374586) (lf 69823350956087) (lf 69823350956087)) (node (lf 9224371956933029675210) (lf 1130494776941264932) (lf 9224371956933029675210) (lf 9224371956933029675210))) (node (node (lf 112710479126669) (lf 3195211) (lf 112710479126669) (lf 112710479126669)) (node (lf 58827831877675) (lf 8486457122796149047324) (lf 58827831877675) (lf 58827831877675)) (node (lf 117111747289221) (lf 1117012562409111616) (lf 117111747289221) (lf 117111747289221)) (node (lf 134155788124324) (lf 6789068426640514777096) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 29139004497941) (lf 3424627) (lf 29139004497941) (lf 29139004497941)) (node (lf 11215908654132681342992) (lf 1116987273641721900) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 44535388921925) (lf 1117009263874277460) (lf 44535388921925) (lf 44535388921925)) (node (lf 1704112) (lf 7010456379322219577356) (lf 1704112) (lf 1704112))) (node (node (lf 18143888236557) (lf 954848888546885656) (lf 18143888236557) (lf 18143888236557)) (node (lf 101717107859607) (lf 8412553067204515938358) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430134467) (lf 1130484879725854732) (lf 14430134467) (lf 14430134467)) (node (lf 8523604031) (lf 7674701299961603538964) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 872488965) (lf 3227943) (lf 828753597881057318) (lf 872488965)) (node (lf 12148056227) (lf 1117018059967332376) (lf 12148056227) (lf 12148056227)) (node (lf 139650796044470) (lf 9371927876426256826426) (lf 139650796044470) (lf 139650796044470)) (node (lf 69825498701855) (lf 1130525563401519142) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 647179) (lf 3473749) (lf 647179) (lf 647179)) (node (lf 1053937981860438178) (lf 9371999917527620468764) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 15503909071) (lf 1144050653250650176) (lf 15503909071) (lf 15503909071)) (node (lf 66527500738633) (lf 7674566185375712411656) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 954862087519248530) (lf 4295163911) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 3959840803) (lf 8633913994989921583156) (lf 3959840803) (lf 3959840803)) (node (lf 990906280989769924) (lf 9371972927815693402198) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2023603) (lf 7453232280287582666764) (lf 2023603) (lf 2023603))) (node (node (lf 88521223348365) (lf 819754091852234776) (lf 88521223348365) (lf 88521223348365)) (node (lf 31339772813337) (lf 7822320307239519846454) (lf 31339772813337) (lf 31339772813337)) (node (lf 14832803989) (lf 1130488178797658132) (lf 14832803989) (lf 14832803989)) (node (lf 794689) (lf 6789140491931134230550) (lf 794689) (lf 794689)))) (node (node (node (lf 13221601413) (lf 3309873) (lf 7674728341350577111096) (lf 13221601413)) (node (lf 10846928735012479320070) (lf 9150395794262824747036) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13624713411) (lf 109957605818432) (lf 13624713411) (lf 13624713411)) (node (lf 139652943757518) (lf 1130525564072607792) (lf 139652943757518) (lf 139652943757518))) (node (node (lf 5435957257) (lf 3318163) (lf 5435957257) (lf 5435957257)) (node (lf 95119232770189) (lf 7527109346167288709164) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712329) (lf 1144024264971386952) (lf 1712329) (lf 1712329)) (node (lf 1957999) (lf 7674728314962298044424) (lf 1957999) (lf 1957999))) (node (node (lf 117659959222418) (lf 1144014369366392843) (lf 117659959222418) (lf 117659959222418)) (node (lf 11363446580124630417428) (lf 8486403092794760036404) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1695947) (lf 1053967664244621408) (lf 1695947) (lf 1695947)) (node (lf 8523800663) (lf 8191264172823892541452) (lf 8523800663) (lf 8523800663))) (node (node (lf 6375612447) (lf 1053942375476805656) (lf 6375612447) (lf 6375612447)) (node (lf 1531963) (lf 9150548930943806783542) (lf 1531963) (lf 1531963)) (node (lf 14967038163) (lf 1130496975025029142) (lf 14967038163) (lf 14967038163)) (node (lf 3260681) (lf 7674755344256643710998) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13490069641) (lf 3440955) (lf 999913473465630800) (lf 13490069641)) (node (lf 12416589991) (lf 963856087936139292) (lf 12416589991) (lf 12416589991)) (node (lf 97926681079912863791333380) (lf 1026937269984591936) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504007363) (lf 1130534361507938372) (lf 15504007363) (lf 15504007363))) (node (node (lf 1543675923) (lf 3309929) (lf 1543675923) (lf 1543675923)) (node (lf 7449468971) (lf 7822320301741961707564) (lf 7449468971) (lf 7449468971)) (node (lf 99740291233317385788735498) (lf 1117004865827766348) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911055) (lf 7231790286609372577804) (lf 16040911055) (lf 16040911055))) (node (node (lf 50031738740763) (lf 139646432968715) (lf 50031738740763) (lf 50031738740763)) (node (lf 9002857884217955877012) (lf 1053941275965521972) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14027448521) (lf 1130485978969063432) (lf 14027448521) (lf 14027448521)) (node (lf 8121032761) (lf 7453205263087864905748) (lf 8121032761) (lf 8121032761))) (node (node (lf 53330676293661) (lf 126450682822680) (lf 53330676293661) (lf 53330676293661)) (node (lf 9224227824150620029098) (lf 9150639002936354357302) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16644735176) (lf 1130514567479771162) (lf 16644735176) (lf 16644735176)) (node (lf 3195157) (lf 8191183115727181119514) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 286739) (lf 3490077) (lf 8191291205416773091360) (lf 286739)) (node (lf 12013854883) (lf 981902372551442456) (lf 12013854883) (lf 12013854883)) (node (lf 69823216705591) (lf 8633995063081749282874) (lf 69823216705591) (lf 69823216705591)) (node (lf 9224371956382669815962) (lf 1130507971080994852) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 112711552966797) (lf 3440973) (lf 112711552966797) (lf 112711552966797)) (node (lf 90068884478223274941366282) (lf 981870487116922908) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7822338331541218279556) (lf 128649974775872) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 108203214782563847118798886) (lf 5903633718300100444168) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 46732801187861) (lf 3252619) (lf 46732801187861) (lf 46732801187861)) (node (lf 1369129474381414416) (lf 9150638997438796218412) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1495239061920104516) (lf 9150639019429028773972) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 811091) (lf 8781343810401557757964) (lf 811091) (lf 811091))) (node (node (lf 1279039888305635348) (lf 1035913683047514136) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 105015642742935) (lf 9371783759039157452854) (lf 105015642742935) (lf 105015642742935)) (node (lf 8043744303020015894674) (lf 1130493675819008012) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140204310257855) (lf 7674755343157132083220) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1409392645) (lf 3162411) (lf 792726999885283370) (lf 1409392645)) (node (lf 12148121765) (lf 1117021358502264856) (lf 12148121765) (lf 12148121765)) (node (lf 35738356228145) (lf 1116994970223116346) (lf 35738356228145) (lf 35738356228145)) (node (lf 69825364418639) (lf 1130504672948715562) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 81605370723245044590002182) (lf 3408215) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1417261) (lf 810742497369554988) (lf 1417261) (lf 1417261)) (node (lf 126458200178888) (lf 954873078608461896) (lf 126458200178888) (lf 126458200178888)) (node (lf 1630363545429098570) (lf 6789140484234552836104) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1237015) (lf 6442647559) (lf 1237015) (lf 1237015)) (node (lf 12148170915) (lf 918833285130879028) (lf 12148170915) (lf 12148170915)) (node (lf 990906280989720716) (lf 1026940568519573594) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1859795) (lf 765688909446594572) (lf 1859795) (lf 1859795))) (node (node (lf 121506840682637) (lf 918833285130780696) (lf 121506840682637) (lf 121506840682637)) (node (lf 66524279136281) (lf 9371846809433940754486) (lf 66524279136281) (lf 66524279136281)) (node (lf 1540295950055694418) (lf 1130496974890811412) (lf 1540295950055694418) (lf 1540295950055694418)) (node (lf 3252619) (lf 747680008495218710) (lf 3252619) (lf 3252619)))) (node (node (node (lf 7231862348606289805445) (lf 3473717) (lf 882809987549134910) (lf 7231862348606289805445)) (node (lf 88859811120685952352403462) (lf 819740900531290140) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1728707) (lf 1117002666804314176) (lf 1728707) (lf 1728707)) (node (lf 6510338081) (lf 1130514569493037112) (lf 6510338081) (lf 6510338081))) (node (node (lf 9731940489) (lf 3440993) (lf 9731940489) (lf 9731940489)) (node (lf 846773498580123812) (lf 9150422824656682041388) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 114912455598217) (lf 9150539935839179931724) (lf 114912455598217) (lf 114912455598217)) (node (lf 69826438324303) (lf 909801898499457032) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 31337759301653) (lf 1144016568389681163) (lf 31337759301653) (lf 31337759301653)) (node (lf 101716973740197) (lf 9371864822732938641460) (lf 101716973740197) (lf 101716973740197)) (node (lf 1958095) (lf 1144040757645852768) (lf 1958095) (lf 1958095)) (node (lf 7986667575) (lf 6789077440436839301140) (lf 7986667575) (lf 7986667575))) (node (node (lf 4228112407) (lf 900822184887795736) (lf 4228112407) (lf 4228112407)) (node (lf 1414164371814629402) (lf 8634058111277509328950) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14967038103) (lf 1130514567211335702) (lf 14967038103) (lf 14967038103)) (node (lf 3195149) (lf 6272613645666841002010) (lf 3195149) (lf 3195149)))) (node (node (node (lf 352267) (lf 3162431) (lf 352267) (lf 352267)) (node (lf 11879620745) (lf 1035913683047809052) (lf 11879620745) (lf 11879620745)) (node (lf 117111478853827) (lf 1144030862041055296) (lf 117111478853827) (lf 117111478853827)) (node (lf 8634112179769926238370) (lf 1130534361910591562) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 10134659219) (lf 3441003) (lf 10134659219) (lf 10134659219)) (node (lf 11879702699) (lf 954857685445673004) (lf 11879702699) (lf 11879702699)) (node (lf 120410282221763) (lf 9371981929517390020684) (lf 120410282221763) (lf 120410282221763)) (node (lf 140203773485287) (lf 666609717644263436) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 85232590957989897410068490) (lf 119853210615819) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638441930775) (lf 8634112153373526245428) (lf 34638441930775) (lf 34638441930775)) (node (lf 14027399313) (lf 1130494775062216712) (lf 14027399313) (lf 14027399313)) (node (lf 2089211) (lf 6493992585651732906004) (lf 2089211) (lf 2089211))) (node (node (lf 87046201075363972919820304) (lf 918844280247222296) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 9224227823600260169882) (lf 918836583665762362) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1558297154224275530) (lf 1130534358689366042) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227927) (lf 6789149504627947126816) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1204357) (lf 3244321) (lf 7453313358275015016484) (lf 1204357)) (node (lf 8338730055520019054755) (lf 119853210615832) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 96114251527134608856825886) (lf 9150539925943575281722) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 14832804045) (lf 1130534359360454692) (lf 14832804045) (lf 14832804045))) (node (node (lf 918828892453732493) (lf 3211601) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 129204361732267) (lf 1053928081825988636) (lf 129204361732267) (lf 129204361732267)) (node (lf 8412670172896167501956) (lf 1053967664244621376) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 16577847527) (lf 8191029983444245594120) (lf 16577847527) (lf 16577847527))) (node (node (lf 117108525670547) (lf 3473785) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879686289) (lf 7379517383576880857140) (lf 11879686289) (lf 11879686289)) (node (lf 121510062301387) (lf 8486484176279750525014) (lf 121510062301387) (lf 121510062301387)) (node (lf 2023669) (lf 7010483400919983849484) (lf 2023669) (lf 2023669))) (node (node (lf 88521223397517) (lf 810742494416699416) (lf 88521223397517) (lf 88521223397517)) (node (lf 7010591510958326464662) (lf 963870381587300406) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 186922681647124) (lf 1130504670935449612) (lf 186922681647124) (lf 186922681647124)) (node (lf 1148555360443547838) (lf 6272586621870053474326) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 4630683653) (lf 3309867) (lf 7453367404769078444074) (lf 4630683653)) (node (lf 15369412773) (lf 774704902110019612) (lf 15369412773) (lf 15369412773)) (node (lf 4362592289) (lf 9150620990736868098106) (lf 4362592289) (lf 4362592289)) (node (lf 105785658223678075989245982) (lf 1130517867088445482) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 13825851536) (lf 3391835) (lf 13825851536) (lf 13825851536)) (node (lf 26941055082509) (lf 819749694476828716) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535120437257) (lf 963880277863219272) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407411962059) (lf 8191183105831576469512) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 84022336846697872777953286) (lf 85768349646859) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12282388627) (lf 98962489475124) (lf 12282388627) (lf 12282388627)) (node (lf 7449747535) (lf 1144034160576036954) (lf 7449747535) (lf 7449747535)) (node (lf 2040053) (lf 7231952416195958210572) (lf 2040053) (lf 2040053))) (node (node (lf 8117288054694580748428) (lf 1116991671687872536) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 66524816023577) (lf 9150503894947532996662) (lf 66524816023577) (lf 66524816023577)) (node (lf 14967038163) (lf 1130514567077117972) (lf 14967038163) (lf 14967038163)) (node (lf 3416479) (lf 828744801788035094) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1122313) (lf 3408183) (lf 936853183077679166) (lf 1122313)) (node (lf 15503581351) (lf 7379535384781250838556) (lf 15503581351) (lf 15503581351)) (node (lf 1613893) (lf 981896874993221696) (lf 1613893) (lf 1613893)) (node (lf 7181475939) (lf 1130511271360757822) (lf 7181475939) (lf 7181475939))) (node (node (lf 10805715081) (lf 3391845) (lf 10805715081) (lf 10805715081)) (node (lf 846773498580074636) (lf 954857684640202796) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 50032947060803) (lf 9371909871923351961676) (lf 50032947060803) (lf 50032947060803)) (node (lf 13503584176538449985582) (lf 5682263784414951669772) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 18143619751945) (lf 119852807749643) (lf 18143619751945) (lf 18143619751945)) (node (lf 99517816152213) (lf 9150539922645040398388) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750395977) (lf 9150621013826612281444) (lf 53331750395977) (lf 53331750395977)) (node (lf 16712130743) (lf 6789095454835348815892) (lf 16712130743) (lf 16712130743))) (node (node (lf 18144022470681) (lf 1144016568389681176) (lf 18144022470681) (lf 18144022470681)) (node (lf 105016045559963) (lf 1035927976699232310) (lf 105016045559963) (lf 105016045559963)) (node (lf 16711868629) (lf 1130491477735243802) (lf 16711868629) (lf 16711868629)) (node (lf 3326221) (lf 6789140494130157486106) (lf 3326221) (lf 3326221)))) (node (node (node (lf 42334217805837) (lf 3309887) (lf 42334217805837) (lf 42334217805837)) (node (lf 101166882275492) (lf 7822320292945868685340) (lf 101166882275492) (lf 101166882275492)) (node (lf 125908377182403) (lf 1035945568885194816) (lf 125908377182403) (lf 125908377182403)) (node (lf 1603338648727339044) (lf 1130534363252768862) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 10403111059) (lf 3162479) (lf 10403111059) (lf 10403111059)) (node (lf 11745452199) (lf 9371909854331165917228) (lf 11745452199) (lf 11745452199)) (node (lf 129207314800843) (lf 8043744303011894837332) (lf 129207314800843) (lf 129207314800843)) (node (lf 140203773485231) (lf 7231799293808627335180) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 120409073868947) (lf 136347495694347) (lf 120409073868947) (lf 120409073868947)) (node (lf 93696104730989123407855654) (lf 9372062981116543303732) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6107603027) (lf 1130507969201946632) (lf 6107603027) (lf 6107603027)) (node (lf 2056413) (lf 6494019607249497178132) (lf 2056413) (lf 2056413))) (node (node (lf 1319068) (lf 1144024264971190296) (lf 1319068) (lf 1319068)) (node (lf 12685058221) (lf 102261024358458) (lf 12685058221) (lf 12685058221)) (node (lf 122610379350219) (lf 1130500274231050272) (lf 122610379350219) (lf 122610379350219)) (node (lf 3408153) (lf 8191147090228696973344) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 90117) (lf 3244315) (lf 8191183119025716002848) (lf 90117)) (node (lf 2885984291) (lf 1144026463994478616) (lf 2885984291) (lf 2885984291)) (node (lf 35738356244535) (lf 1144016568389730362) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610245066907) (lf 1130525562998865952) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 95117487743109) (lf 3227973) (lf 95117487743109) (lf 95117487743109)) (node (lf 1400875) (lf 9371864809538799108124) (lf 1400875) (lf 1400875)) (node (lf 117111478853765) (lf 1026940568519524416) (lf 117111478853765) (lf 117111478853765)) (node (lf 134155788370116) (lf 7674476113383164837896) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 7748434236364146507923) (lf 3482023) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040583343) (lf 9371927868729675431980) (lf 16040583343) (lf 16040583343)) (node (lf 1053962173263995074) (lf 1026937269984690260) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1949872) (lf 6051225687487578062860) (lf 1949872) (lf 1949872))) (node (node (lf 119859250946194) (lf 837755296490422296) (lf 119859250946194) (lf 119859250946194)) (node (lf 105015777091751) (lf 7896044233139708969014) (lf 105015777091751) (lf 105015777091751)) (node (lf 14295916739) (lf 137997836943368) (lf 14295916739) (lf 14295916739)) (node (lf 2089087) (lf 7453313349478921994260) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597603) (lf 3309861) (lf 7453313359374526644262) (lf 1597603)) (node (lf 10773132750418740527108) (lf 128649974775832) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 140200551866543) (lf 9371909862027747311674) (lf 140200551866543) (lf 140200551866543)) (node (lf 53332690034775) (lf 1130507971215212582) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 647185) (lf 3375445) (lf 647185) (lf 647185)) (node (lf 129205167055019) (lf 9150620974244193681436) (lf 129205167055019) (lf 129205167055019)) (node (lf 15503909065) (lf 1144040757645852736) (lf 15503909065) (lf 15503909065)) (node (lf 66527500755045) (lf 693629116385280008) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 117110136283269) (lf 3416479) (lf 117110136283269) (lf 117110136283269)) (node (lf 3691421747) (lf 837768491032854580) (lf 3691421747) (lf 3691421747)) (node (lf 121510062301381) (lf 1117010363385905238) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056439) (lf 7453223273088327909388) (lf 2056439) (lf 2056439))) (node (node (lf 121506572230805) (lf 94564442800152) (lf 121506572230805) (lf 121506572230805)) (node (lf 9076653868811560468630) (lf 1053942375476887606) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14295916693) (lf 137998105378828) (lf 14295916693) (lf 14295916693)) (node (lf 1040449) (lf 7674566193072293806102) (lf 1040449) (lf 1040449)))) (node (node (node (lf 13221568645) (lf 3211569) (lf 8191210153817619808312) (lf 13221568645)) (node (lf 8412526040113556504708) (lf 810733701276532764) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5033730115) (lf 954873077803057216) (lf 5033730115) (lf 5033730115)) (node (lf 122610177982670) (lf 1130507971886301232) (lf 122610177982670) (lf 122610177982670))) (node (node (lf 5435957261) (lf 3162463) (lf 5435957261) (lf 5435957261)) (node (lf 103915728511147) (lf 9371765739143089799212) (lf 103915728511147) (lf 103915728511147)) (node (lf 14027399365) (lf 1035937872303882312) (lf 14027399365) (lf 14027399365)) (node (lf 1126030764498763946) (lf 855758702970912776) (lf 1126030764498763946) (lf 1126030764498763946))) (node (node (lf 118209782145171) (lf 837769590141796359) (lf 118209782145171) (lf 118209782145171)) (node (lf 31339638464533) (lf 7822320306140008218676) (lf 31339638464533) (lf 31339638464533)) (node (lf 1712335) (lf 9371981937213971415130) (lf 1712335) (lf 1712335)) (node (lf 8121147495) (lf 8191210129628363997196) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214846491) (lf 918834384642424856) (lf 2214846491) (lf 2214846491)) (node (lf 16711622839) (lf 963870382258569270) (lf 16711622839) (lf 16711622839)) (node (lf 2023639) (lf 1130491477466808342) (lf 2023639) (lf 2023639)) (node (lf 3178761) (lf 7453367393773962166294) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9740205143287027277830) (lf 3277113) (lf 8191291225207982391364) (lf 9740205143287027277830)) (node (lf 11879637157) (lf 9371783744745506291740) (lf 11879637157) (lf 11879637157)) (node (lf 55531042054213) (lf 963886874261880896) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369789635) (lf 1130534361105285182) (lf 15369789635) (lf 15369789635))) (node (node (lf 14027202705) (lf 3359079) (lf 14027202705) (lf 14027202705)) (node (lf 7449485359) (lf 1053936877918748716) (lf 7449485359) (lf 7449485359)) (node (lf 99739700883462732043010058) (lf 1026932871938179148) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040943823) (lf 6493920523659648335884) (lf 16040943823) (lf 16040943823))) (node (node (lf 1269787) (lf 128649974513675) (lf 1269787) (lf 1269787)) (node (lf 9002857885867424759972) (lf 9150566944242804670516) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12396644407632502259728) (lf 9372063010803357253738) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16577781943) (lf 6789122476433113088020) (lf 16577781943) (lf 16577781943))) (node (node (lf 53328528777241) (lf 119852807749656) (lf 53328528777241) (lf 53328528777241)) (node (lf 105015911276699) (lf 9371972910223507357750) (lf 105015911276699) (lf 105015911276699)) (node (lf 16644751572) (lf 1130504671874973722) (lf 16644751572) (lf 16644751572)) (node (lf 3293455) (lf 7453250302382673575962) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 548871) (lf 3375389) (lf 7453367399271520305184) (lf 548871)) (node (lf 12013838499) (lf 1053958868151468056) (lf 12013838499) (lf 12013838499)) (node (lf 69823350956063) (lf 900822186498523194) (lf 69823350956063) (lf 69823350956063)) (node (lf 9224371956933029675162) (lf 1130496975964553252) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 112711552868493) (lf 3293515) (lf 112711552868493) (lf 112711552868493)) (node (lf 32438747488291) (lf 9371900838335818137628) (lf 32438747488291) (lf 32438747488291)) (node (lf 125907840311429) (lf 1144034160575987776) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892455) (lf 7674512142180183867400) (lf 1892455) (lf 1892455))) (node (node (lf 46731190542357) (lf 3473779) (lf 46731190542357) (lf 46731190542357)) (node (lf 1369121227842879504) (lf 1144008871808598060) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 44535388921869) (lf 1144030862041153620) (lf 44535388921869) (lf 44535388921869)) (node (lf 974947) (lf 7453178237092054122508) (lf 974947) (lf 974947))) (node (node (lf 15944730714125) (lf 963856087935844376) (lf 15944730714125) (lf 15944730714125)) (node (lf 135802102669479) (lf 8486340043499488362550) (lf 135802102669479) (lf 135802102669479)) (node (lf 14430134419) (lf 1130485979237498892) (lf 14430134419) (lf 14430134419)) (node (lf 69826438225983) (lf 7453367392674450538516) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1409359877) (lf 3260711) (lf 8781478932684030279718) (lf 1409359877)) (node (lf 15369281699) (lf 1144039658134208536) (lf 15369281699) (lf 15369281699)) (node (lf 139650796044462) (lf 1026922976333529146) (lf 139650796044462) (lf 139650796044462)) (node (lf 52232909938767) (lf 137999850209318) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 385055) (lf 3490133) (lf 385055) (lf 385055)) (node (lf 1053944579064430763) (lf 9372062967922403770396) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 117661570236610) (lf 918844281589432392) (lf 117661570236610) (lf 117661570236610)) (node (lf 1621361843598311496) (lf 8191075019440519381000) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 954862087049461892) (lf 4295163915) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3959840787) (lf 9150422829054728552500) (lf 3959840787) (lf 3959840787)) (node (lf 936861435992506508) (lf 9150621006130030886998) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2056419) (lf 6789167508031340363788) (lf 2056419) (lf 2056419))) (node (node (lf 103914654638229) (lf 837768490630152216) (lf 103914654638229) (lf 103914654638229)) (node (lf 66524279136309) (lf 8043681236124437119030) (lf 66524279136309) (lf 66524279136309)) (node (lf 14295802005) (lf 1130491477332590612) (lf 14295802005) (lf 14295802005)) (node (lf 3187075) (lf 738672809240461334) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074183301) (lf 3375413) (lf 7674755362948341383224) (lf 11074183301)) (node (lf 10847144907794593103878) (lf 9371756723147742019612) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14161584323) (lf 1026930672914726976) (lf 14161584323) (lf 14161584323)) (node (lf 1144036915530088654) (lf 138000521297968) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 3288604689) (lf 3342687) (lf 3288604689) (lf 3288604689)) (node (lf 103915460059277) (lf 8043618180232095678508) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027399305) (lf 9150611991234194735176) (lf 14027399305) (lf 14027399305)) (node (lf 69826438324327) (lf 8191237149027105013768) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14362787991) (lf 102258876825611) (lf 14362787991) (lf 14362787991)) (node (lf 1387137825643986964) (lf 9150485879449511854132) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14966972619) (lf 1117018059967332448) (lf 14966972619) (lf 14966972619)) (node (lf 8523800631) (lf 909804097522712588) (lf 8523800631) (lf 8523800631))) (node (node (lf 2080595991) (lf 1116992771199516696) (lf 2080595991) (lf 2080595991)) (node (lf 34638576050203) (lf 9371909859828724056118) (lf 34638576050203) (lf 34638576050203)) (node (lf 122609976631447) (lf 1130500273559961622) (lf 122609976631447) (lf 122609976631447)) (node (lf 3293449) (lf 8191291199919214952470) (lf 3293449) (lf 3293449)))) (node (node (node (lf 109960827576452) (lf 3473723) (lf 109960827576452) (lf 109960827576452)) (node (lf 11879637129) (lf 981870486714056732) (lf 11879637129) (lf 11879637129)) (node (lf 97926681115941660810297348) (lf 1035944469373550656) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15504007331) (lf 1130517869235929162) (lf 15504007331) (lf 15504007331))) (node (node (lf 1812111379) (lf 3342697) (lf 1812111379) (lf 1812111379)) (node (lf 4228243495) (lf 900814489917128748) (lf 4228243495) (lf 4228243495)) (node (lf 113813212455107) (lf 1144026463994642508) (lf 113813212455107) (lf 113813212455107)) (node (lf 16040911023) (lf 7453151215494289850380) (lf 16040911023) (lf 16040911023))) (node (node (lf 85231410240267290920763402) (lf 963880277192015879) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9002857885867424645268) (lf 1116991671688233012) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14027432137) (lf 1130488177992351752) (lf 14027432137) (lf 14027432137)) (node (lf 1693419988264484920) (lf 7674566191972782178324) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 53330676293657) (lf 128649974513688) (lf 53330676293657) (lf 53330676293657)) (node (lf 9224227824150620029082) (lf 9371999931821271629878) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1794139) (lf 1130517866014703642) (lf 1794139) (lf 1794139)) (node (lf 3227925) (lf 7674728324857902694426) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 548883) (lf 3522845) (lf 6789149506826970382372) (lf 548883)) (node (lf 15235080355) (lf 117654187327512) (lf 15235080355) (lf 15235080355)) (node (lf 69823216705567) (lf 9150503897146556252218) (lf 69823216705567) (lf 69823216705567)) (node (lf 14832853205) (lf 1130514568150859812) (lf 14832853205) (lf 14832853205))) (node (node (lf 774704907479523460) (lf 3457357) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 90068884532267570048622602) (lf 9150566931048665137180) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8412634141899923931268) (lf 136347495694400) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911075) (lf 6789077433839769534472) (lf 16040911075) (lf 16040911075))) (node (node (lf 83417800140907063963435012) (lf 3375481) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879702701) (lf 9371999926323713490988) (lf 11879702701) (lf 11879702701)) (node (lf 1495237412451287052) (lf 9372062998708729348180) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 811059) (lf 6051252709085342334988) (lf 811059) (lf 811059))) (node (node (lf 1279038238836817932) (lf 1053928081825431576) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 135802505322663) (lf 900819985864589366) (lf 135802505322663) (lf 135802505322663)) (node (lf 1744981) (lf 1130494775330652172) (lf 1744981) (lf 1744981)) (node (lf 140203773386943) (lf 8191291198819703324692) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 2483134469) (lf 3195179) (lf 828755796904312874) (lf 2483134469)) (node (lf 11611185285) (lf 1144042956669141016) (lf 11611185285) (lf 11611185285)) (node (lf 35738356228129) (lf 1144016568389992506) (lf 35738356228129) (lf 35738356228129)) (node (lf 105784551419033653416149022) (lf 1130507971483648042) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 1433745) (lf 3424599) (lf 1433745) (lf 1433745)) (node (lf 26941055131685) (lf 8633886968994110799916) (lf 26941055131685) (lf 26941055131685)) (node (lf 126458200178882) (lf 8412670170690432434248) (lf 126458200178882) (lf 126458200178882)) (node (lf 1630363545429098538) (lf 6789149491433807593480) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 30238650343447) (lf 6442647563) (lf 30238650343447) (lf 30238650343447)) (node (lf 12148170899) (lf 954862082686713908) (lf 12148170899) (lf 12148170899)) (node (lf 1695823) (lf 1035947767908532314) (lf 1695823) (lf 1695823)) (node (lf 1859763) (lf 8781415867995595816972) (lf 1859763) (lf 1859763))) (node (node (lf 103914386137229) (lf 98962489376792) (lf 103914386137229) (lf 103914386137229)) (node (lf 35737953542169) (lf 7896125297933001785398) (lf 35737953542169) (lf 35737953542169)) (node (lf 12618104422856248672278) (lf 1130500273425743892) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3260675) (lf 7010591492808599076886) (lf 3260675) (lf 3260675)))) (node (node (node (lf 73735) (lf 3506485) (lf 8781532989073698357310) (lf 73735)) (node (lf 12282290339) (lf 9150404801462079504412) (lf 12282290339) (lf 12282290339)) (node (lf 1859779) (lf 1144024264971190336) (lf 1859779) (lf 1859779)) (node (lf 1585320401457250336) (lf 1130517868027969592) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 10805715085) (lf 3490145) (lf 10805715085) (lf 10805715085)) (node (lf 792728653582860428) (lf 9371783753541599313964) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13490495625) (lf 8043744298613848326220) (lf 13490495625) (lf 13490495625)) (node (lf 13503584176538450182222) (lf 8191291192222633558024) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 18143619768329) (lf 112155286831115) (lf 18143619768329) (lf 18143619768329)) (node (lf 101716973740181) (lf 954862083492184116) (lf 101716973740181) (lf 101716973740181)) (node (lf 16040845519) (lf 1117021358502264928) (lf 16040845519) (lf 16040845519)) (node (lf 17114800375) (lf 7674521155976508391444) (lf 17114800375) (lf 17114800375))) (node (node (lf 6375596055) (lf 102261024309272) (lf 6375596055) (lf 6375596055)) (node (lf 1414164371814563866) (lf 9150566945342316298294) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 135804653068439) (lf 1130525562327777302) (lf 135804653068439) (lf 135804653068439)) (node (lf 3244301) (lf 6789122479731647971354) (lf 3244301) (lf 3244301)))) (node (node (node (lf 614411) (lf 3211583) (lf 614411) (lf 614411)) (node (lf 12416491657) (lf 1053928081825726492) (lf 12416491657) (lf 12416491657)) (node (lf 125907571876035) (lf 981902372551442496) (lf 125907571876035) (lf 125907571876035)) (node (lf 1876069) (lf 1130525566220091472) (lf 1876069) (lf 1876069))) (node (node (lf 10403094675) (lf 3457387) (lf 10403094675) (lf 10403094675)) (node (lf 11879702695) (lf 9150539918246993887276) (lf 11879702695) (lf 11879702695)) (node (lf 129206375243971) (lf 9150639015030982262860) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407411994831) (lf 8781316788803793485836) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 102814874558611) (lf 1144034160575987719) (lf 102814874558611) (lf 102814874558611)) (node (lf 31339772698647) (lf 9150620987438333214772) (lf 31339772698647) (lf 31339772698647)) (node (lf 941365585509941392) (lf 1130496974085505032) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2056427) (lf 7674584206371291693076) (lf 2056427) (lf 2056427))) (node (node (lf 87046201075363972919787536) (lf 954873077803057176) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12685107381) (lf 954865381221597242) (lf 12685107381) (lf 12685107381)) (node (lf 1558297154224275482) (lf 1130493677161185312) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3277079) (lf 7674593220167616217120) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1335429) (lf 3277089) (lf 6789167522324991524902) (lf 1335429)) (node (lf 1351717) (lf 1117012562409111576) (lf 1351717) (lf 1351717)) (node (lf 96114251527134608588390430) (lf 9371900854828492554298) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 14832803997) (lf 1130496976098770982) (lf 14832803997) (lf 14832803997))) (node (node (lf 918828892453707908) (lf 3244369) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 102815948431523) (lf 1116978477548699676) (lf 102815948431523) (lf 102815948431523)) (node (lf 13893181635) (lf 1117018059967332416) (lf 13893181635) (lf 13893181635)) (node (lf 135805726941351) (lf 675614717875765256) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 117110136283283) (lf 3506553) (lf 117110136283283) (lf 117110136283283)) (node (lf 1450157) (lf 7896026217641687826484) (lf 1450157) (lf 1450157)) (node (lf 114912724082829) (lf 9150566962934502342742) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056437) (lf 7231844329804901122060) (lf 2056437) (lf 2056437))) (node (node (lf 103914654638235) (lf 819749693805658136) (lf 103914654638235) (lf 103914654638235)) (node (lf 9076653869361651925158) (lf 981884780365217846) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1531270608053633044) (lf 1130507969470382092) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1148555359906676926) (lf 6272613643467817746454) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 4630814725) (lf 3375405) (lf 7674674293757002055728) (lf 4630814725)) (node (lf 15369281669) (lf 7822194192156302082076) (lf 15369281669) (lf 15369281669)) (node (lf 35737953509409) (lf 9371981919621785370682) (lf 35737953509409) (lf 35737953509409)) (node (lf 122610245099727) (lf 1130525563669954602) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 1187857) (lf 3440987) (lf 1187857) (lf 1187857)) (node (lf 1351106279510458404) (lf 8043600165833586163756) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 57729259970569) (lf 981894676372734024) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407411962027) (lf 828737105206640648) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 84023517438318590189256710) (lf 837764092583575559) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12550824099) (lf 1026919677798383668) (lf 12550824099) (lf 12550824099)) (node (lf 6375989323) (lf 9150612001129799385178) (lf 6375989323) (lf 6375989323)) (node (lf 2007269) (lf 7453313345080875483148) (lf 2007269) (lf 2007269))) (node (node (lf 8117414157133615939732) (lf 1144013269854748696) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11511056563710617616408) (lf 9371864823832450269238) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1761491) (lf 1130517865612050452) (lf 1761491) (lf 1761491)) (node (lf 3449251) (lf 8781478923887937257494) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9739988966106397196292) (lf 3424567) (lf 8781587032269226901566) (lf 9739988966106397196292)) (node (lf 15503646887) (lf 8043618171436002656284) (lf 15503646887) (lf 15503646887)) (node (lf 55530236715075) (lf 112156629106752) (lf 55530236715075) (lf 55530236715075)) (node (lf 6778806339) (lf 1130514569895690302) (lf 6778806339) (lf 6778806339))) (node (node (lf 11879456905) (lf 3424613) (lf 11879456905) (lf 11879456905)) (node (lf 1433647) (lf 963864884029161516) (lf 1433647) (lf 1433647)) (node (lf 58829979623499) (lf 981896875395989580) (lf 58829979623499) (lf 58829979623499)) (node (lf 13503584176538181550126) (lf 5903624713299868942348) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 31338296188949) (lf 6442975239) (lf 31338296188949) (lf 31338296188949)) (node (lf 103916265447589) (lf 963869282746941492) (lf 103916265447589) (lf 103916265447589)) (node (lf 53331750363153) (lf 9150639028225121796196) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114783975) (lf 7010456383720266088468) (lf 17114783975) (lf 17114783975))) (node (node (lf 35736342749213) (lf 109955995140120) (lf 35736342749213) (lf 35736342749213)) (node (lf 103916399648939) (lf 1053942375477149750) (lf 103916399648939) (lf 103916399648939)) (node (lf 16711868617) (lf 1130493676758532122) (lf 16711868617) (lf 16711868617)) (node (lf 3162383) (lf 6272640667264605274138) (lf 3162383) (lf 3162383)))) (node (node (node (lf 80999653353768227677749252) (lf 3350935) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 96768164659336) (lf 900805693824106524) (lf 96768164659336) (lf 96768164659336)) (node (lf 117111747322053) (lf 1053959967663112256) (lf 117111747322053) (lf 117111747322053)) (node (lf 13134550210374361710628) (lf 5460866824533992112136) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 12013723795) (lf 3244399) (lf 12013723795) (lf 12013723795)) (node (lf 12819226795) (lf 981879283209945132) (lf 12819226795) (lf 12819226795)) (node (lf 129207314768067) (lf 963886874932985940) (lf 129207314768067) (lf 129207314768067)) (node (lf 140203773452463) (lf 7453160222693544607756) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 102265051635858) (lf 139646433230859) (lf 102265051635858) (lf 102265051635858)) (node (lf 93696104730989123407855638) (lf 837769590544482358) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6107619411) (lf 1130511267736879112) (lf 6107619411) (lf 6107619411)) (node (lf 2056381) (lf 7674611227969055965204) (lf 2056381) (lf 2056381))) (node (node (lf 10805805200) (lf 954875276826345496) (lf 10805805200) (lf 10805805200)) (node (lf 12685058205) (lf 1026922976333267002) (lf 12685058205) (lf 12685058205)) (node (lf 122610379350171) (lf 1130504672277626912) (lf 122610379350171) (lf 122610379350171)) (node (lf 3490073) (lf 7010591498306157215776) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 155653) (lf 3277083) (lf 828750299346173984) (lf 155653)) (node (lf 2886000675) (lf 116554675683352) (lf 2886000675) (lf 2886000675)) (node (lf 69823350956091) (lf 7822320309438543102010) (lf 69823350956091) (lf 69823350956091)) (node (lf 122610245001371) (lf 137999447556128) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 112709673787525) (lf 3490121) (lf 112709673787525) (lf 112709673787525)) (node (lf 32438747504683) (lf 954848889352650780) (lf 32438747504683) (lf 32438747504683)) (node (lf 125907571875973) (lf 1035947767908483136) (lf 125907571875973) (lf 125907571875973)) (node (lf 134155788370084) (lf 5534689829625983565832) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 1220629) (lf 3359091) (lf 1220629) (lf 1220629)) (node (lf 1450033) (lf 1026915279752134700) (lf 1450033) (lf 1450033)) (node (lf 1053962173398212802) (lf 1035944469373648980) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 15973613744) (lf 6272586616372495335436) (lf 15973613744) (lf 15973613744))) (node (node (lf 1286173) (lf 85766202163224) (lf 1286173) (lf 1286173)) (node (lf 105015777091735) (lf 8043618185729653817398) (lf 105015777091735) (lf 105015777091735)) (node (lf 14295916691) (lf 1130534357481406472) (lf 14295916691) (lf 14295916691)) (node (lf 8523735135) (lf 7674674278363839266836) (lf 8523735135) (lf 8523735135)))) (node (node (node (lf 106663500726404) (lf 3162407) (lf 7674674288259443916838) (lf 106663500726404)) (node (lf 10773348923200854310916) (lf 136347495694360) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 140200551833775) (lf 981886979791339578) (lf 140200551833775) (lf 140200551833775)) (node (lf 69825498701915) (lf 1130514568285077542) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 253963) (lf 3391829) (lf 253963) (lf 253963)) (node (lf 129205167022243) (lf 9371981903129110954012) (lf 129205167022243) (lf 129205167022243)) (node (lf 15503843523) (lf 1117021358502264896) (lf 15503843523) (lf 15503843523)) (node (lf 57731273498697) (lf 6789122469836043321352) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 810733704834072708) (lf 3383707) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3959857203) (lf 7379535397975390371892) (lf 3959857203) (lf 3959857203)) (node (lf 114912724033677) (lf 1144031961552781398) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023651) (lf 738667311682322444) (lf 2023651) (lf 2023651))) (node (node (lf 103914386186381) (lf 1116987273641295896) (lf 103914386186381) (lf 103914386186381)) (node (lf 1515577) (lf 1116992771199598646) (lf 1515577) (lf 1515577)) (node (lf 117112149942421) (lf 1130534357749841932) (lf 117112149942421) (lf 117112149942421)) (node (lf 991329) (lf 8191075027137100775446) (lf 991329) (lf 991329)))) (node (node (node (lf 10000375941) (lf 3244337) (lf 8781505964177399201848) (lf 10000375941)) (node (lf 1368103) (lf 8412526031313100505116) (lf 1368103) (lf 1368103)) (node (lf 5570601027) (lf 963880277192015936) (lf 5570601027) (lf 5570601027)) (node (lf 139652943790294) (lf 1130514568956166192) (lf 139652943790294) (lf 139652943790294))) (node (node (lf 2214731785) (lf 3244383) (lf 2214731785) (lf 2214731785)) (node (lf 97318390292621) (lf 837764092986343468) (lf 97318390292621) (lf 97318390292621)) (node (lf 1646789) (lf 1053952271081799752) (lf 1646789) (lf 1646789)) (node (lf 1126030764498567338) (lf 8781505937789120135176) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 12215050386) (lf 100059853537291) (lf 12215050386) (lf 12215050386)) (node (lf 1387139475112869924) (lf 900818887963639860) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14966989007) (lf 9371999951612480929882) (lf 14966989007) (lf 14966989007)) (node (lf 8121147479) (lf 8781505939988143390732) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214846487) (lf 981884780365135896) (lf 2214846487) (lf 2214846487)) (node (lf 16711622837) (lf 8412679167994082541622) (lf 16711622837) (lf 16711622837)) (node (lf 1761431) (lf 1130493676490096662) (lf 1761431) (lf 1761431)) (node (lf 3211529) (lf 7674728322658879438870) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9731907717) (lf 3359035) (lf 999906876395864132) (lf 9731907717)) (node (lf 12416508069) (lf 900805692213428252) (lf 12416508069) (lf 12416508069)) (node (lf 55531042086981) (lf 981901273039798336) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369789603) (lf 1130514570298343492) (lf 15369789603) (lf 15369789603))) (node (node (lf 7674638256168252833928) (lf 3424615) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3154468903) (lf 1116987273641459756) (lf 3154468903) (lf 3154468903)) (node (lf 99740291179273090748661770) (lf 1035940071327137868) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943791) (lf 6789068428839538032652) (lf 16040943791) (lf 16040943791))) (node (node (lf 50029725442067) (lf 136347495432199) (lf 50029725442067) (lf 50029725442067)) (node (lf 9002857885867424759956) (lf 1026919677798645812) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 114912858317001) (lf 1130480481410842632) (lf 114912858317001) (lf 114912858317001)) (node (lf 16577650871) (lf 7010483405318030360596) (lf 16577650871) (lf 16577650871))) (node (node (lf 35736342732817) (lf 6442975256) (lf 35736342732817) (lf 35736342732817)) (node (lf 105015911211163) (lf 9150620988537844842550) (lf 105015911211163) (lf 105015911211163)) (node (lf 136353804878024) (lf 1130507970409906202) (lf 136353804878024) (lf 136353804878024)) (node (lf 3326223) (lf 765696606027989018) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 155659) (lf 3440925) (lf 8191237162221244547104) (lf 155659)) (node (lf 15235063971) (lf 1117009263874179096) (lf 15235063971) (lf 15235063971)) (node (lf 34638576148527) (lf 9371846811632964010042) (lf 34638576148527) (lf 34638576148527)) (node (lf 9224371956933029609626) (lf 1130500274499485732) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 95118293049477) (lf 3342667) (lf 95118293049477) (lf 95118293049477)) (node (lf 58827831894059) (lf 9150548916650155622428) (lf 58827831894059) (lf 58827831894059)) (node (lf 125908377182341) (lf 125351037239360) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029942616103) (lf 8191020976244990836744) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 29138736029701) (lf 3506547) (lf 29138736029701) (lf 29138736029701)) (node (lf 11215908654132681342992) (lf 9150611975841031946284) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 42336231399437) (lf 9150611997831264501844) (lf 42336231399437) (lf 42336231399437)) (node (lf 974931) (lf 8191048000041778364428) (lf 974931) (lf 974931))) (node (node (lf 18143888187405) (lf 85768349646872) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015642841255) (lf 8633913996089433210934) (lf 105015642841255) (lf 105015642841255)) (node (lf 14698569923) (lf 1130488178260787212) (lf 14698569923) (lf 14698569923)) (node (lf 140204310388959) (lf 7674728321559367811092) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 2483101701) (lf 3309863) (lf 8191210143922015158310) (lf 2483101701)) (node (lf 125905692565667) (lf 1117019159478976536) (lf 125905692565667) (lf 125905692565667)) (node (lf 139650796011694) (lf 1035930175722487866) (lf 139650796011694) (lf 139650796011694)) (node (lf 69825364451415) (lf 1130534359494672422) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 647199) (lf 3539285) (lf 647199) (lf 647199)) (node (lf 1053944578930204834) (lf 6715425585324827770924) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 126457663258818) (lf 9150503904843137646664) (lf 126457663258818) (lf 126457663258818)) (node (lf 1925227) (lf 720650714149552136) (lf 1925227) (lf 1925227))) (node (node (lf 7822230220957683957892) (lf 112155286503435) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12282405043) (lf 9371783757939645825076) (lf 12282405043) (lf 12282405043)) (node (lf 990906280989769868) (lf 9150639020528540401750) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2056403) (lf 7231889365801174908940) (lf 2056403) (lf 2056403))) (node (node (lf 121506840682645) (lf 98960341893144) (lf 121506840682645) (lf 121506840682645)) (node (lf 35737953558553) (lf 900819987475267638) (lf 35737953558553) (lf 35737953558553)) (node (lf 9003002017000365523092) (lf 1130493676355878932) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3195139) (lf 6789149499130388987926) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221666949) (lf 3391797) (lf 8191291218610912624696) (lf 13221666949)) (node (lf 10847144912192639614982) (lf 6863008536317934354460) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15235326147) (lf 1035937872303685696) (lf 15235326147) (lf 15235326147)) (node (lf 6510338129) (lf 1130534360165761072) (lf 6510338129) (lf 6510338129))) (node (node (lf 5436088337) (lf 3375457) (lf 5436088337) (lf 5436088337)) (node (lf 97318390243469) (lf 837764095133827116) (lf 97318390243469) (lf 97318390243469)) (node (lf 1646729) (lf 9371999941716876279880) (lf 1646729) (lf 1646729)) (node (lf 61030076833871) (lf 882780300735184904) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 18143619768341) (lf 963872580610506763) (lf 18143619768341) (lf 18143619768341)) (node (lf 1387139475112755220) (lf 918833286473154612) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 16040714443) (lf 1144039658134208608) (lf 16040714443) (lf 16040714443)) (node (lf 7986798679) (lf 8781559983183671934988) (lf 7986798679) (lf 7986798679))) (node (node (lf 4228112411) (lf 1144014369366392856) (lf 4228112411) (lf 4228112411)) (node (lf 32439015923739) (lf 981884780768084022) (lf 32439015923739) (lf 32439015923739)) (node (lf 14430134423) (lf 1130504671606538262) (lf 14430134423) (lf 14430134423)) (node (lf 3326217) (lf 936831192845123606) (lf 3326217) (lf 3326217)))) (node (node (node (lf 106507) (lf 3506491) (lf 106507) (lf 106507)) (node (lf 12416508041) (lf 85768349941788) (lf 12416508041) (lf 12416508041)) (node (lf 97926681115943860034904068) (lf 1053958868151468096) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15772442819) (lf 1130525565817438282) (lf 15772442819) (lf 15772442819))) (node (node (lf 1812127763) (lf 3359083) (lf 1812127763) (lf 1812127763)) (node (lf 7449468967) (lf 918828888426643500) (lf 7449468967) (lf 7449468967)) (node (lf 120410416455883) (lf 9150611993433217990732) (lf 120410416455883) (lf 120410416455883)) (node (lf 17114718415) (lf 7674512144379207122956) (lf 17114718415) (lf 17114718415))) (node (node (lf 85232590831888008332066826) (lf 1144030862041055243) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1499191) (lf 1144013269855109172) (lf 1499191) (lf 1499191)) (node (lf 114912724066449) (lf 1130491476527284232) (lf 114912724066449) (lf 114912724066449)) (node (lf 16712130745) (lf 720657311219318804) (lf 16712130745) (lf 16712130745))) (node (node (lf 87045020344130017658339344) (lf 136347495432216) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 9224227824150619963546) (lf 9372062982216054931510) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 52232909840411) (lf 1130525562596212762) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162391) (lf 882790196339834906) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 548899) (lf 3178785) (lf 765702103586127908) (lf 548899)) (node (lf 12013887651) (lf 1117010363385823256) (lf 12013887651) (lf 12013887651)) (node (lf 96111964126363120197550110) (lf 9371864826031473524794) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14832853197) (lf 1130517866685792292) (lf 14832853197) (lf 14832853197))) (node (node (lf 918820095555379332) (lf 3490125) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 90068884532267569981440010) (lf 9371927859933582409756) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8412670170696942895236) (lf 139646433230912) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407143526567) (lf 7010438362724686807048) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 83418980732527781374738436) (lf 3408249) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879702701) (lf 9372062976718496792620) (lf 11879702701) (lf 11879702701)) (node (lf 1495239061920055308) (lf 981902372954128470) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 679987) (lf 6272613637970259607564) (lf 679987) (lf 679987))) (node (node (lf 1279039888305586188) (lf 1116978477548142616) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 135802505322647) (lf 918834384642506806) (lf 135802505322647) (lf 135802505322647)) (node (lf 46734814781461) (lf 1130496974353940492) (lf 46734814781461) (lf 46734814781461)) (node (lf 1148555360443678942) (lf 936830093333495828) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 4630618117) (lf 3244331) (lf 8191210146121038413866) (lf 4630618117)) (node (lf 15369347237) (lf 1144050653250650136) (lf 15369347237) (lf 15369347237)) (node (lf 35738356162593) (lf 9150611983537613340730) (lf 35738356162593) (lf 35738356162593)) (node (lf 105785658228184424664121374) (lf 1130511270018580522) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 1695889) (lf 3490135) (lf 1695889) (lf 1695889)) (node (lf 26941055131661) (lf 9150395803058917769260) (lf 26941055131661) (lf 26941055131661)) (node (lf 1646665) (lf 8634031099575349706824) (lf 1646665) (lf 1646665)) (node (lf 1630363545428901930) (lf 7010591485112017682440) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 47832447000599) (lf 128649974185995) (lf 47832447000599) (lf 47832447000599)) (node (lf 12550856883) (lf 963869282075672628) (lf 12550856883) (lf 12550856883)) (node (lf 5436465227) (lf 1053962166686449754) (lf 5436465227) (lf 5436465227)) (node (lf 1728691) (lf 7453277316283856453644) (lf 1728691) (lf 1728691))) (node (node (lf 121506572181645) (lf 1026919677798285336) (lf 121506572181645) (lf 121506572181645)) (node (lf 66524816023605) (lf 8043699250522946633782) (lf 66524816023605) (lf 66524816023605)) (node (lf 1540295949585891350) (lf 1130504671472320532) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 3293443) (lf 7674674279463350894614) (lf 3293443) (lf 3293443)))) (node (node (node (lf 188423) (lf 3522869) (lf 8781560010671462629438) (lf 188423)) (node (lf 15503515811) (lf 9371765730346996776988) (lf 15503515811) (lf 15503515811)) (node (lf 14161633475) (lf 954875276826345536) (lf 14161633475) (lf 14161633475)) (node (lf 1859683) (lf 138001058168888) (lf 1859683) (lf 1859683))) (node (node (lf 11879456909) (lf 3514795) (lf 11879456909) (lf 11879456909)) (node (lf 846773498580123788) (lf 900814488306450476) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14027399305) (lf 963882476886474828) (lf 14027399305) (lf 14027399305)) (node (lf 13503584176538450182190) (lf 999873891047030792) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 31338296188951) (lf 116553870213131) (lf 31338296188951) (lf 31338296188951)) (node (lf 103915996995749) (lf 8412670159695316156468) (lf 103915996995749) (lf 103915996995749)) (node (lf 1712209) (lf 1144042956669141088) (lf 1712209) (lf 1712209)) (node (lf 16712130791) (lf 675621314945531924) (lf 16712130791) (lf 16712130791))) (node (node (lf 6375858207) (lf 1053944574500093976) (lf 6375858207) (lf 6375858207)) (node (lf 1414162721943142426) (lf 9371927874227233570870) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 16577650839) (lf 137998776467478) (lf 16577650839) (lf 16577650839)) (node (lf 3260685) (lf 7010483408616565243930) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1155085) (lf 3244351) (lf 1155085) (lf 1155085)) (node (lf 12416589961) (lf 1116978477548437532) (lf 12416589961) (lf 12416589961)) (node (lf 117111747289283) (lf 117654187327552) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731139018789) (lf 1130534362313244752) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 12013707411) (lf 3506539) (lf 12013707411) (lf 12013707411)) (node (lf 12819243183) (lf 8043744281021662281772) (lf 12819243183) (lf 12819243183)) (node (lf 129207314784459) (lf 9371999943915899535436) (lf 129207314784459) (lf 129207314784459)) (node (lf 131407411994799) (lf 5903633720499123699724) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 120407060603027) (lf 1144034160575987723) (lf 120407060603027) (lf 120407060603027)) (node (lf 65424767508503) (lf 9150639001836842729524) (lf 65424767508503) (lf 65424767508503)) (node (lf 1728595) (lf 1130500272620437512) (lf 1728595) (lf 1728595)) (node (lf 2056411) (lf 6789149498030877360148) (lf 2056411) (lf 2056411))) (node (node (lf 10805805200) (lf 109957605818392) (lf 10805805200) (lf 10805805200)) (node (lf 12685107373) (lf 963872580610555962) (lf 12685107373) (lf 12685107373)) (node (lf 1558297154224209946) (lf 1130494776672829472) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3293463) (lf 7010528447911373914144) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1597573) (lf 3293473) (lf 6789194543922755797030) (lf 1597573)) (node (lf 55528357404707) (lf 1144034160575987736) (lf 55528357404707) (lf 55528357404707)) (node (lf 96114251522628260181950494) (lf 8043744288718243676218) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 14832738461) (lf 1130500274633703462) (lf 14832738461) (lf 14832738461))) (node (node (lf 139275) (lf 3260753) (lf 139275) (lf 139275)) (node (lf 129205167038635) (lf 1144000075715575836) (lf 129205167038635) (lf 129205167038635)) (node (lf 14430052547) (lf 1144039658134208576) (lf 14430052547) (lf 14430052547)) (node (lf 16040911015) (lf 6272586614173472079880) (lf 16040911015) (lf 16040911015))) (node (node (lf 99516339626117) (lf 3539321) (lf 99516339626117) (lf 99516339626117)) (node (lf 11879686289) (lf 819754094670823476) (lf 11879686289) (lf 11879686289)) (node (lf 121509793849541) (lf 1026938369496318038) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007267) (lf 7453205258689818394636) (lf 2007267) (lf 2007267))) (node (node (lf 121506840682651) (lf 94562295316504) (lf 121506840682651) (lf 121506840682651)) (node (lf 9076653869361651925142) (lf 100062001102902) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 186922681532436) (lf 1130514566540247052) (lf 186922681532436) (lf 186922681532436)) (node (lf 9408965512754617893054) (lf 6789122477532624715798) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 9463472261) (lf 3440941) (lf 8191210149419573297200) (lf 9463472261)) (node (lf 125906229502117) (lf 9150359765465805717532) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362543137) (lf 9371999934020294885434) (lf 4362543137) (lf 4362543137)) (node (lf 140202699612375) (lf 138000118644778) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 1140957193) (lf 3473755) (lf 1140957193) (lf 1140957193)) (node (lf 1351104630041640972) (lf 819749696624312364) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 57729796874249) (lf 9150566955237920948296) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407411765419) (lf 7231979435594699227144) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 84023517546404981246148614) (lf 94562295316487) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12550824083) (lf 1053941275965259828) (lf 12550824083) (lf 12550824083)) (node (lf 7449731147) (lf 9371972930014716657754) (lf 7449731147) (lf 7449731147)) (node (lf 2007253) (lf 7674674273965792755724) (lf 2007253) (lf 2007253))) (node (node (lf 8117414157133615939724) (lf 837769590141796376) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 11511308769138242404376) (lf 954863183003811894) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 14430134423) (lf 1130525562193559572) (lf 14430134423) (lf 14430134423)) (node (lf 3514795) (lf 8191210135125922136086) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79791760533807327459983364) (lf 3522871) (lf 999903577860980798) (lf 79791760533807327459983364)) (node (lf 127005875298467) (lf 837755299040804892) (lf 127005875298467) (lf 127005875298467)) (node (lf 55530505150531) (lf 1026932871938015296) (lf 55530505150531) (lf 55530505150531)) (node (lf 7181492323) (lf 1130517868430622782) (lf 7181492323) (lf 7181492323))) (node (node (lf 14026940553) (lf 3457381) (lf 14026940553) (lf 14026940553)) (node (lf 3288719403) (lf 981879282807078956) (lf 3288719403) (lf 3288719403)) (node (lf 58829174300739) (lf 8486484170782192386124) (lf 58829174300739) (lf 58829174300739)) (node (lf 110621361574202983892762670) (lf 6051198665889813790732) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 31337759285257) (lf 6442975243) (lf 31337759285257) (lf 31337759285257)) (node (lf 103916265447573) (lf 9150548929844295155764) (lf 103916265447573) (lf 103916265447573)) (node (lf 101553310987325458780586000) (lf 9371999957110039068772) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17114783959) (lf 7674539170375017906196) (lf 17114783959) (lf 17114783959))) (node (node (lf 53328528793625) (lf 112155286831128) (lf 53328528793625) (lf 53328528793625)) (node (lf 103916399648923) (lf 1116992771199860790) (lf 103916399648923) (lf 103916399648923)) (node (lf 16711852233) (lf 1130494776270176282) (lf 16711852233) (lf 16711852233)) (node (lf 3211535) (lf 6789149501329412243482) (lf 3211535) (lf 3211535)))) (node (node (node (lf 81000833945388945089052676) (lf 3547567) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 101166211170440) (lf 8412616103305648078876) (lf 101166211170440) (lf 101166211170440)) (node (lf 125907840344261) (lf 1117010363385823296) (lf 125907840344261) (lf 125907840344261)) (node (lf 1603336999258325028) (lf 5903588682303826657288) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 14161207443) (lf 3285391) (lf 14161207443) (lf 14161207443)) (node (lf 16040452267) (lf 8486484153190006341676) (lf 16040452267) (lf 16040452267)) (node (lf 981897982156300482) (lf 9150548947436481200212) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 9372022478413690945710) (lf 7674521151578461880332) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 119857237680274) (lf 774704900767711256) (lf 119857237680274) (lf 119857237680274)) (node (lf 105015777091763) (lf 7379535399074901999670) (lf 105015777091763) (lf 105015777091763)) (node (lf 6107586579) (lf 1130514566271811592) (lf 6107586579) (lf 6107586579)) (node (lf 2007229) (lf 7231916391796985692180) (lf 2007229) (lf 2007229))) (node (node (lf 1319056) (lf 963882476215304216) (lf 1319056) (lf 1319056)) (node (lf 12684992669) (lf 1035930175722225722) (lf 12684992669) (lf 12684992669)) (node (lf 121510733439179) (lf 1130507970812559392) (lf 121510733439179) (lf 121510733439179)) (node (lf 3522841) (lf 7231952427191074488352) (lf 3522841) (lf 3522841)))))) (node (node (node (node (node (lf 286725) (lf 3293467) (lf 8191210140623480274976) (lf 286725)) (node (lf 11208532131) (lf 1026937269984591896) (lf 11208532131) (lf 11208532131)) (node (lf 35738356211759) (lf 7896107285733515526202) (lf 35738356211759) (lf 35738356211759)) (node (lf 120410684874907) (lf 1130534359092019232) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 95118293082253) (lf 3162443) (lf 95118293082253) (lf 95118293082253)) (node (lf 58826892337187) (lf 8412670146501176623132) (lf 58826892337187) (lf 58826892337187)) (node (lf 125908377247941) (lf 1053962166686400576) (lf 125908377247941) (lf 125908377247941)) (node (lf 1099004218327990436) (lf 5903624711100845686792) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 29138736029715) (lf 3391859) (lf 29138736029715) (lf 29138736029715)) (node (lf 35737416622125) (lf 1053936877919010860) (lf 35737416622125) (lf 35737416622125)) (node (lf 1679437) (lf 1053958868151566420) (lf 1679437) (lf 1679437)) (node (lf 15973613744) (lf 6789095450437302304780) (lf 15973613744) (lf 15973613744))) (node (node (lf 18143888236565) (lf 900805692213133336) (lf 18143888236565) (lf 18143888236565)) (node (lf 135802505339063) (lf 837769592691966006) (lf 135802505339063) (lf 135802505339063)) (node (lf 14698602707) (lf 1103463281961631756) (lf 14698602707) (lf 14698602707)) (node (lf 8523735103) (lf 7231979442191768993812) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 1089541) (lf 3211559) (lf 8191183122324250886182) (lf 1089541)) (node (lf 11611185315) (lf 139646433230872) (lf 11611185315) (lf 11611185315)) (node (lf 105015844192430) (lf 8634058113476532584506) (lf 105015844192430) (lf 105015844192430)) (node (lf 69825498701911) (lf 1130517866820010022) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 385035) (lf 3424597) (lf 385035) (lf 385035)) (node (lf 837765199746654370) (lf 9150638988642703196188) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 15503909059) (lf 1144042956669141056) (lf 15503909059) (lf 15503909059)) (node (lf 66527500755017) (lf 7010483398720960593928) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 954848892909928580) (lf 85763786211335) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3959873587) (lf 837768493180338228) (lf 3959873587) (lf 3959873587)) (node (lf 121510062301325) (lf 9150611998930776129622) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023635) (lf 6789149493632830849036) (lf 2023635) (lf 2023635))) (node (node (lf 121506572230797) (lf 1144008871808172056) (lf 121506572230797) (lf 121506572230797)) (node (lf 35737953558581) (lf 1144014369366474806) (lf 35737953558581) (lf 35737953558581)) (node (lf 14832804037) (lf 1130485979774369812) (lf 14832804037) (lf 14832804037)) (node (lf 991297) (lf 720658410730946582) (lf 991297) (lf 991297)))) (node (node (node (lf 11074117765) (lf 3260721) (lf 7453367412465659838520) (lf 11074117765)) (node (lf 56628540203047) (lf 8486313007608072929308) (lf 56628540203047) (lf 56628540203047)) (node (lf 1614019) (lf 981894675969933376) (lf 1614019) (lf 1614019)) (node (lf 139652943790286) (lf 1130517867491098672) (lf 139652943790286) (lf 139652943790286))) (node (node (lf 3288473609) (lf 3277151) (lf 3288473609) (lf 3288473609)) (node (lf 103915460059301) (lf 7379535393577343860780) (lf 103915460059301) (lf 103915460059301)) (node (lf 13490495625) (lf 1117002666804510792) (lf 13490495625) (lf 13490495625)) (node (lf 1126029114627145898) (lf 7453367386077380771848) (lf 1126029114627145898) (lf 1126029114627145898))) (node (node (lf 14362534034) (lf 100062001020939) (lf 14362534034) (lf 14362534034)) (node (lf 1387139475112869908) (lf 8412616116499787612212) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 16040730831) (lf 9372063002007264231514) (lf 16040730831) (lf 16040730831)) (node (lf 8121147447) (lf 7453367388276404027404) (lf 8121147447) (lf 8121147447))) (node (node (lf 4228128799) (lf 100062001020952) (lf 4228128799) (lf 4228128799)) (node (lf 136351858475188) (lf 8486466144289054965814) (lf 136351858475188) (lf 136351858475188)) (node (lf 16577650839) (lf 1130494776001740822) (lf 16577650839) (lf 16577650839)) (node (lf 3227913) (lf 882787997316579350) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13490004101) (lf 3391803) (lf 936859780147445834) (lf 13490004101)) (node (lf 11208532105) (lf 954848888547180572) (lf 11208532105) (lf 11208532105)) (node (lf 97926090784102505085681668) (lf 116554675683392) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15772475619) (lf 1130525565414785092) (lf 15772475619) (lf 15772475619))) (node (node (lf 1204243) (lf 3457383) (lf 1204243) (lf 1204243)) (node (lf 4228243499) (lf 1144008871808335916) (lf 4228243499) (lf 4228243499)) (node (lf 99740291233317385855918090) (lf 1053954470105055308) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 17114718439) (lf 7010429357724455305228) (lf 17114718439) (lf 17114718439))) (node (node (lf 50031738724379) (lf 136347495432203) (lf 50031738724379) (lf 50031738724379)) (node (lf 9002839869819446395028) (lf 1035926877187604532) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14027448525) (lf 1130484879457419272) (lf 14027448525) (lf 14027448525)) (node (lf 2039929) (lf 7231844334202947633172) (lf 2039929) (lf 2039929))) (node (node (lf 53328528777233) (lf 125351036977176) (lf 53328528777233) (lf 53328528777233)) (node (lf 102816351084699) (lf 9371981917422762115126) (lf 102816351084699) (lf 102816351084699)) (node (lf 16644751560) (lf 1130511268944838682) (lf 16644751560) (lf 16644751560)) (node (lf 3178773) (lf 7674674281662374150170) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 286731) (lf 3473693) (lf 882793494874718240) (lf 286731)) (node (lf 11476983971) (lf 1144030862041055256) (lf 11476983971) (lf 11476983971)) (node (lf 34638576148511) (lf 918836585008037946) (lf 34638576148511) (lf 34638576148511)) (node (lf 9224362949183415074970) (lf 1130504672546062372) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 112710479093893) (lf 3375437) (lf 112710479093893) (lf 112710479093893)) (node (lf 90067113590792198824411146) (lf 9371909845535072895004) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8412670172896167502018) (lf 126450683084864) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13208400242012188368994) (lf 666607518621007880) (lf 13208400242012188368994) (lf 13208400242012188368994))) (node (node (lf 46732801155093) (lf 3539315) (lf 46732801155093) (lf 46732801155093)) (node (lf 1369129474381430800) (lf 9150620983040286703660) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 44535388872717) (lf 9150621005030519259220) (lf 44535388872717) (lf 44535388872717)) (node (lf 974899) (lf 693631315408535564) (lf 974899) (lf 974899))) (node (node (lf 10477894764999764770828) (lf 1026906483658555416) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 105015642841239) (lf 9150422830154240180278) (lf 105015642841239) (lf 105015642841239)) (node (lf 14698569875) (lf 1130491476795719692) (lf 14698569875) (lf 14698569875)) (node (lf 140204310388927) (lf 882786897804951572) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 4630585349) (lf 3326247) (lf 8781505954281794551846) (lf 4630585349)) (node (lf 125906229436579) (lf 1144040757645852696) (lf 125906229436579) (lf 125906229436579)) (node (lf 1144019321196298414) (lf 1053944574500405306) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 69825364451407) (lf 1130500274902138922) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 647215) (lf 3359063) (lf 647215) (lf 647215)) (node (lf 1053944579064422562) (lf 7822230229749414133804) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 126458200129730) (lf 8043735289215570313288) (lf 126458200129730) (lf 126458200129730)) (node (lf 61030076604459) (lf 6272631650169745866760) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 954862087519248516) (lf 119852807421963) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12550840499) (lf 900818886352961588) (lf 12550840499) (lf 12550840499)) (node (lf 990904631520952460) (lf 9371999949413457674326) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2056371) (lf 7453250294686092181516) (lf 2056371) (lf 2056371))) (node (node (lf 103914654638221) (lf 900818886352863256) (lf 103914654638221) (lf 103914654638221)) (node (lf 66524816023607) (lf 8412616117599299239990) (lf 66524816023607) (lf 66524816023607)) (node (lf 1761367) (lf 1130494775867523092) (lf 1761367) (lf 1761367)) (node (lf 3227907) (lf 8191102048734865047574) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221798021) (lf 3424565) (lf 7674728344649111994430) (lf 13221798021)) (node (lf 10847144912193109417990) (lf 819740898383806492) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1663171) (lf 1053952271081603136) (lf 1663171) (lf 1663171)) (node (lf 53332689952801) (lf 1130507972423172152) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 5436219409) (lf 3408225) (lf 5436219409) (lf 5436219409)) (node (lf 103915460010125) (lf 8633913990591875072044) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027399365) (lf 954875277631717452) (lf 14027399365) (lf 14027399365)) (node (lf 61030076833839) (lf 7674755336560062316552) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 13745439023113) (lf 1053944574500093963) (lf 13745439023113) (lf 13745439023113)) (node (lf 103916265447603) (lf 9150503893848021368884) (lf 103916265447603) (lf 103916265447603)) (node (lf 1827023) (lf 1117019159478976608) (lf 1827023) (lf 1827023)) (node (lf 7986798647) (lf 5903633724897170210836) (lf 7986798647) (lf 7986798647))) (node (node (lf 6375596059) (lf 102258876825624) (lf 6375596059) (lf 6375596059)) (node (lf 1414164371814629418) (lf 8486484158687564480566) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 16577716439) (lf 1130507970141470742) (lf 16577716439) (lf 16577716439)) (node (lf 3178765) (lf 6051252716781923729434) (lf 3178765) (lf 3178765)))) (node (node (node (lf 221195) (lf 3522875) (lf 221195) (lf 221195)) (node (lf 12416589989) (lf 1026906483658850332) (lf 12416589989) (lf 12416589989)) (node (lf 112713432342723) (lf 1117009263874179136) (lf 112713432342723) (lf 112713432342723)) (node (lf 15772442787) (lf 138002266128458) (lf 15772442787) (lf 15772442787))) (node (node (lf 5570256915) (lf 3391851) (lf 5570256915) (lf 5570256915)) (node (lf 7449600047) (lf 9150503889449974857772) (lf 7449600047) (lf 7449600047)) (node (lf 129206509478091) (lf 9150621000632472748108) (lf 129206509478091) (lf 129206509478091)) (node (lf 17114718383) (lf 8191020978444014092300) (lf 17114718383) (lf 17114718383))) (node (node (lf 85232590957989897477251082) (lf 1144031961552699403) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 34638441930791) (lf 8634103146174271488052) (lf 34638441930791) (lf 34638441930791)) (node (lf 14027432081) (lf 1130493675550572552) (lf 14027432081) (lf 14027432081)) (node (lf 136905708437688) (lf 6272631656766815633428) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 87046200935750735069642768) (lf 139646432968728) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 9224218816401005428890) (lf 900822184887844922) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 50033349713947) (lf 137999044902938) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211543) (lf 936833391868379162) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211553) (lf 792723701350400036) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 1144031961552699416) (lf 15235113123) (lf 15235113123)) (node (lf 96114251527134608856891422) (lf 954865382027067450) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 14832853149) (lf 1130525563267301412) (lf 14832853149) (lf 14832853149))) (node (node (lf 918828891648401540) (lf 3178833) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 102816082665643) (lf 1026906483659112476) (lf 102816082665643) (lf 102816082665643)) (node (lf 8412670172895966150788) (lf 1035953265466703936) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504007335) (lf 7674521149379438624776) (lf 15504007335) (lf 15504007335))) (node (node (lf 99516339626131) (lf 3449251) (lf 99516339626131) (lf 99516339626131)) (node (lf 1450159) (lf 819754092523339828) (lf 1450159) (lf 1450159)) (node (lf 114912724082885) (lf 8412697199984778100822) (lf 114912724082885) (lf 114912724082885)) (node (lf 1666396739890462770) (lf 6789122472035066576908) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 88521223397525) (lf 1144000075715018776) (lf 88521223397525) (lf 88521223397525)) (node (lf 135801968320663) (lf 954863182198341686) (lf 135801968320663) (lf 135801968320663)) (node (lf 186922681647172) (lf 1130500272888872972) (lf 186922681647172) (lf 186922681647172)) (node (lf 1148555360443678910) (lf 8781587009179482718228) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 2483200005) (lf 3260715) (lf 8781505956480817807402) (lf 2483200005)) (node (lf 12148056197) (lf 6641602571436743295004) (lf 12148056197) (lf 12148056197)) (node (lf 4362592305) (lf 9371972912422530613306) (lf 4362592305) (lf 4362592305)) (node (lf 105785658228184424395685918) (lf 1130514568553513002) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 1695919) (lf 3359067) (lf 1695919) (lf 1695919)) (node (lf 24741897609229) (lf 6863008545114027376684) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729796874309) (lf 9150539933640156676168) (lf 57729796874309) (lf 57729796874309)) (node (lf 1630361895557480490) (lf 7674674271766769500168) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 47832446984211) (lf 85766202163211) (lf 47832446984211) (lf 47832446984211)) (node (lf 12282388643) (lf 981883680853590068) (lf 12282388643) (lf 12282388643)) (node (lf 6376005711) (lf 1117012562409160794) (lf 6376005711) (lf 6376005711)) (node (lf 9224480056518695862450) (lf 792710507210866700) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 6936696433977169445004) (lf 1035926877187244056) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 66524279119897) (lf 918834385984782390) (lf 66524279119897) (lf 66524279119897)) (node (lf 1540295950055694358) (lf 1130507970007253012) (lf 1540295950055694358) (lf 1540295950055694358)) (node (lf 3318163) (lf 8191183113528157863958) (lf 3318163) (lf 3318163)))) (node (node (node (lf 319495) (lf 3359031) (lf 8191291221909447508030) (lf 319495)) (node (lf 12282355879) (lf 837755296893321244) (lf 12282355879) (lf 12282355879)) (node (lf 15235375299) (lf 963882476215304256) (lf 15235375299) (lf 15235375299)) (node (lf 6913040483) (lf 1130534360702631992) (lf 6913040483) (lf 6913040483))) (node (node (lf 14026940557) (lf 3375461) (lf 14026940557) (lf 14026940557)) (node (lf 846771849111306380) (lf 918828887084367916) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1663051) (lf 9150548943038434689100) (lf 1663051) (lf 1663051)) (node (lf 13503516619794991923246) (lf 5534689831825006821388) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 31337759301641) (lf 117653516058635) (lf 31337759301641) (lf 31337759301641)) (node (lf 103915996995733) (lf 8486457135990288580660) (lf 103915996995733) (lf 103915996995733)) (node (lf 44535523156041) (lf 1144050653250650208) (lf 44535523156041) (lf 44535523156041)) (node (lf 16712130775) (lf 6051225691885624573972) (lf 16712130775) (lf 16712130775))) (node (node (lf 1318945) (lf 1116994970222805016) (lf 1318945) (lf 1318945)) (node (lf 105016045559979) (lf 1026920777310273590) (lf 105016045559979) (lf 105016045559979)) (node (lf 14430150857) (lf 1130534358420930582) (lf 14430150857) (lf 14430150857)) (node (lf 3293453) (lf 7453205266386399789082) (lf 3293453) (lf 3293453)))) (node (node (node (lf 24740152582149) (lf 3277119) (lf 24740152582149) (lf 24740152582149)) (node (lf 828759099600830600) (lf 1144000075715313692) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 125907840311491) (lf 1026938369496236096) (lf 125907840311491) (lf 125907840311491)) (node (lf 1603338648727339076) (lf 138003608305758) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 14161191059) (lf 3539307) (lf 14161191059) (lf 14161191059)) (node (lf 16040468655) (lf 9150548925446248644652) (lf 16040468655) (lf 16040468655)) (node (lf 129206509461699) (lf 9372062994310682837068) (lf 129206509461699) (lf 129206509461699)) (node (lf 140203773485263) (lf 6272568601973985820684) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 120409073885339) (lf 126450683084811) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638307581975) (lf 9371999930721760002100) (lf 34638307581975) (lf 34638307581975)) (node (lf 5839167571) (lf 1130504670667014152) (lf 5839167571) (lf 5839167571)) (node (lf 2056379) (lf 7674593213570546450452) (lf 2056379) (lf 2056379))) (node (node (lf 10805805200) (lf 1117002666804314136) (lf 10805805200) (lf 10805805200)) (node (lf 12685107357) (lf 981886979388473402) (lf 12685107357) (lf 12685107357)) (node (lf 1558295504352788506) (lf 1130496975696117792) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326231) (lf 7010555469509138186272) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1335443) (lf 3326241) (lf 7010591501604692099110) (lf 1335443)) (node (lf 55528894341157) (lf 125351037239320) (lf 55528894341157) (lf 55528894341157)) (node (lf 105015911309487) (lf 963872581281824826) (lf 105015911309487) (lf 105015911309487)) (node (lf 995415378645057692) (lf 1103483074916057126) (lf 995415378645057692) (lf 995415378645057692))) (node (node (lf 253969) (lf 3293521) (lf 253969) (lf 253969)) (node (lf 102816082649251) (lf 9150611967044938924060) (lf 102816082649251) (lf 102816082649251)) (node (lf 15503794371) (lf 1053968763756265536) (lf 15503794371) (lf 15503794371)) (node (lf 16577781927) (lf 7231817306008113594376) (lf 16577781927) (lf 16577781927))) (node (node (lf 117108525670533) (lf 3187075) (lf 117108525670533) (lf 117108525670533)) (node (lf 1450129) (lf 9150404814656219037748) (lf 1450129) (lf 1450129)) (node (lf 112713566560397) (lf 1035945568885276758) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007251) (lf 720652913172807692) (lf 2007251) (lf 2007251))) (node (node (lf 86322065875085) (lf 954857684640038936) (lf 86322065875085) (lf 86322065875085)) (node (lf 9076626847213796245654) (lf 1026920777310011446) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832804051) (lf 1130517865075179532) (lf 14832804051) (lf 14832804051)) (node (lf 1040505) (lf 7010483406417541988374) (lf 1040505) (lf 1040505)))) (node (node (node (lf 10000343173) (lf 3457325) (lf 8781505959779352690736) (lf 10000343173)) (node (lf 125905692565637) (lf 810733699129049116) (lf 125905692565637) (lf 125905692565637)) (node (lf 4362477601) (lf 9372062984415078187066) (lf 4362477601) (lf 4362477601)) (node (lf 140202699612367) (lf 1130534359763107882) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 2214731789) (lf 3490139) (lf 2214731789) (lf 2214731789)) (node (lf 1351106279510409228) (lf 8633895976193365557292) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1477237857751474244) (lf 9371927884122838220872) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 129207851638955) (lf 7674701293364533772296) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 84023517546408279848181766) (lf 98960341893131) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 6863008549520194945170) (lf 1116991671687970868) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 7449862223) (lf 8634112174264247173210) (lf 7449862223) (lf 7449862223)) (node (lf 2007221) (lf 8191183108030599725068) (lf 2007221) (lf 2007221))) (node (node (lf 8117414155484147122316) (lf 100059853537304) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12416639157) (lf 9150539923744552026166) (lf 12416639157) (lf 12416639157)) (node (lf 1827031) (lf 1130534358286712852) (lf 1827031) (lf 1827031)) (node (lf 3547567) (lf 855766399552307222) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740205138888510980100) (lf 3178809) (lf 7674755369545411149892) (lf 9740205138888510980100)) (node (lf 127005875364007) (lf 8633913981795782049820) (lf 127005875364007) (lf 127005875364007)) (node (lf 46734412161093) (lf 1117004865827602496) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504023779) (lf 1130525565012131902) (lf 15504023779) (lf 15504023779))) (node (node (lf 11879587985) (lf 3506533) (lf 11879587985) (lf 11879587985)) (node (lf 3288719399) (lf 94564442964012) (lf 3288719399) (lf 3288719399)) (node (lf 58829979639883) (lf 9150566957436944203852) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943847) (lf 6124985642184786214924) (lf 16040943847) (lf 16040943847))) (node (node (lf 31338296188937) (lf 126450682822667) (lf 31338296188937) (lf 31338296188937)) (node (lf 101716973625493) (lf 981883681256456244) (lf 101716973625493) (lf 101716973625493)) (node (lf 12396576851988690042896) (lf 9150639029324633423974) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 17114783927) (lf 6051252713483388846100) (lf 17114783927) (lf 17114783927))) (node (node (lf 18143888220177) (lf 116553870213144) (lf 18143888220177) (lf 18143888220177)) (node (lf 103916399583387) (lf 1144014369366736950) (lf 103916399583387) (lf 103916399583387)) (node (lf 136353804878024) (lf 1130496975293464602) (lf 136353804878024) (lf 136353804878024)) (node (lf 3244303) (lf 6494019610548032061466) (lf 3244303) (lf 3244303)))) (node (node (node (lf 81000834017446539126980612) (lf 3178821) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101166882275464) (lf 9371846795140289593372) (lf 101166882275464) (lf 101166882275464)) (node (lf 112713432342661) (lf 1144031961552699456) (lf 112713432342661) (lf 112713432342661)) (node (lf 1603338648727093284) (lf 7231754255613330292744) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 12013756563) (lf 3309935) (lf 12013756563) (lf 12013756563)) (node (lf 12819226791) (lf 8634058105779951190060) (lf 12819226791) (lf 12819226791)) (node (lf 1053955576194228418) (lf 981901273442500692) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 16040730801) (lf 675616916899020812) (lf 16040730801) (lf 16040730801))) (node (node (lf 119859250954395) (lf 810733698323546136) (lf 119859250954395) (lf 119859250954395)) (node (lf 101717107957927) (lf 7527109351664846848054) (lf 101717107957927) (lf 101717107957927)) (node (lf 14430150867) (lf 1130517864806744072) (lf 14430150867) (lf 14430150867)) (node (lf 1810621) (lf 7674638249566820237332) (lf 1810621) (lf 1810621))) (node (node (lf 1335331) (lf 112156629106712) (lf 1335331) (lf 1335331)) (node (lf 851282596235411612) (lf 1053944574500143162) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 121510733373595) (lf 1130514567882424352) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162395) (lf 7453313356075991760928) (lf 3162395) (lf 3162395)))))))
set_option maxRecDepth 524288 in
private def p43783 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e43f687f3123e23f43f3882b022644fc01b8e2304ce384291ac2b7056a38441388e42a4671dd43bb922d1bca450c6e792351bfa060c8bf80f31b3636dc05e814f246548d68a18dcf018a054c919d23100a6016c3e187c5123e248441287e9227e388c0898d9b056e0ad470882631c85044e3ba8777245e36dc089818502fd48be3ba8777245d48c63ba8777005200ac6cd8db7245f03cc0cf8180a45b4584915c30305ea1c0a8c7c0d3231d48a63f489210f89489e6ef86af1bd1426e84d8d6aa44b1dd43b89223a1261c22910c5470171487e2a98646a43b44ac38151f78a7647da90dc7710eee0e14217521981a2470a90bc0f3225936b66d6814d1b8948568959213860a1c0a908cdff038a3742907c3850289478e8f18dc10386370a906cdf7038607146ef91431b91482e0589171106547fe48f88309b2347fc6c88d94a4131dd43b990d11c6d481e4888828a40b37246d88d732407053c09c5201818e03046b251ff85720ad470551fd903247ee48887c6a3bb015c8ee51f982a607b28fbd0d11c4947d602a80b1233605028f9c0b123e31f6c3d5c7ab23df210418751ed819e02c28f5c2e3061d47a64928864a3cf032c0638d6ca3cb32943cf8ca6a3bf477c3e851e3838a072c6ec51e1852220cc8efd1a5061536461598d90a18b00fc86251dd8056016a8edc0cb235d476649087d0a3af1e146a251d581ae474e0238092a3a30b8c8d751cf8522209c8e6c921106546668cc8828a397015c8de51b78a9e46da8e4c0b100fa471e3ed891f0f9d471606082b90615470e01e8092a29715048a551c18fbe02c28dfc1ff055d46f6102824aa2971dd43b9914a9c971a3472551b78eea1dc48db51bb803e0aba8dcd17f1bf146de2e8864aa36b17140a551b38e561c8c35051b181c207f28d7c0b10fb61eac420830aa35b43446f447b180aa031c0ab80b10fb61f7c3d587b10f861fc48d5c05b000a04e28d4c0cf0a7244ea8d3c7d1234b248442151a38a8202e28d0d19b0161465e8cb80b0a33f24443f8519d819610ec89d519b8fe2466648887dea32f1f8486181388f6f1edc4245195a1261c128c9c1cb039e374a8c8c06f00e2377a8c7c1a9226d217e02a834302a20eec09c885f231b247c3f6518b80aa00b406281532313016c89cc0b122721f0a402c8fd1009461e3bb8773041e0aba8c2c2fb0855433686683089caf055472b5155a2aa20928c1c18503e946060e58138a2ff06648b3517d88760c228bdc91f104945e64908800a2ef0b6410482aea2eb152c3235173816220048b8c9210fb945be381916d8eee1dc48b5c2f5085545a61cf82ff0855459e3bb877502fd45963bb87710851458e3d587c300b545863bb915f8ee210aa8aec24922b71fcc47e882aa2b304e402d91578fda455648f87c2a2a724843f45151807a42e28a7c7770ee645028a6c0cd1ce9452e28d8500a2931fd41028249228f1edc41648ef924623ba8a2c82d01621edc3f151438eee1dd489e514185f60aaa89fc205049144f607c8182a2770c2405888412273247c3ed5137808a024a89ac7750ee614ec899d0d11ce144c6059842ea25f02cc215512d8eee1dd40c1512b8eee1dc4894c3030855217637387968f7f1efc42e511da23a219248dc21104261cda3dec7bd1235449e0448530a24b059c0c8484d92462132890c73f224107ee07081faa2471d342d85121865a0d9288fc20d0049215e4928856a23b2494425511b8af2166288cc13506f524264848716a22f15bc3825115901a229e48b88a6a2271dc43a98796a223040407f87368f7317cc2d9c8b90f7222c42d9510f8ee21d4c3768796a21b1d4c45bc7390edd1fee3de87fa8f831f0445b85f0a21717cc1e89109917e235443651079146441649288b6a207059c1ea51018b62136c3ddc8b30be21eec45d50ff8be643f638b88bb122e242287dc5b1114622be49288aea1f31ddc1f583ed06760aa287bc34710a61ef44558598a1eb43bc39b50f3901a213e48b884ea1e315ec2f950ef803e008433850ed842e0bf415450eb8ea243a609a85b2a1cf0bec15350e585f20aa2871c61509ea14a2870c5770b2d437e00c8021092143761f583ef0412436e17d82a8a1b3082416382a6a1a7153c86950d78ba2172408150d586b203d4092509d889e4272869c5bf0c8543462a4844f0a09433e18590cd904a432e48f884087df1ddc1f74871923e21c2864c0b503ed431e25687610955431606c806aa18723f43f950c187e60cbc1b1420d8416083439b50bf8a9212aa85ec54b0a0942ee3a987570c8942e607090b789aa01aa85ac7010e120bdc859c553017142c607b8590a15f151432150ad9aae1d7469150ab8a6a1582854c0d903ed429e06c84d300d5230e48f88c2a14b03c409350a395ce0fd460150a195ca0fd4600509f8ee21dcc3bb8c3ca13b152427e509b9afa17b46c050998e7e08e4344508d8892423284bc5430986425622384aca127151432350918a86132c256508f81ba1344035508d8a2e422e2a084fca113150c26584aaa10f09041178024a10b1cb438f90838c3a0ff43c050818c3a1e0283fc2fd055541f610782a68d6b136c35a507b922a236649188d8a0f3136c2fb50778d3a41ba83ac10102f941ce2c18585004941c61938403079d41be10782f904c141b6311906b8af617c225fc559097d) (q (ReplayFast.packedGroup 6 0x8148f047e99c8638cc16e807101961fa47314831a286373c0e280cb00aa1dd43b9877711160abc04880b705b60bf42808e631cb601cc3f4c53d235d1f9e08691431c861dd43b98777030605fc8bf801f01e606146cd8db700da0304018807b0fa21f3c490891f108620c43f382af05b60c2a3f3cd9b00da390c3bd871b0e5e1c8c3b98e3305aa0b741488ae3040a080c7118e1104ca0e747278365157e0e9c559410da2861f9c3f4810c90b70bf438147e98ef61cbc39183a3073a095c8c3826505a2216a3f3c77b0e5e1c8c42d87e707460e7412b918710c91f9e3b987770fcd041e91687730eee3794083894f0fcf1fa43f3909e929f48b46f2810702190a4e41890cb061104363b987770525041e08383751bc248b46f282e102260db412b8ddd00ae043417e8df11bc20b843ba87710ee6253c21b8ca708261e2c6f690931bd6258c8d4494f9be21dd43b8909f0f1646546f6485b8ee21dcc3bb894e821b015c6ef9191040a473c89f4107a45a0dd408981071bca1dc43b98777230e043412d885b129f2b3c589840515c5216e6f08de50ef61c6c391877305a2099411a8de30ede37bc2188c99248e327a086cde11bca1dec3b98777021a0b441328de308620a4e3f48bfe821b1dc43b9877710b62b3a083cddd00ae0dd46f0922d1bca0b84089877b0eea1dcc3bb8b771bb2379c84f8c27159e253c5ff840908622e345f58de3105a20a41df88c912222ca44ea87b5106a0a4c6ef82af004607fc10482d901a607d40d480911b52140c608810d020e37a426c80169bcf2ddc6ec922d1bba0dd46f08de50226379c05d81fc9bcf1fa41b682e1219e2fae02b87730eee44fc12491bf1bbd2dde9168b771bba015c1ba8de11bca0b8408987750ee21dcc0e384350196258c6438ca7227618bc8db8dec96ef37746f2872f0e461dcc3bb8dc107460ddc3f48b8c96df20a4124486584ca0b421bac11306e9216e5898411157d1fa63b8877324821dc43b98beb080a2e8a1bac3750ee21dcc3d1831b16250dd63b9831b15c5044e08983748fcf10245c64375a13e1dcc3bb87a317fd0cae14a883510662444490882910860ca689f8409061d044e9168112850b0c941a2411382260cac6f2914324720a14721832904de38443d1924886530cac0898de5228648e43d1923e850b044c1958de52286373c158888b1c660a141948865124a212c15982b51b3648bc6db80e90fce0c941a283a5247e10ec8bf8dfc82270cac1948869122e216c432892510960ac41b6832716de450c8b28dcf111638cc14281131c462ddc72783750fd12dde13282691c220acc721411386da4594158888b1c6601c48a18dcf06e6393c08982b3056e390c6cd82751af203548a18dcf0eea1dcc3bb818322fe00846fe81c5231614cc05c850505ee396c29e8e6291171dcc3bb888a8227393c15887730eee38441a2827304de35e472181131b360ad47198b7184120ab2089c0c72462450c6e7922f1b6e03a40a791dd2452044a3f4d14306da45946e7805505621c6c39187730eee388c1bc83a516e23844133820704c635e4156876f1c8648c40ab8e33018e0ad402d8d9b0f8a48bc4908db70fd203a408983a7075632925b8d12d0e5e1dec38d83a504360d8c1b691650e461dcc0798db706862cf41d7876f16e92dbe1b6832b0ee21ddc2148de486571dc43b992410655222e15687ab803e44b2195c7ab08021cbc391877316de1014195888b228648f2445c2b10ee61ddc4454b6f8f56100415887730eee48e48a1888b9bbe222c0ff82ac86571dc43b9924b07864792194c72f0e461dcc19584010f560f541948327064a222c8a19239080a2dbc91f826507462e8a5b7c77b0e361cbc3b98b3d17460efc1b1488b85621dd43b987771bbe0ab4155801b0046082410780b3016e0b6c17882fd0a0a376c6ee8de11be237a415c8057049201cc29e8d8d105a025c4648507111613942218de70a4a1c123d5c401050a48ec9218b77080a2dbc5b8923704ca09bc6b58ddd1bc2014c063913f0f562092926c4bb005e017a5b8cb6f0e5e1c8c3b98b7105622dbc92683410e361cbc39587230ee6378415a8ba31b1a0e6c023825304b6090c64f876f1bde1a0c65286a7189e133c384524d8e361cbc3918773167a2e8c11c839b1932096c64f876f1bde491e3518ca496e3098c1cd8ba296df1dec38d872f0e561c8c3b98ddb24920d8c925839b04b61dbc6f78685248e2dbc5b886a316e9491e3b99246a4971dcc5d152498e361cac3b9868517460efc59e9247843e32625bbc71b0e561dc43b98beb248e376c92483bf16ed49263bd871b0e5e1cac3b8877306c62dde5bb8685043e3572923c4010e5e1c8c3b88773248e0e6c6f182631bc210c465352478ee21dcc1378de1194e0ad421a8d8d1bb2491606981fca4871dc43b99240a4771dc43b9923b248310442018ca6a477450c2009239080a48ea91fd1430e5e1c8c3b9923ca477450c39787230ee648ec91ec39d174548ee8a192390ee62e8c3b983c30f3e329291cc72f0e461dc43b98beb073a0f0c65392338f4e358a195c3d107a60cac1938325050a1f9e919922d0fcd48de13a82731bc20acc6ed41dd819a02c40ee855c8fcf0ac46f28d792286373c91a8d9b01a2470c91781991b6e37f40a691431b9e03448e181991bfa07149178db700aa) (ReplayFast.packedGroup 6 0x4344432928900de014c736927f23260b6c17b830106060bf47248e291cbe38ec0638205039a399c26f832b213d399e02980b1228a1f6c345891f212e1f0c733924d1ced464e93f854710ca39b4944806f00b21dc43bb86ff1c924ae471d929b039a464c72f921b085e0e4413f529b85ba031c3b887730dfa1a2c02992591c5208148de91451052137c4888835052949fe4328e6d00de014c73980c90a6a49fc16d82f70606392472f81cd257949fe4328e730ee21ddc2a8929b1c7649fc0e692bea4ff1dc43b986fd0d1621947368535019201bc02992591c520b9493f529b8ee61ddc15580b9063a1c2270bc0530ee61ddc5bb82af1c520824175929b1c2d2196432830325464b1c43285ed0eea1dcc86892b6a593031c05e8d96a56f0bdc16d80531c8a031c3758e6f212e399401784bb00be1f1e3e38911108a4ada963c86506064a8c43282f705b617b40e7806f0eea1dcc86880531cd639140648537257b02c43ed891f10824ade21b830e90cb17b43b88777256e21942a392bd258d21963bc87750ee61544432877125924ade2f692b70a8e1bfc95c92bd01724b167228e370ef61ddc07080d71bfe367416a9287856a4a1a95ec7750ee64b3295cc77b0ee61ddc15582af0172082495d52b78ef21dd43b992b705ce4ae42a6886590ca140295cc5ed039e01bc02987710ee639ac064853701621f7c48888290aa21bf43459259237a389295bc5ed039e01bc95b92b924114ade3b987771c6e2ddc15781ff256d4a260b49289258a0c0c95e8e5ea58b1dc43bb92bd257f10ac72f4849a3562324424830ea513059c0b4806f00a64afc962855525960b6c17b830305fa4a2471992791c8602f401482b5238e01ea965d2c50a8e1dd43b992cb259b4b0428052cb8ee24afc964c5ed0eee4b1e2158e5aa58b4afc962830325454b163b992c50eea1534280877910cb141422485310172035443252c5a57e17b43b887772252396a95ec06f0ef61dcc3bb83cb1c762ddc17e82ab25720abc7148e6d03fe082417592c5257a39ca962c0530ee21dcc0648535228a4b0e34585510df94b062b780b8a57f17b40b4806f0ef61dcc3bb83cb25422ddc17e82ab055e07fc10492b9256e4af62a180b90dfe4aee06b82d8a5731ddc3b982fd055e008c3ba854d0a094ade02987710ee639ac7128551019214dc17592b58dfa4ace3459144a5630bf4157529b816200b494d52899cbe39746cd85ed25114abe8eb8e5aa557375c9558e62a55b1ea464552ab81da0f2c0b852a9899215ca92bc78b24ad1f963f280b0987b0f2c3b887730eee30f2953cdd30bda3742952d2a505ce0ba492c8e62a54b2ddc719925924a144ce3ba877322654a8e3ba87731cbe43442f68e5aa54348242f68e3aa53f1e2c20e529d81624a6e3ed891f0f86017a94cc05302a604ea94bc107244e37c294ac6af09d14a4e3ba87710f1617b454a525185ce4942948d1fb113530f63578787187949663b8877324b14a3e17383cb002600540b884e105292ca60a98b28a51b0acc719528b8fb602c2944d14b1cb54a1e21a83cb15894a1692d82e11c654a0e05891af0fb6247c420924b1c660acc7085281a322377c93fc205228949f63ba87730a7646b28f8c0b1086a47c293dc3cb184949e63ba87730a7649de8688e5aa4eb49d417682ef1c4549d671682eb1cc549ce9219266a4e34344736526f85620c2a491c7c3124549b635084b0a4d71abc6135145a28a092a8ebc6af23ad49a629a80b0924712b425a805e920f248c4838716957f01ec55f882c96df24445b752438eea1dc43bb92430806102461452678eea1dc43bb8b9b191610445fb526180a64982932d1fb1089498e062806380a6018a930c02d00b5497e0a980c505be456270cce3f2352386292ec07100e648228b1c05322c5496e17382dd1c85496634e86fca4af1abc7365255805200ac6c9922f1b5d494e029802f097601728fbc7750ee647da928c2ef1c7d493e71983711c61492e21a830ea493396c1b88e50a48f193c2b1515980a646ac464882d049200440039158a357014c3e587f5235544d629f9134a333466412752438eea1dc43bb8bd5080a2e12920c8fd10ed458e8b187daa47f390c1bb8dcaa2e3005c05891710f5948f63f1828f1073232441c523b85ee1bf28d4c2092351220e4888882a4730bc470d52378ee61ddc16282aaa38f471c05852298fba02c28edc2f70e01474e07580e91bba450c6e351cf9c5e0f2c72151bf88e6421a8d4c7730eee0b041565195a3fa07b28c3c053017a01ec02e9165a3f61f4a865c7a5199137be2bd86230be5379e3118d4c9b5301c41474c9f8ef61dcc3bb8c1185b20b5c5f5c2f1055d2dde3b9877713a9219e49188669653014c06281c503da04e48cf88189627228443d87d895c720e455fc8c90fad2ace06a82cd23a5275610782f9055d258e46487b4929f006401e81c103011ef63de88aa9173248c45c48a58f523552418c7e301611fa66f291431b9d1f9e49188a482270c941a3410d864a0f42083c11306ea48b40839143021a373c3f38dfd038a0154721877b0ef21dd43b98777030605fc00f802101e607044188e330fd2253c73189630a6614f42828e5a92c70b7403891da929f1544432c0b91087035c38447e99c8638cc16e807101961dd43b980b70a0a396c3f483011c46))) (q (ReplayFast.packedGroup 6 0x154493a80b10fb6247c3e787c31042150c7398e750f1630a41e58e3925a646a415782ab0052385400d801f03fe0ac4930822300f60d040848185024a36ea734c3cb1c6b1e24614401592422222004c0090eea1dc400a928889b30bc405c40158a9e00260b2806f00a61dd43b980091b46136472f8e23039e434472d92ab24ea21dc05887db0fba247c49087c3111239a42208015258a12d471a52ab8ee21dcc17b86fd25ea1a2c7308e33097a0b9470b4da38eea1dcc29b853524e113660e6800902ca01bc02987750ee21ddc26c927501621f8447e88c71b4638a4716878b185218d41e5864f1c3637d494ac2f11c57037c05c4da38ee61dd4868806f039a014c05887dd124222240b287710eee368c94a92b3079630a471581cd00de05943ee892110020f2c0b880e725564b9e2e28146a5671f8447e88c70fba248444481cd02ca01bc9778e18a52b12d403781cd00a6110400a8e35a56612b26d1c7dd124220043ed891f0f8607340b2806f00a64b9c6d183cb02e2001402f4e2ba52a4bc26d1c7730eea43443ee89211112059403787711c324bb43c58cbf1812482427184c50a1238d2604c2f125e913660e6816500de014c3ba87710ee61ddc17b86fd21a21a2c97a84d91b4638a47158e1b097a0b9c1e580b1185230243ed84a3123e307444b86270ac5368e0e6816500de014c17580b10fba24844448e17097a39bc271850b1b46035405c4e1780a602c43ed891f0f86017c003914489b307340378053002613647148e2b097a386c70b82e701614bd63b9877725e70aac972c31d0171385e0b2806f0fb61f7448f8921112e2004923816d1bea061406f81f689b300540e6806f00a60bac8a2400982ca01bc02987750ee21dcc05b85331c2e397c0e790d10aa2396c93a887701621f6c3ee891f12421f3c4448e69001213648ebd1d71c6513663b9877709b20aac6cd82b10a1601fa734d29509c638cc28584d91b35385e299816500de014c3ba87710ee61ddc0e6855124ea02c43ee87e1124223f444488c721a2385c73492e525de0f2c94a8c2925e31e2c73652ef8aaa1de43ba877125da1e2c31a855909c6338490484d90a594bb67368e3b09c613642858da0a5cb014c0b285510a6601bc0e69275016239a43ee892110021f8447e88c725da385c25a87df122220a42208013002a05c41e592e50b5e12bc345824aa5cb073429980b70ee61ddc19592e91ba638ec15785c525c939a63ee8921106620040e6806f226638649478e68a5db07342998e2925da38b270bc7730eea43443f088fd118e1f744908889039a14cc0b292e71cd2385c976c78b0c9a18d270bc1cd0a6602dc0b2806f1c2d39a63ee8921111220040e68533016a059403791331c32138c1e585070a12142c0b78e691b4a0614975c0490129385e70b8e6d252a38ea974c78b0c714b9e3ed891f0f864b1293dc1650eea1ddc73c8e071c32193c93d52e5803e051a971c0b503f94b86058919b02754b763ba8771212639720b2c77502ca1dc496e8646a3c7058c3b887770386478c6fe8391085d4b7e3ba87730a094b760b2855325b7151438052d986ee1abc5c652d785e602e296ac7750ee2424c72352d39b3e136471c52d18aaa1c22967c4b90ab94b361809258a5971dd43b885330c8d4b1e02992b286570734037832aa56b014c3b8877325694b16029800900bd4afe2a285531ce94ade3ba87710c8d4a9e3ba87712537153c944c5bf0c9538663ef8911105238fc5bb8e2d080249d402987730eee38641788201055e092400f836d06ee05146eb527f8eea1dc490f523786ee456241ac2e105d6387221bc2fd25721c22195c0ed06ee47d20b2c7730eea434419584371cf201bc73681650176031c05e80c91c923684739916d1cbe136471d86af079620d4179916f8a8602e241ac0c71c9202f46d084d91c76028473c8e29040a0a5441a8911105245bc3468e76a2df028402991bc89b30bc491b4165865610dc736816522de397a0b2c32b086e39e40b28b77187a38ea0b2c32b086e39e429e806f039a014c17780b10fba24844198e2902ca38ec35783cb040a0a520b2c437065639e429e806f039a014c17780b102ca392417792bc82cb1f7449087ad0fb6247c3e7843700de014c3b9877705e248dc15582af1b420ac40ff802910ca01ec26c8165002d486e7318700a36b112406a85309ccf15043804e638a822dbe07180b890ef45bc73144378ee61dd4868843690cb00a403f44378bda21948da85ed243638dc43282db065639c489a81cf00de014c1e5878b16de0bcc72280c701621f8447e8877086e10625b7c32b0bda39c43c5921b1c6e0f2c43282db039e38941028b6f06da0ddc7334b6f80a610745b78874a4370cac89a806f039e219416d80530bda0bc472280c716ee389473882fb1cb61e2c84f868d1cdd427e05887e3119223fc36d4865a13e0cac2f6886524fe486c05c80e3258949fe2a1909ea43745bc72d48658bda219406380bd1c8a48dc6ce51b5a456396a8c9ce6b0ee21ddc6ff864f1865248e02987730eee2ddc1578e25004607fc10482ed1c2602c401687db228a247c3458922a13f0cac3804e67a36a4a9a432c32b0bda39c489a81cf00de014c3b887730eee2ddc1578e25003e07fc17680b10fbe2444414824906da051421792a706ee396a195c7750ee6) (q (ReplayFast.packedGroup 6 0x1ddc2a88b6f1c0337ac6d1d167030603cc614cc2901712dbe2a892cd0ee61dd437f8d9f0aa243443b882f70dfa1a2c5b782e700e2002402992a7017205946d180df01621f6c48f88971c02389473784bd1c2d380637f8d9f0012041c26d90ab0abe12f473b864f1c09367e00480c5017a03247008d9f22fe37aa71ac02b029e016a5b7c6ff00121dec3bc87750eee2dbc5bb8ddf22ce060c079855125ae30a606a80df038118c600487750ee61ddc6f286311c652dbe5b782f700121dc43b985510dfa1a2c97a92091c72386c71e80730a6a0bac25e92a702ca385a5b7c0bd01924b4a403c0090eea1dcc3bb8de91c6e18c68dd818282cb07440ea8dd3228637b2004c009243a45b4004cb6f02ca002406380bd019218c440387750ee21dcc61492dd1b3621dc72f914b255d30a65b7828302ca002406380bd019218c440387750ee230a492b9093235130a63ba80090eee05945b783cb019218c406380bd100e1dc461490930f1239e26a1c39b24e52dbe0b28009018e032431887750ee22dbc96a8e431c9a38bc7248b770f16387471a8e4b1a8538d600480c716de18c47178b7723652dbe00480bb16de307618b80b896df059400480c7017a03243188543100f1dd43b987771c8e397473a92d30796495c6138e730d5e39ac2a591d68c6318c437f8009018e059472192730c62151c37f80090192031c72c8e430796059405d80b9060238740628df9013e0284037805306da44fc938882c8c63002406480c70176391c194c2f702df154405c400980121c0c895832902ca1dd43b887730eee473c0b7913516de18c41e58c2718521b448498e788c6b10d45fb4631865205bc89a92cb1cbd05be1948533259a0ca429987750ee205bc93c92891cbd05be31a87750ee2424c3188165239e18d471a832924e60f2c3bb81650eea38a405680af00de014c1b6913f105a2fdc4648435100e380c0b780e1230518c68e783cb0eee05943ba877118520ca43188c1d24e61cbc39185c5074549c646481f5100e06140b7526b856a2b2a8e7c3290a66473c89a924d0a7a4b2c92c5267886a499a92cc7750ee649c2926c7750ee2490e3238e7896df0ca489a8b6f259639ca8e7c329001210dc904853b24fe38ea21bc533086d39667238e2f1c4f0bf495c432980121c0c8958e2706520024384854725990ca61948e2780121c0a6c9c1ff055a0ac48d7432996de49ac004806f00a6496492d80b10fb6247c3e18e270652388c10292c7212e39649268e60865301bc02980b10fba24844198801239e05943ba87710eee0f2c614817102de00440c2828f05620ad41598d9300a602c43ef891110521f6c48f88410651389e5b7926b00de014c004925924b602c43ef891110521f6c48f8841239e05947138e5d227e0db4921830ea4b315440049259086e38ca92cd25916de49ac2a891cf001201bc02982e101621f6c48f8841086e492c8d88df6a4d7073496e89229b27364c8ea8e08a4b3473c5b787730eee389c71c8e5d05d60bf415782ab039a07fc158926aa39f002438191cf16de0024723806f00a61dc43b987770a8e0c0c95c842f0dfa38bc1b6868b24b2387495b82e51c92073c44451cf80121c0c71acb6f0012391c2a38e4302ca1dd43b88777086e4adc8e78e351c9149b61e58377170949ae037805301621f7c488882902ca44ec124836d24852dbe2aa86358e12002600482f30c6a14cc8999259226a2dbc8ebc7750ee2191c73951338a661dd43b886471b4518d600482f30ee21ddc215863500120bcc5bb81651042496493691d7226649aa936cb6f1cb944ce92b9132a4d72dbc71c48218a9e15448f19239104246a492bc7750ee21ddc1e5878b185148e62a885431ce9478e2a18e38a26702e40718e748c6b002417991330c6a073471591e28c6b18d4004877705e6457a31ad133001218d496691d7254e397a8ebcb7702ca1dd43b8864723531dd43b987771c7639e486883cb24d639b231ac06f00a644cc00482f3254a02c45bb81650eea1dc43b991a90c6a38cc43b90d1255d46a689992cd001118d6899800905e638ac3f088fd118e18840048b7702ca1dd43b8877724f61e2c61486350796193c6fb51998eea1dc43bb8c29184a189c60e51338aa238562aa8700924707340e78e5e801345b40044889a33202c2111c2e5227d0026004822311124b7472f48898012088c72e80e302ca1dd43b8877311121bfc43b90d11cb602e417891d69113002411188218a863972111c00904464b2c3ba8773104244d473c853d24e120863ba877321a21bfc739853b1cd5088e95381cd0012059403787750ee21ddc1118821111238a47138e2d0f16038c61480b9079648e2444c1cd00de014c0048223104249d405887e111fa231c0b287750ee21dcc3bb90d11112248c1e58c2724ae30a2491c7730eea43440e6806f2266385490482f1124544ce7398e3b1c33038c26c4e1580de073441081650e561c8c3c592e90b5e385405c82f11c72386425a926c9c3305943ba8771099232fa70ac1630ef61de407180d501be4b4c70081bd03124a4a444c1cd00de014c05887dd12422224419880102ca39d470c913301c60f2c102928f09c605bc147850700f2061415880991b49208617b86ff25ea389c71c82eb040a4ad2111c1cd0012059403780530eea1dc43b98777016e) (ReplayFast.packedGroup 6 0x368e61392970e5e1c8c41083a3100e00243ba87711ae638cc70d8dc91c7e015c07683771b46153c32585af02821fcc47e882b04e2382c10082489b471dd43b88e3b25421e2c5ea4c2780120bdc7378821184e154495382f71c0a368a71ac37304ea393a700cdc706de37326d1c72f0e460e8c00487750eee35c46b48d79213649b2613c2f7001238d46b948219b46380494b8821184e036c60e4821a5c6368c70091b70a86208472d8e6d1ce20f2c3c591929043208472f8c3d1cf120863ba87730bda208473b8dfd10ee193c3578d349cef1dd43bb83cb24ae30943278e06984f00243ba87730eee35e46be8d8507961abc61391b7213538067008e7381be07f2734c5ed00121dd43b887771cd235e2700c2f700123804737cd6b1c6b036c0b74e018dfe0bdc6d1880723221dc43b985510dfa46dc3458e011c5239b47018e7300ae081429a80cd228938068db82f700123804702909a9c030bdc0048e01079635e4702c0db017138062e291989be339740668dfc9b7b00246b680cd1afd368e8db80091ae6377c71b8e331c7617b4397872304ea350a403c80705ce0b9471148079c0a38ca3f6ce2506de3942318c28f002208140b88e250bda38a2004c00924561ddc8af80098eea1dcc40392770012201c3f48de50eea1ddc0c180f31b6e053c3188da32462041c3b880730fda388c5bb8e3316de1abc43b8d931b3e074c9118e5e9b3f014c8c44d938a664b323f6c0730012201c3f48de50eea1ddc0c180f31b6e053c8b381850c62368c91891dd0f8a24843e887ed03a6071472f8dfd25ba45fc6cd850b00f91fb631888071c8600243f48de50eea1ddc0c180f31b6e053c6d191dd0f86247c3f687db05be01cc07380530ee202c409d85330a7616bc3258e5e900f1dcc3ba90d10012041c6cf880716ee42ac8a18e6f1b3e201c5bb90ab0eea1ddc0c180f30c62368c8a1925100a61dc46c98dd11b7238dc015814f00e2458c0588533226a4a247364d939b3e201c5bb90ab0eea1ddc0c180f30c62368c8a1925100a61dc40398d93016214cc29d853d2485364e004810716ee393402987db123e1f0c6c986af1c6a36c26c9c7db123e1f0c0298e351b7d201e00487750ee2201c94d8164900f18c46cf92751b261dd43bb818301e6368c8a191a91b3e49d43188d932286368c3ba87770306007c07380f3100e37c46de853b0a7a49326dec88b00e61dd43bb818301e6039c6d1914300a602c43ef89110fe238040398dbc9c03014c6e58db31c0238726f8c7750eee060c07980e72286452c73b4d93801237c48558de11bd23774039853d1b2637060e88165236e37026c9c0c70012014c3b9877701621f6c3ef891f1222210441491831b820ddc6c98248a307031c3b9877725ce007c93782ac9cb310d40f64e4d9cb2375a6f5ce451c5e1abc7264dbd8562014c8d748078ee61ddc05b82af100d367e6cf92cd1b3e37ac6cf87750ee2191c3188d9f236a450c8b38da30eea1ddc0c180f323660bf441a80531b7a386c92a8dc71b5e38a4038814f23ee46226dec6311b3e46d48a191671b461dd43bb818301e646cc17e8021106a460c8dc8dbd233546e62568dd389921c226dec20500e2014c34592c7237a14ec4168dd31b7a23241bb814f235546ce05c87090ef61de48d951839b62460c6e451b5906a00243ba87711bd24a2400480731bc2031c02981651bda49f495e51b381c2035c0e051a99c4a466e6e88db923070ddc0a791589bd700243ba87710c8e05926d1c0c5018e46e49644d9f8c6230a62a3870896df496c9428e2e8c63002408387750ee62dbc61488770c621abc93b4631985218c41788e3298532dbc3bc87750ee6367c6148b7705e6368c6f590ab0aaa140428291b525ad30a63ba877321a230a2899c021030530a65b792751b3e1dd439787230ee244cc8a18da307464a246144e7780a6375c71f8e2d03a20ddc8a48e7698530bc43bb91430012041c3b881651852452c90492591c4a37443c5837717220a2418a8ac2a2971dd43bb818301e6039c8a18009020e014c039853d0d5e386c6d88dc9029e0ddc09c87f311fa1f8405880c5017a37dc8bf8d94985300240b287750eee060c07980e72286014c71f8e791cee01c489a87f311fa1f8461480b0a2671dcc3bb90ab05e24bca614c0c5017a30a26d1c77b0ef21dd43bb8da2a157002494b4d9f8012041c3ba87732156367c5bb923923c61abc86885431cd537ae00481071bd637c473192269b3f0024855913302ca02dc5b787750ee61ddc93a914b2286060c00f80e701e60abc86888070a86367a8a5c5431bd544ce05b8009020e1dd43b987770a8a4afc2a58deb1cd6060c357801f055e38e2855cb6f1c29201e2998009020e014c403807101621f7c48887f11cee1abc7128dd11c0236e273bc0531bae36fc7008e2c900f14cc05b805300b2201c70d8dc900e60ddc058919b240939be0e88dd71ba239663578dc89c030ddc9014c299c0e45fc6d24b6f80121dec3bc87750eee0bdc61486ff05ee00243bd87790eea1ddc2a88e010aa2392c89987730ee20bdc2a886fd0d162dbc37f8d9f0012014c3978723254e4bd40b292730746450c6ee82eb2501392e18f92d69c0b0bac70d4b6f85ee00243bd87790eea1ddc5b78c299bca459c0c180f30aa230a25b7c6ff05ee00243bd87790eea)))) (q (q (ReplayFast.packedGroup 6 0x23243f187b5113e368c03584b508de0094073801703ba36ac01b8df283bb07740aa8e529b5f350c0e88df51b5e388470491d31b4b10cc42f4da38fc61fd4058813901d236ac0668dba9b431ddc6e38dc31b9a10cc1b78d9796f60a2455c476f8e561c6c34287230ede30a470d8df7241a372471c8e311c1638f41bb80cd086608048a28ba50d462e7a61ec4db187a350c31a4d8d89b618d26a1c37106ee388231ac635172930f66e38dc31b9a10cc1b78b949853015402b8dc6887f058c083914300121dcc3bb8d711afa35b46b482eb038e0ddc21f8d850d5e35cc17887ab055d10fe039805700121dcc3bb82f70dfe35fc6de853501621f7c4888829087e09440ff8205055e35ca21fc2f70ee21dcc961407780121dec3b8807716ee10fc6f28d6b1bbe30a46f0826d04ce48946f18ddb05a237b421882b30f122b9a614c43f00ee00241358d6a98130acc707443f80ee10fc0b28702970b34e43d18c80959f099c1684ac98a6a14f473a443f80ee00245648077001210fc567807704d62e125c6d14d1c0d2e165bb80091b0a30f46b94acf82ca01da564c26b1af110fe1358d7c83ef482c14a41658aa24b3203bc7750ee201dc0b2909324fe1c120b2c43f03ee37a403980770e0637b46f08ddd1bca1cbc39187710e1205941cd8de3170a10c41b78ba70c4a2e720b2cddd1bc2151c6f6927d02ca00246b5883504e6376c56480c122a23632564c20100ae1dc43b99145235e1a2c15986fd05fa377a21fc1f71bd201dc6f288351bc2376421f8de51bba041c39787231592137c93391b707452b2603980cb038e015c8f8443f80ee07dc6f08dd9019637940e38ddd00ae37a403988351bda49f48f841f783ee2b2421f4acb8402033c29a82df00ae1dc43b98c27228a1f6c345891f0dfa210417e928d06152b260048d79158f03640fe493b8086423a410c2b3235d10fe0fb80771cb61c0c7218dfd0196070c71182df00ae10fc727843b104249fc72f482180de1dd43b987770a7617b489d8bf7190e0ac4144907f1c6510fe711927f087d200617e86fc887f37f40e1806f1cbe14ec21f85471c4e00246bc8e430196015c16f8273250510fe6fe8e431cbe17b43ba8e5d0c9e10fc64046358ee220842028bba83ef01dc0fb87028c63015c125462f8ef61dcc3bb91770555155e2a28704851f1e8453b41f780ee1dec3b9877703ee0bf415582af04120b6414780d30c5d0a3e0fb877705fa1dcc15582b100ee20d40e6806f051e38947228dff00ae10d4065843722750a3e03b81f70ef61dcc17e877705560abc10482d9056220d40e6806f001210dc1478553017203442ab8d74851f20d40e6806f051e155c068862f985202e22abc0091ae235b48f38057086a44ea147c0090eea1dc43bb8d751bf2392406885ed0172151c723864f190230942028d3883ef01dc41a81cd00de1dd43b881f71c4a38dc02b8205079618d41479223001235f401e83cb1c4a015c7228835039a01bc736855712421f743178e6b001242e46be462f819e14dc0584557801235f406c806f100220cc31882b12386463c0c28c091b710a3e71b8e45001235f43bd87790eea1dc43bb82d51b3a0ad40608acb051e2b4c41989210fba02c43178e6d212639ac2968ac90aae143c56384c71cc918d671b83cb1c8a1dd43b88dff086a487c3ba877717ee1dc46018e6d0c4a2fe20fbc0770eea1dc46a18635212607dc6cb893b22a21dd43b89093001239a46c0493b879601dc41a81cd00de1dec3ba87730eee0b546d08b8d056a0304565893b159e17b426f8e290162081491e4da180121dd43bb909b24d635926cbc3cb0eea1dc484980090ef61ddc6ba8e490bda2e1413982d11c1a2b2c15b91511b2d07de07087750ee2424c41a81cd00121dec6b98e2f1c3638ec02b853b0bda2e140fb803d00d609cc168856b012d07de0048d7301c201bc6ca80c101621f6c3ee891f12421f3c40081f7018201bc0c2816d04e600146c8807a8c6b350c2a387750ee2191c31a4a5b8fc202c231ac0770c6a296c6c7c03d01ba42da52dc77b0ef21ddc16a81bd1b460f2c52d8d8f0bda380c9438da09b1f1dd43bb8bf7159610d415a8d8e94b71dd43bb8df91b2e39240c485ed14b5368e3ba8e2f1b2a37dc71d8189086a17b4535463580121dd43bb8d731aea35b484d83cb0c69350e03b8708984f14d48f64c0981d605aa5c6c77b05aa1dd43bb8d971b4217b45658d9104e62e1639787231a8520863ba87730eee2e345c284db16fd01de410807705e21c045e8c0e322dd250e07189238a8a02e2410c0770aa230223f9d1c700fd01de03b87f31b8237923f9c1cd0396248c8db8dce80ef201c8c880090e5e1c8c41083a3184e4a5c6d180771af2396c71188771b9e1abc71a80ed00ae1dd43b8877317a24a8c2a7864b0b5e45240a040778e5e1c8c1d188070eea1dc43b98777079601dc7128dd11ce2015c10280ed06ee2e445c6878b0d9639b4128854f0c9620b42d788c90fea050203bc72f0e460e8c40383cb1cde036c03b8e7706ee30f46eb407787961dd43b887730eee250c5c28b8d09be17b472686af09c203b47168e790a9e081432585af065605043f987f111fa24443d988371006005c147816b004e01dc158818501263692526ca4d0812295a73bcc3d1c5939be00487730eee35c46b492d91b09) (q (ReplayFast.packedGroup 6 0x1cbc391877700ee058c8a181dd04960e7408380371afa396c7228e511ba249242188b7b02ca2ddc71b8289159e13720b2c72f0e4601dc8a1824b073a07743bb80371ba249247228e5b1ca210c45bd805505c2058c0838e2502ca37fc8bf8d9d018202c471b885b0c5d059601b81dd1c8a092c712872f0e4601dc8a1839d0ee237449248e5b1ca210c45d3877716f625140e8805505c2058c08380cb016238dc44582b1233a1b4421b8e70816344fc14490cc806f01dc0b18107006e02c45bb8e330d5e059443b40b180ee02c48bf80371b36459c0cb8db70062058c3f4805503ba390c1258e4f0eea1ddc0c1801f030a01cc3b98e2306e60dd4719841390b60aba1bac2df018244fc15a8abe806f02c403b9167032e45fc03981630e5e1c8c8a1824b073a041c0ee877b0fa249cc26f84db06ea2ddc5b782d5082601540e8843f04ce364426e83711c1e36d46cc803701821fca26ec7710eee2ae455b8405158510fe03b914303ba092c058917f22ce065c0b1872f0e460e74083927309be136c1ba8b7716de104c3e880d90ef239046f5837106021ed405c85470a59104e3bd8b7705aa01cc3b887771b9a372c6d38d8b1b9210c401880c1056a1f845738ac508261fca1bac07702c61cbc391914304960e7408381dd01621f443ba8777030600648bf87790ede1ed485c852c816301cc03b81630e5e1c8c8a1824b073a041c0ee863501621fa46fe8e4f1c8601540e283751c462ddc1338b6f1c66384435782b310ee364c8ce43758876058c3f481c500aa01cc08387750eee0dcc16f8b9b16f6137c8ce82b10512222c71940b180ee0774125863500e6058c397872322860e74083927309be0dd45bb826716de10fc89681d116de058c397872322860e7408380e701e613740588dfb1be636ac218837110bd02c60e88055019610d4058913b06e2302492744dd83a237e47208e0d1b660dc46d2443f80e6450c6e18dcb0fba10d43f0437580ee1cbc391914304960e740ee8635087e1382058c777019610d489d80b116f61f7c14489111b621fc41ba443fa286058c083843f129e1dec3bc871b0eea1cbc395877722ce060c00f80f303820d94068809104861a0c23e806a8497077403b91430012092c6be8e5b1c8a37441368273106a01547128e1306ee0804124882d11921f5c26e917f22ce36740c2806d01820ae4019807a89bb01dc0ee824b001235f41368e2504e6384c1008e5b106a450c6e8805506ee0924412891f10821cbc39183a31c8a058c08387771bfe032c21a8b7b06120a24158888b1c6d092e31a826d04e62b1c8a18c290c6a058c27087e91c4637f47218e611c220714065912d04020b7c0398163020e008407380f31b6e00dc3ed9145049613743f147db80e61a2c34688770aa242445658e5c89c3450c3978723074601cc0b1810724e6137c2709143185220d43ee87750eee060c07380f30fb637d46f98dab06ee080401b82490fc7005c4b1882c8fb71dd43bb818301e6459c0c281d1106a450c61487e3019610d4058913b0fb60ac448f888b102a07b40a68dad056636c23f1cc291c3a36cc706923f040245741ba47dda286370c6e58dc5038e032c21a913b05620acc4458dc88c6b00246bc8d750fa20b8431a47d180e6459c0cb818522fe450c00487750ee235d46b492011aca359c170805503a200c43f1807b0fa224843ee8c27016235fc29d90931b011f8e00482b1056a222c6b947e196ee1dcc4b081651c9918d68a180091aea479c6b48d6d03a210d490b8d6701d2053400491431ad2015403987750ee2459c0c281ed1032206c48888fd0fe21f8409d80b10b5e14cc29d864b1b010dd6074814d0271077603b816303ba0dd413581dd16ee00246be8d7302ca1abc6c243438042125a0eec0772286058c004877b0e361dd439787230eee0e8c0ee917f22ce060c0cb801f0fda201c31a87e91af2388c6cd8db71c6609d413892351c9e0d947088c9f06e60d0a31ac7750eee060c00f87ed01ce00648b3819701be45fc0b1810722862b2431a832921721dbc3bc852d0fc6365c7288dd102a236e21a1c34315592b2613a86348fdb1dcc3bb8bea8fc730a43bc852d1b2e38dc7388dd11cd6367403881d1027214e406191a08f6b3634939476f9a86380231ad27300121de46b88d7d1ad235cc1bb84db0d5e18d46c286ff0a59077603b91431852058c083800903ba1fa46bc8e5b1c4637f40e282751c9e0dcc3b780731c46201c719913f0d5e20b443b88c90dfe1f8c72e8df124d1077603b81dd0edf0c6c445443f987a49ca0eec077087e09d43da827101b607744a790b683bb1dec93a807702c6450c39787230746041c0ee82d7245e1dbc9088dff1ca2384c6e887ed1b7210cc074885e8edf01cc7268ac9171a1dbc3578e571c0d253e01f877b0ef21dd43bb894e9b2f49cc72684db1b2e18d25c6cc2900e6393456481d11b461abc6df8b8d01d236826d1c1d11c3637dc71f8e391c7a0ddc066868d1111368661480731c9a2b2405887df12221fc409c8d9786ee386c3578e2c8f6b01dc21f80db0dfe09d4138831b1116077603b816322861cbc39183a3020e1ddc40381dd1bfe38dc72887ed0866365a0eec72b0e5e086493991431852058c083877900e6137c27084db0ede36840e88d430c6a14b4294922f007a36bc102913f105a) (ReplayFast.packedGroup 6 0x47a44054e6f853a1b0a736c29d07d139ae44988bc9cd30c941ea4e6584120aa2730c07300e225da72ec79107d5396e43688bf1cad25de32c86b692bf25dc3d4895e9caf15e42fb4e5185f60f942174e4f8eba1e72726c0730a7a2352724c0d30171391e3bf85289c8b18543074e43888e13142554e418a9e172430186429c7f03844914e3da31a1f3a71dc2e1086a105271cc02f018e38de25d805e9c6b199c3604e3385c210d4418841d082938c678e850f201538be01e80949c5b03e40a2463b8c7638a62c386089c4f03e40bd4e258c0641d2711c75d0f2d38761b881389c371cdc10680250cc6090a709c435038e1ed2708c1d106ee04e2707c5c10291383606180350a1e01fa38dc66f0e35382e01080f501ee12cc704c6930d321cda703c6710e6d380e30d87809c031d7c3ca4dff88a6114439b4dfd87f60d8a0fbc07105ce0f2c0fb4dfba2aa18c26fcc543095937de26484b09beb13242554df391f237c645d85f09bdb06e415d4deb8dda1e526f4c4330f69379644a88529bc7080493091550491378619683629bbf13340354ddd8a9e12ca6edc53711a9376617a84269baf00a425c850f00ba37468b2807c9b9b1bdc3ca4dcb8f2619226e4c6610d05371e37086c49b7f10ac21683f71b7d2dbe172820500e2015c5b74dc58cae19f26e1c0b70ae537062f581709b7f0cd41f74dbd85ea250a6dcc127025e03d41b14db78dc602e26dac0f1029136ce02784909b6317146d7c147004212aa40bc1ef00fa476440b4dad955a12526d5c37310ed369e16f868d0dad369618190b29b47153c2e884b09b4319843634d9b8fd61f4a6ccc5bf1b2f153c2554d93864a0f3a6c8c50f00f92afe15a8abe9b1b150c2554d8b8a8615ca6c2c6ef0171360e2df84aa9b03111c2484d7f8046124a6bec7390f0135ee16f868d219e18c26bcc86f0e2d2dbe418914710722dba6bbc8c90db135d61b68426987b30f42134d738b82052a6b8c44709652dbe1248b6f052935be2d7868b096535b61e4816a9ad718643c04d69841a090a6b3d1fb00bd35962a890949a871ecc4254c3d86061e5226fc8d509bd30a63ae879482df0c0c0b74c278ad61c22604c793060610b25f5c30301712e3645a888c96df0db4571c3c9084d2b3e8fd80628f7f1efc38b4acb81ae149404b4ac9888e125255fc07b15c60a42149c0710566080c14941b1a2ae016a0d7c1af03621e02556c44d08961cda4b1c1cf11a9258602d915710ed253e42b884a8fa30b7415982030fa124960708572924315e422f8596923f054c43b43a18b8a12aa1ccc3990e520e82058c05701610a4e16e82928fe701b43f9491780ae4512444c0571111244601f90b6921f07148c5424b80ae092a486c0c9259d242e29b924692130b8492549058a7e4ba2195c2eb0655240e036918692031ddc86e48ff838a4a6247ec1c524bd2196036886480bf014c02f405b80a6016a030c05300c10176029805c82d701bc0b5424980ae092203fc06d00fd0a46038829082db01bc0b6417180de05c203dc06d00f5139603984e4849b015c126425180ae0942127c057049d050602a81408277015409d413d80aa04f209fc055027d04e602a813889c701cc27144e780e6139a03ec06d00f902060368080852b01c414a44e980e613a221bc771086d23e648b890891cb245c47248b3922e22ca46dc91711b51ebe48887ae90c3244443047eb92221faa46ac91f2515221e48f88f890fb247c443486f90fa21ba42ac87d10a9204e43e88128ffb21f43fe48d391aa234a45fc8d5117d22d646a88b491572354455489591aa2252442c8d51109204646a881091e7240c47948e79206239a449c9031125237648188dc8f6724943d948ed924a23b2471c92511c521ee43d890091d721ec47548cb90f6232a450c87b1141232646488fe91d3232447448239192208a463c8fd118d218e47e8862903723f440d47ad92421eb2440c92111011c5e4878716911b243438b487992161c5a3d9c9050e2d005e3d980168f5f1ebc00b47ad8f5a005a3dac0c500a61ed2111c057044521de076805523011dbe0e1876e90bb1dc442e485f80964352342c73b0d090d9e39f836686d31cfc1b446c38ee61b0a3cec7710f391e6e3b8879a8f2f1dc43cb43eb8eee0faa3cac7710f291e663b887988c171dd430546c78ee61b1a306c7750c19183e3ba860e8c131dd430446838e761a0a344c73b0d111a1e39d86868b5b1cf42d646c58ee61b12360c7730d810d9639f836486d71cfc1b543638e7e0d8a1f8c77707e10fb63bb83ec87d31ddc1f446118eea184203bc4d700ed20fe39f90c0906b113c85f48338086429a004c0091b0120b60048d7c905300246bd4825801235da403c0091ae91ffe0048d728fe300246b847ed801235ba3f4c0091ad91f860048d688fbf00246b547dd8012360a3edc30324411f4603891e085270a4c14847b5a32a016a3b7c06f01d6061c0b5471b8cda0092368c0f1028918d642881b9920620fa0dbc1b90efe06da317c62f0312061c775462f9e3a062c7b4430d85c2032c18644e1a34a20ca186c4350619137e44b856089bb0b84186443f8c8e19242c3860e886f1b843cd441d919221e21bac0c702ae4562125c2eb039a0f2c89f841d1052244443a41dd90f622320b2c56b0a51041e48f87fe80ef45b401bc0090ef6))) (q (q (ReplayFast.packedGroup 6 0x452a9bbc66d09e61b026f4c1c71bd14dd61038260a6e70a741685371858a4dbe0248092a6db1cf439c85e8a6d718642d653698af2165a9b3c7610bcd205e0188816a6cb07bc40f88a10ac14d8e0c2920aa6c317ac321535f8c0a05f286cc3d721b14d760e280cb23654d6e1b69192a6b31e9c187535784de1a129aac6150a594d4e0c680bf00f91fae3f58802902f063440b4d9b806202fc6cd53518e6216b29a7c619090e16b43988682a69b18642bf85aca6970ddc47e5349857201fa9a3c1531f8d1fde31988cb0fed4d161449070a6870fdc0be5341915a21541a6533f818e0b7c46a91b30f86001402d533d840a245a99dc21f069a4ce693c867ea3971a3497d482d85ca472a03bc07710593a0e767850d1d054cde3d989128f7b1ef43b553358cbe1a12840c73f210148de1759236a66700a48c44d9b831a366a998d18d02714cbe39d8780a65b13d4360532b812214c2994c20126014c9e1fb842aa44b072c9125325843e19fa6cdc07d1b3604528c1c3c323054c461fb9310a64700bc02e8469264322043e2531f8cae19da98ec10f0b394c6e93087c3048e23528a6cd4306893e768a6918a9ea322042334e8582aa3a12749c14d1d253d3e7a7815f02a605647a84f4f9f3a3d8c0ab8f4e9f3b053c0ae8f9ca63309448ad8140a62f3a5c0a68e8aa62b16a43c0531382a6400a746ce991d56053474653118c2e05dc0dd530f909a0d1a986c15302b23d4a985c3f30f0142061fd9080a613185c3c05307a4ae044a8a5c23d22960d8a982c74d171a448a981c10f230d38ee0e38e3aa6030b7c48b52ff855e0aa419a92fd87ea0faa97dc20105da18c26b3cd6711354be601e80d100d54bde2a884aca5eb112427e52f38ebe1e5a978c60303054bbe049809725db0fdc84052e98bda05c294fc1d505de4a7a972c1cb01da0502970c05503a620c296ec58925b3115c39b52d58c0a4272969c2e504a1173607e85cd02914b3e0e88140a59b1854276863aa5971cdc964c54d0d72115c27f4b5591e61ac2543c8f311792916476884a940f051c1d149b589ae1ac24cdc99b136a263c0878a86936b04240888a06933726d4522810b16a926064cd8079130143fe193816721fd4a5e03c9296a58f1b9c962c75b0f294b0e2bf92bf8eca1cda95ec4630b3a22a445688dd10aa19f43898348a573118c95bc6590ced4ad6386870f21ed4ace2c391770c114abe23086a90ced4aae27a852ea54f197c34152a58d4a195c33b85112547225446f515d8d0a1a0c027915ca28b213c46d9145068d45b632c916d0d614a86199811b06d14a6e32c88d711da1ac294cc3fd01220b52242c473090a009294bc195222a166a1a1c01906854a4e024809aa51f406c81186af20554a3632c928b8cf245368a688e09bf737ec02f485d8eb621727e2c4010f2d3bf63ab88b69df33f1477e85091df13f16285850d1f89410e3aa88b6a05b410c7de837320594a26082859aa50f1194942c88d250722ac2cb52819156223293fc61d0a5949f63ae86429eb33d8c7ac81891dc949ee33c927991ba214293bc32302120d1a93ac323068d427e29e909ea3df39348f752739ebe062476e52718cb219e2937c4db0d6149b632c82890d6549ae26d85f0a2331d4488c52698cb20a24933c4db0d6d497e2bc925b821e43da92cc34724af215445652558c421e62928c8f310d5490e46e86769fcb0a240b38fe4a14f15e485388689ecb161c31e86109eb73d6c9218f6503163c627eac86710b13d6e7ad8fd4a49f161c307524d805201748b28864a4930d1c4a7837aa48f1b843824f5b9eb606347845243830e0624773523f8eba1e6291ed157027148e638587110b6148d610a82170e6d48c639b821707dd48ae03882dd1061489e8af83fd0129489607691b2a44713fc282861523014876039853b11a9484617581d52381483606a82c5012d482e1f2817aa4131544258520585e20b04901c209054d4806020806aa16f161c85b51f78cb219f28f8c50b0a123ba28f6c0e101a63bb28f3c5bf08a61e5434984aca3c707f473980e10e1147862f684e2a3bf012c09551dd89b63c2a8ebc69d04c1474e05981fca39f20143ea807c82d7072c076816aa38f4a442af51c3a2ca01ea8dec6af0db146ee17d80b8a37303a40768ed8a36f03fc0c151b58f5a1f128d9c05525c146a60278024a34b19a43b18736a343022c16a44e185ba0c242708da885230b7410182b3052146768ef807ea33716fc8ccc54f096145de2a49176a32b0cb41fd8364a3270f9417d8426a3230f94873518f81aa025a8c5c6570cf1461e2bb8598a3071d6445b51818b0e182a097c0f302f504a60978019025145fe17d842ca2ef113c256516d8cee458e46d88f0893342e4289448f891e007424c515f81ae025a8aec44909214546191914d90aa0d128a5c7330d0d452645e88930a2545163898676a2871f9c46c86770e22165a89fc5810b590f4e20283d2a277229c2ce444b8e621a14341804f0896124289ac32d06cd20ee476883aa1bb121c34350d5a23a044a866c6610d81430630a84f50c1142fe30b90b6a17323b444750b782ee182a859c06f00e6395c2bc90ab9176429e4538598a137047c2d650958cca198c01250938b021822848c31525c9423e1fa87809ed304841b44e798222064a73bc3d90f0139d611c83629ce3) (ReplayFast.packedGroup 6 0x519e18d82d4a8cb0c0c38251a1a122468405c54638f521e844b4508f8eee423aa30c7710eba1cdaa2fc1e903c2287aa2ec31b0e09516e08c8024a8b318b42f854578a0a150429853c1804a04949e053eba7d629ba4c9c1e91325515601085049a2f189c68b509b8c32122484d545391e2236c95b42c385864342a28c7770f02513e39c9448a78b44241ea4d139a261e8c9e24d1398e21e9c6895233a7ca4fca8f2d1e50f4648caa24d449289b1e943d3944b8f3e3252a24d4490f461ea46ab544999521e8464947858f0a17c2a23cca50f52354a9e6d4470f4e4f32a23cb790f462cfaa21d443288b1e943d38b38a8872dac3d48b3ea883007c01082af016e1412a1fc021287b0074095543b820a0d1a2b6c56d017150e622b8504a86b1084a1a543781c206f2a1ac75f0f3950ce88e8d92a86322ac46f542b8a9a0bf4a15542f950e17daa16c45708921a0a42dc2f110b550ae15780230a0950a623e92a6a84f0e7407c817ca84b245442687e7068e1c542cc5107a0da441c8c35423a5ba1412a10c2350d11507e11a82d8a83b1ce43bb873725fa1d642164cf98c4a189c67c541b8222043c4cb5419a1621cdaa0bc025067a50562c58736a8271d4c6f554118af2395c8838596a81f4f646f5540d8c5a347aa02c79f14ed4f7e088810f13092336329910511994f6638c8780a10b153438242c385864f6430a9084a7b313c427693df01220ff40ba9405055e009417893d8a817502c3d187a91a99502e64e87a11919300e60187a117f150263d18b6ca80f39a488e8284a80b0824a01d09105b14f7e30a8177210b421430553d5a7aa4f763d187a91a154f5663382c78f4231c2161c2c727aa1854305858f0e621c7c8c082c28c0f23e447886b685871854278877527ba181c01282090f020b0c9ef53dd8eea185427684f10f020b0c16593dd0ad612aaa00cc7f27ff1e8463a53fda7c24fee5b687a316714fe623190e0a7eb15bc8dd4f87914a3e1a9efc7090a2e1a1a452c7a311493e1e7c38c90a7bb14c43828c2705fa125400d82aea7af2cf43d48b68a7ab18549e9c60b0e3e1dd484753d1874e49d27c3c7a1194d389e1d592748c0f122c11f8686882723e447842c788264f4430a877527a6181c39d878105860b1c38485170d11181e27693dd2376185427884d70c0e4fd49fc85170506058c71389d527aa4f7c9eb856b1f0e4fec6a6879f1a954fee32c86b711ee21bc7348c330f3e30c27c3cd07153235546a48c2f198a32440888463080a3e1a9fcd3df0a6212549fbc31b184d4fd627693dd2376181c30a87750f321c643ae878105861c242b585dea7e734243d38c66a7e3331c3d38c48a7df1e9c648460789da4f748dd93db0c0d4f8e3d18c668c0f1dd430a860709da1ce43c082c327c61d544008702a7ab2c9c5b28b690cb21adc47b886f07aa0c841938b1d07461d7c3ac93d4a7db043c088898ca7d7078c4f353e9a68216729f3c1e903214f963d487a518dd4f163cf8c6e88274f4c4ea93dd278a4f4430a87750ad6104c38c878105860b1c9f285df0eba1ea43d087a519514f963b68278a7c31ea43d08b408827181c3ba93e308261df49f044138bbe1dd43c0871d13aa4acc20986ff0d41104e16c8209082525fe0f5897ea7c71ce43c093e1a46a0b0c20953df803205ea9eec0b3055e007c0bd53db8ea61e629ebc0f302594f1627693c501714f4e9e8861509da13c41fa817905364f4c01293d701c64f6611982d88fe714fc3f953d78a62013c18c82d8a7a3146c9e853d596d61e7c5b653d3852e02e29e8c2c50e114f3e2cc83a50e2a0d1a9e6c79f16814bbe3bb92eea3cf170c8f34abf81822afa0fbc1cd03ed37a60af8de8902f02fc40b52a588c24a92908c057242145f6065917c9c171544705437585be0dd2488c0dd12214e8639993a0a69300cc9a452e9839e4ba2955c61525554b0e39e92c29b23030c6c853cb85ea38aa70ec1d11c39375e0618dd692170334485490981962422482c1d51209240e0148902a757184c9d5537d8a6a4df29b8c0d526e14d4e0189352a657187499553c981f24b9a8ebc30123ad489e06b9226a16f185c85b4865817a21928d6c06f0ee61dd403991aca7470cbc9d150d985f64362876c6bb21d941f617c907ca77f4ecc9df8096a78f0aa49e2c2fd05e21c1a9e1c50109fe16049e0c4490b594efe00d801d055202dc27f53bd8ca207ba9ddc54909fd4ee6305873507dd4ed69da8097013602d49d58500a76f01bc0388e68a76b0074022913f0a054ece05980b50552008c27f53b18aa60bf405c53af8a9e16fc72153ad8e520fa215ec21f05794eae0bb9382a7530cd41cd53a78f5224fa9d2c40125e54e8e1f983e8a7430fac1f883f521d94e7e3308684a73b0cbc1f983eaa737035c04c539985660c329cbc15700c14e562a987930c8d4b4e10292d2a72718f48c049ab87720ed44d5539188ca47da9c7c3ef058224029c6d38d165e0edc4ed538d876a0ee44d7538b968e32cc0888a7ca38700a48e152f182024bc29c4c0d11b494e1e10082eb049138be0688e2ea14b00fc8525385960a119457853838b02182a9c0c66b00494dfe2238d8ca6fb110c28484e2a1cb083c872537b85d60dbc44451c3817a470c02d53798202181c0c14469807612dc33a84689c0310ac7008426a41f03e4907514b87f2)) (q (ReplayFast.packedGroup 6 0x476c8fb551b84aa19ac10c54e1aa2a510c3d394f528921e94963946d15be323ca708b9caa331e9459c551788b204142d655158586184ca89c73d211d54466ab948d1a9d543e3098581009e543602585aca9bf1ce43bb83350eb21cda15fd4df057d542e3d395098f523422a83c33507e1541618d82d8a29b0c8c8a655038af25402941d283256d540623192b925074a0c46f54ff88ca4b2aa7ec57929f715dc68d54f99a9653de3d48c9aa24f187489354f58f4a1e9c64654f388ca5042a5bc89311e64e44a5b851285870b0c86854f1a55a34e2a77c10f0b3153b62bc84630b2d4bb63bb92eca9d7013c24a514388ca450a70ac4651c2a22a42cb4b058ad64caa3c2c7a115f62af4582857906461d2c32c887911f223cc45d87850d6153a6a1688430a09534ea698ae6a9cf2b0c57c8135134d539618d9084a9c7042c4dd54e1843e1a8c19183ab1f39537e93c94aca9bb1e9c3d28adea9b70a0c4bb54d98f4e3272a6bc7a918c14b2e08892cb23ed53560878e66a9a71ea458554d18eae5242a67c6771ccf399c46f54cda582458e32c821f0d62458c15f42c385864f4c30a94c30dde13b4a6054c58cba5312a65c26f0e1153263a783231a864f42a63c323298b1d3c3d94b5596aa389aa61c7770f361e5439387191cee182aa60c0b90ade52ee18f870885870b0c9ea523b86460d128edd279069946068ed87089c3748ec3844b158e6624021eec763073d0b0e3bb82c327a61854a3a8b151c361cec3bb8781289217842c3875723020f7439b865f22ed386e23e856b0d061ccc39d847d0a621a0c34487310e4a011c70d4b15a7a6185458a91a1293352641478a6ca9331e8ca4c549397ba52ac5844987821e261aa41c31f017146863bb83f702ee468215fc65923ee116429887010e1201d436483050d6220ec15f541d8112507258acf8705864f4c9fe861509ae5134a0594bf29062c5410f811109ae5124a60834b06462e9c851c7a117392c563bb83c9162a35f4a4990a2a9071e8c3d48b0b043e1ea43d186590222520c42888dd11e647dc35884630d9252eaa60c65910a223cc35886c911ba47dc23194c10f4252c462454c190a2214c46e88ab23ee461c23194010bb6314aa5fd183289128d61d98a34a97b496498154bb8e0215ac6644c1d863e3072a5cc6a9257152de15b8976a96b07a4a59c1e1136552c62b58700a95f1d4c3ca54ad86460e9c1a254ab86460e9c10f8344a953144c951867c96ab2d544284e158cb2224c47985111c2a1ac2a53c84f0695529618f8ee2a9470e9488654a18f2a1b24358549f8a26527695192b6a937011c04d54998f522a72a4bc32307560d1296cc45525b12c5658a87a11611525663087a919d5524e3d08adea9230e9445b548f868e399c42953bba85a4eeaa46c65d0d961ac2a0ec12b037d468630590ad8e3e1e0242dc85b0551210e2a085ff8a9a1c022fec04701290b0e1fa8777058646842fe941d215a35f42ff83ed07de0cd4a469413212202e442182d4a91b507421650ada15a48caa3fc32328fd42b616185fd27de0fd48d084d7289251b4a2190ad29175214a44c7a50f4e29b2856d2c70222522ca4090ad174a0c8ca4493cf19350de61bc894f24e95226a44939124f20d2a856c1110f061ea46a78bdd0cba1d3c19183a724ea214442588f30f661ac42bb86c9215a1e52a45c1110f4a1e9c5ce8c8f06461d1c713865d10a2212c47987b30d6215dc3648c2918e92aae55594058f4e5012965c8df11c2215445592cb0695522610d944786360b42a0ec0b3016e0c5427f82d5003a02529e7c31b046a0b42965c7150b3544ee06b80949c2b1b2470a4e67915616722fec2c307ea17f491992cb27a917f614d82c323420fd43bb913b1afa4b2c2fe85ff1cce3e1c14184d727fa502c4bb88f1114e511c9e78a9d0f4629b29e7c4d70506502c4bb88f1114e213c088941d0eaa4f3c45b541d8222135c141940b12ee23c446d884f053651e4a0e906f29062e7462d927529124e42a41c7a327a22f7aa0ec297066a5072a3cc4570ce1511e3d487a114ee318408884650b3944ee9f7913b05860a6ca3c91a109ae0a0ca24944328da41bca2394850222522c3d48d4f17ba197419183a729061adaa45cca1174a197419186b711e2213c93a834b29130e9410d9487863609e2a23c7a50f4e323c5368b9d0cba04447138a450d6d44ee14182c32342135ca2492c728da44ec9f7d447228b1e949f7513ba8864514a40913b0222521654d87a914e944ee89d8c9317ba352c19183a712ee520e5228346a2771ea489d548198be51be3d48ce8a28b1e9c3d29443191a29b45ce8c8f18b625dc232811107561a8c8a288f0a27744ec64d4aab95561e8454d513b92ee119489d88f09ccf51e4a3782c10d0a115c9648e6709fd51fe10d8344a8fb0a04a3dce2f05b151e6a3c933500420b0484284fea8f3197c3428683047e51de2248024a10b150484254758b1e05e430554738ab24a92a38c54109fd51be38487030a822002965c7770e721d4c9ed8d7d0f2a0f842fe92caa8db1084a35c75f0f3151a618d8708a8cf119487054518eee0cd48d253d3889e4eea8d0c61702ee4f4a161c2c307ea519c161946b23420fd4a2851a187ea108c8d094690ace5172a35c3f507d21c8484794678a42519aa34c54d060646829d6d3ad0f31) (ReplayFast.packedGroup 6 0x54c4a2e946d2226281c87685cb28c124862ed892119895316a9194c4ab2310b487c55238c2e548aabfc54b09fd5316a629442a9431884a5055758d921e52a62d4c52a2f5444a70c7a50f4e3202a62d4e5298a545ca24957529c21ea4a9283f727ca52049f78ba50af22c5426d832302c655fcac6c459282155fe953958b0e9e3282a70d4492aea2f74191952507ee54e458a816302e655fc45d884f068a086ca7086850cca121258ad56f162a0cec19e8484aa2f51249f7957529ca56442bc87a70f4a0fdc5ce951718b60c8c3a384db2b19564e37685690e0155d61fb873b2ae956463d387a52a4a319aac6d58b08b25632ac5cb150d06058c32a90fd20f156161049536aaf30c8c1bd54c5a8865394ac594c50f4a5444abc85790f521e949f784db2b0a3142abcc7a529015316ac594e52af25494ac88bdd19d2331c9c68d371aa60c8c22f944926d233a426d88a3220a17c431092c7298a353aac8c7a719021e9c62d8b9d06460eac3d393ef09b65634ac7c45f189156361fb9369282222b40b188552aca0d1410d8684ab1754949f2952527e5562648a876aab0f15e4ac3558588be1564ac2558788be156426d95858b2e560e2888893115156062bc85f2aaff33a49c68d3720f2354aabec1bb037e034c04b557b8036008c248557987ee1cecabbd4492aeb54c4a2e875f08420cd43bb946d25e61bb487686430b961cdaab9c04304f555c6623845f18b155beab289010d0955b611d8688aad733ac22f8cc8a16f18f485b556996720ebc58e556788fa1a0aaa6c6650cc65532ab2c7330cca436aab1c12b2aa54e3669b85791a112d2e2cd8d0893734e345a589f7076631424d4d53d135226b41d789b8aac3152c324555faa2e54e2aaec01f0b22549aaadc219053e02e2a9fc0e1224d54f6a9d953f2a79556628095578a961534a57555584720da2aa9c3f724895546aa283eaaa9f15fca30554d87ee5514012954b82e6436aaa4c3f7292605cc1fb81472a61551e05a8642aa8b0cec19e8024aa870fdc87c83ed01664efcaa0c1fd037954fe1da83a70766272aa9ed53d174949160dd9245037d54f61d489ecaa770eac1db83b5137d515ea2b852eaa6b54d44e383b3173954e65ee83a7192554de17882a8aa6b0e9c1d489e4aa671d143a38bc2aa630cd4210875f27ce0e8aa97c6432a5b154c3cb552b816e190aa1ac777066a50d4210875f07d243b439b5529889213faa93c73b0eee0cec3328736aa4b186ca91c3f70e7654863bb8780aa3f1d8c12d865f0d4150ee2ba8715287616b258ac683162a1a22a8bc3ab076a2e72a8ac6a129d3154425554e58e764bb2a53c1630bed51662bd9458940f1d6419a83f707d20fac8728173140d524e19a842107d55236141945d866a10841f44843909a22c21ecc8bb116643aa161c8b311750afe1ec82c3057e14047c3941327dd0b0e1ec884305850f66a2e82c30c26160430582bf0eee35f41ec93db1f0d517615f93eea7830c5c13b528b8eee529a68bc6251a2d210e39e861925da210c28280230042007422a93c09ab304d477a42bf85860afc2ee85d9106910f63d1948d191d0afe21e82bf0a0251246f5872905861cf43bb8d590c360fdc3c05163a926324a6acc5030a0200842a6854102fa517422a801d0042008c94590da96ab19746ac42bfa88610f41619449057e1c9c2c18deb0a090afe21e8b550586512439e87770c321e0484794e92a22135ca3694f90cb20f24a7282bf0f522e948508323043e458c47b86c911761e54836875d18f90afe6498b0917ba087c15f55119a6e1ea464454e5887a0b0c39e92ed0c32150484685050b5a5336010801d0249503e02280d501252d565aa9442a7cf43941f450db87de436c1f54b55887a0b0c9f38b550a0251243bb94890c360fdca0754c3866a2e9aa53c33525854f9e21e8b550a02539421e8b550a0600840c2850102fa115400e8023058602dc15494491bd61ca41f7928b8efe4f025aac2c30c322d5432c873d28924b1ca36908f0f4e1e946478adf173a1a8c10f832307564a2a5aac43d16a94ed63168d1ca0f71ccc1f44b55a9d253d247bc84f11b60d2ca8b867c901f41ec3b5443da76a4eec5aa93b505861604309860b02c64eac26b84870b5a4a9c082843d167e29245b9865d16d64f9c40788f3291a1ac4a668b78887b0b0c5aa93b52756135c47b843d1cef1ea454d48f78c26121c2c085ad020a4a9c305873d19421974a2494c31cee51b43648725174a1ac486e832311e2086ca53443d8c26121c2c085ad020a182c0b184d70f524a9ca70951111e223dc4278813069a10f40c855119a9e197435894cd2a21538610d8688a99b1b24a6154a98cca08ac3424b55a76a0b0c309858109ae52a424385ad020a4a9c3d394430f4a5124a368c8f29862e7432e86c916a939de3bb8e770f3152a69dd93b4a8eb318403c8ae6a76b0b0ca8a94e12886547c9da8613295251d457254a98c261ea4584947589da135ca2494c30d921bbca6653b585864eaca7094850586160430993ab28ea547c32c951529c2510c26b952318be324c5728079043e52a422c93b50b5a07e44f6812503c65482a91c2c30b02184c9d594752a3e1964a8a94e12886135c3d48b0919d2087c03c94a908b24ed42d681f9144a04940f09521aa1e3c4aa8fd4e129f154763b08736a3b7))))) (q (q (q (ReplayFast.packedGroup 6 0x57bca51d4a3068957be26d88511096237488291f720da118463185db188557b6af493d52bd7579c50355e9a37e4f52af3c3f70eee5652924c401020a04d492455ab865e0f14ad555e599222c1c5b4821f0e7255342e58bdb295a214c4558ce703763484a338d06aa9b06ecaa6552589b65492af1d1f708c232c2af0cb4d18b652ac5db55cbab962d4aaefca5b118e18ca95ec10f25794f9e19a93e7275137c6adc8df0abbb34e467591071a15516626d94589a8734e46a18b0aaa970fdc00f954a9a8719645ef8d251a862db2aedd5cf18cd576608281632aa5575e66d84611975350e10f83230af61d446a194aca21f4f6c8878642abab33fc5a98cfb177a572c2bd95d38ea257461918d42ab9f32048838c5aab9b186c0909552ab972bc463394ab17795646130827a83770fdc39c858702ee1d5c918833d066a0cbc85b86172b2202cc2ec81fd0375571e18f8706ab870c8c1d495bd821e0d1aadcc3230ea223e2442c88511bd567619e90daa1fb43f483655958c3a35f2ac6c12106c9562e6308c8b194e441c638557d88b219f25e2c7490e962f12508c6250c4e2842ab7c6590d655536ab287350b025532918c7772462436aab2c61702ee42fcab0d5610c1d553630b817707ee2404aa6883f078245faab1d4ad24f249c2aaec21f2519325e35986590cba325a3fcc84d0ff1555631f84ed0c1955361fb956321b516ce2bd86230b6637ba2b6c54d25b214122b2c5650ad9549672b9523950e1ac22c8c0230b21536e1e28364a9970c8c1d4925ea3171a948c554c589b61442a1ec21f2475504662e8c4b2b0e3262843c10f0752421a9dfcc69277e320a260c8df110a13029dfc61302424eee0bb9552a37f0f14886510789b611949b494111152058c47994db07dd281e1fb81770c2e565450390bf0c1e436c31f833d09fe50f49225087843e4fa21ecc57b07b127fe3bb90db07de007c4ff4f8387ee0cbc3bb8177273a436c1f7821721ca4efc31f87930d4237921ecc62307b237ba73ad10511ad37966ff84b293ff008c2c892348897112c4ff9448940f006c00f957c93ff112c88394e52a4a0fdc3bb8f8727aa35f430b8b850af22c5426d89ff140e058c83c88bd11e6504422c956b254e10f2503ca0713fe0fdcab787292b3a22da503c9ff29ca549484385e093ff112c7c391070eee0fdc6be8617170a539458a91832a4a4f548df93bb13fe058c0d18a06962b316c3d18cea940f15e426d9079117622f445388f327fa54d458a94cb0b32197c5034b15916e3e0c3aa8a07821e10f451349ffaaca55bc39494cb116d112e1fb844b298a0cbc3bb932f2ade068caaa4921a9021e9c62d444ba20e2484a928c6729ca1d4c39d85cb177a1ddc1fb932f0c2e27fc6838ccf19fe136c2258b53074e0c8cacf85551bc927fe883952529ca112c5a9832319fe333c68383f70bb62c5467d952302e615ec3a884852b15248688683a51cea281c39d85cb220e539449089ff169a336cac68bb6a4b30c8c87bc57921ed2486aae8e75221a1cec2e5959d02c654942f083a5140e441cadc954d16d2288c5ed89210646043c92c55b9979a2d7c50c8cbb0646043c22f948eab3b5394a9283f72aca55bc342833d23be08ec13787090e06457c2a3857301c206daaaeca070bb6564cade41bb837606f4022812aaa47008caae4a07aa4a05dc30b93930bc239d430b87532a4a56545034e7587ee0cbc73a5107aa4a548c9ea95b929ca548cace9107298956fe08793e8a20f1ea43d093fd1f0e53c463084db2b0e314c2ed9401220e043c4f75523ab861cecadc94c50b961ea4a729525166631546368b972a460c8c632910d09b60e94adf8c430ab2567c6f2d5c70d0a379434155c78cc6197c6fc4de588b2086c2888de50689570eadc94c5221a0e94a91873b0b961ea4a7295bf2b862cf45d18c870646497c4f555c3874a1ea4ae395c32b92561c5c9958d13b557264ee8b952b1b0c8c92f554daa9a136cac6956cab8f2e6c59b89e32ae20c8cae2c10f291d570e5979587166157063a685772509532e3418685099e532aadfd5b9298a564c2ed95232b7b190c9ed84232b3e56ee2b880b8ab735494add93d52b7656e43d487a129ca3e1ca788c612b0e46fc62955bb8f521e94a7295252b7a56ec63755bdab7a56e43d487a529ca4fbca8894812b0e46fc62855bdaa4a5394addc753089556e61fb832f02ee55baaa0c0b50c914efe30b860d277e4eccaa0444b87ee0cbcab781730eee46fc225554d89b6504422c954d0d0556de3648621295d56d607e8148ab671624a3055b1858641b28dfc3f7065e56a4aa68b150d0646fc34255af8a96140273ac3c51ce946fe0b991beab5b162439b55ab92020d8aaccd1050be5421e1fb832f2b525494acc81732a9a56ac24890870d0d56ae2c4873b0eee1d5caa68736ab530474120836888971cec6be81a308960da439b8663210d569e45b87570bc155f6095957cab2b05dc30b83f72b295696310840127b5568eabe8049037d56862bd862321d5567e380870923021bb4a41559d8eee0fdca62959b8c2e35f2accd56521b6240400d802309221a1a8bfc3ef22fe0faaab1c01b003e558aa5ec10f2979565e10d84590d11565639a858f21b6006cab14a0787ee05dcab295250e761ddc39b9527067a121492291df0d0d172e1fb83350842) (q (ReplayFast.packedGroup 6 0x1d742f34b3d845208dc01249ff837627fca244a1f88ca399c9c845898b1246924ffc9ff089653d44ff8a07889606eca7c49ff967a281c65f8a0713fe2d2c59e8a1f216e06ec1fb93ef0f4e510c32c8c81043e15e46a195310b8251b26a1cb9d2abe1d1c8a64cbf8f4e2b7a64bcb130ab92d2e50381bb27e52cf650f90b7140e1d740dd8d091a6e4e3459e81bb1aa619641fb8b4b16d61e5c3cc86c90dde188487c81630be622ec45e884f11e6458ca4686b296971cfc9ce81630f2e4bb4364952512412cf650381bb1aa6196450f90b7271a10845ee8b3d16d6458c191884b0f661d3c68a8d4e967b281c0dd8d530cb2342450f90b71a6e2c241fb873f25da248426d8465167a058c72b88bb117a236ca5b4b3d865e4e346a983ef12020a0c1b486b7020a23c44538b4a940f1e945038a1f167a1ea46a18579037642dc3ae844b07ee32943cb879910ba1bbc364862121f2058c2f98cbf117a1c8447983e90506325a6a1c1bb216e5442503c1bb143e42dc59e8a072a221ea42108b3f174a532c4f64d158dce4b1c3818ce39b7a1c02503c7a5140d335643e87ce997f196464492ed0f2e317c364952499331ea45724a07865e1cfc85b81bb07ee281a62ed4532add316606791d0943f06ec4ff8a1f27de4fcca21865918b2557c62e87a72a662b7c63a8b9d043e15dc8a64c5d9a4615dc5eb4c5987ee524c0bb8b0697af2f74ae99162943f27fc0dd8b3d27de1e943d494430cb231f42bb8a1f19122c1c5d283232b7243f445d84db1bde52040b18bd6943f15dc1fb8177143e524c62f8ba508ca0c8c3a8928497af4bb4390954b0c3a0fdc1f783eb21b6006ca0e91bb0dda159c3804b69863e15c43834b3d83764f92583c4210ebe2beea97946c957b1bb43214a1fa5da1c840bb86172aaa0fdcaa5890107de436c872801b042e5074aad49ff83760fdc39f832f13fe287c9f792ed12424fcc55e87a7220e34da55ed5cf1921287e4ff832f0e7e06ec1fb93e50f4a281e3d492ed191232948838c5e93ff0fdc30b873f2a41279e92b859a914b566442547b98ea20c8c44647858bba32fa2e5c4db21f916ce19183a9297906ee45285d90f0a16cc2258c8d114a06ec698940b0e72172c5eb8d030af21ee45b283a70646496c50f48a58f0a16cc225877707ee565467187392816172c5eb8d1d114a186c3dc8b6513ce34c488784010af60c8c2258c8d074e1d446a48a1f026a0dec42c884d11720d1caec907893cf1e1439c844b2816172c2d98bd70f722d941918c8d074e229430d8d1d0ea21ddc1fb959502ee16043079543143e4924aa948a58f0a16cc2258d1d191a1ce4a0585cb17ae340c3dc8b65074e0c8ca5e8a1e8f731e1422591bf281516ce225878507ee1ddc3d495950f72112c3c287392816172c3d48b9f0b662cec191877707ee565462e8c9918ee229464184db0c4641b487e88bb116648e2452c8a50eee0fdcaca861b02ee16049e9860e914b112c3d487850b662cec39c940b0b962e7c63488a51906532c4f348a588961e142d9877707ee5654503940a8b671ddc1fb878508961ea4aca85b30f7306ec2ec85db1906504463445b38f0a112c3d489e70e72502c2e58b9f18ee1d4409a87b90b2657349df81630b651ee622587850e72502c2e587a9173e279c63b81350ea20fdc19787772b2a1d4c63485771f06320c4ff862302c61ee23c2d183167a579c55e8b151f0e31640dd8b8509b622949fe844b0bb24f5466a821f0f0a534a55ecc5903762294af38b3d0e72112c2e585d9157a2c1c6488b691a0d2af62ec86591a2a37c46a18ab115f64e145788abd0af20e9c19189a3021e4ad49424d438bb237c468a8e15043e176c6a194a311c2215466a95caa9474e44af14d439a862f3270ac5d91be22d7c70a8b529be32bb4af08ccf169a176c10f8851298623748fb4d1595be316c59c8c671902087c66ac4652722345446f4c5998b233526a1cb5f2bae087ca568ce7a4f247da66ac8a52bce2cf41fb8cd52a9a3e1c9ea8b15170a15e426d8ce7066a441a673c65927fa2e1467387a318ea2e743168df099cf350c64a4cd5914a579c59e87390b9633545838c911a0e57945b4cce716d22f6c69a8465043e52b44298d1591564da266ad5e7167a536c66a8afb29462bb266acb3d114a1ce42e5865929b65754af38cd5294634545e654a3a9b6229459e87390b961964aea8e158af2385268acd1529462d7a66accd5176e528c5a654db914a57aaa61c4652b55528e10f94a2914b0cbc1fb94db298657248df88a4ab93530c3d1832f2bce2cf41fb95ed237e5772ad5c4631955530e19783f729b62cf4af38c91065e0fdca6195daa9470c8c32c85770ea21c5c42a94a2ab1750c48fb54db8242536aa61c1772b5539ae7358510a1fb1d44843c57b21f92cf659e8c598c360fdc3bb8d7c8f831f0446b4b3dabe257bcaf495e70f521e841fb8b3d19162d044f7958b2996530a59ed5f12bde57a43d487390b9631645d189eb167a532c6434c59abd2579caf795f10e72172c62c85790f5244341d290871c2b136c70a5087ab922cc262cc7a918b22e6c56e89e3166e119484355f1abde579c3d487a107ee0cbc8df958aabdf579caa68a072bdb46fcaa64f838e7255343a981bb1f0557a6af387a90e724f546368c5515b2172c5cb95e91666087c19195ed18ca) (ReplayFast.packedGroup 6 0x2dc18095e28c7718ec05c52a1891a4a82af7c5810b0a060aaa4c61b2a920092116c665045a1a12af6c9d50d421b7c37582aeabd70ff430e932ea3bf07040de80f323bd57a6026812aaa9b55340124bed97da32a2af2d205055e02cc05b82fd2bc715cc38355e1804a05ccaa855ad8eca56b2752cb5326d22d7a749c28905753a267a78ea51d263a22aeeca450d65485690a8806abb7552c01b491d90aa24743b555d98b0616b2aebc6df0d855756a5b8706956f10242028ab6aba715143244b2188062c82874c17521d14afe2c392bea033406425555d1a85a13faae7c2f105ee1b0aae6c2f1054d572e14483ceab93013c3414d91806a3642ad5c32f06c9497e192925eab3303a409d558b85f60aba5bacb75156955f696f8036aaf3115427e5577828e0e7aabac579250930fe18186fc97db30fc2018becaacb198486686c704125482aadc32d257d55566fc92f70e0d553630b858f02ea5534aa9d57f0c1d553630b860b02ea0092a7dc1bb29f63402a0ed4ad129e5072aa5d0850a01552608c81732aa5550e06a8708a8231d8ca518736a7cb4f94a085539880a2df2a99c39f2a6303f439b4b7596560a245ba54158eca5052a92c6850e660d8aa90c6c70dca0a9aa72c6850e66198c332836929b7045c01254d386620ccc01252a187f611e495054a3866e528a565c04915950e061c08736a96f02cc05a86fc9607161c8b14af996162c0c3118af8a9470ce401254a18a8a15caa46d48d0e1144ae8958036a91b15cc2a38702a67f015c99f52a182424a82a08cc0108222e9267cccf928214a8695083690662009269ccceb09b634e2a29cba30d962e82a1ac12106d52de63b2858b06721cda51ac09124fd26eea1a89bb146a2de2a1ac9ef19520edc5a049bb876a26ea5c1c40508122e0aa0ec409074e55e24ecc40313b1504667d862d19fd28465088a190c5a284a9f9ca1d207b188c50b4ff99ff210c421d90069ff340f42198ff8a7e32fcc2088b96a7cb10242028b8ea77f32243128c92a77303d407b8736a6731dcc3c052af86720e6a924c61d0a5d458e30b8608a29b0c941918b86a1fb56546be861709f907de10281f6a1d3163c3054b17962e10445914dbf87fa198414e86c321d205dc30b93b907da0c0c3c98dbea1d35394330829d0d861b1c2a684fd089208d434350ab810e0b5280cc7610d412a1e99c83448f771d442bd84db0c5a1eec5434fd98cb24aba4ddcb41077226ea4d4c76713520ee41d88b169cc30a0c7304eb182ee183a730c4d70d6d3856059842c9bdf195c2254d43888e12ba58fd53d163d339e32c86b0997f09fc9008278963f26a459f83ad163d2a1e3168a8698e70bd42164bd7864655725a5cb3d06c52c1e2bc857718e52a1e2bd90e88f2311943c84a07ab164da24ffc579215617ca490c21b143d1ebe05a864a8f23118c65645cb88461bbc3cb444b8ea25744a5541bb8af215ec67e40ef81de112c2e581bb29ea352a2faca8720f1172e3d28a0701df06ec9f781bb01de51220b5cce7068903be2e587a7169603bc4ff865902d61e4419a8721064206ecaaf8adf25da087c4908345160e214446e92af0bae4fc2077c5cb13fe05ac3c88335216e54cc5a580ef197d172e0dd944902d606ec2e58d370f220cbc5b58b09043e27fc30d833506761c8439a844b2a72458c42892ed11ba33a486883c723ee136c80c84592a1a090a2e5c1bb02d61e441978b6b16120cd45ee89ff216e348c3a880ee82d705ac0dd93ee82d71e940b544458d622a1c2fa416b93fe05ac3c883350e420c840dd8b4b2a7a45341a2885111ba47dc2eb87a918a24bb4143c461290105ae4ff86590f220cd4390832103762d2c3d48c7d15ca2e949768751290203bc2e5951081df1e4439a861b0642196410f88f711e20cd4197833d067606ec22583c902ee183c26b814912ee0a1ca9e861b0cb223dc4788e61030a0d14428884b11ba1ecc8fb844508b216b408f85e7078e090c7ec8fa901de01540b588030f5e00bc2668eb096971e4419790fc8f2306ec9f789ff1c2a2d2c3c8861b0e7a06ec1fb865917ae1e9ca248adf19024bb410f892109b62c1c2bf875d1bde48c4aaf9248960f1e9c6408b0718ea15ec6a14bd78cb227fc70a8b4b0f22186c39e81bb07ee2c2410f8d3728924bb467484db17ae15fc3ae8def246254e4924c16324912f5e69b86591a462c1c2bd8bd6a70b1d8439b93818cd24e020b2c47b02c938569d58e150c7a1cf41fb858102ee385491887651be12d2e4ff81bb1696510a92dc4750b591e463d28790a20f228440f4def8e7a37ba6f8c3f702ee45fa3c8c9ff0f2217ac39e81bb07ee55dc6f84a35946a32a26f8c9ff220e15fc3c8861b0e7a06ec6f883f7288654f49f794490f5219643ae92ed15ca48c4a40821f02c6136c924d1d1117623c4a5085f4a4731884aba51d191b6213c1a68345020a1c4cabe85aca20f1e442f581bb220e2c1e5839448a20f06ec6f88791220e4fba8a6c21f1931441e87e89ff0e7a06ec32c87a925da31f45d294810646172a87ec1bb28853e0e210875f27cd1e464ff861b03765124a88817727261e4270ac1770f230fdc1f5873d0b024eacab28791246137c64ff8b4b83760fdc09083690c36552c3bb8b4b289137be1fb95312a9215fc2e09434969708dc114873f167a41cc2d68aad08e2))) (q (ReplayFast.packedGroup 6 0x573ea4196e30a8a5cf2885d5cf1e9f1b943814e9182ce442a744d1831761056e7a78e8902b63a1c0a88e90ae8327e43d089f4ae7f5cfc62987a919915cfe3d187a11891520e38086e323034604a4187088a3b14742fc9690ae7b1764324573b8036008c24a526f8cba49bab9cc1e9224954762bf951cae6f0e9413f5591a66a5642b9ac25b04fd46d602991b4aa47136ca9185f0ae670adc15a8f70a4e70f148214fcf80f214527d9cffb02a63eca7abd2731ead3d7e7898fcf03163d7a31ac6351d255cc61fa82d4ae5f16ac24a572d8b0e1842b95c56b0efe11f429886891566309ab94c7250d095c9e0118021067d5c962bd84db2b7223c435853518c32121c9a890dcae4700842c6817b1c895c8601281792aa14dce14e83f526e65c7e16b971d81aa0252b8dc3f904620b42614c63d18515c663d28c74ae2f1e945ce571588ca4adab89ca250f5227b2b86d70d16b15c4607481d302755c3e1d583b517315c362328b4eae175c1c69157098c0a190a126c20104995c1e3d48c7ca5471454951867eae0b1c4c1a257038f4e2782b80cd1514415bfe10082df0c615bf68ec9352adf732c40888a7aadf3149497556f7819258a2b7ac20928ed5bce15f8608ade319046f556ef82222a6ab76c7a91a9d5bae5ee96e98f522e92b73c6ef0e0550beb048700a7e715c438451f38dd61c0a508ca1127e6289a388c0cf23e51ad622284db0d6a1c44a17444589b61112b72c5d725ed0f5614483d4adc71b84b70c7012d761c0ab6fd5572ba15b7633386f10d855b6e04382d8adb31cf41fe8e02adaf16fc41a56d588aa180428256d38e7a0e7ca9992c3028d5b4691a82a89f8b1b247e24d7f803635fab67c04501355b3623290faad971e9c4f256c9846a1a12b01d603004958262a99608ad8f0f1c13c56c58aa6152c71a56c38eb61bc435056c18e7606ba0f8c64f03e15afe02980c705ba296a184c30924c15af639e87750c261e02b5dd4af1b7a444aafec03d2bf95ae6abe8449006d1f062bc865908ca19dc26d87c0a1f743842bb90faad6315ec93543ed853a0fb41f4873301fe4d7c36355d78cce575ab50d6b12d42062c7e950cf8572030486756b781e603dc30556b58c3616b26f0c3bf1bc15ace36f8e34ad630634b5056af8e7e0d943bd8736ad5b0bac12756ab99462ff42088ba0ad5302f402f56a78a8612c2b52c4610ced5a8e38a85b4ad433c5c0c38f06ad3f007c092407b805201eab4ec0ed02755a563309694ad374ee4092569981da05b2b4bc6f505421b0ab4ad5cf12855a4e91a82a6ad23152c97a568f8bd605f2932d23521cd0c269328308ad1b130c9bf568b80520172a94c5412a515a1e00c96869d0b0c9c1e8415b82b6075c7a78e851d115a26038806f1e0947ce17191f289c3080c15984e085273b8c76e82931dc15a1e0108492ad0b008c010833f15595a0e0a681551dc95a0616e830eacff03e40a3567d8a92113c259567b8c4e262eb3d81eb03d2262ab3dc9e103c629a2b3cd679192a27bc0f18a76acf359e454e81e1144d59e60f581e9132d59de29f86dcaceb13d4722530f821e4c3ab39c11124e959c63099392acdf0c049ba5667acce2bbab36c5350abd2bb6027824295af2bb43d48ad6acd70fcc1b4566982424652b33c7a715ad5996398860b0c1e115cabf559b8eea566ab31c75d0f2a18f4b30c54b09f9597e30c8530acbb199c3505085a10a1b8c360565b89f61822b19c65911ba23ccb198678a8ef013ca3b4b038c7a2c0aa0ec74b28395966067855ea53b014c94e55f1805603ac0c380c502da57c402e56578a1211a2b2ac3730445594e8378e510d3e1e52491c0dd1245594617c80b8ac9f03ac0e1816cac9b0aac15382170d81592e26a80dd2941592606b85410a36025400e84fcac8f198436156458dc21c0ab21c6e10d854e0e3099382a4ab100492a5641818e017ab1fc7c900b94c4e3338e6ea17f43cc0c84e5d8e521c9c0bb90bf07ee3972123c2470d213ae67db93131d714eee30b93baac7b05dc1fb83eaac771af427f5639a11e03ba8fec0c503da47f402e4faf89021a0a1b7c37106de3ebab1bc14f029a3ab2b1ac3250f6546d68da805eac6755bc10d828305a158c637090ccac5f025416c4e6d87ea39b29c3c481254d1f8e10087e3270d0dd61b98374ac570534b15524981224922758c6171d61059630c8164ab530fecad4562d8ee24cbaa15c6bd28554dce1fa9372a69303049a450e98c2e43a2ad5c3f32b554c6e0788146a32f015c98d509f80e6427a719c055232d0a360e38e3281630a34058562b838a5662b14c4b9005e0172b13c82b0f92016c0038630a44b01bc91256258082447ab11c31b04620a02b10c04d21be049ab0fc669095558760f09114ac371d4c3ca830327b5586601f806aac2f0fe411883628df71d6c37d8796ac2b0a0c1694d159a2a2172b09c68329521212b08c1110225583e1fc8780ac1b43cc0894d858dda3612b05c4ed0c1144562bc810b0b324454892560985ee38aa70dce1b0e01581e1818702ac0b0e7413283a2ac07528ca0a5601862e1bac38355ff891655b2afec0d1012d57ee33184790d0557e63cf89baaad3557cab4463b8c2e18eaafbc6890d0a198c2484b1f963e54f6a9e89a8abeb1234ab655f39946197465355f1a2f21f1234dc69b0e6d26f620289bcabc7) (q (ReplayFast.packedGroup 6 0x3b8c1808ef300aa0b6c05b80cf0a721f94914887b22f21b5c36d86af0f061e2c7758eef0c9617ac3028ed923720f2c0b843a19de614e4067868b05b602dc2d784a307423b5c02a81d12f523b7c17c8ee12456232436d878b2eb15ea60e8805506ee4c648e091f5240e00441285319801a003c98c43a1894e0e82bd3c071040a4c02bd2c25122b64b92bb8cef30a7e5d662df8eeeae9f36a40f95531838a071c76b83911dcd47e616e9770a2af03eca984de381b639ec01680df1db6038c77680bb016607140a98de31dbe5d6429a91f91dd60984b3e836d0b5e016c8ab974eaeb302ec06d8e7b01c63bb406f8edb1bc63b7c0a981c5005a01c405a80b31b12361cbac826106da016c48787c305ce4634773813f071a0e4c2d78de4aeb302ec06d8e7b01c63bb406f8edb1bc63b7c1088213004602d46c48d87158612ca8fccd891b0e14d429b8eeb1dde47e4b3e4de380e2054c0e282e51bc6243c91b836d0a6e14e47738eef18123bca6d4c15315c7051476b413d85ba0acc5718da882630bfc6c48d87003e03fc0988737282a1d84130413181ce008400f81310b5e0bfc34a826106da0e0c77297a5027a430c3e48551095a02e425a806901765d62bd2ced702aa055cbd1cedb158e39eabd0d18d20ee0db41c883831dae3b94bcfc157027d5e762648eecaf3714e4776579987ca4bc417d84270a9e36246c3838d07261cdc34b85bf1bc95e5e1398ee4af2b0044318579386da0e0c1c88ed72d0621dabc8c78306da0f242108ee70866105a20ac06f014e000c76c841523fa5e3e1e4978d830a05eabc5c1c705c22352bc4c07105ce4702bc3c0a3015a14d429b85391dd63bbc779967d2c1238fc7715785899220d270cc2df05ca3b8c70c8ee0af07028c05691ed01be14d429b85391dc63bac7778ef31c7e59f28d4caad23515e066c48d8724c2016c76e8027040e00bc0128aad1dd15dfe77283891dad5df68e0975b839207140e18eef1dae5d6c76c577b805a5ddabbcc01104915dde064805eaeeb0b847735773819e158abb8c2b306155dbe2189680aedb152cb6a576b87c21e0c86c938f0d5a1bdc36a8ef2a67b01c499e57699dc25d7e8c98ed8aa53145ca944c598c0a4342475c09f0d1a20b4417887b11d61ab43578eeb2ebe4342491c68d05be015c0ff800f000e081477082fb05520abc15883e506163b6442291fb00be39ec4918eef0a7e073cbb1492385f6153c49191bb1dda036429c8c5903863b6a475c68d05be1b543c188eb040a3b8417d9769049e0db421648eb8d1a0b7c318882f240e23ac4229359a6b21aaabb4c82f11d61e7c35557678d1a0b7cbb1807100de003c7708ed91af618c41f282fb056220bc155887b2ecb1ab436b576385be015c48b8831265246bc0ff820511923b741588ee10dae43648c890e70d5a0f8486d54e38d1a37eca71575f815a483c2aa976123da3b6c0e181c92ebd5d862a4868d05be46ec7708205105a35ec417917b056621ec3e18edd0dae1ab49e985171dd238e473d975789964802907c68d015a0b7c7768549089e5d5cbb08ee7241e46ec770882d105e228443d96590dae141c35684feaec307540e6975f9dde181476c5757889e152484e85050a0e1ab42af8da71192227a907ceed089e0c1434680ad05be36246c3920f1db2072c0e78ed71dde174430085f92cfa051c0a5801906da50441278667105e599445085072cb1483e12286051dde074c0e48ed71db60364907827ea2ab3bb434582df1bf601641828d891b0e385c29c85371de63bbc71f8edb01ca3694773934b1dae1744bab88349bf7000c0078dfa9c7f1a2c2a7869d1dbe3bc416f86eb1c7e02e477680d91cf612f4b568eeb22aa5b5ab56c0730a6a385a8aacef11dda036473d84bd0d3a3b7c3458d891b0e5d7c77397571dae4ebc1bb8ee92d5a455471c5757893e128c349868b2eae0db4b56917b0f86017c013814701fa5042bafc4a30a9e372abaec1d11dae5d6e2e8967eaeb3018c73d57578292173407d8e08ae371e0c32450d5a1aa0432b65c3fd010e07022abc0b91b0a155c6f556ab863e1c2406e8280ad431d7c21083f30f2e1b849f353e586c644840258126936326c49f283b70766317a9f2cb3107722d3a7acc7a52d95326618d971a986f53d4a7c4bfb99322c225f3c7a916112f8eb508f58973f5aac61d840317cd2e2e5f18c9d080630da5c4cb89173e10445fd4b89881210145c44ad3ad5610242028b8a9587170c2dd8736956f2adc55c8ac508222b9a55bcab71586100c56951f98b92173c48d49d9937a27644f74beda6ea0a024dec9bd13992abe9f28bec94772e742088bf8946f03148fc49998baa1cda4bec97d133228ec0878a36933304240858aae92fb267c4be811113315d562bd9522aea7087c50f49b1940226c41da89dcaea347c47c64f91aea23e442868eecaea3143c2848eea9acf03246b3965cae9f054c09f574d8046084c3428496a49b02f4926566d808a04b2b2ec5092cd9538e1768e16a837312c3d38ccaa37b0ba48de4a898eaa291e36f965c86df0e941b7902c93232644544810f148d26f64de89be9497506ca718a4aae97035c29394a0ae931ea45ef55cfab9e16fc2f05747880a10245c3574584d21c0aba1c0ff02f55cf606e9618aa731024a9c4c239782306c2018c709797308c5e5840318fd) (ReplayFast.packedGroup 6 0x150c2a78eed1dde18443ce97a30bda1e2c4b98a1d1062460c20e8d470772106a2e9c0fd01f6007c6c48d8704c204c634b869f0e6d028634a85d31b12361c0508eeb06ea3bcc17781311dcd0dd6010801f23ae1a7435c833925fd04c616d80a11dd6152405c85d3003e0ba41718ee11dc604c413483191dca218c153413181423bac2a4869505d23b8435f85d31b12361c19c8393282a096c6f240a18ba602ac05080e71b960db419c93971dce0e441c183751dae3b940988ef305d20b8c7708ee3240a3b741358e7b02ae06c601681b1027104c676b80210d3a5ee42c5813102054e5e19c86950ba600846c48d8705de0b9c7798ee10d3a1aec97fd4152f710dd61e48dcb06da174c05580e707220e0c76b83751cf62b1c76d968302721fbc8bc92ff0aa2153c7798eef05d24ba477083e51db14bfe2e982db004202e4beb80691de61a742564e3581ba45ba1bacdcb0ba60e4419c802106ea3bb4bd785431dc20f94bce81030b1612aa1bac0ab1b96174c1c88ed706da039c1c18ee502ae04e486187c900b256ac21084d705b600842aa8e351de6154434e80b92f724e5c1ba80e49c6b1a5400c801f0d920ba48668ee1053a5f7c12197c29b97135c34a85d305b6007c13091d71c691a562e982db01ce1a5477982ef05d20b8c7738ee11dc6275487283e507920b0476c8edd063209ac77880b91cf65ed40168eed097a5ddc3e1854f0a92041c34dceef25d23baa34ac55105b6007c05c8695055e3b8416e94a48d2b0b6c05c85d30042006400f8d891b0e55146e5869504c21bf418f84212eea3b8a34ac6950d35372e2e982db003e040434e8dcaa3e34bf487283f09b97098437e842125fe541a2e9c2db003e3b7c16f82e51dc63b84bf185d321220aa22e9cedf05ca3b841758ee72fca0f9401080192a8a5f8c1768ef3003e36246c386bb23e23bbc6e5858b282e174c08151f19dbe0b9477082ed1de61af477586ad05d63b9cbf283e51db20f2416f8ee32fc64f2c76d8e191dda02bc05580e70c9e17b4974880903ba232c273863323e25f9e2d78e42afcb3b7c16d82eb1dce0b9477082ed1de6008400f8d891b0e0abc35d8427230a0ce4a0a86f12f715f8e76f82ed0aa23bca70cc2ed1de6151c70c57afaf5e0b9476f57e18f1e1aec39b57c98f2a1c9436057c18a9a1ae491157918d1a0bb4318882f114221ecbe0578d8cd61b24011801f1b12361cbc68ed70292173425487610946246c80c578d8d165e3412a8edeaf1b5e34bd181ff05da5e4403880731dc23bac17882090a923b7470280b91cf6037c76d863102a645ec3e19260af230bb429c97a303fe245abc6c1d3038a07447778edb1dce153c9e557618a722f4477656558f063b6c0e2836d01763b8c02c815301ca5e3477283831dce595421a841b10ea47ec1329760af1b054c0e2836d087646ac20e97910f6a04e486187c900c65f2477847b582a60714073800523725e343da57898aa2392a6f4cedb1dca071470e81391dce0db421388639c2a56ac8868b1e882f07448fd80552f465e2477087c3001a001407688d505d60b8476f8ee304d639ec34e906f04d23b942a8836d25ae0eec06f8eda87771f2443187c310e207440a984331bd20ef420b83baafbf5e8cbeed7d500b95f6e0169294afb314e417791c090ff154417b8e0488d30b7c5638edb019615440e28057099a595c34584ad22ee466c22084471dd63bbc774921d23e221fc2348ef0acaf0b7c06581c5040218c4413882b228e220446396571dde14dc970864f267a01cc7708eeb0d7a20d486885af0bd618cab2bc5510b7e5b5c9d784ab1dd63ba422096571de1488617b92209b333b84410c071104127c67788d99089e111c77497d91dda14ac7c884b713e15f666cc844f088e153c2df964b0c86185429757d785b60b8c7028ee2afab12f477857d3803a01aabe8c7cd2f9f228448557a381920334bd154e385da538abe6d235055d3706157850507923702be5c4c922ed5f2625d8ee90d3a425abe2c4bd2f895f1e06580c72f455f1629b929caf8700b476e48eb8a7e14e429e8eef1dda3bac26496d6861339ec773843505c203144758edd06120acc83b8ee0aec3498476e530186e2369a925c0711dc1369e1348ee4937f492c77148eb9dce098c1328ee31dca10d41b889be82df02e48dd82db05fe0bd47708edf1dc601c4102816f0c62031c980882f11d621ec25e8da71dda1abcbb08eeaaf830bb4299854f0a86152436d8eef1dda3bac25e80c92d5a18a42b157bf81924a72bdec6c32da95eee34e97b98aa212cabdbc2e91de60b74771869d1bc55ed616d8bd0acab0b841779654af5f0b7417496559dc63bcc071854725ad4a561318edc90930744bc444178326202c8f48e690f3e105a218c26d1dc90dd62e28ed72f5a3bbc0e985af02ae04fc3fa914708623b7cb2a83751dc24a5477144318b8a3b5cbd68eef03a616bc0ab813f21861f246c48d870b76170c48d97af1de61a7442491d71dc610c40638ee700c60e3425a97b39bfe12b2bd7c1d302ae04fc86187c90a7e5ecc77193cb2f5e3b9abd9c157018e0b8c3d8800300b54e5e1318edd005a4e5c77897b1896a12ec25684471dd15ebe21888491dc55eb62df86489093037c96b443183a20b842188ac71cf6031c0ab884882df1a340b78ef2af570be4770807105e6)))) (q (q (ReplayFast.packedGroup 6 0x5e1cbd185d511f7211c76f869d0e0d211e6fd88888bab03e476b80550142039c010884705e60bd41788edf1dce3b840e880710baa4704bd18eed099212ac25685af0d164b3c8ad92d2908f03e476b80a101ce02e45e88e050176037c7768e7b1db6054c0e281391c66430c00187c92fb9201607c8ed7004236246c381d303963bbc76c8e4101fe04c42df84b28f3b03e49808ed68f1f037c76d815322b117568cf9207028235bc96945d38a9e152477785ed1dd507de71c8ef081fb0ddc12440f98142039c0108d891b0e03e407d80fd1db201bc0fb85d30baa3bcc17b830305fa0c047718ee71dc23b7cbe383cb00ae1e3c4df8eef13323bac974853b22e51e3e2ea88471de517560fb85d51dc60bc41798ee11dbe1e3c413879d0d1620b23cec1f70baa3b8c1798edf01f23b6417a8ee705e23b841e580fb07e21b2405b80210966435c7278eef1de21e2c3468c3a8f1f03e476c81f70baa3b8c17a8ee705e23b841e582f31dbe08142e980b70142039c01091cd22f20a540b886ad0d5e17ac2828eea8bab175476f81f7016e008412c85c509651756be385d303ee03e476c806f01421754777853f0f1e39ec4b997c726524cf476e8ee105f63b9c9bd97968f1f174c0fb80b70dba12d46d846dda9c63bc22eac8eb00ae5f1c2e980f91db201bc05088310f6e175477386dd1cf62b1c4848eda8dbb174c07c8ed900de02840fb80b70042174425984ab0d1618e625a8e168bab5f1cbb38ef08ba707dc05b80b301f23b6405681cf038607347778edb1dce36945638ef309d30e5473d44e7a3623bb21cac16f1de107de07c8ed90042174c76f84e7017202ec1ca8ef309d23bac2ea8edb01c238ac77181f7039e3bbc2e884ab096a483c77841f789ce02e42ea8edb23da0e547798e2b1dc614e405d81f71dce174c76f80f91db201bc31c97628bab0e5477984e7017200842ea853f0a723bbc77685d10ae236322eac0f91db2070c31c84e91dd60e5477984e7017202ec2e98edf00ae01bc05080e70042007c52d8831100a23242ea933d0dba3b843568dc08c7313a4775868b0b8a59f22eac0f91db2070c2e98edf072a3bcc3c189730ba63b7c02b80f91db201bc05084e7017202ec41888c914b620142748eeb072a3bcc0fb8ee701ce0084444836d085e0f240b885eb2eca1412274c4e90f060e54779853d09ce02e405d81f71dce174c76f805701f23b6407e80fb014200846c48d870baa12cc255868b0eb612d439b86671de2427c36d81c311f63b6c9038e2b0c62248c77145d589d21e0c1ca8ef30a7a139c05c80bb0ba63b7c02b80f91db201bc07d80a10b5e435c77781cf0bda296c463863889d30e54779853d09ce02e405d81f71dce174c76f805701f23b6403780fb0142039c274814321ae10bc77783c9039e45cc97444e9872a3bcc29e84e7017202ec0fb8ee70ba63b7c07c8ed90142039c01084b30d161e3c3248eee872b07dc77380fd01f600846c48d8709d21e741ca8737085a050c2ea439583ee0e5477348479b0e362407d80fd1c111e7627484e703ee3b9c07e80fb1b12361c7048c3e8f1f015c03781cf1112296c1b68805085e0f2497444e989ce02e405d81f71dce174c76f805701f23b6403780fd01f602840738021003e36246c387830f1e1e4c39b8eef039e13a4775853b0bda296c4188805118e451c9748639079216bc2ea82af1dc235d411145d58cce5ee2274c6b9272d0e563c783950859139e2e98edf09d2139c770853303ee3b9c07c8ed90a9e15242a88eef1dd63bcc0e786af16dd15968d88eda89d35e8c3ce44e781f23b6427381cf09d1139e2a480f91db201bc05085330ba63b7c02b8a5b100a1544073801f1dd6139c15783c925d213a2273ceeb0a6601bc05080570fca077435690cd09ce17b4274c54f1ddd139e2998021003213a427384430a0e3ba4262849283ef15942a8856501fa03ec6c48d871c1200842b289bf0aca372c07c8ed90ba63b7c01080fb01fa4bfc42388050802039c00f8d891b0e3bbc0fb8eeb25d20f2c77086950d761cdc2ea97b883ef3b640fb93978a0a13fc30a860a83ef015c35686bd03ee3b8297fcd891b0e26fc777853b1dd62666bdc97c1133126fe2e897b8908f15946e580f91db207342e98edf00ae01bc07e80fb014200846c48d8714b64bfc77788470a6a3bac2e88e092cf9211e01080fb01fa159407c8ed9039a01bc05085d31dbe015c6e58a5b0a6602e497f8eef108e3bb48f68943137e3b6a97fcd891b0e14dc704979d25ed372e05d97a30172151c77645658aca218e05d97a3106f02e43cec5431dd91596779879d0b8a03e476c806f014207342e98edf00ae20dc41888c910c63bbc2b289738d1a3bc22b2c78b014259dc356856490c700846ee483781f603e429f853d1dde3bac86b967c8f3b1e743b087630295159607c8ed9039a10042e98edf00ae03ec050801f0ac91e763458ef301f23b640e684010ba63b7c02b80fd01f6028400f8d891b0e1cdc33385658d2a3b8410283cb0f3a0a543578eeb267a03ec07c80210a6614fc29c84ff1dde3bb42b290d71b191e7603780a101ce20dc8e68805245205c429e85eb21a23baa34ac2af25fa0aa22e9c0f91db2174c1c88ee7039a0e2477280fb01fa36246c383970e6e050c1b6806f0142008434b97b92cfa12cc7798eeb0a66) (q (ReplayFast.packedGroup 6 0x3b94a98836d00a602ec04f84bd00c61f0c8fd887107763b5c1c88ee708661054bec97891de50eee05d80e31dda12f41318edd00c61f0c8c680df1db609a4772836d005a378c43b8ee11db20eec1078ee706324642218c55505be5f1c34596ad22aa3baa205c6610d0d0e060a381450b7a171c1c0424b813e051c0a285af0ba20db4777878b253e241412583c90bd6102a217ce7b018a3b6cbd184e68817060c76c4309aca23b843e587b70f86221c02980b925ae0c0417f8ee31de63b9cbe3853d1c9a47ac20591bc849f072490e41f7a46e3b7a0a0c14105ee250a0a0cedb1cf63b8c0a08533017207dc76f824f0612595421743099cf6054c184442f8a665eb2127c5330f265eb20fbc8fd26960db42ea414186020c0c76f934b1dcd03e62a5970881474b1472840a18f261eba04fc0f91dae01540508d891b0e05040fb868b0146027c76f869d1de6093c76c806f039610c441887b7119210bc773879d1dc647ac20486da885f03e476b80550146361c6c481f7013e3b7c1278ed90396028403784311062232491491790d3a3bcc12c869f0d2e1a2c0a0836d01ce008400c801f085e0f24aa294170262163c0b886db0dae174c35690d10f06192c34d443183ee027c76f825910c510be21787830f2a1b6c2a7887b017202ec3f2424f81fe0404098409f849e39ec0fb868b02820db407c8ed700420ddc2188ee7013e074c0e581331dde3b642a791931dc220b48bd87c300c612d46c144318042006407c8ed702820ddc77380a103ee1a2c051824f1cf610c41b686391dc6109caa28bd11dda5e8c2168055267a3b848c98ed9020601bc2c589171c2e20c410084b511923b74bb584aa8c7307dc36e86930d32154405097c701461a2c1278e7b267a3b8407c8ed702820ddc773843106da008400c801f1b12361c2139193282e3b64255806f0c711b7605097c7014607dc345933d1dc203e476b814106ee3b9c1b68ef32ec601bcbaf443185ea0bec7718ee12f8e4cf2127c14101f23b5c21880f91dae2b1c76d81c5014607dc0a0836d00aa028412786dd1c6a3bb4bd188051dbe1a74136826704d63bcc77296831dba3b8c21d89f110421c44770806f2ca63b62402c1f7014603e476b8ac71db6071436e8e351dda5e8c34581411b12361c1b98ee504ea09cc7718edd1de24ca4bb3806f1de63b6434c869322211b7634582f504b20bec7718edf1dc25f1cbd3424f81f23b5c5638edb038a028c0fb84a1099601a47768ef101725e8c18182f505fe3bcc77197671dbd028e0518e7b028203e476b824f0dba10c6773837706e210c476f46dd814639ec29980210dba02e418197711de64224bcd46dd80d203744f88eed0a6e3bba127c0a31cf62b1c76d81f70d1603e476b8019099a5a0c035827504da09cc06e88eb1dc63b7c76e8eed2cae3bca051c53303ee05041b680f91dae008400c801f1b12361c051815311d63b6c77991d70d321a4c76f83771dce0c0c05c8427282e5e0a051c24f014602b429981f70d1603e476b80a101ce008403184b5095616bc09d90c32c4e3b7c34e837591d63bca127c53302820db407c8ed7049e3bb429a85390a6e3bac7798eef06ea3b7c1bb85d598123b9a127c0210a66039c05680f91dae1f0c8c6813b0b5e37d20fbc02103ee12b4bce802103ee12cc12797588acb00bcbd18d670abe3bac28392d4849f5e8c01081f7095a03e476b81d30a6e093c2668e7a849f00840fb84ad096a12cc2d780f91dae0284073824f027646cc86180032c7d093e07c8ed702a6478c76d41f782820db407c8ed70142039c00c801f016e02d4299854f0a92150c2a882611dde3bac7768ef31dbe074c03997a303ee46cc127806b03fa39ec0a98eda849f12d426686dd1cf507de2a18eed2f4603e476b80550a66153c77781d301421524775807311aa1f0c0a080210b5e04d425784c5099a3ba4b148e7a828303e476b80550142039c01081410a66153c2a485431dde3bac77681d300e65e8c3f291f5114216bc0fb84af096a1314b2e8ee883ef05042a78eef01f23b5c29981d30a863bb4bd180e701421524775807323ea01543f288a1106223242a88ef3016a006434584a100d639ec77884bd0ac6189c36d4141803207dc1278eed028239ec06e806a82831754771824f1dda00840fb84ab0b1616bc25680f91dae039c2df8eef03a60504861880502a61592402d7c70d1603e476b80a11b12361cb138edf02621a7407f8ef31db214fc91245d5849e3bb401081f70956175407192212ee1093e01081f709565d64bd1802103ee12b434584ab0b1616bc07c8ed70142039c6c48d8703a614dc8fa806f26323b6476f80ff026107de12790c30f92133473d88051dbe392c77184c503ee3ba21bac0f9003e36246c385390a6e3bcc77791d706ea0ce462c96d5020520162668e7b049e430c3e487f5228e12d4050882f100a3b8c05185d4900b12d4050880500bd20beb208805800e0922127c0f91dae23ec05681d303963bbc76c80ff0202201476f85bf049d0e561ca8ef2849f02840108d891b0e12cc3458e09049e3bcc417887b2e361b6a47dc9231dce12d407c8ed70142039c0108141027216bc26684b31cf61a2c0a984c91db63bb49e597a32f0e23ea491c4b501f23b5c05080e70042074496781390b5e12cc34584cd1cf6054c2648edb1dda) (ReplayFast.packedGroup 6 0x5f1c02b8e7b00a61524775854f1dde4874420890925c63b6a14ac16f1dda097c12582591dbe0b7c02b8e7b2f8e014c0388205267a48ac8e0868b107223248fd83091dd2111c194917725ee12b47758ef3016e1abc38882950db210145b78ee68653015c73d816f1dda47ec18484c51dd10c2601784b92eed05be12f824b04b23b7c16f80571cf65f1c029854302de3bc405c82fd1dc201c418491c1267a47ec3458e39212e3ba2184c16f0a8602e41818ee703aa0734777975d1db105be0b78ef085f3071476d429384be092c12c8edf05be5f1c04f85d5111105be26482931dd601cc779854304be092c12c8edf05be015c73d97c700a61a340b78ee705f2427c7268889081221048f542f99dce150c0e881d51dae3bbc6d185d110ba1922149d7cb0d16132412c824b1de60a4c773825f1dbe0b7cbe388350b5e5ea419442938a86097c02b84e884bf23ac779825f1dde14dc29d8eed1dd613248d186eb22ed097e4758ef30b7a3b5c056824b2f8e015c9d785bf1dd2097c77684c9028238fc904425f80ae39ec056824b04b23b7c29a84b91dd610c4b3e413386da027c0998ae284b3097c1cb824b07963bb417c8ee12f8e015c73d8ef1097a10bc12c8edd22ee0c2212fc39706023bcc12583cb1dda14e417c8ee100e20bfc77382db2f8e015c73d809f096a10bc76e82071de20a4c77784150d16128c12f81491dae0744bd5429380ae39ec029809f03aa5f1446a8027112e0a4a252c4151ddd0f2e1cb824b07960be477082ff1dce015c73d97c7096a10bc76e84c31de23ba471c87cb0f6e5dbc1328ee4885f00b402f87cb0f6e47e21e5c39705f23b841808ef304965f1c02b8e7b1de20f2c76e87d123f21ab435788451dd647eca948e391dd10f2e1cb8ef1061209648bb4309840e092c02b8e7b072e0b6c05b809f1dd60c2471c8ee9009e10ca1cbc83704960c1427380b885e300bc178424b9dc6092c77843298b8a3b5a178c4b91acd09766d48eda844b08040169777044a208c3e5424b80ae39ec125868b0796092c34683291de5092e1948ef300ae39ec12e8edf05da0bc426c80b91dc210bc17a8071105a3b9c41592072482231c1cb824b1dae07441bb88eb108d0e5e02b8e7b09763ba49d788eb24223bba12ec39706523bcc96b82f3013e2f4425284a909423bb42658027004a0974bc644cb80ae39ec1798bd11dda12f4bbb87cb11d21aac21dc7670bcd0e5e02b8e7b072e0f2e76f82f317a20f2c776439786523bcc02b82f109b23b84217882d22f61f0c02b8e7b2f62015c73d805f005e3ba422384c509590bc617680571cf602dc1788bd10a9e15247768eef1dd612f4b569791039e07541028ed91dce3b841f2920504023b72178c057085d0a4e01280b1888e113c7748eeb014712dcb2e405781463b8c02b97a31dda0c5c5e8405781463b8c1358edf00ae0bb4058405781463b8c02b80b190fe3bca02bcef101463b8c0588e050a6609ac76f805704e23b745638edb0d1a4bec903977d00e6152477540b181463b8c1358edf1de22b1c76d82db05ee0bd41788ef31dce3b8434681c711d64cf2051c0a31dda0374265920101623bcc0518eed01ba150c05c82db2f8e0c145638edb1dba0a4c76f826d2ca209647728ee105a610ec2e3807105661f4449e91af0d9a2b82149cef105b65f1c5638edb0d1a08043188d7b240e0acc4228ee112120bec77340b181463bb406e854301725f1c1828ac71db6027c18082fd06063b7c7708ee7086a0e5c76e829309c202c42eac36d08d30ddc571439781463bb406e975686230e5c0bd40a3958e3b6c0518edf04da3b9421d85bd1dae0714b4197c7158e3b6c23481f3103220748cf87b72d02242418891eb1dc23b9c1588ef3041e41dc8c897931db111a65638edb0c9e1754777430fa20e5dca051c09f01464b9c76b40a3958e3b6c0e282df00ae3bc4be380a3099a18e441887b7061e242421d8ee71dca5d9c1398ef308d23b7231cc5350a6e3bacb6b8eee814701cc7758549089e01bc76c80711dc202a45638edb038a0b7cbe3809f1b12361c26696d7106a45dc86385af0b761a2cb1293192f523b741b68ee72cae028a2eac4cd13e1171e563975b1db516f604f92e689cf15542a887068867111c01243cb882a3bbcbd18d891b0e098c76e802d079615247758ef1097a017c6b387c31dd2463422384c5095e16bc2e285bb0b863b5c48d826903a60984772836d2f3d10569d797d50b7e3ba4b3e802f1ace3baa1e5c3bb25ad0e5e1e48e3a87133b8420a953106da3b8cbe3809f09ce3b9c21a839707960e241c5837f1dae5e043da923c87973b8c2738ee7086a1054a9897c7013e3b944e783cb1db205ec0c281ed103a1edc21944e78706139a1dec25b1dc60ef4772843b082a27a21dec25304ae3b9421d841506da5f1c2738ee705c20e5c15382b122fa21148fd886100c60ef43538ef0872f1054a98836d2f8e027c1e483351c7621d420e91fb23565e041cb8ed689cf3b9421d84152a620db4be3809f07220e4c1c68ed723561edc2198ee12f021f0c3e4918d103621dc51b93631db110ce21d97c72d0110560a9815f2efd0eee06f8edb0776057c6d343bb84c63b7401680df1db6038c77680bb013e0eec8378ee100b63bc46f187cd097a3b5c450890b1c1e3bba1ddcef101c63bb406f8edb04d2))) (q (q (ReplayFast.packedGroup 6 0x347708ed900b60f943e1918d1aea04e2003c0571cf6001c76e820102de02ec059801101621f0c8bd824906da04cc8ff81f71dc604f477086310b7a3b5c1259193232e072c76c4133800e3b7410080b10f8645ec124801102de02ec02b8e7b00a604cc12f88d48163001c76e80571cf600b42de8ed702de02ec02d805f02a63b6cbea91ec800f16f476b816f00ae39ec04f800702a63b6c8f682230f860c2477480b1228e0a5403880731dc25bd4775429580ae39ec0b785bd1dae054c76d91ed06123ba405d92e1275e3bba058c16f0b7a3b5c02b8e7b000e054c76d91ed04461f0c1848ee9009e0a5444b80df1dc6004405d863104921a2c0998ef12ece02c426292f71de50a5602b8e7b06123ba404f81ff0865088e00880571cf616f476b800702a63b6c0b780bb00a6027c6c48d8722f6097c46a81330396088c76c8ee1241643640ce878084bf01c4037800f1dc23b649ad8248800f00441258007051a1f0c3e6917b114205bc2de8ed7038a3b6c8f681d31dde072c76c80b500ae39ec04f8d891b0e390412f82950aca3ba214ac04f088e00940ff820d0c62173c3458d7084bf05bc2de8ed7038a3b6c8f681d31dde015c73d84b904bd0a360b785bd1dae071476d91ed03a63bbc05d80571cf658a412fd3af1dd1001e0fb8ee30b7a3b5c0b780bb016a015c73d805311aa47048c4933f0f86481c00385af00c618c425a868b0961092e2de8ed702de02ec02b8e7b00e201bc0528ee11db24d6c8ac41f7802216f476b816f0176015c73d80df1db607148ac836d03a201c4037976883a316f476b816f01be3b6c0e280bb016a015c73d80532312001401791b32fce3ba2008c5bd1dae05bc05d80571cf63b9c0e880111dc6037c76d815303ee16f476b80571cf605bc0088ee301be3b6c0a98ee70176098c76e802d121e016c00687c3231a38746d3401182de02ec02b8e7b00a616f476b8ee703a2097c8e09207233e23543e1824b016a0974774828d1dbe0ddc44480fd0d16004496785af1ae10a3612585bd1dae3b9c0e880571cf6014c0b780bb04be23543e1825d1dd20a34013802d05273b74103809f08650a3612585bd1dae3b9c0e880571cf6014c0b780bb04be23543e1809f231236a476d829323d9097602b8e7b005e097212fc24b1dce16f476b80571cf6027c0388073000600340078ee11dd6097c76e820928ee3ba412e87c3231a45ec07e8edf04ca3b940ab8e1c84bb05bc05d80571cf6027c184805b23da097212fc16f1dce092c12f8edb23da015c73d800301763bc425e87c700bd097e02b8e7b00de3b640398eeb001a000c2de8ed703a205bc05d809f02a610d47099261030a1f0c3e4817b26be21c48c6881b07923bbc47f974f0c4e1062125c5bd1dae3b9c0e8816f0176015c73d809f06da097c76f824b00e201cc0068ee11dd6083c1468ee928ee3b7414a91ed1db6054c0d8429582de0034001836d0b7a3b5c05a82930f864634bf392ce8527015c73d816f01765f5402f428d84960034001836d0b7a3b5c0e8816f0176015c73d828d1dc6038c06f8eed1db612e40a9923d00b90a36125806f1db201cc77580711dc200341b685bd1dae07440b780571cf6027c14691ed1db6054c21a813916521fd40c2841d06210a36182836d0b7a3b5c0b780bb016a015c73d8d891b0e155425c80e5051a463409c81571dca0dfc1c582930f961f343db88a10abe0c2c28382b103f24ecc83e93bb0d7e55e439b429380ae0c2473d428d80ae39ec3e1830884970db42de8ed703a205bc05d80571cf6014c46a91c10f8620548cf828d04960c24774428d8b7a3b5c0e8816f0176015c73d8053013e3bb48f680e31db63b8c48f8435051a3b64bc78a36849716f476b81d100ae39ec0b780bb06da027c6c48d8704963b8c3d88ee506fe0e2c1498edd005a5f5494e4293840e46a2125c24b02dd097e2de8ed71dce07440b780bb00ae39ec91b836d0b7a3b5c77381d102de02ec05a80571cf6054c76d91ed04be0a4c7218ee8852700bc18484b9253a1f0c007917b0491097e02b8e7b02de16f476b82451dce074405d80b3013e36246c385af0eca0cacbd483a31db21a2c39a833502f6060c30b85bf22c64acc22784b5098a528c013805104664a74b49924a8497015c73d825b077505be04f816f04be153c77781d31dae092c0a3425f80ae39ec0b785bd1dae0744773825f03a63bbc6d2839484b3111c255424b82de171476b81d32eb105be0b78eed04be092c12c8edf05be015c73d97c7013e0a5477082931dd200bc25c8309253a1f0c039800f22f63bac124854906da46ec2348ee685270a54770816f1dda097c12582591dbe0b7c02b8e7b2f8e014c2238293238201cc7758549237602e477382fd1de60ca434583a11bf60e5e25a88348653096476f897312bd0a4e14a8ee102de3bb41258329052612b48dd80b909563b9c17e83a085270ca4903825f0496096476f97c70aa215247798eeb00e60e5c257868b05265d8c773439780ae39ec029824b2f8e097c12c8edf05be15247758073245245e405b82951dc20e5c77383cb0f0610b48c2836d07920f941248ed90022174c0b843cb8496096476f82df2f8e015c73d805304be152477580730fca21ec2a88ef3235e0ac405b82951dc236246c386d90d5a16ec2e196d0872f092c12c8edf05be) (ReplayFast.packedGroup 6 0x2f7a218c57b2d6222ec45c88b3119e448c6a8855903c6194a161c5af143a2844517857b2d620b0c891424b8b5e10bc20e85a70c32184c2188a270ab24a9c50e8a11145611841254431a54e10c469c8d4d08c210cc28885130aaa01d438081f90dd21404b3c8e30886712d444788ed19ce1b24380870301c6362a218c55903c64ab426d8623119a41b2217d44d083a169c30c86131aaa33d46a28d630bba17646668a330c8a34bc2ac81e30c4615ec32988d11166448c6b092a71aba07e4230900c883b2aa455586191506184c54a84db153a169c2ee85d914fe2a3c2ac857b0c4641b412588bb08c222cc55092a722462a9220cc73f29a655f439b44178dc2388a20acb8317310f2eab4955f16d50ef601182a7055a0bf49bb43bb89ea371a1d0c66f027d0e5601a80bf0312473c0b6439387ca4bc21c5c29d07ea0b5a1c4c4570a050e1e30c8d7c86eb08cca8243718dc21e5a195d09d2d650ca618b96e68623584ca549095090a55b2185c6e51b6d0be6232867685db12249b542e58dbe52c215bd2790cf50a561fc82311bc10a4e298852d08921412146d34307d10576085810f148500460088f371e4a0acc798415182a23d4c7da815d1d2d05460a88e8b02ae3e120a8c151029e3ada12fcd190c4e34ca12eceb904ba3e940ab8eaa84bb057c0aa8e98849b19b4ad6424b89b639acb5842498222088e983859c841f1dd430a81f78e7e583a0e8c3fb1ed106c60b18e6882df086c8fb4141853a1b1a09fc4f50d8d04f604980b301ae438c15440e58a5214bc058c0d7012502be1fb87770e7a380a056c7330e4a0e6a052c2352669027e4de89d9081210444e74057807e377a008c01120620adc80b401185720ad480a400d8a36457c00e9470800f03346ed40058b7a3b5c00280111dbe02b40038ee705c20dc46d38ee2800f004476f85bd1dae015c73d800d1db6054c002816f017602cc04f800704c63b7401697b700b63b843e1820f231a029413491b91bd102b600380111dbe00142de8ed702de02b477097b7252902b60568ee700223b7c2de8ed700ae39ec0068edb02a605bc05d809f041e029476c97db12c102b60b780e31dda004476f85bd1dae015c73d800d1db6054c00280af015602ec17797db1de6016c3e18417266102961f2920b2322060c30b96ca80230034002816f0166027c17682eb05ca3bcc7738ee100223b641f2920b0306185cb6582ab0dc210aa008c5bd1dae0044772800502de386477680571cf6003476d8153017636ac86187c92faa018a008c00505d63b9c1768ef302de386477685bd1dae015c73d800d1db6054c05d80111dba49843e688a11de212f40528c0912163bba052c0050b7a3b5c02b8e7b001a3b6c0a9816f0176004476e92610f8645ec8c682eb1dce02ac05a8d891b0e0db41c3837d027e09342d7868b1bc9004600282df04de3b8a006c16f01be001e771800505c23b9c16e8ee105c63bcc16f8edf015616f476b816f017602d402b8e7b013e36246c3869d20ee0e0c1c683931dca37940ab85af2f025e843e1400582de001c00291ed2f0e14dcbac4005800e015c052816f01ca00347758edb0b7a3b5c73d80ad1dbe00143e1918d22f6132441a91770b5e1a2cbca88fe801b16f476b80570a7a14ec00640059db602b476f85bd1dae015c73d8153014a05bc07280110176016c12e84c9000a3ba484b937f0d1616bcb1390c311fd02b60088007015a3b7410391d706e902b62de8ed700ae39ec0a980a51dc600440b780bb016649843e187cb23fe1edc0568ee1273202c477340ad8f961edc3e18887014a3b8c008816f017641bc83b868b1de60c2c48482b11dce385487287830d5a1b52052c011000e02b42de8ed702de02ec05980571cf6038c06f97611dda3b6c7798537014a054c7778edf181248dc7734011800e02b42de8ed702de02ec02b8e7b06da004476f878f000e0db40088edf027a14dc777855502de015c07285bf2f0d04f62de8ed702de015c73d8eed23da038c76d88fd1dc500461b680ad0b7a3b5c0b780bb00ae39ec0088edd014a3bb48f680e31db6054c93081b123560e243e191b90f6e463409f85af027a3bcc34e84c9241104f60b780a51dda038c77191ed1db614fc4848eef2f323b9a052c0571cf614dc29c8eef1de61a7420a401182de015c73d826304b609940088edb23da14dc252401180ae39ec1de8388801b3bcc0a08eee800f001c76f80110b7a3b5c0b780b300ae39ec00681571dca0e0c1328427014a04ce197966a814b04cc00880071dbe0034052816f0b7a3b5c02b8e7b02a63b6c06f8ee302ae3b941c18e1504ca3b7405d8053078e52bc83b8d98826700440038edf001a05bc2de8ed700ae39ec0a98edb02ae3b941c180b3084e07e49dd90d2814b015c73d85bd1dae055c772838302de02cc0a98edb084e072c76c83e3026500362de8ed7014a0be40528011000e3b7c006838d026705bc8f685bd1dae074c77781cb1db2015c73d8d891b0e10547208130801b05bc8f680a5051a1f2c47487c323fe16f476b81cb1db200440038edf001a074477180b300ae39ec8c98ee101623b7413293751dca1a2c77884bd0ed21aaa058c2030279029600880071dbe00340b780bb00ae39ec0299189004e00bc01682931dd100362de8ed702de02ec05980571cf601c403780a50006)) (q (ReplayFast.packedGroup 6 0xfe4a214db1818246726d6c3fd0f4e0fe43b387a52886522408489e49b5708d418d86890e0608b49cf870914ff29fc4024da988560bd4a324da7804200740964da38e661cc4697c143020526ae4d58d2f0766275a6ccc1672c2243cc4204a4d859e29326c4c22704660092167c2cf1b1229da098c91b0262096c19f4d898822293a6c3cb37135a44545994d83896a017a6bac3a5180534be4d58b2a98074c1c88d49bb864a059c08983d10be626ec2008621247d2cb608981e1217d0b2e1fa83fd17160b2ca244b2196422cb2522c0bf00fd20062018e84859f10142018a5485970ff41fa8b8b07ea0fe41fe82cb0bb24f549fe9499087a04442ed88011dfa0e9408988531156211cb9f845f059e20e63d08c609003176c3d187a92ad609241d98a26859f563c62d42cb8eae0ff41fc83f50bb6176445b83a505964f549fe973f059e5264124843d98061e8c3d48c32859f116423192a728150b2e1fc83fd0bb204a41fa85db0eae0b2c3bf88b7074a4b34167924f09ae386c848856f0e06145c28d880105a648049ea93fd1f0e5cfc41c87a30f42300c4f2815d087a2914089483983f259e45258f6d1ece12ec74342cf8eae1dfc1fa83fd0bb64acc16592cd0b0e1df43bd8d612e861cdc69782cf0d12149441c4d2f845a18143bf852f0d0234ba6b8cf6d2c6e3e9a6b1cd631adf27bc6b3c7a113c9358e3d487a3144d3586ba190f502f50b2e2ec87570b0e0ff41fa877d0ef659d427a974302f61cdc00c86611b5a4aac165808b06161b126aec325251923f67ef8fd11fb63e6447e8e9c9a8f118c1244b8b8b0e1dfc3be863d18524e4c5c586090a9a115c96486b902f6007c8f386932e5619c26a2c3a72ce534be8488d2e9a731afc39b4a9985d60b9c80d4885910a324454c81e1144534be40287029a33495c1a54b8b8b0e4e4cba1946097132e245c54cf78dc230a267ac4050219333639487210e5e1cd4be64cc981f60522629c7330e521cbc39a92352bd930f60bd860e8b6315ec31685b0987715ec880424b8c36092a34bc1c30d2d03f617580fc982b1cf4a8e4bbb89e25c8a1f6c3f507d92dbe03896be80c7031c0314b578a7259625a8c4c913252ca625e977a95c7186492d4ae18cce5b0a55fc66b2d2d2aa605e968a954b00a4b544aa1830e593a54ac613212510760d4841c951f065c2174a878eba5bc2541c06d2d1129fe06b96f8946f0feca724a3384125792517c3f72bc1287619c953294131d5435049f1a16e37c24ecc2dd157d26fe39f955a937b1dd495f49a9aa7626a24dbc6172341266622395d89327150c49247f78fee56624c8c04b223d25ce0e5969c92c3467c90397791c2101ee15a807a849b0824078804b004a0bec8738e6507c21b441268146905f0a9c1de882f016e4064256495f8c0a42f249ec2fd0d7a3992491c4c91b15247e08f8119270121c632b86a310e1245e2b2885c910b22140f181eb14e522164c989ea897f221425f490fa8620be2484c6172c7124161d68403111123ee31e92b291d7121cafd86830e621994b5a909b28b523462009118919f156426048cd84124ac2463c63f1bd51306b528461098121c643890e0916b058c30748b387fa35f2444c3272231221e97c815a90ff1d7ca4983350842509a43dc46510e2519a43bc30104fd21d624392a690e3490c45448638cae1a94347486185fe41bc1f4484782221672420c111032120e6a418e1a8f1f19e493c878e906f3ecc75a483180da014c05e9332905f0ab41538667016e12b2415c0b90c7e1bdcbe4463b8c7613e405c48238ebe55da410c3f72b35207618d94a9046a1c0c9cf8d8501ae201616c82d307ea4ac23fcc77f078a1f4645b872906c91f1ea178708835706ac0fc47b5809a5cba3d8d7271bfd1a4636486908f5f078c3cec13508d11e3e192834a8f0b3fc47d681531d650bfe17f82608ed3059c0f08403224a39c4742471195aa1ea457546dd89b617d435846db843e236442686d9ae0a19e236bc13f0e6259d2056c0ad0d411abe38d86c68d37134c247430386061e4c34d86af085605dc9ca46d5838a07ba357d32703791a6e30b93948d2f0564af8467b8212043c5334639a99a19c4877801b024918c632b874d0e2d17561928a86827b198409f840b2556082402382c90279174e23e86888ba31a8c7ce45cf9d92142c76345c79df23f0a2e1cdff095516f600d801f024d159617f842683eb02cc0fa4515932214540858111136d1456504810916ad13a608893e889cf01246d644e18a621854282852a899730f43cc44c388061044629446b8cea0184990846a894b14ec8f044898d6649441e7443188c21a94a4e8514885f03cc0be441d81a60b0e02280948497512412585d91a4a1ea463f424ba89a10742d486190c261dfc1258ce119ee33ac2bd86231406078c8c18bbb07b204d4875816302ce11a44598c1516a2234419781330ca64e3c968424b8c2610bca26824b0586136ca24857b0bba33244fc862320da22ec45990eb1d110b0e3c28d46849710bc2d7841d0c261dfc3bc873d096a092c16185e7086253c2234c109075205843fc9274886312d42d784db0af610c43118d510cba1d3423485f702c6059c619848917be04d42da88b1116a23bc35b828307de0c8444644898eb20cd4242cdff095d11a63a688bb116616d409a8433a306) (ReplayFast.packedGroup 6 0x3bce07c86c09de319b4b304eef8de24b12776c3e502fd3bae08e94da946b024416b8ec9062a0c7430e81bf0172159c51a84ef0a9613b47758c1102660afa775c01f0536060a73fd157028d173e2e78e7e8693495c1a44ee99d36057c7d34ead82ae0554756434986460d220e8c12103a21cd4b5a4ee7a67203ba772c10b05f13b8e46d880c9dc3187c3c04edf82425ad276ec613227d3b6e07685eb02d93b6639a85ac9daf0ff41684ec987fa024416c4eb982420fecb5a873506c93ad62408dc89d57160483a4e9d8e6e0f9cb494e9988c201e42ac92a29d2315ec7484e978d821b1c17e96929d130bec6664e8789ae41b2742c327064a2c7273dc567258139e60f08f6c8b6f56942db4e718eba172c380870312861e52737c42106e139ae28588649ca31e7ca6c4e4b9c963d5a727c9d505a139368078fed030e3e3a725cf5f031a061c7814e41a66a125271fc06d00e63c2a71dc6010a9655e2718d0031e7e06247f44df187ea0fa26f4c4db29e52c4e29a850b0aba2c4c03f4dada0e616b26ccd5ad2c05361e2bd8c649aeb1dd439b8d6b8b1e163401245c79df2171c77d850f1f91351e0a0854d1cdd33d6129827698070fd414e82d4851b0a341f84bf7a0fa45041cd4b2d8a9a58ea531c179019f163c08140a3819e028a4b1c06f12c529361f19742859f29341678a6295234ed46a64a7f8d464a0a535c73d1ad5291615f8a949457280c50b96cd145526eeb998004930b10a482048e5805603140ac805a903b0fe4118836a90271c24405c52d01aa1a423f1c29d2c8d1e3e1df91948e1b1cd42c18585167a074217cc4651cce0be236ec7290e661a82348c52d26de14a233bd4cd278519462bd81670db918deb6286428be71a9432b96a4859715ec311930484430ff4a4241db87fa36b411081db1cee36b416581db0442361c1fa85f3186218dc1d98a248c6f18dc0848a248c6f34dc0b381131096214c8f48811021a10e489245f38f5208820edc2210f52076a124c10907665834b9c41db85960ff41fa83f90bb21d5c1108d870562076c5488cff184a176c65d8a190766351c1248d3083b717640ed8a5d182e04440fc812913a60ecc0f08f630786453487b41db83b62a149f6898d0766300a0edc16703b617cc0848a048be728141d98b2c83b7059c2d78579022219446cc961103b6212c429910523d220444558e570be633d473c859b0a76143401a8a450c6e230c3e74651a30654d2110cd871b5a0b2c1fe83f504422fe46408a6d19261d5c2ec8c670afb044422dcd75116d088616583fd1b0e26146d68221191229ac64285d918ca116c641857d0bb6311a2bec65702221a9423194ce88b7088416583f507fa36b464485d918ca1d5c5fb8a6b1b0e0926a108459116e0e9412442218442111618d8235273e29fc3814221903a36b464d881d1b5a194463782210bae3142110c9851b5a207465086570efe0fe41fe865110260ac4850816718de0b2c6c386a50f4251243ae8a870442116433b88d723d204342008797082e37c43648ca51b0a1114a40856f1c6108863ae86a50cae15fc0b3896512ce16b408289ed0f1e078c1108191101a202c42788db11ca44148f481130cee26ec08683a908b61c342be84010fc61a443cb481d8ca20fe41fe89850bb2176c6218d8718d636b440993d51bd20c6c38481f90252277c40e81e318d21a947b64de98212277a409cde914e919466c38dad07fa0fd4158865114ea295ca6893df18051946088911b114622b488288130ca242844e794cb23062dea328c167224a1944ac04e3383c644526dbc74f2509361e1fe83f91b0e36dc59c94b3148536de71d81e303d628fa6c3cdb705960fe41fe83f50bb2361c3d48b27148638cc5af4d87947e361c5914e3b8f5226b2719cb53222a26ca718c08b05271dfc1494a7f87fa08d4a108709045a29fa6f8c621277e1e646544985930a37c270ed3d1223a20026fdc7a9186137063d48a24930b38746fd89851b8238c47198111021238ea719c7611c66176445b8d7518cd38ce7198c030226214c408912503c638ee2ec89de9c671d84a484e319b82261470e8dfb07fa38c43b088b7074a044c0b3884b10a647a44088cf5224a3454b3c4e31930a37ec08881090bb21ea45024e1d87ea345421e4dfb87f20fd46fd8b270f522c8a709cb450f522cba6fdc98505960fe46fd8b390bb226b40f18d869bf70fe44c28dc10bb21ea44d9961d16a537062ed89850ec20b2c1fc83f5014a176445b83a51b8237ec70987a91849384e7098e171a8e38663d48cba9c2f1ea46984e138f5233fa6e0c3f907ea2fdc59b8c471b82351c6324e118f5228626fdc7a916bd261616583fd130a29ac3d48a90930b36b41fe89851bf6460c54d498587ea0fe41fe8dad130a1ea452e8a43153654d44c685d924be2a126fdc3f907fa36b43d4898594ea460c5278a3f130a532c6f4c5d914cd36b61fe94890f4a36b26e0c0a5190536b63d38dfb1bd237046d682cb1902059c70886a70d52323c0528c8c9c233204a25875d1c220ede1db89e49c230c94089891d10961c3488291e90be649541e8491d923a044a707c75d088e5bc42564dfb8f4a1d9c3d39449189251a418d85711b0a1c0a6fac7a7191d37c668a94489bd30fd46f1c7a51bb71e9c5fc4dcba692469c8e24c0daa7230326e0c7671b6f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b742e14977965e31046278ad5064a087c144816b23a220f447882bd0a1a25da4e8d6e31fbe274436491130e0e109c059857293a31ea45758cc3175a3a1466286570c63100c53f4313a30646fc2ec8fdf221a0e9418989d1188a311c5978c4d17262b542bd83250c6250f24e8c5d90f522bac6618cbb1972195c2bd8c0486274b1c700885c849331448c183d118a209243a988c721220c4c400c7530652411c384431387a2314412487710c2607dc2c08d152db21d4c39e831b06525b8c384948d2f9a035c2658d6105a60c4cb32950f2d3509268c191bf0ee25b642ec89d11fda09244e088011c3127066228b2f18921ebc4ed480182ce1ea4400424997262eb458c8bab049227024e8ca59164a302c5be8c070f5e27427f6cfed14c941de370841706e210dc39487251de60faa435c65910d221ac46d81b911e619f415e850d0d6d22d626b88b4a0e323b493446078512181a2fac1670af617d2832c3230ba1418626d857b02ce4f142fb4ee7adb21cf430d8ee6a08f15bc2ab46378c6e4b1a2fac5f524d140c63ae863d0f313b9e1fb8ee69b9b3734656501982ce0f62452c16711493ce646b88ed2add3c0e2bf93848d7f3c0c9f3433f851225da189c7530e7a1dc42c0863f0b5a35fcb439685004a0cfc61e8d8900921cdc9e186bf0d720b4c8898313084d3806a9584268c8338043cd45cf8c8202e22e3c5c70b9e055c741d0191d06142c2848f389d07411c2878f3a8b9f173c74185090a1e3a0280ccf3d209614348245017aa5e1e6280ac1210f1d3be609095aa9de3087c2ea4801981627d45d68cb9075a100c4008fd511110b5e1fe82d69ce309f466082789c0b09f413c80431983036c0354cb59c5a4912655d7270b85312e13c8e0504f9261e4d78986908f16f41b443d187a23bc2420c0d501311e760f0879c87a30f446558c4b18a2384c59788471882345462686571a2a313439c92ed14ca31248c185e119822e4cb718e7113b621444258853189e1b240f194cb11e6531c40886b11082311c2ba84d702c63912423c465196a299442388ad10aa33068c18b93221a0e94b394cb58bc25b8c77c4cab98a21ce41e88e1319564bb43d48cc11a2a330c2f08cb50cae2d14b7d8cbb0af253248c18bac996b18f430a8cf70b0e5bca655ce1318a20f443d48cc1168a530c2f08cab216e18f453d96fb28da211c5d688ad10aa4f42655ccc12dc632d465550038dc20a74801500d8dc21c02801ccad0f293be685b8c4f0be2311a70ed30307664d024d7c111021626ba6a2c66d2b6532d666285f119752d26b3f839c87a332d41e88c510ea61ce43b88b490c2a17842c3863d19ee4b1c6a293d30c2135e61c7814496932d241e84d4582f6163c6b04cb587a2185c5a4cb490bc132ce2bb874d0cae4a12657d11d295530168c191bf175a112c5a24b498c7a4b1c959482b8dc213d41dd8b49175e0a64848911710552ebe37084f507764cb4b26872517530bec1b84b49816e02d477c4b478dc210dc3ca87270e4a1d7c30591932c852ba639f83fb267129fe144848894fb0e140a547118a6e15722bed1432b110f466288a7f07a232bc6028cb3188615f453c91bf16862ea40b38e1d021227ca2bec7390ee242048418b4315d22ea4a55884b23d241c414496e319690f46628918318a21c447098fdf1a2a3e943a985790afa312c5978c4d1726299408883250cae1d3c0b390a707a2569487f457d8af229f47f681670afa2004434884f168e35145a44b478cae35e22bec57d163129f653e8b4727162ebc0b38e1c9fdb1ea453d4d79864e1d3c6bc88009c2746fc628471198a21ce453f87712102420c7ef8cbd1f4a384c388821f064a34647f4c9db0f5227d2318c8550c613f7e5f787a9181534662bc810f1a3253ba7edc7290e660cc41b890e72c853f4637087190e3a0c6c1b89643210a4fd43824fc38ee2420c38c831b1d924a641048fc31f930abc95882fb0f2d3f0e3b8908306364a6438e86e1210a0a649608704998f0ff40489249037e135ca534c519f86331c6284fc38f4e1e946244fb38dc23e7428c870085af024416b4a7f94fe31043d48caa9b9b0bec3b8964d1b9a499253fca7f1de13e9e2df92c69de33bc46214ba9a3062ea2778c7a9196129fe53f8cbd2dc63bc47d2ce19188d3bc62f88c4f0f52331265ecc4b0f523302656cdc71de2590a53fca7f18821e9c6564cb7ac8a3e643804a7f94fe32f43d38c4694ff506c7d28cb71a2a15e42328fa718a2313c53f8c4c9f4f1e9c663c7a9198d32de65b87a718853e9637096450e023e74845802308ae590c885831b054d3e7637087012c8a5f243608dbd0e4a0dc27ccc75f25e63e3e6de87948be3136c232857926d222a445188f3220a339cadb85f08b23007c2c84dcd8e4e55e471d8dcc9ed31bdca574f5f8e9a195c6bc42a3a0ca41842f68fec827b1cec151872702790a8e27a86610d8e0a94b3a8ccb05460f7c24584772e413c96399833518121b0a151c4f521c615bc73d830b05461b12665d67502f2430427a83e50d5e1b146d2856f010a4d5209fc29d20f6050209ec3db0cc23c9409f813c87b70fdc984413f827e122c15283db1ae91e4665b879119953d5e6b5965b00493cfe38d87369e6f0cf419781249e631bc49894f258c2a1e02785c46518853c0e1148b3d0cda35d277cc4f91055) (q (ReplayFast.packedGroup 6 0x1e9c5ce90f321ae10ec5e3876b1232239c48a88ef109a23643d287a7178e1d9ca7a89e518ea25744ad8c8f24e2196495b81350d1e091c01d89b508b2316c22e8edf291207e4935944325022b7c10e80791fbe3c7c77f81d903be052407391709dbf186c38690dd16711c363868ede92ff52d44bf5281936a4552347c65d0d9a1a3a123c65d0d9e091a0e8c23903a1437648a884d122650eca6350c1a1ba43049a8498f931e517c9f58c8ca3cf2a1c8f340ad85e602b253dc3bf14f50f6e3bb83da946b0ff451a4e0f9c1e350a2d8c7490b61314e3908c5280f702f403d5249840e492293bc54b2f7907c606681f083a34a840e8526b875249da09fc3f5027d421633190849c7f01bc71f4e8987c23a22664c38f19912b8e2c18ae2a4cb06b42d48128905f41f4417514f8eee505a126d14f049911ae016846aa4c30cb49f2525f8ee25f8292dc0cb2f15001e0e48006a493006cba650fd85d65ea2730d14f24c907c60e481f0952f4b7c87e4a6f85ae3984924498f94de263c0f58a96a4af28fc4d681e3167125fe4bf8a42a49701346dc517f824e03cc8bf4cc38e6a0d4c925412f997213fc0978cc2892f2ab40268496a3a31cd42c28583167a0d9a48bc85d258e1d6c3738917084e47445d5525587f650d22c4c32d0ec60efc12d839f0e7e050c2c48b3ca4a31cd4925cae306622b5417694d2a31f10444444d87826a5a8c88c43d5884602e212acd8718c5086612a82188483116437a422f864e0f520e8c12103a25ad4120822e859b0b348c7421985360862922c1112ea5490e06b9092a4831dc4b6c523d89021a2268bc31b0e05331668b8cc4a46f5b1c915d06f05a10dd61fe808d06e9455618d83f9193241bc11891549c9f393c13d4b9f8036089cb174ad395a62e7a912c32901712fb65f6827e8ad315a43768706a3bb01e40b391dca1e75134879959306524402303c65d09b6181a910c63d09954876ac98c1ca42b15ac29584e109e24342908c7a70f4a53d43518c8e978f1d0c5e3425f84be1894a06520f8af249aa905d4b716d13b9e2eb8ee6a3f305e4ace4a63867a298a559c047156547d6526812f06c947b609083fb1d720d94241c48308e2534a8f5d1ed046e08a48f551ed87f637f41b5811d29a547ae1fd8eeb29a60d928f0c7a113dd47462649600a39f15dc94049819302270a8e6c42d238b0cbc1f9883f1cca0fa28dec04b0049211e1988846a3731e9cb8b51ab8f4e299a8d3c767246546862328c608c0f0c9c303519d946e1a1439995a8a32f0fe464c8231063641bc8b1d16305b12f1e3a28747178d444603c9110a3230ff48c85093a1260b428cac111291d464676482d9011a57da8c4d62d289145f61948260845f08bc8395103864e0a248814f038e7a3c0a8b1d2f904f5450e1e392f9050117f606b85fca223042c0024b25964a51348889163228545ce1338273073d458e68a8f992bf65ee28add0bd0f294566b3f9604a2af0ff499741c1958e57f40e05155a8f609ea8a3c7450e861e9c63c4445888a4f3a8a1d111227f1d9c2f15125af7237743ca42f785ee09fa891d6ab0171447e37b84fc9f331c047cc8702a23b1bb4380511785020e0c13d5111a1e65134883ca8721b2440605c90f7863e4fca879d0d70ece1e9c3d28c510d4e323a875c63d0c264aca871c7670bd1436621286ef25e5435e68a944c9c5318f471450d384723782865c23b04560092860c6630cca2b52525ca4b18e142fe3d394752809429e74981b91151311e623803696f31cec3b9866116f142866228708a13f43442df90e89567024c55995d4a1375ee43805097aafe0afa849c5fd05a942260129095210b11dc341507b9cf61c22830d09725ee1c02823c65d2a453fb687793b89fbf026404d8b69003a5ee2592cb2529e93b9eb3e8164936b52c40b286c9136937d635886c925e532de3708cb6964b1a8c59287a51be938668778b789c27307413d4dcdaa821a42698d4310cf9331e8488708998b2a446984cc3a706152c65c46398c725a6a65ec4cf0b5932eeb2686c4997316043098c4f987a03cc3074147828e0e7a323c0b50c8d31362128c4498931cf43ba85810e6d311e03b9214988b15a4add4c0d884a02e2603c29b05a13016b3f939c828f0cb41c2814701e20d9256ac12315a92fbe22394e897633ed40a98eb696930cd49d48b4923e12eae350854f2c3d139e29484e70a592c96592876718a21aa4a7a4b7d809e55ca592c4a3164a51321ccd2af028e0e62592c25b0ec61b9c963885d084a1a84334854f09562da405c487f8b0221fa250c6e710ba10945b484a101712c66079818095d748b4abe48a5914a044a56ac11b004902b63b182f505ee02b2067c175019d21fe39e87752a1e35a235fc75f08421afc43f4a7f81e20e7a50eca1d2aed29ee129822904f9299648095ab14b303cc09349d18f3e432a4bbc79f12ed27061fe944692ef092486546f58c3a331a379c6f30dea02e2261c977172625dc2618bee92ef30342019539176119de33b957e8f3b0c9c144906087a348d4156424998a2460c709877107a209246288ee70bb225dc3d48cb9175a27d453d879d168911a60f0846892ef2e4c4e08a6486271b846e68370849309243b883d118a21d4c39e9183237e5b8c88685d9074a32f47ef83130b02231c60e88010c2625dc4e886e7122e) (ReplayFast.packedGroup 6 0x2e8c5d38b9528a6548a4e6c1f91f0e10f43c482892cf22f2c4e681351f351b8e17982371d2a2f0437142bb95f20aec41e88a70b3a4f5212fccf904be167432b8d308dc7512433482f3046208a445b872522160a9c36186e3220136e69399448908f078c0f08c9285e73a543348363108e36e4033828104fa0bcc13084a322fd48de33a898ea2ff1ca445b85e29e870c6ca3e4ee9944a07a44f64e958cd2379e2ee944897830cbc8bf95aa976733645d9840918ad263698c8a809303029497d48378e7e4ce2334c8370cd11fe621481f9013e3d6c4c687a1132d19a698487f913020cbc8e6883f016648dc18b82290cd2218413f498193024c841b24981a64e08a411b929500421fe42d585a91302026c0498de70ade4344294498193024ca42f388b70eaa5a9a4c0d32706b208a411b9295004241cc21487f90e7e26045e08271016a1c1c52a94b71d2a4ab24c0c5ab0b5214c41ac8021047208a421481f90e7e4cc4261844f08a6311c65c87371586191474a84b1016e0984756815514223d0c77489809d5b027c9838eaca6630524994c5d928914c9e1b193218e5222dca24531998262ee466f876918bd19a63bb86691d2b1d549b344c3885207e426181552e8120de11893192c45055641b932102be055474a53219f3e055c753531997824be4989c0db05b11fe63fc93098bc23bf42f4530795a61a945c447f98ee651246be85a90ff14c163b98a6aa603548436052ff8042184c27d8c3ca5f728c44ca8a151436275c5148a010bea2692974c4fb19714b86a9b90e504fd379e5dd80249a7b379c69e4b5599ce2d5435852df8bc64b4c6d652d789e61b1a969c4d304fd4ae6ab0860a9d77188c12e4ead9d5a3aec80281531f7144564d187a1134d2f563118cd897834804035803f06d506b6ad580ef035a2ba252ac7790eea1dcc01b96b9257127365c88a5517aa273488a8bc0a5a315e43d952cfa7a6575c8bb4f558b7e4f4c54a4ed18bda3b426b8cd7102b2054c7aa4fc78eea576a7c8cfc71d353e2e7c897511f154b363b986671829403e03c84309d9b403c9a38ecca58b425434252c1ac6e3a6a95fca6b09253f1e7e684b91f8d40664d28b0115822b445848af7203228f294ad4d325294a7630c852e980b5efc94e80bd1e7929f653e8c04a05b0bf41534fb78e361b0a28cc51928e13ba61b7902d1f6e0ddc8134ead9d5a3ba295cc5310a014abe010801d024d36e66dc836a85830b04ac24147865a1d8c0a352ad9bfe009294dd29b24e14a8e015802900094a8606281f2a53f153c12c5237a40201ac091836a8cd31cfc19795ab246e1ccc334866b252b2b541b25283a3324824a575281826a2f8293ac4db2b05399e2318e672571495e512924b826a2f723dac04d0f6a008409352378b461cda8a5d14b047a492c1b54fd98eea3f62910d09529464b0a520c5811482112430751638636096c8b151b98ebe096c8b8d2c70dce2eaa8a1cc5b08ca319a881d701144d42de85b8fec863b0c7404a8c10a1bb0c043cb508182220d3251bc3fd146d40ce30c95128483446c9b4810504813fb63ae92209e1711847854fd98e764c2277fc77526113b7e84896db0171301e39492b11d121e5a1bac3752bed2c1e60e870484ab2c1c12a4b3b80460c6c6c483f5180d29062c09553270528de30e91889233076c3c0470f868a1c3c3b5467ba17a0afa1d8d3df0cf6277a08fc11f0232425218ec0b3063a333416840a5814a46e20efd0ef28c10296052914483b33fb409340a5814a07640ef82390d12116448c90f307611ef662a84db18c90ec63a38767246652247ac810b07621ef42ce4919a1ae08e4123c6890ece512491e8e0e83b31e9c879874713521dac48a884d03be1d9c0ec9335043648ec68a93cc83b343cc0ef80a503b25134a548767078e26a43a3876b122a2134194826112321d1c3b58915109a1d9c3d2824724652466afa85d71ce207e410d90052476495a052c7a703be239c879874713521dac48a884d0ece02943d28247a886091c4f240a58f4e077c05288e784724672052c76703b2077c05294a901de0ab43a390f313520f1c3b59033122a213447395f50bae51241948d1504c239c410d923b2885239e5f9828915b1029611a80a5233a076c48c41dfa9ea239c0ec90f30f4e51343a381df0ed615f448a88d9297209243d28a8718b626d660e8c26935f1e9c3d28c5a930f1dc48404919863648da473c8e7234d07de3b881f691cf239c3d381df1232435c0ec85d7130e53d487987470ed6245443388d90ece1e944bb948928922b7c7ec877118b629ac87583f31902440c5fc4987a1e61d1c3b5891511b21c3422c92b729e924660ec90d70bae465a473c74721e626a43b58915109a239c48c87a718d22b64a1e8b329233239c4d481d90f4e53d487987470ed6245442688d90ece4adc22c89192a3250f493a899d021228e248cc57f109a5ad408292752885239e8d387a7135243cc3a3876b122a213446c88e7043649c491d8b3a91cf07643b385d703b60c6c8a182d88d2b26bc4c38a4083eb07d472445d38472174a347c2f304c1117634a83f083b3076489f4247864656f210ed5a9146d07663b393ef0f4a1e9c0ec8b9d03bf0ec47ac41d98f4a1e9c5ce90f321ae07645e3876b122a213421d87a50f4e120491e90990436525c59c41d98f4a))) (q (ReplayFast.packedGroup 6 0x94c8394bc18ebe3e0ca4984211a8a456235fc83f07e60cb439f86be8d431d6c37886670d421bc43ad85650f2d2ba61df80a51782330c30d8ae899870efc0528a2b0dc22f043b3873f179633c46b1875d1c4615fc1898cd90f2a39841768cc302fe35cc0818fb69ac733c41df8a2b0dc21cfc69894b10bcd34c63708ce10e4a33e6b2186c119e71b84b2287012b9a008c8454cf1877e28ac3098bf1968e18fc5f84cd98afe1cfc1a9811b024633620bac61b02ea120c47d85e689071c3409083fb08e2120c59e836899cb184c2eb88fa99b31c6ca304bc1877e029451583a50ece1cfc5e58d1519b22f04189c6e10eba33dc1894ce18dc20c4e189879499b30efc0528a2b0ece2f2c61b8de3014a2ebc68a83a50ece1e9c66c8bc704aa1e949088b9d191e1dac1938657266d33665438c1d19a7309c2f44bcb87e61cfc99c8bcb2b5616a4645ca2b186b0fcc83b84230dc21c046229308979728ac1f98c2302661cfc99c85a91795308e1379644979728ac5e586e1022e047438d8fb70d820a9477584f717e33074b224bcb94560fcc39f93391f66345430f8cf7074a2f063d38bc7186e48cc3d292110afa316a5c1c23704520cbc515873f0e1a55242388d450bcd2e060f581e115352dfe13a870894772e04ba38a3a908f211c55b81eb15352b5e56b821715df10bc86d4ad7885e0fba55bc9ed108e29d2557c56b08f6597a515c0f7078a51224c1cc3514522f844448d268ff3054c7df46fd9452343469d8c35153e587464d46eb9dd22652347cd7125823a3a261d2092d4e1c020aace7b0a5903de07b83f307f236e4347834302aa130c2b587012892176c37e44c38986569ca2444c38d1e0d0c0aa86eb1b722b8c830434384721a14399836682ab055407b83f907f61bac949868f07e6130c1a194490bb607e40a484d302b605ec3fc487786ce0cc413e44c39bce05521aaca95142105563758db90b8e0554247957b047209f20aac0f71b721bac2e3887707f20fec949868f07e610a43bf877b0e7e28ac6bf968723a209f4ae6823706aa51dc8d48c3d02f61abca248757029207e4261815b1d5a05547ad8982945708e4afa869a943f1cfc8d483668dd71bac07b83f91b7251241f985db0992287a43bc70310ee2fb250fc6fd0e010bde17b8bca8dfb59f4bdc85510046114c9808e1a8dd71a3c07b877f289222dc39385ad2b4d1a6ea5496ab00d609f2347c0f707f61a3c2de83611b724c24266827c8d1f379c07b83612d56048c1ab8db90ef61cfc738806b04fa008c34785d9095d1a3e1098ac30bcd17fe021806a8b8f010c49d94bb00d5127e269827c88e738b46b9938286e73b641b342f785ee10442048bf085ef2dfc2028b94859b574c6e642bba4325cf429842ad8ce22b0a13ccaaf182506b605c8c1d00d20a020abc2cd012e57f437e40f781ee055c19791eb2c2e03bc33681ad089e1b0212fc1770c2e163427d860e84bb02dc21641ad81ee055c197961701de56ac3688105107e08dc11c822904363be43bb873f170651242ed86eb0dca565445b8861104235f413181ad25de1d0485d81a307de0a0c49e825f055a116434d92d304f20c1415d825d06dd0ab626684c9055a09745158a0e855b28442e38cd919d6188c670425f855a116434d82f704be3312156c4cd09922fb418282ad05ef097417942ad942233e42e38ad7055a446c8c38cd2855b37b445442798c8a27bc63f8c8b1d763252131c069063e2fb20abc0f723d60bdc5c1849f02ae08c418d8c9913aa09e20abcb8308e603dc17b849f23da2da400e8021004610a4156868f289252c445b85db012e1ca43aa81491bfa0d940828373208a40dc7a28fc104c6055c22484cf20aa142c82d437384364f541b9940b143e3e1a1b9c3731f0e1b2ca4a437399ca1e846784263843610a48229053206e3d147e081570a1a17fa0abcad7056a40fc13882631d8a40bc0ab8373138511ce2399098955f317c5dc8aef268a33ca347c0f705ee2e0c24f80a523da2abc55b868f116e176c39484151bfa0d9410d810517812f2ea6b8b80978315dc7c384c90e0e0c142cc90a70879127e00e802100463edc5e0823106360a6424f826104f12f06ae68702970703dca2488b726121ca4ac646fd81662fb217bc0f723d603dc5c185510046114c8eb8bc1289222dc394875506ca52dc37e805705ed2f069808231290d2e2611c840a9707113c8f543bd877a4b5a5c0cc33192a100c5ef4af98e4e22da532c66d260117fe2ff940b1f0e4f546738a1f11e233644539186882b10545e549cd803a008c96c8d750ee6140220ac41508222e0c5fa48858eae5122375c6df0dd64732371d71f05a119a633486e31a191a3e61193f1080a10245c0427d85021a3c13e47d18e4a4c02371c45f08c633b2334c46108c6334207bc0f71ac50dbe3d48a2685e71e8c6b34155813e10a40fc86451422445480390350512221207bc2f3046e08c474a86e301ee0cbc53240f78dc636e4a24866905e63a543e8823104520ab421485db046e08e410d81f9020a049c9578db514b203dc905809306de05541388c270bfe59e47fb8f9f1e323fd415a94e68bff502c7c393d50f461e8450f8c5a86df176c55b8b8915a6195c6ee836f0a33182c30885190bfe4e5a1b7c2cf0852176c0fc89cd04ba38c413882671ff20dbc61382551736) (q (ReplayFast.packedGroup 6 0x133c90e87089c47049c1df83c51ac61e7473b946f170207e4711817f2032392c03c8f1f0cea3c6a711c127077e0f146b1879d1cee51bc5c081f90bce134c6f6d01900f2378e0028e7d029e3bd23cecae514ea2e9462f8c7d180232243ce8ca49b9b08e41e285e31b7b48f42f34db995ca29d462f911118dd36a69408d269ae3294c546890514c1298e0998a631679344eb768ca08133526c42092190132026c13d80b30036098267acae514ea317c6448c0102ce01e47874cd983ee06d416c4c4f95ca29d45d28ca518be31f46448079026a136c77d4b4b974a04d463e4aad9afe2ab43384ae9a0fe45043cb478f8f1e27b2559ca7513da30046448c6f1c66324a555c6e10e0a59243604a3d98622f744828d22934b2b9456889a5158228f43b48b0094f71b0c362866d09f9291e03c81e11de91e3e4eb84031395049e0938295145602942f2c6e11a2d10ee37186c70d86007488f4181884e1e5a093c181024e08e421d83bf2182174c98440b1a8ae011405880930a5202d4a1c45a584720efc196825719e608e4860839d8ba61792093c1812132060411c843b077e44d402685a5065a37f441f878f024e03c4b94916907391e3e0c0823908760efc89a804d02364b122d2c181213210ec196818121a61dec39f875f155a08e41df9135009a169424884d3243a0a022d2c73f009a046c2d290950e6d13de0a780048877060411c8425a73e029220fc9bb1edd0b362d583668303435c0c042bb8ec6096c523418195d21cfc15d832d09ee06043bb83f3107e56ac4808229046e03cc01282cd0eca4b749f391a9083e03bc57784250c2a39ec29442cd89ee0aec196818107e62ba441f82292b5624040798237004a5a8421280ef15de18542788d6b059a1822212cae905760604b5084f7065a0fcc41f95ab1202058c082821b164a1094b348767155639443cf91e5217e49c47718192884b13dc15d818115d256ac08296a11b71060627b82bb164a2ba40c0843b084a59a477386190eca0cb439f878f0246046c559973d016229ec23a852f0fba4b7253dca7b00492ace3c7811b024611bc30c96690eca0cb45a5802308ea17d42988ab31bc12fde897839a96971d94196802504a636a41cd478f95c62fda237c6192cd21d94196873f0ee243645438ce51c3229aca1180b9183a39ec2968e472432021423a8025167a33d2212c2bb08760cb457484250f1e0fec08b8b4b093a4c22212c43b030213dc15d8b2515d24c242738765065a1cfc2b5920b08de109439f8dbc88df006c03387dd05591096348832d0e7e024c298846f17ee16f421290d097ef1cfc89091350ef6386459e44e78eca0cb439f877121b22a1c70c92610efe2e2ca11880b1cf6139a405c56b1016309a21dc181227e3b9c21d45f58e7e048c08d8c4e8303513457482bb1a26060427b966919ca1dc439f8e1902f62a1c280876717ee526c2fa4bf795d20aec68981810ee21cfc27b8e192cd205ec6728a870a021d9c89a96cf0beb1e943d3948927de316c5fc8adf23ba32020c0c2bb0e7e2ba419684f7143a094c3af8bf70ee2344cb348b250bea08dc62490730e6e43bc0c087a70f4a1d9ca4493ef17f22b7c7f28c808beb2ba415d832d1a2613dc89a9669023633643b387a529121e9c9f78c3718b62fe463a8adf0bea3202689c4f7057635c4689878f020a36e65928db89a270aec27b8d71164a344a6dec7790efe07648904d138ece2aac728879f0f4e344caf98c611dca27ba6dcc7671ca21e7c3d38d132be60be46304d7189ee0aec5928d710f1e04143b387a50f4e4fbc9198c3718b6196417c42ad893a0ab26b8c4f705762c946b887710e7e21c470c817b0ebe08dc114832d024e1d9c0fc87a529121e9c61b91a922863932438c7670f4a1e9c9198c3718ea450c4388c8e943b1d7c3b8882321de28726b8d44d05762ba486c913f19e72a1c8914bf1a7de48cc7338c36979719c4a0c4a659dce179a4dec5a926710e7e1968dfd073d13de27b944c877b1c6c1de80248d5f009427d86ae89ef32dc15d43658dc20dc43ca87011b7a591215dc767014a2f2c0528a2b0dc20aec380823704521dc4574873f06ca26f483984f714d636b41b0875d1c464dac730908d1b8d13de1898ce10fa21c9453284f71ae2590a4decae9014a28ac3708767137a52c498449bd94561cfc18989bc86cb28ac370873f06ca0d8499c8ad52c86371c39285f90f292b56194920286cb28ac7ed83650efe2fc215dca2b014a1b84574873f107e3f6c1b38dfd06c61dfc15d812302363edc38d907d0d821ed467994b11ce11ed6370812302361c6c3608fb7107e4ba427c8ad50542307405c870501ba09da15dc0a50dc236e471183130aca109ca5893c10f6a0aea6dcc0a50ece26f23e8c6e10fa2338438287252b9a590a6d6c6e10ace35c4b2187250c861e526b8d0e70c8610da3e8cce121161f424dec6e10e02177c5b48f9d0652468a320d6610c810e7e196839b226a20fc8b5839e884b2eec33889bc84af1d7c212825707350e7e1cf90a504ed1be63b9871b004a4b6436086c70df20a9a6b3d6af0b5a11343384c4f8ef633c40124a1fa3a236b4b5790ef143d312630985811892359ca3c8c4e9acf312476e90ef235133c623a92d9253a02c47234cd98ebe33946248cb91046094ca3c4cc38ebe1dc438d87372da6) (ReplayFast.packedGroup 6 0x47404c813306b20d5c7a18fdb023904ce08e8099103a3f6a08ed1bf0bc6047404c873f0b024bfc099811b02462cf4661871b2c8641bc3da4133826604742c092ff0c2602641b38edd046e124c65e900c8267026411c82cd1711047604c96170e7e047409985bd255e1f42099c11d0236048c38d80992c2e1b8467c411d81320d9cb0b873f019d045e1b382370452585c39f91d102061be2067cce115aa358a04cc73f077e28ac3b880cf0eba026411883f9023a0cbc099811703a237fc77541d18eba0a6c1f783e9033e108c16983192122173c6f5411d81320efc51581c1022e0efc515809904620fe413c8368822f29f404cc3bf1456033c3ae8771078a1cfc04c83f3065e045c2c389f1023a48c47168f551bfe17a453184c50b7a4264156411d819e0efc08b8cf71455045e04c832f07e6033c1df8a2b0e7e045c08e80ef15ae553c2de8aee823b026419780cf077e28ac39f8d45150e13f47ce411781320cbc1f983bf1456033c39f81330472045c04c8133077e308c515411781de24040ef817c81330efc51580cf0e7e02641a88353023a045c0e885871606518438d93d283a31cfc1df8a2b019e1d741a8835303a20d7c3b88497078a049c543831315d214041e6848399362e946508c5f18de300464484650cae1d3c1939574879b0f343d4938c879b5204a88923327de30dc3d48de309b637a432c8d4f17ba30c481c83cd1b6d0d4604c83bf1456033c85b835f077e28ac067875d0ee21cfc189848306a2077c6ff8b3c83bf162c0ef4483877e28ac39f80cf06260d7c04c83c5024e07441fd83690642120c64d8ba51942317c6378c8908ca1d3c32b95748907544491993ef186e1ea46f185790cb2353c6db8bdc87a306dc26591b10f8d0d7e473809883a302641fd80cf077e28ac1e281210c361c340e881758bae568cb438175030502661df8a2b019e1d743b883c5024e1cfc04c848307a22a1c1898fed0c0e0d7c2de81d90ad200fc70946078c5e3704303862f9b7227b2303d2330f52312454d43d189060efc04c83c5024e28ac067875d0ee21cfc2bf8ce51a620f44303810506be26942eb8c37049233945439713183a00443528c3919422a8c6a0876917c9181e1df8a2b0906033c39f8ce51a620f1409385d719ca30dc0bf8a87013209243038ca10d4a33d2303d71319ca14040bf81f917025204a8893ef0f52136c54d862f1fad120e0678483077e28ac11c83290d120f145438607062217a2303d10121bd120e11c86850e661a242d5823906d208e4344848d077e28ac672857f0eba0d3c342817f212a11c6081821d9ae6132a067c3bf145611c41fd80cf06be09e41df8a2b08e2033c10e8117023a03bc38d96451f3a1b84885921a843b11c4067835f07f60efc515821d04f30c6c66c421d88e2033c0908105077e0f14093821d0c2e09e4a7c859d08722e946508c7d18de300424183270e9e195c8e7459d96aa272a21cd46f2a1211942ce88a30f52215c51e427987f658b4515421d878a11c40678121024e04141df8a2b074a1cfc10e8d3104f1087623880cf06a60d7c10e42798c0e06eca7e85991152228c45688f310ae47a445787fd04f22b0451484391306275c1938b0d111234b468d926915ed275e4eb8c3918421d3c6c34ac1971e2f845608bd324d22fa2514caf314522d564eb832716192bce0b08da9026a34b468d8af724d230820ddcbbf1a0233f46878d0d18322bcc0dd83271ebd181e5728ba51942317c6008255191232943a7860695e72efc6888af3268a3062241cc7d230e31ba067c47107f60f1406782311ab1070618d8c992c8a0ca466640cf88e2120c30b83fb077e32d41e281c106a2033c62741c188e2120c30b83fb077e28ac1b487290662070446385691c25120e23883bf078a35c424180ef1706178a241c3bf1ae2049c1e2823904de086c515873f29f2120c6988b551bc75204232923296ab54449198a0727dd120e09383bf078a53e42388a2b0e7e1c3424184592d0e133c69887070d92373446b91e911da09e4a8893ef09b62d526e6c67d23ee195c6af4d71878a11c41fd8d5986d20ccc627c4830bc52c364e58a01145a28545068b018e9e195c2bb928689070f1424185e6953f4c3498b447188e229f61df91548ad3098417f90dc88e30f142f18471024e0f146e683bf01325c4c09383bf078a36d4523835f0ad1291e0fc8ae514ea2e9453e8c5e8ad307e473b9481170236d45238be700f22a7c2b44ab7a1161c0254fcf130cea3c7a523ca9f161a36a45234a7d98fa2adc03c8d588b3753f4232859b1146215c6b881e1252d26064c0879d134a294e4c681f91cee2e0403c8f012a221ea40b38c308ad3078403c85ab1e3511c61df8099078a28ac2b481331846178c1f9832f026624041398a7d078a049c2388a532e2511c653e83c51dba298c23885e694a7058c1e283bf024e05f40108503189e07e45c08b011bda378c03c8a53151a2a6c1ec8a929bdb33a45dc8cd707b2337a580cac115ee2c041ec8b088ad30f142b485e29ac71c94b214c49821600144d28079263115a609383c52e260efc0a58127077e0f146e694f91ac6026451587710e7e388c114823704e609bc1a890731bda184c62485e70ad232f49e187070f1a2a526f6c1f90f3a2e04a378ded1ced388e1e283bf1456388c718cedd0bce)))) (q (q (ReplayFast.packedGroup 6 0x1dc406780b10ebe039404c81170739046e2d28098822f0cb404c8a6b023655dc12985f482170cb412b812681cb033c058832d04ae1d7c04c87710e7e448489a8343045208dc08b810b024e386407241278dc239ec3804117975e2eec3388d74821702c40679135045244843bf875f065a02643b8873f0216045c2ef94b10ada202a08bc75f04f9042e37081f6816303dc39f809901621dc40e040b18162049c0ba40b181ee1d7404c87710e7e18645358ce50afe045c08d812306ae33c4a30810b0b5602c208bc0f70eba33940bf8099019e055c2bf8619022e49441b382291acd045e3ae86e11fb6045c2e0879483ef36b438040f781ee178a0abc0990472174caff869a81cb1dfc6cc8025077a51e422680e4819f02641df80cf27ee465a067c7710132033c137835b14d6334a067c77101321cfc0ab80cf038318545c58780819f049c067817483772ba45d481f682eb2acc6e0951124661ea454d961d1861055e2f180cf819e0efc3b880990e7e03dc2eb875d19ca15fc5438a6b02fe0d3c1ae873715c64d341768471021619c448d8c1d0243171c13d410b8cde1be207bca650131033e04c90c10ba617a204cc09901ee033c14c40f7a892033e04c80cf065e585c08580ef0216033c197873f0132585c8f583fb107e2f0477c8c8a819f026406780f723060482099c26717ee01aa090d449019f02640e091bf0216026406790150242178c24e91ea8243042c06790150bd1033e04c8133046e049c11c8121019e06ec08590b702ae2a1c280875d16e21dc439f848323d600840c183d106b2125c1e64121837604cc11c810b07f602640908eb90c3605d20ddc1330472086c09380cf02160264a7c85e723da06ea099c0cf02160fec04c812706d6495408282ad23d604cc24e8286855b049c04c810b24aa0fec1b1832106d6041409994f90b3a10e45d28ca118be31f45808c6e8267042c04c83fb2a49033e04c813302160fec04c873f1dfe07047ed80cf1bf907060e0961684c71564329410b813204cc131809902160cbcb0b883f046e56ac1f982ad14b22402156c263013230d40854263855a0264085883f046e08a419783f30eee1cfc3099295237e098c3ae92dd1c51098e04c810b2b560fcc1979617107e08dc08d86bf04524a5418c85e7059a108c131849b01710b3641f8229065e585c9d182cd278e592c970431982160fcc1568613106d0b368e286ef0f350ab60858099063203dc19782ad107e08a4b0b95ab07e62bbc11b873f0eee366433682cc86330264085883f045256ac11b82ad065e585c1f98aef0eee1cfc6a282cda52a3b82156c099055a0a648df82ad8bc60ab404c810b0b5256aa156c0990e7e042c197883f0452585cad583f326722bba14cd18301ed09f61969121226a1dec3bf8229047208dc50f42798cd21e42085c099021604cea5f80f6823b460c2f3410b8216047414a8fed01320474b0b83310266301c64c413381320474b0b873307f208c414a810b0eba09e421d411d82161d743b880990e7e2a1c189811d0c7a161c5c5879923ea5cb49118457137e132a08ec10b150e026408e832d04ae3074850809902664c2208ec11d0266042c39f831305321d743b880990e7e07642de8237007e09f208ec10b237e04cc5438099023a0cb412b8c1d214217a208ec1330216049c39f8313237e0a6404c811d04920b3411b82ad093a534a156c2290ee21cfc15642cd86ce21dc198833300ce1274012411d986e19a4166811d0d4a357c6878d4119de561c6a7413382160a6418c8127237e1cfc0858313053230dc1668a87026607e4b8985010b562e04a40951127de118426d900a8633175c1244133821615fc39f831305321d7404c8133065a44d489082290efe359a099c10b024e1cfc18991bf0532175c1248c370266086c18c413382662b9453a8ca118be324c3528e988633042c04c85d70afe1d741b3836b06621dfc2b48e050b590b36a40951127de3284649855909b64a9214cca87013208e4b559224850f092461b8bf10d4a344a13cc29903ef109c1b841bb9bc6373446f923311564384b854133850e04746e686a511ae30e46af8d4119de41c4587411da90254449f787a909b6527c58480791535042e8df81330e7e1dc408e810b03760cb43af85e3025e4b6465c41d1a21a178a0ddd1bf0bc604cc08581f9024e36d404c86130bce07dc7ef9713148e2f9c73b946f170201e478b8ef5075a1ea492b8bc8826746fc0858e310bc5042e099810b0ebe047404c832d04ae1dc439f81bb0b7a4abc85887370ce208e434496ab2c42564c05c41bb821604cc3af8099065a1dc439f811b0246208c12992ac82670264085832d0ebe0a540fc811d024e1cfc89a8239143a099c88692fb02b60e449798abd0f31042e08e810b037646fc0828127026653e424184390b3904ce58c81050132049c09996cf0f3a26945298dc08377042c08e91bf0246026409381bb03a208c41fc961706620c720e8cb19020a5b3c4c041bb8246046c11c92c48217047413c91bf01322074093879d06864bec0e881bb021639da13cc11d237e026440e81f9024e1e745f3827925f639dc5c0946f00f20b34a4d8b711e2e3c541d68be905122e3a166c36706d60cc43bf8373093e179a13cc0990685074637e92fb0f3a26944c6859b037504ce1fc914a823b) (q (ReplayFast.packedGroup 6 0x42b41e2459b8c2e43a47ab45918c7e582a2c4d4550305139e97c852e893f1c8c9ec43c589ea3ac2172c2e5013226a20ddc1bb2c850b9604c83c50d461aa4052849f0ce613843cf87a713a205041728ca287a30a0cb6e43c5893e02941e8944d09ce0fd414e83c51b8e108c277811689cf127c052944d09ce1b841e88fd10afa18dca2287a5178e02948a687a717f22e745368c81191e31d40b386570af6223487f88bf0c4217dc26b97c88afb1b840ed8417267205d421343d187a253721ffc417150e108c08b43d1814a127ca2684e706d24c141ff851d1dde18dc42e83d1259914763b394430f4e1e9410f8b9d20ca323a273c6e110564cb4398872519960dc2270c24902831b84a58413f89ea050409f87311995127e04c87a7135251141a1821b0f4a51345ce83230ba2127668a8c8e86870d0c1ba94f4891b076c1ff434f869e30421a1c0990f4e0d0c3d283b7876e2ce21a1c343135d0dce210885d0eee38640be43438132120c59283750ece0d0c19a944d0842123439e87a70f4a51b49798553093a510c42e83730c864a2c0ef817d27410dce39e86130c7a423c56f86db06e51276241849b88421d7c1b8448d8686120ca2684210ebe2c941ba87670f4e1e94a36862110ba0dc491993ef10e21f0431e8c8086871e9c2468483289a51141a18b250f4a45145fc83252aba537468a831b191e1d0c24d880f256d126e3d28bf9291219641ba845908c225dc38186c9025e175c640865118e9125e0848745123912363d394450686120c5928767092e4fbc3d287672912450c919848d256d125e52b835b17e5123693c961086871e9c1a143bf8cce50421a1c3430bca51321a1c48307fe0d0ca26875f0e7a5af4670434389062c943cf848d06862fcc5998ad9064a087c2e88d1518d50d0e2418b2508ca0efc24b8343135a2c94088933b1339125e51f8ef114710efe5918ac5077e295a246cb4115ce31c452584652675095e12b964289071d9c04c953d014a1d9c23887a70f4a51245ce8d150646323c2e8821f0bca5372238c09928890ebeb878b35075e2c6a1b9c91506e511be09a8b5a88d7043c70e444d8c26290210cc66b04310bae1bb82ea88771cf4aa7423d847a4672098c73124ed02c605881308873459c6b044258ea2361a1fdc54b0ced0fe63b98e9687e70264b6343ed813235a209ec77302790fa64458e9c84330cec10c43dd843e21aa1e8c3e11e490bae1758960879b12ec235439583860e521e2c29d07da4eb21dfc11126750ee693c9324876b0b8c26f439fae4e4b621bad335050d0d9e1da83b913650a1e212944d050e0d7e86c959322010a1ea26877106ce0a1cb6c83748557551c9d8428786ce438c143811f0d0d0a1e871944d073e0d9c342848d084a1d9c1af80ef21b20aac87992c50232179c5438da3183a0694143439f86ce5134212840b0cc21d7c3b8873b21b20d4c37083710d821e54210851d1c76455cb494373a28e1daa1b5c0c316250d9e212836b06ce0e943b3839f247a0dcc2f3439f81320d9c3b395f886cf0d9c1b587671b790d3e022834e86cf10941b5944d0ee20d9c04c90f319ca26bc3b387a50f4e3d649f794432912323c64081090e86197426d891d0ed62fe448a842111de37d21b3c40b16f20d9a1cec5772c690e462bd963486d71d9c2f18099084a1d9c1b583a52bf20dce86c8cf286d7026487983698ece510ca44835b2465047e398811f2d690d9e2468479244104be0978edc86c70144012436187fa3f621afc61b23110d765a98b4d168a117c752435b82224ad4a12876a86af04444f3967286a71b84b23412fa99a04ba1a8c77f05b10d3e37182c301660aba1a1cee50e1615f2199c1d30fed0c763b98f3e8633021ca1b42cd8af25442156cd271a76356cb588cec8533164448d4295a12a35d2143c01129b909f6144822884cf185411b42578cda1b843208dc684a7286c26d8a00847345dc97b86c4846f1dc43c0423193b61e9c4fb42299e7249c20fdc5711b0907de14e8d632005076662f8ca509b632220e0c20d1c0d055e3a8815682eb02cc18a82fb21260b54293870482af2e34ad041479bf63002093c7a71739048e0918bc90e9a2f92091c74f0ea234aa085c0e30ae503c60fd87c681330264058877707e60cbc08583bf0ec6096c1ee91211bc203c42c49576823734242328ce88163042c08d80b101320cb43b083bf04b60e6c1ee922d028616240918d15073d048e0918f0282370264058876102160cb41df825b073648b42c491348217026468a8a2a8163026493980b10132042c515832d0ec6096c1ee839b2aee45ac00f801901e2051c3bf92df0bcd042e68a809881ef1efc48240e580923042058c099077e245c51540998132460c04c91bf1455026604c83bf01620a54b509448813302c404c8a2b01ee1d7454385cb2981033e2c394608163512404c89872892026406780b104620fe4b0b8c990636083c394873306623f2455582d88163026406780b1065a095c072810b150e045c093811b09cd049e04c832d04ae2a1c08b877114d60d84860846e822f1b8473d8b068217039406780b1065a095c3af80990ee21cfc0858117024e18545dd88c702361d7c3b881d9009a0114270852f0ade468a08dc11b0161049e3b880cf01621d7c07280990216045c196873f024e4abc2de8bca824f) (ReplayFast.packedGroup 6 0x4ebc80e8f271fe212b42d785c50b76409c32781c91f5a015451182e105c60b7480f902b20361a4c70483e128221bc2511c9ff204a14dc03680bb09be577c283850b0bd6287e84e90228de30b8416e901f203644c43788c52943b12ec8144a0d830a06247ee80f326bd27fe07180dd04fd27de9a98f7493e73fc4759878502b21b447ba41e9940a07a44c441818ea606024f8ce7b26a918d631a8284837f1b9ca8f41b1837e0a0c0d843c5878a03ba466cec9119a4a6234ac69513e629e40848b4293db36ac30e83fd146e35f44f3c72b2d91276e14b82d48d5f05e435749d78f52288a1d7c117075e2d745e483a718f927463029660939702fc9de41038e621ccc08149bf8b5657a237ec36d029304d425a86fd1a8612bcb53802102923e4247dc61511f526ee38484cf0d110bfe17f89b981324ff24d4c1f901de109a17fc09905fe16e68c1944285ff16e417f821304221dc420f87390ea61dec39c8771158516e604c85b927b6510a2dcc09928861dc439c8753222615a448d85b91351107e04c944287170e2c20f49ab80365a7a4d4d1d700465eea181d389060526962f58644931b372441b4647a6aa191a4c3d4330225260e2bd862d1be5260632f875504ca54524bbc4110911258614495dd0225248641a96b2923f55141f8491da40a1c0a48bcb211681243e48784370dc21c04b4a8702921f50b427f957f0a9a1e6a10ec7530439039602780e4921b247cb5a447f841215ac486883708fe011c295893d0e0124362b595670cc24f1a3c8c791198a34a2480cc45213521de43b8f9c91cf1b84a2448d3822e2c7a445d2f71bf21c02444c0ef16e121de35e8ab690e32f7c1d38c9490d7082415392051e9e2dc241fcc8f10771e84651483784120264121482b8dc23e74b22900d01c6150426c96430e4a3e3c1b8482385123a4c41d956e903b52a4344804316fa564405995e2901f48ac1f9480b885200da3fec21f1b891fde65584aa8fa302641e347c7808e489c77f85fc8f8302cc21347bf8a6a142448647b587c646da3cec02f00ba5bdc0628ff28f23331469e4409944e271c20489e48ef737fc89247699a4a1e8c63a47639316284a3b0c6a5002113f696c84fc8e4702cc6e1470d9ed63aa40a78fa28dfb12c425780b52fa51be632982768de71bfcb5d46bfa99a0494a518a7e8c0f0ce487a4287a6a20a1a240c8a12ee5045e04c8116823f120408f86828ba73624169458b88425122228c7390ba50d9e19c858a86bf4664b3e84af08a2182208bc11706be52fa08bc1172306314208bc60706ce045a1d9d4a90e761dcc33086f90765190639d875f0dc20dc41a98795219a1084730854b0c02190a303c7a5022d1136a5495ff21110ecea54939f16f25594a3b8dc8822f045c8c18606822f045ca5f84b5230617a425a83a50c260ecc31e86bf25650ece25a811c822f460ca2191832a22460ca5f8117076612d48c185e8876752a468a873b0ebe1dc425a95f52bf641cca5187370caa198437e83a50de60ecc32082cb064a113237eca870959045e08b8c368df30cd43418685009e3662371c24315da5432354ce7b0a611a8e1928e908be747a436493a51b2516f61fe959a8983535498f44a18f4231fa1c5c00513760ae47bc4373a99a266213ec66d02e61c6c6c4808d0715098e0b38b62835b059c086415fa99a2b8a08bd18301320edc1d28607022e1a8c0af8335035a1d94a2194490f5251b421085bd06e227b4310863d23e2043c371816313fd06b61d294490ebe10841b8864082bf0edc04c81170d4612843798607074a51240af81ad0d52510c3d490d9150e27b460e80b9021e098c4dc8c2700d226c4490828084c719cc3528bf0835b512421c815f28920edc04c81170d461284379865713721a9423190d90b4a33dc3718e7b26d2243c4d8415f876e026422681170d46128437986570c0e0ecc3a6857728861ea4b1a89ed11464c0a08bc4a10ce60e9439e8117066a51243af84210b7a02bc1b891f10c8233941b94117876e026425086f3035a1d94a2490d9022e175c4dc4117813211345438c1d0ee2181c35294430f52057c53581171cf6076c354870515ca1b2410f827c82bf27b43528657136217cca3985590982237c26b815f11a6098c3108a950f2a1b840ec444d935630020d6c3b70132128437986570c0e19cc1d283b328921d343af90d90bce10e4773809928861ea46008325035a54440ec908688731d7c1b88c4d201906b639e80990b0206b40978439089906b64638099248221fc0d644bf88c212fc2f943b396ba28541d98c7c8de728b465083b316e51b8e5b18a1b07663222250c3a50942512435fc4a9258e1b9c86c8c1d0b9e1c1c06e97348c0f324c51283b316d5128630384a128911aa69eb8a3107663292351ca0d18de0ecc5ac469ba30648ca33bcc010cee32922dec75f0b791a1e91a86e28cef0cd42108e6c8cd71d7c7378ce08cd34904a2446538096090a328c4ef197519063af8421169118be37986c28c0f46e4a2443bf8ee60efa1dbc099076d162e2c58d2e8beb43645438e7b198d174e3b890828b8f39ec92345bd88424ea21dbc7a506cf0d9c1db451d85ca147404880a50ece0c6c6018fc3289114763b394490132345428e41bb8e4e1cc40dd451d8a3a53722d2d247150e30722ced16515490f1630e877307ee))) (q (q (ReplayFast.packedGroup 6 0x59fa050c0fb1af1017e4ff9025009a409c0698ff10c9e034405d8fad0f0a1b5440c91fb0abd013600186f113fe40942df804d1fe20a449d7902101423acc0e8879d005e1f0c3e2810723b20bc47ee805f1b2247f426e8f2680bf097c02f42f1a75e408437889ff009a02840e88eb30f3a1f0c43e82f10006409407f817d26be167212fd3af20421bc44ff804d01420744759879d0f8621f41788ff1000640940c4825f1fba408c07f817d073317ac9be40a185e201347f8800301a23c9c0508189031a3f747ba974303db00fc79b40a1a75e40844ff902501a23c9c28780db203a0bc400185bf009a3fc414886f11b221f3c3ec810711422d5c81581ed199229340508fad1db63f720f6c9ff204a034479393af204236443ea881b01b6407417880030b7e01347f882910e661ca405d8e1f1c42407c21a8a6903da39fc1cc8fad060704d452742f1a75e40840268ff10de227fc812818505e2036c068901d1e4e143c6c891270fb222845ab902b0606407c21a84cd18810bc61788fdd030a4ebc81080030b7e01347f882910de227fc8128eb303a21e740178dd70f8647f4793810709bb035480e84352a8e407c2f58cc9061305b40768fac85e306149d7902113fe40941788eb303a2375c02f42f1830a4ebc810804d1fe21bc44ff90250176036c068901d1e4e143c6c883e90fae1f643db88a116ae40ac181901f086a1372148c1c7038a407c6648fac84bf063417841d1809a16fc00187330e52387c7108e7f0f0901362df80030e661ca405a8e1f1c420364759825f2042013473f8fad029e19247ba85ab03a1013612f9021016a02cc715901d1c923c9c06c8eb300061ca439a86f113fe409470f8e2115521f0c8ff83090a0e142c811844913a255fc7ee86ad0c06240c0c58f7501ea01340128991042a404c148901a8c07000c05982b105720ad4809901b0416013caa282a686131bc455487c523b200a400187290e6a02ec0598e1f1c4249349a4807d05620ad41f49013030a406c7ee820b009e0fb4153818b2a8a11e41978da71ee9097e05a80b31c5640747248f2701b23acc00187290e6a1bc44ff90250176387c710850f0c063f7412f8dd7249a062c15882b91eea404c07a804b13220fb422086732645097e05980b51c923c9c06c8eb31c5640742df80030e661ca439a8e1f1c4239fc7d6814f1eea551c07a830905620ae415a90132036082c4c8885f054e097c444430993fe409428783088c0702cc05a8e491e4e27fc812850f1c56407406c8eb30b7e0fa443287cf10fa551c07c859d8bd616721f4c0030e661ca439a80b31c3e0ac415a83e88b3b4df481143e987d2406a2afceb30de2498a096c185013204b21cdcf75013203d44df436b8a6a408a178ca0d1ee904de2178fdc8007000c02fc05f1e4d000e00193af204216fc37889ff204a02ec28782f1203a037c06d8ff11d660dac1ca902b026e59f4b2e9022872b14e42af4137a04227fc812850f00ea40a40018e1f1c42382434c859d0a565504aa3910d0f2617ac30190f307363f7466b95b517720e5409b8fac86d73fc444d889923f647641b589f68b3b1804aa342f180064ebc81089ff204a143c7108e1f016a16fc18287e5099a3acc2ce864305e214e4811902b2cfa180470447e5a332170c34c87068b3b1bc44ff90250176471c55240038006158e4ff9025204e193c7f880d901be09fa184c6f10b3a2192031c5070a1e2cb4224902080bf0354068827e800727fc81290270a6e000c0319023089e158c79380d101aa3acc80e82e305ba017c815901b11362cb48fd851f0611158e81389ff204a14dc2b187d91142017a2b1d0270006018c811844f0ac63acc06d80d9203a3fc417182dd2056406c59686bd0a0e43449a493530c2a404c7ba96b7041246f22b1c9ff204a14dc378805f113612068fd8aa486d7016437884811551018e4ff90250a6e1bc41b5889b113247ec00a91d900c6407406a80df01b63c9c7f88eb30a164d4c55484c79eea12063c2824d8b8a4c6a031c6f113fe409470f8e2105c20b8c16e901f2056406c0318f270a164d248098209090240840278aa51d66036412689f71fe112069be8d910bd617b40c28eed1fb9093605a8447098e009425690c70d264ee2031d01b0de227fc8128e1f01a2034c7598ff12052018c59488e50f0a404c7ba82c904990c26184902086d71bc44ff9025017615742858f2701aa5dcc80e400393fe4094813853700163c9c06880d300be3acc0298ff113fe409429b86f10176225c00189630f0a4f247ee400380a6226c44b91fb000e000c02e405f8de227fc81280bb0ac5002e4ff9025204e14dc37880bb016a01b40058fad00aa074c46a87e5112e232c2ae85070a1e142c8109023213a17acbf38632801727fc81290270a6e1bc405d80b50166002c7f880d91c563acc80e802900be12043e6400b80da27fc81290270a6e1bc4059896b0b5e287c43e800700a600040058eb301b6407451190230a160dac27282b105720ad435690131cca406a511c0531d6601a441a4a1f8de227fc81280bb016a225c2ae850f1c8640824b5d027039201b44ff90250a6e1bc405d896b11aa577c44b85eb0aba141c2858a1e92d71bc40298eb300d217144b546f1896a27fc81280b51c3e388481484bd096e3acc81080db01a2036402184471c86) (ReplayFast.packedGroup 6 0x1ee0098f75031600040e781cd204e407c2a591bb279601ea0e2c1c500263dd40c68003000258ac3f7919f23b220649a985070a1a408426894a11396409a0e8c0131eea141c28d93531e4d06d60658e588357141c285849100923c9a056c0ad04fd06a62668dae83135bdc94887be829f153cb3e8c590c0a2b84325413b8bd610ba003c0071d6504de283851f06d6157203dd01b00f64072096d02b05c64072050caa9017a3742009c0130992028207ac2db0171037e759800300c1034e0668003159e226a055ce3d12e502062a780f920460e6432140579d66000c5674013a04a00040408057015640847f880cd014212d400196f70f9a228406980df0026409c327871081bf0004283850f05863c9a009c0130b7e178c2df854f01b7443432440d3800602ac81096f70f92206c7f880cd002638840c28dd71e4e06cc0cf81b51fba070c0f7864f204e16fc6be85e2815713140504081a04a028404084c520410206000805703f2000c0c281a90101028600993088103375c793407fa3f6018e929902880bf141c6c5401380be40942c980010b56168c81080130bae01fc28380570142000c70f8e21019200bcb7b87c50f9a2204450846708da11042219023205259f41ca86752056404c70586991321004e02f90250026018c2ec80808027017c81285ab204202842c98003000227d4b0c8eb3005e5bdc3e187c5231a2204233846d0026110c3399023049220d4b6b89f90b5e1714813862902763eb2050c0010972015e02b8eb2810316ac81080030a1e3c9c97c8eb3097208c203fc07f0006175c2ee9703142901fe02f90250b5e018c2d785dd0b5640842d180030002387c2668eb320525bdc3e1810700fe143c2848f272046107402282c3213a113c9e9967d1fe206140cf81190bd60efc7ee814503860c2203fc00321e62802031c5ab2042017c81285930006000402b88351d66408c25c802f2dee14242218f510f89017e000805f1b1616ac810807f2046110c02f8593000624442eb85dd1d6640a41e6901300c63e7481180031c3e43cc5008a310a1a136c79387c71435018e03195d3152901fe02f80010a824aa2031c0030c8a2844813405f8a0e164c71085ab00be06ac535405fa04224447598ff1143a0314264802f000601743e187c5231a220423384410026150c25585af0b8a23fc7d6404da61222dc39396b48007000c019cff1000207f2014c4b72051002e29c85372056582481340038002000c759800b1f5a053402b8f748017000c759800125ce00646ef400789a6010c7388271197d000e0eb805902b2131a000c0030e52018c7f880011e4e03447598007030a002c0ac89f31eea0cb402286be8017000479380d11d66013481380631fe227fc81286f12fa2498a003c0011e4e035480e804d204e018c7f889ff204a193c29b86f1061e0004793805f01aa4074068804d204e018c7f881c913fe40943278003017607c40f78435203e0e3c4f94001809a409c0318ff113fe409432785370de202ec036807f0aba226444b889d23b2206c00581f100fa00040198029000e404c7598271203a0c1c040400b81423dd40318ff1001606140c4813680ff27fc812850f00fe4082050c9ff204a013481380631fe2193c29b86f1017600c40c6825f204201fc64b807c80ff002c4ff9025016a141c28592f52045018e0269027000602d40598e4901be3c9c80e80631eea0284401807f05620ad41f4901b1fba073c10a82a7031603ac6b6407f81421f4c05980b51c923c9c06c8eb30052002c4ff902501763834735807f2042408c28392f48143018c7ba80b3016a392479380d91d66000c37891fb1552053c1488fac80c7002c0269027151e3f740e7800300c6082c05980b51c923c9c03680d91d6600a406f901d13fe409402690270a6e1bc45528c050f8a0b8417182dd23b2407c815901b1d120f8415386bd056239ac8114063816602d47248f2700da0364759802901be40744ff9025009a409c29b86f10176404c5528c0505721f1417182dd23b240ac80d8e6b00fe018c811400b8bd6002c0508fdd01563c9c0c4818b1fe23dd406c80df01a6012c13b40d3800617ac00580a11fba02ac793818b1eea03d40269383025902ae02680030e6a17ac050860b0c2a1dfc9c186111fba002c0c280d31fe2061c7ba80f5008a5b3cb368359065e534c19884fb069d0286005818513fe409402690270a6e000c07f8a4d02f6407c1f3833503aa406c0508f2701a203540698eb3203a3fc45b7864f086a206c4f992a08143000c005818501fe05ec1f3901b00e2293480f8a99009a409c0ea80a11d6603647f8818d03da3dd2050c9ff204a013481385370de200a4bdf400b801601342b1400b83a23c9c02680a10156002a050c0bb13fe4094378804d204e14dc0e88f2701423fc406c8eb301b6097c81082f10c65036e24088c48143074479389ff204a0134813853700061bc405d864f0392036c80f80a11f5a097c81082f10c6623148cf962b07350bc605a97e684bf143c64b8d9081b7013481381c913fe409432781d7000602ec12f81ef03e210d480e80db0f0a0a4607d92e684bf013481389ff204a1bc4be7881e83a327fc812804d204e14dc00180bb01a203540698eb3203a3fc4029864f0392017c050901f086a0b840f888151186258c3198fdd0b5e)) (q (ReplayFast.packedGroup 6 0x17400390230056408422180131eea00e4005853b039201cc00180011c3e388403f85af0b8a03d47d687ef21860154074801514b6005c9ae80c5203a3acc18b803c80bf010c00390230056408422180131eea002c29d80811e4e001c811853b0002387c710807f01ea1fbc00a805f09c50206221850d26a63354271407f9b1a00740108d8b0a4e1e040d2817b211e024a021c043000e408c01590210886002c0098f751fba17b4550880903ba1294286845f1e4e1a5c03dd2f91d65010e0098f750056408401c800b000e408c00180431fba03ac0c385ed00f60452026c50d102d010e02e802b2042001c811800b0a76072403980030102013405080a300863acc029807f2381010e0218d8f1e4d028e0f281e718cd02860408003005601344c4404380ba00ac81080072046002c29d81c900e6004c7ba80bf031a14340558042809b4084003902300263dd400180011dba3aac0be936b0032039c04a804c810300ac00980a101025ad405795ee814301740098f750056408401c80072046002c29d81c900e6000c75980c51b3d02060159021000e408c00180810a8e159c0508f270a1a27ea050cd172bf902060158007000215cc30e8d8f0a5d01ee3f58aa080bb0174bda901c80bb000417082e3203e1f6c815403d807a07fc003902304e2404c101901b058a483415485070d5a1392015c0131eea01747d6807b2c56430c3e4802b11ca3aca015c05d1f5a01ec040802b096a001c8118001038a3c9c2928acb0ae60c6c2a3812c8103002c02e8fad00f6004c7ba80e9000e408c29d81c900e6000c8d9935d017e4074793831b159501ee2d7968c80bb1714b46402b80f6001c811800b00263dd4001800100a600ac062805d0f86093c16d916e80f724ec759404d809a3c9a031c185026e4baa026c50d1b35010eb7e92288017002c813403180263dd40c680308017001c811807300263dd40018001275e16fc81080390886002c81280cd0a6a142402184b5099a3acc81496f726461f0c3e68675020e21f4450901309ca020405186ad1fba407416080eb03861dbc6cf91b50516406a021d19b208616fc2a78013275e177c76e8642801716fc2a784c90ae612ac8cd816d0c2a266482185de800f004c7ba800b1fe2001c793818d0062132402196d7204d010e0058ff1000e3c9c0098f75031a00c42a0800109925e1407a87ef23b201ea003c00b1fe2010c81381c9009a146c81280430a42001c81080031c3e38840318185015a02843e196f71d66246490c40ad809a146c812800b1fe2010c813864f0a6e03342838397106a157426680d31d65010e0058ff100263dd4b6b85bf015a12d42668fdd1d661a5c2f5804280c7002c7f880cd0006409c031864f03dd02b62df814e8157000c493404d809a16fc026800b1fe2004c7ba8397213a20d496a85eb099a3f7434b8eb2809b002c7f8804d204a033400390210006409c0e4864f00c607bc0c28e2f1d6612e4069890a80c7001c8108003103220548fd80a12dee3acc2668834809b0004491400b809a3c9c005851b16a1002e00085490172000400190250156018c2a4967d205202b47d6868b000e408475996f70f9623a43db91fb0972032402982db00164d6480e400b8002002c17a84d9203e212480d40ad829602b405c40ab800e408400180a10f865bdc0318eb2814346342df80f5204d018e0268f27099a4be2026c0070026013403180a10062061485440a18a821354492934d2611018e02680072042000c75980bd0b7e409c07a90c30f92018a026c3970026001c7ba80ab1fba062c018804d1d66408401c80030142141c0e7404d89aa179c02681f881575e14b3f8fad01f2409c0e980131eea01540368007204200e40009025018614dc2a48835017212d426682db2272037a003c0ab1e4e001c0eb40ab8156075a0e8c3fd267101ee0e885728087153c22785050002377433380b90c9618bc8dd86fa8063409403d81ed0186004c7ba8031000613342df85c5204e3eb407a80e90fde47648a98d9100fa045481085070b26010c6c041ed80f6409406180131eea00c403a84cd106a408c285853500fa1f3c3ec887d114215840f68833275e3fc4327902683db133441a9023204a000c810852b26fa17ac0b690270c4627f20b6c54f0c8501ee81280131eea00c40018eb31bae40840b68aa901421f0c3e685070a16041c4509023000e07b481380f92d223f742f58aa100f63fc20f6c90b0065075e262883482db409475984bd205103d60098f75000616bc2e297111f5902ae000851f25d6012426291772dae42749e9859b157e18ea003c4c50b5e004c7ba8003000202acb6b85c5204e3eb40e9959921861f245548006815712d4b6b84b50002409c07a85ff015503d625a8549106a00040b6909d0bd603d42b9902481eb16bc0098f750006000429b85c51f5a0ccc2ad864f01ea3fc4793819925d505b625a88350b5e152428b851f204a3c9c061853701ea17147d640f580da004c7ba8003000203a40e980f5236502ae759816d096a20d42d780131eea00ac0018fdd03ae141c28b851f204a171479380c31f5a062c055807c83af45dc2248549106a488c333909d27064574247416d896a5b5a03dc0131eea062c07587c30f8a041c8ec807b02d9073e0098f751fba062c7598003000240846eb89232049) (ReplayFast.packedGroup 6 0x480434440f58d121a0c33190ca81e3277c3d18a0e81d727743d18a0281432a9c54984db1501022e1298a30809f57243424047923a591a021c01f23f1001e02183c5000e1dd430a80eb0086011c27a80a1027a20dc23f804d2a1e04b2023c115020e5db400380430eea1854075808b009a257c276813701e203d41f68047009e4854b6b41378412216a083c1150086022c00387750c2a03ac02688130ace041c43f8093110a1922096c10729d614a208ac00700861dd430a80eb0116013415f8a451026041e2b594eb23aa14ba045c043000e08ac42d823b1ad64214003823b2a8a11340bc8e4507e213b460e96072981001e003873b027a1a1434495ff0e621ccc3928665052a05e472284ed2a524602003c08b000e028630a84f50dae0e841dd86c70d8a1abc39886e5061639ec30480850c8d001e003804301de1854050831f062e39ec34840a1808603bc30a8007184e1c0c3848e7b060209ec90c81210a5d001e04587750c2a03ac27684f1057e181407a80a100360ceca8d891f000e307438140f5857e1ca41f88c1d01ea001c38140a18c2a022c3ba80eb057e181407884ed014203d6a608c1d23e503c63be872107dd0286a3c87750c2a03ac15f976d09e213b404580430a0e0f6c39b9545004e03c40498e1b0ad6146c28b94492ba61764a608c1d02520b6c05085150d2a266c3b0897c814300141c58db11f023d847b892371ef9024e19494c08117185404584f50142024a075c73f261502863ba83df0c0a1e0439f82be8127010c04584f510b60a7c10b821509e21854049976d01421dd473d87010f261e341f5877d0e6d0286021808b09ea185427880932eda216c27680a10e12386c07584a3257103ae10b8215003618543ba84d90c92035460a8e410a610286021808b09ea216c14f8e7a81271dd428c82bf0e3e4c2a045c0430c2a1dd4045878107ae0f7c306924f1c8a16042c6809326aa14bc2b58567092a006c07540938c2a010c04583db0eea1e041ef860d249e39142c083d70142024c348801b0ad6159c075c0eb05fa0aa4ae785de81d7391439386150c1a1dd43cb843e814303542b787088117185438f8609011602849aa408b8e3e1854304808b0143159c2b784d927621c0a045c71f1d62010c30a95430d21010e1fa80f50636010c16c82d101160a5c9d880a08087010c30a83f50eea1e0407a8d7d01d60a5c16489f081d70c6c39083f505aa37c40458da50e0a159c1ea9448808703d41fa86150eea181427680430f020fd4390831b25fa0fbc8dd808b0ade03aa021c0f509e213b4302861507ea007c00c833d2e420fbc8dd9091052e022c16c86a9003218543ba932f184e010a07ac0f50c2a1dd41fa90ad0c1103d609f820f057d03ae1fa82d505b214c414d947681bf05dc30b908f29263974390831b118e26dcb1e83d518120c6438240d39b6a56d49b540cd81322daa064c1172a6a026405f89b3075a2ce205fc117017e54d404c8b1c817f1ea41d280ad221a045c3d08ba6817b02d485a40ad8132234a055c04501e6067c09240a388420cd414640a19cf61c12040c0dd0e11018e03189ac80ff3074400407b8d06114c84d40638f5226ca02fc7a9005501762bc824080af18741fe809103620b5a026c023003a090a021d2bf29d500f69539335009e3602018cec30ff24022015cc6700622a14015809916a628140fc8129021239e2018c0311a0a00ce68a93d4806300cc67d92330bb632c40188af107fa48cc18d8d172b361c2467f85550a8e4f5422896e30652333c6838edf09b608d49528d02806716bc2f0803327a900ae9f18d0b005600cc919918300622bc465886a51a060c6c11a89ed103a57da019c017246500c60188c6680171974365800a8063542c9ee869b177a00c460b83272dc63454b708d071a0a1b2432e8630806348cc9ea809916a61a6c5de82b12dc6005c0778a050bc22a14935810903c22a1c4298c1d102220040ca8079199d00ae68a8d04805324147ea9344802f5b8487b8d8480273114663400b85120c9c4bb4001800200ca003c5530f2630fa001c3e52b15000600b902500623c9c01490210002000c28392eb0092025c1fe802b000e408c71084470356124c30d932e8007005c0188f270056000c029807a8007002c00b90250c9e033400390230a76072403984df002e00c47938029204200ac00590250c9e033400390230a76072400180131f5a00f481582e305d2407480d9371030a4d9201ec4470b8a53a2009c03d203a004c7ba80e900524084015801700623c9c00590250c9e033400390230a76072400185611136227c44e919f1192206cb15813903de07cc2d7836d030a101c7218d4326e2407c2a8825d0d1640ac94787830da500f60098f7500524084015800b002e409432780cd000e408c29d81c900e60ed481585611136467cb1585af17dd00a60158017001640943278007204614ec0e480131eea000c22185090052026401c80cd0aba226c44e88831036119c0f78111168900ae0058017204a193c0039023000600ac8108189099a3aca015c4b5002e00c4793800b204a193c06681c90006000426980571032226c03181ee802f132402e802b2042002c0e480072046004c7ba800300be005c79380bf0a1a4d4c02687d30f9e188c8cf824f2c56014c7d68eb30a8603d40d440178086))))) (q (q (q (ReplayFast.packedGroup 6 0x2ac40d595e7167204f48c18b1d1d0a0ca431886c9030106aea228b6b032a2d7c9eb8a43035604f40b391830cba51145b58ab1163a3a143a7822f10d223e42bc857b005617645ad41aba88a2dac3a985cb1cf606ac88e8c1c835751144008b6a835351148c18b6a833f045c1e541958ea6231c0494191a23a331a0c5c3f5062a276a01cc21f0cb20c941448285280e05ac428884b007206e447991e9057a3a4c35986b71b2603040c5850d05de14f40e691c8831b0a2408b811312c217cc425416d864a087c1428851109623cc8f4926d0f0e572a0a7d26d1f8a572a09ec13d170e06a404c8b27229a053c6ed8c310356274a0a7c191009f013c08b816d170d013e5fc804f033d05262568e0f0cc61a0a027c14f029230b48c1804e82932fe40a4813f0056302c345809923062c9c5c394ad229a214c45589d308d61e8c68c931d183e30cc612845f11f6303a0a4c18d029e086c04c8b270d12116409f802b23064534ae289d2827f0524618814f18160264593813f170e1d1c1d58195185a1a9c3b58915109a51fc14381051c4d04fe0a481b1029e30c40df813e836305242f3814f185a05246188b25022e1d0c3b58915109a091c10d8099164e08d41a68105269e303c1a287152bf6432ca5495f511720ecc1b38c2f02c6274c83c8109184a553452e4149829e1764afd918302f605220cac79f1a2a30ca0a7c14f031b376c618414f985606348c1814e827b376c09e418d9bb630c48c18ddb1862303c04c8b271856302c4e98195185a052432b86a50056043c17c414993a606346158c2d0bb2177460586a5183e2e1c0a48c0a831b17640c641ab8bba176c01594bd183d06a604c8b2702db0e9c5fc414f970e0264593814f18620eac28e414f81322c9c8a68b8717f2053c617816d159a345c9fb831b1816233421e8a5d1a2e1b2418d8bf901322c9c68a89d3185a49ac352846910a258cc09a848d183d05b604c8b27074e557410f87a3186634544e98c2d0d4a302c2ee85db02da307a0a7cbf92dc6053a0cfc7a7186106560ca84b513a61d545c385d90132307c5938bf9026a11a452e861b033e06a4963885d0dce15945d541a997f22e1c6198a3b085250746e7821f11662b320cfc21d0879065601584630192274c04c8b27229a57120c8c099164d013e99a92a704361314223817b0bb2013a0c6c5dd2bf6130c0bdd04313024cd20b6c46b0055013e5c380c913a61d5c015865f1a2a4a9c01e804f0952116423b85bb02da2c9c0878349263905b6214841880f711f4a14856b00f505866d5831b137646420a7c7a3186504fe3cf8c32827b460c6184139833207d2097c0210621047e2ee80cd819a54446f3811f0bba0264309873d027a086c91e8139211e04fca34856b099e04ba09fc6e1168e18fc8488702827b1774a428137108e02b404c9443027a04fc21c83c6827f184c2c0813702120d344298811032a064403a8163155e183c1fd9382827b177409b884703f202b404c94430bae04f43d48a9b02120d347b18853299a1fec0b0813f21b23454480413d8bba04dc42381f9015a0264a2185d7192631f453a81090f5e0d347b18ba510a616ac86c88111ffa31140ca900100ea143c5579480823f02642eb873d023e490409e814f0ebe21fc86c875f118e02e43ba8c1d00d22da413d82810dce0dfc6f2414f8bba02b404c86130b0204dc2eb8473078e04fc7d48fb910fe0134371875b040e344c7d6868d2f723eea09fcb4b0f52492c691413da482047c2ee80990273510c61b821f17f503362ee813902f603342eb85dd027205ec691857b02ca135c2f5873d031a2f7409e8d53027e05b43b88d150ebe053c6a786c90ada1d343588321082505b61a08d2309ae17ac6ab86450e92260c15f816c831b1774a2481370bae177469181350c321cf411b8d151a9e324c2348a9b0442047c5848def1a9505ee0b284d7026e175c2ee87a902f631f40c4d5b12b4105ee2ee94490f5217740bd8439174905ee2ee8d151a261dc43d4816509ae17ac2eb873d27de197463e8ba50af6188c3a6875f1be60c842b692d922b504e62ee813902f606249f785dd0bae107ca2487a90bd61cf43708c7d174a188c33592f3248219dc20086a314e906262ee841f0bba512409b83a90bd6175c2ee81891a5a188cad087af11622a9c42688b9023e490491d82ad043e2c420c4c7a9026e175c2ee81890af631f20c4c6e106461ea463e95a102ae22c432a88b91d0e1b020bdc1390bd604dc2eb85dd1a46354c2bd8eb51a9604f45ee809916d60ea4a2486371a9e195ca63884b24d650f454d9241161104f62ee8439289104e609b85d70bba04e46748d2309b615ec09f813d17ba02645b59449029e1b2437397550d62353c31088f30e9a51b443c816d864a30c20a7c75f25e61e5420084210c4230c483583251d22230454d886f2482572c584413d8f76355c04c813d16d504fe2ee86550cb23ebc6a5413d86460ea43a8857b09b65c946f989070d92188442c88d10f3504e62eb85dd0f5231f43d485dd0272026459f41398f421ea409c86ad0bd617740ec8ca914ea41b4920811f015e22f45728c9b180223cc19f41398c4615ec3d087a90bd604dc2eb85dd02121ebc0568ca9174a22943af8c0108422bea09bcf590bba5c4a096c0070cf5045695585811dba02acb3a41079276) (q (ReplayFast.packedGroup 6 0x22c072c619046d022e0ed8dab01d901463e880ad03f2029404582431ffd00ee2eb803b0bb219a201dc0e500760a1c2ec824700a21d942bf873d02664b0c22981c082671d9408b81f9026609cc3f48143164a090a099c7710eee045c09988248287395413987dc81cb00ec11981430e7a039448c41438b5215fc123873d01ca46943b286130c36096c01d820d0bb200940a183670746162c0bf40e5807601443ba90d1048e1d942e29173188d00ee2eb803b03b6458a01dc1db01ca29ac01d857f01ca0bb402881db051503960ed824700760a1c02887650afe1cf407296b50b5a1de496180ed88a60a02072c287048e01440ed8d7f01da1ddc072827681db1d9439e8aad258501de76691c2807700ec00d81db008a327c127403b8076076c127403b8b8a076c12985ab00a20db42d787770fda20a43f0803b00aa01dc0118441182248bc8d687df25ca03b43f787ad0402080c3f88b770ffd01de14687752dca43449098077100d0a363f08117104a1dd41b685af0d16434401b8383242e1fc403b87df0402201c16f97a485171ddc13b428783b6279ca1085a7265d0a0633881c100361a1a123c5d70e5e5b64123427184e209ea13bc31b04a6393a138c37f0501091e123832d06720cdc19a805103b6049442f80451821091e1238337066a01440ed857f2d6a4d34138823304ee0c6c51982d484ef5c742fe870884e3304497c831b1c9d091e39e872f03b6169c3c04051848e0142127c73d262901460ed96bd00a21ccc2bf824f05da42743608551003a175c19584ac84bf1dccb6c4253a5f24c4c035424f80a20cdc19c80250e66176422788e70d8108e61a2804280a31dcc96192cd0cda175c028829d0471014602882470ee64b0c127861b0c2605fc1b382330e35093e0ed873d26710146123876503b615fc39e8051063a0d9c127857f1dba4d34b5a937302fd01462eb82470ee64b0c96681db04a6014497c950480a319b402882390d760b14381425383b61cf4127c5a72671091e0ed873d1379090e42386ea8483010c142813c8463441c5438d150291089e3d785b3005508961dc943c843b018c4c381e4843315e482340198032007427f8c3c842b0dcc255420f85a6275413d420b8ebe0fd4210945d28da0aac3cb418987b206242f781568413361405c879705ea1c12103c98b03c60c0a0ffca872f6507d60f48465131d07a60f489de838b0c54b7341bb88c206ec0ff85dd0bb22eb40e286a517b224845ed816b23b645340fa80af14a107fe01589c7038a56fa0ddc1c50376294433f88e110aa07d41a64127824e2f720ddcb9d037617742ed802b138e11ac5e141bb975a271c0e281bb0bb24af401541bb838a07fc0dd8bde83ff1e8c5ce41bb975a06ec1a6885111ba462c9388bd912422f6a0ddc9c7021e00ac0dd80af027906ee4e3810f0056041439c83250792186c0e285d5251a11645ed96b503a206ea0fac109138d07ce3bb88b3057e185cad741f1a7ae43cc93841ef86460de209cc139033243220f6ca8703cf436405c41e5939e07763d4813c839f22ac3dc403da54e131401e41cd84360dd2097c6df025d04b60969096836b071c0da41cb8d4a12fa0e4c3fd0631071608b9534838726bca4041bf83965a620dcc6150b21048e5e381228363007c59d41ab844e0862099c041026502c634f80b083531cec14a417ba05a20ba0aec3fd1dbd00f60ae92a702f611e401e4195846a27b41ba41619b5608d4b6c8160808f011c9cf41758b4e123a021c121008505763aa88b7266a42144c0407b8bb601ea090c15d0d16060417f8175284208d418d89bb024105d60c08b650d4a0c6c6e98b4482bb4ff459c8181288606a42288175168a1774031897f03f205720bad4430d1612d494181a9030205d45b285f5035505d60c094430ea606a4228877103b635f40ba93d7032a2d7c1c39503005505d654381db0dc20dc40ba90910b8d06a60c085e5169a510c34593d70cba16e40d88b450bb617740d48b5b10f600aa0d8c5b9163a1d3c9eb865d169a06ac5b296a511ae238c0c08d170d92218a0d5c4b528861d4c0c0868b045a15a411a9421063604820aec02b025205747b641a996ca176c5ad8063030208b43a984b505622c742b4814b026a3ec411a94211f56134c2678e9b044a3f320c0cb39288a2dac00596e3281104be3aa8a892e8a22da005c00b00872d9c68a93fa8017002c5b2944516d64ff4b7086ed00fe51145b58b3915624f5c32e9183163a5b843648181027a03bc4bf8a4323c61a2ca5487530ad22d34b6f807903523c7402184db0efe2d7c714835f025e5ee20d4d2192936210413d404395624f5c32e944516d6460c58e96e10d922ce40c0813d01de290c5a680792dbe25fc8f186ed0d163c7426d8b5f0292010c18841819d0a18c2005c181001604f40d493fd01de06040d586ed288a2dac5588b4d148601e43458b3900c607e44bf81b10bb2047c25841b1805604a4232815d000a4a4c7b341aba88a2dac3a985cb01de2ce4a228b6b295e2c743a98ab1169a290c03c806303f225fc6b981ab1852231c5ad80b9026a571c9cd8ef483572d349eb8b5f2ab217c426d802b1f421764237400ba7ae1974a228b6b1562460c58e8e8500162db459c8063268a18c401488690d922d6c45385db185217641ae4181a7fa4f5c32e944516d6) (ReplayFast.packedGroup 6 0x3541c2838311f9003601b800f00061d4c39c806f00e20104006911306e201cc3b88099073e2a0cabf80891b0901ce08b83c31fc1003601b8003001e010454195570ea602643b8873900e6003431e9559284642f40448c0d2e4d003601b8003001e01045418073001a1e4caab87530ee2190c30b80872cca0224104408782621ce403780710e6e021c08b837d1fc1021e2b28a092cf901ce0078003006e01043c980730d86199cb3e407380822a0caab87390c7a1b0c53d866f0c3a4ce404783bd036617040814041aaae1d4c39c8ae90d7a444c73086010b92190a01bc00f0ea6000c39c803715d21af4a5791130726398201bc00f0082555c3a987710f061ce405480a700da01c401b860501f24bc489e8183236e162427e85af28c23bdc07986ad0c3a4ce435c800503363ccc78a962b1aee1fd201bc06d00e24f6cb0d8427022e0f0c795400f8ee2000c39c800f006e021c001875300de01cc0388fe315d20bec65d807300de01c47f180030ea61b84574408780061d4c037807300e2021c7f1837115d1021e001800f00831dc439c8037834a069c3c0400f8ea61ce4039806d00e23cbc71f8ae9001e4f6c88992f121da0fe2007c06d00e601c47978e3f010e464a001c73900e601b403880030b7a050c04680371e5e38fc00793db295e586c0c187b5003e040492f82ae801f0514001803700da01cc0388f2f0286003c7a0912f2375003e039803700da000c0078f4d011a037c7a4400f828a16f40a18003006e01cc03691291e82003c2d7807300da38fc89e8efb0082176c89984ac80830274054807300da1a2c34e90fd1e51003e001806d00e600dc0a18e3f22523d040a285bd227a3bec0468f490562390c7a38041001e4a9c3c840419c7e01b40398d9d07fa48246be84cd0346284427b8e80801f01b403980711e5e003c053868b0d3a3ca47a583770cea0944791920722f6481442287c31e6a38e41868e811e3a010406c8dde828b16f40a18003006e38fc046807300da01c479780b70306007c1578f6900da01cc05b842b1e821544039806d1e923d3406fc78b028900de2de8003006e0ff403680711b2a565484e4037806e1d5c3aa967c806f02340a185bd285652bc39c918501be46dc9bc80370ee634e206fc08d295e050c2de800300de01cc0368f0d1e223c2406f878b0bb225a44a8897512da100c72b89491182045c4378f07276e0f044a040df8f16037c4bd862312e902362de81430a9e190c2ec80990119050eaf385bd213a000c0368143000a1ddc2de807300e23cbc71f83e5053a3d040bf81450f123d2490f87871e9905fe71f83fd0e7201bc039806d00e2443c9ed91130c421b243c0819d1e3a05fc497892d0d6a24d20bfc07300da05342e08efa82871ddc0018143038238fa043c3c3010d050e3bb85bd00060ff40a1817f2aae06341c4850308aa537c12e81c1037a4e7430d943e8383068c459418d853a351c13e8a8282ff14048488c02828701bc0368071151e4b8c782829d0a01037e4ab896f080a2532043c1171e75000e1fe87391dfe021c04c8003235a5b64046c06f00e602344b8813d0056010c72b9109276d023606f808d0f522562046c06f00e6023472b40df8f522552046d3a7118221bc9db87a91295021e001808d0ea6021c04883fd00de01cc03880df038a07dcaac8fe3058a155a046c003235a02441fe96d92b36050c0a2808d02fe1e8c4a9417f82fe502a046d1ad2db20234048806f00e601c46df823d03e63f8c16482c5137657da0bfc06f00e601b43d089710056395c23291488287050c0a2d46312f5050e1fe959b000646b4b6c946300de01cc038895d12e204f40158e5b07a504ce4ae87a312f503ee44a886c8007069c1fe873903a2000c3c04037a882060a001c07300da01c43bb8775235a000c6ca80fb1b39000e8d687ab0eea1ddc048925d00060abc01b80b70a0103eea20912c81db043c85940e5a9ba02b63b394490f4a028604c8043043e1d9c0cf80ad024e0c8c2e880a0815b0264021821f0ece067c056875f0f4e522407283710936100409e8285064a212c2e891e9191e0f441e740e592b6257404c8043056203bc648813d0cb200e40c640ad830a0b943d280990086087c08b8b250db6245404540a18f4a1e9c24e408b964a045c3b5870f0e1649ea041c0bf075202b41d288b70ea64f8406440818eee202a028ca9f0e1901169208044809702b43e881f9200a090c172898e808b011401d804b0e7a15f2025c04503b64c140228f310bae43ac0fb40458bb200ec05292410eba00ec0ed87d103f201147168083150e012cb5e80f302fe43442e580512122155c040815a8107076c39e80e48097076cb5e817c808b090c0fc803b0fa202b404c857f2ce23f4c04580451ec60bb404190d100a23ffc0508109026501160258045012b076c54394028107022cb38824303f200ec3e880ad0eba15fc17690d11ffe2a1c2e580a12122155c0418be2811759c412181f900761f44056875d01321dc42eb873d01161cccb4d80952a8a0cf40af90d100a23ffc0508145110e2f8a04ac09900761f440459671048602b40fc8fd30bae3d8c07692f901f604cc084878f012904ce1318b2a812b1dc401d81db1ff61f04535809481f71f444ca815b01f60512076cbe32909022e39e857f28c21d743b881db1a2a))) (q (ReplayFast.packedGroup 6 0x4ac206fc3611b5502a663c87a91a3d023e11880de80f71a6c019c07b18d202a49ea80991666087c56c831b043600ac0198c6b172e120c6379469034613544ef85db04f6318c83787af1dae299a03dd3d50ee200cc635819518de068c0b091832dc601ec5cb808f18d906560ca806d031a02920d2c5db063651a40ed92bb291902a6015869b090631bc05483a5221a0b1a054c69b090631bc0198c6b172e195c01581a50d4a310c2ed809918c6277c59982270646299c0c48c650eea185c4598ad9287a212c3d080a918e1069634d8b97006631ac32b8679013223848a88b3283471dc48c18b972dc631b40d18c6902c2069404741a3adc631b404c8b3323062e5c1918753116e277c1d2868b18861a94aae81a315b2318c68b831b03b61b24b19885124d6299c22890b718861dc40158c550ab2460c5cb96e318da1ef404792a502c231a20d1c5af0df9023e01587a913be026459983a906461ab41b680a518de1d4c62a8ad9011e31a4a1e821f10a2212c0b588f323d23c2c0a785db17e6318c077822714cd023e356836d014a31bc3a980991666277c0158d152dc2060436486ef03521d4c0c086ad0bb6068a032c05f2dc61d4c0c095d1221a0e940d389d701324f5c3d4810f0b66348492c8065011d069e04c807106525b8c3a981812ba2069c03281a9a20217820d3c323221a0e943c181a704361a2434284590caa523c08787a9220628643a79574834f0c8c88683a50f060d1442588531156069c3d48d19263a336c22f8016834f1ea468a8a2114321d3c32e92d0834b1d4c0c0807e8347026404195d100ca051c6358c4318aa1ef4632855924de23c447a884f112a48ecacb8510828f0c8c08794cb2ae2523a07ac06d031a029468996eb00da063405281a50346069c20f8bfb01ea01b49f740f580da1164344821b2476212c34186630caa1cc40d2818d014a531c2ca85792a2230a431e80f50d9214644b08179028d069e0d281a308b21a0c32a868904360264036818d014a510c91d884b298e15dcb8541a5814248ca0d1c06d031a029420f832303464fbc32e95c12e15068e036818d014a107c1919195034642dc9f783230e9e19741669284834701b40c680a52909064e0c080b91b0a1c0c17a87968267071c17081b5103604ca0c6d1830319063e0158043027a043c111418d846202842f1417fa9ba2fea032c75d0462161c81890b718523d943778a4d084e549c0bc81a9017208ec60e806502fd02860508d1504620ca42ec818d063e1c2406e87d117d9063654380b882ff1a1433291172b21028605095fb02fe4e1c892417f82fe179a0c0c6ed25b637aa0bfcd150bba4a0a050c75b0e4a3ebcafd888a80db0284b18942d0dc20d4c6e484872cc6190443b83532c62243c17d861300da109a050c6610d0658c4a1686e106a6198439d80a10eba105c118966305f6109c24582a5229d028637096e10cc2177c34184cf2019022e3cf8c1a80732c9408b879f0f4e1e9464a809921b2010c01c8231150e32340508adf008a00ac045835b04360574a4440398f4a2c9408b87a718ea1d143b54003800600e20a2c00324b5050e001935c8267000c52d4131800646ba090c5e7007617a207cc3fd0c2e3bfc24f871d1de61e52076c87514c9037e1fa962d001e082a06ac64d2989034664e91a118e10236a7887a1170901be0378783002e12d40469283208609a496385bf01a902360688099011a2cdc3d48180811b1e0c00b808d0d4a03e4068918301be087c03780ec81bf03443c18017011a1a94b71910d074a460c09080df15fe558c55d40df81a21e0c00b808d0d4a5b8c88683a52306048432b80df10022ed43d481ba8243321c56e8bd71735040e3a987710e7207fc941408d81f202645b0808d01f2460c5e7408d8646023407cd2c70dce1c1c857806f8bb201ba046d10d074a1e0cb7180d1002e34fc57e821f100202340b540ed93422aec37e8af481bf087c93d94ac80df1e0c03740d981b2159ca3440d9a122200206ac75322e10346a34878300de1e0c00b84b51a2a0114b5340a78ae65284a09408d88c23372037c06f002e12d4a7885e1011a3e9c69987a91909023604c808d014e0482046c0170d4a023423184c0815322bc42b8751026a16dc21240a78f522cda00bd4f129c2005a04ec1ed063e428200bcfa5002e5442047cd350f52321a046ce1113c501ce3d28072808f1b8402340879056029203cc08700f102260178e36810f111cb4690c7229d01e64c68e6480e7010c8a6823880df017c632406d8e764ce41a9963107ae243a02bc10500ad00365a78a4900f22ad2001c0030f4e0032020c5f9057d00364ae87a5000701044958099127e000c006806d101a213c9359183128901b6020892b013224fc0368003021201bc0c9404180820264038800303c20034037806d0212063c406884f24d61ea48c1894680e31ea4021400fa92617eca364003800624e400187a9126d000e001800d92ce1ea44bc400380060fdc3bb87391c0600340208099001e00343d4804312e203b401540418f5224ca01bc10f0055003e4108002801b000c39c800d07b62562006c003013224fc057895501da24aa001c00328c604ca001c0030ea6003caab8037001a4f6ca57961b00e201043e08bea80e31af457440418172045c1b6806f00e22a0c7f08e4901a2) (q (ReplayFast.packedGroup 6 0x4bb4a2480930c32423c02e811f014a0264076847b0bae04dc06987d103f22abc90c815b135644dca0780b32a8e3bbc1308dc90df1054e04c8082822b3ef480381531d8103b6076847b01320452076c05d014a047a02ec18b08f605940d3809900ba26ac9fb85d70bba03b455780991dce4864a07865304b609ea02ec47b0ad64cac475805c834f3b74868418b8ad6062a02ec05d023d062e2eb847b0c3214a427984ef057612ca0abc54304290556036944c8237120ca7a41078dc21e5205fc063074e02fa07cc577039e4c0a051c091031618740aa408d81264bb2042c463010d01be04295170016385c0379516810b545c0058c8300df01bc046402581261d7c24d842128d64bcc6c286ed10ba436419a8777000e29ac73d82930ada021472384750c86024c19a81df2516028c10b80248127024ca27936d0ae21c640c9409381261c22056c69d23ae008c2564093862e30745e885510e01021e628800b04925cfa036c76700da4fbc0368087234e19cc0528039122a2364879876729725c54628805d27ee26ba043c19529e901b6043849b00da041c056408780da041c056806d0132021c86c85c70636024c60e40ad85ca53d2043c343043600e448a884d022e1d9ca219489210248ca036c0870ece005c04c8039122a219c03690d906e2126c20080ad1f8603e412b828328861e9408d40f98dc2436467b8617118e03e405c81c9034d051e021811b9b2604f2056c06d0936011c02e40938dee1942047c3fd2156155a036c06d0072245446c8b250ece1e943d3923327de023ca7a94b9256e314422c8b052285023e3d28039122a213408b80990ee2023caf581cd048101b60c6805da9ba02b4a7a40178ebe005c2418753186e005c3af81e10149005e00b805d0e4e06e4049405d8ea61d7c02e8bdd0ea61d7cb74405d8ea61d7402e8d2300561d6c68987250236352c341806d08b2354c32e81ca82371d4c02e875d1a4600ac0a383230eb6344c32b811b2b81017602e87532465017602e81470ea61d6c689872502ae1a0c036868508b2086c87088ad10aa52b40e5865d1949055e02e81570ea61d6c68986571bc6072e2bb814706461d0494241578ea653da02ec7530eba5c1a00bc1470ea61d6c689875f0eba1d0439294fb00ba005c67e8bc90646055c94286570cba349c0368d2c82af335c22c84650d06349a00bc05d0ea61d74a7d875f0e4a005c5df8bdd17a62ee431181570b2e228c882906d241e135c7ce8be882af1164232868317c1005e02e87530eb6344c3c1815703fe080c00b81cb19bd080e3a9875b1a2607fc32b8157028e0c8c02e875d29f61d043118df309ae1d4c7ce87a903b107fe3a992330f0607fc00b84b5040507fe3a98c370ea6051c191875d29f607fc3a987250eb6344c3a0868308b24a1432e93ee83ff055c31187411b92116487d4157828e01743a9875d29f61d6c68987410e4a00ac67481570cae19746a58d5303c31c94036415786464a1422c84650d06352a02ec7530eba53ec0a3875b1a2602643af874103c207fc104820b02ae00ac5ee8d4b1a6e0174584844b1925082ea7d8cfd1792346c6938323298e2234942884b114622fc22c8599020a044454686f5075e50f457b41578ea61d6c68981e103fe08243af81572dd1082632b865d1ab5055e0a3832303fe1d4c3ae94fb0eb6344c3dc88ab02ae0b2c68093f91a75055e0a387530eba53ec1918783002e055cb8941ff8ea61d7439281fe84071d4c3ae85de83ff559c2ef406dad9201b20f0c7530eba05042ef405d97ba56e43dc88bb1156166402e96ee828f02643a99442820f1b8403687e3008d01fe3b882990ad101e63d2823880cb54b43cc400b8132002a01ec02b0f5201ea005c16103fe0284b71918300f244341d2875303020ca401e94a90c42041c2ed863d2dc201fc60e86c90e12592cac8821b040607841048065028e002c64083231a31051e0a38b2f166e2cc4ac393d6841308243d48b9b17262e8cac38b9484132f645db8bcd04322f6a0f0c1ff230602840f0420383fe460c05081e1020e176c0ff8fe90ea606048c180a100f25b8c31e807f040601944e289c71392561c4e1420393c627744f5958713c9041e0ff875303020ca4880810683ff01e405e85bf00f100f603c85bf007907ce3d48d2480f301e40f985db0bb2569c1379357266a198c44541f383e607fc262868883ff01e40f9826f116e1c94262868283e700f4261414986462e62083c0a10bc101e6384807909aa037408340798e761c2426494a90e06460c8eb827b00f24214aaa865f0a8e12ac9538517188e2b0c19092c70b76148c304887504fe116410d83a503c226e49f4810f068a214c455936929e21e8c4f1407984761c2426494a90e06151c0b0873b0e4652340f980791b4207fc9538149296d07fe264968d0bb2360203cc54710d643b403c41f3927a4b3a0f6cca7174610445ff41e180be00ca0e0c70924860b520dec74d073906ee06f81b5888a0c6c11a89d507e502f632495d30179058611a86850e56058206fc77702c1004e1fa80df2d921c9433181810366004c3cc83d521221c2406b941e80270fd439d908f038a08b49ca80132122190c384907b008a5d2c30f82d9047e28ba0d9c7030f2e338c3ca41a9800e04b415f92d909d649f48ba41a7a1221c120d1d093173e) (ReplayFast.packedGroup 6 0x1e9f780992886073c0038a4504ae522a06fd449014603ec613831f01bd03ee05192330946094432b94490eba02740e181f10cfa235c47680fb02c30d949f740fb81f648e49374147814648ca07dd3911cea483a04ec21b28920264a21821f02fe34540ed81c5013a0c6c40740d591a60a1203ac74d0b5e177c25a8657043e19cc19294492466005c2bb81bd10f223e446b88f310d219f40a781f109c24fba00ac1850386512492081d5047a005c919806f0af20d949f780d509b60054200807502c230da03ad4490132067c3b880b32886023c19281c303e205ac10d831b06a20b4403a82830a2603ec0a340d58f5251249209233030a08f403785790132510c047832503864fbc0ec8d1504a219740c981bb027e30dca63874f03e2223c06a8df283274fbc0c2823d00de561c04385792482005c00a8c4d0321023e0ee819480830104047944907ea1ddc535924107ea0c6c0e0408f832601041fa944902b6108c00b808f0c3e231c12a408f8636023a12ad091038107ee2ac8086832751242118e7b032105bea81803c80830c6c02040df802e064a020c04105f639ec12a404183f60a7404c80df07ca0fd4a24815b2d7a01047b285de81bf0a749f781fb01be30dc32c808705060fd403781c324ce118412f88f100ea236c0b7425f8cb2136c9338461093107eea24870303f61c2212dd29b09b6070a105c5850415095e0f892cb246509560c8944882cf4adc46f889511565314a76816682df05bc16c423fa75601ba00ac015047d08f600a823c801b00540064253802a5c4a128c0151a25091e00a8b7484770054b8641d9802a0762110c01504f107c600a8de283ab005411041a9802a25920cac0151801059e00a8cd082ab0054355413f802a2e92099c0151611047e00a8c1281cb005456840cb802a3062052c01514c1028e00a811e81271a94043400f8ebe1084a35885d066a1dc41fa92fd0026056c712800f041605f2045c31b1d9101e62c0806e802b1d9c00a8195289101b60658132802b0054a7a403982c65cb40374015876e055400a80390686186c07283fd03960c6cb6c96bd2a9644ac3814039843601b4072815504be086c1728b250072245446c86790e26213404c807880db026487980a50072245446c884d03e1015e76e806e809f2434039401581ca147459284710682094400a8777066a013c0d480a306d1013e0729033002b005430a877501ca08ec04980150c2a094c04384710a3a00e448a88ef0fce213446c8913164a03943a293f9009e1e7c02b8659256e49c43d38459043629bc52b9635287601b45454057809e005412884710a3a00e448a884d01ca015c089808a80af013c28e8039122a00541288471109a039402b82850117297c1fe81de80af0414027825101ca086c51a87a714e5013e2388253009e147401c89150fce094c04393f90e8a11c442688d912262c941928113020a015c32c92b70f4e1ecc22c857526d601ea02bc51d08e22c9424b82510f4e27aa00ac25108e2147401c89151172219c426891306da141c072806f0116015c09f82470af6196432d879f0f4e29cc0b390f11cd204342fb862b03aa0b9c20d84e5002a21ca09fc13f0a3a039401d80938f4e024a09fc51d0072245442684710116044c43380e500ae1f9c129808700de53b403691ab02121e7c507404f8f4a013a045c08b04a61e9409f408b8a3a00e448a87e704a6021c03794ed00da022a128c51d01ca0c6c128944c84a701740aa4251a1b2171a127c60900dd09269c1806e848f1d141c841f18db207c2121c45f010d0906988806e847f21743cc87971a2618843649046847b08840ef423b83b602ca11cc551041908de031948f133d08ce2bc928882933a7c2f68ec681b30ff48ef40a98126054c4f04093812608dc63b82310132460c59a8b9906464ffc63f8d152dc602a463d86570292214442588dd11e647a4a6380d9046234540548753043e053c8c58bf5010e001c02e825481b308c406c8ada829308c49ff8c7f13c2460c5cc8099166a024c11b8c77287a49ac56d845114d1024e63a814915b6024c63d831b2c8a1282049c23718ee315c0a48adb01322cd411891830636345ca348b990d920c8c11e89e102d6086c04985dd2b8a01ea049c093291a317406b9614829308cc118823718ee315c11c823d025e31ec10f823b029205aa11ec46508c201ec2ee80868477460c1184239846208e48c18b98847308dc63b80a90cae315c11882390d4a021c04c8b35287a214446e87fd08ca177403d4239846e31dc04c8b35043e49eca1e4237801608c202bc2850226086c02b423381322cd2118d71918f9024e04386a501523454a00407f812601fa0d4c093035108b6049839e844f024c1334223812618e210cc0930f61074604981d0842f024c3bd420d81261fda105c0930c0d033e04980ce8413024c670420381260c4a0ffc09313990786049848483bf024c77f41cf81262422058c0930161073604985c28397024c99c41c981260e020dcc093158506be049914e834f024c841418b812606ba0b2c0931bc9056e049908e826f024ca28411b81265182076c093123503360498dfe8167024c3c0407381261cda02ec5dd013203b406690f30bae0174a148123026e020c3b58915109a02cc23d80a50816086c03940ed80ba046c06640b38126)))) (q (q (ReplayFast.packedGroup 6 0x3c003875f118e004c60e8010802706340034011801e001c00890d920f6004c01d801b2061004e0078007002232dc3af87711a2a082c86c907b0c261604463809900265b6461e801904464f0a009c00f000e460c68a801100261d7c04c887f007201a42f340398ebe1dc413882168037003c003875f0132004443f801b196e231c86c8793152a13fc96481ff071a0df4625401b801e3e6400340178ebe045c047817f002a510a009c75f118e079a008c00f000e063400780070022460c01c40118022003c00390d9188a1782008c00f000e1d7c022400fab3e34543b88013001e00443af90d9031a108419a8cb723e203bc00d8c4520620472008c0130022172c0d98181188a02b2008c0130022003c00b80a101de0ca43a98c371a2a094462280870d4a012a007c0131a2a0fd400787290ebe06c4430400f808207141fa80131a2a0d940d9800f0dfe41bc9ba82d0808307140098d15015e005c0c081b3188a0574132966f116e0482009c3291a2a311473d808700ba011c009815b00ee523438180d70d925cc41a882830436010403f825127de30dc352822880ff34548cd93da8083523406b97311a2a01041f0810280ef250c37f86f300821e6a02ed6451cc63e72023ce351cf6311402386f3014e02d40058d150132017200dc17d20ea03fc00d405d84f6013425640479c6a03bc62280871cf6155468a825127de45bc0718047186e05fca45900f0385011e68a800b2e6e03d2006d6190b5a1782003c007001a017402340758f5202a202ec0070ea6345404c87710bb62a1c10c84ac808f1d4c80b8e010995006e8778072801b001c3a9800d0bb6231c68a8df7003501164639180801b34540038753250602643b8800d1851006e38480070ea6231c60e400d84324bda003c00d27de006c00380450e4a0d92022d643008a5734b2240458dc21b0427c964319ee0a8460e90a10bcd001e00d800d27de1b84003820304121c94b2186c1008a008c84596610e0a376421b4045854e439ca958436800f00349f78141008e30dc00385e6803700342f293ee802b087c1428851109623cc8f48325029d003603f808f083e00540068d1504a205fc04c8c37003606a4022800700ea08c2022cc370cba0114037805d109e234ca1e405d8036087c1448325107a21a447882bd1d2608bcae5956f067e03040b4840d23dd011610f83250b02184c47b886911e208bc45a833e803732bc9a24015811e003404c9443014201fc0bf8d1504a21d3c19280170cba0a2491981b30d9218c424486b3080223c447c85790aee01bc81880a8801b026435681b5186e0c6c00d8087184e1c0c3848571001a0fcc10d801503aa510c0e194ff028d005635680150345006e35681b5186e001c25a85e68023345483796430e4a19bc2b4400d8132011461b8d1520de0944194826126ea006c109964327de017400689c100220c1418f826b012e510c0bf821f00ee047c4d8863480ef01dc03fc0fb024d01de0478323043e0a2431a882307ba3c8475781530d9e1b34ae5840f1061004668a906f06524dd400689c1030a0174022826104261c0c6c2801b0e12457c2aa964327de007c68a8251186e195c3b8857101ba0384b5580871afe1a940e480110266599c467843108c201da006c05d1a2a0ca41308023003e006c837800d0636174c89d8708801b017468a80990ee2025400b800d00fe187c24680b2813708843528166801b026468a906f008a30dc19482610426590c02e801b01360254924800d0ee2005c076857503664fbc10880cf02460272006c24704760034796409d813a047c05280e5248a032a04ec6c91a2a094432b832510f223cc936817e812b345419482610046028c445405d9a2a0ca413082130422025421d805d0bcd02561948d1504c241bc02280170302084cb2193ef136a1dc400b80ed0aea30dc68a8251010e1a94a80803c808b3454a54917c8073001c61b40338a9e4b1a012c75101ed001e04e8087289202643ae9443000e086c10f817f008a48cc231802527de00cc91f92c70f2a100402082510d92023c352931f22da235c26b91e901be00e408640338ee2076c05980952e960642012c77103b602cc3ae8a87020e424404a974b248d001e0039449013a021c06a8d151122094446d918a800f4fbca248033000e01bc04c94430eba027404386731a2a09448c586a511c221540b087970d92096c046948b02de009409f4161a89200cc04c944308420104077948b027f04fc0848252827f0264a21834b069a0c8c0cf80fb8f5204fa06ad4490eba00cc2e5800700de2a1c04e8087082e041c1ff81f70b4a34542e781c3195a05fc2aa892501ae094423083d707ca3f3c8c581cb2916237c30d81b7115608cc9194033a8921d740b0808f000e01bca248099288600cc128885d0802037c434884f01a9037ea2480992886023c1928771035a572ca45817f034e0052019d4490132510c192800700de1d7404e808723161a9446b88df251a47a447688ab022e067c0a787a929da05fc0228032800f512404c9443013a021c67b8c290c7a40c49f786c90dce001c2008251011e462c35288d7253647a426b810d02c63d9204ec09d28920264a2184a304a2195c06f806f19ee30a431e903127de1b242008007011e0c94244828902fe01140ed9233044e077c0e194ff2915) (q (ReplayFast.packedGroup 6 0xb600980011f2a09a47bb826f1ee6080413a83c301320e9401687c3231a45ec8e58f97005e16bc2a885c51ea603f47c493cb00a2018c4b98f5d21aa079463985db07c6479c2dd811a805f004c00083c302963d4c0038013000209a47bb826f1ee6080401687c322f603f47c483c318e500b60098035000209d4745826f1ee600b47ca83c31b06022402d802f1f1a039412c92e3006f052c0284035800209d474580c51ce63daa017c00104de3dcc13a8e8b005a360c02d85e10b8a39cc028401f8b8a004c7a9800107863dfc74580c700a6176c2df8f9303a6007c7bb826500723dcc9cf8f9705c614fc09882b1056643947bd401f80263e5474585db013a3e34223875701ca3dfc6dd824504f62df410d822b046a1a048658db3035e06e4073817b06423dec102801f03f25b040c2927f000a4a8c4ec86ad213d007e00982df1f2a3a2c2ed809d1f1a111c7a980e50b5e00041e18099074a3dac028934b00c6050c0f282371f124fa429982890852282c35084ac8003000401a8099000e032401d91e0800300bc56380130002460c02a40018026007c000904d006e176c886803f00d2177402c40558026443401a809f1309007e0098001209a00dc2ed910d007e092402c804b15f201ba000c0132002000401b85db01b500060099183002600dc2ed910d007e00d412e90410812027c0008fe700d259e4b3d854f209900060098037221a00d412e9041013e0f2400f8f850bb6052c7da80e900aa071c299802f007e05c40c3880300da0bac81d826b0001007e0098037005e019c2ed910d007e00d404c80f304ba410404f801f024a04ac025806900f2018411f401f816e007c010807700ba0cf4aa8891f08ba01fc05640618a96023a02cc013013200d40318037221a176c0fc812920023e143b181e92cf2189c9f6402f802600dc2ed910d007e177475b8035098a412401780610f8621f445b87270e4a1d54b3e904b08860164826824f0a76012c271868303f207d48004059802600dc88685db017900de9848123006d013e03a8a12807f00d408f810c806f004c0728835006a466c9418355209900d601b804f106a013c04c8083007e400401b8059006a054493285e103f24b8c2d180f7032e4d84047404f8026039401b95a6807f026404180351d6e05645d8824d1f0900de0098099010600d472985db006e4b8c01f81510bba50fc82184b2807f004c8e992e3029638ac3ac97350522059201bc0130132020c01a8eb72002460c01b4035899a004c04c808325f23cf4563805901aa3e1409f85e10b56412401a85a30b5200fc660903b2c3202ec05a8fb500aa4004729910d0c92413425584b1042a20d40108755009e061405f8e832096030c04b807d0a760f8c3e78145208101660098efd0026460c0a5403780b205645d886d11f0900a605a80b70a8a04ca012c0e5253e045a00bc7a90017004c64a800b1a9a005c0498d51208604bc8c18099074a35545ef8043144e1964191803701ca349409a8469153a02bc09e8029004a2c2c2bd8118806f00ac0428036802f004c0058d4d002e003c6758459029e0394692809900863254513918317be034c09a8dd508d20e1c54e83f7147610a47df40178026053c04c80430866004c51380e51a4a005c0058d4d192a0db41128135161611a454e96d9015e28ec214814b1b9d053e009800b1a9a00ac04280990086005c8c18bdf0646289c01bc02b006e010a0a4c00727f9051e3d18b1681e7460c0094037806e523a055c32506462e42040c0f30156025c040852a8283004c82184c2827f3bf40094037806e010a099d1a3017d049e072815681db03946da95b50b59037e06f80f5024e04cc04e80ed1d4104ce82f85ed1fd5049e05280a1029103d607a80a501423b2a07aced3013a418a06fc0df0546021c07a411f823e40f4513411f8c5a047a091d043002504860cb81f8823f1894509411d8016004a08cc0412db1045e41a80be821b269482640bf80f202fa083c5770e921eca081c4db298a42e467340b1ad6a013c08c80b10db903ee121936880cb4d8403289a481ef168c0cb80c3017d03d67f790690bda419a076cecf0bda3b4a072c5d90025038e003940a819f153404d40c3819e412a060c0c301823dfa070c08519650116022824e81bf3b547688ea281ab3ed40a69000819f41342f68fe68197004c2ec968c817f011c12740ad8efe0f7c0474061896a0182053c4b502a9021e25c8086814b12f404340a1896e021a04ec4bb010d026e2f58500812f17ac0c1406f8c1601ba04ac60d00dd023e307806e810313b4037407f89f201ba03bc17900dd01a60bb806e80bb163c037404b8c2e01ba023c61300dd01162c3806e80831dd4037403b810602fa01cc5510159006e3b880808033474c4d44017822e21c200ac45703fd004e003944880230bb4a46400f88c2021a003c00f000e460c415800f000e1d7c08b93ef002630dc008841f011e00540bf4011801e001c00c946b002e1c242aa800f000e1d7c0c08013186e20ac9f78d1504a2004403790d920f6311432180870076026a00cc00f000e045c00b87090ebe060441593ef002630dc04c8d1504a2303462680d701ba021c35280190436083a009c00f0025005e0078007031a003c0039183063630dc007800710564fbc04c80168033023c6ae94428023) (ReplayFast.packedGroup 6 0x64093400b8016039405180990032533441a8d97027602fa005c0190146039404c85a9042a039405180990032533405a96191b1a039400d80a301320064a6685ab106a00cc6cb80df0015006e05180e5098500362cf80a3013200640938019001a039403c8007134a167c05185850b4220d4b47805e803302bc000400d8146012c2cf80990b06000400d80dd0e065234185812d00b5000600380f30001002e0728835017a02fa000c0010013005407292e3014612c2000c0a301ca000400480dd00d600746c640098002032c0068001004a10a4072802f0012027c0058e5f0051002e00580e5023e0064031400981ca0004017800d004a002c21481eb03c602a4004828f0c36006407686230229002600482ce805f009404c87e9012d00260728415001a0004012800b0032188c00480298132025a00cc099008200a412480bf00ae06841168036801b0394ae9800181ca009400089a50082026410c8d9680030394012800b0852000439687310e6a16842d185cd00f2160c00c8415013e188c00680f50d1d006600c800d805e54540f040018132002c21480010c3618642d485a7001a006400dc04b0e110036026809f059e0bdc0f1810903f63daa000c02501ca02640058429106a006c05f820d016a052c000800d0b5617fc0188051023e415a018c031023e0172018c031022a02943278ea6801b03940068018800303940128099106a006c106814b016a08e405f80430016105404f8623000207ec17b80490b5a003404080de809316ac2ff868f014a3a32000c02501ca40447e581eb029a081c00085ab0161010e01280e5013259f4257801b0431002e51d80e50ed2028c037813d0852039404c800b008600940658053020a015c4d280491cbe025e2a1820c80a7014c42588570f462e7404789e480df04f408e940b0146026400580431d0a1e8ca348b9d13ca2b7c038894f00dd025607990a280ef0adc03b409181ca009c042807a80d301a4112408f80d2463a045c069130d0226034821c810f01a40b6400380d2000a041c06903dd01fe03490d480fb01a41ab407780d248ea03ac069291d01ce034919480e301a488c406f80d250f2033c06909d10196034930e80b301a49f4405380d2044a017c26d005d0096012802e809709d4017404580d20d1a01dc069068900d6034837a805b2c543128bd4802b00540fc4019803200b405080871d8500b675f809d20b100668278ebd014a414200ac019002a00b4072811d091e474c739907a805b00642df802f007e0054971802d0c3a012c492819d013600d2016d1b10132006401f801525c600b4253803b033606647398ac715d600dc022805301de05cc0d58d8906c5014e002809700a61a4c383403ba5c6488c0178045006b2dfc06f402d81ca4b8c090943f2446011409090c501bd00660178015006a264c2f0861b25c600b400380af00b2192401792e3005a0264002801914aa083201ad2e323a600d4a9f80b8806b4b8c721401982724be40334015807e00bc00a804b0c3a04740518027005a001401d80ef00ca006401a403ba36251a200ac007005e005403781d1005a016401d831b1f8d01be03781a6802b005403780270ad6062c93f81d70a6101be01792e323a600b400d9161089e55f200ac02f25c6474c016800500e21cbc00d9161002a55f2032c06527aa00bc034802d013201bc9fe407181660fdc0178069013204740518027005a001c01f806527fa4f54037c7a10f5202ac4f794bd015101960178099014600b40328043229a01a409e804328163e1c58a8465031e523c4d18931000501b603495be80cb028c015403580ca00d2034c3a5005f03cc0174067906a390c02fc0df0129017682e80a51d8100be08e802e80ab012c01d402f827e0154017812301320174033805f015201ec3d08043191e323432b80f880cf00bc851805f8f4600ba02ec2f3005d015605180e5028100be003805d00aa02640388055005e0dbc02a802f004e07cc02a802f2e92028c02a85b300bd017600b805580aa04fc054405580aa001c4f7405580ba048c00380990b5e328c64a8b41193a0c8c3d7865714ee062402580f900f6028c03c805480c759ecb3c406181220364045405d800e2e9a02dc93b09cd016670a81fc80ab20d48cc824e80a7040407f8072809b051c48b40498c4618b40054013834a004a01fc12f002500ee45980128073116c0094037952e004a01ad3db002500be8868012805b0f0c00940278bb6004a012c76d0025007e3ab8012800b1d540094001800200b47bf8f95003e09b41398f771ee60b7c100802525f2001406082b9219e35ecb7f8f970d1645dc6b28f8b1b95009600985db0049007e00980250bb6004c0168f7f1d16031c0298025003e3e540728001078602742e285bf1f1a3d4c7c984471592123cb9d81d329d6009c0248b7d0a0e475c7b980051f2e0ae417187f2804b3e5401284cd005d0096009800107863a2c01a809d0bc23e340128447275e0964a748f93295e4b8c01b811e806b00d40168f7f1d16000408e84c51f1a38e43e588e9014e00e47bb826501c619d47b94039805a0264122868d04f63e5cbdc9469009900d60168f7f1d161a2c2628f8d1c721f2c47480a6805f00041368f7704e63dcc100802d1efe0b7c7ca92f9000a030415c8d7b1f2e433cb7f868b2411))) (q (q (ReplayFast.packedGroup 5 0x24a404f82890006022200cc0010c3a0182009c00100f6043c19180072b86212c42a8857001e02a42bb80710ea21c5c32c81ec801f000403d809100e9002e000807b001205245fe800701e60c9465189e917422b4c3a5810f2b8601fc041808b109620b442b8827011e00d48bc80a9037e007c01c40058016001400381490026003c00c8a6c801f000401380a900f615dc3d08a7700fa0042005c005000e0024007800b002620fc0008027015201ec01f90e11146441400d8c5b192a5164648401b8f4241b463084db194d004e00080e3000e004c03d400f8002038c003807b001e004e23280d10f42316a007c01b007e004c007401b801220fa002c0e3000e00142aa801b03f620e200dc00100f602140048c8f007e51a400740058002038c03d8085001205240028c8f18b600fc648800f003229b4005927526d10066000807b00e60c8c0798b9c801f00046488009191e00544ad807b02922b7c10f805900ce281c082800314da090409e40058002038c03d8085000e20e4009800100f602140a4800f00e60c8c3d08004801f000403d8085001e00fc00c800b051d0066000807b01f622a444994c51f0d004e000807b02921e8457389ef043e01b2007c009107500360548107109500260a4800f0646006400d800d01c20022006c0090032006c0078149001a0bcc00c801b01260524007808500d2195c1918007003a285c4d3831b00ee01cc10d89971d92004a00ec0190036003c0a4800d821e0c8c006401b8002006400780070292006c07880071ade007432b874f0f4615dc191800708964a144d3846527ee280a00ec027009d006e013800f0292002400d80a90f46009c054800703e5006e3a783230aee04d403288b10b69006608e80e2801f003c008c00701e65d245d3400f8f460252006c08500e9002e02080548013000401e400581e62e9a000c0090032006c00280a300021ddc072811d000e2484005800d001e011c0ba87090e022694067804b0dd2037c0e6833d2d1d003e072801b0012028c00c80990e021ba410a400d81ca006c051892100320264000861902be04b4296400b8012002c00c800d0002003c30c815b26d6550c9b7400f8012006438487011082154484840098146007430c800f0012035c6c5400f8016028c00680dd0096004403540098036028c002801d0c321c8c00380e51242092c08e877f0002574c04c82bf017e155400c800d0eee36342a180cd1b5e008c010813702160c84b47842d0e0643e43648805043600240078bc50f422a4468e8c3b1a9100260728099001200b40758115176616c40a488430075003e051800f02063e1a00ec0a30132) (ReplayFast.packedGroup 2 0x401f807b01e60ec4006800513d6002c5d1400d80020ec4003807b13de2e9c005c3230b66003c0544005800219641d880f3001a0c8c8514003800a0614046800b002a00fc001400d800201ec022800f0019000e003800501c602340a480f30032000c0098ab9174e2e8c0438b7a800705244ce89eb03ca)) (q (ReplayFast.packedGroup 1 0x47404c87a90005001604c811d0006001c0024001800200aa002c7a3002d000e00080e300f600240a48003000a29c4079811113d2002c5d040058292) (ReplayFast.packedGroup 0 0x47404c80030f46001404c8149000e009c0048a27000234942d980108013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43783 : (runProg 6 (evenMask 217) (s43783,get4 s43783 0) p43783).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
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
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h64 h69 h76 h79 h84 h96 h99 h108 h112 h116 h118 h120
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u44 := (R u108 Z2242 108)
  have u56 := (R u120 Z2878 120)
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
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s43783 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3443,Z7448,(R u1 Z3 1)⟩,⟨(R u1 Z814 1),(R Z4857 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1553,(R Z5519 u96 96),Z1553,Z1553⟩,⟨Z2332,Z6332,Z2332,Z2332⟩⟩,⟨⟨Z271,Z3633,Z271,Z271⟩,⟨(R (R u84 Z1022 84) u116 116),Z5010,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1752,(R (R Z5625 u96 96) u112 112),Z1752,Z1752⟩,⟨Z2596,Z6725,Z2596,Z2596⟩⟩,⟨⟨(R u65 Z431 65),Z3825,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1174 71),Z5290,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z1921 u69 69),Z5766,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),Z6917,(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R Z650 u69 69),(R Z4736 u76 76),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1370,Z5421,Z1370,Z1370⟩,⟨(R u121 Z2115 121),Z6020,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),(R Z7126 u116 116),(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3488,Z7589,(R u65 Z32 65)⟩,⟨Z884,(R (R Z4884 u76 76) u112 112),Z884,Z884⟩,⟨Z1592,Z5557,Z1592,Z1592⟩,⟨Z2401,Z6412,Z2401,Z2401⟩⟩,⟨⟨(R u7 Z305 7),Z3696,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1062,Z5046,Z1062,Z1062⟩,⟨(R u99 Z1797 99),(R Z5645 u96 96),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R Z2661 u116 116),Z6774,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z485,Z3868,Z485,Z485⟩,⟨Z1235,Z5326,Z1235,Z1235⟩,⟨Z1959,(R Z5798 u112 112),Z1959,Z1959⟩,⟨(R u121 Z2953 121),Z6947,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z684,(R Z4776 u76 76),Z684,Z684⟩,⟨Z1392,(R Z5438 u96 96),Z1392,Z1392⟩,⟨(R u108 Z2164 108),Z6092,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7196,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3545,Z7736,(R u65 Z64 65)⟩,⟨Z910,Z4940,Z910,Z910⟩,⟨Z1659,(R Z5587 u96 96),Z1659,Z1659⟩,⟨Z2444,Z6496,Z2444,Z2444⟩⟩,⟨⟨(R u7 Z337 7),Z3741,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1103,Z5220,Z1103,Z1103⟩,⟨(R Z1844 u44 44),(R Z5687 u112 112),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R Z2766 u118 118),Z6853,(R Z2766 u118 118),(R Z2766 u118 118)⟩⟩,⟨⟨Z519,Z4311,Z519,Z519⟩,⟨Z1288,(R Z5351 u96 96),Z1288,Z1288⟩,⟨(R u71 Z2007 71),Z5830,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3018,Z7003,Z3018,Z3018⟩⟩,⟨⟨Z704,(R Z4801 u76 76),Z704,Z704⟩,⟨Z1424,Z5472,Z1424,Z1424⟩,⟨(R u108 Z2222 108),Z6172,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3341,Z7264,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3583,(R Z7806 u116 116),(R Z165 u20 20)⟩,⟨(R Z969 u67 67),Z4977,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1724,(R Z5607 u96 96),Z1724,Z1724⟩,⟨(R u121 Z2538 121),(R Z6596 u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z369 71),Z3783,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1137 7),(R Z5242 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1888,Z5731,Z1888,Z1888⟩,⟨(R u120 Z2853 120),Z6889,(R u120 Z2853 120),(R u120 Z2853 120)⟩⟩,⟨⟨(R Z569 u44 44),(R Z4453 u96 96),(R Z569 u44 44),(R Z569 u44 44)⟩,⟨Z1331,Z5392,Z1331,Z1331⟩,⟨(R Z2054 u56 56),Z5865,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z3058 121),Z7071,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z770,(R (R Z4829 u76 76) u96 96),Z770,Z770⟩,⟨Z1484,Z5497,Z1484,Z1484⟩,⟨(R (R u108 (R Z2290 u76 76) 108) u112 112),Z6252,(R (R u108 (R Z2290 u76 76) 108) u112 112),(R (R u108 (R Z2290 u76 76) 108) u112 112)⟩,⟨Z3386,Z7333,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3449,(R Z7459 u116 116),(R u1 Z7 1)⟩,⟨(R u65 Z843 65),(R Z4863 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1560,Z5524,Z1560,Z1560⟩,⟨Z2342,Z6352,Z2342,Z2342⟩⟩,⟨⟨Z288,Z3663,Z288,Z288⟩,⟨Z1032,Z5016,Z1032,Z1032⟩,⟨Z1756,(R Z5630 u96 96),Z1756,Z1756⟩,⟨(R (R Z2612 u116 116) u118 118),Z6738,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨Z452,Z3837,Z452,Z452⟩,⟨(R Z1203 u20 20),(R Z5296 u112 112),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1925,(R Z5772 u112 112),Z1925,Z1925⟩,⟨(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),Z6923,(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨Z654,(R Z4741 u76 76),Z654,Z654⟩,⟨Z1375,Z5425,Z1375,Z1375⟩,⟨(R u121 Z2123 121),Z6032,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u64 Z3221 64),Z7140,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3501,(R Z7595 u116 116),(R u1 Z36 1)⟩,⟨(R u84 Z892 84),(R Z4892 u76 76),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1602 u79 79) u96 96),Z5565,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2411,Z6440,Z2411,Z2411⟩⟩,⟨⟨(R u7 Z310 7),Z3712,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1072 u69 69),Z5053,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u99 Z1808 99),(R Z5652 u96 96),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨Z2680,Z6788,Z2680,Z2680⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z3997 u76 76) u96 96),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u57 Z1253 57),Z5336,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z1971 u118 118),Z5806,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z2957 121),Z6965,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z689,(R Z4784 u76 76),Z689,Z689⟩,⟨Z1397,Z5444,Z1397,Z1397⟩,⟨(R u108 Z2175 108),Z6108,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7205,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3550,Z7743,(R u65 Z68 65)⟩,⟨(R Z938 u20 20),Z4950,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u65 Z1692 65),(R (R Z5591 u96 96) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2452 u79 79) u112 112),Z6524,(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩⟩,⟨⟨(R u7 Z341 7),Z3756,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1108,Z5224,Z1108,Z1108⟩,⟨(R u108 (R u99 Z1849 99) 108),(R Z5692 u112 112),(R u108 (R u99 Z1849 99) 108),(R u108 (R u99 Z1849 99) 108)⟩,⟨Z2825,Z6858,Z2825,Z2825⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z4367,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R Z1312 u58 58),Z5358,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z5839 u112 112),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u57 Z3030 57),Z7024,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4809 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1447,Z5479,Z1447,Z1447⟩,⟨(R u99 Z2226 99),Z6188,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3355,Z7278,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3593,(R Z7846 u116 116),(R u84 Z186 84)⟩,⟨(R u84 Z1001 84),(R Z4982 u96 96),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1735,(R Z5611 u96 96),Z1735,Z1735⟩,⟨(R u121 Z2547 121),Z6628,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u1 Z389 1),Z3799,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1145 7),Z5248,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1897,(R Z5736 u112 112),Z1897,Z1897⟩,⟨(R u120 Z2857 120),Z6893,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z615,(R Z4467 u96 96),Z615,Z615⟩,⟨Z1339,(R Z5399 u112 112),Z1339,Z1339⟩,⟨(R u120 Z2062 120),Z5964,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u64 Z3089 64),Z7076,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z774,(R (R Z4833 u76 76) u96 96),Z774,Z774⟩,⟨Z1495,Z5504,Z1495,Z1495⟩,⟨(R (R u108 (R Z2294 u76 76) 108) u112 112),Z6272,(R (R u108 (R Z2294 u76 76) 108) u112 112),(R (R u108 (R Z2294 u76 76) 108) u112 112)⟩,⟨Z3413,Z7359,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3456,Z7480,(R u1 Z15 1)⟩,⟨(R u65 Z851 65),(R Z4868 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1566,Z5538,Z1566,Z1566⟩,⟨Z2347,Z6368,Z2347,Z2347⟩⟩,⟨⟨Z293,Z3674,Z293,Z293⟩,⟨Z1046,(R Z5029 u112 112),Z1046,Z1046⟩,⟨Z1760,(R (R Z5634 u96 96) u112 112),Z1760,Z1760⟩,⟨Z2635,Z6749,Z2635,Z2635⟩⟩,⟨⟨Z459,Z3854,Z459,Z459⟩,⟨(R (R Z1208 u20 20) u56 56),Z5308,(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5784,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z2945 57),Z6931,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4746 u76 76),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1384,Z5430,Z1384,Z1384⟩,⟨Z2131,Z6048,Z2131,Z2131⟩,⟨Z3256,Z7158,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3517,(R Z7641 u116 116),(R u1 Z40 1)⟩,⟨(R u84 Z901 84),(R Z4899 u76 76),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1611,(R Z5570 u112 112),Z1611,Z1611⟩,⟨Z2418,Z6456,Z2418,Z2418⟩⟩,⟨⟨(R u7 Z317 7),Z3718,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1076,(R Z5201 u112 112),Z1076,Z1076⟩,⟨(R u99 (R Z1816 u67 67) 99),(R Z5665 u112 112),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6796,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z493,(R (R Z4021 u76 76) u112 112),Z493,Z493⟩,⟨(R u121 Z1270 121),(R Z5341 u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z1976 u118 118),(R Z5817 u112 112),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z2961 121),(R Z6980 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z693,(R Z4788 u76 76),Z693,Z693⟩,⟨Z1404,Z5453,Z1404,Z1404⟩,⟨(R (R Z2210 u35 35) u44 44),Z6124,(R (R Z2210 u35 35) u44 44),(R (R Z2210 u35 35) u44 44)⟩,⟨Z3322,(R Z7225 u116 116),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z87,Z3568,(R Z7774 u116 116),Z87⟩,⟨Z943,(R Z4959 u112 112),Z943,Z943⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5596 u96 96),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u64 Z2464 64),Z6548,(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨(R u71 Z361 71),Z3760,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1124 u118 118),Z5233,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1857,Z5715,Z1857,Z1857⟩,⟨Z2839,(R Z6872 u116 116),Z2839,Z2839⟩⟩,⟨⟨Z549,Z4419,Z549,Z549⟩,⟨Z1316,Z5372,Z1316,Z1316⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z5846 u112 112),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u57 Z3034 57),Z7043,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4814 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5484,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u99 Z2233 99),Z6212,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3373,Z7295,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3606,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1008 84),(R Z4986 u96 96),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1740,(R Z5616 u96 96),Z1740,Z1740⟩,⟨Z2556,Z6672,Z2556,Z2556⟩⟩,⟨⟨(R u65 Z415 65),Z3805,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1158 71),(R Z5270 u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1902,Z5746,Z1902,Z1902⟩,⟨Z2862,(R Z6899 u116 116),Z2862,Z2862⟩⟩,⟨⟨Z625,(R Z4623 u112 112),Z625,Z625⟩,⟨Z1347,Z5408,Z1347,Z1347⟩,⟨(R u120 Z2075 120),Z5980,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7084,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z782,(R Z4838 u76 76),Z782,Z782⟩,⟨Z1499,(R Z5510 u96 96),Z1499,Z1499⟩,⟨(R (R Z2316 u46 46) u61 61),Z6292,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3425,Z7413,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3471,Z7525,(R u65 Z21 65)⟩,⟨Z859,(R (R Z4876 u76 76) u112 112),Z859,Z859⟩,⟨Z1577,Z5549,Z1577,Z1577⟩,⟨(R u126 Z2391 126),Z6400,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R Z297 u69 69),Z3690,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1053,(R Z5038 u112 112),Z1053,Z1053⟩,⟨Z1764,(R Z5639 u96 96),Z1764,Z1764⟩,⟨(R u99 Z2656 99),Z6761,(R u99 Z2656 99),(R u99 Z2656 99)⟩⟩,⟨⟨Z473,Z3862,Z473,Z473⟩,⟨(R u84 Z1220 84),Z5315,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1952,Z5791,Z1952,Z1952⟩,⟨(R u121 Z2949 121),Z6937,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z680,(R Z4768 u76 76),Z680,Z680⟩,⟨Z1388,(R Z5434 u96 96),Z1388,Z1388⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6064,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R Z3260 u128 128),Z7176,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3524,Z7661,(R u1 Z44 1)⟩,⟨(R u84 Z905 84),(R Z4924 u96 96),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u64 Z1616 64),Z5579,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2427,Z6476,Z2427,Z2427⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),Z3735,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79)⟩,⟨Z1088,(R Z5209 u96 96),Z1088,Z1088⟩,⟨Z1831,(R Z5673 u112 112),Z1831,Z1831⟩,⟨Z2757,Z6845,Z2757,Z2757⟩⟩,⟨⟨Z514,(R Z4095 u112 112),Z514,Z514⟩,⟨(R u121 Z1277 121),(R (R Z5345 u96 96) u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u7 Z1987 7),(R Z5822 u112 112),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6993,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z700,(R Z4797 u76 76),Z700,Z700⟩,⟨Z1413,Z5462,Z1413,Z1413⟩,⟨(R u108 Z2216 108),Z6148,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3331,(R Z7255 u116 116),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z141,Z3574,(R Z7789 u116 116),Z141⟩,⟨(R u84 Z950 84),Z4967,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1712,(R Z5600 u96 96),Z1712,Z1712⟩,⟨(R u57 Z2512 57),Z6572,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z365 71),Z3776,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1128 u118 118),(R Z5237 u96 96),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1876,Z5724,Z1876,Z1876⟩,⟨(R Z2849 u56 56),Z6885,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨Z557,(R Z4439 u96 96),Z557,Z557⟩,⟨Z1322,Z5380,Z1322,Z1322⟩,⟨Z2041,Z5855,Z2041,Z2041⟩,⟨(R u121 Z3048 121),Z7058,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z759,(R Z4825 u76 76),Z759,Z759⟩,⟨Z1476,(R Z5489 u112 112),Z1476,Z1476⟩,⟨(R u108 Z2271 108),Z6236,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3380,Z7310,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z267,Z3611,Z267,Z267⟩,⟨(R (R u84 Z1018 84) u116 116),Z4992,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1746,(R Z5620 u96 96),Z1746,Z1746⟩,⟨(R (R Z2582 u54 54) u58 58),Z6708,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u65 Z424 65),Z3818,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1167 71),Z5284,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1911,Z5753,Z1911,Z1911⟩,⟨Z2866,Z6909,Z2866,Z2866⟩⟩,⟨⟨Z644,(R Z4667 u112 112),Z644,Z644⟩,⟨Z1363,Z5417,Z1363,Z1363⟩,⟨(R u57 Z2089 57),Z5996,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3198 126),Z7107,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112),(R Z4848 u76 76),(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112),(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112)⟩,⟨(R u126 Z1544 126),(R (R Z5514 u96 96) u112 112),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2323,Z6308,Z2323,Z2323⟩,⟨Z3433,Z7441,Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3445,Z7450,(R u1 Z4 1)⟩,⟨(R u1 Z817 1),(R Z4858 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1554,(R Z5520 u96 96),Z1554,Z1554⟩,⟨Z2334,Z6340,Z2334,Z2334⟩⟩,⟨⟨Z285,Z3635,Z285,Z285⟩,⟨Z1023,Z5011,Z1023,Z1023⟩,⟨Z1753,(R Z5626 u96 96),Z1753,Z1753⟩,⟨(R (R Z2607 u116 116) u118 118),Z6726,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨Z436,Z3830,Z436,Z436⟩,⟨(R u71 Z1175 71),Z5291,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z1922 u69 69),(R Z5768 u112 112),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),Z6918,(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z4737 u76 76),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1372,Z5422,Z1372,Z1372⟩,⟨(R u121 Z2117 121),(R Z6024 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3211,Z7131,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3495,Z7591,(R u65 Z33 65)⟩,⟨(R Z885 u20 20),(R (R Z4885 u76 76) u112 112),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1594,Z5558,Z1594,Z1594⟩,⟨Z2402,Z6416,Z2402,Z2402⟩⟩,⟨⟨(R u7 Z306 7),Z3707,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1064,Z5049,Z1064,Z1064⟩,⟨(R u99 Z1799 99),(R Z5646 u96 96),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2668,(R Z6777 u116 116),Z2668,Z2668⟩⟩,⟨⟨Z486,Z3875,Z486,Z486⟩,⟨(R u57 Z1239 57),(R Z5327 u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1961,(R Z5800 u112 112),Z1961,Z1961⟩,⟨(R u121 Z2954 121),Z6953,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z685,(R (R Z4777 u76 76) u112 112),Z685,Z685⟩,⟨Z1393,(R Z5439 u96 96),Z1393,Z1393⟩,⟨(R u108 Z2166 108),(R Z6096 u116 116),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z7197,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3546,Z7738,(R u65 Z65 65)⟩,⟨Z915,(R Z4945 u112 112),Z915,Z915⟩,⟨(R u1 Z1666 1),(R Z5588 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2449 u79 79) u112 112),Z6500,(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩⟩,⟨⟨(R u7 Z338 7),Z3750,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1104,Z5221,Z1104,Z1104⟩,⟨(R u99 Z1845 99),(R Z5688 u112 112),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R Z2767 u118 118),(R Z6854 u116 116),(R Z2767 u118 118),(R Z2767 u118 118)⟩⟩,⟨⟨Z535,Z4313,Z535,Z535⟩,⟨Z1302,Z5353,Z1302,Z1302⟩,⟨(R u99 (R u71 Z2010 71) 99),Z5831,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u57 Z3020 57),Z7006,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4802 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u84 Z1429 84),(R Z5474 u112 112),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u108 (R u99 Z2223 99) 108),Z6176,(R u108 (R u99 Z2223 99) 108),(R u108 (R u99 Z2223 99) 108)⟩,⟨Z3351,Z7266,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3585,Z7809,(R Z166 u20 20)⟩,⟨(R u84 Z997 84),Z4978,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1726,(R Z5608 u96 96),Z1726,Z1726⟩,⟨(R u121 Z2541 121),Z6600,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z370 71),Z3784,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1139 7),(R Z5243 u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1893,(R Z5732 u112 112),Z1893,Z1893⟩,⟨(R u120 Z2854 120),Z6890,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨Z599,(R Z4455 u96 96),Z599,Z599⟩,⟨Z1336,Z5395,Z1336,Z1336⟩,⟨(R Z2055 u56 56),Z5871,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z3059 121),Z7072,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z771,(R (R Z4830 u76 76) u96 96),Z771,Z771⟩,⟨Z1485,Z5498,Z1485,Z1485⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u112 112),Z6256,(R (R u108 (R Z2291 u76 76) 108) u112 112),(R (R u108 (R Z2291 u76 76) 108) u112 112)⟩,⟨Z3388,Z7337,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3451,Z7462,(R u1 Z11 1)⟩,⟨(R u65 Z845 65),(R Z4864 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1563,(R Z5525 u112 112),Z1563,Z1563⟩,⟨Z2344,Z6356,Z2344,Z2344⟩⟩,⟨⟨Z289,Z3668,Z289,Z289⟩,⟨Z1034,Z5020,Z1034,Z1034⟩,⟨Z1757,(R Z5631 u96 96),Z1757,Z1757⟩,⟨Z2613,Z6743,Z2613,Z2613⟩⟩,⟨⟨Z453,Z3839,Z453,Z453⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5297 u112 112),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z1928,(R Z5773 u112 112),Z1928,Z1928⟩,⟨(R u57 Z2939 57),Z6926,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z657,(R Z4742 u76 76),Z657,Z657⟩,⟨Z1376,Z5426,Z1376,Z1376⟩,⟨(R u121 Z2125 121),Z6036,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3231,Z7146,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3503,Z7596,(R u1 Z37 1)⟩,⟨(R u84 Z894 84),(R Z4893 u76 76),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5566 u112 112),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2412,(R Z6444 u116 116),Z2412,Z2412⟩⟩,⟨⟨(R u7 Z314 7),Z3713,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1073 u69 69),Z5056,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u99 (R Z1813 u67 67) 99),(R Z5656 u112 112),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R (R Z2691 u20 20) u56 56),Z6790,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z3999 u76 76) u96 96),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u57 Z1254 57),Z5338,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z1973 u118 118),Z5809,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z2958 121),Z6972,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z690,(R Z4785 u76 76),Z690,Z690⟩,⟨Z1398,Z5446,Z1398,Z1398⟩,⟨(R u108 Z2177 108),Z6112,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3318,(R Z7213 u116 116),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3563,Z7754,(R u65 Z69 65)⟩,⟨(R Z940 u20 20),Z4951,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u65 Z1694 65),(R Z5592 u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2453 u79 79),(R Z6528 u116 116),(R Z2453 u79 79),(R Z2453 u79 79)⟩⟩,⟨⟨(R u7 Z342 7),Z3757,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1110,Z5227,Z1110,Z1110⟩,⟨(R u99 Z1851 99),Z5696,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2836,Z6860,Z2836,Z2836⟩⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),(R Z4371 u96 96),(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5361,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u71 Z2018 71),(R Z5841 u112 112),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3031 57),(R Z7025 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4811 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1461,Z5480,Z1461,Z1461⟩,⟨Z2228,Z6192,Z2228,Z2228⟩,⟨Z3357,Z7284,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z3594,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨(R u84 Z1002 84),(R Z4983 u96 96),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1736,(R Z5612 u96 96),Z1736,Z1736⟩,⟨(R u121 Z2548 121),Z6656,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u1 Z392 1),Z3800,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1146 7),(R Z5251 u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1898,(R Z5737 u112 112),Z1898,Z1898⟩,⟨(R u120 Z2858 120),Z6895,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z620,Z4477,Z620,Z620⟩,⟨Z1340,(R Z5401 u112 112),Z1340,Z1340⟩,⟨(R u120 Z2068 120),Z5968,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R (R Z3095 u44 44) u58 58),Z7077,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨Z777,(R (R Z4834 u76 76) u96 96),Z777,Z777⟩,⟨Z1496,Z5505,Z1496,Z1496⟩,⟨Z2295,Z6276,Z2295,Z2295⟩,⟨Z3415,Z7372,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3458,Z7491,(R u1 Z16 1)⟩,⟨(R u65 Z853 65),(R (R Z4869 u76 76) u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1569,Z5540,Z1569,Z1569⟩,⟨(R u126 Z2380 126),Z6380,(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R Z294 u69 69),Z3675,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1047,Z5034,Z1047,Z1047⟩,⟨Z1761,(R (R Z5636 u96 96) u112 112),Z1761,Z1761⟩,⟨(R u99 Z2651 99),Z6754,(R u99 Z2651 99),(R u99 Z2651 99)⟩⟩,⟨⟨Z461,Z3858,Z461,Z461⟩,⟨(R u84 Z1209 84),Z5309,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5788,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2946 57),Z6932,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4747 u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1385,(R Z5431 u96 96),Z1385,Z1385⟩,⟨Z2136,Z6052,Z2136,Z2136⟩,⟨Z3257,Z7164,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3519,(R Z7650 u116 116),(R u1 Z41 1)⟩,⟨(R u84 Z902 84),(R Z4900 u76 76),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1612,(R Z5571 u112 112),Z1612,Z1612⟩,⟨Z2423,Z6460,Z2423,Z2423⟩⟩,⟨⟨(R u71 Z321 71),Z3719,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1077,Z5204,Z1077,Z1077⟩,⟨(R u99 (R Z1817 u67 67) 99),Z5666,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6808,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z499,(R (R Z4023 u76 76) u112 112),Z499,Z499⟩,⟨(R u121 Z1271 121),(R Z5342 u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1977,(R Z5818 u112 112),Z1977,Z1977⟩,⟨(R u121 Z2962 121),Z6981,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z695,(R (R Z4792 u76 76) u112 112),Z695,Z695⟩,⟨Z1406,Z5455,Z1406,Z1406⟩,⟨(R Z2212 u44 44),Z6128,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3323,Z7248,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3569,Z7775,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z945 84),Z4964,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5597 u96 96),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R (R Z2476 u44 44) u46 46),Z6552,(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩⟩,⟨⟨(R u71 Z362 71),Z3762,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1125 u118 118),Z5234,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u108 Z1859 108),Z5717,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2846 u56 56),Z6875,(R Z2846 u56 56),(R Z2846 u56 56)⟩⟩,⟨⟨Z551,(R Z4427 u96 96),Z551,Z551⟩,⟨Z1317,(R Z5375 u112 112),Z1317,Z1317⟩,⟨(R u71 Z2023 71),(R Z5848 u112 112),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3045 121),Z7048,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4819 u76 76) u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5486,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2234,Z6224,Z2234,Z2234⟩,⟨Z3375,Z7297,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3608,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1010 84),(R Z4987 u96 96),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1741,(R Z5617 u96 96),Z1741,Z1741⟩,⟨Z2560,Z6680,Z2560,Z2560⟩⟩,⟨⟨(R u65 Z418 65),Z3806,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1161 71),Z5275,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1903,Z5748,Z1903,Z1903⟩,⟨Z2863,Z6900,Z2863,Z2863⟩⟩,⟨⟨Z631,Z4645,Z631,Z631⟩,⟨Z1349,Z5410,Z1349,Z1349⟩,⟨(R Z2078 u112 112),Z5984,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7090,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z783,(R Z4839 u76 76),Z783,Z783⟩,⟨(R u126 Z1533 126),(R Z5511 u96 96),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6296,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3427,Z7418,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3472,Z7568,(R u65 Z22 65)⟩,⟨Z864,(R Z4881 u76 76),Z864,Z864⟩,⟨Z1578,Z5550,Z1578,Z1578⟩,⟨(R u126 Z2393 126),Z6404,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R Z298 u69 69),Z3691,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1054,(R Z5040 u112 112),Z1054,Z1054⟩,⟨(R u99 Z1792 99),(R Z5641 u96 96),(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨Z2657,(R Z6762 u116 116),Z2657,Z2657⟩⟩,⟨⟨Z476,Z3863,Z476,Z476⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5318,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z1954,Z5794,Z1954,Z1954⟩,⟨(R u121 Z2950 121),Z6938,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z681,(R Z4769 u76 76),Z681,Z681⟩,⟨Z1389,(R Z5435 u96 96),Z1389,Z1389⟩,⟨(R (R Z2161 u46 46) u58 58),Z6068,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R Z3261 u128 128),Z7190,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3527,Z7692,(R u1 Z45 1)⟩,⟨(R u84 Z906 84),Z4927,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1623,Z5580,Z1623,Z1623⟩,⟨Z2438,Z6484,Z2438,Z2438⟩⟩,⟨⟨Z334,Z3737,Z334,Z334⟩,⟨(R (R Z1098 u30 30) u54 54),Z5214,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1834,(R Z5680 u112 112),Z1834,Z1834⟩,⟨Z2758,(R Z6846 u116 116),Z2758,Z2758⟩⟩,⟨⟨Z515,Z4197,Z515,Z515⟩,⟨(R u121 Z1279 121),(R Z5346 u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u7 Z1992 7),Z5826,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6995,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z701,(R Z4798 u76 76),Z701,Z701⟩,⟨(R Z1415 u20 20),Z5463,(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R u108 (R u99 Z2217 99) 108),Z6152,(R u108 (R u99 Z2217 99) 108),(R u108 (R u99 Z2217 99) 108)⟩,⟨Z3333,Z7256,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3575,Z7790,(R Z162 u20 20)⟩,⟨(R u84 Z952 84),Z4971,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1715,(R (R Z5601 u96 96) u112 112),Z1715,Z1715⟩,⟨(R u57 Z2515 57),Z6580,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u71 Z366 71),Z3778,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1129,(R Z5238 u96 96),Z1129,Z1129⟩,⟨Z1879,(R Z5725 u112 112),Z1879,Z1879⟩,⟨(R Z2850 u56 56),Z6886,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z558,(R (R Z4441 u96 96) u112 112),Z558,Z558⟩,⟨Z1325,(R Z5383 u112 112),Z1325,Z1325⟩,⟨Z2048,Z5858,Z2048,Z2048⟩,⟨(R u121 Z3055 121),Z7059,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z761,(R (R Z4826 u76 76) u96 96),Z761,Z761⟩,⟨Z1478,(R Z5490 u112 112),Z1478,Z1478⟩,⟨(R u108 Z2276 108),Z6240,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3382,Z7320,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z268,Z3613,Z268,Z268⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4995 u112 112),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1749,(R Z5621 u96 96),Z1749,Z1749⟩,⟨(R Z2584 u58 58),Z6713,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u65 Z427 65),Z3821,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1169 71),(R Z5285 u112 112),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1914,(R Z5754 u112 112),Z1914,Z1914⟩,⟨Z2869,Z6911,Z2869,Z2869⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z4671 u112 112),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1364,(R Z5418 u96 96),Z1364,Z1364⟩,⟨(R u57 Z2095 57),Z6000,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3199 126),Z7113,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R (R Z808 u79 79) u96 96) u112 112),(R Z4849 u76 76),(R (R (R Z808 u79 79) u96 96) u112 112),(R (R (R Z808 u79 79) u96 96) u112 112)⟩,⟨(R u126 Z1545 126),(R Z5515 u96 96),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2325,Z6312,Z2325,Z2325⟩,⟨Z3437,Z7444,Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3446,(R Z7451 u116 116),(R u1 Z5 1)⟩,⟨(R u1 Z823 1),(R (R Z4861 u76 76) u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1557,Z5522,Z1557,Z1557⟩,⟨Z2336,(R Z6344 u116 116),Z2336,Z2336⟩⟩,⟨⟨Z286,Z3658,Z286,Z286⟩,⟨Z1025,(R Z5014 u112 112),Z1025,Z1025⟩,⟨Z1754,(R Z5627 u96 96),Z1754,Z1754⟩,⟨(R (R Z2608 u116 116) u118 118),Z6731,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨Z440,Z3833,Z440,Z440⟩,⟨Z1182,(R Z5292 u112 112),Z1182,Z1182⟩,⟨(R Z1923 u69 69),(R Z5769 u112 112),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),Z6920,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨Z652,(R (R Z4738 u76 76) u96 96),Z652,Z652⟩,⟨Z1373,Z5423,Z1373,Z1373⟩,⟨(R u121 Z2119 121),Z6028,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u64 Z3219 64),Z7132,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3498,Z7592,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z887 u20 20),(R (R Z4887 u76 76) u112 112),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1597,(R Z5559 u112 112),Z1597,Z1597⟩,⟨Z2404,Z6428,Z2404,Z2404⟩⟩,⟨⟨(R u7 Z308 7),Z3708,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1067,Z5050,Z1067,Z1067⟩,⟨(R u99 Z1803 99),(R Z5648 u96 96),(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨Z2669,Z6783,Z2669,Z2669⟩⟩,⟨⟨(R Z487 u76 76),Z3881,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u57 Z1242 57),Z5328,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1963,(R Z5801 u112 112),Z1963,Z1963⟩,⟨(R u121 Z2955 121),(R Z6957 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z686,(R Z4782 u76 76),Z686,Z686⟩,⟨Z1394,(R Z5441 u96 96),Z1394,Z1394⟩,⟨Z2171,Z6100,Z2171,Z2171⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7199,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3547,Z7740,(R u65 Z66 65)⟩,⟨Z917,Z4946,Z917,Z917⟩,⟨(R u1 Z1668 1),(R Z5589 u96 96),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2450 u79 79) u112 112),Z6512,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩⟩,⟨⟨(R u7 Z339 7),Z3753,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1105,(R Z5222 u96 96),Z1105,Z1105⟩,⟨(R u108 (R u99 Z1846 99) 108),(R Z5689 u112 112),(R u108 (R u99 Z1846 99) 108),(R u108 (R u99 Z1846 99) 108)⟩,⟨(R Z2769 u118 118),Z6855,(R Z2769 u118 118),(R Z2769 u118 118)⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R Z4319 u96 96),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5356 u112 112),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u71 Z2012 71),Z5834,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3021 57),Z7008,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4805 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u84 Z1435 84),Z5475,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u108 (R u99 Z2224 99) 108),Z6180,(R u108 (R u99 Z2224 99) 108),(R u108 (R u99 Z2224 99) 108)⟩,⟨Z3352,Z7267,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3589,(R Z7815 u116 116),(R u84 Z179 84)⟩,⟨(R u84 Z998 84),(R Z4979 u96 96),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1729,(R Z5609 u96 96),Z1729,Z1729⟩,⟨(R u121 Z2542 121),Z6608,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z386,Z3787,Z386,Z386⟩,⟨(R u7 Z1141 7),(R Z5245 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1894,(R Z5733 u112 112),Z1894,Z1894⟩,⟨(R u120 Z2855 120),Z6891,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨Z606,(R Z4461 u96 96),Z606,Z606⟩,⟨Z1337,(R Z5397 u112 112),Z1337,Z1337⟩,⟨Z2057,Z5956,Z2057,Z2057⟩,⟨(R u121 Z3060 121),Z7073,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z772,(R (R (R Z4831 u76 76) u96 96) u112 112),Z772,Z772⟩,⟨Z1487,Z5501,Z1487,Z1487⟩,⟨(R u108 (R Z2292 u76 76) 108),Z6260,(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,⟨Z3390,(R Z7341 u116 116),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3454,Z7465,(R u1 Z12 1)⟩,⟨(R u65 Z847 65),(R Z4866 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1564,Z5531,Z1564,Z1564⟩,⟨Z2345,Z6360,Z2345,Z2345⟩⟩,⟨⟨Z290,Z3670,Z290,Z290⟩,⟨Z1038,Z5027,Z1038,Z1038⟩,⟨Z1758,(R (R Z5632 u96 96) u112 112),Z1758,Z1758⟩,⟨Z2620,Z6745,Z2620,Z2620⟩⟩,⟨⟨Z454,Z3840,Z454,Z454⟩,⟨(R Z1206 u56 56),Z5301,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z1931,Z5777,Z1931,Z1931⟩,⟨(R u57 Z2940 57),Z6929,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z663,(R (R Z4744 u76 76) u112 112),Z663,Z663⟩,⟨Z1378,Z5427,Z1378,Z1378⟩,⟨(R u121 Z2126 121),Z6040,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3254,Z7147,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3505,Z7602,(R u1 Z38 1)⟩,⟨Z897,(R Z4896 u76 76),Z897,Z897⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z5567 u112 112),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2413,Z6448,Z2413,Z2413⟩⟩,⟨⟨(R u7 Z315 7),Z3715,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1074 u69 69),Z5193,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z5661,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2719,(R Z6791 u116 116),Z2719,Z2719⟩⟩,⟨⟨Z491,(R Z4007 u76 76),Z491,Z491⟩,⟨(R u121 Z1265 121),Z5339,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z1974 u118 118),Z5812,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z2959 121),Z6974,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z691,(R (R Z4786 u76 76) u96 96),Z691,Z691⟩,⟨Z1400,(R Z5447 u112 112),Z1400,Z1400⟩,⟨Z2187,Z6116,Z2187,Z2187⟩,⟨Z3319,Z7217,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3564,Z7760,(R u65 Z70 65)⟩,⟨(R Z941 u20 20),Z4952,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u65 Z1695 65),(R Z5593 u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u64 Z2462 64),Z6532,(R u64 Z2462 64),(R u64 Z2462 64)⟩⟩,⟨⟨(R u7 Z343 7),Z3758,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1114,(R Z5228 u112 112),Z1114,Z1114⟩,⟨(R u108 (R u99 Z1853 99) 108),Z5704,(R u108 (R u99 Z1853 99) 108),(R u108 (R u99 Z1853 99) 108)⟩,⟨Z2837,(R Z6861 u116 116),Z2837,Z2837⟩⟩,⟨⟨Z547,Z4387,Z547,Z547⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5366 u112 112),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u71 Z2019 71),(R Z5842 u112 112),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3032 57),Z7026,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4812 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1464,(R Z5481 u112 112),Z1464,Z1464⟩,⟨(R u99 Z2230 99),Z6196,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3359,(R Z7285 u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3595,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1004 84),(R (R Z4984 u96 96) u112 112),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1738,(R Z5613 u96 96),Z1738,Z1738⟩,⟨(R u121 Z2550 121),Z6664,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u1 Z398 1),Z3801,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1148 7),(R Z5261 u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1899,Z5741,Z1899,Z1899⟩,⟨(R u120 Z2859 120),Z6896,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨Z621,Z4587,Z621,Z621⟩,⟨Z1341,(R Z5402 u112 112),Z1341,Z1341⟩,⟨Z2069,Z5972,Z2069,Z2069⟩,⟨(R u108 Z3107 108),(R Z7080 u116 116),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z779,(R (R Z4836 u76 76) u96 96),Z779,Z779⟩,⟨Z1497,Z5508,Z1497,Z1497⟩,⟨Z2310,Z6284,Z2310,Z2310⟩,⟨Z3422,(R Z7375 u116 116),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3469,(R Z7510 u116 116),(R u1 Z17 1)⟩,⟨(R u65 Z854 65),(R Z4874 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1574,Z5541,Z1574,Z1574⟩,⟨(R u126 Z2382 126),Z6384,(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨(R Z295 u69 69),Z3677,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1049,Z5035,Z1049,Z1049⟩,⟨Z1762,(R (R Z5637 u96 96) u112 112),Z1762,Z1762⟩,⟨Z2652,Z6755,Z2652,Z2652⟩⟩,⟨⟨Z462,Z3859,Z462,Z462⟩,⟨(R u120 Z1212 120),Z5312,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5789 u112 112),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z2947 57),Z6934,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4749 u76 76),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1386,(R Z5432 u96 96),Z1386,Z1386⟩,⟨Z2145,Z6056,Z2145,Z2145⟩,⟨(R Z3258 u128 128),(R Z7165 u116 116),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3521,Z7657,(R u1 Z42 1)⟩,⟨(R u84 Z903 84),(R Z4903 u76 76),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1614,Z5575,Z1614,Z1614⟩,⟨Z2425,Z6464,Z2425,Z2425⟩⟩,⟨⟨(R u71 Z322 71),Z3722,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1079,Z5206,Z1079,Z1079⟩,⟨Z1818,Z5668,Z1818,Z1818⟩,⟨(R (R Z2743 u54 54) u61 61),Z6839,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z503,(R Z4035 u76 76),Z503,Z503⟩,⟨(R u121 Z1274 121),(R Z5343 u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u7 Z1981 7),(R Z5819 u112 112),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2963 121),Z6986,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z696,(R Z4793 u76 76),Z696,Z696⟩,⟨Z1407,Z5456,Z1407,Z1407⟩,⟨(R (R Z2213 u35 35) u44 44),Z6132,(R (R Z2213 u35 35) u44 44),(R (R Z2213 u35 35) u44 44)⟩,⟨Z3325,Z7252,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3570,Z7786,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z947 84),Z4965,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u65 Z1703 65),(R Z5598 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2507,(R Z6564 u116 116),Z2507,Z2507⟩⟩,⟨⟨(R u71 Z363 71),Z3763,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1126 u118 118),(R Z5235 u96 96),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u108 Z1862 108),(R Z5718 u112 112),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R Z2847 u56 56),(R Z6881 u116 116),(R Z2847 u56 56),(R Z2847 u56 56)⟩⟩,⟨⟨Z552,(R Z4431 u96 96),Z552,Z552⟩,⟨Z1319,Z5376,Z1319,Z1319⟩,⟨Z2030,(R Z5849 u112 112),Z2030,Z2030⟩,⟨(R u121 Z3046 121),(R Z7051 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4822 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5487,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u99 Z2235 99),(R Z6228 u116 116),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3376,Z7298,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z247,Z3609,Z247,Z247⟩,⟨(R u84 Z1013 84),(R Z4989 u96 96),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1743,(R (R Z5618 u96 96) u112 112),Z1743,Z1743⟩,⟨Z2576,Z6688,Z2576,Z2576⟩⟩,⟨⟨(R u65 Z421 65),Z3808,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1163 71),Z5277,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1905,Z5749,Z1905,Z1905⟩,⟨Z2864,Z6902,Z2864,Z2864⟩⟩,⟨⟨Z632,Z4647,Z632,Z632⟩,⟨Z1351,Z5413,Z1351,Z1351⟩,⟨Z2083,Z5988,Z2083,Z2083⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7097,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R (R Z805 u76 76) u79 79) u96 96),(R (R Z4842 u76 76) u112 112),(R (R (R Z805 u76 76) u79 79) u96 96),(R (R (R Z805 u76 76) u79 79) u96 96)⟩,⟨(R u126 Z1535 126),(R Z5512 u96 96),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6300,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3428,Z7425,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3473,Z7578,(R u65 Z23 65)⟩,⟨Z871,(R Z4882 u76 76),Z871,Z871⟩,⟨Z1579,Z5551,Z1579,Z1579⟩,⟨(R u126 Z2394 126),Z6408,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R u7 Z302 7),Z3692,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1058,(R Z5041 u112 112),Z1058,Z1058⟩,⟨(R u99 Z1793 99),(R Z5642 u96 96),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R u99 Z2658 99),Z6767,(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨Z483,Z3864,Z483,Z483⟩,⟨(R u120 Z1224 120),(R Z5320 u112 112),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z1955,(R Z5796 u112 112),Z1955,Z1955⟩,⟨(R u121 Z2951 121),Z6940,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z682,(R (R Z4771 u76 76) u96 96),Z682,Z682⟩,⟨Z1390,(R (R Z5436 u96 96) u112 112),Z1390,Z1390⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6080,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3263,Z7192,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3530,Z7702,(R u65 Z62 65)⟩,⟨Z908,Z4935,Z908,Z908⟩,⟨(R u64 Z1625 64),Z5583,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2439,(R Z6488 u116 116),Z2439,Z2439⟩⟩,⟨⟨(R u7 Z335 7),Z3738,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5215 u112 112),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1837,Z5685,Z1837,Z1837⟩,⟨Z2761,Z6848,Z2761,Z2761⟩⟩,⟨⟨Z517,(R Z4201 u96 96),Z517,Z517⟩,⟨(R u121 Z1280 121),(R Z5348 u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u7 Z1993 7),Z5827,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6996,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z702,(R Z4799 u76 76),Z702,Z702⟩,⟨(R Z1419 u20 20),(R Z5466 u112 112),(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R u108 Z2219 108),Z6160,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3337,Z7262,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z163,Z3579,(R Z7794 u116 116),Z163⟩,⟨Z958,(R Z4972 u112 112),Z958,Z958⟩,⟨Z1718,(R Z5602 u96 96),Z1718,Z1718⟩,⟨(R u57 Z2518 57),Z6584,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z367 71),Z3780,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1132 7),(R Z5239 u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1883,Z5727,Z1883,Z1883⟩,⟨Z2851,Z6887,Z2851,Z2851⟩⟩,⟨⟨Z560,(R (R Z4443 u96 96) u112 112),Z560,Z560⟩,⟨Z1326,Z5388,Z1326,Z1326⟩,⟨Z2052,Z5859,Z2052,Z2052⟩,⟨(R u121 Z3056 121),Z7063,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z765,(R (R Z4827 u76 76) u96 96),Z765,Z765⟩,⟨Z1479,(R Z5492 u112 112),Z1479,Z1479⟩,⟨(R u108 Z2282 108),Z6244,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3384,Z7322,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z269,Z3620,Z269,Z269⟩,⟨(R (R u84 Z1020 84) u116 116),Z4996,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1750,(R Z5623 u96 96),Z1750,Z1750⟩,⟨(R (R Z2585 u54 54) u58 58),Z6716,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u65 Z428 65),Z3823,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1171 71),Z5287,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z1919 u69 69),Z5759,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2877,Z6912,Z2877,Z2877⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z4734 u76 76),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1368,Z5419,Z1368,Z1368⟩,⟨(R u57 Z2102 57),Z6008,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3206 126),Z7120,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112),(R Z4850 u76 76),(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112),(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112)⟩,⟨(R u126 Z1546 126),(R Z5516 u96 96),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2326,Z6316,Z2326,Z2326⟩,⟨Z3439,Z7445,Z3439,Z3439⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3447,Z7458,(R u1 Z6 1)⟩,⟨(R u65 Z840 65),(R Z4862 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1558,Z5523,Z1558,Z1558⟩,⟨Z2339,Z6348,Z2339,Z2339⟩⟩,⟨⟨Z287,Z3661,Z287,Z287⟩,⟨Z1030,Z5015,Z1030,Z1030⟩,⟨Z1755,(R Z5628 u96 96),Z1755,Z1755⟩,⟨(R Z2611 u118 118),Z6733,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨Z443,Z3835,Z443,Z443⟩,⟨Z1184,(R Z5294 u112 112),Z1184,Z1184⟩,⟨Z1924,(R Z5770 u112 112),Z1924,Z1924⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),Z6922,(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩⟩,⟨⟨Z653,(R Z4739 u76 76),Z653,Z653⟩,⟨Z1374,(R Z5424 u112 112),Z1374,Z1374⟩,⟨(R u121 Z2121 121),Z6030,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u64 Z3220 64),Z7137,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨Z35,Z3500,Z7594,Z35⟩,⟨(R u84 Z891 84),(R (R Z4888 u76 76) u112 112),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1600 u79 79) u96 96),Z5562,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2407,Z6432,Z2407,Z2407⟩⟩,⟨⟨(R u7 Z309 7),Z3710,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1070 u69 69),Z5052,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u99 Z1805 99),(R Z5649 u96 96),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨Z2674,Z6784,Z2674,Z2674⟩⟩,⟨⟨(R Z488 u76 76),(R Z3973 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u57 Z1248 57),(R Z5333 u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1965,Z5805,Z1965,Z1965⟩,⟨(R u121 Z2956 121),Z6961,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z687,(R Z4783 u76 76),Z687,Z687⟩,⟨Z1395,(R Z5442 u96 96),Z1395,Z1395⟩,⟨(R u108 Z2173 108),Z6104,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z7200 u116 116),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3548,Z7742,(R u65 Z67 65)⟩,⟨Z935,Z4947,Z935,Z935⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5590 u96 96),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R (R Z2451 u79 79) u112 112),Z6516,(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩⟩,⟨⟨(R u7 Z340 7),Z3754,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1107,Z5223,Z1107,Z1107⟩,⟨(R u99 Z1848 99),(R Z5691 u112 112),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R Z2770 u118 118),Z6857,(R Z2770 u118 118),(R Z2770 u118 118)⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),(R Z4343 u112 112),(R (R (R Z541 u67 67) u76 76) u79 79),(R (R (R Z541 u67 67) u76 76) u79 79)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5357,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u71 Z2013 71),Z5837,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3022 57),Z7010,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4806 u76 76) u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1443 u76 76) u96 96),Z5476,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u108 Z2225 108),Z6184,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3353,(R Z7270 u116 116),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3591,(R Z7835 u116 116),(R u84 Z183 84)⟩,⟨(R u84 Z999 84),(R Z4981 u96 96),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1734,(R (R Z5610 u96 96) u112 112),Z1734,Z1734⟩,⟨(R u121 Z2544 121),Z6620,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z387,Z3789,Z387,Z387⟩,⟨(R u7 Z1143 7),(R Z5246 u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1895,(R Z5734 u112 112),Z1895,Z1895⟩,⟨(R u120 Z2856 120),Z6892,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨Z609,(R Z4463 u96 96),Z609,Z609⟩,⟨Z1338,(R Z5398 u112 112),Z1338,Z1338⟩,⟨(R u120 Z2059 120),Z5960,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3071,Z7074,Z3071,Z3071⟩⟩,⟨⟨Z773,(R (R Z4832 u76 76) u96 96),Z773,Z773⟩,⟨Z1490,Z5502,Z1490,Z1490⟩,⟨(R (R u108 (R Z2293 u76 76) 108) u112 112),Z6264,(R (R u108 (R Z2293 u76 76) 108) u112 112),(R (R u108 (R Z2293 u76 76) 108) u112 112)⟩,⟨Z3412,Z7357,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3455,(R Z7466 u116 116),(R u1 Z13 1)⟩,⟨(R u65 Z849 65),(R Z4867 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1565,(R Z5535 u112 112),Z1565,Z1565⟩,⟨Z2346,Z6364,Z2346,Z2346⟩⟩,⟨⟨Z291,Z3671,Z291,Z291⟩,⟨Z1044,Z5028,Z1044,Z1044⟩,⟨Z1759,(R (R Z5633 u96 96) u112 112),Z1759,Z1759⟩,⟨(R Z2634 u35 35),(R Z6746 u116 116),(R Z2634 u35 35),(R Z2634 u35 35)⟩⟩,⟨⟨Z456,Z3841,Z456,Z456⟩,⟨(R (R Z1207 u20 20) u56 56),Z5305,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z1937,Z5781,Z1937,Z1937⟩,⟨(R u57 Z2941 57),(R Z6930 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z673 u30 30),(R Z4745 u76 76),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1379,Z5429,Z1379,Z1379⟩,⟨(R u121 Z2128 121),Z6044,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3255,(R Z7150 u116 116),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3506,Z7604,(R u1 Z39 1)⟩,⟨Z899,(R Z4897 u76 76),Z899,Z899⟩,⟨(R Z1605 u79 79),(R Z5568 u112 112),(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2415,Z6452,Z2415,Z2415⟩⟩,⟨⟨(R u7 Z316 7),Z3716,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1075 u69 69),Z5198,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u99 (R Z1815 u67 67) 99),Z5664,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨Z2735,Z6794,Z2735,Z2735⟩⟩,⟨⟨(R Z492 u76 76),(R Z4019 u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u121 Z1268 121),(R Z5340 u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z1975 u118 118),Z5813,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2960 121),Z6976,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z692,(R Z4787 u76 76),Z692,Z692⟩,⟨Z1401,Z5448,Z1401,Z1401⟩,⟨Z2189,Z6120,Z2189,Z2189⟩,⟨Z3321,Z7224,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3566,Z7771,(R u65 Z71 65)⟩,⟨(R Z942 u20 20),(R Z4953 u96 96),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5594 u96 96),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2463,Z6536,Z2463,Z2463⟩⟩,⟨⟨(R u7 Z344 7),Z3759,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1119,Z5231,Z1119,Z1119⟩,⟨(R u108 Z1855 108),(R Z5710 u112 112),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2838,Z6869,Z2838,Z2838⟩⟩,⟨⟨Z548,Z4407,Z548,Z548⟩,⟨Z1315,Z5371,Z1315,Z1315⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z5845 u112 112),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u57 Z3033 57),Z7038,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4813 u76 76) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5483,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u99 Z2232 99),Z6200,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3372,Z7293,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3596,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1007 84),(R Z4985 u96 96),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1739,(R Z5615 u96 96),Z1739,Z1739⟩,⟨(R u121 Z2551 121),(R Z6668 u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u1 Z405 1),Z3803,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u7 Z1149 7),Z5266,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1900,Z5745,Z1900,Z1900⟩,⟨(R u120 Z2860 120),Z6898,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨Z623,Z4619,Z623,Z623⟩,⟨Z1346,Z5404,Z1346,Z1346⟩,⟨(R u120 Z2072 120),Z5976,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R (R Z3119 u116 116) u128 128),Z7083,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z780,(R (R Z4837 u76 76) u96 96),Z780,Z780⟩,⟨Z1498,(R Z5509 u96 96),Z1498,Z1498⟩,⟨Z2313,(R Z6288 u116 116),Z2313,Z2313⟩,⟨Z3424,(R Z7390 u116 116),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3470,(R Z7520 u116 116),(R u1 Z18 1)⟩,⟨(R u65 Z856 65),(R Z4875 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1576,(R Z5544 u112 112),Z1576,Z1576⟩,⟨(R u126 Z2384 126),Z6392,(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨(R Z296 u69 69),Z3689,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1051,(R Z5036 u112 112),Z1051,Z1051⟩,⟨Z1763,(R Z5638 u96 96),Z1763,Z1763⟩,⟨(R u99 Z2655 99),Z6759,(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨Z472,Z3861,Z472,Z472⟩,⟨(R u120 (R u84 Z1215 84) 120),(R Z5314 u96 96),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨Z1951,Z5790,Z1951,Z1951⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6936,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z679,(R Z4750 u76 76),Z679,Z679⟩,⟨Z1387,(R Z5433 u96 96),Z1387,Z1387⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6060,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R Z3259 u128 128),Z7166,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3522,Z7659,(R u1 Z43 1)⟩,⟨(R u84 Z904 84),Z4921,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u64 Z1615 64),Z5576,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2426,Z6472,Z2426,Z2426⟩⟩,⟨⟨(R u71 Z332 71),Z3733,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1082,Z5208,Z1082,Z1082⟩,⟨Z1830,Z5670,Z1830,Z1830⟩,⟨(R (R Z2744 u54 54) u61 61),Z6843,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z509,(R Z4071 u96 96),Z509,Z509⟩,⟨(R u121 Z1276 121),(R Z5344 u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u7 Z1986 7),(R Z5821 u112 112),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2964 121),(R Z6990 u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z699,(R Z4794 u76 76),Z699,Z699⟩,⟨Z1410,(R Z5457 u112 112),Z1410,Z1410⟩,⟨(R (R Z2214 u35 35) u44 44),Z6136,(R (R Z2214 u35 35) u44 44),(R (R Z2214 u35 35) u44 44)⟩,⟨Z3326,Z7254,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3572,Z7788,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z948 84),(R Z4966 u96 96),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u65 Z1704 65),(R Z5599 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2509 57),Z6568,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z364 71),Z3775,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1127 u118 118),(R Z5236 u96 96),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1871,Z5723,Z1871,Z1871⟩,⟨(R Z2848 u56 56),Z6884,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z554,(R Z4435 u96 96),Z554,Z554⟩,⟨Z1320,Z5377,Z1320,Z1320⟩,⟨Z2031,(R Z5852 u112 112),Z2031,Z2031⟩,⟨(R u121 Z3047 121),Z7054,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z758,(R Z4824 u76 76),Z758,Z758⟩,⟨Z1475,(R Z5488 u112 112),Z1475,Z1475⟩,⟨(R u108 Z2270 108),Z6232,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3378,Z7301,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z259,Z3610,Z259,Z259⟩,⟨(R u84 Z1017 84),(R Z4990 u96 96),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1744,(R Z5619 u96 96),Z1744,Z1744⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6704 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u65 Z422 65),Z3809,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1165 71),Z5283,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1909,Z5752,Z1909,Z1909⟩,⟨Z2865,Z6905,Z2865,Z2865⟩⟩,⟨⟨Z635,(R Z4655 u112 112),Z635,Z635⟩,⟨Z1358,Z5414,Z1358,Z1358⟩,⟨(R u57 Z2086 57),Z5992,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7102,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R (R Z806 u76 76) u79 79) u112 112),(R Z4847 u76 76),(R (R (R Z806 u76 76) u79 79) u112 112),(R (R (R Z806 u76 76) u79 79) u112 112)⟩,⟨(R u126 Z1536 126),(R Z5513 u96 96),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6304,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3430,Z7435,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3475,Z7588,(R u65 Z31 65)⟩,⟨Z882,(R (R Z4883 u76 76) u112 112),Z882,Z882⟩,⟨Z1590,(R Z5552 u112 112),Z1590,Z1590⟩,⟨(R Z2396 u112 112),Z6410,(R Z2396 u112 112),(R Z2396 u112 112)⟩⟩,⟨⟨(R u7 Z304 7),Z3694,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1060,Z5045,Z1060,Z1060⟩,⟨(R u99 Z1794 99),(R Z5643 u96 96),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R u99 Z2659 99),Z6771,(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨Z484,Z3866,Z484,Z484⟩,⟨(R u120 (R u84 Z1227 84) 120),Z5325,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨Z1957,(R Z5797 u112 112),Z1957,Z1957⟩,⟨(R u121 Z2952 121),(R Z6944 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z683,(R Z4774 u76 76),Z683,Z683⟩,⟨Z1391,(R Z5437 u96 96),Z1391,Z1391⟩,⟨(R u108 Z2163 108),Z6084,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7193,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3531,Z7704,(R u65 Z63 65)⟩,⟨Z909,(R Z4939 u96 96),Z909,Z909⟩,⟨(R u64 Z1626 64),Z5586,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2441,Z6492,Z2441,Z2441⟩⟩,⟨⟨(R u7 Z336 7),Z3739,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5218,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z1839 u35 35) u44 44),Z5686,(R (R Z1839 u35 35) u44 44),(R (R Z1839 u35 35) u44 44)⟩,⟨Z2764,Z6851,Z2764,Z2764⟩⟩,⟨⟨Z518,(R Z4263 u96 96),Z518,Z518⟩,⟨Z1282,(R Z5350 u96 96),Z1282,Z1282⟩,⟨(R u7 Z1997 7),Z5828,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6998,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z703,(R (R Z4800 u76 76) u96 96),Z703,Z703⟩,⟨(R u84 Z1422 84),Z5471,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u108 (R u99 Z2220 99) 108),Z6168,(R u108 (R u99 Z2220 99) 108),(R u108 (R u99 Z2220 99) 108)⟩,⟨Z3339,(R Z7263 u116 116),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3581,Z7803,(R Z164 u20 20)⟩,⟨Z961,Z4975,Z961,Z961⟩,⟨Z1723,(R Z5606 u96 96),Z1723,Z1723⟩,⟨(R u121 Z2535 121),Z6592,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z368 71),Z3782,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1135 7),(R (R Z5240 u96 96) u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1885,Z5730,Z1885,Z1885⟩,⟨(R u120 Z2852 120),Z6888,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨Z563,(R Z4451 u96 96),Z563,Z563⟩,⟨Z1328,(R Z5390 u112 112),Z1328,Z1328⟩,⟨(R Z2053 u56 56),Z5864,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z3057 121),Z7068,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z769,(R (R Z4828 u76 76) u96 96),Z769,Z769⟩,⟨Z1481,(R Z5493 u112 112),Z1481,Z1481⟩,⟨(R (R u108 Z2289 108) u112 112),Z6248,(R (R u108 Z2289 108) u112 112),(R (R u108 Z2289 108) u112 112)⟩,⟨Z3385,Z7332,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z270,Z3632,Z270,Z270⟩,⟨(R (R u84 Z1021 84) u116 116),Z5001,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1751,(R Z5624 u96 96),Z1751,Z1751⟩,⟨(R (R Z2586 u54 54) u58 58),Z6723,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u65 Z430 65),Z3824,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1172 71),Z5288,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z1920 u69 69),(R Z5761 u112 112),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u120 Z2914 120),(R Z6915 u116 116),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R Z4735 u76 76),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1369,Z5420,Z1369,Z1369⟩,⟨(R u121 Z2112 121),Z6012,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3209 126),Z7123,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z811,(R (R Z4852 u76 76) u112 112),Z811,Z811⟩,⟨(R Z1547 u96 96),(R Z5517 u96 96),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨Z2330,Z6328,Z2330,Z2330⟩,⟨Z3441,Z7447,Z3441,Z3441⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43783 ok43783)
