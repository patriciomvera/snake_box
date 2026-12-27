import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s34202 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3293455) (lf 8560054953404329705510) (lf 548869)) (node (lf 11208532131) (lf 14228217940) (lf 11208532131) (lf 11208532131)) (node (lf 125907840311429) (lf 8634103141776224976940) (lf 125907840311429) (lf 125907840311429)) (node (lf 15772459235) (lf 1103509461182251016) (lf 15772459235) (lf 15772459235))) (node (node (lf 81000833945388945089052676) (lf 3391829) (lf 8781695118660283990078) (lf 81000833945388945089052676)) (node (lf 90067113590792198824411146) (lf 8633850929201975492632) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 100344827939107644646129676) (lf 9150620987438333214772) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8121032805) (lf 7010510420318724866056) (lf 8121032805) (lf 8121032805))) (node (node (lf 46731190542357) (lf 3383707) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879686289) (lf 6641602571436743295004) (lf 11879686289) (lf 11879686289)) (node (lf 1744981) (lf 123157785346106) (lf 1744981) (lf 1744981)) (node (lf 8855513644349823500462) (lf 8560081960708442816524) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14563877013) (lf 963869285632622644) (lf 14563877013) (lf 14563877013)) (node (lf 94905178124558541550600218) (lf 8486529180390187106332) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101272277) (lf 9150639019429028773972) (lf 15101272277) (lf 15101272277)) (node (lf 2023543) (lf 7305703369191469744150) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1597579) (lf 3309863) (lf 7969876236634862157862) (lf 1597579)) (node (lf 99517413499043) (lf 1117015862219309152) (lf 99517413499043) (lf 99517413499043)) (node (lf 8486466157489704943750) (lf 8486322028001467220020) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 107598678076771388835266596) (lf 1103473178237517846) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1187975) (lf 3539297) (lf 8560262138778398425162) (lf 1187975)) (node (lf 26941055131685) (lf 8264961083723387158552) (lf 26941055131685) (lf 26941055131685)) (node (lf 6376005711) (lf 112162400469046) (lf 6376005711) (lf 6376005711)) (node (lf 109412288176133265261609002) (lf 7453340364479616499720) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 117110136316053) (lf 1008889888743620632) (lf 117110136316053) (lf 117110136316053)) (node (lf 12282388627) (lf 8264952078723155656732) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834291348) (lf 8634031101774372962380) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 13577312604388730732592) (lf 8560036929110215540756) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 15944730714125) (lf 837769595577647158) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564735) (lf 7822230229749414133804) (lf 1564735) (lf 1564735)) (node (lf 122060556353690) (lf 8855473100950141190230) (lf 122060556353690) (lf 122060556353690)) (node (lf 8121032793) (lf 7969885235038023893014) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 11074117765) (lf 3408183) (lf 8560081977201117233194) (lf 11074117765)) (node (lf 100617059360931) (lf 15435874315) (lf 100617059360931) (lf 100617059360931)) (node (lf 15638077577) (lf 8265060178308352278580) (lf 15638077577) (lf 15638077577)) (node (lf 57731273252903) (lf 6051162634893771505672) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5435957261) (lf 3457387) (lf 5435957261) (lf 5435957261)) (node (lf 792728653582860428) (lf 8855355973274968883224) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8781650092566125297862) (lf 123157516910646) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7315742765) (lf 6051198665889813790732) (lf 7315742765) (lf 7315742765))) (node (node (lf 84023517546408279848181766) (lf 837755296490422283) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4228309031) (lf 7822257242551085383708) (lf 4228309031) (lf 4228309031)) (node (lf 122609976631447) (lf 9150611993433217990732) (lf 122609976631447) (lf 122609976631447)) (node (lf 974965) (lf 8560262109091584475156) (lf 974965) (lf 974965))) (node (node (lf 2080595991) (lf 12214919222) (lf 2080595991) (lf 2080595991)) (node (lf 5033730115) (lf 7822257251347178405932) (lf 5033730115) (lf 5033730115)) (node (lf 15101305037) (lf 8855491120846208843872) (lf 15101305037) (lf 15101305037)) (node (lf 892989) (lf 6272631660065350516762) (lf 892989) (lf 892989)))) (node (node (node (lf 9739988966106397196292) (lf 3211591) (lf 8191327243009885143088) (lf 9739988966106397196292)) (node (lf 319497) (lf 6346382606463792283672) (lf 319497) (lf 319497)) (node (lf 15772262603) (lf 8486466143189543338036) (lf 15772262603) (lf 15772262603)) (node (lf 135805189808295) (lf 7305586267904576503816) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1812111379) (lf 3506547) (lf 1812111379) (lf 1812111379)) (node (lf 12819243183) (lf 8634085116382599184408) (lf 12819243183) (lf 12819243183)) (node (lf 132505178579089) (lf 7896161328929044070458) (lf 132505178579089) (lf 132505178579089)) (node (lf 15906480301) (lf 6493929530858903093260) (lf 15906480301) (lf 15906480301))) (node (node (lf 13745439023113) (lf 954857688331354156) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653868811560468630) (lf 8265096193911231774748) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426882073) (lf 8412724220483030745172) (lf 66526426882073) (lf 66526426882073)) (node (lf 2023651) (lf 6494001593950499291158) (lf 2023651) (lf 2023651))) (node (node (lf 10671595673) (lf 13691347020) (lf 10671595673) (lf 10671595673)) (node (lf 11953940561512599404548) (lf 8265096202707324796972) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1585320401457348696) (lf 128658296356966) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3318163) (lf 7969741127546529169444) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211543) (lf 7305703377987562766374) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 1035945571099918422) (lf 11476983971) (lf 11476983971)) (node (lf 56630687883331) (lf 8855473077860397006892) (lf 56630687883331) (lf 56630687883331)) (node (lf 15504007363) (lf 1103473177566429196) (lf 15504007363) (lf 15504007363))) (node (node (lf 112711552868493) (lf 3539285) (lf 8560199086184591867974) (lf 112711552868493)) (node (lf 129204361732267) (lf 7527082313574408159256) (lf 129204361732267) (lf 129204361732267)) (node (lf 114912724082829) (lf 128654940913716) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638257893) (lf 7674593206973476683784) (lf 15638257893) (lf 15638257893))) (node (node (lf 83417800140907063963435012) (lf 117656804573195) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1080961229026328720) (lf 8264916049926136627228) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 102762974726248130400632900) (lf 9150620990736868098106) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1974385) (lf 6124994653782087483412) (lf 1974385) (lf 1974385))) (node (node (lf 1269787) (lf 1035926879402246196) (lf 1269787) (lf 1269787)) (node (lf 102816351084699) (lf 125354795368476) (lf 102816351084699) (lf 102816351084699)) (node (lf 16711950553) (lf 136353669906516) (lf 16711950553) (lf 16711950553)) (node (lf 7986798679) (lf 8560081966206000955414) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 7158066364012550996100) (lf 3309867) (lf 8560199068592405823526) (lf 7158066364012550996100)) (node (lf 125906229502117) (lf 1053967666190827620) (lf 125906229502117) (lf 125906229502117)) (node (lf 14564335815) (lf 100067638165556) (lf 14564335815) (lf 14564335815)) (node (lf 125909316706469) (lf 1044925281758674980) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1302667) (lf 3457381) (lf 8781623070961850581072) (lf 1302667)) (node (lf 33538393350181) (lf 9150404799263056248856) (lf 33538393350181) (lf 33538393350181)) (node (lf 6375989319) (lf 8634031089679745056822) (lf 6375989319) (lf 6375989319)) (node (lf 131407411962027) (lf 8191246156226359771144) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 117110136283269) (lf 1053925885017407512) (lf 117110136283269) (lf 117110136283269)) (node (lf 1482805) (lf 8855247889082935050268) (lf 1482805) (lf 1482805)) (node (lf 48934106488855) (lf 8265105227498765598796) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507192074417) (lf 8560054943508725055508) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10478164998020038606860) (lf 963870384875814966) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12819325103) (lf 8486313016404165951532) (lf 12819325103) (lf 12819325103)) (node (lf 1810525) (lf 9150639020528540401750) (lf 1810525) (lf 1810525)) (node (lf 1153058410315284712) (lf 7674755344256643710998) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 13221798021) (lf 3440955) (lf 8781623050071129653290) (lf 13221798021)) (node (lf 819750800901554310) (lf 1117021359509012586) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1044949476048404616) (lf 9150503893848021368884) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 108203214782563847118798886) (lf 7231754255613330292744) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 9731940489) (lf 3309935) (lf 9731940489) (lf 9731940489)) (node (lf 1062946280693858444) (lf 8412670144302153367576) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 62128917192721) (lf 125356540198966) (lf 62128917192721) (lf 62128917192721)) (node (lf 7315693645) (lf 7010429357724455305228) (lf 7315693645) (lf 7315693645))) (node (node (lf 100615985504407) (lf 954848892238331932) (lf 100615985504407) (lf 100615985504407)) (node (lf 93696104730988573316399126) (lf 8633913981795782049820) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076798002144061571270) (lf 126457528238156) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 974931) (lf 6493947550754970746902) (lf 974931) (lf 974931))) (node (node (lf 6375596055) (lf 1053944574500093963) (lf 6375596055) (lf 6375596055)) (node (lf 15235326147) (lf 8633913990591875072044) (lf 15235326147) (lf 15235326147)) (node (lf 14832738461) (lf 131956428636256) (lf 14832738461) (lf 14832738461)) (node (lf 2105581) (lf 7969759136447480545306) (lf 2105581) (lf 2105581)))) (node (node (node (lf 106507) (lf 3342663) (lf 8781695110963702595632) (lf 106507)) (node (lf 3288637449) (lf 8412417942723020161048) (lf 3288637449) (lf 3288637449)) (node (lf 15772246211) (lf 8486511179185817124916) (lf 15772246211) (lf 15772246211)) (node (lf 9076843046387410583718) (lf 8191029983444245594120) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 12013707411) (lf 3449251) (lf 12013707411) (lf 12013707411)) (node (lf 16040452267) (lf 8855464059666025971736) (lf 16040452267) (lf 16040452267)) (node (lf 8855446076609906966672) (lf 8634031091878768312378) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129856897103) (lf 8559964867118130970636) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 48929945346057) (lf 1026915282369413164) (lf 48929945346057) (lf 48929945346057)) (node (lf 450585) (lf 8855392004271011168284) (lf 450585) (lf 450585)) (node (lf 66526963769369) (lf 9150593983432754987092) (lf 66526963769369) (lf 66526963769369)) (node (lf 1859763) (lf 7969741119849947774998) (lf 1859763) (lf 1859763))) (node (node (lf 10537345169) (lf 1008922874092453972) (lf 10537345169) (lf 10537345169)) (node (lf 15369543875) (lf 8855392013067104190508) (lf 15369543875) (lf 15369543875)) (node (lf 15101321437) (lf 9150666053121420951658) (lf 15101321437) (lf 15101321437)) (node (lf 3178761) (lf 7453250307880231714852) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1335429) (lf 3326231) (lf 8560081975002093977638) (lf 1335429)) (node (lf 15235113123) (lf 1117010364392734806) (lf 15235113123) (lf 15235113123)) (node (lf 12027736550504854511622) (lf 9150638997438796218412) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 8634112179769926238370) (lf 1103503963892465676) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 6346382602072256233604) (lf 3277151) (lf 8560226107782356140102) (lf 6346382602072256233604)) (node (lf 102816082649251) (lf 8412526029114077249560) (lf 102816082649251) (lf 102816082649251)) (node (lf 8117504253868195217548) (lf 7822257256844736544822) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136905372803301) (lf 8781397851398063046664) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 99516339626131) (lf 810731504870522904) (lf 99516339626131) (lf 99516339626131)) (node (lf 3959873587) (lf 8855211860285916020764) (lf 3959873587) (lf 3959873587)) (node (lf 121510330785989) (lf 128655343566906) (lf 121510330785989) (lf 121510330785989)) (node (lf 62129856913457) (lf 8559964871516177481748) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 102814874558611) (lf 1080962875676033076) (lf 102814874558611) (lf 102814874558611)) (node (lf 102816283967642) (lf 8855491083462813499420) (lf 102816283967642) (lf 102816283967642)) (node (lf 9150593986187843240088) (lf 9150593984532266614870) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 16712130775) (lf 7969849206241004863510) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1409392645) (lf 3457325) (lf 8560226090190170095654) (lf 1409392645)) (node (lf 1026919682631049378) (lf 1117018061242564708) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 15637995657) (lf 8412553066105004310580) (lf 15637995657) (lf 15637995657)) (node (lf 9003074085041039229124) (lf 1044926380867649574) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1433735) (lf 3408231) (lf 8560289168072744091736) (lf 1433735)) (node (lf 90673421238057828838834188) (lf 8264979098121896673304) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14966989007) (lf 8265105215404137693238) (lf 14966989007) (lf 14966989007)) (node (lf 1071986469458690218) (lf 8191291192222633558024) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 7822230218758660702340) (lf 1116976279800709144) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 99517816152213) (lf 7527091322972686172188) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441748167) (lf 8412724216084984234060) (lf 119311441748167) (lf 119311441748167)) (node (lf 141303419314353) (lf 8781442893991406600212) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10537361549) (lf 1035927978913873974) (lf 10537361549) (lf 10537361549)) (node (lf 105015911309471) (lf 98967589650476) (lf 105015911309471) (lf 105015911309471)) (node (lf 6241820749) (lf 136353804124246) (lf 6241820749) (lf 6241820749)) (node (lf 1007723) (lf 8560226081394077073430) (lf 1007723) (lf 1007723)))) (node (node (node (lf 188423) (lf 3309887) (lf 8191237171017337569328) (lf 188423)) (node (lf 8486322024707295297670) (lf 15704612970) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663051) (lf 8412670159695316156468) (lf 1663051) (lf 1663051)) (node (lf 131407277777095) (lf 6051198663690790535176) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1187977) (lf 3441009) (lf 1187977) (lf 1187977)) (node (lf 7449485359) (lf 116558433779736) (lf 7449485359) (lf 7449485359)) (node (lf 14027448525) (lf 128655075131446) (lf 14027448525) (lf 14027448525)) (node (lf 15906726117) (lf 7674512144379207122956) (lf 15906726117) (lf 15906726117))) (node (node (lf 118209782145171) (lf 1080949679992307723) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015642742935) (lf 7822338307344378200092) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061472918) (lf 9150666036628746534988) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 811091) (lf 8559982887014198624278) (lf 811091) (lf 811091))) (node (node (lf 1564831) (lf 12483354682) (lf 1564831) (lf 1564831)) (node (lf 14161633475) (lf 7822338316140471222316) (lf 14161633475) (lf 14161633475)) (node (lf 15101321431) (lf 126459138850916) (lf 15101321431) (lf 15101321431)) (node (lf 17249018097) (lf 7969903251635556663322) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1155211) (lf 3457357) (lf 8781541996272953114686) (lf 1155211)) (node (lf 7046733833) (lf 6641602569237720039448) (lf 7046733833) (lf 7046733833)) (node (lf 51132727140427) (lf 123157382692916) (lf 51132727140427) (lf 51132727140427)) (node (lf 62129454243941) (lf 6272631650169745866760) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 14161207443) (lf 3219847) (lf 14161207443) (lf 14161207443)) (node (lf 8781505959783715651750) (lf 9150620972045170425880) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1745107) (lf 8265105217603160948794) (lf 1745107) (lf 1745107)) (node (lf 132507192090831) (lf 7231862344203410636812) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 5972893705) (lf 1116987274648551468) (lf 5972893705) (lf 5972893705)) (node (lf 991285) (lf 9150548916650155622428) (lf 991285) (lf 991285)) (node (lf 14564384981) (lf 8855464092651374805076) (lf 14564384981) (lf 14564384981)) (node (lf 991349) (lf 6494019608349008805910) (lf 991349) (lf 991349))) (node (node (lf 1843357) (lf 1053958868151468043) (lf 1843357) (lf 1843357)) (node (lf 14295867589) (lf 9150548925446248644652) (lf 14295867589) (lf 14295867589)) (node (lf 9445746397716005191888) (lf 134700107522068) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3195149) (lf 7674638258362913259556) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1335431) (lf 3440925) (lf 8191210143922015158310) (lf 1335431)) (node (lf 6778363941) (lf 1026943869403299936) (lf 6778363941) (lf 6778363941)) (node (lf 14430101703) (lf 136350985551916) (lf 14430101703) (lf 14430101703)) (node (lf 59930162274341) (lf 1103490770289606676) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 7527046286980775231620) (lf 3408225) (lf 8560289158177139441734) (lf 7527046286980775231620)) (node (lf 8633913991695816810634) (lf 6863008534118911098904) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8707854109071898083468) (lf 8265060179407863906358) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1117024664621465828) (lf 7453277314084833198088) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 99516339658901) (lf 954846693215076376) (lf 99516339658901) (lf 99516339658901)) (node (lf 12148170915) (lf 6862999529118679597084) (lf 12148170915) (lf 12148170915)) (node (lf 9003002018649834406084) (lf 7896161338824648720460) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129454063665) (lf 6125057704176870785044) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12550660251) (lf 12080021511) (lf 12550660251) (lf 12550660251)) (node (lf 4094124061) (lf 131951865233436) (lf 4094124061) (lf 4094124061)) (node (lf 14967005339) (lf 8855464093750886432854) (lf 14967005339) (lf 14967005339)) (node (lf 16577650871) (lf 7453367393773962166294) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 10000343173) (lf 3424565) (lf 8781623047872106397734) (lf 10000343173)) (node (lf 1026919682631049348) (lf 1053968765970890854) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 14564237449) (lf 9150422829054728552500) (lf 14564237449) (lf 14564237449)) (node (lf 9003074085041038983332) (lf 1103509463866605616) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1695919) (lf 3309929) (lf 1695919) (lf 1695919)) (node (lf 95119232770189) (lf 7822338305145354944536) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714443) (lf 117659958689846) (lf 16040714443) (lf 16040714443)) (node (lf 1941613) (lf 8560289124092278980616) (lf 1941613) (lf 1941613))) (node (node (lf 47832447000599) (lf 810733703893778460) (lf 47832447000599) (lf 47832447000599)) (node (lf 134152566636692) (lf 8633895967397272535068) (lf 134152566636692) (lf 134152566636692)) (node (lf 135804250415303) (lf 9150593979034708475980) (lf 135804250415303) (lf 135804250415303)) (node (lf 8892402629997261095088) (lf 7674755343157132083220) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14832345237) (lf 1080963975187660854) (lf 14832345237) (lf 14832345237)) (node (lf 2105535) (lf 8264961094718503436332) (lf 2105535) (lf 2105535)) (node (lf 1810645) (lf 9150612004428334268512) (lf 1810645) (lf 1810645)) (node (lf 1007677) (lf 8781623039076013375510) (lf 1007677) (lf 1007677)))) (node (node (node (lf 1237127) (lf 3178821) (lf 8781541988576371720240) (lf 1237127)) (node (lf 7046750245) (lf 16643981319) (lf 7046750245) (lf 7046750245)) (node (lf 13893214411) (lf 9150539922645040398388) (lf 13893214411) (lf 13893214411)) (node (lf 131407143526567) (lf 7969660047360073564168) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1712273) (lf 3359091) (lf 1712273) (lf 1712273)) (node (lf 4228243495) (lf 8855401009271242670104) (lf 4228243495) (lf 4228243495)) (node (lf 16174948557) (lf 7822338323837052616762) (lf 16174948557) (lf 16174948557)) (node (lf 16175177933) (lf 8781316788803793485836) (lf 16175177933) (lf 16175177933))) (node (node (lf 7896026202252887867526) (lf 10470121500) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1107989974220161190) (lf 8855355975473992138780) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 66526426882133) (lf 8634040113371674230868) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023669) (lf 6493992586751244533782) (lf 2023669) (lf 2023669))) (node (node (lf 14966579355) (lf 1035940073810214988) (lf 14966579355) (lf 14966579355)) (node (lf 55531042021443) (lf 8855355984270085161004) (lf 55531042021443) (lf 55531042021443)) (node (lf 14967038111) (lf 9150666049822886068324) (lf 14967038111) (lf 14967038111)) (node (lf 2105585) (lf 8781623041275036631066) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1155085) (lf 3244369) (lf 8781587032269226901566) (lf 1155085)) (node (lf 860169) (lf 7822194189957278826520) (lf 860169) (lf 860169)) (node (lf 44535388872717) (lf 9150611980239078457396) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584161895) (lf 8560027915313891016712) (lf 7584161895) (lf 7584161895))) (node (node (lf 1220629) (lf 3441021) (lf 1220629) (lf 1220629)) (node (lf 11216124826914795126800) (lf 128653061865496) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14430134467) (lf 8486511182484352008250) (lf 14430134467) (lf 14430134467)) (node (lf 131407411994831) (lf 8560036924712169029644) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10268893321) (lf 819754097556504628) (lf 10268893321) (lf 10268893321)) (node (lf 1531963) (lf 8634085118581622439964) (lf 1531963) (lf 1531963)) (node (lf 136904298930391) (lf 8855473099850629562452) (lf 136904298930391) (lf 136904298930391)) (node (lf 2040053) (lf 8560054944608236683286) (lf 2040053) (lf 2040053))) (node (node (lf 1008893188419813520) (lf 1080980468130512980) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 14295801989) (lf 8634085127377715462188) (lf 14295801989) (lf 14295801989)) (node (lf 7181492323) (lf 747672312786239496) (lf 7181492323) (lf 7181492323)) (node (lf 3162383) (lf 8560145024297365651492) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 155659) (lf 3326223) (lf 8781415882289246978086) (lf 155659)) (node (lf 11476967587) (lf 1008923973335646294) (lf 11476967587) (lf 11476967587)) (node (lf 125908377182341) (lf 8855464070661142249516) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369789635) (lf 1103463281961631756) (lf 15369789635) (lf 15369789635))) (node (node (lf 81000834017446539126980612) (lf 3424597) (lf 8191291225207982391364) (lf 81000834017446539126980612)) (node (lf 90068884478223274941366282) (lf 8855211858086892765208) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724082885) (lf 126455917625396) (lf 114912724082885) (lf 114912724082885)) (node (lf 8121098345) (lf 7231871349203642138632) (lf 8121098345) (lf 8121098345))) (node (node (lf 46732801155093) (lf 85770966892555) (lf 46732801155093) (lf 46732801155093)) (node (lf 16174686381) (lf 6715389547731715719196) (lf 16174686381) (lf 16174686381)) (node (lf 51132995625029) (lf 8855464078357723643962) (lf 51132995625029) (lf 51132995625029)) (node (lf 1080995317913600174) (lf 8560181039900245147660) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 119307280490633) (lf 1008905281637974068) (lf 119307280490633) (lf 119307280490633)) (node (lf 94905178115550791936065562) (lf 8634103132980131954716) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 16711885013) (lf 128657088397396) (lf 16711885013) (lf 16711885013)) (node (lf 8121147495) (lf 7674638250666331865110) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1335443) (lf 3408169) (lf 7453376409769309945894) (lf 1335443)) (node (lf 125905692565667) (lf 15033491552) (lf 125905692565667) (lf 125905692565667)) (node (lf 14564253893) (lf 8633895980591412068404) (lf 14564253893) (lf 14564253893)) (node (lf 107598678076773038304034852) (lf 747680009770287126) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 1302673) (lf 3375461) (lf 8781695125257353756746) (lf 1302673)) (node (lf 33538393350187) (lf 8412535036313332006936) (lf 33538393350187) (lf 33538393350187)) (node (lf 7449747535) (lf 7896161326730020814902) (lf 7449747535) (lf 7449747535)) (node (lf 109412288176133265261412394) (lf 8560145008904202862600) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 99516339626117) (lf 1026904286984699928) (lf 99516339626117) (lf 99516339626117)) (node (lf 12550824099) (lf 8412526031313100505116) (lf 12550824099) (lf 12550824099)) (node (lf 1761367) (lf 8855392030659290234956) (lf 1761367) (lf 1761367)) (node (lf 132507192107241) (lf 6494019607249497178132) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 33537051025421) (lf 918834388870463542) (lf 33537051025421) (lf 33537051025421)) (node (lf 11732412989545260630046) (lf 7896017206044386557996) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 122060556288154) (lf 9150621006130030886998) (lf 122060556288154) (lf 122060556288154)) (node (lf 13872496543863466164312) (lf 8191246163922941165590) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 13221601413) (lf 3277113) (lf 8560181056392919564330) (lf 13221601413)) (node (lf 127005338427555) (lf 15436177510) (lf 127005338427555) (lf 127005338427555)) (node (lf 15638143113) (lf 8412634130898297126964) (lf 15638143113) (lf 15638143113)) (node (lf 61029808365639) (lf 6124949611188743929864) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 3288473609) (lf 3506539) (lf 3288473609) (lf 3288473609)) (node (lf 1062946280693907620) (lf 112160387203096) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1712209) (lf 8486529194683838267446) (lf 1712209) (lf 1712209)) (node (lf 7584194661) (lf 6124985642184786214924) (lf 7584194661) (lf 7584194661))) (node (node (lf 84023517546408279781031942) (lf 837755301926486044) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4228309015) (lf 8264979100320919928860) (lf 4228309015) (lf 4228309015)) (node (lf 118211661586583) (lf 125358016593996) (lf 118211661586583) (lf 118211661586583)) (node (lf 958563) (lf 8781623037976501747732) (lf 958563) (lf 958563))) (node (node (lf 4228112411) (lf 12214951990) (lf 4228112411) (lf 4228112411)) (node (lf 5033746499) (lf 8264979109117012951084) (lf 5033746499) (lf 5033746499)) (node (lf 15101304989) (lf 9150639026026098540640) (lf 15101304989) (lf 15101304989)) (node (lf 761917) (lf 7305658335394219212826) (lf 761917) (lf 761917)))) (node (node (node (lf 10268778629) (lf 3227975) (lf 8560262124484747264048) (lf 10268778629)) (node (lf 860199) (lf 6715317487938654404632) (lf 860199) (lf 860199)) (node (lf 13893198019) (lf 9150548929844295155764) (lf 13893198019) (lf 13893198019)) (node (lf 9076870068535266394310) (lf 7453160220494521352200) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1812127763) (lf 3252619) (lf 1812127763) (lf 1812127763)) (node (lf 16040468655) (lf 8855446045267516456984) (lf 16040468655) (lf 16040468655)) (node (lf 16175079633) (lf 8265096210403906191418) (lf 16175079633) (lf 16175079633)) (node (lf 8855504637150434525356) (lf 7231799293808627335180) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1677910037) (lf 963864887586111532) (lf 1677910037) (lf 1677910037)) (node (lf 450613) (lf 8412670146501176623132) (lf 450613) (lf 450613)) (node (lf 66526963769429) (lf 8486511196778003169364) (lf 66526963769429) (lf 66526963769429)) (node (lf 2023635) (lf 7010510428015306260502) (lf 2023635) (lf 2023635))) (node (node (lf 1302685) (lf 963886877550231636) (lf 1302685) (lf 1302685)) (node (lf 11953940565910645915652) (lf 8412670155297269645356) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1585320401457348688) (lf 9150666050922397696102) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3350935) (lf 8191102056431446442020) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1106053) (lf 3227927) (lf 7453277330577507614758) (lf 1106053)) (node (lf 12013854883) (lf 1035945571368353878) (lf 12013854883) (lf 12013854883)) (node (lf 12027664488512300269574) (lf 9150620983040286703660) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15504007331) (lf 1103486371706159116) (lf 15504007331) (lf 15504007331))) (node (node (lf 112710479093893) (lf 3359063) (lf 8781560015069509140550) (lf 112710479093893)) (node (lf 102815948431523) (lf 7822230218754297856024) (lf 102815948431523) (lf 102815948431523)) (node (lf 130305886871749) (lf 9150666023434607001652) (lf 130305886871749) (lf 130305886871749)) (node (lf 136905372803303) (lf 7969741112153366380552) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 86321931657363) (lf 123154362793995) (lf 86321931657363) (lf 86321931657363)) (node (lf 1466419) (lf 8412490002516081475612) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632852) (lf 126456320278586) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856946257) (lf 6493929535256949604372) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 85231410240267290920763402) (lf 1053941277911760948) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 104466155454634) (lf 8855473069064303984668) (lf 104466155454634) (lf 104466155454634)) (node (lf 15101272217) (lf 8412724221582542372950) (lf 15101272217) (lf 15101272217)) (node (lf 7986798647) (lf 8781442895090918227990) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 872488965) (lf 3375405) (lf 8781559997477323096102) (lf 872488965)) (node (lf 125905692565637) (lf 1053967666459263076) (lf 125905692565637) (lf 125905692565637)) (node (lf 15638077639) (lf 7822257255745224917044) (lf 15638077639) (lf 15638077639)) (node (lf 130307766132901) (lf 1103486373450989606) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1433739) (lf 3506533) (lf 8560289163674697580624) (lf 1433739)) (node (lf 26941055082509) (lf 100065759117336) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731143) (lf 8855392018564662329398) (lf 7449731143) (lf 7449731143)) (node (lf 131407411765419) (lf 8781541966586139164680) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 6641530511650192507012) (lf 1080947482513244184) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3557187605) (lf 9150395794262824747036) (lf 3557187605) (lf 3557187605)) (node (lf 52232641372183) (lf 8412679180088710447180) (lf 52232641372183) (lf 52232641372183)) (node (lf 141303419363505) (lf 8781415872393642328084) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 85837127663780156267462668) (lf 1008906381149601846) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12819325087) (lf 8633886968994110799916) (lf 12819325087) (lf 12819325087)) (node (lf 6510321749) (lf 128657222615126) (lf 6510321749) (lf 6510321749)) (node (lf 1153058410315284696) (lf 8560199059796312801302) (lf 1153058410315284696) (lf 1153058410315284696)))) (node (node (node (lf 7231862348606289805445) (lf 3473723) (lf 8781650071668893925418) (lf 7231862348606289805445)) (node (lf 1035923583015338118) (lf 1117021359777448042) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1044953874094915720) (lf 112162266251316) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 108203214755541699262988326) (lf 7453115184498247565320) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1187981) (lf 3342703) (lf 1187981) (lf 1187981)) (node (lf 1433647) (lf 8634031073187070640152) (lf 1433647) (lf 1433647)) (node (lf 12396644407632502292496) (lf 8855473083357955145782) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 7315693613) (lf 7231790286609372577804) (lf 7315693613) (lf 7315693613))) (node (node (lf 118208171548823) (lf 1008892087498440732) (lf 118208171548823) (lf 118208171548823)) (node (lf 105015642841255) (lf 8855274910680699322396) (lf 105015642841255) (lf 105015642841255)) (node (lf 8191327264458147414166) (lf 8855491109851092566092) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1007715) (lf 7010456384819777716246) (lf 1007715) (lf 1007715))) (node (node (lf 6375858207) (lf 1053944576715079738) (lf 6375858207) (lf 6375858207)) (node (lf 13624729795) (lf 8855274919476792344620) (lf 13624729795) (lf 13624729795)) (node (lf 1826911) (lf 136354475212896) (lf 1826911) (lf 1826911)) (node (lf 2105565) (lf 8191210137324945391642) (lf 2105565) (lf 2105565)))) (node (node (node (lf 221195) (lf 3162443) (lf 7674728344649111994430) (lf 221195)) (node (lf 7046832165) (lf 8486204919017992585240) (lf 7046832165) (lf 7046832165)) (node (lf 8634004080183119200394) (lf 8634085131775761973300) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9076870068535266164902) (lf 8781325793804024987656) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14161191059) (lf 3473785) (lf 14161191059) (lf 14161191059)) (node (lf 12819226791) (lf 9150611964845915668504) (lf 12819226791) (lf 12819226791)) (node (lf 1728595) (lf 8855392020763685584954) (lf 1728595) (lf 1728595)) (node (lf 62129856897071) (lf 8781325796003048243212) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 5972893719) (lf 1035922481624170540) (lf 5972893719) (lf 5972893719)) (node (lf 991287) (lf 9150539909450900865052) (lf 991287) (lf 991287)) (node (lf 12691900403601495457816) (lf 123159530176596) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 1728691) (lf 8191102048734865047574) (lf 1728691) (lf 1728691))) (node (node (lf 1286297) (lf 1026937272333533268) (lf 1286297) (lf 1286297)) (node (lf 117111747289283) (lf 9150539918246993887276) (lf 117111747289283) (lf 117111747289283)) (node (lf 15101321433) (lf 131957099724906) (lf 15101321433) (lf 15101321433)) (node (lf 3227913) (lf 7674611236765148987428) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1597573) (lf 3195163) (lf 8781442903887011250214) (lf 1597573)) (node (lf 8338730055520019054755) (lf 1117010364661170262) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13893165251) (lf 128654404042796) (lf 13893165251) (lf 13893165251)) (node (lf 1876069) (lf 1103473178103300116) (lf 1876069) (lf 1876069))) (node (node (lf 7526974222789667537028) (lf 3318163) (lf 8781587036667273412678) (lf 7526974222789667537028)) (node (lf 129205167022243) (lf 8855247886883911794712) (lf 129205167022243) (lf 129205167022243)) (node (lf 8707800064226900869260) (lf 8264979114614571089974) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175145189) (lf 6494019600652427411464) (lf 16175145189) (lf 16175145189))) (node (node (lf 117108525670547) (lf 819738704125280280) (lf 117108525670547) (lf 117108525670547)) (node (lf 3691405331) (lf 9150359765465805717532) (lf 3691405331) (lf 3691405331)) (node (lf 121510330785941) (lf 9150666026733141884986) (lf 121510330785941) (lf 121510330785941)) (node (lf 62129856716849) (lf 8781325800401094754324) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10537361555) (lf 1080962874132037643) (lf 10537361555) (lf 10537361555)) (node (lf 855786745484361882) (lf 9150638988642703196188) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14967087307) (lf 123159664394326) (lf 14967087307) (lf 14967087307)) (node (lf 16712130743) (lf 8191210135125922136086) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 4630618117) (lf 3522861) (lf 8781587019075087368230) (lf 4630618117)) (node (lf 1026915284114751620) (lf 15301927012) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15638077637) (lf 8486340042399976734772) (lf 15638077637) (lf 15638077637)) (node (lf 9003074085041039229092) (lf 1103509463195516966) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1695879) (lf 3424615) (lf 8781650096957661364312) (lf 1695879)) (node (lf 90673421238059478307602444) (lf 8412553050711841521688) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 16040730831) (lf 8486466144289054965814) (lf 16040730831) (lf 16040730831)) (node (lf 1071986469458493610) (lf 8191327221019652587528) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 7822230220957683957892) (lf 10201653272) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 134152566751396) (lf 7822239228152575868956) (lf 134152566751396) (lf 134152566751396)) (node (lf 119311441748119) (lf 8486511192379956658252) (lf 119311441748119) (lf 119311441748119)) (node (lf 132506789224625) (lf 7674701299961603538964) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14832345243) (lf 1035927979182309430) (lf 14832345243) (lf 14832345243)) (node (lf 860289795624386718) (lf 6863008545114027376684) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6241820701) (lf 8486529217773582450784) (lf 6241820701) (lf 6241820701)) (node (lf 1007675) (lf 8781587010278994346006) (lf 1007675) (lf 1007675)))) (node (node (node (lf 319495) (lf 3326271) (lf 7969885249331675054128) (lf 319495)) (node (lf 3288653861) (lf 1117024658312331376) (lf 3288653861) (lf 3288653861)) (node (lf 12175202411205714526218) (lf 8486457135990288580660) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 131407277777063) (lf 6124985639985762959368) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 11879456905) (lf 3457393) (lf 11879456905) (lf 11879456905)) (node (lf 3154468903) (lf 8265105198911463276568) (lf 3154468903) (lf 3154468903)) (node (lf 15101206735) (lf 9150666024534118629430) (lf 15101206735) (lf 15101206735)) (node (lf 15906726093) (lf 7969660049559096819724) (lf 15906726093) (lf 15906726093))) (node (node (lf 118209782210711) (lf 1116978478555529244) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802505322647) (lf 8265060165114212745244) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076798001593970114710) (lf 136353133035596) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 811059) (lf 8781343815899115896854) (lf 811059) (lf 811059))) (node (node (lf 1826975) (lf 12483387450) (lf 1826975) (lf 1826975)) (node (lf 15235375299) (lf 8265060173910305767468) (lf 15235375299) (lf 15235375299)) (node (lf 15101321423) (lf 8855491123045232099428) (lf 15101321423) (lf 15101321423)) (node (lf 17249018081) (lf 7969930273233320935450) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1269899) (lf 3490125) (lf 8560199081786545356862) (lf 1269899)) (node (lf 401417) (lf 6715389545532692463640) (lf 401417) (lf 401417)) (node (lf 44535388921869) (lf 8486529193584326639668) (lf 44535388921869) (lf 44535388921869)) (node (lf 66527500755045) (lf 6493992579054663139336) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 12013756563) (lf 3375485) (lf 12013756563) (lf 12013756563)) (node (lf 1450033) (lf 126454038577176) (lf 1450033) (lf 1450033)) (node (lf 14295916739) (lf 9150548933142830039098) (lf 14295916739) (lf 14295916739)) (node (lf 132507192090799) (lf 7453223273088327909388) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10268893333) (lf 1116987274916986924) (lf 10268893333) (lf 10268893333)) (node (lf 8120606745) (lf 117658213859356) (lf 8120606745) (lf 8120606745)) (node (lf 136903762043093) (lf 9150611997831264501844) (lf 136903762043093) (lf 136903762043093)) (node (lf 958565) (lf 7674611229068567592982) (lf 958565) (lf 958565))) (node (node (lf 1253521) (lf 1053958870366240852) (lf 1253521) (lf 1253521)) (node (lf 15369609413) (lf 117659287601196) (lf 15369609413) (lf 15369609413)) (node (lf 1859683) (lf 1103458883646619656) (lf 1859683) (lf 1859683)) (node (lf 3244301) (lf 7969786163542802956324) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1597575) (lf 3490077) (lf 8560145025396877279270) (lf 1597575)) (node (lf 6778429477) (lf 1035951068658057312) (lf 6778429477) (lf 6778429477)) (node (lf 15503843527) (lf 7822239241346715402292) (lf 15503843527) (lf 15503843527)) (node (lf 107598678076773038304280644) (lf 1103496267847827476) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 253969) (lf 3440993) (lf 8781650087062056714310) (lf 253969)) (node (lf 8633913990596238000266) (lf 7527091320773662916632) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1695823) (lf 8412634131997808754742) (lf 1695823) (lf 1695823)) (node (lf 1925227) (lf 7969786148149640167432) (lf 1925227) (lf 1925227))) (node (node (lf 117108525703317) (lf 963853892201398296) (lf 117108525703317) (lf 117108525703317)) (node (lf 12148170899) (lf 7527082315773431414812) (lf 12148170899) (lf 12148170899)) (node (lf 9003002018649834406036) (lf 8265096220299510841420) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13577312605488510992464) (lf 6272631656766815633428) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12550627475) (lf 12080701492) (lf 12550627475) (lf 12550627475)) (node (lf 4094074925) (lf 136349911810076) (lf 4094074925) (lf 4094074925)) (node (lf 14966939803) (lf 9150611998930776129622) (lf 14966939803) (lf 14966939803)) (node (lf 1117028512710705334) (lf 7674728322658879438870) (lf 1117028512710705334) (lf 1117028512710705334)))) (node (node (node (lf 11074084997) (lf 3473717) (lf 8560289140584953397286) (lf 11074084997)) (node (lf 1368103) (lf 1080990363466727526) (lf 1368103) (lf 1368103)) (node (lf 15637979273) (lf 102266661453876) (lf 15637979273) (lf 15637979273)) (node (lf 1892455) (lf 1044953869060997208) (lf 1892455) (lf 1892455))) (node (node (lf 7600842271574581133446) (lf 3359083) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 130303739125925) (lf 8412634115505134338072) (lf 130303739125925) (lf 130303739125925)) (node (lf 14966972615) (lf 8412724203990356328502) (lf 14966972615) (lf 14966972615)) (node (lf 7584194667) (lf 8781695088973470040072) (lf 7584194667) (lf 7584194667))) (node (node (lf 84022336846697872777953286) (lf 810733698323546123) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1499191) (lf 8855256896282189807644) (lf 1499191) (lf 1499191)) (node (lf 119311441649815) (lf 123158993305676) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445818464107209818288) (lf 8191291198819703324692) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14832345229) (lf 1080963975456096310) (lf 14832345229) (lf 14832345229)) (node (lf 2105521) (lf 8412535047308448284716) (lf 2105521) (lf 2105521)) (node (lf 1810637) (lf 125359358771296) (lf 1810637) (lf 1810637)) (node (lf 958557) (lf 8560289131788860375062) (lf 958557) (lf 958557)))) (node (node (node (lf 1368199) (lf 3195205) (lf 8560199074089963962416) (lf 1368199)) (node (lf 401447) (lf 16644104312) (lf 401447) (lf 401447)) (node (lf 129206509478091) (lf 116560312827956) (lf 129206509478091) (lf 129206509478091)) (node (lf 127008828350631) (lf 6051207670890045292552) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 14027202705) (lf 3391859) (lf 14027202705) (lf 14027202705)) (node (lf 7449600047) (lf 9150548914451132366872) (lf 7449600047) (lf 7449600047)) (node (lf 14027432081) (lf 8265060181606887161914) (lf 14027432081) (lf 14027432081)) (node (lf 16175177901) (lf 6051207673089068548108) (lf 16175177901) (lf 16175177901))) (node (node (lf 7896026205551489900678) (lf 810742499986800684) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1107989974220161174) (lf 9150503880653881835548) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 48934106603545) (lf 8855401042256591503444) (lf 48934106603545) (lf 48934106603545)) (node (lf 2007267) (lf 7010501420816051503126) (lf 2007267) (lf 2007267))) (node (node (lf 12819095703) (lf 1053954472319729740) (lf 12819095703) (lf 12819095703)) (node (lf 55531042086981) (lf 9150503889449974857772) (lf 55531042086981) (lf 55531042086981)) (node (lf 1008928926440472734) (lf 131956697071716) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 2105569) (lf 6494001601647080685604) (lf 2105569) (lf 2105569)))) (node (node (node (lf 42334217707533) (lf 3293521) (lf 8560262132181328658494) (lf 42334217707533)) (node (lf 10920940892388130586632) (lf 7895981166252251250712) (lf 10920940892388130586632) (lf 10920940892388130586632)) (node (lf 51132458639373) (lf 125356405981236) (lf 51132458639373) (lf 51132458639373)) (node (lf 8121032807) (lf 8781388844198808289288) (lf 8121032807) (lf 8121032807))) (node (node (lf 46731190509587) (lf 3473789) (lf 46731190509587) (lf 46731190509587)) (node (lf 11879702701) (lf 9150666008041444212760) (lf 11879702701) (lf 11879702701)) (node (lf 14430134419) (lf 8634085135074296856634) (lf 14430134419) (lf 14430134419)) (node (lf 131407411994799) (lf 8781397853597086302220) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14563877015) (lf 837768490630152203) (lf 14563877015) (lf 14563877015)) (node (lf 34638576050203) (lf 8855446047466539712540) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711885015) (lf 9150621005030519259220) (lf 16711885015) (lf 16711885015)) (node (lf 2007269) (lf 8781415873493153955862) (lf 2007269) (lf 2007269))) (node (node (lf 1335331) (lf 1117009264881107028) (lf 1335331) (lf 1335331)) (node (lf 15369543813) (lf 8855446056262632734764) (lf 15369543813) (lf 15369543813)) (node (lf 6913024067) (lf 1103473177297993736) (lf 6913024067) (lf 6913024067)) (node (lf 3211535) (lf 8191237164420267802660) (lf 3211535) (lf 3211535)))))) (node (node (node (node (node (lf 548875) (lf 3227925) (lf 7010555472807673069606) (lf 548875)) (node (lf 12013838499) (lf 1008923973604081750) (lf 12013838499) (lf 12013838499)) (node (lf 8412670172895966150788) (lf 9150611975841031946284) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369789603) (lf 1103464381473275916) (lf 15369789603) (lf 15369789603))) (node (node (lf 112709673787525) (lf 3473749) (lf 8781587035567761784900) (lf 112709673787525)) (node (lf 96218878664867) (lf 9150359763266782461976) (lf 96218878664867) (lf 96218878664867)) (node (lf 121510062301387) (lf 8855491096656953032756) (lf 121510062301387) (lf 121510062301387)) (node (lf 13282196226605860044900) (lf 7305658325498614562824) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 46732801187861) (lf 98965106622475) (lf 46732801187861) (lf 46732801187861)) (node (lf 132503030833297) (lf 7527046286976412385308) (lf 132503030833297) (lf 132503030833297)) (node (lf 46734814781461) (lf 9150611983537613340730) (lf 46734814781461) (lf 46734814781461)) (node (lf 1080995317645164718) (lf 8781623033578455236620) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 14563877001) (lf 1026919680147488820) (lf 14563877001) (lf 14563877001)) (node (lf 105015911276699) (lf 8855464061865049227292) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564368537) (lf 9150666041026793046100) (lf 14564368537) (lf 14564368537)) (node (lf 8121147479) (lf 7969786155846221561878) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1597587) (lf 3457321) (lf 7969885243834116915238) (lf 1597587)) (node (lf 125906229436579) (lf 15033524320) (lf 125906229436579) (lf 125906229436579)) (node (lf 15637995717) (lf 8855256909476329340980) (lf 15637995717) (lf 15637995717)) (node (lf 128108474425541) (lf 1103486372377247766) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 1433745) (lf 3391845) (lf 8191327260602071187536) (lf 1433745)) (node (lf 26941055131661) (lf 8633895965198249279512) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302214727) (lf 8265096208204882935862) (lf 5302214727) (lf 5302214727)) (node (lf 109412288167125515646877738) (lf 7453367386077380771848) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 117108525670533) (lf 1026904287253135384) (lf 117108525670533) (lf 117108525670533)) (node (lf 12550824083) (lf 8486313007608072929308) (lf 12550824083) (lf 12550824083)) (node (lf 52232775721031) (lf 9150539935839179931724) (lf 52232775721031) (lf 52232775721031)) (node (lf 132507192107217) (lf 7674611227969055965204) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 33537050976269) (lf 954863185621057590) (lf 33537050976269) (lf 33537050976269)) (node (lf 1432179319744348190) (lf 8264952087519248678956) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 120960373571738) (lf 126458199326806) (lf 120960373571738) (lf 120960373571738)) (node (lf 136905775456473) (lf 8560181045397803286550) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 11074183301) (lf 3359035) (lf 8560199070791429079082) (lf 11074183301)) (node (lf 127005875298467) (lf 1080992562489983082) (lf 127005875298467) (lf 127005875298467)) (node (lf 1044953874766020804) (lf 8633995059783214399540) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 61029808136231) (lf 6272523563778688778248) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 5435957257) (lf 3539307) (lf 5435957257) (lf 5435957257)) (node (lf 1062946280693907596) (lf 7896161310237346398232) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 62128917192783) (lf 8634103147273783115830) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584194637) (lf 6272559594774731063308) (lf 7584194637) (lf 7584194637))) (node (node (lf 100615582834835) (lf 918820095219302428) (lf 100615582834835) (lf 100615582834835)) (node (lf 3691307031) (lf 8412553052910864777244) (lf 3691307031) (lf 3691307031)) (node (lf 135804653068487) (lf 8634112166567665778764) (lf 135804653068487) (lf 135804653068487)) (node (lf 1007735) (lf 8781650059574266019860) (lf 1007735) (lf 1007735))) (node (node (lf 6375596059) (lf 954865384912748602) (lf 6375596059) (lf 6375596059)) (node (lf 13624713411) (lf 8412553061706957799468) (lf 13624713411) (lf 13624713411)) (node (lf 14832804045) (lf 128657893703776) (lf 14832804045) (lf 14832804045)) (node (lf 14020074998952721350716) (lf 8191102050933888303130) (lf 14020074998952721350716) (lf 14020074998952721350716)))) (node (node (node (lf 10268844169) (lf 3260743) (lf 8781623053369664536624) (lf 10268844169)) (node (lf 7046750217) (lf 6862891440528599253016) (lf 7046750217) (lf 7046750217)) (node (lf 129206509461699) (lf 117659824472116) (lf 129206509461699) (lf 129206509461699)) (node (lf 9076870068535266394278) (lf 7674521149379438624776) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10134659219) (lf 3408249) (lf 10134659219) (lf 10134659219)) (node (lf 11745452199) (lf 9150593950447406153752) (lf 11745452199) (lf 11745452199)) (node (lf 15101206673) (lf 8412670162993851039802) (lf 15101206673) (lf 15101206673)) (node (lf 1957999) (lf 7453160222693544607756) (lf 1957999) (lf 1957999))) (node (node (lf 48929945346069) (lf 1008900883859898412) (lf 48929945346069) (lf 48929945346069)) (node (lf 3691421721) (lf 8486457122796149047324) (lf 3691421721) (lf 3691421721)) (node (lf 53332287332377) (lf 8634085149367948017748) (lf 53332287332377) (lf 53332287332377)) (node (lf 2023603) (lf 7231871356900223533078) (lf 2023603) (lf 2023603))) (node (node (lf 1302681) (lf 963886877818667092) (lf 1302681) (lf 1302681)) (node (lf 13758931139) (lf 8486457131592242069548) (lf 13758931139) (lf 13758931139)) (node (lf 1585320401457315920) (lf 131956831289446) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3482023) (lf 8560036937906308562980) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138821) (lf 3277079) (lf 7969786164642314584102) (lf 1138821)) (node (lf 15235080355) (lf 1053959969877868630) (lf 15235080355) (lf 15235080355)) (node (lf 12027736546106338197510) (lf 126455380754476) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15772442819) (lf 1103490769752735756) (lf 15772442819) (lf 15772442819))) (node (node (lf 112711552835717) (lf 3277145) (lf 7969930297422576746566) (lf 112711552835717)) (node (lf 129204227498147) (lf 7896017195049270280216) (lf 129204227498147) (lf 129204227498147)) (node (lf 112713566560397) (lf 131953475846196) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175145191) (lf 8191102041038283653128) (lf 16175145191) (lf 16175145191))) (node (node (lf 99516071190675) (lf 128651921014795) (lf 99516071190675) (lf 99516071190675)) (node (lf 3691421747) (lf 8486276978811053899804) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726246480931749908) (lf 8855491099955487916090) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 62129856946225) (lf 7674521155976508391444) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 102815008792731) (lf 1053941275965161483) (lf 102815008792731) (lf 102815008792731)) (node (lf 104466155454618) (lf 9150620974244193681436) (lf 104466155454618) (lf 104466155454618)) (node (lf 136904298930329) (lf 8634085150467459645526) (lf 136904298930329) (lf 136904298930329)) (node (lf 7986667575) (lf 7305766419586253045782) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1409359877) (lf 3391789) (lf 7969930279830390702118) (lf 1409359877)) (node (lf 125906229436549) (lf 1080989263955099748) (lf 125906229436549) (lf 125906229436549)) (node (lf 14027382921) (lf 7896044232040197341236) (lf 14027382921) (lf 14027382921)) (node (lf 128108474179749) (lf 972868787232243750) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1695883) (lf 3539301) (lf 8781650092559614853200) (lf 1695883)) (node (lf 33538124849165) (lf 7527109335172172431384) (lf 33538124849165) (lf 33538124849165)) (node (lf 14027448523) (lf 9150539923744552026166) (lf 14027448523) (lf 14027448523)) (node (lf 129207851638955) (lf 7674755336560062316552) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 7822122132367603810436) (lf 1080947482781679640) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3557072917) (lf 98966515908636) (lf 3557072917) (lf 3557072917)) (node (lf 103367511432038939215151174) (lf 9150548943038434689100) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507057856721) (lf 7674638249566820237332) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10478164998020038557708) (lf 1026920779659116598) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 12819292335) (lf 8855247897879028072492) (lf 12819292335) (lf 12819292335)) (node (lf 6510321741) (lf 9150666042126304673878) (lf 6510321741) (lf 6510321741)) (node (lf 1121531563521933528) (lf 7969930271034297679894) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1105927) (lf 3522875) (lf 8191210149419573297200) (lf 1105927)) (node (lf 1035927981061849222) (lf 15704580202) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1044953874766020744) (lf 7896161325630509187124) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 108203214782563847118569510) (lf 7674476113383164837896) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 11879456909) (lf 3375473) (lf 11879456909) (lf 11879456909)) (node (lf 3288719403) (lf 8855392002071987912728) (lf 3288719403) (lf 3288719403)) (node (lf 12396716465226540220432) (lf 126456051843126) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 7315497005) (lf 7305577262904345001996) (lf 7315497005) (lf 7315497005))) (node (node (lf 118209782161559) (lf 1008892087766876188) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015642841239) (lf 9150422815860589019164) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076798002144061571222) (lf 9150639015030982262860) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1007699) (lf 7674539171474529533974) (lf 1007699) (lf 1007699))) (node (node (lf 1302683) (lf 1080966172666970123) (lf 1302683) (lf 1302683)) (node (lf 14161600707) (lf 9150422824656682041388) (lf 14161600707) (lf 14161600707)) (node (lf 12913153249393488019486) (lf 8855473108646722584676) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 1941725) (lf 7969885237237047148570) (lf 1941725) (lf 1941725)))) (node (node (node (lf 352267) (lf 3195211) (lf 7674737351848366751806) (lf 352267)) (node (lf 303113) (lf 8633778871607937433624) (lf 303113) (lf 303113)) (node (lf 1679437) (lf 8855446060660679245876) (lf 1679437) (lf 1679437)) (node (lf 9076870067985174806694) (lf 6125012661583527231496) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10403111059) (lf 3506553) (lf 10403111059) (lf 10403111059)) (node (lf 16040452263) (lf 125354526933016) (lf 16040452263) (lf 16040452263)) (node (lf 5839167571) (lf 9150539925943575281722) (lf 5839167571) (lf 5839167571)) (node (lf 13503516619794991923246) (lf 7969687071156861091852) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1677893641) (lf 1053936880133685292) (lf 1677893641) (lf 1677893641)) (node (lf 8120623129) (lf 116558702215196) (lf 8120623129) (lf 8120623129)) (node (lf 12691900407449987498008) (lf 8486529211176512684116) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 1108019663920054450) (lf 8560036930209727168534) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 15100780697) (lf 1035944471588290644) (lf 15100780697) (lf 15100780697)) (node (lf 125907840311491) (lf 116559775957036) (lf 125907840311491) (lf 125907840311491)) (node (lf 15101305049) (lf 136355146301546) (lf 15101305049) (lf 15101305049)) (node (lf 3260681) (lf 8560054952304818077732) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1138823) (lf 3375389) (lf 7305766428382346068006) (lf 1138823)) (node (lf 1351717) (lf 14362402902) (lf 1351717) (lf 1351717)) (node (lf 14430036163) (lf 9150666019036560490540) (lf 14430036163) (lf 14430036163)) (node (lf 59930430971941) (lf 1103486372243030036) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 7527046280383705464964) (lf 3342687) (lf 8560262136579375169606) (lf 7527046280383705464964)) (node (lf 6862972516324592599178) (lf 9150395792063801491480) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707854109071898132620) (lf 102266795671606) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16712016101) (lf 8560054936911655288840) (lf 16712016101) (lf 16712016101))) (node (node (lf 117110136283283) (lf 918817896196046872) (lf 117110136283283) (lf 117110136283283)) (node (lf 12282405043) (lf 94568469331996) (lf 12282405043) (lf 12282405043)) (node (lf 121510599237781) (lf 131953878499386) (lf 121510599237781) (lf 121510599237781)) (node (lf 62129722695761) (lf 8191048004439824875540) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12550643867) (lf 1116991672695062580) (lf 12550643867) (lf 12550643867)) (node (lf 4094124085) (lf 128653330300956) (lf 4094124085) (lf 4094124085)) (node (lf 14832787611) (lf 8486529212276024311894) (lf 14832787611) (lf 14832787611)) (node (lf 16577781975) (lf 8560145016600784257046) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 4630683653) (lf 3309873) (lf 8191327237512327004198) (lf 4630683653)) (node (lf 1026919682161262724) (lf 15301640203) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14027366537) (lf 8633913994989921583156) (lf 14027366537) (lf 14027366537)) (node (lf 9003056068993060733092) (lf 1044926381270302758) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1433759) (lf 3457383) (lf 8781695132953935151192) (lf 1433759)) (node (lf 97318390292645) (lf 9150422813661565763608) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198023) (lf 8855401025763917086774) (lf 13893198023) (lf 13893198023)) (node (lf 1062978719843958954) (lf 8560262102494514708488) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 7822230220957885309060) (lf 10201686040) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 134152566751380) (lf 8264961085922410414108) (lf 134152566751380) (lf 134152566751380)) (node (lf 135804653084887) (lf 8634085144969901506636) (lf 135804653084887) (lf 135804653084887)) (node (lf 9445818464107210014928) (lf 8560145015501272629268) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 86322065875085) (lf 1053942377423388726) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564849) (lf 7527091331768779194412) (lf 1564849) (lf 1564849)) (node (lf 6241755165) (lf 8634103170363527299168) (lf 6241755165) (lf 6241755165)) (node (lf 1007725) (lf 8191327228716233981974) (lf 1007725) (lf 1007725)))) (node (node (node (lf 581639) (lf 3350935) (lf 8191246178216592326704) (lf 581639)) (node (lf 319525) (lf 16107233392) (lf 319525) (lf 319525)) (node (lf 99740291179273090748661770) (lf 8634031088580233429044) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 128108608413863) (lf 6493920521460625080328) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 14026940553) (lf 3482023) (lf 14026940553) (lf 14026940553)) (node (lf 4228243499) (lf 8412679151501408124952) (lf 4228243499) (lf 4228243499)) (node (lf 16174948559) (lf 131953610063926) (lf 16174948559) (lf 16174948559)) (node (lf 15906726061) (lf 8191020978444014092300) (lf 15906726061) (lf 15906726061))) (node (node (lf 6715326495144419672198) (lf 1116978478823964700) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135801968320663) (lf 8412634117704157593628) (lf 135801968320663) (lf 135801968320663)) (node (lf 1777753) (lf 8265105231896812109908) (lf 1777753) (lf 1777753)) (node (lf 679987) (lf 6125057705276382412822) (lf 679987) (lf 679987))) (node (node (lf 10671579287) (lf 954875280517398604) (lf 10671579287) (lf 10671579287)) (node (lf 8338874188302428700867) (lf 8412634126500250615852) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025162959) (lf 9150639028225121796196) (lf 123710025162959) (lf 123710025162959)) (node (lf 2105593) (lf 8191327230915257237530) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1400971) (lf 3178833) (lf 8191291221909447508030) (lf 1400971)) (node (lf 860209) (lf 6862963498122637312024) (lf 860209) (lf 860209)) (node (lf 42336231399437) (lf 8634103146174271488052) (lf 42336231399437) (lf 42336231399437)) (node (lf 7047274597) (lf 7969732104954111623176) (lf 7047274597) (lf 7047274597))) (node (node (lf 14161240211) (lf 3391869) (lf 14161240211) (lf 14161240211)) (node (lf 7583703085) (lf 8855491081263790243864) (lf 7583703085) (lf 7583703085)) (node (lf 14295916691) (lf 117660227125306) (lf 14295916691) (lf 14295916691)) (node (lf 132507192058063) (lf 7674584201973245181964) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 84122774184073) (lf 11543830572) (lf 84122774184073) (lf 84122774184073)) (node (lf 991257) (lf 8412724189696705167388) (lf 991257) (lf 991257)) (node (lf 119311441764505) (lf 125358553464916) (lf 119311441764505) (lf 119311441764505)) (node (lf 958549) (lf 7969759134248457289750) (lf 958549) (lf 958549))) (node (node (lf 1843353) (lf 1080980467862077524) (lf 1843353) (lf 1843353)) (node (lf 13758931077) (lf 8412724198492798189612) (lf 13758931077) (lf 13758931077)) (node (lf 6913040483) (lf 1103463281693196296) (lf 6913040483) (lf 6913040483)) (node (lf 3293453) (lf 8560081973902582349860) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1204363) (lf 3522845) (lf 8781505954281794551846) (lf 1204363)) (node (lf 6778298373) (lf 1053965467167572064) (lf 6778298373) (lf 6778298373)) (node (lf 15503909063) (lf 7896026217641687826484) (lf 15503909063) (lf 15503909063)) (node (lf 107598678076773038304280612) (lf 1103503964429336596) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 81605370723245044590002182) (lf 3490145) (lf 8781695123058330501190) (lf 81605370723245044590002182)) (node (lf 8633913991695749628042) (lf 7822239225953552613400) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5436465227) (lf 8855355989767643299894) (lf 5436465227) (lf 5436465227)) (node (lf 61030076604459) (lf 8560081958509419560968) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 99516071190661) (lf 963853892469833752) (lf 99516071190661) (lf 99516071190661)) (node (lf 12550856883) (lf 7822230220953321111580) (lf 12550856883) (lf 12550856883)) (node (lf 9002984002601856041108) (lf 8412670172889455689804) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13577312605488510992432) (lf 6493992585651732906004) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 6862900449933387776138) (lf 12080021515) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4094074909) (lf 6862999537914772619308) (lf 4094074909) (lf 4094074909)) (node (lf 14161633435) (lf 125358687682646) (lf 14161633435) (lf 14161633435)) (node (lf 2039929) (lf 8781532967083465801750) (lf 2039929) (lf 2039929)))) (node (node (node (lf 13221568645) (lf 3506485) (lf 8781650069469870669862) (lf 13221568645)) (node (lf 6912663591) (lf 1117019160754192486) (lf 6912663591) (lf 6912663591)) (node (lf 15638143185) (lf 7822338320538517733428) (lf 15638143185) (lf 15638143185)) (node (lf 61029942616135) (lf 1071975466422616152) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1140957193) (lf 3391851) (lf 1140957193) (lf 1140957193)) (node (lf 97318390243469) (lf 8486421091800106762264) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714439) (lf 8634085132875273601078) (lf 16040714439) (lf 16040714439)) (node (lf 7315742821) (lf 5534689831825006821388) (lf 7315742821) (lf 7315742821))) (node (node (lf 84023517438318590189256710) (lf 819740903148535836) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4228309043) (lf 9150404801462079504412) (lf 4228309043) (lf 4228309043)) (node (lf 135804250415255) (lf 8634103159368411021388) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445818464106941382832) (lf 8560226080294565445652) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 990878240020267148) (lf 1116992772206690358) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 17181425840) (lf 8855256905078282829868) (lf 17181425840) (lf 17181425840)) (node (lf 1810589) (lf 9150621011627589025888) (lf 1810589) (lf 1810589)) (node (lf 958525) (lf 8781650060673777647638) (lf 958525) (lf 958525)))) (node (node (node (lf 1630343) (lf 3227973) (lf 7969930285327948841008) (lf 1630343)) (node (lf 3288653833) (lf 16643981323) (lf 3288653833) (lf 3288653833)) (node (lf 13758980291) (lf 8265105214304626065460) (lf 13758980291) (lf 13758980291)) (node (lf 135805726941383) (lf 6124994647185017716744) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1204243) (lf 3424627) (lf 1204243) (lf 1204243)) (node (lf 11879702699) (lf 117657945423896) (lf 11879702699) (lf 11879702699)) (node (lf 132506252353741) (lf 9150503897146556252218) (lf 132506252353741) (lf 132506252353741)) (node (lf 15906676941) (lf 6124994649384040972300) (lf 15906676941) (lf 15906676941))) (node (node (lf 7896026205551422750854) (lf 819749699509993516) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1107986125593821334) (lf 112160655638556) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 66526963769431) (lf 9150548947436481200212) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007251) (lf 8560027923010472411158) (lf 2007251) (lf 2007251))) (node (node (lf 14966579351) (lf 1117004867103031372) (lf 14966579351) (lf 14966579351)) (node (lf 55531042021381) (lf 112161729380396) (lf 55531042021381) (lf 55531042021381)) (node (lf 1843297) (lf 136354743648356) (lf 1843297) (lf 1843297)) (node (lf 3162371) (lf 7010510435711887654948) (lf 3162371) (lf 3162371)))) (node (node (node (lf 42334217805837) (lf 3342673) (lf 8781623061066245931070) (lf 42334217805837)) (node (lf 1400875) (lf 8264916047727113371672) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947140) (lf 8634112153373526245428) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 66528037642341) (lf 6272640657369000624136) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 46732801122323) (lf 3506557) (lf 46732801122323) (lf 46732801122323)) (node (lf 132503030849709) (lf 131951596797976) (lf 132503030849709) (lf 132503030849709)) (node (lf 1728707) (lf 8855446063959214129210) (lf 1728707) (lf 1728707)) (node (lf 1080995317913796814) (lf 7969759128750899150860) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 119307280507017) (lf 954862086109429812) (lf 119307280507017) (lf 119307280507017)) (node (lf 94905178124558541550665770) (lf 9150593952646429409308) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14564384921) (lf 126458065109076) (lf 14564384921) (lf 14564384921)) (node (lf 2007253) (lf 7010555464011580047382) (lf 2007253) (lf 2007253))) (node (node (lf 2885984291) (lf 1117009265149542484) (lf 2885984291) (lf 2885984291)) (node (lf 125908377247941) (lf 9150593961442522431532) (lf 125908377247941) (lf 125908377247941)) (node (lf 6913024035) (lf 747672313188892680) (lf 6913024035) (lf 6913024035)) (node (lf 3244303) (lf 8781695104366632828964) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 548883) (lf 3162391) (lf 7231916401692590342182) (lf 548883)) (node (lf 15235063971) (lf 1026938371845161046) (lf 15235063971) (lf 15235063971)) (node (lf 1630279) (lf 125355869110316) (lf 1630279) (lf 1630279)) (node (lf 15772475619) (lf 738667312957390860) (lf 15772475619) (lf 15772475619))) (node (node (lf 112710479126669) (lf 3490133) (lf 8781695121958818873412) (lf 112710479126669)) (node (lf 102816082665643) (lf 94568200896536) (lf 102816082665643) (lf 102816082665643)) (node (lf 130306155323595) (lf 9150639001836842729524) (lf 130306155323595) (lf 130306155323595)) (node (lf 132506789404901) (lf 7453232278088559411208) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 46732801122309) (lf 116557292929035) (lf 46732801122309) (lf 46732801122309)) (node (lf 16174686353) (lf 7822194192156302082076) (lf 16174686353) (lf 16174686353)) (node (lf 48933972254741) (lf 125356808634426) (lf 48933972254741) (lf 48933972254741)) (node (lf 1076488969238724782) (lf 8781695091172493295628) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 972861642219094152) (lf 1026919680415924276) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105015911211163) (lf 9150611967044938924060) (lf 105015911211163) (lf 105015911211163)) (node (lf 136903762026649) (lf 131955623329876) (lf 136903762026649) (lf 136903762026649)) (node (lf 8121147447) (lf 8191147084731138834454) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1597603) (lf 3195179) (lf 8191246172719034187814) (lf 1597603)) (node (lf 99517413499013) (lf 1035953267681312868) (lf 99517413499013) (lf 99517413499013)) (node (lf 13356277897) (lf 9150404814656219037748) (lf 13356277897) (lf 13356277897)) (node (lf 128108474425509) (lf 972867687720615972) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1695889) (lf 3424613) (lf 8560262142076933308496) (lf 1695889)) (node (lf 24741897609229) (lf 8855256894083166552088) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731147) (lf 8412670160794827784246) (lf 7449731147) (lf 7449731147)) (node (lf 131407546245347) (lf 7674728314962298044424) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 117110136348821) (lf 1035911486239457304) (lf 117110136348821) (lf 117110136348821)) (node (lf 6863008549520194945170) (lf 8633886960198017777692) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 52232775720983) (lf 116561923440716) (lf 52232775720983) (lf 52232775720983)) (node (lf 132507192074449) (lf 7969759133148945661972) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10478164998020038606868) (lf 954863185889493046) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12819325111) (lf 8412526040109193527340) (lf 12819325111) (lf 12819325111)) (node (lf 122059885199514) (lf 8855491115348650704982) (lf 122059885199514) (lf 122059885199514)) (node (lf 9445854497302812360920) (lf 8781541974282720559126) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 13221666949) (lf 3391803) (lf 8560262121186212380714) (lf 13221666949)) (node (lf 127005875364007) (lf 1080992562758418538) (lf 127005875364007) (lf 127005875364007)) (node (lf 972891882010476680) (lf 8855355988668131672116) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 108203214782563847118798918) (lf 6493884492663606050824) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 5436219409) (lf 3285391) (lf 5436219409) (lf 5436219409)) (node (lf 1062944631225090188) (lf 8265096191712208519192) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62128917192781) (lf 8855464076158700388406) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584194605) (lf 6493920523659648335884) (lf 7584194605) (lf 7584194605))) (node (node (lf 118207768879251) (lf 954848891969896476) (lf 118207768879251) (lf 118207768879251)) (node (lf 34638307581975) (lf 8486340029205837201436) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804116066455) (lf 9150621000632472748108) (lf 135804116066455) (lf 135804116066455)) (node (lf 974947) (lf 6125012669280108625942) (lf 974947) (lf 974947))) (node (node (lf 4228112407) (lf 963872584167505978) (lf 4228112407) (lf 4228112407)) (node (lf 14161584323) (lf 8486340038001930223660) (lf 14161584323) (lf 14161584323)) (node (lf 14832803997) (lf 9150666047623862812768) (lf 14832803997) (lf 14832803997)) (node (lf 2105589) (lf 8560036932408750424090) (lf 2105589) (lf 2105589)))) (node (node (node (lf 684626317392527492) (lf 3293511) (lf 8781650074967428808752) (lf 684626317392527492)) (node (lf 401445) (lf 8264843990133075312664) (lf 401445) (lf 401445)) (node (lf 15772278987) (lf 8412724202890844700724) (lf 15772278987) (lf 15772278987)) (node (lf 8781695141208057757862) (lf 7969669054559328321544) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 10403094675) (lf 3424633) (lf 10403094675) (lf 10403094675)) (node (lf 12819226795) (lf 123155503644696) (lf 12819226795) (lf 12819226795)) (node (lf 16174948497) (lf 8486457139288823463994) (lf 16174948497) (lf 16174948497)) (node (lf 62129856929895) (lf 7674521151578461880332) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1677910025) (lf 1026915282100977708) (lf 1677910025) (lf 1677910025)) (node (lf 8120623157) (lf 8634031075386093895708) (lf 8120623157) (lf 8120623157)) (node (lf 66526426865689) (lf 8855446078252865290324) (lf 66526426865689) (lf 66526426865689)) (node (lf 1859795) (lf 7305658333195195957270) (lf 1859795) (lf 1859795))) (node (node (lf 1843359) (lf 1008922873824018516) (lf 1843359) (lf 1843359)) (node (lf 14295802051) (lf 8634031084182186917932) (lf 14295802051) (lf 14295802051)) (node (lf 1585320401323098192) (lf 136354877866086) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3514795) (lf 8781397866791225835556) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3293463) (lf 8191147093527231856678) (lf 1204357)) (node (lf 12013887651) (lf 1080981567642140758) (lf 12013887651) (lf 12013887651)) (node (lf 12027736550504384708614) (lf 8855491092258906521644) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15772442787) (lf 1103496267310956556) (lf 15772442787) (lf 15772442787))) (node (node (lf 112711552966797) (lf 3342681) (lf 8191291226307494019142) (lf 112711552966797)) (node (lf 129205167038635) (lf 8264952076524132401176) (lf 129205167038635) (lf 129205167038635)) (node (lf 8707854109071898132676) (lf 136351522422836) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16712016103) (lf 8560036922513145774088) (lf 16712016103) (lf 16712016103))) (node (node (lf 117108257235091) (lf 702645113813434392) (lf 117108257235091) (lf 117108257235091)) (node (lf 3959857203) (lf 8633850931400998748188) (lf 3959857203) (lf 3959857203)) (node (lf 102762974726248130400518164) (lf 9150639005135377612858) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 62129856913489) (lf 7969669061156398088212) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10671595675) (lf 1053941278180196404) (lf 10671595675) (lf 10671595675)) (node (lf 104466155389082) (lf 126454307012636) (lf 104466155389082) (lf 104466155389082)) (node (lf 16711884953) (lf 8855446079352376918102) (lf 16711884953) (lf 16711884953)) (node (lf 16712130791) (lf 7674701301061115166742) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 4630585349) (lf 3440941) (lf 8191291208715307974694) (lf 4630585349)) (node (lf 810742502000967812) (lf 1080989264223535204) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15638143175) (lf 8264979113515059462196) (lf 15638143175) (lf 15638143175)) (node (lf 130307497435301) (lf 999890384593862694) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1302663) (lf 3359079) (lf 8781695128555888640080) (lf 1302663)) (node (lf 90673421238059478307651620) (lf 7822257240352062128152) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027448519) (lf 116560447045686) (lf 14027448519) (lf 14027448519)) (node (lf 1071986469458690250) (lf 8560199052099731406856) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 7822230220957885309074) (lf 1116976279532273688) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 93091568025196665124454420) (lf 6863008536317934354460) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 103367511432038939215151126) (lf 117661435084876) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507057856689) (lf 8560081965106489327636) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10537361557) (lf 1026920779927552054) (lf 10537361557) (lf 10537361557)) (node (lf 12819292319) (lf 9150395803058917769260) (lf 12819292319) (lf 12819292319)) (node (lf 6510321693) (lf 131955757547606) (lf 6510321693) (lf 6510321693)) (node (lf 1153058410180968664) (lf 8191291199919214952470) (lf 1153058410180968664) (lf 1153058410180968664)))) (node (node (node (lf 73735) (lf 3277119) (lf 8560145030894435418160) (lf 73735)) (node (lf 1035927981531652230) (lf 15704342539) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1044953874766004360) (lf 8265096207105371308084) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 128108608643239) (lf 5534689829625983565832) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 14026940557) (lf 3408241) (lf 14026940557) (lf 14026940557)) (node (lf 4228259887) (lf 9150539907251877609496) (lf 4228259887) (lf 4228259887)) (node (lf 12396716473473078771728) (lf 9150639002936354357302) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16175177963) (lf 7453151215494289850380) (lf 16175177963) (lf 16175177963))) (node (node (lf 100615985488019) (lf 1053928081825431563) (lf 100615985488019) (lf 100615985488019)) (node (lf 100617327796375) (lf 102265050841116) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076770979996205891734) (lf 128656551526476) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1007667) (lf 8191048005539336503318) (lf 1007667) (lf 1007667))) (node (node (lf 1302679) (lf 1116994971498381370) (lf 1302679) (lf 1302679)) (node (lf 15235342531) (lf 102266124582956) (lf 15235342531) (lf 15235342531)) (node (lf 12913153249393488019486) (lf 9150621013826612281444) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 140753864851676) (lf 8560181047596826542106) (lf 140753864851676) (lf 140753864851676)))) (node (node (node (lf 614411) (lf 3244363) (lf 8560181067388035842110) (lf 614411)) (node (lf 860197) (lf 85772107743256) (lf 860197) (lf 860197)) (node (lf 44535388921925) (lf 9150593965840568942644) (lf 44535388921925) (lf 44535388921925)) (node (lf 1908841) (lf 6125057697579801018376) (lf 1908841) (lf 1908841))) (node (node (lf 12013723795) (lf 3187075) (lf 12013723795) (lf 12013723795)) (node (lf 16040583343) (lf 8855473066865280729112) (lf 16040583343) (lf 16040583343)) (node (lf 14430150867) (lf 116560715481146) (lf 14430150867) (lf 14430150867)) (node (lf 132507192090855) (lf 6272631652368769122316) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 5972893717) (lf 1080958477897957420) (lf 5972893717) (lf 5972893717)) (node (lf 434201) (lf 8265105201110486532124) (lf 434201) (lf 434201)) (node (lf 123709622509781) (lf 8634103163766457532500) (lf 123709622509781) (lf 123709622509781)) (node (lf 2007157) (lf 8781397859094644441110) (lf 2007157) (lf 2007157))) (node (node (lf 1286289) (lf 1053958870097805396) (lf 1286289) (lf 1286289)) (node (lf 125908377182403) (lf 8265105209906579554348) (lf 125908377182403) (lf 125908377182403)) (node (lf 15101305041) (lf 136355548954736) (lf 15101305041) (lf 15101305041)) (node (lf 3178765) (lf 7453277329477995986980) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204359) (lf 3391773) (lf 7969849215037097885734) (lf 1204359)) (node (lf 3557138469) (lf 14362435670) (lf 3557138469) (lf 3557138469)) (node (lf 15503777987) (lf 131952938975276) (lf 15503777987) (lf 15503777987)) (node (lf 57731139018789) (lf 1103489670777962516) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 7527046286980976582794) (lf 3375457) (lf 8781623065464292442182) (lf 7527046286980976582794)) (node (lf 8633859947400709554314) (lf 98966247473176) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8707854107422429315212) (lf 7822338321638029361206) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16712081641) (lf 7231916385199915925512) (lf 16712081641) (lf 16712081641))) (node (node (lf 86321931657349) (lf 954846692946640920) (lf 86321931657349) (lf 86321931657349)) (node (lf 12550840499) (lf 6715425576528734748700) (lf 12550840499) (lf 12550840499)) (node (lf 119311307415701) (lf 136351925076026) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129722499121) (lf 8559982885914686996500) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10671579283) (lf 1116991672963498036) (lf 10671579283) (lf 10671579283)) (node (lf 4094124077) (lf 9150666010240467468316) (lf 4094124077) (lf 4094124077)) (node (lf 14832722075) (lf 8634103164865969160278) (lf 14832722075) (lf 14832722075)) (node (lf 16577781943) (lf 8781505945485701529622) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 9463472261) (lf 3391797) (lf 8560262118987189125158) (lf 9463472261)) (node (lf 8412526040113556504708) (lf 15301959780) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15638143173) (lf 8855274923874838855732) (lf 15638143173) (lf 15638143173)) (node (lf 9003074083391570215076) (lf 1071947978631921702) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1695903) (lf 3260777) (lf 8781695136252470034526) (lf 1695903)) (node (lf 97318390292621) (lf 102264782405656) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972619) (lf 9150548930943806783542) (lf 14966972619) (lf 14966972619)) (node (lf 1071985919098699946) (lf 8781623031379431981064) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1237015) (lf 774704907143184412) (lf 1237015) (lf 1237015)) (node (lf 1098977826827436180) (lf 8412535038512355262492) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122610110881943) (lf 8855446073854818779212) (lf 122610110881943) (lf 122610110881943)) (node (lf 9445818464107210014896) (lf 8560181044298291658772) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10537312397) (lf 1053942377691824182) (lf 10537312397) (lf 10537312397)) (node (lf 17248542897) (lf 7822239236948668891180) (lf 17248542897) (lf 17248542897)) (node (lf 1843421) (lf 8855464099248444571744) (lf 1843421) (lf 1843421)) (node (lf 1007709) (lf 8560262110191096102934) (lf 1007709) (lf 1007709)))) (node (node (node (lf 1122439) (lf 3547567) (lf 8560181059691454447664) (lf 1122439)) (node (lf 2617548809) (lf 16107266160) (lf 2617548809) (lf 2617548809)) (node (lf 12175328513094792527882) (lf 8855392017465150701620) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 131407143526599) (lf 7674512142180183867400) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1450129) (lf 3506545) (lf 1450129) (lf 1450129)) (node (lf 7449468971) (lf 8486466127796380549144) (lf 7449468971) (lf 7449468971)) (node (lf 15101206733) (lf 136351656640566) (lf 15101206733) (lf 15101206733)) (node (lf 16175177957) (lf 8559955859918876213260) (lf 16175177957) (lf 16175177957))) (node (node (lf 7895918115861830975622) (lf 10470088732) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 855784546461073558) (lf 8633995046589074866204) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332287348821) (lf 8412679184486756958292) (lf 53332287348821) (lf 53332287348821)) (node (lf 111830139851395718072385586) (lf 6272631657866327261206) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12819095707) (lf 1026932874555457612) (lf 12819095707) (lf 12819095707)) (node (lf 1613893) (lf 8633995055385167888428) (lf 1613893) (lf 1613893)) (node (lf 14967038159) (lf 128658162139236) (lf 14967038159) (lf 14967038159)) (node (lf 17248952545) (lf 8560262112390119358490) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1663115) (lf 3211601) (lf 8560226103384309628990) (lf 1663115)) (node (lf 7046832137) (lf 7527046284777389129752) (lf 7046832137) (lf 7046832137)) (node (lf 59928820162629) (lf 8855464075059188760628) (lf 59928820162629) (lf 59928820162629)) (node (lf 66528037642343) (lf 8191093033839028895752) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7748434236364146507923) (lf 3416479) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7583703057) (lf 9150638986443679940632) (lf 7583703057) (lf 7583703057)) (node (lf 1761491) (lf 8412724206189379584058) (lf 1761491) (lf 1761491)) (node (lf 132507192058031) (lf 8560027917512914272268) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 119307280507029) (lf 819754097288069172) (lf 119307280507029) (lf 119307280507029)) (node (lf 1405189058061565976) (lf 8486511165991677591580) (lf 1405189058061565976) (lf 1405189058061565976)) (node (lf 15101272279) (lf 8634112170965712289876) (lf 15101272279) (lf 15101272279)) (node (lf 958517) (lf 8191120063133374562326) (lf 958517) (lf 958517))) (node (node (lf 1843345) (lf 1080980466318344203) (lf 1843345) (lf 1843345)) (node (lf 15369674949) (lf 8486511174787770613804) (lf 15369674949) (lf 15369674949)) (node (lf 7181475939) (lf 1103464381204840456) (lf 7181475939) (lf 7181475939)) (node (lf 3326221) (lf 8781442902787499622436) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1335435) (lf 3227943) (lf 7674728331454972461094) (lf 1335435)) (node (lf 55528894341157) (lf 1117015861950873696) (lf 55528894341157) (lf 55528894341157)) (node (lf 127008023044291) (lf 8412535051706494795828) (lf 127008023044291) (lf 127008023044291)) (node (lf 107598678058756990325784612) (lf 747680009367633942) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 1187979) (lf 3514795) (lf 8560226109981379395658) (lf 1187979)) (node (lf 1417261) (lf 7896026202248525037592) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 9150503894947532996662) (lf 5436465223) (lf 5436465223)) (node (lf 109412288176133265261609034) (lf 8781442887394336833544) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 117108257235077) (lf 1008889888475185176) (lf 117108257235077) (lf 117108257235077)) (node (lf 12282388643) (lf 7896017197248293535772) (lf 12282388643) (lf 12282388643)) (node (lf 9003002017000365523092) (lf 8486457149184428113996) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13577312605488510795824) (lf 6494001592850987663380) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1286173) (lf 12080734260) (lf 1286173) (lf 1286173)) (node (lf 4094009373) (lf 7527082324569524437036) (lf 4094009373) (lf 4094009373)) (node (lf 122060556353738) (lf 8634112172065223917654) (lf 122060556353738) (lf 122060556353738)) (node (lf 8121147481) (lf 7674737329858134196246) (lf 8121147481) (lf 8121147481)))) (node (node (node (lf 10000375941) (lf 3522869) (lf 8781695105466144456742) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 15436144742) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14564335753) (lf 7896125296833490157620) (lf 14564335753) (lf 14564335753)) (node (lf 61029942616103) (lf 5460866824533992112136) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 3288473613) (lf 3441003) (lf 3288473613) (lf 3288473613)) (node (lf 130304007577765) (lf 8633995044390051610648) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040845519) (lf 8855446061760190873654) (lf 16040845519) (lf 16040845519)) (node (lf 7315742797) (lf 5682263784414951669772) (lf 7315742797) (lf 7315742797))) (node (node (lf 84023517546404981246148614) (lf 819740903416971292) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3691405335) (lf 100066027552796) (lf 3691405335) (lf 3691405335)) (node (lf 122609976631495) (lf 8855464088253328293964) (lf 122609976631495) (lf 122609976631495)) (node (lf 9445818463007429755056) (lf 8781587009179482718228) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1302559) (lf 1116992772475125814) (lf 1302559) (lf 1302559)) (node (lf 4765294659) (lf 100067101294636) (lf 4765294659) (lf 4765294659)) (node (lf 15101305045) (lf 126458870415456) (lf 15101305045) (lf 15101305045)) (node (lf 893021) (lf 8781695096670051434518) (lf 893021) (lf 893021)))) (node (node (node (lf 1122313) (lf 3293509) (lf 8781587024572645507120) (lf 1122313)) (node (lf 7046832167) (lf 16644137080) (lf 7046832167) (lf 7046832167)) (node (lf 129206375243971) (lf 8412679166894570913844) (lf 129206375243971) (lf 129206375243971)) (node (lf 135805726941351) (lf 6493929528659879837704) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1543675923) (lf 3473779) (lf 1543675923) (lf 1543675923)) (node (lf 11879702695) (lf 8412724187497681911832) (lf 11879702695) (lf 11879702695)) (node (lf 123709085556881) (lf 112162668904506) (lf 123709085556881) (lf 123709085556881)) (node (lf 15906676909) (lf 6272568601973985820684) (lf 15906676909) (lf 15906676909))) (node (node (lf 1253401) (lf 837764098019508268) (lf 1253401) (lf 1253401)) (node (lf 1107989974220062870) (lf 7896161312436369653788) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 53332287348761) (lf 117661971955796) (lf 53332287348761) (lf 53332287348761)) (node (lf 2007219) (lf 8781388851895389683734) (lf 2007219) (lf 2007219))) (node (node (lf 14966841503) (lf 13691314252) (lf 14966841503) (lf 14966841503)) (node (lf 11953868503918561476612) (lf 7896161321232462676012) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 53332690018385) (lf 9150639029324633423974) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227907) (lf 7305658340891777351716) (lf 3227907) (lf 3227907)))) (node (node (node (lf 80999653353768227677749252) (lf 3375445) (lf 8781650082664010203198) (lf 80999653353768227677749252)) (node (lf 58827831877675) (lf 8412490000317058220056) (lf 58827831877675) (lf 58827831877675)) (node (lf 100344827939109294114947084) (lf 8855473082258443518004) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584161893) (lf 6494001586253917896712) (lf 7584161893) (lf 7584161893))) (node (node (lf 29139004497941) (lf 3539325) (lf 29139004497941) (lf 29139004497941)) (node (lf 16174686383) (lf 136349643374616) (lf 16174686383) (lf 16174686383)) (node (lf 1728659) (lf 9150593969139103825978) (lf 1728659) (lf 1728659)) (node (lf 1080995317913796782) (lf 8560054939110678544396) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10268876937) (lf 963869285364187188) (lf 10268876937) (lf 10268876937)) (node (lf 94905178124558541550665754) (lf 123155772080156) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 136903762043033) (lf 8855491114249139077204) (lf 136903762043033) (lf 136903762043033)) (node (lf 2007221) (lf 7231916392896497319958) (lf 2007221) (lf 2007221))) (node (node (lf 2886000675) (lf 14228185172) (lf 2886000675) (lf 2886000675)) (node (lf 117111747289221) (lf 123156845821996) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504023779) (lf 1103486371437723656) (lf 15504023779) (lf 15504023779)) (node (lf 3260687) (lf 6494019617145101828134) (lf 3260687) (lf 3260687)))))))
set_option maxRecDepth 524288 in
private def p34202 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2236463888c9087231c421485b91e2216a3e2c8ff0f8923e647e87c491eb23d43e248f391e61f12470c8fb0f89237e47c87c48eaf23843ab48d991be1d5a3efc8d90ead00263ef80088fbb1f7400443a386f6070c16a83a2a2c3038c0289160a303016c8c0515f80ae457a2b9c7910ae5445603a9114a21b01d4886510f80ea443a3d7c7790f5d43963bc90e4a1cf1de4873409980e2026204ac071012918ce3bd8632866f1dfc19b424980b60922235c07708d5094602d8250849b016c126424b80b6092a127c05b049d0a7603a829c852b01d414a429780ea0a5a14cc0750531431603a90c4853701d414d47a78ef21e9a28dc77d0a35055602c815482b701640ad415d80b20572049c071012502460388090812f01c404b415980b205620abc05902ad18c63bd86308c731dec31c46358ef618d231bc77b0c6d14863be85208a3b1df428e45198efa146228fc77d0a3d0cd63bf833486731dfc19c47a98ef21ea23d6c7790f590676039819ca1f31dfc87c51cb8dba1f3a8aec1cf00b205cc8ae51c98c1a00a2418c8d5106142f606580710126024485e81f8a36701640e791b2a35b01640e78179235942f63ed90bc80cf015c0335177806e015c8bb51c783a617ac0fc442180ba10828e2c5db238713dc2d248519126214274cc25b1d3147063e583bc9d33098474c5101807644028d5c0392355019e0af8066a37f136424751bd804a10128ddc1cf017546e61008232a36f10742a751b585d21c1a3ffc4bb0cd902763ff809ca36705e40aa51b181b646be25880ba8fdf1fbc04151ad82aa003c8af51ab82ea019a8d4c71309991f8e027806f0fc645aa22bc3c308ad469e430886d91e221b28d2c07505ba02ea8d1c3050175468606b81f8a33f05ec2265163813a458c09e519d8d1a19a28cdc0d72333016c16f80baa32f07d4680519589b602ea8c9c33b074945ae24e804f22d521d6027840c8ff302743fc88ef10ea13328c8c0cb017510a6214854c80c3013c00080609007200c04e44578d3a115a8c7c7f90139236e47b88db0ead46360278060a317013c0178060909f231c4274829912620a2434c2e30e0d2176471885c8ff7215443447ef8fde02720c5c37b013a1fec0c550d5813a133c86a87f8a3130b8c39a5187808a4616100822ea307013c05e807f00c21fae3f587f2a29f016c8a7428180da0a02423c8f7108d45be03880cd057a45ba8c0c2df049145fe3e288e511ee23d2412c8d5104945a605180af22d145f6372866ca2f710742a947e78fce221a8a7c2df229d239e47488e69003200404e488191ee22028abc0cb22ad457e068915ea2f312cc05d516d819245b28bbc0c900cd45d60ff8645047d207e471881e8fd7238c3f54845920221128b9c0b707651fc647887f0a18f1d5c3e290c711b145c630e915b8eae456c451516f80820242413c8f1104d1fbe3fc88ef0fdd45b6038803701211f8e434809d0fc6200a3fec7fd0139218e4718862a2d70f0c20651698072019a8b3c077095a02ea41ac8350139202e471880aa2cb1a3439b51639016238c3fe48358ffe203409d47e18fc220d28abc071036e455a403c8ef100d456604e91590fd145860e0813aa2bf05e4033481380ae019a3fdc81311e21fea8aec0e502a9456e48088d8847301d411c48218fc2208245ec8f7117908e61738298846308c40088238a2b323bc3fc5157807e02428aac0a322a702941d9515180b60bac8a7c2010491453602d82eb0402092a469c71d0fcb1f94469514b8026009c117514981a60c228a3c375150d4516261848ea2871e640a6831f06b51eae3be83f10b8a14622b9c77d0ae61eaa8a0c20b041a1db23f3c7e711d944fe0a6835c906f23dc41b513d823244ee3bf8315066944be3e285e3225e23d289cc793224d44de8778028a26b17843ba84ed1136220c285513382321de418b8334a2631a5c39a512f91ee2262896c77d09de15d42e3811b0a3544ae3be831702420cd2894c7910af6449e3ea91258ef21eaa46ec8dd0ead448e40c888391d2220a890c7790d161e3c3d4511f90fe222e480888aa23b0e341c78323052d446e40c883991d220e288cc30705fe02ea391c7230f9d445e01180250c21445610882e9052d444e3c6855f027214ba888c75b2191443e1738294a21b0b9414b510b8da616ec230848ea213239c474889aa20f1dec31887cd0a31441610282030721440e1c6839100ea080c1738296a203015c069806686671dfc19950ff81ca04aa3d7c7d30f5d43f605380b703f143ee432880d918e203287cc317066543de05680b3005143d636190f38ee6188c878c7c5114e23a447c50ef840a081c3b650ed8e6a1cfc17190eb897e02ea874c7610ece1532873c7d50f5d43963c787aca1c700941e383c902660cc43b650e181a2073c0bc81f8a1bf05cc86ec0e50259436e2e08498a1b316243d750d78ef21eba86ac8ef10e9434e08682210051154617187048a9715443b1854a8bd3074c0fc87db0bd21f3a868c4f909f61dac3ae8333219f08b41128028a19b1b84865c75d219317243e750c7920223ca862c2090529430e47288a591ee2292860c2af217f1f1441888d511f542f637090bb8b821f3a272c4d309ca02ea85cc7670ec619a433182ed0491363e85c8d670ab2363a85cc55d0ac6356a27ac4f309ea00a23d1c7710f45) (ReplayFast.packedGroup 6 0x4b8e2fb8454a5c34b4c05d807307214b7e239846f1d954b7676981691d794b6e02e854aa5b3011409852d78d3a104296ac89d11f14b4e03a82e701754b4636986b0a59f037c0718ebea2c701448b152cd809200a2965c60925931e5c3b652c7814e029438152c586021b8404482c4a5870b340fe82a105054b06255863d08194afe0ea80ed02b94af616f8308a5770e9c18e838aa2e345c4341867f18f145c6645868118ed342e6858765066a45c495d839d03d62d3a95dcd0b0eca0cd461d52b985c20eca95bc4bf0aa14ad62c790e6a32f30ec1cd8bce9a1707ac8cb8d0b25670e745a74d0ba32e342c61d51979a1645c61ca839903d62cb289ac7c30aae44d2685d171073e0e645e78d0b02421d9419991710732465c677821501f21f0c3e082290302439c33792b5255a341c9598884a56b1e4467a52b391524aba958c3431ed14abe2fa861ca55b13b42ab850aa32f45c41cc9196a55722bc45151718eca4aa4685818121ce19bc5a7876502424aa45b6876506664aa43c987910f022dcc1cb821509da2c5459f822906222e243e087bd0f7217d48b84d0b8f1e1d94685839925564aa45c752ab872a320a685c78f1a154aa608c8334a54f1a043d152a582420cd2951c5bf0f9d4a862df8518a53f1e4c348929d8fa21ea294dc4f70b4104d6073819c825f04d4007812ea533205c44c52978a321d9c318529589e21eaa949c4f10a314a463ea87cea51f1b3c3e7528d914e22fa945c7d10f9d4a2636b873ea50f23843f28720a50b20b446752838ed218da940c88711f149fe3c89124a4fb16e4278851aa4f70fc428f5279862e0e4293bc881114a186c3a88508a4eb13c428f52738d2618c291fc08f247d49c618b8334a4df1b04351c8f311761a8a936c7990aa549ae3cc835aa4d30fdc290526791061422932c8e111821a82931c4ef0a35498645d882aa4bf160428c525d8f3205341ad525b8fb649663bf87cea4af0a3c1c852558c021aba929c5bb08c2167a928c5bd249f06542d0524d87ee441a925c60500514926441850aa48f1f643e75245824a147a921c6050c0600a2920c8bb11e548fe24c84c30bcd468e278859e85fb0bf48d1523d8eb21f3a91dc127066d48e608281aaa46f19f43d152358b0217c2919c3832463211440a522f8ef61f3a916c28f0d6148ae479830f108a0e0a8bfd17f0f4548a61479227862e0e2a912c30f0705488e1018296a443239c45f521f8bee1a8290ec7db0f9d46460389190a437003c11752198b76169246cc649116a23627e5c04301253d2e7a581c124313d2e90d8f4b03923f2a90dc1c70386072c7a75219838a070c7c95217839607247be504da09a071c7c3521583a603648d752138efe1dec11a52118c0e1aba907c037012548362eb84f70b3d482e0ea80ed033948263708496a40f181c3815205868604ea901c0f3062e067211bc76d21de00a43018236a40313dc2db85d10b3d47fe07381cd035e06728fec23104660c6419a4083818200cc23c8082900b1b4440251c9833a03d42cf465d8c1e472232bc6570cba1db28fdc77d23e547e62e387ce831701b416a818aa3ef0c5419951f5897610823f5c05903b602ea040c02b08f246343f5808083bb07740aa51f387761f3a8f8c6d30d6947be01d915ea3db003c40951eb8c0218c28f4c2e30e520c228ddc0592375479e1d580baa3cb0cd411a51e383be43aa1dbc3b70f9d4786096813501d20cca8efc7050e06477630386b4a3b715c427787aaa3b30efc20551d78de202ea8eac03b23a90d4e25f9182869b0d4c1a6876ca1d70bbc87548058c021ad2084c07f021220143f951d581a2204a8e9c6cf0d694746313876ca39f0c3c1be51cd88f202028d5d0ef0465463e2958142a3070bbc3825175a20a08ba871c023001e438a1bcc3790765448617783b2a1c703bc19a822ea1b312bc21050d389c61cfa85ec4d90e7d240636987ce91ff43c422a48fd8daa0b121e3c3c9078e1db247dc7d121ad23de1dc87ce91eb03440bf8039102523c601d881291df00fc0db90bc86bf055c3cc835886af0d5c3b2835e8fdf01a43f748e9808e438a3f1c4a50fc5238e08e90d288af0314265406f80de115a46ec05522e92356034918291971f648904875893e21d2352c77921b11a8e3d886a28d431ec4352469f8f621a82310c7b10d3d187e3b9861e88ab1dcc310408380d2020a141c06d0505103e02a840e881b0154206407f80d201fa208c06f08a9102e02a840a847f0154208405380a608fa0a1c051028504f6028813c827f014409f414180a2050209dc0510275114e0378452810301a4040432f8eee0cba287c7750a1d14363ba850c8a171dd4285437d8f660df21c1c7b307050e063d9838086ff1ecc1bf45098eea1422311c7730c45186e3b9861a8c3b1dcc30e48c980b246aa463c8e911b922ce47488b2914f23a4453489f91ee23d2416c8f71059205e47b88168013238c004480591c62012435c8ef231d1f7647787dc90af23bc435484d90ae213241fc857107d20ce42b8832903b215c40e489d913e2272443c89f110d21ce44f88729037227c40d48c191aa230245ac8d5116921c646a88709153235445447df92021f7a45dc901117522be48088ae90ab2154465489590aa2252447c855111d21f642a887c9127224c46448b9912622e2448c8c71121)) (q (ReplayFast.packedGroup 6 0x26ec4df93170ef202ac00f82490f663bb4056807700e2007403a878b047a24a440286df1ede1c0450b82c7064e4064313876d09d6263c37385f91c6e23624c7c363131d24a611e8573137626fc98b80ab003e09249908a17125217d42fc8a2a942f15cc77680ad01561c044e989bb137e4c5c00f8249127e02a401080750f2210841d9901f0f4a3d1c5288a170dce400a7a3cf63203a405480b86e70a52283250bc07306f64ac450b8f470a523f0a80fc07500e640047e3837b203524a6990823d0faa40648928437087a16242c1858f12521b8498d8369122a248448c84c707b6407a494c23d0f1601c403a82c7042a4c6c97388a3115e1924373836912514c8611e878b0faa01dc03880750daa163435a82c70d6644942f982150dca19242c788b1114a4b9c98dc36912494c5e7768a56937f15cc77689bf0d323dbc9909316937f4c6c4df5341914e234299fc07700ea1b94373933f136d26fe4dd80ab003e09244e980a900ea01cc51e89bf047a40047e3837b0766406a99fc6d50d654c5633c8a3c937715cc7768a57137619e452149bb8ae63bb499f878f13761a0c98a533f8cde15cc7769019267e26ee529836b13754cfe341866f203215cc98ac9bf0cfe28c47b79314a67b1e3c80cc7d50f513f7601587ee9edf01c403a86df04520b1a77ec7d50b0e4492500c69d2025270e1a18fdc923b0d0c7c945738ae6274a2bccf9706823dba2b9c9c30ae624740f8857912b1163605680ab00ee01d43b0878f264515e63ed89db0b6e15e403b80730b46169450b8a010b9613ac3b18efd224a163449a4fc58b6604047934f4f843e0aba773c6890c6126063c585f9218d15ce2b9891da636297a2b9c7d5266e270c3ea8f4f1dce3f142b987790f66258c50289e5072e40644c0856503d6247280cc6b92192275a4c0c5ab0eea4ce22b9c7d500e201cc2e38573037a07ac093891d06ca26027e2d33d26853b9e2e5933d267e3b9c9a04f778d2e1ea27a7d3451e9e172c773c07700e616f42d14ee39eee3b9c2378ee29eef11cc23a8f9a9e9f4d144e18523269224fc05680ab01520ecc2ed81eb00ea01cc7a78f9306f624d409c8f769f273e4c1a290189e9f3d3c1a28fc4a69302ac9a3c01f04914d162919343a67e4d063ea91250152027c2c781f8a67f02b4054807700e61d8c2ed85a6a67b02a404f931d260e4cee2de81f8a6734b542f053378af649fa99ac589224915e62bc927e92db17044b653338ea20ce407c850ca663221c2844757910e1d5a997c6d70f9d4c962e4849493af1b344eb53238d6a1adc3678704a6370dac4e14fd38ed20cca4b6c6d91fa525a603b80750d921afc4b4880512d93bb6038807506063bb298cc0f903794bfe3ca91b6a4c716fc2b792629fb31f1440e81aa930f085c10c89869fa701dc03884dd09293f462fb861c93af01dc03a86c10d96275a7e4c67f0c39276e03b80730b72276a793c4ed0ab6142a77ec5b30f1a04e42ad81010a5e447c2854889907e22224edc4f10b4924fe49f801d015205540ae8efd13b615fc52f4efd8faa297a4edc0a9003a057449f89da9ddb1b6c1624a259182212a4aec66f12b9234e46988e093b749fc52f49a191c222a430d495d8986113249fc9db13424c6479392ff127e0e642d487cd22ba4c8c512836b12b92896054801d02ba01dc0398efc92bb1dc43d9807700ea257498d88e10f8a22a4426838304fe294440286b50c0e26bc4d9867304324aba4edcf27264a01c479387cd00ea0b14997807500ee1f3405680ab23be1acc054801d02ba01c403984f7240216ec2d38a2525f614dc7e88eed1f923f647e9869d08e6276a997c0a9003a05744d093191e4e4bfc49f807700e6457477eca251dfa13dc29b85a6944b01dc90085b9144a158c500532da4821a7a97fd31925fe24fa992c7cd00e201d418182c4a5ff3c9c97f89a093af276c40289d6948f1ecc44f496f92de291c363896c92df1aec360896ea5ff16a43e6932107321dc43d9807700ea457419a83390ed2085435a932525fe23844549331265e17dc996533186d626ba997c6810c394cae33e861ca5ff4c8c114932b25fe4cb61b589b6a6570dac4ae52ff8ee21ecc97f532586d64c92994c01f04654c9e99386c30d7a291a993ca2b0d7628ba992c9b726361af44ae8229135d4c8e1858311061e0cd44bc532186d60dc44bc4f278152007498e815c9dfb01c403a837b1dfa0684793531f8d8a23e249fc36b127d4c6e03b80750d821b2c98d89b6a63b01dc03991c2a63720144d75319803a02a40f58154a62f26fc98ac363132d1f9e3f3850aa62702ac04f8308a6231f94470530fa492237a986d2810a114c2e3b887a311ca4c26452889f0e9618724d0c9a1015200740ae8155260e0dac4e753078f2215fc893530585ca0824125451181ae4c0c10091810f2e0b7c1198309045e1b5c34385ff0c620ed418a91f30eda0cd41ad85110372437a981c2df25f94c060218094a5ff1b0413f88f3108a0df2107c20f04221db297ec201049517ae2f585daa5f7036c27452f9844e047419c40c3818603147f845cf8bbe173a97bc1d7070e067297ac0d725e7074405d52f181ae4bbe0e980baa5db0b7415a820305294bae01292cb09ea04b2974d2e91d3a098480852e984ea096c1398e8ea5cf1b0c95752db80b24b6a972c4f7249d) (ReplayFast.packedGroup 6 0x16c130827920751fde36b86308e4b016c02b87251d1915ae030856b0b1e00bc48b891f00c216ac33785550d2e1a54347892b1246249c13692e7115622742f0456b80c202cc057805b00ae15ec2c786950d1e15ac2ed8e8c8ad700bc05980af00ae002c00c934304aa05a42ed8a068a5b16ec92c402f805e05a4296452f86de25fa296c36f133500be03085830a5e00bc34a80610cde15542bd86970d1e4dc49b9856b09da289c361836913621e2412d825525ce228c452888b119e14b4322871c8bcb4d942f0402f80c215ec030852f0aaa016c02c80570d2e1a540178e5d1bf237f40b18369135626a44d289ad137244d42d586c3267100be030852f02be10dc02d87d50aaa179402e8059002e002c0628a0902ce3d9c7118e1f1eca127c0b6802f077e3c2409681b7033e16f476e91cd24b211e43f987f70d72218c42e887d08160f7c26591350b564ce2504c15f12ed14be3ea80610bca130c02e80571d3a15ec2c1844907ae01842aa80590f521e043c7936f1d5242dc392852f0c82059c7dd452f936227b450d8a090b5613b409c852e8e4b016402b8e691d720d143924ea980ba016402b8ea902ce3e8a759c2351d631b7c3e74a3b8f224062030d03d00c12476276850880c3018402d80571d66098481a406180ba016c03081690faa449493f8eb1207a1e3c48e891b2686481c9b68529204d247603087d5224a1e3c3b2903d24fe05a402e805b00b2015c9528a3b1d1a409c7b582730a52403c4d483b5123928ee9b893490aae4dca0b4c79326cd018681e8eb10bca1e7402e805b00b2015c00b800b02d2439c0c381eb0266140451d8e8d204e3dac062849f00c128ee02b800b00321a541308255140f08d473b4169a2721794261805d00ae281c3c8878f089a05a47589342940f44e43ea87a7140e4dd4347936b26f24dc22b5c9b9047a28ea030c5290ad6223403053798f224dda513c9ad047a289a817c25304ae3a6a7efc0b3015e017402c902f0bb5281e02e8059205e05a602e805b00b2002c00c8695046a05a450389111246086c7aa85291fbd281e0058019046a016c02c855f1356260c50c813904363d520b4c00b003208d402d805900ae246c4bf8a07043639bc0b48f54a6ef017402c84ef0a9d4dd63479343269215949b9c9ed047a26929b8c9a9047a28229b7c0b3015e1e442ed536d80b601647b5936b04ca1a3c7dd536ba686157c9a4c9ab047a286a9a1d3431225481e02e805900ae3acc73485291d5142ae33492070cd517962f2805d00b6016402b903d0a9642ac7598e691d1a3aa41a28529227226a2855c5e5207a016402e854b00b6098481a90271ed614a450a503d816602bc02e80590bb61e44817c4f70a9d3ac675880b3015e01640b381711f6a1f5493f85da9d6302cc057805900ae1f5493f85db1d6605ac73447258c8226c22f2d03d0fa24dac2c180af016615ec2ed90b71d6215543bc805d1d3a4d243d487650bca40bc855872502be02bc05081f90f9e06e419a8976a07b4dac05780b30af6176c75885830aaa40f474e93490bcb26c450d89ed141213b42f2535d8b564d7285bc05b00b2015c74681671ed540f605980b100ba016c31d8705215640ec813863d207942ae85590990c7e426a855c6410c8a42da817c05d00b642ac8478641205d3ac602c8057087a3ebc0b38eb0a6d7163c4995349816602c402e805b0f1e1ea4334866b0fa2481a889c05d00b601647d18345204d3a763c99018912f094c74e45e58bca225c8895343847a249a4b3d3452691256e9a1895b042e086c4b3511f8b7a1f3a297c52f223e14229b4c6df04524a0e941833292ef25dc1b48363122125de489836f12ed4d9e02d8059062a0d729b2c8c711354d8e36f8638a6c317fc334535f80b64d7c139826d1fb54d7e02d80571cfe099c73748979116225a9aec4ed26b6447c889535b82064ab23f6c81300220922030c7ed10ca018420553598d561ab43315357826204ac2e38518a6ab1274237845307be217443753538c0e1ada9a8c6f90c0e198a9a7d141049148160e380df02c648129a6c3d30ed91cf60b9815680a70b4c0294517808e101428b844c8e731ce43e4873ca41b16ec22c920ca69715dc2f892db09c92a4647088c10c4129a6548934b14d2040c5b1534b81fe04145644a9195222c8c0808c50a693243c48b810512214d169a289390206251a9a2c10101fe25f29a1c219042e261299fc05902ae007405d532180b6092c00f80ba94c729cc03e8a62931f01f41cf898ea6371e0c3d1531789de47763cc876ca1b3112c86c844ea37b160c3d5501f8bee186a80ec1d125a53f0e23084969dcf17fc7734f4790e622aa515c60105121ac250bc7990a9126fe3e587c908b612524ddc31b022a0cda4dbc8a3117618824d7c6e70bf218824d3c6e1011e0b124d1c3e907f600a24c7c1ad224614324bcc00f2379010e0218098925301dc03a91dc91a703e419c43278ae626ec4df93170faa0c9c4d988d3135e24a42fa86c300e201d4973861b042a086c16389790dc20ccc4d1876507b644942c189a6925315cc4dd89bf262e0c9c46989af0d8626cc99f87d5114a233c05580a907660ef4179871c91a715cc4d9933f0faa1de44e987b300ee01c403a88050dbe3dbc4db82c50f9e25e435d82f30b521ddc1ca88d2864f290c4e983110ae6))) (q (q (ReplayFast.packedGroup 6 0xd8462d93d327b24f5a9e5c6bb27954f663ec87d527961aec65583671b094f5e65487d506ce36029eac18904fa11449da93c727a61f646b78d7127954f4e1ca839d16814f2e3bb922b19dd4f1e03b83bd27770b9c97b81d7002e02ea6b8c6bb0d7a35c26b7c7771afe33a46b786c327914ed66288b1d185631549db92338ee61af42fb839924c92cee13e807708a2066c1c48387051600a402c805b13de251c4be839d0eee22844f5877b0c6e1f3c3b08361134a1f541b389fa91431ec435e93ca8e2b0ae403c859d031209f4450877b0c7218dc3e7866f0ed21d849da923324161ab417382e506c21dd43ec87d50e2a1ec459d8a45279e0e545a74b3b8f821aec9dd8b3b06ce2e5a9ddc1052472206440a88e71106211495693bb0a161d243aa87a30706344a9ddc5550ac615346d64715a78e1c5459c836717251c563e09239102a211438a92251a1d48ce31c8637276a08440c48077033600a43ec8a4d14aa1ec435d9232a76b08443b087690be619bc3bd859d04fa01dc228899b0052066c07681970d5a4b4c17287d90faa4ed49db8775191e158c9e087a311ca22f444f86a127614ed664486bb1919228615b8079031209f49dd93b50046005c0cd80ed032e0a7496982e905ca1dd445093c70f6229141de87d5279e0d5c1ca93d1969a0d9c59753cfa4562d3a9e3c775278e2d249e4c39524554f1e3ba839d1a0748ac68848a19e1e1f0445086bb0d7a2e147ec8d0291433c3c1de87d5145a4f2438ac5630f82041491c8819102a20744738883108a228428585e70e921d543d183830e2a34329dad3b50fb24f1c9e6c1cd03394f2e2fb9264a4571ecc91553c997061b0c5c853c7831201dc1438199017628a452687b1246729144ab4fd9820a0c3c91981aa948b1dd41ce81051fb128b66f486c31ba928a651486bb0d7a28b2514ca290d8629129e2c2e90e054efe39d82e90d1a1c1a9ddc2b700f2062413e8451277e008c00b819b01da065c07992d3053a0b941de87d926b64edc3ba87d5191e158c9e093c522e21e8c47288bd2776227a9e2d3b7164e4ec49ca53c38d421d4c2fb838318614f063c3878106c230a29dfc077133600a414293bd839a02ea9ddc6a10bee4ee6618839916454ede3d987b11869318e2b1855718c54ed697b83bc8d471ec435153b3913a230a9d8cc3507322c9a9d7cb2b073230e29b5c7b119112a562b1856515294d6e9ad8c750d7631da9adc6c30d7a32124c7c9850d7a262a0e1c5b3131d062e0e1818aa6ab0f049aa45cf8942173a3f1c0c50fc53f263618fc8a62f1af49b550eb80e243aa97ac5ab26b51fb616f87ec9f8716ec7e152178efa4c5a8e6c0c12399434e17092f48bd7074c2f5504da42e413285ec7d721a5237636c90bc81030304040406f894a01ba46ac2d711b900ae01588d4a4bf16fc92f53a58b7a4e929c8c5b927213c2624e8f089d5b0b7c756488b8b92222a515c6d514551cf60e7873ca5c71af497149af8d7626ba95ec0d325794b9e33892e6a55b16ac95652e58b7a4b92352c7d30d494e761ca939ca4ab1b4492a4e698c9e39a24b4c6cd12d1274e3d989d2a22b1aa488a50c585ca43129cdd39b275602529d6c46b09e20f1428f524f88d6009c1e8924f05354eae008801327530a5c9d3c0b908d54e960ca85a2a7471f349d0c195273f16843b58390a73b01ac0369224a46b1f343e49234a73702940538297004e11aa9ccc4bf272f0ba405d53958f8a20740d440978196025a9c9c21f05614e460ca90b6a71f0c741ac538d82063c9a7e4c21b1f914e2e50b915ca71315c428c53878cde1ea29c2c57d0a954e0e33a82190d964aba9c0c2df049d4dfe011800f04694df6100824ca6f71b0c30d537991da4c6a9bac7690cd14dce30086d10c654dc63b5835ca30b00ec8c2536f862e0e32207c3bf081d07fe067809680a707fc029536d808a04ca67acb73073233d29b5c3db25c54d969b2936b0d8a1b0c69e536ba6ca374c3648d4aa6cb1aec35f86bd1a7d4d261ce839f175d4d0e2df851a9c9f1e243c28de682df05bc72752d58f2e17fc331520f87220ad488152078d86188c9a0871ca1d7015c06490eaa26b03249075113807203940ba812ca21b2c1458583db160d43561018232a16f13c42d0503d83b204d2813c60b00513e8e63c83951a093d965558a9706ce2bfa787c7d90e753c261e0846f08a53b761c883b29d73082488646ad841e1db4356829c9d5b194c1274ea98da6183422f86ae8dff1bfc580821b16151bfe10b821916450d56333866306aa1e540ae46fd8dfa02e437f4e698ec21d6c3b391411cb30b7c12542cf859e031c38c90d49c9b39640b38f0e9c3f156c2af85611ad137f6364861a9407280c4f3855d13c5280e2b18559140506c60d880929bf34b542f34a27839214ac09e47f18b76125203fc7f100fd286e15c809094131e641b04a07a5b6284244ac6310ece147a2e6c5cd112a20424d6c05d00b21d9c3b0855293571dac3b2855292573ab423a8e4c80072194431880d0ffa000c09e49278bee1af430e49238bfe18ca48fc7670ec2153a44bc8971d1d19ae2fa861a8ccf19ac3b08666922f1184357488b8dc2023c24c47258166006c030456b8786114a030c6d90d9e11aa017c0610b0600bc3ea80610ad63a743d4878f26de245c889888b0e49245e2c789129117) (ReplayFast.packedGroup 6 0x16ec22c845d00ee066c145899b143200a426f804d8112126406b87c68057062422c827d00ee0adc015804d02c2482c6fb8e0d277631c421487d90faa1dbc3f787770d7648ac68047ef9b8e0d9c1ab8cbe8edf370c1b383571979120e3bb87d912fa120a0b0c45908ba01dc0b08a230516066c2dd89890052100424c416188b21dbc0b0430589c20c1424c87c780920b223b7c28b033616ec22c845d04fa01dc22887d50ede1f1c3f7497d914236ea3e3c77712960e74503476f86e2370a0b0c27d00ee11444c18c6718d6286435e85f70d4222fc45383010fb21f541648c6d18de0854995404d805616ec026922f02c11c561f9863682c301dc22c8df72776114413e81891fb210a4708816109071ddc6da8cfb16763702214c395073a2d0a0b0cdb70eee22849158cf6809b00ac2dd827d08a21f3c3b7877b009a313c6b08b611c263592026c3870056116403b846d053e0584241898f0ef60624005804d00ae016c02e89831296279c6f981050e2905861458387033600ac15b85bb08ba01dc236829f093205841fa802882c31dec0c4800b009a015c02d89831296279c6f981050f8d00ae15b818904fa00ac6fd838902c2316c9e984d91b064f2c6c3416182c20e249058dfb090616740c4897d09b21f542148e1704fa27bc59489f5170a1aec5cc4b298eea158c2ab8b7119e636b41ce8a558d7648aa4f7cb95073a27bc4fac4c3020a383a214c4290ec218c4215843d0a9527be2aa85630aae36a42a590e9085618c24c2c7b124c925f60b0838900ee11646fb93bb1c1a37ec241827d08a24edc26c8ee712fa261461d898b87322cb24c2c775191a1aec47088c1135e320a4bed20b031230d49d88c8518fa1f5464385630f0619dc3d188e5108e25f20b0c38900ee11646fb93bb1bf61674228818904fa13646b78e0d2416062413e89851316385c3d887751c1a482c0c4827d1142058408287d513de1aec91588df11c2341444188c10ac62e4428549ef9bb20d9c1ab8cc69317262c4f6c395073a2d224c5c775241606245c181050faa38642b189ed1a061b0c4c549ed86ce0d5c662498b9ba634341878383109220e4441832f0c32143a4c2c775276e4d6c4c287d513164ebc2b18991277217dc33e86a1117e239c3d187810f0a10a467a499196520e6461b498b8f8a238442688c1278526169db8775186a4ec43e2884d12fb0e0c188835718450e266fd848308b2117403b8451071226243ea84d91dce26144fd89ed12fa27bc4a389f50ee226bc3d8839d1ae12626145819b143200a406d822b059126161c48dfb0906130c22c807708a2136426d8ee71432262452687d512ae26143d887751bf21aec52a49899312262c4c886e7135e1aec45e88cf0e361f5433b8994871337ec22c827d00ee11441c489eb131d3f76946861c9c131aec6ec4d718d7649021c4cdfb07121dd422c827d00ee114426d8a19149a255c503c8a1146526162aa85630aae281a1c4c387071237ec22c827d00ee11444c2898f89b628624c2c05900b626144c7898b0bee1a843ec87d5117e26444ca88e70ac64f0491b4d6fa76a1ddc9e98d6f1ae222849158ce49bf738242dd849907e637ea70ec8e50f45386e0828b9297231d44350416182c248ac5a24b8396922e0c59d8b909c2f0e549594dfb9bf6385c01193cc9c33343c516922a9c2f0a7416e8a49846a0b224daca4906ce26d24abc39d12ad31566288c551c2b1dcc45049eb92fa27bc4a389eb0eee384e1ce88a09c130a2c2dd849907e60fd411a83bb059100ae0158e08966f0d9c59b4e1186060ef2704c07708b237dc9dd8e089c1f179c94c81a69c1b0824172829c885310a42a94e0b910e4ab2704cdf7077a0b7414e80191c0b07348d24dff885619b434c4dfb8022003c14e80b5033937de05280a3053a008c0ce4df586ce32a26f9c0e702652b162ae8ac4970b1ddc9e74b3b8d8648aa50ed3bf11b925fe5b58367166500ae15b859d0b76116422e827d00ee0a7c0cd8389070e0a2c3e7802b0fdf286401484db07ea12620b0c6bb0d7a2e12015c7590ef21144236800b00b2016c02e813306c2154c0158483133625fc02e805b00ae01343bc81610e2a04144a9836712791c5670e8e151c2e384c70c8df5039600cc16c84a9017a1fba0b0c05b00b2382c7018e051c1204141a3893c8057017402d805900ae01343bc846d09320f5c38a81610f8e4d14015810512ff27ec1b389a48057016c02c8057005624f46ff8dfb068e37da3e3ce1d1c3638547098df5094203040e582d91fb905867058df31c0638347078e111c0a38240e58161018a12a406f852b05b2458a38ac77b0ef225f44c2898f18c6262c4bf85f70d4213b4356d267117d0ade2ce81890b76116422e827d00ee114403c82b9056e1234244808d01124eec38a93c70f8e288c50c920b167618dc3b487610d5a0b941b08c71143a2dfc1ce93d9073a48e440a8845244a340250eca1d1ac92cee7ec877716761ddc50e923316ea2d0c35e93c8a4671ec41ce9239148a205435e8845244a33da6dbc6bb0d7a36da7eccc2f18ce2c849db923318d52cee9e98ce31ac2359435e922a943b2de467d839d1fb1286614381990175279e50c8a1d1306252c4f386bd0f62291238ac07727760adc15c859d031209f438a8b3b24164f543bd86370f9e1da43b086ad05ca)) (q (ReplayFast.packedGroup 6 0x366a356cb1b16462c7c1ed8e1309da1564356494196362c8c1ed8a1c92771dd45c8490d8f2a198a485c31d2595240e48186a292130f2c25a846a920f240c4c249058b421dac1c649038d7e38546214815888a00f422647ef8b7a25f2244c3d3078a49ca17ec55916dd0a162ac8d8c805700ac24485bb00ee117422c939f03360664142805700ba1dba142c2fd050a088c1614489805601a21c4c7b10bee1af415bd0f10c390a1617e8029011a0b12034c5bb08b201dc9238303258a1d743af82c3058a16841c5808d03320ea405d8019046901363d885f70d7a2a42015c285056e16ec015804d08a21224035827d1c162e143f78389102a01a49e589f68fdf1ec4035893b132625ec4c183990fdd20563bb806b12a2250435d93c880d31ec403580692472291440a86bb108a4e744e6448980d601a44f6898d129e27c44e4923924624e7215bc5bb009a00ac13e8451149e12245c282b689131ddc1c488a114690e261ce839512810ade49d8fd9073225ea026c04d056e27d20b0c6930e690136145802b00d601a403b845d0b7627d40cd804d0ef61f3c0b082b9091a023431b8029135a2414485890712062424082839d0356448c956404d93ea00ac026848902c216ec3e7877908b209f403b84512466243406c8a1882c327d41c48160809b27d40cd85bb08b21174145802b04fa01dc2288b85246e2434014804d143124364868905121627ac4818a29149948de4fa9233870e120a915d38b0a9548963c7866ca43f1e54336517180ee13d428c851b078a44460898028a21326bc9108d70a1d32a5c1b68c28a19b178488487a2a19717141ff92449fb32e4470a877118f13e8e3b8877318f13cfe2e28f3f01ce49ea79fc5c507e21eac28f8585025538e61ba8a969c33004c11a4e1789f200a21aacdb315be15542ac8d8b0f2a15242a5868d0ece13ec0a583549c271af490f4e11829a4e12466c8bb119907860f080ba9c1f07a40984e0b8ef6491a702c399187527b64f693b09c0309543244dff8a1a37ee44388aa9bef084410186329be71e5c1ac4db789f600a26b8c677263535be3b387610a91340e1f98ee6990b1d542854c7d8cfa1c72631c39d173530d61ce8b6c949b1ec43bb839d020a29344c288df0ac61d449244b43873a2e3a55ac8bd119e1c6a558c5f913090ec61d8835a8e2f1e3c331470d8e2e1c3479f489b91361112557c105020629ba54ac4fb0ed928762fb8c350c35263e072835c92af13ec0a8926c913711242c788128ff3031c3fc46a18ef24a2a241c7d91c2100ae0158285931e2a544ab808f0b76116422e827d00ee11445c28d0303e207bc0f581e311364694631877705920a1463e818903262d0c1158049190a120c50e8395155e0dcc6764483970a0ef43508483072a33fc1b98ab08d430dc43bb8a4d1f461f041ca85f7156a4ecc3504ab5a47e158c2b28ab498fb023c2dd85a118fa4332642cb8503c62a540f791a50592318c142827d0312064c5a1822b06e21ddc68783951c31226e2dd8957011e263c6428c8918fa226c62d4c7d98fa06f244dc5bb170a11740c9889a9a072a5417381e318c52a5600c80b10539226e047827d00ee11440f583bb0592080c5a1822b00924d6c8b8889b18de2a3e1ba8a8e91372a5491f8899113622f447386a10e8e17dc3d18c78990b11649e285bb170a3834047845d00ee432c3e791110b421d643bd899b0326063c631828505ba2d0c164803b009245c44458dff1c72380412e8e3298fb16840f583bb09fe4b641644c63853a02ec101830105912e163bc9290931f16ec0ca85a10ed6263c8664957970a16ec4ab4b8580ee117422c8b83011e064c0c78b85053a2d0c16e82c9009213644454c378fb20ef261ad28d0d412e1600c820305fa0b225c1c5bb12fb06544abc5a10eba491a015c5bb005616843b384ff13ea255c62d877727a625f252ac6e71af925f613e845114aa28746c14957805627d42dd85a109fe1d9c3ae929b08ba01dc2288b83186a2e144ab827d243a385c4be4c35970a1dd42dd827d08a248743e787d514aa4d6c7ec8c8f18c62e444c893b90bee19f435088bf11ce308e3d1878518c92e464508c7a970b1f645c24b83805627d42dd85a109fe1d9c3ae929b19122e442dd921d13da1f645c18a5588ba01dc4abc95714aa2d0a5c1cdab0eea2e546eb8dc5020a382c5c14b918eba2e162dd87ce970734446f587b30d8623e25a1c29d016200a259dc43709312ca6008829c94ab080c38a4a4d9142377250ec8a11ae925f63bb88a112fa28745268105171129363d892ad1bb6221c35d88f8943b22846ce4a07809212624fac5bb0b421d743e7876b131f0ee41c64957880208ac31b476f89b21a4c1f98448805700ac15bc7db056e255c2dd845104fa06249058e0d08b21dbc03b8df7277648743af875906c2263a4f7cb97020a36124c7c779131e0e541ce93d0931f1dec3bb898f11421ddc6ed8a551a0d263e3bd87771bae344459d8dea860b028404483050051255e2dd87cf056e116413e807708a207dc50c8957131d279e46388be931f1dec3bb8a071499262626e83031439260e3b8877518b11fbe35d87c5130a21343a9838318751f1e2ff86890c651dbe6fb84dd039a06740118017053a4694174873a856f01dc22c82b71bee4eec4cd8e050779137e1818f0e856f) (q (ReplayFast.packedGroup 6 0x31e46248baf07b601f424043058d424d220f6c02b18f6122462581ed055b0e7c5d841ed87b617dc3d8877511be229c3408dfc834700ac228827d12960c140d185a903da0ab41aa868b08f62d9a345c94b27564e6c4a0447b8f7e1f0c5838b5116c6087c70988bf118a229c41992e308f60ac2156c7bf0f86067c2da8df5198a2f4461e8d1d0bee384c10f88bf118a229c419861d055e19bc17990bc83db068c2d486a10b6216ac2d9868b03da2d5c1568d348d172d6c69c82ad832a1f5c35641ed88a209f4015939b2756252c18281a30b5216c42d585b303da384c4628833055a1efc3e1879d0fb2240c51a8b0505e63d3a0f6cb5503da34c2156cb1b03da31020d1c02b12960c149d5939b03460ab41aa868b16ce16f44a0c195037a1a8e0f581308d1709f422887d912062c1c5b1839b1c290d56015894b060a4eac9cd8909163a16f4927819508c612b40de8405026205fc0c08446855b068c015894b060a0ab46c187771d7209f4484845106a90ab6228802b04fa252c18281a305590d563d8839d1c2a34745f1899324de35b437289cc855b2e841cf8c54834700ac4a583051d7209f448484510fb2068c4818355172a1f6448182ad12821dd43458e131c2a22fc1cd88a7160a1bfc98b468b95222c2c5aa839b130a1a8c4c985f30dca1a2c5c0494196b62e1c50c8b129187229c98b42ad95221dd458d8b0116460f6c70988bf1186229c439931709020ab45c143558fb2240c0d1802b12960c1475c890906aa2e5249dc4c30e7d240e2de875b832a1ab63e7875d0b410d5613e845106aa1ab42cb85bd236a2cdc70a839b0e2f0d9c58146ad8eea1f3c3ae87590eb616840ca8a910d5a3854709839b117e4434453901f0cde19cc3348b0c8d5b2a445858b550736264c351917d17010d5613e848906aa16f43568b23128219bc3398b250cce1e5488a866886ab12243e7875d0eb21d6c2d081951646250433786730cd22c920d1c02b12960c149d5939b1d7209f4484819f02660d540d1871712f604141ce87751bda375c5c28597236a353c1ed883d1826240c668471784fa114438b490797ba3284481c21f061a0cba38bc7b1020a0e743ec87751142459447c89850d46221c2f987510bf21b9428585550e2e16dc481868b24fe2632481c9cd1b9d1c5e5c287cf180a350403e8e02834711449b591230eea24242288717091211441cf9349174e2e7c5c28e1307b616dc2cb88bf11862e944418873090211f40d181a51e2a177c28747179206241c45086e50be61c5c3458c7886ab1f6413e890908a224ec1aa897b020a1dd46f8859724630d9c66891b5863a0e9c1c64df1873a1f3c3ae8df10b421f140c48d3d903a069a4bdc97b0d961b245eb497b98021b3469e4355820a0e7413e87b10fb21dd4450916511f2261435188870ea217e4372850b0aaa159c2b1897b06a9459636086bf17a924ee9b5893b22472eac1cf89469277448c1cf893aa24712245d38b9f07b6384c45f88a70d02407a0f6c195037a07b40984b839206241c45086e50be62c8c38b85bd032a19b43b185a094331afc2fb83db1c26087c9468454931342fc15849478eea251a4a5c023004a4ea24a3cbab18ea311436683db00fa23e44398480860b4eac1828027120b0f4c1e2822f0c6d0c1623590f70422080c03440cf97563114366807d272901a634986328057033c01585a9060a382c0344305819e116422e802b0b5227ac03b828705162e0c182894b131216bc4a380bb14320eac48249899296033c22c8d6b0fae26224a5c0cf00ee00ac2d489eb08ba0a2c1828459170616ac2d987d9248e1d742d08a191312252a878cb531bea2d442d68b609beb16bc2da8d1a96a716c42d585b316a5033e3f78df5019d3f6602080929beb00ac2d4807705161f64181924713ea1d7423585a10036004c50c80cb24260b226d9cb6b0b6a3492662cd210b6a2d9a639c673263530d625685f089131afc35e8c42805700ac3f78489019f1f6418189f505860b142358041004e024c05280cf09be1cfc383868704692e460c48a449563130c337873495231afc35e8b54949b221c28749cd8d1a199a308c3d30c2112264e6802b0fb20c0c4fa848908d528762ff86870c6527d625684b90e7527c64d1863093d713fc0cd85a0939b1f6418189eb13e228744e683030fb229346c089f51be929363bb827d0fde114461a88a093e30c0c3ec89f113d7232c34b89ea93e3287401587ef06062734228827d0fb227c4524c3711bd927c63bb88a10d7a384c1ce88bf1186229c43989f1146b2d6c4fa8a2986ce2cc250ec9cd06061f6450e89f506c6331250ec9cd051609f401587ef1a8628741ce8b88943b1afc3d887770606114447c86a310e61b9426f84c3095a11fc2358079002629224fac3a70779273613e802b08a24dac4e68c7b18b61f0401589f5191127de256846a93eb0c0c13e84511c2622fc46188a710e6312c4f8c3db262e120410a8079059127ae39f8737095a46d24e6c3030fb231543ba89cd1c2a31141ed86c911f221cc23e8481098601e439f82c90cde085487949cd8eea0c0c3ec8c750e2e240c3729164907b20f441f88870f8a1d342864717988631d44c98c728d171a2c38b49c98fa226b634b90d693271afc558498d9b66155c6ca497b8b6e138c2f84951a502143a4a7cdb90aae) (ReplayFast.packedGroup 6 0x492a26ec1a702c216ec22c802b0eba1f5c26e807708a2316c6c189ff17da35d41ce87ef0d82087c2fb873b107a241a3aec451005605840d38c5b1b062fb46ba8d6b0eee0e7410f85af0712013437286811b121f444c641a7805605840d380770b7627ac11b475ba3121cfa38bc8690e7d021e2dd89eb08b206540f685a10ece1dac881838d0c6e0b9c2008297010e006480e42378b760fcc34982370c6218e40ca85978ed2440a156c79706b908de1f984d90d261264318916d0ed21dbc02e877b07e61a4c24c86310c721d9c3b08041046d069e0d381610b7600ac156875d09ba1f5c2f8875b0b2e1c5c49c839b043e254c36587d709ba11442fb8907114622b445d88330c421b9439a873b05e60acc03c8b3a92ff1dd498643058eea0c1447c475d855a069c0b085bb00561d743ec875b12a71a845c9475d8b7625f42dd859708b21c5c49c839b043e1a843ba807708a2254c5be87d9248e16ac3ae804d07121684372866f0332446439b49398d422c4a38bc6a11655165e4be86a1170d0ab60d38161055a16ec4be8b94855b0ab40d381610b7600ac2cb87d70eb628a41b38b3e8b2f0ab40d381610b7600ac4be85bb1272165c1cd92470eb226d438b45978b7625fc2aa85590ace158c5b78a6709ee165c4db497f88a228a44bf85ab136f0d9c59a497f8fb21af43d8877511c2237c02688a911ce1b94639897f043e26da4bfc97f161926de26c8906927325f492389b7166d0ab60d381610b760ab44be8b26855b069c0b0802b05591fbe0f39118855b16ec3ec875b0fde16ec22c807708a224e4923875d0b42066488c84d90bee1af4156873f0cde1bfc30e47ef8fde2c8a4dad2bb074e2ac2483c5f70d7a4b8c30e83d70cde126439a873f00f21b94179862124c20aca156c8a31176384c13e81ed1659021e0438e0f0379069e0b08459005601dc15681a70b7626d43ec89071bd926d62dd8b050fb2491c3ae875f0b4206643ce89b506ce0dcc88c8aa5077a07cc1d492e0930b321419745978f3205342a64305910e4e320d3c02b02c20ab41ce85b30eea114418281a7009a1b943ec8596834f069c1b18cc8834f11440d387d9073a1dd42d9804d0dca165e2cb821f130a0e222cbc98d1831069e3d88105073a16cc3ba85bb0b2e1b043e2881d236a06240d343058f6200ac0b082ad020a0e742d98775060a2d4c35e88df1072220c1b38755177d2d4e3d88105073a16cc3ba85bb248e1d742d0818916a61b0469e87c496a70d9c5dd430580562c140b042ad99124dac58287d918f616cc3ba85bb08a20ab41828b5300990ab62d982ad0d7a1dd42dd8451009a237c37288e712fe2d5c2aa856318e213742f84b5798e60dac6104b538dca26346474b518f2a10742a44b058b7628a24dbd2bb074e26da558ceb9271d28a695d83a7248e26de75c8759271d25fe26c897e931b136489849858cde136439a497f8d1a1cd241ec6e5136d12262408f4708a9068e03e883c82c3068c0f6898502c2122458e85a925762e144bf498582c2068c2448df50fae16d461e85a9130a241c6924985a5762632244c1ed0b6216cc58d81ed16a61f5c2d985b10b5212245ad89078ef21f3a244c5b30b624aec5144161834607b40b08b6d02c2360c0b081a300562614244846b18b612b425c89071b124aec548c367195d26160b0802b130928d6453861d0cde406250cc041013126162288c5b0eee26124a3c47f0566130c4a3498d86ce325a4c2c7b1118a0e7447c88730f8a20cc6938bed1aea01f410f804d08fe0e2415986e5098619bc4a3c2f30e7122863ec873482c3068c0f68161172a00ac0d181ed02c22cb448488a1091211ac25684b91296241c5cd84b9095a1dec3d887750fb24aec92387350b6e19bc38b839b0d82227c4728b8f16fe158c98d48a18056068c0f681610f622cb42288b1507362d745c486ad87b61afc3ba88f911be228443988a709020a9c98b41ed8b7a4e820b0c02b0d5a00ac0b081ed12f604141ce84511826353c03e8dd7107b1dd410f83db107a120419788710e9e23821aac3d1269907b6228936b17560e7c356894682c3068c01581ed06aa12240b0846a920708f477d4161895a12e448387b11206354c35f81611831241e3e886910e69240e25684b90f62240c3608367120e058603e8a45031205843e5939e92971a1c50e86670e724b548a74907a5763282481c36725762efa1aac1ed034600ac1aa4597970a30121aac8c5020a0e743d887750f8a20fc4818355120e165c1c8830b042e0cba483c3550f620e7446281050fb2252c3ba89058f6223143e2883f1aa6350c483821f0f264e1c1c44355873a1f64462845117ba301c3ba835492071dd43d8839d118a23e444387c5107e04142288367120a1f2c2cb8391063a240c3aa8cc8920723143ba8902920b1dd43d8839d118a1f1441f810506ce23e44438451120a1d5495d8c9b12974e7c03e8b90928315642b18d8a8eab1dd410f8389065e1d543d0850a920b1dd41ce88c506ce1f6495d890397762ed41aac3db06a9231635e916483db00ac0f686ad891211ac25c84ad1c161f2c0b04489804e004c482447b8d821afc5cf41ed805611440f687cb09121dd463d8c4b07b60ab41aac5f70f6223e446f804d10e6229c372847d156237f20f6c1ed00560c1424487b10eea114447c88730d42))))) (q (q (q (ReplayFast.packedGroup 6 0x17e4373869e9a7b1e1c3c28c1c9a07171c27889db2722065428c85a5167612dc2b885da998b049c19a4c2586d63092622c6cd1889326e1c6838f00ea31ca642c07300ea0e3a63ac1910e4931ce19183250051315603980710379303e16e829698030d9c4e04bd7937a0d944974b2386ce2c8a5ddc4ef27112e462638df897070dcc7b241a383461afc36086bb17b1161e2c386c10d7630525c0cb810d7e1b045ed4b8198221b346a64b6f874e4e3a2cbc6310b2e18e259ec3f716ad2cee05a81df22392ce636e8d02966f0d9c6604b27a1de08ba591c37315412ac6176870293d70c744f549ad874e4aec3cc8ab085631ddc46f88e1107220c419782b100f24c62438c68f267920762c790e490331a3c872468b910623420f6d16d0891021e2de81ed0d161b7404345879bd21b1c608448180fa381a23fc21f21e5068e0d18d4b0d9a303a0d5c39b1825068e36286c717ad033e06786c70d863002067cdd30d96303a015c02b0efa16e423f802b0b7213c42d081892722068c3be845109021f4440c89ad120e2e1435c86d70b0e06ac5938a29175631d49b5839f019d06ae0d58b3906ca29b20d5c81d0b5e16e4278839d0355207665e836515c1161e2c389c8819f1dcc067481989022c8c015448998261b2c6eb4481805616e427885a103124e440d1877d08a22cdc92386b90db61b5c2408b27188a28a45d58fa326d60e7c59d44818efa16e492386db272212041ce839b161d12066e29391172a16e427885a1031216bc3be85b9248e1b5c36d86b909e211440d5cd4f0eee304c6eb807d043e06ac07c851f07ae120424488710e9623820d5c7770356206440e88390f8a1d3c19749ad8db61f3a0d1c02b03461f442c189ac964713c48de4b0585be1cda3a9c8390ea60cba552c39b183129261cd8b1293d72ac41c549058f2e182c3b64091807e0334048472587220e3417382968ce71df436c85c5248d185e3b8917e841f1da41c541a38f6200ac3be845109e216e49c885a10312491c35c86db0dae1b640d1820f1f462cac6248baf269216d459d420f834600ac27885b90efa491c36c86d70db61ae49c887b108a21ddc1078b13170e0e6c10f85f70c2e299c46f8e1508aa09f418692bb1679185e3be85b908ff2dbc923420f834600ac2dc877d248e1b6436b86db0d7227ac9c8820e88ab20e4453832f160a1152107c5b909e2114460c8d531bba087c2da807d0bee12241eb85190a3e16042c2812b002643f423541a380564e440d18b2d0346292401584f10b7216843be92470db21b5c36d86b903121ec4228820f0bee1dc436c86db0d721ec46258bb1073e01f4470867310e219bc240861708fd19ce3b882190711083e3b88ba7154a310c1cf8b228347292401581a30b721df492386d70db64e445c487710d0224120d1ca4900560e743b884f10b7216843be92470db21b5c39286db0d7206244f587b108a22e0c0d1820f0ee211445c88b8083471df492386d90dae1b6c35c839d0ee2068c13e92bb0ce62e46434839d0f6223842fb86ad00fa087c337847e8ce71dc46a4867317b92e0e6a18b3b180d2c8e47087c510e220745914a49805616e43be924716de00ac2dc877d248e1b649c88a4897030d9c6504b6f89c648d259bc02b09e216e49c88b370b412d5e36b85ff0d0e18c25aac7831a912d4e3ca876c967723e403e881b10e62c8a59bc6d907e23cfc26c851f007e1262591c48103562c161eb80f90a3d2a96621807d174d299e5338b5b0b5a2df2533c5b50b5e34e2526ca4d0b5a16bc5aa4a4d9a6216d45ba4a49949234ec2da8b7e949316b42d78b5c945328a462085b5164128a62d685af163526de2dc84f10092011428f49938d2e4a72339c6730d59137e36d84de931b0c741c9497da03e254e99888aa91371a5c44d4947873621a249cc3671991242e36483db12fd24165c486ad162921a61b38bbe8d5b0e6c35647ef8656431a3f6ca4919111d5603e81ac8d5b087c1c444dd819602420d1ce151a86264c6e8404d82022a5a015c1a31b0600ac36d86d909ba068c0268b6c88ff20c443888c1056611fc31082f309861b9439c404d8d5a0e743d887770056068c36b86b908a235d43aa821f009a1b64693404d8b6a01f4470804d071220c443886e50cde251a3aac6db17d91ab60d18c5a8b3b034c3f641a380561b6436d845109ba16745ca86d90dae1b6c35c8dd70d5a304c6a7839d020a16cc0d146ad8b664dac891459d88a21ec42ce87ef07361d542d886ad00561b5c36d86d909ba2e243aa859d0fde00ac35c807d020a16c41cd87b10eea23e440d81ac8eab00ac36d86d909ba1d5436c8b5c8eab16743f7802b0db21b5c36d87c90d72350c08285b307361ec43ba890511f2237c44388390ea920f652688aa8fdf00ac36d86d909ba167436d87ef107a2c5435c8868920f0c7495d83a70f263ae41ac4869873a16c43d8877511c222a410d9316907b1b6436d8bdc8fdf1b5c36d8c068b3b00ac36d86d909ba11443f7883d10d22cb42d887b10b3921a636c8c4a907b1b5c63d459d873e1ab2107c79700ee46d495d859d2756083c48580288fdf00ac36d8bb089bb1f3434593a2846f1e4c1ac41a78b562cd20b0c56318d100ae0b085bb0d4205840d3802b18b616ec4be837116d500ae0b085bb13d600ac03b823709b91d7631c86330802) (ReplayFast.packedGroup 6 0x22a158c0f90e49084e1588371042522fe53c836d176d21be1b98a72856307ac186886f056243a410947bd8aba158c5ef472587ae1482109c7bd1bea0654881872507223ae410947bd811613c459d42b1998a0ac2356c6bd08a50f6634683d889130dc45d842b1a516022c1588df5032a46d41c891030e4a3ae4109848919a20d9c6444489832a46d404384890116158c2d587bd0d5a21a64348bb08d5b1dc435682191a7a114a3dec6810115122635e84888563022c0ca91b5220632bc1b390f918b5022e00480871bba00246e5800901163062109c195072208441c683ab25ca175c0f78212811722fc94582b10012230c18e830b0ed616ac3b9923514be296c6478ded0736087c0ca85bd0b4a1f143de883f1aa60cbc04581031ec90ac645f928b001216ac4619235032a16f48da839104fa323c66b839b05612d4e3cc913e95a700246e5499d862e4aa4186886e933313e43048b5293030f6c41e9316918f13e496548c38d961af460848bf80123622437d2bb074e3ae44f587991ba51ef63b987b11185114e3d190c31fa10f762b3855915a50a8e10f87bc801300240438dbb00120a8c1ee8c6b120e0d8c65e43dd8546002489943d9883a199a186c02318e90a8e0ca85bd05464c7497285cb0bae176401787d51819022e2de819508ba022c63942a38b7a06542fb86bd0f621dcc0048779010e1f54483924b0f9e0a8c59d86e309d61d9c3b581ef1bea0e341c8872507560ea413e8eb9003202ec22c93a5097e12ec91281ab248233046c98c7107b222fa0d5d2311b9100268948009251606ac48387d50ef2021c0ca85bd16760a8c3e784eb0ece1dac27880cf0dc637d41c6910307221c940f783ab1d72084c22c93a5097e12ec9128dd718f633246ba8dd10f621ddc18685ab13010a8e0ca8b3b0ed61c9427885bd05450ac610f830d05610f66186878d118d002600483290356021c0ca85bd167613ac3b187670ed613c427f872507b20a8e35082a287b30654392801907223ae41c683ab22061de43ea85bd0f9e1ae43b989070dc607bc9698459274a172c25f84bb244a0f646098dab19a2360c6f0821f061a1e349ae85ab0aae17d48638af90b1e389a1ecc907071a0eac0ae91030ee61ec42fb83d90b56357c5f68d87195e35f410f830d0f1a19c437388d9068a3d7a1ecc7b10ef21f543e786b9224a155499c43138d2e4ad2004c1ab120e4a2c6148c650f1a32242fb86bd133a26649b58773032a2cec275876b09e20e443928c5b04fa07ec2d5855712fe385447990c707b60f641ee88bb0626490400484a710de114a0d5d129035530360f780bb07520e3c4f3d1a5077906ae04381ab2516301c1cd8c7a919b08643dec21b17611ee6337933c8d43172435041ab832a16f459d924b09d61d9c3b584f11bea0e441c68725003206ac151c1eb1a0506ae1d58eb904fa065492585bd120e07bc35092d308b24e948f184bb244a1ee415181ab19111ee6646839b182d0a8e2fb87c10f7a1ee4151839b181a2efc3c586e7061a279c92042a38f822ec464186710dce0a8c46692408aff15fc3d642a98fa21e4c7bb42a38bee1c7415182a91fba4902067c0cf0d761b0435e8c02a4a3163c3d646a18db21a82920c5f70d3d2cee2de819524a2169459d8e0e822f20cc456408b822e022c0de5195a6821c82891c5f90f161b9c324c23d0c9125ee26891949187230c46f48c5918a25ea1c4c77307113cfe1ed897c9a0700440119122928f0bb49a74597814e176a043c1952516251c2cb928b1a06021c4a381951e7e16f43bd928d0f224c1c27b85d70eda16941929240a51b16f43ea81951676176c25b85a50ec61a543d4528b832a492a38ac6dd0e2949ee27c90cea28b11448a2527389f210541ea526f86ea2be2933c317255144ce8998ae1120e0da465e526585ea1c72927c4f90ed9491644192450a15492e18b910321f14926091822d066d491607c8334a48311ac00991238262448a46bc89d11ad48fe3738d48a4730fec31a52378b6234da918c6e71b7d165e34a86dd07e6165a7a7c3f3091d251e4a38f4f191d44362d685ab18793d3e0ca8947236a2a460f590e8928f3d3c681910d010e172c4a38dcb154a48d43bb81a31b1216ac6f78d53098e44ba4a3cd03032a021c2e591b51e9e443491b8947032a46d43bb81a31a062a442d5856324621ec499c5231832a48c291bc195236a2cda91ac7b11bd944360ca85bd221948ce25b846aa21b3cfc36b869322fe44341fd83e90ed60c8c19290f708d61692043c1950b7a021c2d151898bfe24328bfc6d724e545f626a8734988b1e546224c0f883a11323eec203181d0f863ee885907c145d62ff8634921b107448651658f2e311250ec6d7143944c636b8638988b10743344bab97561b3435f8be6975734843608bd088f711ec6228baaa24706f4065809494130534504511d8a821db288ac74912fd443679f91030c6542f63bd85ff2591407e80f86bf0d822f4a80fcd350d9a2fe27d1c88726f13d3e0ca8f3f0b921b741f9863722ea022c02281bc9e8f0bd41574f3f8ed218143924f158f06320a59dc0a916753bee22c848e9c1f12dc2ed429198e60e2a109c01904260a4405d4e0780b2015c0c34df580e6007c3924a7386ce29ca6f8c7870f0633326e9d1b5074e06346b6c15706ad340e1fb8d029a97)) (q (ReplayFast.packedGroup 6 0x4fc4600893306e60d9452d9139138130062dc80b3015e176c27885a100b6005c08d819d1dfa2dbc6008a5aa7f71e6450a53f98d5611aa9fbc05b00b20d5a9fac0b301621b5436d870086ff0c3c1ca837ea7e3266c1b893f1133540561a19014a7e70fdc8bf53f194b61e4c1b189c09ed70d0c1a08f6aa7df04cc0c346a3802e002c3518132a6ef15c49bb53d98b0a4f629f6c05b00b24fae3b4876106b94fa635c92aea7cf13b43f3c7e70f454f96920821504fa0b0a9f1c6db0fb20c0c39b53e1910224729efc58f22714f763cb9366a45b1b5491653db8f2e19b29ecc3f72525287e1fb8ee693f7148c50189fb0aae287a9d6d13b04694e76367939c9beb023c6fa49758b7a25d2920c6bd248131ae2e28c6aa1d7077c8754fc38da63f0a6abc5bd1aad4bae36f93aca52716e4949473d81ca1cf241ac02725d5124e028883480070144001449189261f3424853d7807644da9eac41d0afa1132984c77326114f4e18082fb01754f4618d8334a79f03648bc52f185c64bc238bc7170e694f2e9e58de90d8a35329e5c6bb0d7e35429e4c2c9058e0bec14e4a8b86ea0dc454553c7816a02dc38153c5a39a0c229e1c07100ee125a9e0c151123d4efe0a8835ca51b46fc94653bb828a0d729dbc7630eca03da064c0c901294ed630183ef0c614ece3cc854ea7631da43b0835a8cbf197c3b653af8f2e19a24ddc40313754eb630282230c6537de6fb829ca757181403441918052064464d53a989f20f52927c799249d34f67278d3ca52308b494853a3845e4e861008b52a5970c54965539f84fe0aba688c7b30f6234429cec6ef0d612a563ca8a949fdf01cc03a83909fd33fa46b485ad1a493fa62d585b11a713bce7798fef054a3fa2034c6d700d144ce8998d6b0b6234ea9bcc07726f14e6e0ef838ca72b46fc8ee51c3a386168c9c8c4b10bb54e3e2d585e69aaf064c6ab51dd89ee47729c5d1c50b45473616e82e30d6107560ea8156806700cc8e64e6784060a6a726ce4d02da058c733538984fe43029c3c1d501da055290dc02324354de61e280289c730dc471c535d86e231c29a6c397072a2ec2974d2e905de45ca42ac85510a504f606f813ca68b0c0c16451cf872a473a99ac2e70539321e6438baea6631dac19a532b86ba0d640ed8156a4f71dec972877b251a49ea4c1c77713054c667ef92daa62f05345a9926b261b0bac1254e0f9c1e1692974c2ef0e0d4a6694c8c1886bf44f418a835ea5cb0c548ee52e388ba123a1afc35f06ad063e0c785a0a523433c9129290a5c31e5c8df876ca5b31b3415952c991761a7a959c35d253703c43b64c87987209fc64352999bda09fc68b529182220cd2946c79915293f4e7e98632a5171ad43798294a49718cc3b486030c0a0cdc918c1110051489618c831b005126ee1f789baa37f0c7c8df453d8a7a488e299876ca3cf13dc6e951bf864200a28b8c7070e71456e804852b1ec144fe176824a9377049c4dd8337063200a2899c5ab0b5a349a896c9ff0aae2852813c79909f60c843b64fdd811e4c927e8c14d06ad046608c8338942f285c3cc8f778ed60d627b2cdf10f453d7e0c785a49c4f4ba413c827504c639fa709c7931c25385607480eb0ed9384e190835883d3074c2ed41e183d207826fac5c92411374e2de859e9b17296c33d8a3e936326c433d89bc9aaf13fc2d04d3d8f063692681c3a923cd331636a8c178b8648725efc00b0036015c02e8405088d2f5e005801b00ae0174202844a88ff0e6c23f4b3b8ac22b3259bcd8515f6156c6d64b23964615642b38a7a96472f7c2b08a78890f121c3e74ad3a446489a548cbeb17e2156c54241dd8a9e07742a449ad91ea111a4bac1950b4925c63b291249273138c22648bf883a15dc225486f8f2e199241dc21f1831045e08b82b28e4b1f4c99a45d7a2b64b9a22ac5c70a350db656f85611b150c960ca91b481171574192408799920db45764009810e022c0048195236a4a2c49c8c7a864b15a456a430d8f0a3672109c55d1aad0026043808b00123772045c30d042600240458dca8427022c109831d166d0c360458213062e31c2045c30d06e2022c0048dec861b084c0458317191104961b58c2881171c940458213063a0c2c3b581950b7a4b942d285d7024a0c3407c8325225a16f4437821f07360cbc41d88a925c60f5c9c44325863a0c5c89690e8824b16f4109872525ca175c2ec85cb263a022c09283250ad2158c0f58ad0864b06542de876b0b4a114418e81eb03de0c9422a85e10b5622fa22ac899117a384c13e838f075225d405d43258d7a1ec43b9839b267216ac1b3837315390c8e2d58c5a824b084c18b831d1522022e392808b0b8e084c18e8317064a0c8c185876b00124e440ca85a50bae0c340928ad3225a171c22a8971135911564ed85f70d7a1ec43b9821f0736115446f85ad17ae00a422e8d5295a7171c4ca89ad8ae245c2392c2130ed62cea186c5c70a3e06f424693ac84270c344d68c17061a44b4569821316461c92186cad30e4a084c66292bb1d720c340f58dd2998b07ac5914ad384262b4a63ac7950eda31ce304902698d71b641f891be982f022c1b8872490ff21fc2854c138ab2364a606c90500512a860ca838c94e70dac1ba8aa0933b158457347258e4a084c63892a915ce26741b68cc08e4b084c0048c6f198a) (q (ReplayFast.packedGroup 6 0x5404f807500e619bc9a3867f14a6062c41cc76526e910fe41c800d013e1f4433790d7087e10e444d4839815a02ac0548015013e4d1c4c3866f215620e24c3c78f10711f4e2c6866f0fa61e4c04f800d24a2204a41cca4314ae19c451b47d38b1a28c40068075003e01cc33a867f147a294c3cb939d14961af43e983a1236a3bb44e7823312e647dc10c827f132e473c13a884b106249da3e9ca4b00e601d44c689cf013e00344098a3100e2007c776823312e647dc3658987072e265c18787d305e609fc93b8fc11dde20bc41c832f034207ac4aa47d380e602b40548077238205e40fa835b238a3aaa2c6c58d0fa619bc4ec8e9d147927662c6866f0cea3a74518496b80ea4aea2c6c7d30b1a19bc1a3807b0c820e4e80c8a3c80f702ac05680a900ea01cc03d87050e0e373c3b4818b9dba3a1203dc0ab003e094403b8e87094a01c472180731cda01d473e8055015219bc4d98e910c7a28f451c86b30d6e1f2436a86d30ed21e9c4b589d91dba0e4c03e807b03163a02528c0c108e613321c9c0731cda02a400e80e101c6394c72e817702a90d1e3b08765015602a403a80731dba0e4c1a38a511b9f02b4055807700ea4c8a1a3c93f0156007c12880ad00ea1a6c38383471366190452149b39cfa1a7474843478156007c12880771d42398c7438dcf068e26ca855c0ad015642aa755c76b0b4d3a1664290c29ce301d403992789c8b391473882ab1d2516362c687d394be01cc03b80ad015219bc3c787d28b1b290c2c686751461398673084488b1b01cc03b80ad015219bc2c687d38f521f2c3e9938a8b1b02b4055801f0b1a1e4c38382510c7f3aac31f8e848ebb1b743ae54898dba18c2a43c10f028e15d40c35485804a13f490c942da85a167aa41cb6b0b562df25b1c5af0b562d8aa40cc9b05160a4264dc0290336326aa3fc07500ee2012a3ec2c7019a024aa2fd0f924e20114a2f546f8ef61dfca374c7d8d8631f2a3dc36f159d430e77685729c57430c9734e25885e154a710ce211c560d147124e2186860d0471054798832153aa3bc0df027d51d6143838aa8e7319c10c8ba4a8e3086c10b8bf4a8df0af41184ab98b5a2ae2a36c28f257551ae0e3813ca69717d44d04a03940628422eac5d5269551a6273873ea79f1bdc9e754678dee1cdaa32c1eb170d0f7e01a83dea8c71e5c1b04383861e09fc1c154618daa181c358545f851e0a4c11946498f161922a2ed41727021cda8fcc77d23f1516e175915128b309241058332a73f0864493503da43240f42cf5277872e4e7a70ed2771c39515e3b6866d22820bac1a58248a8ab00fc04c54538f66185aa28c3190665513e36f822912454e9636f8632a51b4a3401452f1897e4bc28cad1950c454e6e23093a49f7707649cd48979f76225c73c4fbb9f76097412b8ff49f773f9413490109cc3160420241c5838207147dd42d3809e3982166c2d705a60b348094e6180a201547305059893e128c82c544d89de512e3cc814d0a9d03263be85b90f9d00de01b80c8a8932f1410d8b9c8adf498c2df856f008e14621c7c6d5051e0e3c1c587690b361ad2a23c4bf28614e76303939ca88b1b7431c544381ce03ac2d050dfa2ba437c11391f6a883171c28f543f8dde4842a1ec45d07a93dde3b18f76a8770bac124543985d20a72a1bd43704ea09bc1318fdaa86f50dc12a8267202150de7fa825b1fc9422e2e28520a0571dd42d9889ea047373c81490890c8a428a6e7cdcf204618f48154dcf8c8218fc8454dcd9b9a373aa1ac217043231e26e6c67b0d021a0c6e64b2780762c9a6e7d4351bb219e46e754358cea19fc6f1543399a60d8c6455347a68e02eaa18c2ef0e0547260eb8387239150be2c09342a85b07640ce4f5586823d5280ac345202950ae01d8235045e1b7c318542984120b94124542781ca45a40aa50ffa16e00ec052881283ab03b40ea4039807243faa12c4b507961082a11c2312372508618a80450669507e1e292328d471b44351541d8db60b0aa0dc461243150660728158a82f0bb41274c3583b6056a2e9c5d3186a167a4f3cd0313ce489aa0ac795083a19b2a09d2250052043419a53a1862a4e8498b54118cfa1b0ca07c77326161d1c3a282b6a81b04842c2851c9647049c89d4a79964629f42b18a78a8172fac5fe856515092c8e2b4856717c12a465918a90a5971dfc96554098da62e12a03c765066550161d683bca807171424c54018c0e19929ffc9f50de21aba9fec4690b3d4f9617383b2a5eb13ec2a751af8732227a460c5f7115223049f2861c956b2ad431051a98f660e646fc41bb83761f3a8c7c0c72351449e8a0824ca16f08041244efd89524762600c49f0a5247624e8c0d500ae077c8d7499b80ea0b9405d4299894a0f0c205421185320a5410886ae932b07248c743df877e141c1ef46a38c021ac2297c5b9216d0d961b2837113350dce303922c86cb0d9450883730a5e163c48d452f8a5e0d964cd86a306ca1a8c1b993f1132a02cc05785db1382288c0af80af014207e42de89d11092220c97a858313fd26561b7899493a3016c02c835706ba0e843b5831d0b4227440c4837e8d4724cc52d858f06e74fc4511805900ae0dcc0c386a3180224cc2af8e4c9803449c50846a380b2015c0c386a3123615a472646a380b2015c0c3855d1c9a24ca1b9c6a31336) (ReplayFast.packedGroup 6 0x3b4443088630e26031c4138879099a133c236896d0bbe3b540e984b72466266c34d92c31d89097e5258ed902f210ec76583bf04be07342558e030816219444882cf1d8e110c88091ad1da63b043cc83b51d920954761834f1cd21db42a08ed50396173a167ced909560734068817908763b2c1df840b10c621e426181cf14ae1c4c063918f1da6133c4b685dd0bbe07e476a859b0b2606f20e6c523039a3af412fc1cf04bd073629481cc84bf03440bc91ed02ad07362218ed2800f001c769818500cf09d4763910104de3b02003c007080e155433784c30889001e00a80d100ae127c02a803d04be00141e18ecf000e019c25c863d0c82102476182ed237602ec75e81bf03a6074476a8ec90bbe0b3c76381cd10221e840b5888f0ad918f624f8684800f00f424f8ed90c7a001c342c23f0a52457c75e400784ea3b1c12f800701a22194406826304de204c8af8ec31d82057c75e914f0a520cec09f425f84be3b6413a863d25821c3c763886711721e84131826f0d0a3b0c7608613229e08049d6425f81a2127c033840d0816190429185290a4a3b0c75e8ed505da073c0bc84bf267d019e00a80d100ae127c4328863101a21e403381cd1d8e097c53c41cd81a2015c17192f121a602ec8dd8ed51d92073475e92cf06862652033c865111a034425f8ed50a4a177c3d080670ad92abe1da8ec894f3031c38c84ce84bf177c76a81d301760bb412f8ec294af09d42218ed6949711047684a4384e638fa518c2631dad283e199913b141b011409645458d961b245ee45398ace15a46b045318a7214c43b6453f8a7e15148a049f998322ffc2b18bec93e727cc15382a11dc127ce76d82a51eb1278653c940a93a7013456849c7a37e49aa0c7c5bd031d27162e4848e92db25a479c84751da125a623c846f1d9d25963bd877f12c7080411a449380da124a4b0c0490809257e43b886d0821235619d88d492b3011c099494d828a061a3acc7590ebe0d724a4d30526060b1a4a1c19926dd24ee3779400926f458c00180070815225e44b8fe504f239ba44bc26d04de3a3a132cf6b1f250136557804d1659096612c82651cf503ce079819c80f7225c49d807b126e250a4a2c5ab1571250e44b893b00f639ca49dc89704d609c412c8e7e926f097c737489b8d9e473437987368eab049c3aa484387e6522241cc3f328891d562e38c54802b226c4b48015024225b200ac8391dda28c445b89691ce220e44e9889b002a19bc421896d0fb244f407c8949126e250c0fa893b12921dc447c881b12b21d544f0493b8ee225844b287b90ac637e43e6893a928725a444d8843227a24dc41c894923ee08544b680f9146222dc73889d3002a003400f82f3046625344af894512c2283c4a1896292bf44f473889c5141e250c4e3494da8fe44f44f98a0f128628324a2c0150ee24e2241cca3112d220e47b7947f034639c4502889b002a210c4b691f7227a03e4507895f126e250c34189f892871dc42768559261e16cc2d88944926f39c44a68943072e24da507c31509ee42f49d0495f802a1a0c5074839801a007c421883912bd28f603b807523a528e62d68b90940b1ecc3d889ca93d327a42ac8563140927a64f2855d13d128c62dd889b03ea1ee2517c4c70bcd27661cd807d020a06b24eac4ed0ab2142a4c6c6dd131925b689d884292bf08cc8fb494d9ce20e7c1cc883912bd25264a485b30b6a16bc4ea896d13d125264a485b10b5625144b6894c93af1ae44949326931b17141fe93c2930f0fdc5dd489b913625a64cf8371002924b6006801f046922de4eb896917b9226e42191f7003e20e40068233108644ec45b889b0fb21b5c92c48b78152027c00e800d037207e42df812c913700543418375125920e641c8014908739c400a857310733bb47b788390d0628ba41cc681002920ae360827524ed005600a8a5e8f7302b4054807700e64e2a00ac015015a008433787b914761082249c2d509251f4e956877525011eb615382a51e391cae36a89288c7f01dc03a9352887f1d943b48662872749dc13f92c9105509462c787930f59062e0388075058a01c40068075003e1b7c11a82c080f7099413b82711fb5005613c807b002a19bc0c58a5f0f264a720c5c66f1d3a18fa03dc015031619bc96a807b0316005433792d504a20bcca3f877b001a007c03986d716ae287439583d7042a3bb41178e9d236a0c545258973139e0cd4360927701f220bc3e790bd110616a428984eb0a1a27f2128c25100f62874776947f001a01d400f822f253e39c452589cf12e609fc13a8e9286ef1f649444251813e0034409815f0c760cec309801f00f61c2450e8685116e210c776822f06520dda03dd47f015a02ac3814015831619bc128807b002a007c6429181087d0056a3f80ad015602a400a809f0ae63bb49a387030ccd01ee1c9807500e619bc193807b072118fe98a8a528727027c006866f07251636738857284a319bc128809f001a0e4e40992b514bd09462c68251015602a403a80730cde3b7403dc07b0eca0e4a2c6c2510156007c3378249087f02ac054807500e620e476e43479c8a0d1c72082a11c8d0d1e15282a71ce5094621f818a80f702ac0c5947f015a1c1c00f82510c7e0d1c320807a887f01c403a8c850ae61b7c162418b8b1a1f4c21f8a310cea28f405680ab0152)))) (q (q (ReplayFast.packedGroup 6 0xf7639883dd158d1cc62b18ac48e4f0dc454946eda1fa176a355c7630ed60d6a343c0b5049508de3bc87930faa3a7489c823706b60ef4734922303a90e0e18786bd073a087c1c1827f27260684197465f873e1b3403e85b51311195635d8d4a8c7f0fc4845456d87ee14743b3917e8a8f1b7c31b45318fb24962291c9a31dcd126e27683db0b621422207c1df0bb5102e36a828f0d69102623091f08783089c09483368727520c2d985af1ad10dee3708fdc869f1da43b0835885af1b1c37385f9072505be726816b02e205ba16ac36527e24c62167c2ef25e503360668041012a45bc2e4924706110a9e1679041054e3fd2167c2ab054a3fb212fc2df229e0804981830928462d5c024913b045d06fe1e092d682b71b84062c5bb093101be37e870509721ad2027c6d32421000600080d70a61001e0bd81568003148c0038e3f1d8e197c76b800100de3b442058ec305be1954027406f9d8e000432f842b1dad000612f865f00de151c76c8001037e016c16f9321268e46648d2863f257601cc03b8ec51d7e3b3c34e89cb06f62aba037c0011d9a1ff40df8ed102b63b3c0378ec500ea46948cc8ec300b23af40038e3f069e03143f1406f800e38fc1678ecd0ffa001c71f8ed102b63b3c8b5886110da000432f8ed7037e15b40378ed880a7207c02941fb85ba103a0adc001037e01dc8cc825e80033b34355825f03f60c0c3e6865f0ffa126c05c80b3015a3b5c0038e3f037e25243298ed900023b448d884ad1daa3b3c3438409048a0b541da8ec51d920b5c34e86ed10aa056a343d429229e0b1a000c1fb000e38fc4138ed50002203476241fb8cbe02e476b8309000e38fc2058ec303f64c0c8a7868728451aae32f80b91dae001c71f86ab23d20c2439987310e5e496413682611d823b0c118894b26051aae0038e3f0d560afc0fd46ab9c0647ca342c2bf23e519861da83568cbf001c34245cfa282092a01ec03d102510260e481cb0811013e9818ec10cbe12f402782711dad013e02785ce8cbf035c0df93208c8b180431b45478a8e3b1c76b8441148515b617686532641151e76b85470ca63b0c22087a08a8f12cc76b87270aa1056e16f91930491036e06d815a8a7f1aaca1c45319d8e148e139856c88af11ac2dd85a0884b0e3414e44118cb619843b64143828643ec14c42d9864203b41a8838c8417196432f40c585b22aba027c4111c0614fc76a820b041a14c476c82091d8a0b5c03684a3018a10942188ecb1c7e013c27b91410a8e3af496e81c922b2462a208c02708425094206849b09763b3c76c8ed508223b0c1048ec50d3a148c2178431084a3b4c71f8ecb25be177c1e0895f08ad148e1008ec11dae001c1388e3e882312ec76a849b146210bc21884251da638fc76592df0bbe0f0422b887704ae21b4760841104061a7476242d581ae2034184415b85c645e2000c00103962aba000c4ab05ae01b443280010c8a1fe2000c06d05ae12ac4328055018a200441088030ff621ac3f481bf10ea167411f80011d7a148c8c682d502be3b0c46a815a90cb015406288030ff621ac3f481bf0c7621d42ce823f00023af4291918d02be055c0ad832101e209b485e8ec122764dfa413c2df0612127c25b87fd1d9e45ac4338893101a3b1416b869d0dd9203615a81fa8ffb18ec0038e3f08161fe616a8ec28817001c3d040038006102a12fcec304be1e861308e3e818b03142b641bf8ada06fc16745cf8caa092a0dfc5cf000e38fc0b381be8c7b20443fd823e837f02d471f81bf25fa07ea0dfc1bf0b9f073c75e41bf8d0a3b5c3298ed90caa3b3425585cf037e18f22e7ce3f016a092410081fa837f3b34295863b037e0cec2e7468584f238fa31ec1d31da9173e0a088110ff61676295823e8adb001c71f440f856a0c22206c4bd08410f0e0ed815c85a3071c16842d5a60607ee1368ec0839b035c8dd406787861032003c0671d9a097c0e68ed71c0609bc13a8ec11d8e00ec1009303229e144400393ad057e3b4421a8ee680cf019c12f81fb039a3b5c00a805704de09d47608ec700764c0c8a7866106b6105c8df4067839a3b5c0bc806684bf3b0c51881cd81a210c476681cd0ada3b64764825f1d8e10ec17191e908863b2c769859d1d860d042e791ad1d7a14a40e3854110221fec20791d909360b522e7c05706ae073c0bc915f001a003c9788a1702ad167639486531d5a252489c86df0d3115b61da825f1d8d07ee2b68ed708623b340fd83b51d8d15b61da82751d8d1506294816b0281133638987f888133af41a88ec886f303bc94d42d58c76190438287291dad0b4603682d50ff90b3e1308ec285030f1c966425f83f6096c76142538ff647620fdc1cd1db20bb432992fd04ce3b020e6c1cd0dca097c75e82cf1d8e094c0af825b1d860b4425580d108763b2c8ec886110ca218c413880d10f2102419d834328523b2476281d105d645441248ec103f60a841bc82808813015c09f8141259e06fc0e381c900e63b2476a82eb13a202ec76884b712d2463a167c1cd095610ec76591d910ca2034167815f08120d0c557440982820d3e0e38aae859f10ec76584ab039a110c76991d910ca20348808ec1059e167419d83b51d9205ac0e38140859f0954761425381a2204c068843b1d9607342558057002600ec76082531d86110c769844123b2) (ReplayFast.packedGroup 6 0x14428adc60121960ba28acc399072a2caa855c7b31a2d3fc66c78dc71b5a155c6c24feba2b6403a7cac28f11f92cee2ac8b3a96b342ac5ac85af1a6d3cae02d80290496092427f90bc841744fc27f820a9e4b1a2496a4f2389724fe216cc07728524c143cb91bf26b2383416c819b09fe03da77ac07527310e160eb838501e535c68e081f3059d18867f58ef5054a3fc223bc47708de188232acd712442195277fc02b1dfd270e1a289c29b670d147ca4cb78f5a2aa2656cdb30b6616c45ad4aa99e463cac3898f24953f0e7c5e04a9d953a32b45548559153d32b62ad8567196d2a7654e8ca30ac232b282ec4f109fe04b2266c4a309991eb63d680008e2342a4388905ca29736242b28dca821302b423385a30b4a478c3b386b6817f00c405f82a501c303840d08108a26f0f9476944a5894a469c14c483d8b620f6c41e886ca2471d943b486649a83448c6a086cd1809448e36586c917b5230e4618c050d82375231fc5850c7d44462c292949e631dcc3618a4a9e5b131c39049d3883a3ce235fc6bb0d7e311a386c6bb191103fe02689d316da03fc62d470b8e1a3cb43858f30a1931e6486450db8016005c02b93eea1a709f49ce50cb8df648424f8d2eb13e143262a790bf8d560bac76450bb98762d3c0828ceea15716b42da8b7aa1172db42d78d6aa08316ac590503d8d86311a7fac769064227c27f6cdc70aca36127f3c147123d3f76692810516b53f066f586bd1bb52b0655d86c315813e4e3b2854e91130dac655432f91120cba4c8c991072a0e745a54c2d873a0e64616442988523e4c5904f99a85a16927c9c429073230ba736c7871971047e3c68cd6821f043c08f80289abb036473642db83960b6a2fecd5d0bf925263ca89488b3b12a42ce4f6b88ba52127acc6c124ed174e2db85d28ad71b3c9ff44a5894a15aa753c5851d4d26263ec89889eaf1b8429648278f2a209a7a7c03b2371001e0e78006807305d401c4f478606507279fc175284d3ce62ba944c9dfb149477e499b80b6266a69ec79d1a793c0636d93449dff16e48d1496d836e25b2777c6d123d520d6367943e8adf13bc2b74021804220d2770c05727ad3b6619092b29daf1b3c9454ed58d7a3cfa4bec6bd12f929162d98a44930316c44c042a386520a8a769c5bb25c524163bf92e48b9b0c7c482413d8b9a04f23adc7d90eb53b4635786b5097a4e5a767c0cb1f9506c606581b09d9b011489b4ecb825604bc0239292819b0af406642db85b60e92764c76326e1252e26a86d70dea106c4a54ec78b821b7426b8f4e92e31f544b8424f85d6093a70ec5ad07b6158c70e411b8b8e046c762c58524d128be2d68a2e9d8717d456d86711bf621b2760c6db23f117f62fe800891f7163c47d4ebf8dba0ff49da87f70ece1814a2090cb222117f637090c887c317d42fe83e09d7b0d3c31b4eb184964c0c30286329d5b1f6418386d70d2651a2755c77b265d1bb60e986ec9d4f047c1fc851c9d4b4c141c548778d8a21da742c5ff26c23a143314ea18d2a28ea742c2ed1d093a463ba930e9d0b12fc38147fd8eea1ff273ec5f50c9139e63bd8eb09cdb12cc16742598efa096240ec68f103939a627889b72355398e3638f469caf379c6f786e71bd9394e2dd86dd08ba0fb424b4e4d8f2a153a723d413023a44ea0c7c5d9031d39161cf807d0b6a42fc1594e438c0e182c14e4e4187e645fa01fc461207a13fc0968047007e3f0a71fcd5f0ace2b72174c6b50d5e0ba438249f38b8a1462155c2ab13e63b7a70fd21b26d915fe3c8857e9c2f19e48914e03861e0e54197475789da1d5c95645cf86b60d7417585ce92e325c41994dcf862a49ea6aec6d3219135562d78b069a970e9c18e925c8c8b1b443224c55829a452c41091bf274530365f68c0d0bba27e2606c55717e615942ab9307225229ea5eed3a123ed2eb620487672835114e2ae845297230d3c3324adb8aae126a48bc65d23a5235648b88d4959f14dc0ea4aa386ea1a041b58aa2958b0dbc5d647238fb21c8a55cc76906420c7c4d187f692a30e7c1cc8bcc894f1dd44a841bf894e06fa557cea708e63a92549cee31f310aae03c89f31eae0aac7b84a798022008c0964a57824604446394a4b8f6646ba521c69326e528c613f8654944b03ac70b437d8d3e28941be4a178daa2e124e5c315259630324cac4150f3213bc3be83f9084e46fca438b53228200a24c4c6db019125b60658969807e024a4afc4ff09fa433a4a4c57d236d245e131889691ab225c13082551cf122e636989169127158c30b48918c1e1022447c023001e08ca08bc1170c392236921863490ef131c38d47d78db21f5c85d42598fae4a8a12bc259207e3ff412b8eba84b3096474882711fcd0ec60a4831d076121d63ec86db06061cfa379c6f323ad21b61ed8dfc90d717fc344923890cf50848fb4865862a0ccc935822702a200a242ac7490e8a16cc98748278c12107c3314821808a00ec0c3481f805204349d6480d862a2d4a401c41d26c120063bf831523ee44ec1de8359008a14423fec5b302024c3a3d0ce1f0f42159c2b48d54854f01dc25b92ee85430a9c7808ef705423bfa3fcc7c907791e8670f87a11b211f8e26b90da8f43387c2b28d5c8e671ccc786816d1cc91cce0b181671cad1cc66d58da51b5e44246d843dd87ba2b94567855715b5)) (q (ReplayFast.packedGroup 6 0x42fc16c835a806b00ec8af81c5040223d489f930d1cb2110401a8f8f1efa04f47cb40358402071489f930526fa00ec47a93ad0c26092c165833b1cb2110c218844100ce06fc7c18f811f0a3c2c7b88f7f1f16416401a83bf0a0e0f8c42f885d10a221e416d83a31f0e3d2424584cb01360e920dfc1c5040223d489f8431088206fc7cf813d1f4d06fe22181c526fa080447a913f260a00ec9d686130676110403382f91f663eb47cd8f731e1a0efc283803507c6217c42c885110ae0b6c1d18faf1e9a122c0df859b1f51122e23681b10b3601fa17cc8f5088607149be803b04024eb489f93050c260cec033849f018e04f47898fb91f3a3dec01a83bf0a0e0f8c42f885d10a221e41d184cb1ea611b423c81b11dd504f6063820104960b2c9be8713027a21ec3f082f9053e45aa0e2c03b04021a240e2848a88a71e14229449380ee04fc723448d87320e22245c8f500ae00ec10091d50d1208d412480ab23de097c05c80b522a250a4913914f077a03048e087db03d6176c3b582d981e61682152c4f528190a663b680e189fe038212fc94909f236da11fcfb51f5e3e1c1058fbc83a73e3c7be8f9104163e5a070c4fd005100c601880e0834300ec11a85ff285504fe1e892ca80ff3b8c5498ee508f23ea202ac0550999019e8ea843b00ce005421a803b0402015c8f7813f1cb24df4986913f0e7209446e683e9134646fc47a807f06b504fe0e983f3047e10ec09f81d300ae0804033801500ca47bc3cb803b084e06841f491bf1c8e08bc317865912ca3c8c1ad82cf0df20ed416291b52871074e01d813f0402071647a93ac83431e5c10092d50cc608d43048e46827f109c21d820104920bb421f813f02cb00ec47a80c0827f109c100843b00ae09241768067002a18a41f989a30cc647bc0328201007601fc086810b045e25a409f407f887601fc9db40c18402479203fc20100ae00ec03f823507e618bc31480c112ca06c409f8f231cb24c14162413f840200ec11a862f2852453c162407f8182109c100803b04524eb403f40c1a30a44ec01d896522a21442033c43500760304033915f1f6101fe19a824926fa0bb421f406791ea097c17690b70ae6097c17690b7040200ec02b83e90c5e019c03a81d280cf080412f913f0c7605940e2842711ea030409f849f053201cc03891ef1e223eac7c48f791ea23ba403380c700620a940d0807f10c10a66317825f05da42dc100803b00ae3fd41f482ed1e55097e0b281c5018223d421c84350076259410080570e72097c2919305049602ac0528813275a094431483f70d46268c81381451f6e3eac7c48fbf1ef21a743898de91b4e15646bf425f82ca23d4100942921fe4df4213843f00760cd411782350c5e0fcc162823f83d644d2105c7131fe10716100803b078a071411f942904924df405c820b23725184235848d09160b12105c3c5041508fe1e288f5040200ec2919305049602e49d6820b87e61a8c23541c5878a00ec02b820126f201dc4b282ed216e46fc105416591ea080401d805701a6453c16f825f275a0afc1f48a51007610e40608165229e23d41009101275a0fdc1f983e901a6097c98185230cb2094415e842712ca015c0fa83b522be1aac7748fab25c2393423989e913b905968af8fb6827f00ec8af8fa4827b128c38984ce818323d421c8427086a080402b8137018250a48a7824921fe45449be90b905da057c726813d21223cdc84e9057208641bc06f84a3018e071c1a18492827b1ce431d8051027e127c0b281c50a5208fc43182991e523cbc09e8f34853351dca359081209e1c4c872836b1b5907167a0920520f5059624f881110161fec0e28529047d04fe79e90a720ee42bc294946b095618f2060c8f50872109c21a803b12ca080402b833b01823cf4853909102ca14a4a3b93ad10220fa431783f30ff60a6484f807726f23fd416c820b25aa1a8c9d3824a81830cec47a8439084e080401d805701823964982824b261a44fc05580a50172204c0af93ad07d20fcc35189a308d6037409f909d20ae410c83784a3018e0b460e38492827f0b4409f813b0a52071c83d42d1893e0144408880b0ff607142948299208a416c09e9072838b0144831904720f604f606382d0818310e402b863b048e030424f813d10221fec850859d047e14a485880d1054d04f62918659067623d421c803b12ca080402b813d23aa057c9d681c528ee14a47918fd6838b3c8c78b413da2c2057c8ea40c18a461964123863b067623d421c8427007625941008057212a3cdc0688165275a0fa431781c51e463f3c52881c122c2204443e87fb2112127435a80df212a059402b813d0a4e0302528c07703a73fd4795413d81be42540b280570d6a422409e80c1a13212fc52881d3232245a40608f0294a343aca238f030e12294209ec16502793c8e1f48073134603d497041c587e60fa40b28797026e01d47918ff513464b84844835b01ea12748f18fcf038a4264293813d8bbe04f28b5d13b230945a6850904320de422424e8492a143127c85045238f2e23d421c842700764b54291866323721f3437087670c12146c20250a1847e019c29490a09e9f05d4072916902ad148e2918573840200ec9d64523a5aa17fc21386308a2346147a7820100ae14443fc88f524e244ec19a857326fa0c6c29145118076) (q (ReplayFast.packedGroup 6 0x25247ef878114b61d661b5893d134a26c42d7856321991cc605080af03f1006e059801b0daa1b84235472d83d624cc1ba8a5a8e330dac3d045ef801600642f7822e8bbf4a3c00445c38daa1ac2298c6d90a61149e38c892e84b31f6c2e185df0606096425085ef0955096627186db04b2149a2efc5c309c6177c2df85278b8217b4293471986d6244a2efc5c303ea1c644bb85c30fb6002c00c877f24b21f5c75582330bbe1cbc255463d8c7a0cda2efc4e300ba015c00d800b1cc2177a38cc7db00160064396871923ed1cb602d80570016006411781f10e5a235400581f5002e04ac00c822f00b6015c349872f12b647ec4b38e5104c23c62396c00b003208bc25545ef801600649098eb28b871fec398872d0fb602c4050805b00ae002c00c81f50b860c242558e27046608bc31585ee8b871d6400b800b0fc248742df85c3025a243c3de913b10111f8602d80570016006436f87e10956389c11a93dd0d311d6602d80590eb11f869f680b30162017402d80570daa0afc38188d527b61a62398c1f51266016402d87fb06ae1f840fa8731033e015c40493dd04521a64405c3b51c4d202600c800b2426016402b8017025608d40b786df0bda48723fdc1f50e5a1e823f0c1f50e5a1ef6255805b00b219843d047a7925e0dc448847a1937a0dd448947318162028418484ab0e6202c405083090fb6002c00c8233045e17be92c805d00b6015c713862d0bda17bc223473181620284184805b00ae002c00c8e270e6212ae255826126bd1cc631582328e5b0dac0fa8369125d1c6675582328e1f162489c44cb84e6132a32cc21511a5194e36c86d70a4e1cb45eb463d8ed64d0a31dc5b924e917ee3b5851e8bbf017402b89388b3b10dc31b457389d22f7a2b6c08f0dc20b222a0c6c91c39149e02e8057089a1a4c5ef45238b0a0484703451d80ba01642be93b28a230c5c550450780ba016c02c8ec924d9133e0939331288113362bd858906c9132e12d8e888957015c9af82550947096c73944a18db6496224ec34306823db2245cdb3203511de80a8f8d06823d9a236c6bb0dce1c6a1f0c5fb07c110fe1348e8a87c717d4338861a87bf1e143c389a887bb0e5c1cc8b12877f40041308e9487471da43b2876b0cd2251c21f42db8b0a0a9695287690eca1dac090913b22561df428e8e07054a02ac49f934f064e061c21d84270cd10a96952876b05b60a9217ccbb3073e2cba152cea728260f9c15242db86324a9216cc6dd07fa171444a423f8d2a0fdc2c187a70f921f2c94b423b8dce11dc38d41c78ec21d8c2c1924c838316142b641bf8c0a080431941a98f7a2fbc2ac8be08287158c5d04141a3c60a9c35740c79b6a09fc67b406ba8e251ca033c70f0e32419202ac073277900164198f58800724dc0028002806b23d401a40518a56050a01ac20100aa44fc982937d0076092c0528813275a1a8c0af82cb017202d419d930d1cb200d409b8067042a08ec02f913b03d64aec11786ab037e120c3fc91c1088607d428e866f088210c434a82c5219201e489a85db08da123c228806b035206240e080511b5d01ae11f806b018e42b4849908503923bf487d8540818f050482590671e8a41fc84d806d018e037c0e38529093e458a0a0c5270bbe31741b88d9080d704dc16c8713209a01ac0a088110ff60b6c2ef81ab1b190b6e8288c0120a90b6616c9075211e420c79d920507be216c40442d98392149c0a08809101e216c42882db1e6641ac1ef906c847f08fc72b8d3d0f4623ac412827b0e264234852852b0e6108fe854906520fa3d0c82490b3018e037c25082d0835334447f889910352395c6458d85172e04147a141a99a7a1e8c4728817047e1efc0d48b98847f361c5cc8a451919082e3b987751ae5074e3c28e6c838b16042df85208343493c94641658f420f72035c5290a4e415202ac201007601543448235018201ac18a90fe80d700ec02a868901821dac100823524e246e43298431088200d409b8067103a110c34693ad2852453c1249151016a02e41658949281a1fe416281f503d6176c07991351e9611b40b2805180a214a47f8852720aa423c389909a80a301440d0852b214a3f54859806b20c106868468fcd212e414c035c06b0999059665c836b1b61015603382010076015c0d08335062a092405582ed038900d603382010076015c8ea803500aa05d40b281a1066a49c40778315049224fca0980b505da209c0ae416582ea080401d805726fa092c0a293ad0156490c0b2405591ea00d402a937d04024c3403381bfa762059689d942a80ab00d403382010076015c0d08165037e015412480ab11ea0cd40e2c43f082e48920dfc20100ce00d40d091510696026a0b2c20100ce00d40d082ed216e0c5404dc8f5066901563cb813c806b026c3b280350d26059201ac201038a092c05c80350bba02d49be809b0f32176c3c9876323de0b2c19d913f261a4c1472c844308621104033803b12ca1a64315929303a608fc0e5820b037e01b48e085110b420b140d8846d00aa3ecc7d68f9f1f360b6c77e87fb10a501562ef8fb900aa3e82105cf830bbe3e1204dd1ef006a08040e2824b26fa110c218809b0bba02e405a90c90bb506fe7b98f7b04163dd204dd1d5038a47bc04d413d862a0d6a04dc201261a092c05a930526fa39640f592bb2382) (ReplayFast.packedGroup 6 0x2ea197c4ed020a0cbc285496596c616cc5ba495f862a44ec4aec685066513e627c887e92b7039c0964291901e0a42495c1d122a607e2460c6bd1181175e23486ae8b8317042eb45df8df21bec05d45c78df24d4425a921088f31dcc4d0446f9d821df42e385de85831e24160407f89de21fa00bc07f02ce005c495846f08f2392a4a9c04923f901460e480df00a105060fb80ba8017002c0a0494780163bd202ac00b00a90a66005829881c3002c07041a180160682249c00b0925097e005825e927b002c6b8493980163b32087c00b021d04260058108926f002c7684933801627c2497c00b1fe9246e0058c54922f002c6ae49138016391a488c00b1d7d243e0058994911b002c44648e380162ae246bc00b12bd207e005881e854f002c153486580162192469c00b144922560058c7290ff002c63a487d8016295a43dc00b13951bce00586f290f3002c8b3428180160a0206dc00b01b50b3e00582ce90df002c4e3486380165202430c00b25c1217e0058c9a90bb002c921485b80164f3a148c00b0521216600593d290a7002c4f348518016504a0c8c00b0321078600581e0907b002c925482780164de2412c00b272920760059290902f002c6e7480f8016340a404c00b24491fee00589ba8fe3002c8df47e1801625ea3aec00b0eb91ef600589a28f5f002c80e47a780164692010c00b00411e8600592d28f13002c8c8475980164852398c00b23c51cb600591188e33002c87646858016238a32ec00b219d194e00590d08177002c05d44e580161392014c00b005113d600584f48bdf002c85c45e7917a22c22f0c1d506b5175e37092588a8313b42ac92448a5b1dfc94745278bea1e242eb452384e63a0a28ec6e11709141e2d883db0a821d1c3a489531bf913862e49408800b249c00288ac870f03e443f419b89da25f2042c00b2836066c92984610d9e0e1c48b86b323c6138404287f0841f0a3c107840a86a70d4c1c3941a899b12fc8e243538da6118420486b30c0e0d4a1efd25327361d9c2dd8461081247242d14379801603849fe802886cb1db416ac00b0cb90a962dd890082d321b46fd849a815f235c43b40a187d627ca02bc00b024648c2017c24510dd006e072815680330de40ab4017955e3922005c01b002e002c00c858912e10066005801b03ea015a005c01b0faa002c9f884cd2249002e00d802f0b96005c005833912e20ccc87c858f0b061dac8f091ff0372168200bc0170036006402bc4cd0a0d006600b801b02d227041b48932802f006c0fa930706ca006c2c7801b03ea288c00b82150faa439c40c8e07054a19bc07c8057003227fc51f8a33255a17d441e888513be22a49f4852c80af1a5400d401980364c1c50a40178036155400b8a23005e172c96d82d500320a9489640198aaa006c01785cb25b61f54892876505aa0cd451180af014224cc2b2855f03f2049c4f140178aaa006c3ea8017001600640fa87af224a1d8c3b2878f03e2147419a812d0b7e4a8492c862d04660f7c15f93f5126610cc00d85552272015c1b489b88a3b155400d81f50a0f44e44bb44ab93863d547ad42598e8a1d343f3417189da3a420b5c2290dbe3f4a059c6dd00b102c636980598b82496a02bc05900ae05c40b58e5f1cd61c4c732405d8ed63e4a00dc0b100ba24bc00d85ee8163006c02e871880b710f4787401b80ba02c402d80591d924fb4482801b14220dd448d401b94b602c49ee913b00ba006c12c8a230aba03e405780a1147e362c98d88e511024ab44ff85c703f1017605882591446148c02e85550fc244ec9b393dd01f2296c9fd89ff147e362c7d192ac80bb296c12c80b10a460174398851d1446158c1b589a480bb02c402b8523003616a412c8a2300ba016c05993f723ee4d9c1da87811c4e19bc2dd8a5b0f4623b444e85e70986111c3168bde8167296c0588e0701f2016429181eb003616a412c8a2300ba02cc9c285cb0bc22264440836b134a142c275874912921d62059c05d00ae0dac4d289a9255a221c44088ed113202cc4ae85e68163096400d80af014202c40af933a816309649f8836526ee1e9c02c857d03d6436a00dc259003602c49f8937706c902c6058801b0a4612ac28385270036148c25580b10a0e17be1b487a08a0f47dc9ee85070d3112ae00d80b10efa016c02b800b0032389c46a8685046502c600d83f701621f6434991310dae49642f740b184b2006c1fb89870ca602c405780a10016006418484ab045e148c26781f88ca74da41b245fb8bf60cda2b9c12724761daca2045078d260f7e3ec800b003217bc25082328037016c00d805907721fea059c3df0f45006e12c80a1015e1cb40fc80b300b6015c00b800b0032141c90985ef0f9e15cc713862b04661284370801b09d22f7c0c09271066a1dac7cc45738032002c90980b101421ef415f81810ca60c22283c2590a0e0284057872d03f202cc02d8057095623544048e790606203c19c925903021b842b9480f84b2141c1b2480981620284184872f24b20d923fdc3570fc327041b58a5a8faf09b41308fe28f7b02c4050800b23e60eec15f83091d5647f2398c9fb1405141e396805d00b2005c0058731270a04b42838977066a017402c89aa8e631cb412c87bd0e62147602d80591d9214723dec259015e13dc2e5872d1446028402c81f90afa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfec00a83e90fe2091414c41e1805604ac52d88150bfe1e5c3ce866f1dde18d40f08591089e104601d8813006a4b1c33241e1825600ac0f0834b8cde17fc31a8eef0f2e0054031803526c2199420d8417286227020f0c02b0cde17fc3188eef0256296c3cb844908360784332897b28620b8c3fc41e194b619bc224802b0bfe18c436f80150ef604ac40a834b08223bbc75c82470836113c3e68b3903c217ac95d84fe869700ac33785ff0c621b7c123812b06962dd240ac5ff0f2e0054337841d26c209144f887bd102a3a144ab49f193e218d24e5c77b002a19bc31887cd13952dd63fc81f30611296e337802b095e04ac59c80d8895f12bc25992d481b303642744a2389c621d2095c12b00561b5c433913b23ee08940ad810d1446296a56bc8311109296e33d837515e5288e89d86d710ce47dc112815b01ca3ab43cb894b14460ebc09e412b8256280e0fa8e38922716e45dd48158ef6180481344258ac61564694412b8cde00ac36b812b002a4ed456b8b7484234c1489f86b082b70054337881482571e74015812b16ea1b5c00a866f1d5a219c89d91f7044a296c0ad82110b22109440ac7bd10ba18c2212c7d9002a19bc01280e5102a280c1ab4211a3ee219c36b80150cde244c21283e90fed056e8fb822510ce3ab4337801511c61b5c3cc8bdd02b60844409865d0f7a280c20a8448902b20542068734975705442e74b05849644fc5824b998c0a092c1a74b918afa51e2515c24b227e28aa0a4c3af02912dd60958b618cf617461b88c82884b00543378ab9028a2172095c7970cde00ac00a88e30ef617fc36b8ee707f628740958225053104ae015812b0dae252c75681bf83c6288a095c66f005617fc37b86d71dce252c3ce812b002a238c7568a231f960ebc0df86d727c621d418192eb0dde174421282c4837f1b5c77383fb143a1e5c11781bf06b12a4e670855d19c51bde3cb86f7048e1992488c427006a4d823b7cd6b0aba357a29dd01f0ac62eaa17ec2fd16c104ae72086030ec219bc41c8b39002a238c36b812b0cba056e89d80e5152504ae5ba8e410ec21d9c33783f309b220e459c801511c61dec2e7812b0a76113c8bb815b164d14ee29d859082571b5c00a866f05b22444095453b9c82180c3b087670ef6054429d8ee10edd2dd672086030ec21d9c33783f309b220e400a877b16ea113c01a89a11dc12dd6720866f10722ce436b8015157215f472086050c06136459c83f3028a05f4014876f008218e6a1284908257039409580450c712cbe7ec82c495af47dc89d81150cb92ae63b48ab88c73005433786390c66100c42e4acf81f2129a108c359049644fc17f821095731d845494913844a244a557c0150cde2a869f18875122e120a549c35d06b606fc9864a5ba61a44fc981821094af18140874a45a22e3852512c043006e113a50ac035089528462d585ad1a3d28261ce81051d2126f62b4855d15ad26962c2927d134a4a4a4cdcadf0ac62b2242dc46901c2169a39cc31d0e7120062db87ce8e733a945044663804e004c11941d583aa0d5a2e8c4b309ce01522e3c52f096e28fa1b0c5b11ac100ae01582f18d0219ec6e8418f89ee063a108c7d90ff21cda0c6c2110d6500ae4bb802b031a1e5c1d383b10906171c4f5418d831a25dc01581e505e106364bb802b0cde0d841d683af031a1bd41da873886c325dc1b0802b002a11be61b81e50e590d86337897700561bd43cb841b0cc64ec40bc919e831b00540f980ba805725dc337818d137a138c95d91b5074e0c743ec879710ea28444008eb906c207542e8802a831b28543cb89770cde26f48da846f1336216c5128009031a171a42dc0150cde4f8c522885a93371f6443a8a1100122892237c66f12ee28544de899b0fb211bc8da80e725760e9c18e879710ea28445288eb91d963bfc567836094a30c548fb942306b129161d78482944b04bc53c91f710ce08ca4deca25075e25dc71c8483137928fe27885b914673e6407385a4944b25dc51282f189aa139c17886db144528964bb866f10ea38e44dec797002a19bc8fb8867111e508c119889522ca26f2511c7d9002a19bc39694670175171e3ec80150cde1b3c2e386ef0e5a1cda4cdd2bb236a0e9c18e879709aa139c1ac819913350bc6337879705e24e74377893b27c64312178c015140613543cb866f13ce1cb442d824705e21994305829a805700ac90045978146165a50ad13b1c71284636786ef0e69053e3cb814e94070ebc1d689e6829f0d641ad8247029e4cfa4ffc77d09e21db24fdc77d09ea21824f8c0350891279e26a84e70175278e1b88c7a8427084c6b049df85ce390a0a4c14906ad145e28b844889ff13f427f846b279a168a010c013004120562268815102526a618a815701ca0cd228dc12913510ffe2e283ff0a3614641f5810e87ff171427984f5021e0ffc29049dd8f9a1f2c39b49cb9272147a4e3ce3f0ab21584568499d933a364c2b48adc933b15744ce49c38dea1faa4e0c7f106b126f6011831f265526ee2d99040937305344d8c4f71291178618e83a70bc246d24bbc68112ed26ae3668e449353045401447fd89da1ff24d2c3e7021d268e3cb82e105c62e424d0c321277526562d685ab1a3925f63d88dd692f71e5c33293af08361c0a4bbc6831bb525a676c932a92b3409c4ac4967875e) (ReplayFast.packedGroup 6 0x1dc401588df1602222459c81bf0cde513c0d1877f003200545418541045a0e8a580c36b1969277634181bf06d62dea1d1c3a312bb105c404467b8d0619ea2b3cb3b1ab6159c56c486393ba2c041cb8b18811316ec3708499091e02340448459101e218a33ec67d12ba329233ec5630aba328a33bc1bf21e219dc5b48b390cfa259233bcb690cee2d965b285ab0b662dda5b2cd630b5e2d92610c2f30ff1307e8c4880305da2dd260ec10513a9306e6098bb1073e2cb2609c39d07362c52604c5630ab23172600c683180119ee33d8b8a978f00645e34c01837e00645efc37118492dee00c8681198d2da65bd8b690b5e359a5bdc5ab0b662dea5e3c67b19952ecea3a80ba96eb12cc3814b2f87ee44c2586c5630aba35624aec55919611dbe3b7856318251696337816a833306642d285a30ed63eea2d2c1990b49250636d8b2f1e8d20f618b895d24e106fe55781be8ebf1d7c1d142139282084a2f4c78316e9040e0818aaa837f2c342f486d7002a19bc0df8b47249220f4112815b004a20720dfc1bf16c12d1e3b48319063626563de917e86c326541b08d30961b06fc17841ed8db213648ed85c507e231ac24c942503d9266e4cd8b0d07322f1a4cdc39f072e2d1a38bcd7d0ac636fa0b0c16118a517a60df871705e217a45b047178fb219bc36c84d911ba1c5c39a82f109722eca29cc53913352f3e1cf8bce8bd33ab436b877b0fb200543378fd3045a08940ad80250636214419a80e701d617a439a8717097e12e42d345e993ee17a42d34bd786e230820ebc38503ae2eee09a8334976720e41f9916f0921133e09384cf066a2ea61fc83e710112e9e9a69196973b1b5c7054b7fa21a313c2d88c4096c72d8c64c85b119492db665e85ab19512d8e2d685ab192d07763b5831b03b92d766608563195d2cd6199833902462022599c057066d0d9e0ef81db0a9506fe1b381ef16661b5c4a581be937726ec6188397174d2cce1b381eb154700645514b319012015c19a4a25944a16bc2da8c98962f2c5c5b685b116b92c5e2d985b51a4d069e0d38ca50b5e2cca508c36b14210d9e58b8b5707d20fec1b38a1d0032089400a885115370dac1ba8aaa94c7298c54d4a0d86660cd44478a0c962f0dac00c8681199127761cf83991739245e4ee91c1122e1cfa512cb310b5a2cd2434c7b119a10d9e3378a25167a2ce45ab8a1d07ae0fec1178201100621a400c8a11162e2d8c1b38b1c96c716d41b38c3c962f16cc2d88367163528465088c970b6a2cca508c5b30b622cc2434c01910d20dac00c8b7f06e2306c58b8c1d08f64dac2ac8a1090071e54401496596c625946b04a2586d600645d441ff83fe28925d4c68106e2307a5bfc39b073e2c5a5bac7850f0e32ca577c3b903212af62da8abc895f2cbc161416f82de12ba571c0cb05892b4e11284f4959f28fc93e407f8efa01fa566c51b06692ac69e383b2950745d41eb90f906722b3c3d987b11a1928262d98a0894b71d342844a1192fe129c2768105183927ee2d985ab16fd0cbe1ce832e938302d41d58ad2834f16cc0d3419781c2065c90c49bb872a0e6c5e2497b83e6203a20fc77f002a19bc1d1841f101125361f6948889ff4c1427f4923942a4d82488ce150259125604484948d7f1afc644481593762c742d78c4e8d831da42e745f195c616ac56644d395ea1b0454144af97520e5c1cf8c3300122c920f0ca111a6616c46b1416f87360e541ce8bc700122c32095c12b1ace16b4691412b8b5648da015c7b11bd500664e0812b12f6078418a816f025600ac00a866f0f2e12bc2f886d1217a134c00c824511ae17fc3bd801510d60a622f8c02b03c219bc49180150f2e08943bd83150bfe08b414c44af80561e5c0f0831502de04ac00a866f23ee089411688150f921f3436890bd066a21441e692d526c23a141768703095e06042f8481583c200ac33785ff23ee08b4112879702de18c42c5815b122204344a641e1825627040f044d38f2e19bc20e881525aa4d842698ab0803317fc3cb877b26c2199420d801893970eb41ab49c183ea05ba4bdc6830cf625ea0bac1751d9125ee1ba8aee92671a0c33d8c088e4f1cf41ab46fb8dbe24ca16cd4890c720b62051c0b501460c2231cc7610ed21d9c3bd85cf01ca055c05a81db173105be0b7812b0d0619ec6f245eb8fc218e422444ff84960b7c161441181ae0c221a5c37118fd078634183750e4d05be095802b0cde1e5c2ff8a5b02de0fdc777863503c21044015812b14b605bc0f0866f0bfe0fdc31a8eef102a1e5c3bd84490836105c1a5866500321dac19089ca869700ac33785ff02de0fdc31a801514b6112420b824513f608b40958e3903c30fdc337834b0b0a113a0b7c797025600ac33781e107f613fc0b78813084e244405280a725aa4dcc381416f805604ac52d881509fe00540f083fb07d21fc42ff87970ef605bc4b440198f2e4f1ca18801928c505be3cb802b0bfe1dec0f083fb002a0fa412280291c2a44ec015812b14b620543ce84ff0b221e5c2ff877b03c20fec00a83e9048a218401480f11c2a0dc40b78a9689ff00ac2ff866f0f2e13fc33285eb0df607841fd801507d21fc43bd93610cae106c1ae8f7703e61faa2f5c02b025607841fd801507d21fc427f866f0f2e4d842ff8665083650c46f944ff80561e5c2ff877b03c2)) (q (ReplayFast.packedGroup 6 0x191e2fa8647255618720d5ca550b5606ac33d4bd39b022f4c67646a98ec61d841ea46a78dfa0b5435486a7015632ea52acd8714aa360a686cd0d0c2d348e23483d49a430f2c20982e89a3f1b0c3648d509a3b51f41614adb9b9636c46a98adb1b11346e2d4890121e134369858d0c9a331dcc3ba8ac89a1b09646ba4d0789ea2772574ca3d0de61aca560cac10d8a1b2457442b78ee60ada681c6cf1dae1aba670c0250b7211a47cc4a3f88d228fa4c0cdb11b9636242ab898099b32c2c2dd87b90051332e6c385631b9132fe4f489fd1442155c5094295852a31d2659c7a30c2e23944528cb2997b12d435b49819bda354c6c489811bb932ee30686b321ee1c1265ac45f23e132ce33b92e7133532c620a844a994b36e457585651ae528563738dd08cd3383c2d043c7882e0f1c50a86689807452c57f4afb9fda2bea5ecc7b31a0d2f565ec86c70d8a1b0c5ea4bd997b2300c3668d3e97b31b243658bd896b31b1c3658dd88a9b1d943b5854c94cb0e7c1cb8a648a9b38942a64a01a06e096c83149b38da631d24a8cb350442089c59849299252329248bc7d9122d0f761ee89511699244650089b28cb70c543bf89111792196a1b6cb5906da185a655c795112a19b208bc07d022d32a605c80a70611329e1cf807d25b124de30086d1126d329630384f899371b3c39f44f9952a13e401445198a321f3431b46398bfe18e2429caf7002e353214bc2970536029405a80b910a532668a6930307792b367388326931b27cc4c684f4901320245664c97a1aa1aca63fc2551d1931d603786b098e7035c9e24c5d8d661544037860d21ed1ace35886b300ee0b525f1d407203110fe21f902f1cea09747f9443fa01a10fc7f04aa19dda2a82500c25b04c22f8a4d9c9b304e6280262ac48513ed314e629825b04c23a6a629ce8b04e64032627cc4f068a0d047c84c4fa562405a57ac5e90c2d2a0657a86c7150130de0128013025930c68f08338985f239444088e70a1e2a7e54f88de9857029405a81f894eb0e6453a4c258efe39c418b82988fbb395c37e90b48d3b0ad43ee460b89da0e7c74843bf877e182c13189b2877f09e413083bf207e1a748144c0984c240fa600c27304da09847ed4ab185de2ac25f1ce991d3e1a747494a019ffe280480549b393663a1a389c4ad07a9182e7578e950d3a3aea033c067216a418c38990a68c131da4304860b159917b62f6925a97a709fc5f54bcb817245ca0efc1df081e02e41d94bc986660cd402290dc8cb7196c1ae470185c61c02252c5b30f660e64748423ba21208ec37384a4978f16f473c4bc5832600a23a0c7410c2d2eee3c2855d0c2d2ee665785b3167d2ede5db85ab17711c4638885ab0b662de23aec75d0b6216ac69a4b7b8ac64e3a5bbd20317750fb611483ec96cf16e44c343ed8dba0ccc3b4831b063218dc1f6840100511f8e68d855d1a31135e36e858b16720fcc76384d70fc650948b6844696c316c45e94b5f8b5a33625a5cc09189a15746274b49985616ac617463d84523dbc9b4833307d20fec40441c5a84a111a07ac1c501ea088431e4b418f7a151a59dc69310712cbe4048332963334742638d6087df0fbc40449a3a2a250a491347fb9116209c1bd475d9a4216b46b241dd8eca077420a880888e326bc238846c894b129432342df85be268a283c5630a0d047e3c2811e8eab25343ae41278ff61d540934b118d124622587c693165d200e3448802934b276c4d2402f8c1600ba1f1c6c307c5071e34a81c6961716ec7b5494d8c062532105c77104152c1e3d8932c903f207c11a48558b5e46a201fc5bb007d045e36581168e831d0442a48938b56224a43dc77f10f5283e18a8a0e956b1aec55a48539ce2214a581c77d1cd12c0616f8eb093b316d44ec485f990a217a569c315262d2afe2d88ed491c71a4c471481d903a2cd217ec2fd0ac615745af4a9f957e0e6454f4abf96820e5c5834ab3a8324f440ac4a8395060e7c1cb8b48954f0e645814a8397920e6458747fb8eaa1fea536cabf0b6a29b22e3ca3f08d602dc09a85c694ff0f1c023c0470809277607a925e8adf1dfc27792630ade045443f49c1997e16ac6554933a63a222627b887e8e2335942d78b668cf737142d58d828b4b35d42d58dba899f329c2d58cba883f2fd42d58be28747185c3a4878706660cd410a80f928223a4465341bf8eaa133a07ac3f907ce146c27a942e8057277401580f50b4a2d8207ac9dd005619bca278c008057300401581bf003203d4499839f0cf607ac34183a281eb277401581bf0032005433785ff167215041248683083e07d40f5833301ea0db220fc683083d03d619a822522062704086815b0f7a00a407a87c9082e0f5423180d910a6019422440d58896111406a881280cf019c38846778cee2d141cf8bc48cef0e5c1cc8b0a8bdf29fc1cb8ab286db0db45a5839716210db61cc839f179500ae341802a8117022c1b645738c12105c1f284fd287900ae0df836b083e2f1c0f585730056107c16d8c008ae707d420f4127824e15cca20822d15a50f360ef92b881eb03d432e8027079a17ba20fc1bf00320e8e1b58375154d00ae341802a84931dfc00a866f074500ae4ee8c010cde150400c802b2312200c20f82ed049208941994541845a21aa015c019037e363c60089dd167219bca2781a30cee) (ReplayFast.packedGroup 6 0x10ec21b83d7023204d414c87810f462394440843f06e20dd43f381450cc11f9e545891d15191f4e9b986d10d261804639864526e610ec36887c7086e18043e98023042210fa3e9c5690c8a0fec1f487e728fe4dcc21d86d10f8e10dc34987bd0c021b442b487d318a51f9e1d392bb0526217a3e9d0c50483090463a47158f32447493546cd8232280a307c5ad250d15862b08bbc8bf70fec1f481908b730fdc17c456986d604641b88c288ac31b1c3628bb48a8330b458f451f8b72491a289c1191c710fbe1d091ce86371e745c190e881e703cc334429b830e04e60e7815c824f296c44f41198c7a04e408c90f923ee049c14d82f98d1245d20eec689183e303a093c2f91aee47dc09c81270f3a16341f7871506360ccc2aa8b3503e2004c0ee816487df1da4301860516650c6e17c8645034604e46f88d11024e04d41f7861715320e5c18d43ef83e244ca18dc36b177d0be68fb829b8b1a04e41f4881c83a713dc7cc4139a3ee43e409c41598fb6200209cc58d0f3a021c36e83f3250504a60948bcf169d04d633793730055021e0438a9b06660ce42be876b0eca0c646af841522ba153a094c39707322c52043c08721560f74199831b06321da45cd8d53183234fc03e81291bba144c3b981391b1204d41ed833903ea03e4a2a811d15b626047788827110e340c98f8dee82730b6c0ac891928aa010c31d4129810e354c60c86cd1a7e36c41ee81291b1204d4855833903ea03e43e98dca826b335c1b48afe8253021c19983190ed61f9c1f7829b0b72147ca2a8121283204e2043c333010e04a409a833901f2047411d82f903a624843d98cdf03ea1dbc5f742f186d6332211dc1f521e1074e12482f0826b021c199876b147d04a6043833306360c6416d85410f7a2d1c32281f50475021e09a812903a6021c54c82f90f6615845088771113e23941b58a9d254d158636486cb1a9904a609a81d30ee20ccc18c876b13ba17ec307808714e6257417c83390a8a227c3e2851b02522394419841704921e8c3af8bbb0ac229ec2b4868d15b20dac17a8a630565183e19981350bf61dac18c89dd010e29cc2a2895d05f22a8c3b888df15ea229c53d92af137917ee2fd8d10826b0ccc18d83190ed21dac3de86450c6e1f343078c310672004c09a460f8ed20c6c18c87bd0c6e1f343b5851f0c1e14be37691ff0a5d04e65cd8d53183204e494c807d1dbd24861b58c9485f30dac17c49199736354c60c81390a2601f476d45139bba086460c413fa51e144c1b2405782220c543bf822100ae0a0409f8df489a7134c35d8a80922b248448c89150a0e24925fdcbfb0b562fa24a7cd61129d2796070887a88d732fc2358e910c2e1e144f24d8b841a2174055824a92531b544944d778d2644c26b8c743119d11363f0844c9ad302d400d4d678efe46aa5cbc67f172d358e26c84469ac30e2433e4d5f821a04740144d5b904247f2679ccff19da155c679419b9fd235a46dc8dc31b2235140cd4d399b7a19e46e34d2d8b5a16ac5e84cc78cfe37a2651cd730cfe361264ecd5b1ba91d0e45e889f0eea1d0c6c08bd30d3d2a9e0238961066d0be617c8397154d2a0e5418cc6977b2ef43668c9c985f344c33f8d0497df1dc446f861711061d243c287870a16328a512c9db25260f9c93e495d86d628922a0c5410d1225743af49af84320ada2f3c9af0bce385a55fc4ed0aae2afa5d4c24d26fa514254cc36b06ea2a6207ac58101ea183c013831907812c0e6968d38929f253c6b94387842a1f7c1c38338953f1f842484a838d921b0c64e4a3f975250321e0c3c106660884404499b93ce137a2fdc3190eca2c0c2dc8a3f0bf522d62aa90d884770ce407c823a8fcf51fc1f78644850b0a146b2467d9b52370c2ab8d80847708ec2f4c36b0cf908ee87885e9034600ac3b887a311ca23ac4738881117a22d43f28bef185e2a7c57a836d0fce27544cd8a830ea208ea5f7c02b0f661ec412c8ce894fb08944ca4a7b811608642b0c5610ad2157453d456194fa15845f7499590ba2652696c5571a592dc65be8b6b0aae2dc264bc88f192d35762dd85309ab719d46ef4d318cde3bbc0154bdb9a622f6c3628c149ab30bd416b40af815e28ba6a6c37514ed35166b483db1a7101fe094807e945b28b435e8e088b4337ec95641b58b92038422e92191ba63d7c0da9391264911ae50989fd197e05c209aca3308d648cc05b81350b4134fe6a985b5173523fe3b988fe99df33bc0144d359b4635ec2ab8dbc9a672fac692807d16d534c636686c71aa11eb6227841909d1126e3d68f1a871b1e8c4728881114a1ab49578d9f1a8a126c6bb41d583aa0e32691c6f30d6133be0708d2299bf151469845d78d6601d416a85d7005128fe51f851a8e9b1ecc3a68cdf10da33ba678c8af11e52a4e3c287831b2911b62369145221127ee25f82e8891f27ec84541c5838a123a2acca930ab2158c6784cfd887a10dc8854cf78b5633da675ccfd0b5633aa671c5b119c524363778607121934c66a186cd180d32ee3b9934a96b31b6426c83f128052cde906846105d121b61ed8dff10d9242e5618ad10a0e2b9a353c5b1121517ee5d485fa87cf0f9c28d45678ace2cda09ccdb115fe04e466b467b96b230543618c048aef15dc97f460f8252341a201c60f0cf50fbe20183ee8cf70b5435380750d65))) (q (q (ReplayFast.packedGroup 6 0x120c17380cb0b8e07940f989e70f42024c26f80110de250e22f4c93712ba0a8c021879d024a0ce45d485691b9a1a6448785e91c52095471a45e9a1f20c9c19983190eca1dac6f886170aaa2a6c16d85e91abd243e361890e8bd317a420a854f22262352151c937125e0a8c4ac91f710c60dc48fb804317aa1e7434c8dcd18e2244c4668e2892271ce42ae85630ee2237c453899f18b61cfe48989db0e7d1ce6466940e854724bc49b895923ee0dc443180190ee2248c1518c710aba147c46f88a7133e26341d38738931b006428f82a30aba0064151855512461dc446f88a7131a267c4c0c9911301267e5d1938318c126463be8799029a146409a8a3c931b05849c186608547248c78a82a292b3021c09242a38546185c28fc51f117524be497895892db0dc46344959810e0c6a4a9cb1d0a0e2c6a240c21f0901147e3be936b0d9e147a45dcc7118b6141c62546bf8d7e22ea49bc1f5126d25066118c8d165a30ec79888e485470a8ca0745b594c216d453b49378e9a24be8fb8e3892471b2c3648b9e8e9b07d454d412586e20492160c7af058116762ce93b88e971d2c3a6490f86d62a0a486c07d1ded22ee63b86c5188520f655e8a6a810f1e742c690f9010d209e1b8899e86630cc4118434f82960d3a3fec6751cf91f9e2788ce087fb0ff44c64749a8fe24da124c31504911b36738883c832f003c0cb437983b60de212cc7b704b1183636886cc89e71a34486423f8c1a32d2050c4f30141071e0e3823e85b30ff416c414f8642053a39fc90f1e711c5e344892286630cc44a9455b8ab61ff2293c7730a4d114e35e84528e070c0c4a041978152065a1efce7112f50de64d48c34865f16cc197435385be0de2042c08506a60f7a366c0b922b5042605381088d830c7c49740cda8de033229dc53b188d1afe364903c8cc32e945cf85071741189617a89aa8b9f37142838d828197120c87e80cb0f5d171e1d384828b3b0e741ca8b448ad33c044b683388a8f4c1434c94368a7731b42838c568a331df42778799029a3ce475385cf082a1fc2289c2f51e5914263ec928e828701ac10c821b02850d3e2ec938485bf01cc03b85a28483082412042a78ef613bc2ba814d07ee04d428c42398f0a1e0c50541278ee2049c47287a30e8a4452093c881024d07761b88c6482f31d843b4877b06b204d40a28d8a826747fc33440438a2607ac330856902321e743668179074e344402185ff143a0be434487c707ae0fdc9d286b921e21f9c16f8555026607740b241338ad21984366804305f20fdc87887c70d720f5c0bc83a71a2204642ff8689274a1f9c16f8a1d0ede0534588841d288e4e12021c1191c724f640bc83b50a2615a40bc83a70cc2010c09986df0b8e0b0a099c0430ad205e4366834f0cc20eb41d785090dfa1e7487883a71a2204643bd87710a7608e43b787e70f32053447981f3012e22ec09a86370c6a1f34813819d054e4c349908011003e106409993850eb21c5c66589f9196e42ec5188924854f05343cc8b531d9215345c882a7238904d63b386c0808716742b481790d9a0d3c2aa879d0cc20e9c08c813504721dbc0218547054227e22a3c14d0ef610ec3128959030d0d3e2b481790a120e9c3668661023204d435f86df05864cd4302834f0a8d1afe87883a7104d0d3e2b481790d9a43c41d38661023204d41eb834f0b3b1b7c76782c8869f34440d1834e8a131b5c3ec86931aee4eac39f8b05086a01ea211c0a3234105e608c8e3927b215a40bc87c70d1217fc9d28a1d14221fe20bcc5130d9a15a40bc84230ede10fe7e891431cb1108e2b486cd02f21fe421f876e85bf04d408c850882f3046471c85690cc205e42ce85ff143a0be434487c713ba108c3fc8f2505be32a4381459d82f215a436690f1137a15a43668661023204d42ce82f30d7e1d2417d8b9913b91afe95d930502f60d5a2cec7f902f620049d8859c82f315a436690f10cc2046409a81790bfe0be434487c70f2e4e941eb8e3b0d7227ac1a7c7e70a1105e63668569137a43c43308119026a1dc40bc82f3069e34443a486df087e34f43d188e511d61f9435f889f13da10a44c88f2d247e1c723a4cd110ee2068c3f38a290c2e233c3a4434f92d64aec982834f06ae051451c828b168128e616e8ca9039905e63668569137a43c43308119026a1dc43fc81f302f2344421f8d3d0f46239451482c9095e3f2c7068ebc9453068c3f3889e887f3f440a6914324ba4ec412583210c6e02ac3de41798ad24aec982835702f210fa4dec6d70fb226f2508c0d705be0c22501c63709fe0d3a4eec547086e4e924dec69300d24eac3b48761160a0d622e3c5470c0a4cd20eecb1103ba21ac9638812878b2b3c93e9293078a171a4c0cf3912122b3a492c37119111afe1b886be8e931e0c3a48b5492430c741d392bb1d7207523a4cdbf1e5a3792284c77111f2185c44387490a1224761b88c5a92330c7c125486386e228a242fc3a72669209e68881a30ee21f9c30b878316aa36fc51c8de490032ae431947e79826218a3e9ce0d266a0d62330c64507ee15a436686610c8a1804a3f877b07f60fa4412876e8cc31f9c3e9866107762f1a3f3c7d30c8a4dcc21d86d10f8e10dc1619305087d198632283fb28fe15a41f487f10ef618043e986d11a3a0a340d087bd0f8e4c1436690f126e6) (ReplayFast.packedGroup 6 0xec489d91f7044e08841fa83150efe156437c85c9022224ca37cd1f70442089c89d88d3062a1dfc494841d0f2e283c61b8bc912ae219415694470c9e515a2acd1f704421be41fac5711449015e02b91f70761015e06086130f3a1a643cb83b1044e088489d83f50ab2044437c85c90ff6015c370843327851be600c86f586ea242a2acc3150efe1e5c278cbc9141e0ab4075864f0ed90fd61d8913b062a1e7406086130d321e5c08a932b0c9e27fa1d8ce390183184c3ce8699137203048fb86130f3a13c4888869903d6022637087970ab225ac18e83b125760e9c143828b06b61f840a2913700520fd404445598032141630f849506e22502278c0c1091b07ac04340c18c261e7434c8505018244f41138221227604342468e7119b1123689d85730d09114e2ac82fd091a0a12087c45f047e3aa415c82b50df224f490440c18a0a184c3ce8699021e07ac027c613125a4dfc37082150f2e00649b6804f25760c745b783b1050e0ae406087e10b76281a027c61f092a184c02784f108a5187e1b8881489e30dc49ad410f925a0bc434c87970b0a18fc1f887ab021e1dac1018245258a052415683591e9e0eb405d87e109e114160f5861f042a184c3ce8699003243c435785051ce21cac4eb86ef93d2083a282c61f0d5e44ec086879d0442089c18a877f0c261a643cb88950531083ea078505041d1abe00c83711175187e309879d01961a6230cc92507121abc21445058d5a1e1467a449791ca23ac44088c1191236ac6c18711183a2e52229d40f085227b42298c2d16e502de05a80b70e0d0fae2e2823f07d6117c15c84968657220436187bf0f6a1f0437785f506561864196850e8657220441b88a50ee6187c4c2832b0a0a236a377cda1171630746bc46bd80321e8c47288a5255e4c243568b2507323224a368c328d5f157467a43a393f61aba0ccc3a30ece0662340c1a703d62a6a330c6d30b924f0c6fa845f12a10a165868284871b4d941c6465f8b7a355c1a946598cda10bc33245cf91be1d4c15b45cd8da6116c25989c48ad71b4c59b451f882e3482278c6990836111a26dc437087a222a266c0bb0fc23bea24ac37116950e8e23089748333172423088b9273606540cc84cc85e3009c70c42a397d2131c5e8420f8b9e353a0d3c681034d07fe715931a834f0a8c54d81f5034e0dac17841a786d60494107927101f20c5c54d82db054607d430981a7195e096424a8cd50d860e8c0ff86cd07ca102a24ac1251aba0a8a107c36b024a2a6c16d82a303ea2cfc64a81a7195e0e643d98495041e335436194110cb21d02107c4d9041e120c26f85e925d112560928a9b05b632bc0fa8cc1177e136c365889285e333045ae855d23b632e2147c6cb135d083e26c853106060a3c77684830a3e137c5e5893c832f1f6c2e082f0810b1dcc365821f2181013e30386d30b76021410784611616432c0278409051a00a40cb85df0fc2125218cc33306720c646af428f89b2137c3788eed051e13c491444db8e8e1d143c38bbf19822cfc0ff86cb0b5e26ba042c5bb0f720212205ce710dc2102c738831709a2136c40789431765102e89b8088841f02341fa8fc2810b1184205820f0ece0212278d2c5101d0a8e2788681024a0a8c2b54569890617a477685688a3f120c18181d10a3d15ae3a6836b1322330229dc4830bd23bb429d856983a230ac87e89e70e0e137a29dc7d909061b6c776830303a207cc42884af004a4cd414387a125ee279c4fa84df09fa12fc2d3451f925630ac87e87891f29143642881f3004a1bcc2eb45078dea106c4e644f186d63282178c1f514190a8e16d8a9a83ff2cfc1cf8bbe83ef3bb426f84830de207dc167414387b61432065c77d09e217344d240938c0e2182043c043012647dc04389e28127021c02182f0810f021c8fb809306e2312a049c0cb010e00648fb80930f8224dc1b883751836050c0ff83a7063a51b46448c8d152e497463287850aba114c3d1826711d61f9479641ff810e024c8fb83711c0a021c8fb83711659032e04391f7012624dc4878c1a8127021c8fb8371189624dc04391f710c61af41b880930546032c00c81ff177638e428389d318c9141e00c8bbb0a0e1dc429d8c4d098e10744ae8e1083ff24dc0438143a3ee4d72065c7970f661ec46448607003222ec61d831d13fd024e1ba83710d7a24dc04391f710c60064151851f01261ce4065879f0ad22a244498bbb187a274c61f40938fb2024a065c087003224dc8fb886306e20a8c28f86bd01962eec3b888df114e0dd439c85550ad61a340ff814313a62e8c58f82191219050e1b88087003247dc49b804312a619840a1890c8ad729c4546939f09e63222065c371010e47dc49b82a30032147c43180430ee22c842f4806b174a0e2432f90d31911024e1818eed1e8e3c0424180cb03e607441d683a70176024c4ef856b16511af604391f70546010c35c86bd0d92244c1b883751246322454483031e8e20d437781e51e1e0a240f988788ad30dc4620408780860494043856912ee04944c6836b1536328416d89918a0e32ba4c6c93706d633024aec5cb225d17a63468aa0854724dc02182a30bd247dc48789599226218c9ae8e3906e225643d9936b28da30ea4acc019177622ec39f8c64925f17d445388b31c024aba489c3710d7d243e7768f471e02)) (q (ReplayFast.packedGroup 6 0xdec8fb86130042219c86a92bb042a0c8c0108019071e2c8c1ba8ae7150e2adc56883970b56503a1c7c12906ea2b9c53785af281d0ac610f82c305620caa1bdce39064707d419180210c2647dc43390d50cc6207c1bd85451aba2244067437b864644f4010861323ee508c43390d52576203410a82db00321dbc094848f281d0d2e21287e2864707d4010834b06f60e3c1b8832282c325240b0438f83d60dec30f838e8763087c195438f8042006460d873886f7184c01081eb04620dea1c6c5ab1aa90dee888808686971b2c244418d88b6063212fc14d1292097c1228ec886571dcc2e7432398e2158c62d429d86e20a72180cc7118ca30ec3d98bba85e32ffc2d58bec85bf0ab4072932a85871b2c23f429d864631c2107c6d308c2442c26882e90ece506c92981d9272107e62ef92d080af1b3c691404f8d661ad425c82ce8043008410784e28043008402780570dc2016202bc20f03f2008402791f722760c543bf80570c26475414e879914fe07c445f8514853b47dc8ea913b008a0c543bf8613053a1e5c53f81f11792196c156835b0892091c1d784e4853b2a844e3801923ee08543098d3d071a08fe8fb91d522761dfc36a8cc5141e30dc4bc85ed21b1083e0fa802083f300840278089a3ee088489d80451a0d008604484e3009e47dc110913b008a083c0108b310b92023c1f2845d241100860278089041e008414e91f7044244ec022831512b630dc8da823f0f3221943e983af258a07e211fc0890042013c18a8bc900ae083c14e91f7042a44ec022879d0032164411f8797055a196c1ad8247006a0ebc226429da3ee088489d804528da0a7459882c187ca198214ec03f2275083e04480190dea0086027808923ee088410a913b008a0c543bf8019164620241fa8021041e08fe69e899d0d5a49ba107d46d0fcd028611083eb1011022602791f7042a44ec02b8121154208fc04486e10daa0aec95d820e8113015c02791f7047e2a8489d810d024244f410a8045011201d403b80a9015602b473891df0d66176c05085bb05bd08fe4dc93a0814343c4309932700321bba044c04f00ae2a8489d810d024244f48fb8221042a0114050808905f60ad495d823f19b2083e89e80190c2608ec9b28453041d08fe16a8c5d09261ad2044c04f227647dc110895f021a44f4022808907ca102c66c417587ca08fc22f82b905122a7a044c1e500ae013c89d91f704420284086913d008a02240ba87cb01c227943348b7725764c1447a8e2682eb44f48fb8221077a07cc42f84ae8113013c89e913b03ca47dc11080a112be0434022946d16ee05d43e580888317437c1ab4175821a47dc02282d5077a07cc1d6800b10b502860868045062a1dfc9d088d310fd0226070835308d2175c2cb8731071e28ca027ce3903ea07ac05089b90142015c5508175009e0224043404f82ea028402b8aa1009e1aba0bac0cb0143184c050857d02ea07ac0a68799010e07940f986e1053a0eb41da82c105862e449828ec882eb24b41d840a183d6028402b8aa102ea0bcc0c581ff86e232320c5c0191a7a12543d188eb0fca015c5508c7d0ba21b9c492946d0a0905d60ba80870dc2015c550879d0c26151c161417583d6006469e80a1092a1e8c47288a500ae2a8410a817506964abc69e8d87065632320bac01903fe0dea050c73f00ae0bc40ba848d060216143be86e10c7e17143d583f1014243641db88c90d5505d62c2818b03d6021c37085c507e20ffc05082c321b208240ba42f180ae2a84309821505e224b469e84f112260fe415a92bb03d6218c4ac842906e21af42ae854087f3015c30982f1125a13c455081eb10c6244c69e821507f20dc435e44f18b0a17141f883ff21b208040ba43f98c260bc42c2805709e2436471383f912c513c64318613042a00640319135046a080c95d88fd0c310dee5b294111686320a0bac9f302ea148214ed25d1fa20c7c27f405786f647dc02b829d0442089c3ce861303ce07c40fb8d0709c70dd449a41f78f2e44ec18a877f09e1079e8fb822122761dfc34c86db0606120c2718f0f03ce0e9c0fb943911de0b12286c0bb10b250121bdce39053b07d402bc0570db60a743bf831522760ccc110837b0a1a3bb4241868d07ea14542acc1b911ed14563cc83150666088489d8c37179221948a6835c8a1b0dec14e8315066644ec3ce80570a1a05942c883030fb223d43468c9918a5143614e8b2306f60c54199913b0efe015c18187d911ea1a342b48c990a1214544ce8c5286f7015c776829d12be44ec02b837b09b20f9424181e5075a07cc26f88f5030202ec24bc4bd088d0dee14e913b227a0c541998221008a015c36d853b03ca143214ece3900ae184c1bd829d0d1a3bb40a6857d09b20ec47a381e503e6137c4a393050a9a2d4a1d8c14d05e2208443787f1229a2d4a1bdc0570d1a0dec14e849500ae3bb436d801909b20c0c24181e5075a07cc26f81eb1a7a1e8c05d86e50de2125a14ec0571dda171c24181e5075a07cc0f580870182080c14e86f313350dee02b868d0b0a015c1bd863f07e21364635942513590dee02b83b1010e015c1bd83b18fb23b021bdc057136e184c11a8203018307cc38140578032184c0608057076247dc11083f50ab2007403b8a0f0df237d4219837a8df30dd448a45598c261e7434c80c100ae) (q (ReplayFast.packedGroup 6 0x2e6a1a6c6c31bdd0c7e855946d24690ac601680210436318c195834721e500ce18f82b1054600b41a68521004200b4029883b0c2619ec0af833b071a076401940819b0216ac6e14053864a42aa019d309033e1dcc47082b721e620c42fa8def119e208c17a8e630e420acc01980810fe6014c13d438d805a008460c434d85620a8c010802d08460e4c41d834d1a964aec201827d0719108e9a48a48871b20ec309867b071a3062201c74f1b9636c46c48b9b0763155c197438d8ee60cac47089ef1062398a1a6c3931076184c33d877308c242ac195838911c20adc41885f3071a27bc731834d1c362f4a1a6c39311c21f944188e6305ea0d3413e871d0dca4b447ee438d97d6041458942b1804200b41588c8e86a732a42ed42b1804200b441d861304620a8c1588353136a1e5c34c86fd1cae3ff21a9d2bb052626921a8c31d0f2e181c4ff42b1854607ac010802d0546032c158434d85ea144c4d58b7c858738a41d882c3068f03e41eb863a8563118460c883b0c2619ec11886991c521614158832da222299a158c2b726120ac42fa88cf0b8a36f46f185131a8d0c8637984d509bd0c7e01682aa859b1e5c9ce90c512750aae0108c8e854700840168283991e0dbc57f425d863a178495d83a70f2e4c140ea420d98de0dbc572402da7be00b400f804d0faa4cdc016800d0c2624b404f8813015602a400f88710496100c1da8094805b1e4c392802c82af0c540ab913b003608848fb404d841a44ea016c04d005a16a40fe851d226501369ef802d009a44ec8fb8221041b0c543c987d51d3a4cdc347801a809b07f4016820d18e21e4c4c9820d227215543ea9337046e21c474e8c5b190631946468c3b09da3b0c3618c4b09b601342528b2c841b44e42aa8e9d0cde1f5499b823710e21e4c4c9836f15a22b7457e8ab715e613b436187b3072a17d4196420998da16ac62b416d819e22445ea4163871a2f842d98b0882af0c540918131066e223c0a9d32b229a4bf41ad80b502ad048e18a91f72276048c08891b9265504c653c801b80364c344c7932a80370d6c1ac8687003500b689c858f0059030e06784e117a900b63ea87930c2600b418a91f7111e508c99b932a805b3a7434b91390af644e474e844302a607bc0fe81e3005a241c30982310132030c34783ad012a0d441258011004604c44668241041205b40b18e5a84132a1c5798afd156e356457c409983c602620a9c153039b1e4c61590fd23420ed40e680a306b60d5c465891883fb160c89c4153a2723a742218583025e184c11888cd01fe0902016ce9d0d2e00b209dc3af02a60d5a084c26704da395206fc7d71ced00b611b8ba70059030e3ea83bd080632a48cc402d90e200b2025c6070bbe02ec65e866c805b012c3ea81e3266e00b404ccca901320ed4201409983de4662016d1390c263a742218231005a02560358c01094639ba035c26704aa09b473f402d8faa012c0f181ef077a0eb405d84e122723a742c18437088610f43c9877906764c1412583510022008c1069141009e025409887cd0212119c2cc806b005a005c1b78c4a805b184c118849b150e0d1c15586211de600b406180df231a1fa4403885702763c240e48ffa80d701ac00b821904362e7a035c21900d5012e438804a810714cc1a6406b843629c2025d1390c263a742c1812f086e110c3ea9337046201ac008800f00961e4c2a0932b0ed207f4369809680d7108c89c858301fe1f543098e9d266e020c16a81fd0dda44e400386d301321de42c18d1b0f9a1ae40978443087a08dc11885550cde1e4c3a58353063e0d9499584eb0412126c399806b04833c741398e5080d7184c03582191d220a8a0fec79303fa0c7c120932a83fb08dc2a08295016a1412041ce9d2272110c21e85830faa4cdc11b85550cde1e4c3bc802306421504709896927d612041d683af221e17cc90590fd0f1203fc09786130462126c0418f1d1ca2097478c40838c2604bc00087051a361a6c03586ff0432512433485bb17aa2b143d98773155207f423c885510521fd404141fd83fa0b34141449b8c2608c4543821909351506615824a8a4300845524515936a1e644904505875a100a278c321277d08de18e83a7046e46d225cc2c50592080c42f449399fe344c0578cdc8807384c6b641d99b9616ac6c441938da6100c0c981d887ab1b4c28f845f07a9100e369856b0327506c0c98402891b2b2c2d58ae089031e4c3bc87670ed625a223fd15918720e745a6446188c22ebc1cb8c3888c30e6c1ca8bcc88a7041470144258dce2ad2205c4ed0fde05c2196c2b7065a3a42204cdb10aae36221fccd5307b636221c7cd2d16c22f820ecd25311721024a0d859703b2251a1bdcb9b191e30642408d5286471b4c92984610745008601083230c26003400f823323ee209a191c38f06460084309837b0efe0c5489d91f710ce08cca11820707f215540f891dd20ba0eda1fcc0210c260dec18a838f06460fe4309802106460e3c1bd91f710ce08cc103942323aa44ec18a8581242e1cf41ab83b518a50ffe8fb88670466081ca11913b062a1dfc8ee89690ec60edc2c083f983e228321dbc7db0e7a174c1ab83ad075e05021c7c02106460e3c3659146871f0dec8fb86130042219c11982070cc60c8c1db838e87d7299453a8a60876f1dfc412899c871f) (ReplayFast.packedGroup 6 0xf741c490f31bda2eb41fc4083805a00cc01f913d00420b6c1c9913b01f247dc10a8867031e0c7c041821b25760e9c982818a81071dcc041418f872608543b9861321aa4aec85583dd01070adc46f87510bea220c6bd8d350a1500fe019913b062a00b43bf80210c2600fc0c780830cde373443e91dd024744ec43e8797164647dc18a877f0b22048c1e38950831f184c33d8d1f145a0b044a84083806644ec01f8021005a014c591886723ee0c543bf861303da063c0d6819310fa020c11081a0810707b401983150efe00fc89d802d00422c8c0298613031e06b40c9887d083a1e648fb821510ce46e486a8a5106ba04eca0a83ad0dca012ca188b75258e32a44098083088e314c1eb8afb13c20bd4903404b83de012a0c9c799006644ec0888b2323ee219c18a802d0efe00843098699032608844a888d306ca1bf472b828106aa421c6fa83f8832700cc8fb8867005a008430991b916de0aba0c7c79922760444591886723ee0c543bf85a91fd20c9427b818f241a24cc0c98d6721de21643e989a6835b44ec07c91f7042a0adc3a88c03035907b6019913b007e0444591802d10ce47dc010861302ca0aac0f682c3044225444f28b2302ca164434c81570ec21f74166c6d508d20e8c32f42c3806600b48fb88670042184c86a92bb055f345c1cb8c1885572c8c0b285912276219c8fb8fe9055608844a886e103690aae43391f7024608cc86a879711221a643ee41eda276014c59180f923ee085415b8751035900fe016803323ee085489d8867062a1dfc0108613007e19bc5cb8dcd03da0e4c5078a0d179230dc4ad80eb063e0ab404991b5006a091c6638a2d185e17dc1cc88ff07ae0aac20e89570eb21122155d1f7062a2f2415680350f2e44ec43385910cb6112a0f6c6131b9a02863cb83150c1227fa01fc0332276219c01680210c2602844ad91b5055607b468f803f14590aae019913b10ce02844ad91b504350a8e1518d1683db184c18a8a0d063e44ec53c839301f247dc10a88670efe0adc2f9875103420e4c0b281ad9d223622050c02d006644ec43391f7004204540d6822107ea097410d80a103da336453340a18c261ae468f80a11459086e016802104360a8e1cc8b9a843700b40108d1683db219c8fb822109ea44ec18f8115042a0c541c482b70be6032c6f686d510f608420d6c0332276045401691f7042a219c18a80210c2608cc8dc90d50cf6081c95d90ab07ba0e34065c2b70bea485c99587971bcd00ce01680210066265c1b7893103ea00b40198021132e0dbc49881ad03d6032a0d6c021005a00cc4cb836f126207ac01680330042288452986c3132e01cc8da89cf072a1ecc10d801512aa16bc240832b068e43d2065ca211dda265c03991b5002a0b0c1bd4033854607d401682ab069a00ca042c6cf0de61cd2019c033054600b401087730c2602146a592bb0196171c18f946d05162e5c51689a5073a0e4c65187c511be041410d867f107e220c7f88984819702141518033005a008421180cb136a1e5c03c40cb874e352c33781ad0fb2032a0d6c021005a20ec95d827d0ee6184c6e6867b06a20e4c20187c50cfe09d441982af1829032e23786cf0de245f2042c033054600b4309808501962abc010802d054600cc0428613019611fc8558773059a230c0f683930f8a20cc41f884d0cea26e464e81ad18160e0c68441ed805a184c065866f0aea274c0f68980859b1f6433786cf059a07940f986f30e6e0ed421f40cb93723732042c021005a11fc019866f054602141978aa10762184c5168b971b9a42ac3b985af0f8a237c41f88830196328c10d849a865f0214010802d08fe42ac01982a3065e184c461883b0ee60e4c3e288df106620fc426888309e62c4c5a6882b172513ce24d8ced17d60e0c6c0449b820a26147018cf2865f44442c283c4810b00cc33782a3005a00840428aa1065e0ec633f8dc6865f00b40198613004219bc1518085154230bc1878b9708fe42ac3b985af0762328c082832f0f8a20fc1378e02865f1b0c30a8dad1fe20cba1d8c6130cde2a840658dcc810b11fc33780850cfe19d46e382cd1b7902163378085059a01e20d6c6751719021641d90ab0ee6184c6e68c2f0cf62e5c2d787c5107e380c08280cb194501e633a8de6806700b40108c8f054607ac01987d9054600b401080850606171c36d848303ca07cc23f850d064212e403c89890726086c1c48d0f1726126c701911b0359025e1c48dec810b372c211883b0fb2025c1c9837b1a964aec1d3840304fa0ef4179808518310dee1c98423107642ac1d8837b0d9630621bdc38906560adc2fa837b09e6126e5c981051b010ec641d849b0d962c4c5e68bf117d60c3c1d8449b8726108c41d832b056e14142fa837b0d1a0b321bdcd7b020a2e3204bc4231076184c11887d90ee60b0c95d8673074e09f46a08a67077a032404b838905e61b3c1bd90c118210b0e85584231076184c118832d18321b2c16182b70d1a17d46f34033804200b46478033069b07ac15142b187b63602019c02d00420d341588021005a00cc18f82a30936352ca36821b18c614161c982b707121d445c9867d14123602251c10502e1126e0168021056200cc18f8b9b090300b4010839308fe086c19581051b110ac6010802d00660c7c151834d065a0ac21c6cdcb0b5e))))) (q (q (q (ReplayFast.packedGroup 6 0x27645cd42d596b6114c66e42c39b0a34943128b6a8583008460c42b78dca2c42157c021007208444c387cd143e146414142ab804200e410882a78506097e1f98b390dba1dec3cc814d0afa04d448d86368073008412f8039023707ac07e403984be00e4010801702ce238c066811b1fd1097e01c8021047e09046e5828104a21b940668085170207044c1825f001211840d6425f991e033414080851702108c12f42819d5a1a4c4a58a1d16ae17fc90d86f70f7a02ec122814884bf070404292351b622e6c6c485570945094636b86930fb21cdc39a82ff160205244f340859d5a1b5c34987d914861804061889b0292279c04240cd8dae1a4c3bd87d909b22ce41f98b3b1c82237439a875b1dde1d9c3b080cd016e2c9c2f541c18dae1a4c9f981c1276a295a120c0210423005c6ee411b967a2c3c9f9921b0ec2054a07ec32d072500e601c823f0042005c07e8db918de2ff46e393d905ea085c1c98fe9064a2ce41f9820f19fe36f416b8dc281fb1eec3e185af01fa4f641c98fe9064a2ce41f9820f042103f600b9464807300846e58021007237bc3638c1880a72ebc3638c8a8073008411f80171bba03f43448b390072260c6f78c8f183236c46c48d530736085c17a855709da014c4d590c112fe2e6c1eb83251dde4a6201ccb390d1217fc3cb83f7023616142dc8a1f220e1c5c3e6876b08363b1406c9187089e00e415640fd802e008411f8ddd27b2260c6f78c8f14ba306452c8db11bce3624552821705ea393c33c855709da03f4029c053080508fe0108282846f2934888896484371e8c47587e508d908460ec81f79cae161c0d6cded253206b46f341ed86e22a3a0e6c371060106b62fc8b06831f0a9c2ba891a82eb010426e416798f20dbc575413d8dca04f40d5410f88ba043a0a1cdbf1a021e0ca29414188c20e6c6a58a84820f1dec8559235063a18048ee40fd881605c44bf928701fa041c26383e0827b180445c41338d2a0942079c6c726224992061c2010421026610a82d6804321c40108e9d0d2a08c2010c793132644e42c78020805b00b46c340219d3a1a5401040898b92472a010c1fd046e03cc89c8e9d002e030c04489bb0af610f42178099002e008411b8bd90faa078c89c8555077a0eb40f780bb0266138437e84590982172c2d29338826700841b0889f1bf222646ed8a2f16322aec6958305188503ce74e869522723a7400b858f0b06110c0978a69039a03ca084cd99142a365a06fc0df0fae31fa079c10904810226633836f15bd00ce3b580f2805b295469388771ad500863ba877718a1005e00b802d0042297a00bc03303ea005a019c01703e204f4099801700660c540a0913b23ee089c11088d301122f242bb4141827a04cc00b8033062a184c50683150add04f600b81f102661e5c00b8033062a184c8fb886722761f6c47a8079048e0914a118d0703ee2f2409e83af09ca30dc3cb85c10cb625842244133802e00cc099813f8f320c548fb87db193204ec1ae835903e22f241d685bf0baa0502099c017006604cc0f88033062a1f6c8fb8c9922761c9c1bc88f5005a00843098a0d032e079c511823f1b9a2bfc37e8e571d76059c7df41338fb647dc091cc9922761c9c1bc8ec90b020eda087c4fd1da616ec9c8859e80ff045403f403f8dfa00fa03cc79705bd00fe72b9068802f00cc30991f7007e032c0648613006647dc01f80cb22760c540168021002e01e439e82ac81971f64a1185e9193103263cc913b062a1dfc1ac80c901961b6c2ac40cba3ee219c3bf82330cc6081c41240c9862a1e641ae815116de1f640c5913b10ce1dfc5e4813f0ae2476c1e24017807e00cc89d886723ee0c543098017021a03243cb868d0bd22254528823323721bdc017c02f055a07cc4e140c98066005c89e803f0fb244ec8fb8c9902921c9c1d689e701920e9c4af83030db6088426f81f3030223d43798707287212f425783e51ac5032600b803f0fb200cc8fb8c990292219c01680210c2608cc86a820703e6032435c8d23118503260198017227a008401691f710ce44ec16d80f9031d005e01f80332276219c8fb8315005a008430980170d1a17a409191b9021e032200bc03f0fb200cc8fb913b005a00843098c99002e2c8c08881e306be055c1d387630b7a04ca00bc7d923ee32648ea913b062a184c00b86b90d92043c18184830442097461590fd03a21e2416289e709be14fc6a98c6b0195043e506915716b2350200bc7d923ee32648ea821522760c54064830309061b6c110825d185643f40e887890e7a0b1400d89e709be1b9429f8017019716440b28c52802f1e045ac83c107ce1aa4203864715e2005c6a340c9a3ee085489d8867062a184c11990d5111e28348ab820725762d6485583dd14ce032a041c7d90d9e032201fc0332276219c8fb802d0042184c01f82db021a062c08780830cde3734651889503261e5c89e82db072644ec07c886723ee0c543bf87730c2608cc8dc90d503ca29440178b6f275e2ddc85583dd0836195c46f943109d6220c7488bad02862c0a087d13b021a219c8fb86130d7219ec68f8a2d12be08841f282d5021e08440a481748317219c12f8bdc81070084019803f22760434016886723ee020c0c58193844227920c5c797227a0b6c1c991f7042a219c30991b921aa07945b78b772156) (ReplayFast.packedGroup 6 0x1c9c8ea8379075a0ebc1d38ec916ee13940288a0d186e065c0f38405089250948fa85a681070efc4294051801647dc00d87db0245006e005913b01f247dc18a801700a20884026801b0f02020c0b28591013a032c18188f518a502764b281651b9a36746ba93e71bb9022e1ba8ac88107002c89d825d0a5d01468fb821510ce0c5400b8a0d111e43540fe815325761d8c3c0867717b202745268051010623146ee80190116185a028ca4d17aa014204ecbd90b8a1eac29885551b9a301c6dd8b891bb637742d786c7196501466e68ddd0116021a005c00b03ea0144005406d8d125094349851f081a4952028c70f0281002e00581eb00730504010c1ed002e046c00b91390b1e0332008d305261a0e2a005c0210072002c3498aa08017008401c86df002201b401c80110bfe002c01086df0ef61f1c773822b07d20272008c00b00721dec0288011004e1814412405180a2002c3cc802100721b7c05c813b01ba0534764818f03e62e4428640e19c72395a06ec00b00723a840a04051801600e401083f3167205bc028808d0ef6027422e9272813b1fc40d0408d8ef61d9c30181c080a308ac04683a70481002e01080390dbe002c028806d84461f1a028c039001617fc3cb80210dbe1dec34487c70d8208ac14c400b804200e436f800b004e014405c860307d2004c012820d00da027442f851f19dd0276010800b00720fa436f802700a202e410681f30c0601b406e8637056a05240128f772382027206ed1b516de0a1c02a846308261aa204ec19d0cd101b60a4815f024e0d5c7bb885902f643842098713088d014601080390dbe002c1f486030c6e014415c8e5280a3002c013802500264aec66c400b80a2008401c820d00da041c099809d028603741d383ad07421b7c05c81490ef607cc0af80bb04fa217c3008eef0c8a002c337822b0fe2038414c84670f02169c92a81890dca072c24a87a311ca077448e88471102275485d838106fe262a028c0210072041c1068133013a01b40a180dd0f7a05e442f827d0dbe02e44d08781028a3b249f583d7074e0eb41d08149067607cc1da800b0176119c2d3874924aa06248ff86e5039a09d41318f1f2012402c7b08051201d073604e81cb092a1e8c47281dd27c224720e5c47f03960e0467984928397212c3f28dcb1bde21dc6a941798dbe057e1da8126828704cc4c186df0022088c975816f00863474337831f05160a34767847f1cae4f2c164889f05e6233c38e8dee81bb1b7c05c8357028a00a43de822b048102e6982824b014a0bec257406d8072008436f83f302de01b41d783ad041e16ec42f92c5099901b6010803907e605bc083820d0dbe090411587f1005205e40a2863106b60d5c3c08a2b19324c1497e9303227e00d43e592bb016a02e416584210bb601b4a21818680db05141ab93050cde03741f9813302be0cec2aa843d030201b40ff8dee80db0b4c04e806d0396295472b87a311da22745bd8429047e050a0e5d079215a3ecc849905f039614ac25482f70005027630f839280db01b4214823f039a372a036c4c9098a01b404e87ed04a2086c2e842519cae36c47cb852b20e102768668e5720fd01b612881cb074a213c04e806d149e290432a8a5c84a3433472b8fbd05a2412a120c16f0dbe280a11fc6bb0e162de464481051ac90716975802904561d52046c6df002208ac200808d0389083601c814103db1a5474e41c58c8a4f220e0c7990fe22eac014410780724f64083418f87720eec1ab9305024d05be36f8605044618da0b3c1e503e61432083c107028338e4141413583da0832093cae3095d041e0e38039802e046c1548039002e041c08dc9e31bb9041e00b9307019b31ec1b78aec8073005c4f182110042005c89c85550b06163c4b28a69007209742ce8bd9012203340b886bf06de2b02066cc5f06de2b52048c5bb0a39014e3cc84f08043014c0fa8020810f0c3430b40539c72014a042c5b5107a29b451884711559014e01081f505061c3c010403998a20dbc5644021807200840298e390afa097c48d80428073008401c8107010e0a740108039020e021c24a8019002e024461188e5117a278c06682811a7a0214128936b08f63224372861702de17e434f827d25762e9a048c3710041021e3ec81eb0b0a070411880870db213641f8863f16b217148b680911ac6113c0e286510e75041e010935d0236041c01c802127b20a7208dc02102360dc45d886c703fd046e010811b020e00e409381eb1835049e24a801903fe12241b883011846319462d92bb11ca2eec093827d105a4dac1eb8e63042a191208dc10727b200e2083c02100a7005c4f140399c720086010805300721e6411f814d0afa246c120877b050204d403440218072008400b81071b7208349ec8140820f16a401c8021002e16ac08d8167020e261c62c411b8042046a0a0c25f1fd1041e0b3898728f5014e0108dcb004200e4108879902822ebc645805305ea0a9c62484c7020e352c23090ab0556260c4e9818e820f322c62484c7175e0bd4029879916ce260c08382ab08c24d2495d83a70a2a2dbc59582930bf6180436886451dce030a155d28711c219e43f28c81056e1c7a153c021054e00e20a0c02100721ddc1558bdb055e08fc0af8d4b028242ac47c87c5103620fc16081eb042e42ac3bb82c305aa)) (q (ReplayFast.packedGroup 6 0x5c00d837515d9006e0058017002244ec12e8bd910e2219c3bf8b8715d6366c6828399014204b461b8d7301d6156c0498a2c802300b400d80190016004489e91f7062a44ec08881530f261e0407c804516461dfc00b87d914fa326439383a700da021402883030db606ec25c40518116014446281f106c2020a042c5c90a6101b63ec913b037214b2016c00b002244f48fb8315227604440a9801b00321e4c3c0876101f2011459180510f4623ac3f2806d103a02e4112811b010a02740d181f1005a0e3c09581ab24c900b63d188eb0fca2394440802d13aa0dd456e409d8da2043a042c6dd016606d2036c01b0016004489e91f7062a44ec08881530f020064591879300a21e8c47288810ec203e4022801701161a640368951044207c42c882cd0dfa42d40d589d5021101b600b800b0036004489e8b23011647dc18a913b0222054c3c9805100321e0407c804521aa4aec0368bd501060ffc1b0406d801600448fb913b008a435495d91b901f2006c89e83150222054c3c0801916461e4c028801701161a643b0806d019e020c2d581f10b222fd406390468107096430b83750bdd01b634c805101621b4c4d98591239a280202cc2632025006e0058011227a47dc18a913b0222054c3c98017003618f46ee401b8022002c89e8b2323ee0c5489d811102a61e4c0288045002e006c53e8ddc80a307c40b2401b8016004489e8b23227647dc02283150222054c3c9801b044a1ef4028866f02b63bbc3e486fd1cae326447a81f10b2240e41308eb680a347dc00d913d062a44ec08881530f2601443e486d10c56326447a86fd1cae302475d4051a27a47dc00d822502360c5489d811102a61e4c3b08b230efe305c08785910dfa395c73392992091006e89e91f7062a44ec08881530f260842008c0510016037400d822d062a004436b87d90d2629f464c8115021a1c9c098923d076a245a008c00b010634f400c877100b2014406e801b044a085407c80b9010a00443e486d10c5618bc14b8b172576344403681f5018501b66888d3d186e23d445a81068023021400580831a7a00643b8805900a2037400d8225042a03e405c809d021a08ec3de806d03ea004468880c3815e363c1a581a90c4a0bf2008c315002102be0d181290f4623ac3f2861704b200b204ecd3d0032089405c8315179218e408d80c31a222c5c4e38106810b020c00c805900a2002c06e801b045a089405c81211a0e0fdc08d80850da201b2042cd3d1a2226740d187a306da041c47288eb117a1f941ba80848107014400580dd003602bc09180830aaa02743e487cd0c5618bc64c8727075e0e9c0eb814303ea23d461b90d8813b048c04180590016006c05c809d015e014406e822d044a0c54099806d028a04340ad81f5028200461d3801102e60d5a0a0c3dd0281051691a8e5701722f6c65682250c72046c54885670c620f743378d7124c901b611280b90c0201b408d810e8267048c04180af00a2002c06e801b044a027405c83e90c5a357c0b287db19321c9c47a83ad0822389a091c05101ba006c3ec869319321c9c1d683af13ce0ed41bb408380b20274057800b003602e406e8a1900a2089418a813302461f243e686d10c56326439386fd052e0eb41d783a703ae050c27281f5179223d404184488287235c3344123844a02e418a812302860f72091c77f02b202e45ed8cad045a089418a8123021a056c036814102870e9c0088726828332b45ed8e57246a1d0c4678dcb1bde30642898d5280db08b4086885d0c6208940368cee8247089405c8315179218e408d859101861bf4091413380b2002c00d80b9013a02bc06e8a1900a2089407c877f07ae0fa431487bd0c5e357c072811b018642ac1ee86fd1cae05645ed8cad0b22129c6998f04815f006c1fb80af0aaa4a4a057c00b003603741168051022a29f402c809d044a341c1fb81210172286405787c90da218ac64c88f521fa0a5c06c87270dfa11241bc8083a84a020a057c00b003603741128051022a08b40ad80ae82370c541d3801103a902be005801b01ba0894028851b276a027402c822d1a0e045453e81210c720fdc949842f19de395c6e58def015e354a087c0c31ad20a5202cc0510016037400d8225013a02e436e83f3023604cc08786dd045a089405c8315179218e44ad8e411a7a006402c91b502ca030c3d18d1111d6041c3f287bf16d206ac93281628267046c00d83f30dba014400580dd044a027405c8133021f135c6af81e5021d04ce1168315179218e44ad8e410dba089405c8059236a16440b283930546030c37e85870247395c71e81ac81870a5406189ca8237006c1f986dd00a2002c06e822d044a02e409083fd05b2171421e81750931041e1ba84d307d6185a06ed1f70015033694282b2817308a48fb409d8036002c0288793038e0c54099813080a344ec005401b803607d4005801b05b64f7c89d80f910ce47dc00b805104421a1404e80cb09061f640a481f3030223d41d681670642279c209853b07ca111a04ecdcd1bba2a4c10987a311ca22046dd8d9d255a35d2028c01727be08dc89d810d05b603e48fb821510ce08cca1190d5040e052495d867700a207cc6ee80191526084c68686b915d2357446240518cee37346ee8a93042605b4686401b801644ec43391f7062a006c3ed870f1932) (q (ReplayFast.packedGroup 6 0x2e1436e86a109c2002400280111912082403b85ab010101de03b8c66810301dc62840398012123c27081eb00722db41b4848c8073123c0f586a1007227041b485f08073004403b85a9170a1b742d24009800a123c008829f0b5200e45c280090192138435086dd169233ac06a81eb011e02a4070887101664e7c45188af1c2e0372004c5a9091e2e14008829f03c6031c5bf800b00120654288831707521b44a2f8edc8073004414f848f1fd203240654005800a0764247877b0faa022489940058b4a00142d48b8503b1001600280812266004410f829f091e1efc3e180c90da61b64070830f017217dc13f80390742473c1be80cf109100e636c86d3184200e205cc67f0171038633f8cea81bb339c2d58cf88073004410f87bf0bee00e47ac882f019f28d43c781aa810300147f486d9019d0016008821f053e123c06e8fe901921b4c06580050101037606e848f09c2002c1b18b6281bb004410f829f091e002406e875d018e0016493827f000a228c179884507de1fe206ec48f00220a7c00486d9001603741b189c10022087c1b182f5000a02ca06ec36316d903562478011053e002467485ab19f502e66bf85ab1b8102ce64885ab192502be005812480ef0bd410c867f00090046005848f22660bc400880770b4a1a040ec408f99ee339203bc0d510e202cc89987d50ef2123c044841f01722fec2fe807709c202bc04786e70ce217dc3db87bf0f760c442f3878b047a385c46c88b11166229446889270c361c6c10e850326a903560489132819f328c2d583b0819733b42d58cfe8193066400440c7818e338c66d40c78b562d7a061c945158d02e6247838f0db2447a059cbf70b562f92057cbf90b562f9a047c00b176d01de5e085ab178500be4f78c8a8023023c2e48077015e02e4059822b044618b46fa81eb018e06f4008802507a2030a008c5c9011e004403b80b30456088c057862d1bea222c25681e310b2269c0f780bb018e06f417282e703e207ac31380b90cde1dec01480e901d603940898d57012219a45ce8e15152a1c5429a80e101920c6c44584c31bea11446f385f9156a00bc57d8c4e819304d418d8ccf15ee36042b28c4e818f394c5e240c389b64d5a059c5c9016615b205cc07707d902ce36f877b23e502be03b8011011e172436f92eb129a0714057800f27922bbc917407780ee02ca057c5c90ef61b7c05791f3134d02be0f591d5129a08ac97580110b921b7c15a80af05ca389a059c3f31be902be3bd8df711ee0642008c5c90ef6023c36f890128fe142459c91f303de078c4d382890176116c4df801124a902a63c9912910e207f40ab40a180160da465c409d91ea0ce2049c49d0915023642e94888117022ca1a883b175d022ea1a8c04810f108c9a48b2a810b1b1c93240838452046203fcc4906c6327a03cc22b044600a2039c2fd16e101b6245805184c609e4740404d86d23282025cc9b22e1010620b875e807309fc7ac9261248100be4458df509861364228842519a500b61cf80f280430fcc32286011c822ce436e82e9100a495405384d10b9a12440208a1a803719d42fa864a802f1214243401189661c12006c4bf0ffd002e00881f5002200344dc800d003644ec07c801105b64f7c89e800b1ce20c5400a8017146e51fc7b790bd1672281427588b721e204a4235400d803644ec07c801105b64f7c89e800b1ce2005405680ab0152027c03b801f00e6005c5699321197e176c51b947f1ede003434985a71d923d3c0bb8eb504c240da006ca05197e005400e800d003e25bc01082390f7233642d480ae804332fc50989fd07260f740b8401b8016008400cc82714bd004601c800b003e01342718a5e80170064008800b003617fc40b91f680370044005818b003200443cc800b23ee219c20e802d1ace508c00d8767233900b6005801900220c5489d807f083a219c8fb877f118e1e64110895110ca24a427c885f0052234c5e483ad22f6014c9e0864f006a471c3ac92c50a2d006e005801900220c5489d807f083a21c443391f70efe1e6400b8d672846294486a8a0d0ece04ec156921f075a07c429e804b28624b1c654881318a614e465240198016006400891f710ce0894046881680330064008800b23ee032c064401980221e6400583150efe47dc433913b2252062c34c813f003204ec029835d06b20eb400d8a0f005a2414877836512720f2430883cf005e35bc22289d1089500be29b91e6805b150c299802d14fe0352016c1ef1026113200dc7990efe13bc87783f480334c1464c93030402508c3e48541036e0b12008c0110f2e002c18a91f710ce44ec00d810d112a006434685e90dee29f411991b9005e294200cc00b10ce004489d801b021a22548fb87970032089434487bd0cba3bbc20b93611e4a091c5ba89f08033002c89d801b021a0b6c89e801110e2219c8fb8797002e07d46ee8965042601440c9801712fa006406789b50059014600b800b002221c489d801b05b607d46ee8213227a2594433810d23ee1e5c18a877f06ca014427e895e80a3006411990d5257605b45ec802d8cee021a00dc00b2276219c8fb8011062a01e4123801b019629f4756894b12ce053a00dc0110f2e002c18a913b00f209143bf8867003621f414c401b8022002c18a913b00f2091443387970efe006c31c82988037) (ReplayFast.packedGroup 6 0x8b453e40818b6221b2028c0511d46098480d407b898e183a03cc369152d01d61f48ee680e31ff4955866a80df2334603821718f500de01b8ae706d200fe01b800b007e330202cc5df06e500fe037803f00b2002c0218cc9267a40648738be3225233343b28583042a028419a8caf01f24ab444288a925ce4e0c66a8aa1177d00fe0058071007d006600c822500021ef4658865c80e301bc005816b0b1a016499e9019038e28ec5f187650ec208b4112833501f2210c038899522fe04441eb800b194202845df8caf167e13b40e1407181f2002c2b08ca1014233545df8ccd195e19e4956868b0a2501be02c806980160dbc61440679942131c66a405980162aaa01ec77321e623e423c8215110e4cca01bc03d006e1a9457f405380164604a1d83bc8087002c01fccd7007b002c54d403780162a6c3528369005f002c66b402ba8ba389a014c69120321d84720402599aa33343738cd0803f0a1433e401d91ea025200cc001003235dc0348a1d0dae0fec00e88d5100205446c5401d803201a43028a1d0002093446a4019947620e4021801f0ef600643ca8b1105f221ac2ff880305da0fa427b8861269d006641c804326e628ec72b8001003201ec00e800b282d006641c804326e628ec00c801f0002028c65487012336095a00ec01d004a3aec1348ffc804b09dc1358e7a803b41a474f82711fed006600086df25d64e942ff84ff11a9000651d80191072010c00e8001003f01d4038801f0dbe0b1a00fc01500e201d498982a112e5000600e80191072010c9b98a3b0ef6002c000863505f24d8c3b387690ec2180c8938333003e03443b087670016204c00791b3004a24249198552804b00dc37e8de7001600a200fca3b0032000431a876906661dec005876105f21d9c893883926c600dc0218de7003a4dcc2be8063111a051c48f89090dfa00a2000c00b003a006441c804326e628ec21a842707f610e400f86df006e00940fa915f0a96507c00087f9288e2c446f3824f1cae00aa000c01926e620e421c842707f6007400f86df1476009403283e922be152ca0f81eb11ea1f341fb830905ba32a495e8291100600040e9402581a200f200fc439084e002c00c8633235a247a00ec0191aee0fec21c8069084e457c48f4019806a00ec4018019003e009400c86d7003a00d4401803b10ba1bec4ca8a7d0fee080c21a842708723ab4409891b005e0d3c574402f8fb202dc38c803e804b006436b801d0076009442e87f7086a2282012c019006a200c01d801f813e204c7768052803300d4401803b1476475400f80530452006200fc01f0c5e18a41f483f323aa007401a880314761ef403c865d004a080c2be8065086a109c05786b1260200ec01a8de71cae457c48d854b283e07d4015d023005e00aa012c01f003a1ef4101862f0c5200d4401802505de01ba012c01d003e1ef41028203071600d41fb8a3b07d219744c191d507e601e4317862907ae200c0128bdb08c20814101838b00de1bf4855860d08a207d400288f910e6354c23e8dcb098e37ba012d1430249007e8ea803510063bbc00f86fd0049007e01d8035003e014c114942b0ed22d4c7f7832680a7007c1178e71101a0c9a012d1d5003a00ec0468025085a01942be800b00a607d42744053896200fe8d9854a804b1dec51d803b006a200c8ea8eef003a023442e86fb006e15f42228415121219740128799007e0494014ce5700b1009601d8029121243bc2a18025007f17446f34025807600a41028037006a009472b835d00b100ae05490a2804b00ec0148205006a0d74092401d807e014c314862f07ee0fcc01a88031476475421c8427086a13ec012801d004600d40a3806528964e1497a87650102039c0858d5f1c3e3f2c033941f0dfa00ac81181251cae02a40fa802e805700ac6f34067874612dc2ec885901760a24257402b805607d4033402b8056483c1e6809317ad019e37e8bdf011e019a040c4270872051c97a8765270a13ec01d803501ee166c1d18000805f34e4040802f098e11cc4818cd280031bf40a38427270a13ec21c92f50eca03dc2cd87810b96512c21a808903ea07ac0d880992046049472b80a91a720204000802fa06619048494001898e11cc0178000815340fc7df90af1e0e0d142398c9e813300146f3896d00564334047c37102c1014e01f8435004a0074011803b1d5a21d401e8851243500fe8ea8147004615f401a80531dde200c01d8a3b0112486ca1586df123e10b4092803b0112486c55086fd006a014c6f38e57007e0314484805980b219e4a194059a07e421c78390a3047a11d464f403f8112486c5508e570dfa0af402c803f04b640fa02cc27500b10226012801d00462142040c6791aa101de33c80f28073127c513852b04a62042008c12f025a011487c40098ee61b0c4794005a266002c002868100122ce42d24009800a0024005836b0d02133a004c5a9173a0024002836b00162702004c5a9173a04f400280110d06021446888e706d6002c5ae8f64800b07640048005002216a45c2803916fe21c40f08077173a1b4434a812b0eba2f8c17a809880ef21c40f09129091e00440f587b70f760d8405485f527062d8c45183110f161f7c03b80810b6213b4694408186d2030a03bc369128900e62d4848f170a1b7401c807703d602a203bc48f0b52)))) (q (q (ReplayFast.packedGroup 6 0x4b9c4558887003632e459f8aab1f8a32ba00dc21501964b9c45188af019e385c3fe8369018a2be437285c28007005c0048971042a1f5486b8695224a1d9419a881922722b3405980b100f219bc3b0876324fe000c6dd8d93198217d4973836911462b9c45782db0d0a35ac70b84ed1b8a02040338d3a8007005c3ea90d700121a5489c80b300f249fc0018d9d01960b6c6ba92ad0aae22047ab8899145e350a001c017001225c410a87d5224a1d9419a881922722ea456680b3016201e486b866f0f021d843b1927f0bea4b9c45188ab114a22bc443889d119e013411e83691c2e192400d86eb0dd2000c04791bd01924ab456e806f1b550326568806f1b05023e5618d2f05b64ab46934003898e16b404782f305ee23d439e8a2f0bc6031c29281c90005013644e888719724ab465782db0f562aac026855f145d005e00487d5224a1d9419a8971008a085486b8695016602c43378761103244e486a80c9002e33245df8cc125ce229404288cf0dca009404c92d11941005e06480090faa44943b2833512e2011486b869521aa085440c9139175202cc058866f0f021d8493f801711ea1cf406882db01aa36746dd8d750aae314a06acba90bea4b9c45188a5115e233c6298e17047a192400d86e5018e14a46d58d9317e64b4404c8d2e81a3032c97388a3115e033a00bc0c900121f548928765066a25c402290d70d2a43543318215103244e405980b10ec249fc65485510842034406a801701964b9c45188af01c203644b0844681c34b4470b836915f1005e3ea800912e244943b2833501aa0324068881924fe435c34a8663195210842a880a30bb6011486a87610ec61de495483b507162ddc00b8447154e4b4422b85a6802f4bec00b85a681ab05fc88040d18012028c06482db037e4682064c0090faa44943b2897121ae1a5410a9139016602c43b181f103ea28343d580cb25ce22b441980c9077a0bcc0688369150e29bc6538ac281a32efc59f8ca71941032605980b1001225c410a913910321f5486b869503ea032c97388ad1066228c45791250ec607c43b28a0d0f56475493f8ab30f020ed40678bbf167e032465040cf975208f41b48c5300362b7429480c6819733241b48aec80df1a14033c3e507a900260338009227230a2004c0b100ce08f489c87d51032037405990d70d2a31ec361877324fe31941b48a970cde44943c080cb0dca1b9c64480090036034441180cf115203541188bb100de0bd47f0827b1fb614943eb8ca903ea07a206ac761245a285c6858c3b0b521ecc47040cf80ce02c43ea91250f02435c33780cb0dce322437286c30bea1dcc93f8c650ec24e0c1f18bb107ae48b450b8d0b187616a43d98311218e13b494980ce81a31dcc3b088a527062ec49168a171a1630ec2d48a4680131d8445888af114a4e0c5d8922d142e342c61d85a90f660022065c6c30ffa24bc45888d1114a1c7413392e6816744e40598cd506d22bf2059c0b3016201e43ea90d70cde032c070897105b6035434a82150bea03447e08d870b421872065c0d5019602cc05880790faa435c33791250ec21d943b188190c2617d4070897105b607d4a2f821507160c8c1d48c750d721874455888701ce35ac27680811a6d039e9568d8681c3019c64640cb819603563ea90d70d2a376a065c06701960b6c64640cb816217d43ea9125016601e43c09139019603460fa8dc881971dcc66a8d151b0e1ecc188875681671f5493f8dae80cf0d8c03389c922723352033c3630faa435c34a9139199202c42fa80b307ae1f5486b866f26f649fc89c8cb9065201e440c843b086603740338cc100d2032a033c8a5119e22ac4438709255a32bc1f88ca100ce132c04740b3816201e43ea91250ec649fc89c8363197202cc66485f51f9222ac44380d119824ab49498cae81a307c49508bb9195e4e34065c1f5155502c6058881922720d8c66640c985ea329a058c81919061f548928765066a02c440c9139199a35f4090836915e502c63ea881924fe369406487d51032435c33780790d2e1a544b88215224a1d8c3b080cb1bca37446df86c303e22e3c2d980b11156221c79381f515e502c6311892707b637840588d4881974ab444288a91bca37443618623124e0f6c6f083231a91032640c8c8280f31f548928765103203e419a80790196320a03cc07901921f54892876501f20cd406780f924f9033e1b18c5a80f301e4065c363019101e606487d5224a1d9407c833501962cb40f5807881971f5486b86950faa44943b280f9066a032c280819f01fe03ec08080c9000a08f493f8c6518e2155c27687750f02206486b913918f617d4068843b088210c406780d501bb093c9c083bc81ab38b4810902d204a3da401c833f0bc9034614d802326fe09347f0826d1d15033e0cf90e081971f54892876501f20cd428081f103ea03fa064c7d5224a1d9407c8335227230a40648b3f020a49f465740c98faa44943b280f9066a44e4614876308aa07ac0818cae801b02b444a800c818f031c12d82611cbd031e72e82731ec10316976945f0d39030e2fa84ed070e149a05dc0e723fe06bc00840b98bea05a205bc0b71d2e098480340b784b6148a042c67127064d0404240b38d2a439a02bca3d00ad02a67b7858c814307fc645409f8f9a245a04cc6c50a25023e3628f2c811b) (ReplayFast.packedGroup 6 0x56010836b06d22bfc4058051068639747138015001200b4067801d0afa052c01280191b9900969ea841d01b6199a00ec0210686397400581388013007401588cb06261a5c012800b17522f8c3ec800911e2202a012c02b003a0c4c34b8be30fb2232c00488f1001644a45598ba90042024c036826304f2010a00ec02b0fb2002c00e8ba900a6090c03e401d80521f34005802f218600841b5836915fe1f64012801d03e6120c1de846f03ca0bfc2838de7004e230c6a086f30319009e012802b00420dac1b48aff003a120c005802f218611bc26a80270fb207ac1ee83bd215607d407e823d009e00e401f8b87006a2c4a01cc21509aa2bfc06781eb279a1b9425f87290071013e0158021067212ac47a826d1d02010e1a18e5c807f00a43e687d90056002c01790c300420dac1b48aff003a11bc26a87350cde0094241802703d60f740f290ab03ea03f416d8215007e04740c088f5192e313c4a78419088e0f5c037403f8fb20ef4062821509aa1cd433782f3090607cc19a876900ae37b46ae85f91832377408b8d52804f0794067800b22ba05740bd833923fa1064024401d80521f34010836b005600bc855800b218600941b48aff019e0b6c0f583a11796455402183dd004e04dc1e181db0fd615f495c87a105de027c00e8173235a3c3c1ec8663066a13642158de70ed60c2c3b287691a82152411e878b00ae48cc1a48911108236048158b92804f0ed401340398f1608f46ee867500e200fc7e38f6d207640c40718038807f19d43234027805600841b5836915fe002c01790c3004e0c640148bcb22aa016c4288207004a07ac02191fd21aa1f3416d80cf013e24f447a804f1e1e136462a84331aa6244401f80b680b71f3441083b5059e016c04f402780560094010836b06d22bfc0f5800b005e430c5e591550086075c013866306661dac00e83cd0b4d010e18182cf0f5e010a013c02f00560094010836b06d22bfc01481f507960f4c01390ab03d603f416d8d5d0b2611a49c293350182198c19987651bba46746f38061182202745c940618cea354c023cdcb1b122afc6d8402980561f643bf87cf001600ac02382ff00fa0c0c012872f00c2198c014407da16e5162030c0470e5e1b64005802f21860bfc015802106d60da457f81e513ce1cb4067802503d64f3416d802912c2018425a84bb0b45018622481850889011e015802106d600bc00590c306d22bfc01287d903d607d41de8bcb22aa075c0f282cf0f5e516c00e80430cc6011c39d80612715011e01580250fb200841b5836915fe07ac1de800b03ca516c00e802f22aa430c5e582cf0f5e010c33181d70efe14240fa84d913ee470a021c6db09be1364093401d803a0ce201fc2b11bb900be012802b00420dac1b48aff03ea0b6c3ec877f001649c487c89a3023a00dc1ef802f09aa496429884a10a1202cc3318047007e060447a8c53089e111c346872308325094488801e807f00ac01287d9076a00de07983bc805f43e49388e7105b607ac3bf800b07be029c26a802f09be17a4366818102e623d439884bd088e4e143cd88e8805f0f7c26a87cd24e2047487c831705b61dfc00586630466441410385951aba1db4023802f076a3c3c47a8496805f13542be81830f361a3420d8448805700ac01080d506d61a5c647402b8056232c016c02106d60354647402b80420da406a8a97004a0dac00588fb18f2379c3ec8aa10cea08f4118808b01ba3f92014c8d5286e008400583b5235a024c13784aa804b1b5c010836b06d2035400587d9004a2bfc54b802911961a4404789930c7a163401b808d23aa1d9419a802b01f204441798a6f0006264c3b0917f07ae160c4a28555042a2a1c5688ac30a1e2b5c653402580420dac06a8079191e1a4c55086d70016033c2c6808d1fa5008600580af010a00bc0108025015204641168693011a022401f4025810a00bc0058681199100860058021008607ac59f40218086021401780af00160b6c0678091017202a408c80830cba08541f48d31004215846508cd5177e330404c807d05ea0e7c066402187d234c40028771167200844348cd5177e0094016402188be008205cc085001600bc0cf81a7199102460fa804380860216005808500f200fc34b8cd4810b02e4384800b00f221c4001803f1942021467e8024810b002c03c8871007e1a546668cc9017232840428091177d02e600580cb225221c400180eb0aaa160c6578ccd199202e465c40f3a1f2031491340eb8cfe19e466140e781aa01a603480d181a22a5a057c0d5001603840578c2681c30354040c069010103561b880d506c60dbc0058079155503561b1802e80b3177c02c93e528c1034603c80af191d033e0078088819701e434a803e811f1f44348808e81930f2c1e9866c81670aec86a40b18d3218b4223407f801601fa033c0a10d8a019c1528c48814b3214193403d873200f204ec39f0069021e043922707b9023ea0387a88103000c2c78a9680f3163c001406986d201a203bc7ad089501be65d8ddc80cf1c34050404d8c064ea2025cbaf00ee0282024c0490076111a01ac5f50cea0a3a00dc11f1b61005e01a809c8013029405384e7060e012a001c7d521ae1a5c05887d5224a1e043b0881921ae49fc89c80b300122b344b88695042a005c00181f103ea03d455991d50196)) (q (ReplayFast.packedGroup 6 0x763b587650b4e032422b401b945a36246e58db11736345c27685570949005620e834f195602ac1d9400d80420dac1b4887115fe033c3bf90f924e239c418b8045111200841b5836910e22bfc93380010d12003400e877f001219bc18b90f9042a49c407c8045003e1b8c0ac82db0036005200fca2d246a0b6c067877f03ea16ec07e89331bba007c6c48db11736182c60c40279b62306417a8fea803f01cc00f8389073e306200ec02106d60da44388aff1ce2008c2b9887100420dac3bf83171ce20da457f80231332003487c821505b600043448009003607d400ac02106d6000433780091bde37746a98015008e007a00ac00900420dac5168215000219bc0cd84c7002a0bcc12d8c53088240b200dca2d0cde1554221858b087a066c6f78ddd1aa6131c265801587f24652006c02106d60da44388aff000e39c406790f924e2011444a80010d12517c0f983ab101e177c23386b6800f00841b58369002a2bfc0f5801b001a00841b58369002a2bfc0038e210002002406a800b03ca07d40f9801d004e1dac3b2857d01fa153497f8b91030e017495b86991bce029442c87a701d21054351823d010e24e491a8e57063238dc0254027801200841b5801506d22bfc0fa81f303ca006c00680010cde002c07e8027080e107420c86991bce029442c87a70aa208f43c5808707161a8c8558e570b0e38dc678864c804f00841b58369002a2bfc006857d003a07cc00d800700020024013833303f60e2c4d8802106d60da457f80cf03ea002400586990c7a0294058865d19522c2c06c401d81aa00841b5801506d22bfc00680070002061447a801d191d006e006802106d60da400a8aff000e000400d818511ea00b400ec33508620172006c02106d60da400a8aff004e07d40f5800d03ca470400d88f524e200cc19a401b800e0084063834506860072006c021000e0dac0048001002a0da457f800b0036009c0fa800d04ca0b6c014863d0d1232a46f38551004208f4002800906d6002c00d8007000237bc6c48dcb173636c460c877509da155c363839f189e10bc23b852b1ec6388c2bc833d0c86431a014c1f505b6001410580f3215637bc6c48ddd1b962e6c68b8db109da155c36183990622431c62786a70bee10dc21e8d53221637b2012c00516fa35ac6a2803c801b0bcc16d81f5019e19bc01292f90c7a1a6407981eb03d202b400688950eca0cd407c80191bdd009e00a802c804b07941a94015a25203540008081000615543ea802106d221c403c86950b06162401b8005001f2adc01083110f660024010836915fa00841b48d1915ba2bcc5768ad10f1a030a003c00f002a44a4003800280474be4597822110a10076740827320090056073800f00020054004869900420dac6f3836915fe002c052817300160024010836b06d22bfc0f2815d067218b4313822d0cba08946f79273082a11442f38cef1bd90056010836b06d22bfc0b98014803342ac10580051b12377468b8dcb17361b0c5258399119e237c38e88830dca4ab4a0a8db0802b0004073801500420dac1b48aff03ea0014344800f0cde002c9388339066a24fc10a87691bba345c0e781eb03e605745cd94150732177c04b401580420dac1b482db15fd003e077802106d20354072800f066e0342007c0e501e203bc0078023000200841b480d524260cd454b8235028e474400580150d121e6a00ac7a500050006004802106d6002c00a826304b6095411e834100320094000809300a2413c01d8f3f01a644040519313061201e41718de72246007419a80288003002400a826304aa00841a08019004a0d1412d800b076a389c7c48f3f21c60054131825b00420d141da8f8903b6002412a834100320094713803b047a0dac0058155078615fc6f3800126520072012d43711aa3fe417091488033008400a834504aa098c1b5836901aa002c00c88d51eba3cfc19c8a9702fa000c6474019804200541a2825b04c6002c00c82b51c4e46b47c44019804200541a0823d04b6098c1b5800b01ce089c11080250126014482792271e7e0064880893f066a379c0208850804b002c0128027235a389a013c02503b6002c95c915d24e10096010801504c60d1412d83b51f110056004802106d60da406a800b002a017c13c8273112e389c71a8e311c66009404983bb01ae45740fd8f21004e0a7c17d82bf057a47cc77c80bd00623f1c95f80ed270e06cc9e680550b6e15fc913920d18e20284595806700fe069403d4027802a09e4004805f1c4e225c06b81fb20020084012809306d60da406a830905c630240138a97046205ec35190e7190e395c891838a804f005413c805f1c4e002406b830905c6302444b81fb00420094049800b22ba073c1b583350eca03bc8918027203205540ae8e570da607d40bd86a3066201da014d21b02b9009e17187650ed2448c80c91cd1cad009600a805f1015005607380151d1e00841b5836900322bfc03180650012035400581e503d623d48af833524e23c8404987650ed20e141da8bcb07661e847e3901105de400405f8665207e3be472b85c322d900762be8c45083a3f9c44a4015802a0074016801d00420dac0048def00420dac1b4801d15fe018c33c8de70492026a00ec0e100332f8c03c91d4802b0084005880b00a20d0c72e801520321e4407080791565) (q (ReplayFast.packedGroup 5 0x5c3af866f00260a6c0248b510986172c943912f05ea2ffa009c57d00650036073802106d60da40058001175221c457f80110672001ca14800305d61fe40f5801300ea00348fe4011801e1d943b5802106d60da4073800b00022ea44388aff000e07ac0fa800305d64704a149227048602d40558d5f0302457420b854f0065003e073800b00022ea400380ab048600841b5836910e22bfca14800305d61fe40f58333066a04746af8075046600362b98126800f039c000800b00f9000e07380010016453ca289180800303540348007076a006c010801900020dac1b48aff0006110c2c187a50d2a00343bf8095044e003c938831701760e4492b80b3148a2e140dc8010801f00841b5836900322bfc00185830b1200142aa80010d2a0054006800e803700841b5836900322bfc00185830b12001400086950886155400a800d003602540079271062e011405d90d50721006e1da800680330054005800d000e0004004802106d601e406786991bce0f0c31e823d03ea372c00c85cb1bde006c21783b5004d006e010836b001201e4000801505b600346f386990c7a001c0fa8dcb1bde306417a8d891b62155c11e83b520190066010836b001200040038015001a01e46f386990016006411e879b159a177400d8443003a43e40ef80de803b00840058007002a033c000800d159a002403c86990f360dac6f3823d0c7a07ac00c85dd003610dc21782db000a0894313822d0bba1e6c6128cef07ba077c71781f680371dfc005903503be43e418b88d723a1006616d807903ea10246e5401580160034566800700020024010836b06d244a457f8699019e15f431e8653002a43e493883170c5a197420a804d003211944bd4019a206166c91540158002001c010836b225200346f3823d00121a6431e800b22aa2f2c8c187af0d46395c94c9002801b001c010836b06d2002c4388aff001a005430380190afa1074a0a83672241006600a8607000e002c006915500420dac1b4887115fe033c00086890786006419a833903a21d941d980ab05de016432c8d5a80330064010836b06d221c40c08afe803300841b580090002001c1b4887115fe00340fa82db1bde1a246ee86c3001607ac00a860721562f2c8aa820b0cde006447a8c530f5e01ac0398cbf19e6074402c81f91aa600943128c0c803300841b5800900020da44388aff001a07d416d80f91bde1a240f580150c0e19bc1798018802b0034004800b000e2ac4010836b06d221c457f80cf0036505400a8769023a0cd200dc00b0012001c010836b06d221c457f800d03ea2ac45e582db00021a2420781eb03ae007419a80f90035) (ReplayFast.packedGroup 2 0x2c010836906d60004a1480e700062ea40038871016a0bac57f9227238207d40f5800f000a1074019400580420dac073800b00022ea4438836915fe004419c80cf000e02ac006865d0012008c33d800305d650a491390ab05b6082c0fa800503d60f746f7824310a2003c3b591c1016a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34202 : (runProg 6 (evenMask 217) (s34202,get4 s34202 0) p34202).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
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
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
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
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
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
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6181 := (m.poolC false [10, 18] [57] 0 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6437 := (m.poolC false [18, 46] [57] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6697 := (m.poolC false [43, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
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
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h80 h84 h94 h96 h100 h109 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s34202 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3388,Z7576,(R u1 Z7 1)⟩,⟨(R u65 Z840 65),(R (R Z4588 u63 63) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1757,Z5299,Z1757,Z1757⟩,⟨(R u121 Z2538 121),Z6022,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z269,Z3708,Z7796,Z269⟩,⟨Z1044,Z4780,Z1044,Z1044⟩,⟨Z1949,Z5410,Z1949,Z1949⟩,⟨(R u20 Z2681 20),Z6809,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨Z453,Z3881,Z453,Z453⟩,⟨(R u96 Z1222 96),Z4921,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2136,(R (R Z5571 u63 63) u127 127),Z2136,Z2136⟩,⟨Z2874,Z6990,Z2874,Z2874⟩⟩,⟨⟨(R u80 Z585 80),Z4280,(R u80 Z585 80),(R u80 Z585 80)⟩,⟨Z1471,Z5042,Z1471,Z1471⟩,⟨(R u100 Z2279 100),Z5784,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3018,Z7241,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3505,Z7608,(R u65 Z30 65)⟩,⟨Z895,Z4668,Z895,Z895⟩,⟨Z1817,Z5322,Z1817,Z1817⟩,⟨Z2585,Z6182,Z2585,Z2585⟩⟩,⟨⟨(R u71 Z319 71),Z3764,Z7838,(R u71 Z319 71)⟩,⟨Z1077,Z4806,Z1077,Z1077⟩,⟨(R u7 Z1986 7),(R (R Z5463 u63 63) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2741,Z6850,Z2741,Z2741⟩⟩,⟨⟨Z482,Z4024,Z482,Z482⟩,⟨(R u121 Z1277 121),Z4945,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2188,Z5713,Z2188,Z2188⟩,⟨(R Z2904 u64 64),Z7105,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z657,Z4316,Z657,Z657⟩,⟨Z1553,Z5198,Z1553,Z1553⟩,⟨(R (R u109 Z2344 109) u125 125),Z5808,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨(R u28 Z3091 28),Z7274,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3574,Z7641,(R u65 Z67 65)⟩,⟨Z954,(R (R Z4707 u63 63) u127 127),Z954,Z954⟩,⟨(R u100 Z1863 100),Z5366,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2623,Z6717,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z338 7),Z3806,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1123 u94 94),Z4856,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2024,(R (R Z5493 u63 63) u127 127),Z2024,Z2024⟩,⟨(R u62 Z2781 62),Z6887,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z518,Z4067,Z518,Z518⟩,⟨(R u28 Z1346 28),Z4969,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2228,Z5741,Z2228,Z2228⟩,⟨(R u57 Z2933 57),Z7168,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4366 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1666 1),Z5225,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2388 126),Z5847,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R u62 Z3192 62),Z7308,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3644,Z7727,(R Z163 u36 36)⟩,⟨(R u28 (R u20 Z978 20) 28),Z4734,(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,⟨(R u109 Z1905 109),Z5385,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2659,Z6757,Z2659,Z2659⟩⟩,⟨⟨(R u1 Z392 1),Z3840,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1163 71),Z4885,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2072,Z5542,Z2072,Z2072⟩,⟨(R u126 Z2818 126),Z6906,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z548,Z4216,Z548,Z548⟩,⟨Z1393,Z5014,Z1393,Z1393⟩,⟨Z2252,Z5768,Z2252,Z2252⟩,⟨(R u121 Z2955 121),Z7216,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u80 Z785 80),(R (R Z4552 u63 63) u127 127),(R u80 Z785 80),(R u80 Z785 80)⟩,⟨(R Z1735 u36 36),Z5270,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2477 u16 16) u64 64),(R (R Z5865 u63 63) u127 127),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3326,Z7497,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3424,Z7581,(R u1 Z18 1)⟩,⟨(R u65 Z849 65),Z4602,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1779,Z5304,Z1779,Z1779⟩,⟨(R u121 Z2547 121),Z6050,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z289,Z3715,Z7821,Z289⟩,⟨Z1053,Z4788,Z1053,Z1053⟩,⟨Z1954,(R (R Z5414 u63 63) u127 127),Z1954,Z1954⟩,⟨(R u100 Z2695 100),Z6813,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨Z461,Z3939,Z461,Z461⟩,⟨(R Z1231 u84 84),Z4930,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2157,Z5579,Z2157,Z2157⟩,⟨Z2878,Z7040,Z2878,Z2878⟩⟩,⟨⟨Z599,Z4294,Z599,Z599⟩,⟨Z1490,(R (R Z5046 u63 63) u127 127),Z1490,Z1490⟩,⟨(R u100 Z2285 100),(R (R Z5788 u63 63) u127 127),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u57 Z3032 57),Z7246,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3524,Z7621,(R u65 Z34 65)⟩,⟨Z908,Z4678,Z908,Z908⟩,⟨(R u100 Z1849 100),(R (R Z5326 u63 63) u127 127),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2596,Z6395,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z324 71),Z3780,Z7845,(R u71 Z324 71)⟩,⟨Z1087,Z4811,Z1087,Z1087⟩,⟨(R u7 Z1995 7),Z5469,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2758,Z6866,Z2758,Z2758⟩⟩,⟨⟨Z486,Z4036,Z486,Z486⟩,⟨Z1288,Z4949,Z1288,Z1288⟩,⟨Z2198,Z5718,Z2198,Z2198⟩,⟨Z2911,Z7116,Z2911,Z2911⟩⟩,⟨⟨(R Z676 u16 16),Z4334,(R Z676 u16 16),(R Z676 u16 16)⟩,⟨(R u96 Z1581 96),Z5203,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2348,Z5812,Z2348,Z2348⟩,⟨(R Z3119 u92 92),Z7278,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3593,Z7684,(R u65 Z71 65)⟩,⟨(R Z964 u84 84),Z4714,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u100 Z1867 100),Z5371,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2635,Z6723,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z361 71),Z3824,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1128 u94 94),Z4862,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2050,(R (R Z5498 u63 63) u127 127),Z2050,Z2050⟩,⟨(R u62 Z2789 62),Z6892,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z525,Z4084,Z525,Z525⟩,⟨Z1367,Z4975,Z1367,Z1367⟩,⟨Z2236,(R (R Z5746 u63 63) u127 127),Z2236,Z2236⟩,⟨(R u57 Z2940 57),Z7177,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z723 7),Z4407,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1695 65),Z5231,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2394 126),(R (R Z5851 u63 63) u127 127),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨(R u126 Z3201 126),Z7339,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3651,Z7732,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u20 Z982 20),Z4745,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u109 Z1914 109),Z5398,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨Z2663,Z6761,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z421 65),Z3861,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1171 71),Z4891,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2080,Z5547,Z2080,Z2080⟩,⟨Z2831,Z6915,Z2831,Z2831⟩⟩,⟨⟨Z555,Z4232,Z555,Z555⟩,⟨(R u28 (R u20 Z1402 20) 28),Z5018,(R u28 (R u20 Z1402 20) 28),(R u28 (R u20 Z1402 20) 28)⟩,⟨Z2261,Z5772,Z2261,Z2261⟩,⟨(R u121 Z2962 121),Z7223,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u80 Z795 80),Z4564,(R u80 Z795 80),(R u80 Z795 80)⟩,⟨(R u100 Z1741 100),Z5274,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u80 Z2484 80),Z5869,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3351,Z7506,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3430,Z7586,(R u65 Z22 65)⟩,⟨(R u65 Z856 65),Z4614,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1790 u36 36),Z5308,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2556,Z6090,Z2556,Z2556⟩⟩,⟨⟨Z294,Z3754,Z7825,Z294⟩,⟨Z1060,Z4793,Z1060,Z1060⟩,⟨Z1972,Z5421,Z1972,Z1972⟩,⟨Z2703,Z6817,Z2703,Z2703⟩⟩,⟨⟨Z472,Z3986,Z472,Z472⟩,⟨(R u57 Z1248 57),Z4934,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2167,(R (R Z5583 u63 63) u127 127),Z2167,Z2167⟩,⟨Z2885,Z7051,Z2885,Z2885⟩⟩,⟨⟨Z631,Z4302,Z631,Z631⟩,⟨(R (R Z1498 u94 94) u125 125),Z5051,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2291,Z5800,Z2291,Z2291⟩,⟨(R u121 Z3047 121),Z7261,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3531,Z7625,(R u1 Z40 1)⟩,⟨(R Z912 u84 84),Z4688,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u100 Z1854 100),Z5334,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2607,Z6441,Z2607,Z2607⟩⟩,⟨⟨(R u71 Z328 71),Z3786,Z7849,(R u71 Z328 71)⟩,⟨Z1101,Z4819,Z1101,Z1101⟩,⟨(R u71 Z2012 71),Z5474,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2767 u125 125),Z6875,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z490,Z4044,Z490,Z490⟩,⟨Z1322,Z4955,Z1322,Z1322⟩,⟨Z2217,Z5732,Z2217,Z2217⟩,⟨Z2922,Z7127,Z2922,Z2922⟩⟩,⟨⟨(R u80 Z680 80),Z4350,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1591,(R (R Z5207 u63 63) u127 127),Z1591,Z1591⟩,⟨(R u62 Z2365 62),(R (R Z5816 u63 63) u127 127),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7285,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3611,Z7709,(R u7 (R u1 Z99 1) 7)⟩,⟨Z969,(R (R Z4720 u63 63) u127 127),Z969,Z969⟩,⟨Z1871,Z5376,Z1871,Z1871⟩,⟨Z2645,Z6734,Z2645,Z2645⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z3828,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u7 Z1139 7),(R (R Z4867 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u100 Z2057 100),(R (R Z5505 u63 63) u127 127),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u126 Z2803 126),Z6896,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z535,Z4111,Z535,Z535⟩,⟨Z1384,Z5002,Z1384,Z1384⟩,⟨Z2240,Z5750,Z2240,Z2240⟩,⟨(R u57 Z2945 57),Z7186,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z4418 u63 63) u127 127),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u65 Z1703 65),Z5258,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u109 Z2428 109),(R (R Z5856 u63 63) u127 127),(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨(R u126 Z3301 126),Z7384,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3675,Z7781,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u20 Z986 20),Z4768,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1926,(R (R Z5402 u63 63) u127 127),Z1926,Z1926⟩,⟨Z2667,Z6794,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z428 65),Z3868,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1177,Z4896,Z1177,Z1177⟩,⟨(R u121 (R u109 Z2115 109) 121),Z5552,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨Z2854,Z6951,Z2854,Z2854⟩⟩,⟨⟨(R u28 Z566 28),Z4246,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u28 (R u20 Z1409 20) 28),Z5027,(R u28 (R u20 Z1409 20) 28),(R u28 (R u20 Z1409 20) 28)⟩,⟨(R u100 Z2270 100),Z5776,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7227,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u96 (R u80 Z800 80) 96),Z4575,(R u96 (R u80 Z800 80) 96),(R u96 (R u80 Z800 80) 96)⟩,⟨(R u100 Z1749 100),Z5283,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2501,Z5883,Z2501,Z2501⟩,⟨Z3373,Z7517,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3454,Z7602,(R u65 Z26 65)⟩,⟨(R u20 Z877 20),Z4650,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u100 Z1796 100),(R (R Z5312 u63 63) u127 127),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2579,Z6142,Z2579,Z2579⟩⟩,⟨⟨Z298,Z3759,Z7830,Z298⟩,⟨Z1073,Z4799,Z1073,Z1073⟩,⟨Z1976,Z5457,Z1976,Z1976⟩,⟨(R Z2714 u84 84),Z6833,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨Z478,Z4012,Z478,Z478⟩,⟨(R u121 Z1270 121),Z4938,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2183,Z5708,Z2183,Z2183⟩,⟨Z2897,Z7082,Z2897,Z2897⟩⟩,⟨⟨(R u109 Z641 109),(R (R Z4309 u63 63) u127 127),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u62 Z1510 62),(R (R Z5055 u63 63) u127 127),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u109 Z2334 109),Z5804,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨(R u121 Z3060 121),Z7266,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3566,Z7629,(R u65 Z63 65)⟩,⟨(R Z916 u84 84),Z4696,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u100 Z1859 100),Z5338,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2612,Z6526,Z2612,Z2612⟩⟩,⟨⟨(R u71 Z332 71),Z3799,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1108,Z4849,Z1108,Z1108⟩,⟨(R u71 Z2019 71),(R (R Z5480 u63 63) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2772,Z6881,Z2772,Z2772⟩⟩,⟨⟨Z503,Z4058,Z503,Z503⟩,⟨(R (R Z1340 u92 92) u94 94),Z4962,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2223,Z5736,Z2223,Z2223⟩,⟨Z2927,Z7158,Z2927,Z2927⟩⟩,⟨⟨(R u80 Z691 80),Z4358,(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u96 (R u80 Z1642 80) 96),Z5215,(R u96 (R u80 Z1642 80) 96),(R u96 (R u80 Z1642 80) 96)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z5841,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨(R u62 Z3183 62),Z7289,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3632,Z7717,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z974 20),(R (R Z4729 u63 63) u127 127),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u109 Z1899 109),Z5380,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2652,Z6744,Z2652,Z2652⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z3833,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u7 Z1146 7),Z4873,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u100 Z2068 100),Z5532,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u126 Z2812 126),Z6900,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z543,(R (R Z4120 u63 63) u127 127),Z543,Z543⟩,⟨(R Z1389 u92 92),Z5009,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2245,Z5757,Z2245,Z2245⟩,⟨(R u121 Z2949 121),Z7204,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z746 71),Z4536,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1720,Z5265,Z1720,Z1720⟩,⟨(R u109 Z2440 109),Z5860,(R u109 Z2440 109),(R u109 Z2440 109)⟩,⟨(R u126 (R u96 Z3305 96) 126),Z7394,(R u126 (R u96 Z3305 96) 126),(R u126 (R u96 Z3305 96) 126)⟩⟩⟩,⟨⟨⟨Z247,Z3691,Z7790,Z247⟩,⟨(R u28 (R u20 Z990 20) 28),Z4774,(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,⟨Z1937,Z5406,Z1937,Z1937⟩,⟨(R u20 Z2673 20),Z6804,(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨Z440,Z3876,Z440,Z440⟩,⟨(R Z1206 u32 32),(R (R Z4900 u63 63) u127 127),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u121 Z2123 121),Z5567,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2863,Z6969,Z2863,Z2863⟩⟩,⟨⟨(R u80 Z577 80),Z4256,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1447,Z5038,Z1447,Z1447⟩,⟨Z2274,Z5780,Z2274,Z2274⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7236,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u80 Z806 80),Z4580,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u100 Z1753 100),Z5294,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u57 Z2518 57),Z5977,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3382,Z7537,Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3390,Z7577,(R u1 Z12 1)⟩,⟨(R u65 Z843 65),Z4594,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1758,Z5300,Z1758,Z1758⟩,⟨(R u121 Z2541 121),Z6030,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z270,Z3710,Z7809,Z270⟩,⟨Z1046,Z4781,Z1046,Z1046⟩,⟨Z1951,(R (R Z5411 u63 63) u127 127),Z1951,Z1951⟩,⟨(R u20 Z2684 20),Z6810,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨Z456,Z3899,Z456,Z456⟩,⟨(R u96 Z1223 96),Z4922,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2141,Z5574,Z2141,Z2141⟩,⟨(R Z2875 u127 127),Z7020,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z587,Z4286,Z587,Z587⟩,⟨Z1472,Z5043,Z1472,Z1472⟩,⟨(R u100 Z2282 100),(R (R Z5785 u63 63) u127 127),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u57 Z3020 57),Z7243,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3509,Z7612,(R u65 Z31 65)⟩,⟨Z897,(R (R Z4670 u63 63) u127 127),Z897,Z897⟩,⟨(R u100 Z1846 100),Z5323,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2586,Z6183,Z2586,Z2586⟩⟩,⟨⟨(R u71 Z320 71),Z3775,Z7842,(R u71 Z320 71)⟩,⟨Z1078,Z4807,Z1078,Z1078⟩,⟨(R u7 Z1987 7),Z5464,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2743,Z6854,Z2743,Z2743⟩⟩,⟨⟨Z483,Z4026,Z483,Z483⟩,⟨(R u121 Z1279 121),Z4946,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2189,Z5714,Z2189,Z2189⟩,⟨Z2905,Z7107,Z2905,Z2905⟩⟩,⟨⟨Z660,Z4328,Z660,Z660⟩,⟨(R Z1574 u32 32),Z5199,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R u109 Z2345 109) u125 125),Z5809,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨(R Z3092 u64 64),Z7275,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3585,Z7671,(R u65 Z68 65)⟩,⟨Z956,(R (R Z4708 u63 63) u127 127),Z956,Z956⟩,⟨(R u100 Z1864 100),Z5367,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2625,Z6718,Z2625,Z2625⟩⟩,⟨⟨(R u7 Z340 7),Z3808,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1124 u94 94),(R (R Z4858 u63 63) u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2030,Z5494,Z2030,Z2030⟩,⟨(R u62 Z2783 62),Z6888,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z519,Z4068,Z519,Z519⟩,⟨(R u28 Z1347 28),Z4972,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2230,(R (R Z5742 u63 63) u127 127),Z2230,Z2230⟩,⟨(R u57 Z2935 57),Z7169,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4368 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1672 1),Z5228,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2390 126),Z5848,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u62 Z3193 62),Z7325,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3645,Z7728,(R u100 Z182 100)⟩,⟨(R u28 (R u20 Z979 20) 28),Z4736,(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,⟨(R u109 Z1908 109),Z5388,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨Z2660,Z6758,Z2660,Z2660⟩⟩,⟨⟨(R u1 Z398 1),Z3854,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1165 71),Z4886,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u100 Z2073 100),Z5544,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2821,Z6909,Z2821,Z2821⟩⟩,⟨⟨(R u28 Z549 28),Z4220,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u28 (R u20 Z1396 20) 28),Z5015,(R u28 (R u20 Z1396 20) 28),(R u28 (R u20 Z1396 20) 28)⟩,⟨Z2254,Z5769,Z2254,Z2254⟩,⟨(R u121 Z2956 121),Z7218,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u96 (R u80 Z787 80) 96),Z4554,(R u96 (R u80 Z787 80) 96),(R u96 (R u80 Z787 80) 96)⟩,⟨(R Z1736 u36 36),Z5271,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2478 u16 16) u64 64),Z5866,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3328,Z7498,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3425,Z7582,(R u65 Z19 65)⟩,⟨(R u65 Z851 65),Z4604,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1787 u36 36),Z5305,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 Z2548 121),Z6066,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z291,Z3716,Z7822,Z291⟩,⟨Z1054,Z4789,Z1054,Z1054⟩,⟨Z1956,Z5415,Z1956,Z1956⟩,⟨Z2697,Z6814,Z2697,Z2697⟩⟩,⟨⟨Z467,Z3947,Z467,Z467⟩,⟨Z1235,Z4931,Z1235,Z1235⟩,⟨Z2159,(R (R Z5580 u63 63) u127 127),Z2159,Z2159⟩,⟨Z2881,Z7042,Z2881,Z2881⟩⟩,⟨⟨Z620,Z4298,Z620,Z620⟩,⟨(R (R Z1495 u94 94) u125 125),Z5048,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u100 Z2286 100),Z5796,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R u57 Z3033 57),Z7247,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3527,Z7622,(R u1 Z36 1)⟩,⟨Z909,Z4680,Z909,Z909⟩,⟨(R u100 Z1850 100),Z5330,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2599,Z6414,Z2599,Z2599⟩⟩,⟨⟨(R u71 Z325 71),Z3782,Z7846,(R u71 Z325 71)⟩,⟨Z1088,(R (R Z4812 u63 63) u127 127),Z1088,Z1088⟩,⟨(R u7 Z1996 7),Z5470,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2761,Z6868,Z2761,Z2761⟩⟩,⟨⟨Z487,Z4038,Z487,Z487⟩,⟨(R u28 Z1291 28),Z4950,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2207,Z5719,Z2207,Z2207⟩,⟨Z2913,Z7117,Z2913,Z2913⟩⟩,⟨⟨Z677,Z4342,Z677,Z677⟩,⟨(R u96 Z1582 96),Z5204,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u62 Z2360 62),(R (R Z5813 u63 63) u127 127),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R Z3120 u92 92),Z7281,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩⟩,⟨⟨⟨Z87,Z3594,Z7686,Z87⟩,⟨(R Z966 u84 84),Z4716,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u100 Z1868 100),(R (R Z5372 u63 63) u127 127),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2637,Z6725,Z2637,Z2637⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z3825,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1129,Z4864,Z1129,Z1129⟩,⟨(R Z2052 u36 36),Z5500,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u62 Z2790 62),Z6893,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z526,Z4094,Z526,Z526⟩,⟨Z1378,Z4976,Z1378,Z1378⟩,⟨Z2237,Z5747,Z2237,Z2237⟩,⟨(R u57 Z2942 57),Z7179,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z725 7),Z4408,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1698 65),Z5232,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2401,(R (R Z5852 u63 63) u127 127),Z2401,Z2401⟩,⟨(R u126 Z3202 126),Z7367,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3661,Z7771,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u20 Z983 20),Z4746,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1920,Z5399,Z1920,Z1920⟩,⟨Z2664,Z6763,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z422 65),Z3862,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1172 71),Z4892,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2083,Z5548,Z2083,Z2083⟩,⟨Z2832,Z6916,Z2832,Z2832⟩⟩,⟨⟨(R u28 Z556 28),Z4236,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u28 (R u20 Z1403 20) 28),Z5019,(R u28 (R u20 Z1403 20) 28),(R u28 (R u20 Z1403 20) 28)⟩,⟨(R Z2266 u36 36),(R (R Z5773 u63 63) u127 127),(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨(R u121 Z2963 121),Z7224,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u96 (R u80 Z796 80) 96),Z4566,(R u96 (R u80 Z796 80) 96),(R u96 (R u80 Z796 80) 96)⟩,⟨Z1743,Z5275,Z1743,Z1743⟩,⟨(R u80 Z2487 80),(R (R Z5870 u63 63) u127 127),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3353,Z7507,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3443,Z7587,(R u65 Z23 65)⟩,⟨Z859,Z4616,Z859,Z859⟩,⟨(R u100 Z1792 100),(R (R Z5309 u63 63) u127 127),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2560,Z6118,Z2560,Z2560⟩⟩,⟨⟨Z295,Z3756,Z7826,Z295⟩,⟨Z1067,Z4796,Z1067,Z1067⟩,⟨Z1973,Z5424,Z1973,Z1973⟩,⟨(R u100 Z2704 100),Z6818,(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨Z473,Z3990,Z473,Z473⟩,⟨(R u57 Z1251 57),Z4935,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2169,Z5584,Z2169,Z2169⟩,⟨Z2888,Z7052,Z2888,Z2888⟩⟩,⟨⟨(R u109 Z632 109),Z4303,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R Z1499 u125 125),Z5052,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u109 Z2323 109),(R (R Z5801 u63 63) u127 127),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u121 Z3048 121),Z7262,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3534,Z7626,(R u1 Z42 1)⟩,⟨(R Z913 u84 84),(R (R Z4690 u63 63) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u100 Z1856 100),Z5335,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2608,Z6442,Z2608,Z2608⟩⟩,⟨⟨(R u71 Z329 71),Z3787,Z7850,(R u71 Z329 71)⟩,⟨Z1102,Z4820,Z1102,Z1102⟩,⟨(R u71 Z2013 71),Z5476,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2769 u125 125),Z6878,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z491,(R (R Z4046 u63 63) u127 127),Z491,Z491⟩,⟨(R (R Z1336 u92 92) u94 94),Z4956,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2219,Z5733,Z2219,Z2219⟩,⟨Z2923,Z7140,Z2923,Z2923⟩⟩,⟨⟨(R u80 Z682 80),Z4352,(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R Z1605 u127 127),Z5208,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u62 Z2367 62),Z5838,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7286,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3612,Z7714,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z971 20),Z4724,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z1893 u45 45),Z5377,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2646,Z6735,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z366 71),Z3829,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1141 7),Z4869,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u100 Z2061 100),Z5506,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u126 Z2806 126),Z6897,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z538,Z4114,Z538,Z538⟩,⟨Z1386,Z5005,Z1386,Z1386⟩,⟨Z2241,(R (R Z5752 u63 63) u127 127),Z2241,Z2241⟩,⟨(R u57 Z2946 57),Z7187,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z4420 u63 63) u127 127),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u65 Z1704 65),Z5261,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u109 Z2429 109),Z5857,(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨(R u126 Z3302 126),Z7388,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3677,Z7785,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u28 (R u20 Z987 20) 28),Z4769,(R u28 (R u20 Z987 20) 28),(R u28 (R u20 Z987 20) 28)⟩,⟨Z1928,Z5403,Z1928,Z1928⟩,⟨Z2668,Z6795,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z430 65),Z3873,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1182,(R (R Z4897 u63 63) u127 127),Z1182,Z1182⟩,⟨(R u121 Z2117 121),Z5557,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2855,Z6953,Z2855,Z2855⟩⟩,⟨⟨(R u80 Z573 80),Z4248,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R u28 Z1410 28),(R (R Z5028 u63 63) u127 127),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2271,Z5777,Z2271,Z2271⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7233,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u96 (R u80 Z801 80) 96),Z4576,(R u96 (R u80 Z801 80) 96),(R u96 (R u80 Z801 80) 96)⟩,⟨(R u100 Z1750 100),(R (R Z5284 u63 63) u127 127),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2507,Z5954,Z2507,Z2507⟩,⟨Z3375,Z7518,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3456,Z7603,(R u65 Z27 65)⟩,⟨(R u20 Z879 20),Z4654,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u100 Z1797 100),Z5317,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2581,Z6150,Z2581,Z2581⟩⟩,⟨⟨(R u7 Z304 7),Z3760,Z7831,(R u7 Z304 7)⟩,⟨Z1074,Z4802,Z1074,Z1074⟩,⟨Z1977,Z5458,Z1977,Z1977⟩,⟨Z2719,Z6835,Z2719,Z2719⟩⟩,⟨⟨Z479,Z4014,Z479,Z479⟩,⟨(R u121 Z1271 121),Z4941,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2185,Z5710,Z2185,Z2185⟩,⟨(R Z2899 u64 64),Z7083,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u109 Z644 109),(R (R Z4310 u63 63) u127 127),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u62 Z1518 62),(R (R Z5056 u63 63) u127 127),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u109 Z2336 109),Z5805,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨(R Z3069 u127 127),Z7267,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3568,Z7630,(R u65 Z64 65)⟩,⟨Z917,Z4698,Z917,Z917⟩,⟨(R u100 Z1860 100),(R (R Z5339 u63 63) u127 127),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2613,Z6695,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z333 71),Z3801,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1109,Z4853,Z1109,Z1109⟩,⟨(R u71 Z2021 71),Z5488,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 Z2774 62),Z6883,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z514,Z4059,Z514,Z514⟩,⟨Z1341,Z4963,Z1341,Z1341⟩,⟨Z2224,(R (R Z5737 u63 63) u127 127),Z2224,Z2224⟩,⟨Z2928,Z7164,Z2928,Z2928⟩⟩,⟨⟨(R u80 Z693 80),Z4360,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u96 (R u80 Z1652 80) 96),Z5216,(R u96 (R u80 Z1652 80) 96),(R u96 (R u80 Z1652 80) 96)⟩,⟨(R u126 (R u109 Z2382 109) 126),(R (R Z5842 u63 63) u127 127),(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,⟨(R u62 Z3189 62),Z7290,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3633,Z7721,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 (R u20 Z975 20) 28),(R (R Z4730 u63 63) u127 127),(R u28 (R u20 Z975 20) 28),(R u28 (R u20 Z975 20) 28)⟩,⟨Z1900,(R (R Z5381 u63 63) u127 127),Z1900,Z1900⟩,⟨Z2655,Z6750,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z370 71),Z3835,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1149 7),Z4874,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u100 Z2069 100),Z5535,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u126 Z2813 126),Z6903,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z544,Z4190,Z544,Z544⟩,⟨(R Z1390 u92 92),Z5010,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2246,Z5758,Z2246,Z2246⟩,⟨(R u121 Z2951 121),Z7206,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z748 71),Z4540,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1729,Z5266,Z1729,Z1729⟩,⟨(R Z2452 u127 127),(R (R Z5861 u63 63) u127 127),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨(R u126 (R u96 Z3306 96) 126),Z7490,(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩⟩,⟨⟨⟨Z263,Z3694,Z7792,Z263⟩,⟨(R u20 Z993 20),Z4775,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1942,(R (R Z5407 u63 63) u127 127),Z1942,Z1942⟩,⟨(R u20 Z2675 20),Z6805,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨Z447,Z3877,Z447,Z447⟩,⟨(R u96 Z1210 96),Z4901,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u121 Z2125 121),Z5568,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2864,Z6970,Z2864,Z2864⟩⟩,⟨⟨(R u80 Z579 80),Z4259,(R u80 Z579 80),(R u80 Z579 80)⟩,⟨Z1461,Z5039,Z1461,Z1461⟩,⟨(R u100 Z2276 100),Z5781,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7237,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z811,Z4582,Z811,Z811⟩,⟨(R u100 Z1754 100),Z5295,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u57 Z2521 57),Z5978,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3384,Z7543,Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3415,Z7579,(R u1 Z14 1)⟩,⟨(R u65 Z845 65),Z4596,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1763,Z5301,Z1763,Z1763⟩,⟨(R u121 Z2542 121),Z6034,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z286,Z3712,Z7811,Z286⟩,⟨Z1050,Z4782,Z1050,Z1050⟩,⟨Z1952,Z5412,Z1952,Z1952⟩,⟨(R Z2687 u36 36),Z6811,(R Z2687 u36 36),(R Z2687 u36 36)⟩⟩,⟨⟨Z459,Z3911,Z459,Z459⟩,⟨Z1224,Z4926,Z1224,Z1224⟩,⟨Z2145,Z5575,Z2145,Z2145⟩,⟨(R Z2876 u127 127),Z7033,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u80 Z590 80),Z4290,(R u80 Z590 80),(R u80 Z590 80)⟩,⟨Z1485,Z5044,Z1485,Z1485⟩,⟨(R u100 Z2283 100),Z5786,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R u57 Z3021 57),Z7244,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3512,Z7614,(R u65 Z32 65)⟩,⟨Z899,(R (R Z4672 u63 63) u127 127),Z899,Z899⟩,⟨(R u100 Z1847 100),Z5324,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2589,Z6198,Z2589,Z2589⟩⟩,⟨⟨(R u71 Z321 71),Z3776,Z7843,(R u71 Z321 71)⟩,⟨Z1079,Z4809,Z1079,Z1079⟩,⟨(R u7 Z1990 7),Z5466,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2744,Z6857,Z2744,Z2744⟩⟩,⟨⟨Z484,Z4028,Z484,Z484⟩,⟨(R u121 Z1280 121),Z4947,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2194,Z5715,Z2194,Z2194⟩,⟨Z2907,Z7113,Z2907,Z2907⟩⟩,⟨⟨Z669,Z4330,Z669,Z669⟩,⟨(R (R Z1578 u32 32) u63 63),Z5201,(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨(R (R u109 Z2346 109) u125 125),(R (R Z5810 u63 63) u127 127),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3105,Z7276,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3589,Z7676,(R u65 Z69 65)⟩,⟨Z958,Z4710,Z958,Z958⟩,⟨(R u100 Z1865 100),Z5369,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2632,Z6719,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z341 7),Z3809,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1126 u94 94),Z4859,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2038,Z5495,Z2038,Z2038⟩,⟨(R u62 Z2786 62),Z6889,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z522,Z4080,Z522,Z522⟩,⟨(R u28 Z1349 28),Z4973,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2232,Z5743,Z2232,Z2232⟩,⟨(R u57 Z2938 57),Z7171,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z720 7),Z4384,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1692 65),Z5229,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2391 126),(R (R Z5849 u63 63) u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨(R (R u62 Z3194 62) u64 64),Z7329,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3647,Z7729,(R u100 Z185 100)⟩,⟨(R u20 Z980 20),Z4737,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1909,(R (R Z5389 u63 63) u127 127),Z1909,Z1909⟩,⟨Z2661,Z6759,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z415 65),Z3859,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1167 71),Z4887,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u100 Z2074 100),Z5545,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2825,Z6911,Z2825,Z2825⟩⟩,⟨⟨Z550,Z4228,Z550,Z550⟩,⟨(R u28 Z1397 28),Z5016,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2255,Z5770,Z2255,Z2255⟩,⟨(R u121 Z2957 121),Z7219,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u96 (R u80 Z790 80) 96),Z4556,(R u96 (R u80 Z790 80) 96),(R u96 (R u80 Z790 80) 96)⟩,⟨(R u100 Z1739 100),Z5272,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R (R Z2479 u16 16) u64 64),(R (R Z5867 u63 63) u127 127),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3335,Z7499,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3427,Z7584,(R u65 Z20 65)⟩,⟨(R u65 Z853 65),Z4608,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1788 u36 36),(R (R Z5306 u63 63) u127 127),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u121 Z2550 121),Z6074,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z292,Z3729,Z7823,Z292⟩,⟨Z1056,Z4790,Z1056,Z1056⟩,⟨Z1957,(R (R Z5416 u63 63) u127 127),Z1957,Z1957⟩,⟨(R u100 Z2698 100),Z6815,(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨Z469,Z3959,Z469,Z469⟩,⟨(R u57 Z1239 57),Z4932,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2161,Z5581,Z2161,Z2161⟩,⟨Z2882,Z7048,Z2882,Z2882⟩⟩,⟨⟨Z628,Z4299,Z628,Z628⟩,⟨(R (R Z1496 u94 94) u125 125),Z5049,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2287,Z5798,Z2287,Z2287⟩,⟨(R u57 Z3034 57),Z7258,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3528,Z7623,(R u1 Z37 1)⟩,⟨Z910,Z4682,Z910,Z910⟩,⟨(R u100 Z1851 100),Z5331,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2602,Z6435,Z2602,Z2602⟩⟩,⟨⟨(R u71 Z326 71),Z3783,Z7847,(R u71 Z326 71)⟩,⟨Z1093,Z4815,Z1093,Z1093⟩,⟨(R u71 Z2007 71),Z5471,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2764,Z6869,Z2764,Z2764⟩⟩,⟨⟨Z488,Z4040,Z488,Z488⟩,⟨(R u28 Z1302 28),(R (R Z4951 u63 63) u127 127),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2210,Z5723,Z2210,Z2210⟩,⟨Z2916,Z7123,Z2916,Z2916⟩⟩,⟨⟨(R Z678 u16 16),Z4346,(R Z678 u16 16),(R Z678 u16 16)⟩,⟨(R u96 Z1584 96),Z5205,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u62 Z2362 62),Z5814,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R Z3121 u92 92),Z7283,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩⟩,⟨⟨⟨Z88,Z3596,Z7702,Z88⟩,⟨(R Z967 u84 84),(R (R Z4718 u63 63) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u100 Z1869 100),Z5373,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2638,Z6726,Z2638,Z2638⟩⟩,⟨⟨(R u71 Z363 71),Z3826,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1132 7),Z4865,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2053 u36 36),(R (R Z5502 u63 63) u127 127),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u62 Z2792 62),Z6894,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z529,Z4096,Z529,Z529⟩,⟨Z1379,Z4977,Z1379,Z1379⟩,⟨Z2238,Z5748,Z2238,Z2238⟩,⟨(R u57 Z2943 57),Z7183,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4411,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u65 Z1700 65),Z5233,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2423 u45 45),Z5854,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨(R u126 Z3207 126),Z7379,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3663,Z7777,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 (R u20 Z984 20) 28),Z4747,(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,⟨Z1924,Z5400,Z1924,Z1924⟩,⟨Z2665,Z6766,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z424 65),Z3863,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1174 71),(R (R Z4893 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2086 57),Z5549,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2851 u63 63),Z6928,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u28 Z560 28),Z4240,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u28 Z1404 28),(R (R Z5020 u63 63) u127 127),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R Z2267 u36 36),Z5774,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7225,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u80 Z797 80),Z4570,(R u80 Z797 80),(R u80 Z797 80)⟩,⟨Z1744,(R (R Z5276 u63 63) u127 127),Z1744,Z1744⟩,⟨(R u80 Z2493 80),(R (R Z5871 u63 63) u127 127),(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3355,Z7510,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3451,Z7598,(R u65 Z24 65)⟩,⟨Z864,(R (R Z4618 u63 63) u127 127),Z864,Z864⟩,⟨(R u100 Z1793 100),Z5310,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2573,Z6134,Z2573,Z2573⟩⟩,⟨⟨Z296,Z3757,Z7828,Z296⟩,⟨Z1070,Z4797,Z1070,Z1070⟩,⟨Z1974,(R (R Z5430 u63 63) u127 127),Z1974,Z1974⟩,⟨(R u100 Z2706 100),Z6827,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨Z476,Z4008,Z476,Z476⟩,⟨(R u121 Z1265 121),(R (R Z4936 u63 63) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2175,(R (R Z5585 u63 63) u127 127),Z2175,Z2175⟩,⟨Z2890,Z7065,Z2890,Z2890⟩⟩,⟨⟨(R u109 Z635 109),Z4306,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u62 Z1507 62),(R (R Z5053 u63 63) u127 127),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u109 Z2328 109),Z5802,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u121 Z3058 121),Z7263,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3550,Z7627,(R u1 Z44 1)⟩,⟨(R Z914 u84 84),(R (R Z4691 u63 63) u127 127),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u100 Z1857 100),Z5336,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2610,Z6443,Z2610,Z2610⟩⟩,⟨⟨(R u71 Z330 71),Z3789,Z7851,(R u71 Z330 71)⟩,⟨Z1103,Z4824,Z1103,Z1103⟩,⟨(R u71 Z2016 71),Z5478,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2770 u125 125),Z6879,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z492,(R (R Z4048 u63 63) u127 127),Z492,Z492⟩,⟨(R (R Z1337 u92 92) u94 94),Z4959,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2221,Z5734,Z2221,Z2221⟩,⟨Z2925,Z7143,Z2925,Z2925⟩⟩,⟨⟨Z683,Z4354,Z683,Z683⟩,⟨(R u96 (R u80 Z1640 80) 96),Z5211,(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨(R u62 Z2368 62),Z5839,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨(R u62 Z3181 62),Z7287,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3613,Z7715,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 (R u20 Z972 20) 28),(R (R Z4726 u63 63) u127 127),(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,⟨Z1894,Z5378,Z1894,Z1894⟩,⟨Z2649,Z6737,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z367 71),Z3830,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1143 7),Z4870,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u100 Z2062 100),(R (R Z5507 u63 63) u127 127),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u126 Z2807 126),Z6898,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z540,Z4116,Z540,Z540⟩,⟨Z1387,Z5006,Z1387,Z1387⟩,⟨Z2242,Z5754,Z2242,Z2242⟩,⟨(R u57 Z2947 57),Z7202,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z742 71),Z4516,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1706,Z5262,Z1706,Z1706⟩,⟨Z2432,Z5858,Z2432,Z2432⟩,⟨(R u126 (R u96 Z3303 96) 126),Z7392,(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3689,Z7788,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u28 (R u20 Z988 20) 28),Z4770,(R u28 (R u20 Z988 20) 28),(R u28 (R u20 Z988 20) 28)⟩,⟨Z1931,Z5404,Z1931,Z1931⟩,⟨(R u20 Z2670 20),Z6802,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u65 Z431 65),Z3874,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u20 Z1195 20),Z4898,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u121 Z2119 121),(R (R Z5558 u63 63) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2857,Z6954,Z2857,Z2857⟩⟩,⟨⟨Z574,(R (R Z4250 u63 63) u127 127),Z574,Z574⟩,⟨(R u28 (R u20 Z1414 20) 28),Z5036,(R u28 (R u20 Z1414 20) 28),(R u28 (R u20 Z1414 20) 28)⟩,⟨Z2272,(R (R Z5778 u63 63) u127 127),Z2272,Z2272⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7234,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u96 (R u80 Z803 80) 96),Z4578,(R u96 (R u80 Z803 80) 96),(R u96 (R u80 Z803 80) 96)⟩,⟨(R u100 Z1751 100),Z5292,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u57 Z2509 57),Z5958,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3378,Z7520,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3458,Z7604,(R u65 Z28 65)⟩,⟨(R u20 Z880 20),Z4658,(R u20 Z880 20),(R u20 Z880 20)⟩,⟨(R u100 Z1799 100),Z5318,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2582,Z6158,Z2582,Z2582⟩⟩,⟨⟨(R u7 Z317 7),Z3762,Z7832,(R u7 Z317 7)⟩,⟨Z1075,Z4803,Z1075,Z1075⟩,⟨(R u7 Z1981 7),Z5461,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2735,Z6837,Z2735,Z2735⟩⟩,⟨⟨Z480,Z4016,Z480,Z480⟩,⟨(R u121 Z1274 121),Z4942,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2186,Z5711,Z2186,Z2186⟩,⟨(R Z2900 u64 64),Z7084,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z646,(R (R Z4311 u63 63) u127 127),Z646,Z646⟩,⟨(R u62 Z1519 62),Z5194,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u109 Z2339 109),(R (R Z5806 u63 63) u127 127),(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3071,Z7271,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3569,Z7631,(R u65 Z65 65)⟩,⟨(R u20 Z926 20),Z4704,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u100 Z1861 100),Z5363,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2619,Z6697,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z335 7),Z3803,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1114,Z4854,Z1114,Z1114⟩,⟨(R u71 Z2022 71),Z5490,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 Z2777 62),Z6884,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z515,Z4062,Z515,Z515⟩,⟨(R u28 Z1342 28),Z4964,(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2225,Z5739,Z2225,Z2225⟩,⟨Z2929,Z7165,Z2929,Z2929⟩⟩,⟨⟨(R Z703 u94 94),Z4362,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),Z5219,(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,⟨(R u126 (R u109 Z2384 109) 126),Z5845,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨(R u62 Z3190 62),Z7291,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3635,Z7723,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 Z976 20),(R (R Z4731 u63 63) u127 127),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u109 Z1902 109),Z5383,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨Z2656,Z6751,Z2656,Z2656⟩⟩,⟨⟨Z387,Z3837,Z387,Z387⟩,⟨(R u71 Z1158 71),(R (R Z4875 u63 63) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2070,Z5540,Z2070,Z2070⟩,⟨(R u126 Z2815 126),Z6904,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z545,Z4196,Z545,Z545⟩,⟨(R Z1391 u92 92),(R (R Z5011 u63 63) u127 127),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2248,Z5759,Z2248,Z2248⟩,⟨(R u121 Z2952 121),Z7213,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z749 71),Z4548,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1732,(R (R Z5267 u63 63) u127 127),Z1732,Z1732⟩,⟨Z2454,(R (R Z5862 u63 63) u127 127),Z2454,Z2454⟩,⟨Z3317,Z7492,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z267,Z3696,Z7793,Z267⟩,⟨Z1023,Z4777,Z1023,Z1023⟩,⟨Z1945,Z5408,Z1945,Z1945⟩,⟨Z2677,Z6806,Z2677,Z2677⟩⟩,⟨⟨Z450,Z3878,Z450,Z450⟩,⟨Z1212,(R (R Z4902 u63 63) u127 127),Z1212,Z1212⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5569,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R Z2872 u127 127),Z6978,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z581,Z4274,Z581,Z581⟩,⟨Z1469,Z5040,Z1469,Z1469⟩,⟨(R u100 Z2277 100),(R (R Z5782 u63 63) u127 127),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7239,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z817 1),Z4584,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1755,Z5296,Z1755,Z1755⟩,⟨(R u57 Z2522 57),Z5979,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3385,Z7566,Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3422,Z7580,(R u1 Z16 1)⟩,⟨(R u65 Z847 65),Z4598,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1765,(R (R Z5302 u63 63) u127 127),Z1765,Z1765⟩,⟨(R u121 Z2544 121),Z6047,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z288,Z3713,Z7817,Z288⟩,⟨Z1051,(R (R Z4783 u63 63) u127 127),Z1051,Z1051⟩,⟨Z1953,Z5413,Z1953,Z1953⟩,⟨Z2693,Z6812,Z2693,Z2693⟩⟩,⟨⟨Z460,Z3935,Z460,Z460⟩,⟨(R u96 Z1228 96),Z4927,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2151,(R (R Z5576 u63 63) u127 127),Z2151,Z2151⟩,⟨(R Z2877 u127 127),Z7036,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R Z596 u92 92),Z4292,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1487,Z5045,Z1487,Z1487⟩,⟨Z2284,(R (R Z5787 u63 63) u127 127),Z2284,Z2284⟩,⟨(R u57 Z3022 57),Z7245,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3519,Z7615,(R u65 Z33 65)⟩,⟨Z907,Z4674,Z907,Z907⟩,⟨(R u100 Z1848 100),Z5325,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2590,Z6387,Z2590,Z2590⟩⟩,⟨⟨(R u71 Z322 71),Z3778,Z7844,(R u71 Z322 71)⟩,⟨Z1082,Z4810,Z1082,Z1082⟩,⟨(R u7 Z1993 7),Z5467,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2746,Z6858,Z2746,Z2746⟩⟩,⟨⟨Z485,Z4030,Z485,Z485⟩,⟨Z1282,Z4948,Z1282,Z1282⟩,⟨Z2196,(R (R Z5716 u63 63) u127 127),Z2196,Z2196⟩,⟨Z2910,Z7114,Z2910,Z2910⟩⟩,⟨⟨(R Z675 u16 16),Z4332,(R Z675 u16 16),(R Z675 u16 16)⟩,⟨(R u96 Z1580 96),Z5202,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R (R u109 Z2347 109) u125 125),Z5811,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3118,Z7277,Z3118,Z3118⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3591,Z7683,(R u65 Z70 65)⟩,⟨Z961,Z4712,Z961,Z961⟩,⟨(R u100 Z1866 100),Z5370,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2634,Z6720,Z2634,Z2634⟩⟩,⟨⟨(R u7 Z344 7),Z3823,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1127 u94 94),Z4861,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2044,Z5496,Z2044,Z2044⟩,⟨(R u62 Z2787 62),Z6890,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z523,Z4082,Z523,Z523⟩,⟨Z1358,Z4974,Z1358,Z1358⟩,⟨Z2235,Z5745,Z2235,Z2235⟩,⟨(R u57 Z2939 57),Z7175,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z722 7),Z4388,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1694 65),Z5230,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2393 126),Z5850,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R u126 Z3200 126),Z7330,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3649,Z7731,(R Z188 u84 84)⟩,⟨(R u28 (R u20 Z981 20) 28),Z4744,(R u28 (R u20 Z981 20) 28),(R u28 (R u20 Z981 20) 28)⟩,⟨(R u109 Z1911 109),Z5397,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨Z2662,Z6760,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z418 65),Z3860,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1169 71),(R (R Z4888 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u100 Z2075 100),Z5546,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2826,Z6912,Z2826,Z2826⟩⟩,⟨⟨(R u28 Z554 28),Z4230,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u28 Z1398 28),Z5017,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2258,Z5771,Z2258,Z2258⟩,⟨(R u121 Z2961 121),Z7220,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u96 (R u80 Z794 80) 96),Z4562,(R u96 (R u80 Z794 80) 96),(R u96 (R u80 Z794 80) 96)⟩,⟨(R u100 Z1740 100),Z5273,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R (R Z2480 u16 16) u64 64),(R (R Z5868 u63 63) u127 127),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3337,Z7500,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3428,Z7585,(R u65 Z21 65)⟩,⟨(R u65 Z854 65),Z4612,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1789 u36 36),Z5307,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u121 Z2551 121),Z6082,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z293,Z3732,Z7824,Z293⟩,⟨Z1058,Z4792,Z1058,Z1058⟩,⟨Z1971,(R (R Z5417 u63 63) u127 127),Z1971,Z1971⟩,⟨(R u100 Z2700 100),Z6816,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨Z470,Z3974,Z470,Z470⟩,⟨(R u57 Z1242 57),Z4933,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2162,Z5582,Z2162,Z2162⟩,⟨Z2884,Z7049,Z2884,Z2884⟩⟩,⟨⟨(R u109 Z629 109),Z4300,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5050 u63 63) u127 127),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u100 Z2288 100),Z5799,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R u121 Z3046 121),Z7260,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3530,Z7624,(R u1 Z39 1)⟩,⟨(R Z911 u84 84),Z4684,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u100 Z1852 100),Z5333,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2605,Z6437,Z2605,Z2605⟩⟩,⟨⟨(R u71 Z327 71),Z3784,Z7848,(R u71 Z327 71)⟩,⟨Z1098,Z4816,Z1098,Z1098⟩,⟨(R u71 Z2010 71),(R (R Z5472 u63 63) u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2766 u125 125),Z6872,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z489,Z4042,Z489,Z489⟩,⟨Z1313,Z4952,Z1313,Z1313⟩,⟨Z2212,(R (R Z5724 u63 63) u127 127),Z2212,Z2212⟩,⟨Z2917,Z7126,Z2917,Z2917⟩⟩,⟨⟨(R u80 Z679 80),Z4348,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u96 Z1585 96),Z5206,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u62 Z2364 62),(R (R Z5815 u63 63) u127 127),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R Z3123 u92 92),Z7284,(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3610,Z7703,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z968 u84 84),(R (R Z4719 u63 63) u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u100 Z1870 100),Z5375,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2643,Z6731,Z2643,Z2643⟩⟩,⟨⟨(R u71 Z364 71),Z3827,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1137 7),Z4866,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2055 u36 36),Z5504,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u126 Z2800 126),Z6895,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z531,Z4107,Z531,Z531⟩,⟨Z1381,(R (R Z4978 u63 63) u127 127),Z1381,Z1381⟩,⟨Z2239,(R (R Z5749 u63 63) u127 127),Z2239,Z2239⟩,⟨(R u57 Z2944 57),Z7185,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4416,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u65 Z1701 65),(R (R Z5234 u63 63) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2426 u63 63),Z5855,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨(R u126 (R (R Z3210 u94 94) u125 125) 126),Z7381,(R u126 (R (R Z3210 u94 94) u125 125) 126),(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3665,Z7780,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 (R u20 Z985 20) 28),(R (R Z4750 u63 63) u127 127),(R u28 (R u20 Z985 20) 28),(R u28 (R u20 Z985 20) 28)⟩,⟨Z1925,Z5401,Z1925,Z1925⟩,⟨Z2666,Z6793,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z427 65),Z3866,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1175 71),Z4895,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2112 121),(R (R Z5550 u63 63) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2852,Z6947,Z2852,Z2852⟩⟩,⟨⟨(R u28 Z562 28),Z4244,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u28 (R u20 Z1408 20) 28),Z5022,(R u28 (R u20 Z1408 20) 28),(R u28 (R u20 Z1408 20) 28)⟩,⟨Z2269,Z5775,Z2269,Z2269⟩,⟨Z2965,Z7226,Z2965,Z2965⟩⟩,⟨⟨(R u96 (R u80 Z798 80) 96),Z4574,(R u96 (R u80 Z798 80) 96),(R u96 (R u80 Z798 80) 96)⟩,⟨Z1746,Z5278,Z1746,Z1746⟩,⟨(R u80 Z2495 80),(R (R Z5872 u63 63) u127 127),(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3372,Z7516,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3452,Z7601,(R u65 Z25 65)⟩,⟨(R u20 Z875 20),(R (R Z4620 u63 63) u127 127),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u100 Z1794 100),(R (R Z5311 u63 63) u127 127),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2576,Z6138,Z2576,Z2576⟩⟩,⟨⟨Z297,Z3758,Z7829,Z297⟩,⟨Z1072,(R (R Z4798 u63 63) u127 127),Z1072,Z1072⟩,⟨Z1975,Z5454,Z1975,Z1975⟩,⟨(R u100 Z2709 100),Z6831,(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨Z477,Z4010,Z477,Z477⟩,⟨(R u121 Z1268 121),Z4937,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2177,(R (R Z5586 u63 63) u127 127),Z2177,Z2177⟩,⟨Z2894,Z7066,Z2894,Z2894⟩⟩,⟨⟨(R u109 Z638 109),Z4308,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R u62 Z1509 62),Z5054,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u109 Z2330 109),Z5803,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨(R u121 Z3059 121),Z7264,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3564,Z7628,(R u65 Z62 65)⟩,⟨Z915,(R (R Z4692 u63 63) u127 127),Z915,Z915⟩,⟨(R u100 Z1858 100),Z5337,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2611,Z6445,Z2611,Z2611⟩⟩,⟨⟨(R u71 Z331 71),Z3797,Z7852,(R u71 Z331 71)⟩,⟨Z1105,(R (R Z4825 u63 63) u127 127),Z1105,Z1105⟩,⟨(R u71 Z2018 71),Z5479,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2771 u125 125),Z6880,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z493,Z4056,Z493,Z493⟩,⟨(R Z1339 u94 94),Z4960,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2222,Z5735,Z2222,Z2222⟩,⟨Z2926,Z7156,Z2926,Z2926⟩⟩,⟨⟨(R u80 Z689 80),Z4356,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u96 Z1641 96),Z5212,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z5840,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨(R u62 Z3182 62),Z7288,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3620,Z7716,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z973 20),(R (R Z4728 u63 63) u127 127),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z1897 u45 45),Z5379,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2651,Z6743,Z2651,Z2651⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z3831,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u7 Z1145 7),Z4871,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u100 Z2067 100),(R (R Z5508 u63 63) u127 127),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u126 Z2809 126),Z6899,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z541,(R (R Z4118 u63 63) u127 127),Z541,Z541⟩,⟨(R Z1388 u92 92),Z5008,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2243,Z5755,Z2243,Z2243⟩,⟨(R u57 Z2948 57),Z7203,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z745 71),Z4532,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1712,Z5264,Z1712,Z1712⟩,⟨(R u109 Z2438 109),(R (R Z5859 u63 63) u127 127),(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨(R u126 Z3304 126),Z7393,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3690,Z7789,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u20 Z989 20),Z4773,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1936,Z5405,Z1936,Z1936⟩,⟨Z2671,Z6803,Z2671,Z2671⟩⟩,⟨⟨Z436,Z3875,Z436,Z436⟩,⟨(R u20 Z1201 20),Z4899,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5566,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨Z2858,Z6957,Z2858,Z2858⟩⟩,⟨⟨Z576,Z4254,Z576,Z576⟩,⟨(R (R u28 Z1417 28) u32 32),Z5037,(R (R u28 Z1417 28) u32 32),(R (R u28 Z1417 28) u32 32)⟩,⟨(R u100 Z2273 100),Z5779,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7235,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u96 (R u80 Z804 80) 96),Z4579,(R u96 (R u80 Z804 80) 96),(R u96 (R u80 Z804 80) 96)⟩,⟨(R u100 Z1752 100),Z5293,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u57 Z2512 57),Z5962,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3380,Z7521,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3501,Z7607,(R u65 Z29 65)⟩,⟨Z882,Z4666,Z882,Z882⟩,⟨Z1805,Z5321,Z1805,Z1805⟩,⟨Z2584,Z6181,Z2584,Z2584⟩⟩,⟨⟨(R u71 Z318 71),Z3763,Z7835,(R u71 Z318 71)⟩,⟨Z1076,Z4804,Z1076,Z1076⟩,⟨(R u7 Z1984 7),Z5462,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2740,Z6838,Z2740,Z2740⟩⟩,⟨⟨Z481,Z4022,Z481,Z481⟩,⟨(R u121 Z1276 121),Z4943,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2187,Z5712,Z2187,Z2187⟩,⟨(R Z2902 u64 64),Z7096,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z652,(R (R Z4312 u63 63) u127 127),Z652,Z652⟩,⟨(R u62 Z1520 62),Z5197,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R u109 Z2342 109) u125 125),Z5807,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨(R u28 Z3081 28),Z7273,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3570,Z7632,(R u65 Z66 65)⟩,⟨Z943,(R (R Z4706 u63 63) u127 127),Z943,Z943⟩,⟨(R u100 Z1862 100),Z5364,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2620,Z6713,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z337 7),Z3805,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1115,Z4855,Z1115,Z1115⟩,⟨(R u71 Z2023 71),Z5491,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z2780 62),Z6885,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z517,Z4064,Z517,Z517⟩,⟨(R u28 Z1344 28),(R (R Z4965 u63 63) u127 127),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2226,Z5740,Z2226,Z2226⟩,⟨Z2930,Z7166,Z2930,Z2930⟩⟩,⟨⟨Z705,Z4364,Z705,Z705⟩,⟨(R u1 Z1663 1),(R (R Z5221 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2386 126),(R (R Z5846 u63 63) u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R u62 Z3191 62),Z7292,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩⟩,⟨⟨⟨Z141,Z3639,Z7726,Z141⟩,⟨(R u20 Z977 20),(R (R Z4732 u63 63) u127 127),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1903,Z5384,Z1903,Z1903⟩,⟨Z2657,Z6753,Z2657,Z2657⟩⟩,⟨⟨(R u1 Z389 1),Z3839,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1161 71),Z4883,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2071,(R (R Z5541 u63 63) u127 127),Z2071,Z2071⟩,⟨(R u126 Z2816 126),Z6905,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z546,Z4200,Z546,Z546⟩,⟨(R Z1392 u92 92),Z5012,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2249,(R (R Z5760 u63 63) u127 127),Z2249,Z2249⟩,⟨(R u121 Z2953 121),Z7214,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4550 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1734 u36 36),Z5268,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2459,Z5864,Z2459,Z2459⟩,⟨Z3321,Z7494,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z268,Z3707,Z7795,Z268⟩,⟨Z1032,Z4778,Z1032,Z1032⟩,⟨Z1948,Z5409,Z1948,Z1948⟩,⟨(R u20 Z2679 20),Z6807,(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨Z452,Z3879,Z452,Z452⟩,⟨(R u96 Z1217 96),(R (R Z4903 u63 63) u127 127),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5570,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R Z2873 u127 127),Z6980,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u80 Z583 80),Z4278,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1470,(R (R Z5041 u63 63) u127 127),Z1470,Z1470⟩,⟨Z2278,Z5783,Z2278,Z2278⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7240,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4586 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1756,(R (R Z5297 u63 63) u127 127),Z1756,Z1756⟩,⟨(R u121 Z2535 121),Z5994,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3386,Z7567,Z3386,Z3386⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34202 ok34202)
