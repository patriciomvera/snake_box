import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def s21972 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 98967589650476) (lf 90117) (lf 90117)) (node (lf 1450121) (lf 134700912541728) (lf 1450121) (lf 1450121)) (lf 112713566560397) (lf 3211559)) (node (node (lf 112161730035853) (lf 954862083760619572) (lf 112161730035853) (lf 112161730035853)) (node (lf 12148170899) (lf 936823495189987336) (lf 12148170899) (lf 12148170899)) (lf 135804653068487) (lf 3342681)) (node (node (lf 963870386017198226) (lf 128655343566906) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1414162721943142426) (lf 7453250299084138692628) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 13208400242012121219110) (lf 981886979388424203)) (node (node (lf 1564833) (lf 13691027532) (lf 1564833) (lf 1564833)) (node (lf 55531042021443) (lf 6789194546121779052586) (lf 55531042021443) (lf 55531042021443)) (lf 8120901689) (lf 954846691940007960))) (node (node (node (lf 872488965) (lf 11543314476) (lf 872488965) (lf 872488965)) (node (lf 1053944578930204834) (lf 134702523154488) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 6375989323) (lf 3391797)) (node (node (lf 5436219409) (lf 1053941276905127988) (lf 5436219409) (lf 5436219409)) (node (lf 99517816152213) (lf 5903633720499123699724) (lf 99517816152213) (lf 99517816152213)) (lf 12691760790363645214744) (lf 3408231)) (node (node (lf 48929945329673) (lf 954868680964603968) (lf 48929945329673) (lf 48929945329673)) (node (lf 12684992669) (lf 747680007421476886) (lf 12684992669) (lf 12684992669)) (lf 1941739) (lf 983051)) (node (node (lf 106113677893785) (lf 1053958868151615572) (lf 106113677893785) (lf 106113677893785)) (node (lf 954875284410613892) (lf 909828285704781880) (lf 954875284410613892) (lf 954875284410613892)) (lf 991297) (lf 94568469331996))) (node (node (node (lf 11074183301) (lf 11543560236) (lf 11074183301) (lf 11074183301)) (node (lf 8707709976289488486564) (lf 5903624711100845686792) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14430150867) (lf 3547567)) (node (node (lf 83418980732527781374738436) (lf 918834387595395126) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7010591510958326464662) (lf 738667310608580620) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 999920078253801626) (lf 3506547)) (node (node (lf 828750302635262088) (lf 105559962189888) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1564855) (lf 765699903489130528) (lf 1564855) (lf 1564855)) (lf 130857723101360) (lf 98966247473176)) (node (node (lf 55528894275619) (lf 983140) (lf 55528894275619) (lf 55528894275619)) (lf 48933166964745) (lf 3326221) (lf 837755300651417628))) (node (node (node (lf 221195) (lf 7822284277342989189172) (lf 221195) (lf 221195)) (node (lf 11215908654132681342992) (lf 6493992579054663139336) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 117112149942421) (lf 3490125)) (node (node (lf 6641530511650192507012) (lf 1053942376416755766) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 66524816023577) (lf 7453340366678639755276) (lf 66524816023577) (lf 66524816023577)) (lf 6913040483) (lf 85768618082315)) (node (node (lf 1279039888305635340) (lf 117654589980744) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 869298094524989600) (lf 7010591500505180471332) (lf 869298094524989600) (lf 869298094524989600)) (lf 1859763) (lf 105563317338136)) (node (node (lf 12416508069) (lf 1103489669972656136) (lf 12416508069) (lf 12416508069)) (lf 128656552321218) (lf 3293463) (lf 954848889621086236)))) (node (node (node (node (lf 155655) (lf 7896026213243641315372) (lf 155655) (lf 155655)) (node (lf 58827026571307) (lf 1103496268921569316) (lf 58827026571307) (lf 58827026571307)) (lf 114912724033677) (lf 3326247)) (node (node (lf 385031) (lf 963869284357554228) (lf 385031) (lf 385031)) (node (lf 12550824099) (lf 6051198665889813790732) (lf 12550824099) (lf 12550824099)) (lf 1108003719927611542) (lf 3473755)) (node (node (lf 31337759301653) (lf 102262635282490) (lf 31337759301653) (lf 31337759301653)) (node (lf 855787295844155546) (lf 882786896731209748) (lf 855787295844155546) (lf 855787295844155546)) (lf 1630363545429098570) (lf 12885426187)) (node (node (lf 1826971) (lf 112158239916108) (lf 1826971) (lf 1826971)) (node (lf 55530236715013) (lf 7305793452179133595690) (lf 55530236715013) (lf 55530236715013)) (lf 2007229) (lf 981868288362102808))) (node (node (node (lf 1409392645) (lf 7896161321232462676012) (lf 1409392645) (lf 1409392645)) (node (lf 26941055131661) (lf 134703328460868) (lf 26941055131661) (lf 26941055131661)) (lf 7449862223) (lf 3522869)) (node (node (lf 10134659219) (lf 864791188845625398) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424759956) (lf 675616915825278988) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 50033349713947) (lf 3391851)) (node (node (lf 48932092911641) (lf 117660629778496) (lf 48932092911641) (lf 48932092911641)) (node (lf 34638576148527) (lf 828744800714293270) (lf 34638576148527) (lf 34638576148527)) (lf 1941677) (lf 7895909108658213191704)) (node (node (lf 2885984291) (lf 14362116182) (lf 2885984291) (lf 2885984291)) (node (lf 98530627489893313900199942) (lf 891820484265033796) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 3293443) (lf 774704905868115996))) (node (node (node (lf 73735) (lf 1053936878858616876) (lf 73735) (lf 73735)) (node (lf 8707709976289488437388) (lf 5903633718300100444168) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 14698602707) (lf 3293509)) (node (node (lf 99516339626131) (lf 954863184614424630) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653869361651826838) (lf 7231889365801174908940) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 14832853197) (lf 3408249)) (node (node (lf 10404368996933625331722) (lf 105561170165824) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 35738356162593) (lf 7453313356075991760928) (lf 35738356162593) (lf 35738356162593)) (lf 811091) (lf 819738699897421848)) (node (node (lf 12148056227) (lf 8053899364) (lf 12148056227) (lf 12148056227)) (lf 48933703852041) (lf 3260687) (lf 864776897073512476))) (node (node (node (lf 42334217805837) (lf 864790092555223092) (lf 42334217805837) (lf 42334217805837)) (node (lf 12953460909) (lf 7453250292487068925960) (lf 12953460909) (lf 12953460909)) (lf 9003002017000365523092) (lf 3342673)) (node (node (lf 7822230220957683957892) (lf 864793391090106426) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953526455) (lf 8781559983183671934988) (lf 12953526455) (lf 12953526455)) (lf 7181492323) (lf 864785690750451723)) (node (node (lf 86322065875085) (lf 119854821228616) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033746499) (lf 6789167522324991524902) (lf 5033746499) (lf 5033746499)) (lf 2007221) (lf 864774699392434200)) (node (node (lf 11879637129) (lf 1103503963624030216) (lf 11879637129) (lf 11879637129)) (lf 44535388921925) (lf 3244315) (lf 963856090218020892)))) (node (node (node (node (lf 77978150488493595035746308) (lf 102266124582956) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90068884532267569981440010) (lf 134701583630378) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 8707854109071898132620) (lf 3457325)) (node (node (lf 2214731789) (lf 12080414772) (lf 2214731789) (lf 2214731789)) (node (lf 1387139475112869924) (lf 6789068428839538032652) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 48934106603545) (lf 3514795)) (node (node (lf 48930482233367) (lf 105561169920064) (lf 48930482233367) (lf 48930482233367)) (node (lf 12685107381) (lf 720658409657204758) (lf 12685107381) (lf 12685107381)) (lf 13355938164155175485482) (lf 6711476235)) (node (node (lf 1318945) (lf 963886876543598676) (lf 1318945) (lf 1318945)) (node (lf 97926681115943859833552900) (lf 882802289893998640) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 134156258083004) (lf 10201530392))) (node (node (node (lf 4630683653) (lf 954857685848326188) (lf 4630683653) (lf 4630683653)) (node (lf 1351106279510458380) (lf 134704133767248) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 12396576851988690042896) (lf 3440955)) (node (node (lf 14161207443) (lf 864791190724673590) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 693631314334793740) (lf 1499191) (lf 1499191)) (lf 1558295504352788506) (lf 3539307)) (node (node (lf 101715094462613) (lf 963875881427320896) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953575611) (lf 6789167515727921758234) (lf 12953575611) (lf 12953575611)) (lf 1958123) (lf 7084324427007554584600)) (node (node (lf 11476967587) (lf 117655798054998) (lf 11476967587) (lf 11476967587)) (lf 14362927298) (lf 3211529) (lf 7084369465202851627036))) (node (node (node (lf 1122313) (lf 100067638165556) (lf 1122313) (lf 1122313)) (node (lf 7449485359) (lf 675614716802023432) (lf 7449485359) (lf 7449485359)) (lf 1744981) (lf 3227975)) (node (node (lf 117108525703317) (lf 981884782378696758) (lf 117108525703317) (lf 117108525703317)) (node (lf 31339772813337) (lf 765688908372852748) (lf 31339772813337) (lf 31339772813337)) (lf 14832738461) (lf 3539321)) (node (node (lf 14698373275) (lf 112158239719496) (lf 14698373275) (lf 14698373275)) (node (lf 106115691421881) (lf 7674737335355692335136) (lf 106115691421881) (lf 106115691421881)) (lf 2023669) (lf 7084387477402337886232)) (node (node (lf 99517413499013) (lf 1103463281693196296) (lf 99517413499013) (lf 99517413499013)) (lf 50033081294923) (lf 3195157) (lf 981870486714122268))) (node (node (node (lf 81000834017453136398098442) (lf 12080185396) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1466419) (lf 7674674271766769500168) (lf 1466419) (lf 1466419)) (lf 52232775721031) (lf 3473749)) (node (node (lf 10256632912558071889926) (lf 116560715481146) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 106115288703129) (lf 6789095454835348815892) (lf 106115288703129) (lf 106115288703129)) (lf 195719848542276) (lf 954862082686615563)) (node (node (lf 121506840682645) (lf 983112) (lf 121506840682645) (lf 121506840682645)) (node (lf 15235326147) (lf 7305739406784581795878) (lf 15235326147) (lf 15235326147)) (lf 8121147447) (lf 83569595187224)) (node (node (lf 1368201) (lf 1103464382010146836) (lf 1368201) (lf 1368201)) (lf 1495239061920104516) (lf 3490077) (lf 10469818396)))) (node (node (node (node (lf 1335443) (lf 105564659515436) (lf 1335443) (lf 1335443)) (node (lf 129205167022243) (lf 1103486374658949176) (lf 129205167022243) (lf 129205167022243)) (lf 5436465223) (lf 3244337)) (node (node (lf 3288473609) (lf 1053941275965554740) (lf 3288473609) (lf 3288473609)) (node (lf 103916265447603) (lf 7453151215494289850380) (lf 103916265447603) (lf 103916265447603)) (lf 66526426865737) (lf 3457381)) (node (node (lf 18143619751945) (lf 7896161332227578953792) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953559213) (lf 6789140491931134230550) (lf 12953559213) (lf 12953559213)) (lf 1071986469458690250) (lf 119853479051275)) (node (node (lf 1297071879269580816) (lf 128657088397396) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 116561924366530) (lf 882806687940509752) (lf 116561924366530) (lf 116561924366530)) (lf 16510730430) (lf 1053925883742339096))) (node (node (node (lf 13221568645) (lf 963864886311043116) (lf 13221568645) (lf 13221568645)) (node (lf 103915460059277) (lf 6272523563778688778248) (lf 103915460059277) (lf 103915460059277)) (lf 1728595) (lf 3162431)) (node (node (lf 46731190542357) (lf 12214403126) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638307581975) (lf 720652912099065868) (lf 34638307581975) (lf 34638307581975)) (lf 122610245001371) (lf 3359091)) (node (node (lf 6789122479188201341064) (lf 12885721152) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1581247) (lf 882790195266093082) (lf 1581247) (lf 1581247)) (lf 1958065) (lf 6715425574329711493144)) (node (node (lf 12013887651) (lf 14630715482) (lf 12013887651) (lf 12013887651)) (lf 48933166964805) (lf 3178765) (lf 8633895967397272535068))) (node (node (node (lf 9740205138888510980100) (lf 102266661453876) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4228243495) (lf 7305631303900850290696) (lf 4228243495) (lf 4228243495)) (lf 1531272257522516036) (lf 3195211)) (node (node (lf 99516339626117) (lf 12214796342) (lf 99516339626117) (lf 99516339626117)) (node (lf 66524279136281) (lf 7305739392490930634764) (lf 66524279136281) (lf 66524279136281)) (lf 14967070935) (lf 3383707)) (node (node (lf 18143888236557) (lf 116554944118856) (lf 18143888236557) (lf 18143888236557)) (node (lf 869299194305118384) (lf 7010510435711887654948) (lf 869299194305118384) (lf 869299194305118384)) (lf 2023651) (lf 864774696171208728)) (node (node (lf 10847144907794593103878) (lf 1103473177297993736) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 120410282221763) (lf 3162391) (lf 112160655638556))) (node (node (node (lf 112711552966797) (lf 112162266251316) (lf 112711552966797) (lf 112711552966797)) (node (lf 3959873587) (lf 7674728314962298044424) (lf 3959873587) (lf 3959873587)) (lf 103367511432038939215151174) (lf 3408215)) (node (node (lf 10256777044238822162438) (lf 8634040099078023069754) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1531963) (lf 6493992585651732906004) (lf 1531963) (lf 1531963)) (lf 195719848296484) (lf 98962757812235)) (node (node (lf 8117414155484147122316) (lf 128650914381896) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14161633475) (lf 8191183122324250886182) (lf 14161633475) (lf 14161633475)) (lf 2023639) (lf 918817894920978456)) (node (node (lf 12416491657) (lf 1103472078725873686) (lf 12416491657) (lf 12416491657)) (lf 121510062301387) (lf 3277089) (lf 1053928081826021404))))) (node (node (node (node (node (lf 155653) (lf 810742497637990444) (lf 155653) (lf 155653)) (node (lf 1515657) (lf 1103473179177041956) (lf 1515657) (lf 1515657)) (lf 121509793849485) (lf 3227943)) (node (node (lf 918828892453707908) (lf 954862085102796852) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12550856883) (lf 5534689831825006821388) (lf 12550856883) (lf 12550856883)) (lf 122609976533143) (lf 3359067)) (node (node (lf 1253401) (lf 12483231802) (lf 1253401) (lf 1253401)) (node (lf 105015911211163) (lf 7231952420594004721684) (lf 105015911211163) (lf 105015911211163)) (lf 13208400238163494748198) (lf 102261292744715)) (node (node (lf 1826977) (lf 13691043916) (lf 1826977) (lf 1826977)) (node (lf 46734412161093) (lf 792726998811541546) (lf 46734412161093) (lf 46734412161093)) (lf 1693419988264353848) (lf 117657945423896))) (node (node (node (lf 1409359877) (lf 94566053642284) (lf 1409359877) (lf 1409359877)) (node (lf 128655344099490) (lf 1103512762938409016) (lf 128655344099490) (lf 128655344099490)) (lf 7449731147) (lf 3424565)) (node (node (lf 1543675923) (lf 102266795671606) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447573) (lf 6051207673089068548108) (lf 103916265447573) (lf 103916265447573)) (lf 103972048106303450790821912) (lf 3424615)) (node (node (lf 48932092846101) (lf 8634031095177303195712) (lf 48932092846101) (lf 48932092846101)) (node (lf 7084401006900703232156) (lf 6494019608349008805910) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 15906726093) (lf 128649974808587)) (node (node (lf 105563922071704) (lf 116556286443604) (lf 105563922071704) (lf 105563922071704)) (node (lf 116561924366468) (lf 936849883469054008) (lf 116561924366468) (lf 116561924366468)) (lf 3162371) (lf 774704904525938716))) (node (node (node (lf 13221666949) (lf 128654404042796) (lf 13221666949) (lf 13221666949)) (node (lf 8707655931444491223180) (lf 6789068426640514777096) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 14698586323) (lf 3178821)) (node (node (lf 83418980840614172431630340) (lf 7896161326730020814902) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9076653869361651925158) (lf 6789149493632830849036) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 990912328639266970) (lf 3539315)) (node (node (lf 1269787) (lf 1053947873035321408) (lf 1269787) (lf 1269787)) (node (lf 1581121) (lf 792721501253402656) (lf 1581121) (lf 1581121)) (lf 974947) (lf 810731502521712664)) (node (node (lf 55528894341157) (lf 15704342630) (lf 55528894341157) (lf 55528894341157)) (lf 48933703852101) (lf 3162383) (lf 7527136358968959959068))) (node (node (node (lf 352267) (lf 7896071253637961613364) (lf 352267) (lf 352267)) (node (lf 1369129474381430828) (lf 738665111585325064) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 1098999269653364932) (lf 3178833)) (node (node (lf 7822122132367603810436) (lf 7896071256936496496698) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106115288719541) (lf 882782498684698636) (lf 106115288719541) (lf 106115288719541)) (lf 7181475939) (lf 85769960259591)) (node (node (lf 1279038238836817932) (lf 117655797940296) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1597507) (lf 7453313358275015016484) (lf 1597507) (lf 1597507)) (lf 1728691) (lf 864774698050256920)) (node (node (lf 11208532105) (lf 1103490769484300296) (lf 11208532105) (lf 11208532105)) (lf 128657491853515) (lf 3326231) (lf 954848890963263516)))) (node (node (node (node (lf 155659) (lf 100067101294636) (lf 155659) (lf 155659)) (node (lf 58827831877675) (lf 134701180977188) (lf 58827831877675) (lf 58827831877675)) (lf 121510062301325) (lf 3195179)) (node (node (lf 647215) (lf 119858847760436) (lf 647215) (lf 647215)) (node (lf 1482805) (lf 6124985642184786214924) (lf 1482805) (lf 1482805)) (lf 9076798001593970114710) (lf 3490139)) (node (node (lf 48929945346069) (lf 954868679756546112) (lf 48929945346069) (lf 48929945346069)) (node (lf 846779546229620890) (lf 891794095985967124) (lf 846779546229620890) (lf 846779546229620890)) (lf 1630363545429098538) (lf 105559827677195)) (node (node (lf 1564823) (lf 1053954471044661324) (lf 1564823) (lf 1564823)) (node (lf 55531042086981) (lf 882798991359115306) (lf 55531042086981) (lf 55531042086981)) (lf 1941725) (lf 981868289704280088))) (node (node (node (lf 2483134469) (lf 8043735273822407524396) (lf 2483134469) (lf 2483134469)) (node (lf 24741897609229) (lf 1103496271203270726) (lf 24741897609229) (lf 24741897609229)) (lf 1712209) (lf 3359031)) (node (node (lf 10403094675) (lf 7822284278442500816950) (lf 10403094675) (lf 10403094675)) (node (lf 9002839869819446395028) (lf 5903651734897633214476) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1558297154224275530) (lf 3441003)) (node (node (lf 48932092846089) (lf 963875880085143616) (lf 48932092846089) (lf 48932092846089)) (node (lf 11732417495893935570990) (lf 882787996242837526) (lf 11732417495893935570990) (lf 11732417495893935570990)) (lf 15906480301) (lf 85772107743256)) (node (node (lf 2886000675) (lf 14362132566) (lf 2886000675) (lf 2886000675)) (node (lf 98531217785703672605851654) (lf 936856480538820676) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 3318163) (lf 98966515908636))) (node (node (node (lf 188423) (lf 7084369478396991160372) (lf 188423) (lf 188423)) (node (lf 3288719403) (lf 6493929528659879837704) (lf 3288719403) (lf 3288719403)) (lf 14430134467) (lf 3342661)) (node (node (lf 117110136283283) (lf 117659958689846) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653868811560468630) (lf 7305676342096147333132) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 14832853149) (lf 3424633)) (node (node (lf 12550643867) (lf 1053947873974894656) (lf 12550643867) (lf 12550643867)) (node (lf 4362592289) (lf 828750298272432160) (lf 4362592289) (lf 4362592289)) (lf 811059) (lf 100065759117336)) (node (node (lf 12148121765) (lf 128650914381924) (lf 12148121765) (lf 12148121765)) (lf 12101460473106039095364) (lf 3293455) (lf 8633941003393546321948))) (node (node (node (lf 80999653353768227677749252) (lf 918833285130944564) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1450157) (lf 792708307113869320) (lf 1450157) (lf 1450157)) (lf 1098999269653250196) (lf 3375445)) (node (node (lf 7822230220957885309060) (lf 12482838586) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106115288719513) (lf 5903633724897170210836) (lf 106115288719513) (lf 106115288719513)) (lf 15772442819) (lf 94562832187403)) (node (node (lf 103914386186389) (lf 819272) (lf 103914386186389) (lf 103914386186389)) (node (lf 13356277955) (lf 6789194543922755797030) (lf 13356277955) (lf 13356277955)) (lf 2023543) (lf 954846689523990552)) (node (node (lf 1450151) (lf 1103512759717183496) (lf 1450151) (lf 1450151)) (lf 44535388921869) (lf 3375389) (lf 981870487385358364)))) (node (node (node (node (lf 1204357) (lf 837764096744439852) (lf 1204357) (lf 1204357)) (node (lf 102815948431523) (lf 1103483075587145776) (lf 102815948431523) (lf 102815948431523)) (lf 8707854107422429315212) (lf 3522861)) (node (node (lf 3288473613) (lf 12080431156) (lf 3288473613) (lf 3288473613)) (node (lf 1387139475112869908) (lf 7010429357724455305228) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 66526426882121) (lf 3375461)) (node (node (lf 31337759301641) (lf 112163071557696) (lf 31337759301641) (lf 31337759301641)) (node (lf 12685107373) (lf 6125057705276382412822) (lf 12685107373) (lf 12685107373)) (lf 131407546245291) (lf 112156897542155)) (node (node (lf 35736342732825) (lf 981901275053113428) (lf 35736342732825) (lf 35736342732825)) (node (lf 97926681115943860034904068) (lf 7305793459875714990136) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 16577847519) (lf 1053925882802765848))) (node (node (node (lf 9463472261) (lf 8634031084182186917932) (lf 9463472261) (lf 9463472261)) (node (lf 1351104630041640972) (lf 134706147213400) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 1513254010252525584) (lf 3473723)) (node (node (lf 1220629) (lf 864791190858891318) (lf 1220629) (lf 1220629)) (node (lf 34638441930791) (lf 6272613637970259607564) (lf 34638441930791) (lf 34638441930791)) (lf 122610379350219) (lf 3285391)) (node (node (lf 88520954929289) (lf 119859653066816) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953575611) (lf 7453250302382673575962) (lf 12953575611) (lf 12953575611)) (lf 1958125) (lf 94568200896536)) (node (node (lf 12013838499) (lf 117655798071382) (lf 12013838499) (lf 12013838499)) (lf 1753287) (lf 3227913) (lf 7896026204447548293148))) (node (node (node (lf 40133852209157) (lf 819754094939258932) (lf 40133852209157) (lf 40133852209157)) (node (lf 3154468903) (lf 6789095448238279049224) (lf 3154468903) (lf 3154468903)) (lf 48933972369477) (lf 3260743)) (node (node (lf 99516071190661) (lf 12214632502) (lf 99516071190661) (lf 99516071190661)) (node (lf 66524279136309) (lf 7453277316283856453644) (lf 66524279136309) (lf 66524279136309)) (lf 1826911) (lf 3187075)) (node (node (lf 981886983818403986) (lf 963886874261880904) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 106115691421857) (lf 891800693055733792) (lf 106115691421857) (lf 106115691421857)) (lf 2007267) (lf 102264782405656)) (node (node (lf 810742502000967812) (lf 1103464381204840456) (lf 810742502000967812) (lf 810742502000967812)) (lf 58829979623499) (lf 3227925) (lf 10469572636))) (node (node (node (lf 95118293049477) (lf 98962757976116) (lf 95118293049477) (lf 95118293049477)) (node (lf 3691421747) (lf 828737104132898824) (lf 3691421747) (lf 3691421747)) (lf 52232775720983) (lf 3490133)) (node (node (lf 10256777027746147745798) (lf 8634031091878768312378) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12416622745) (lf 6789122476433113088020) (lf 12416622745) (lf 12416622745)) (lf 195719848542244) (lf 981883680853491723)) (node (node (lf 103914654638221) (lf 8053882952) (lf 103914654638221) (lf 103914654638221)) (node (lf 13624729795) (lf 7453313359374526644262) (lf 13624729795) (lf 13624729795)) (lf 7986798679) (lf 1053925882802536472)) (node (node (lf 12416589989) (lf 1103483073708097556) (lf 12416589989) (lf 12416589989)) (lf 1495237412451287052) (lf 3178785) (lf 128653330300956)))) (node (node (node (node (lf 1597587) (lf 8633941012189639344172) (lf 1597587) (lf 1597587)) (node (lf 102266125508770) (lf 1103489673193881656) (lf 102266125508770) (lf 102266125508770)) (lf 6376005711) (lf 3260721)) (node (node (lf 5435957257) (lf 98964100382772) (lf 5435957257) (lf 5435957257)) (node (lf 101716973740181) (lf 666609716570521612) (lf 101716973740181) (lf 101716973740181)) (lf 48933972287513) (lf 3506533)) (node (node (lf 31338296188949) (lf 8043735284817523802176) (lf 31338296188949) (lf 31338296188949)) (node (lf 12953559197) (lf 7010501420816051503126) (lf 12953559197) (lf 12953559197)) (lf 1071986469458690218) (lf 819211)) (node (node (lf 10805813401) (lf 14228062292) (lf 10805813401) (lf 10805813401)) (node (lf 954875284410613892) (lf 7674737348549831868472) (lf 954875284410613892) (lf 954875284410613892)) (lf 16510599358) (lf 6715389547731715719196))) (node (node (node (lf 10000375941) (lf 119858310889516) (lf 10000375941) (lf 10000375941)) (node (lf 97318390243469) (lf 6493884492663606050824) (lf 97318390243469) (lf 97318390243469)) (lf 5839167571) (lf 3211583)) (node (node (lf 46732801155093) (lf 100062269603894) (lf 46732801155093) (lf 46732801155093)) (node (lf 93696104730989123407855638) (lf 6272631652368769122316) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 120410684874907) (lf 3391859)) (node (node (lf 720660063086346376) (lf 12885737536) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12819325111) (lf 738678305724858400) (lf 12819325111) (lf 12819325111)) (lf 16040730801) (lf 7084360455804573614104)) (node (node (lf 15235113123) (lf 119854821310554) (lf 15235113123) (lf 15235113123)) (lf 40136939708425) (lf 3195149) (lf 819740902141902876))) (node (node (node (lf 10268778629) (lf 837768493448773684) (lf 10268778629) (lf 10268778629)) (node (lf 7449468967) (lf 7674566185375712411656) (lf 7449468967) (lf 7449468967)) (lf 1531272257522515988) (lf 3375437)) (node (node (lf 117108525670533) (lf 100062404050998) (lf 117108525670533) (lf 117108525670533)) (node (lf 35737953542169) (lf 7453313345080875483148) (lf 35737953542169) (lf 35737953542169)) (lf 1827035) (lf 774702701744422923)) (node (node (lf 15944730714125) (lf 116556286296136) (lf 15944730714125) (lf 15944730714125)) (node (lf 869299194305118368) (lf 6789167521225479897124) (lf 869299194305118368) (lf 869299194305118368)) (lf 2023635) (lf 7527136356769936703512)) (node (node (lf 12282290339) (lf 1103478674856214536) (lf 12282290339) (lf 12282290339)) (lf 129206375243971) (lf 3211543) (lf 8633995046589074866204))) (node (node (node (lf 94568470126724) (lf 8633995059783214399540) (lf 94568470126724) (lf 94568470126724)) (node (lf 12282405043) (lf 882780299661443080) (lf 12282405043) (lf 12282405043)) (lf 103367511432038939215151126) (lf 3490135)) (node (node (lf 12282175639) (lf 963872582892437562) (lf 12282175639) (lf 12282175639)) (node (lf 34638576050203) (lf 6789149498030877360148) (lf 34638576050203) (lf 34638576050203)) (lf 61029808365607) (lf 1053941275965161483)) (node (node (lf 8117414157133615890572) (lf 116561923440716) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15235375299) (lf 8781478932684030279718) (lf 15235375299) (lf 15235375299)) (lf 2023607) (lf 7896161310237346398232)) (node (node (lf 1515685) (lf 1103483073842315286) (lf 1515685) (lf 1515685)) (lf 130306155323595) (lf 3326241) (lf 85769960849436))))) (node (node (node (node (node (lf 286725) (lf 8633886968994110799916) (lf 286725) (lf 286725)) (node (lf 828759099600830600) (lf 1103483074781839396) (lf 828759099600830600) (lf 828759099600830600)) (lf 130305886871693) (lf 3260711)) (node (node (lf 139275) (lf 117659824472116) (lf 139275) (lf 139275)) (node (lf 12282388643) (lf 5682263784414951669772) (lf 12282388643) (lf 12282388643)) (lf 1108007568553951430) (lf 3391835)) (node (node (lf 18143619768341) (lf 102262635266106) (lf 18143619768341) (lf 18143619768341)) (node (lf 855787295844221098) (lf 828743701202665492) (lf 855787295844221098) (lf 855787295844221098)) (lf 1925227) (lf 1053944574500093963)) (node (node (lf 1269911) (lf 128656551526476) (lf 1269911) (lf 1269911)) (node (lf 55530505183301) (lf 7231952432688632627242) (lf 55530505183301) (lf 55530505183301)) (lf 2007277) (lf 8634040080386325397528))) (node (node (node (lf 2483101701) (lf 112161729380396) (lf 2483101701) (lf 2483101701)) (node (lf 1417261) (lf 134702925807678) (lf 1417261) (lf 1417261)) (lf 6375989319) (lf 3473717)) (node (node (lf 1812111379) (lf 837769592960401462) (lf 1812111379) (lf 1812111379)) (node (lf 103915996881045) (lf 6272568601973985820684) (lf 103915996881045) (lf 103915996881045)) (lf 1794139) (lf 3457383)) (node (node (lf 31338296188937) (lf 954868682172563520) (lf 31338296188937) (lf 31338296188937)) (node (lf 1564735) (lf 792716003695263766) (lf 1564735) (lf 1564735)) (lf 15906726061) (lf 6715317487938654404632)) (node (node (lf 1335331) (lf 1053958869091172436) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 1071957873766629432) (lf 1630279) (lf 1630279)) (lf 3195139) (lf 774704904660156444))) (node (node (node (lf 13221798021) (lf 11543707692) (lf 13221798021) (lf 13221798021)) (node (lf 8707709976289488486540) (lf 7231790284410349322248) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 14295916739) (lf 3195205)) (node (node (lf 99516071190675) (lf 116560447045686) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076653869361651925142) (lf 7453232280287582666764) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 999919527894007962) (lf 3252619)) (node (node (lf 50031738724379) (lf 105561170149440) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356228145) (lf 7231952427191074488352) (lf 35738356228145) (lf 35738356228145)) (lf 974931) (lf 810731503863889944)) (node (node (lf 10773132750418740527108) (lf 983142) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 44535120437257) (lf 3211535) (lf 7896071240443822080028))) (node (node (node (lf 614411) (lf 105565196386356) (lf 614411) (lf 614411)) (node (lf 1369121227842879504) (lf 6789149491433807593480) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 1098999269653364884) (lf 3244369)) (node (node (lf 7822230220957885309074) (lf 105565599039546) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12416639157) (lf 7453376395475658784780) (lf 12416639157) (lf 12416639157)) (lf 6778806339) (lf 810742494416699403)) (node (node (lf 1279039888305586188) (lf 14630469704) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 4765294659) (lf 828752497295687716) (lf 4765294659) (lf 4765294659)) (lf 1108019663920054450) (lf 864774698184474648)) (node (node (lf 1368229) (lf 1103496267042521096) (lf 1368229) (lf 1368229)) (lf 128657491845314) (lf 3162395) (lf 117658213859356)))) (node (node (node (node (lf 286739) (lf 819749698234925100) (lf 286739) (lf 286739)) (node (lf 90067113590792198824411146) (lf 1103483074916057126) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 121509793800333) (lf 3375405)) (node (node (lf 9961593105863934033926) (lf 981883681524891700) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 29140480991253) (lf 6272559594774731063308) (lf 29140480991253) (lf 29140480991253)) (lf 48934106603593) (lf 3211615)) (node (node (lf 18143619768329) (lf 963875879145504832) (lf 18143619768329) (lf 18143619768329)) (node (lf 855786745484361882) (lf 936830092259754004) (lf 855786745484361882) (lf 855786745484361882)) (lf 1630363545428901930) (lf 105561169854471)) (node (node (lf 1826967) (lf 117661971955796) (lf 1826967) (lf 1826967)) (node (lf 97926681115943860034904130) (lf 909820589123387434) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 1941693) (lf 10201366552))) (node (node (node (lf 4630618117) (lf 116559775957036) (lf 4630618117) (lf 4630618117)) (node (lf 26941055082509) (lf 134703462678598) (lf 26941055082509) (lf 26941055082509)) (lf 44535388905489) (lf 3359035)) (node (node (lf 12013707411) (lf 7896071254737473241142) (lf 12013707411) (lf 12013707411)) (node (lf 9002857884217955877012) (lf 6789095450437302304780) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1558297154224275482) (lf 3457387)) (node (node (lf 88520954929301) (lf 963875880219361344) (lf 88520954929301) (lf 88520954929301)) (node (lf 1432179870104207406) (lf 6789122479731647971354) (lf 1432179870104207406) (lf 1432179870104207406)) (lf 1957999) (lf 702645111464624152)) (node (node (lf 3422871587) (lf 128657222615126) (lf 3422871587) (lf 3422871587)) (node (lf 14362927298) (lf 936857580050448454) (lf 14362927298) (lf 14362927298)) (lf 3383707) (lf 810733701544968220))) (node (node (node (lf 319495) (lf 7822239241346715402292) (lf 319495) (lf 319495)) (node (lf 3288719399) (lf 6789077433839769534472) (lf 3288719399) (lf 3288719399)) (lf 14698569923) (lf 3162439)) (node (node (lf 86321931657349) (lf 963870382527004726) (lf 86321931657349) (lf 86321931657349)) (node (lf 1515577) (lf 7453250294686092181516) (lf 1515577) (lf 1515577)) (lf 14832804045) (lf 3449251)) (node (node (lf 14698127515) (lf 981896874993221704) (lf 14698127515) (lf 14698127515)) (node (lf 35737953509409) (lf 7453367399271520305184) (lf 35737953509409) (lf 35737953509409)) (lf 679987) (lf 819738701776470040)) (node (node (lf 11611185285) (lf 128650914381926) (lf 11611185285) (lf 11611185285)) (lf 12101460469257547055112) (lf 3326223) (lf 864776898415689756))) (node (node (node (lf 81000833945388945089052676) (lf 954862082686779444) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12953460909) (lf 7231952413996934955016) (lf 12953460909) (lf 12953460909)) (lf 1761367) (lf 3391829)) (node (node (lf 1237015) (lf 112162668904506) (lf 1237015) (lf 1237015)) (node (lf 12416639129) (lf 6789077440436839301140) (lf 12416639129) (lf 12416639129)) (lf 15772442787) (lf 918828887084204043)) (node (node (lf 121506572230797) (lf 835656) (lf 121506572230797) (lf 121506572230797)) (node (lf 13624713411) (lf 7010591501604692099110) (lf 13624713411) (lf 13624713411)) (lf 8121147495) (lf 963853888912949272)) (node (node (lf 12416508041) (lf 1103483073171226636) (lf 12416508041) (lf 12416508041)) (lf 42336231399437) (lf 3391773) (lf 981870488727535644)))) (node (node (node (node (lf 1335429) (lf 7822284272944942678060) (lf 1335429) (lf 1335429)) (node (lf 129204227498147) (lf 1103496269726875696) (lf 129204227498147) (lf 129204227498147)) (lf 8707854109071898083468) (lf 3178801)) (node (node (lf 5435957261) (lf 128654940913716) (lf 5435957261) (lf 5435957261)) (node (lf 1387137825643986964) (lf 7231790286609372577804) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 48934106505241) (lf 3391845)) (node (node (lf 48929945346057) (lf 8633995066380284166208) (lf 48929945346057) (lf 48929945346057)) (node (lf 12685107357) (lf 6272631657866327261206) (lf 12685107357) (lf 12685107357)) (lf 131407411962027) (lf 1053954470104891403)) (node (node (lf 10625612834976674545680) (lf 14227898452) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 117111747289283) (lf 7453367412465659838520) (lf 117111747289283) (lf 117111747289283)) (lf 16577716415) (lf 83570937593880))) (node (node (node (lf 10000343173) (lf 954857687056285740) (lf 10000343173) (lf 10000343173)) (node (lf 1351106279510409228) (lf 5460866824533992112136) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 1513254010252492816) (lf 3506491)) (node (node (lf 46732801122323) (lf 8633941017687197483062) (lf 46732801122323) (lf 46732801122323)) (node (lf 34638441930775) (lf 6789122472035066576908) (lf 34638441930775) (lf 34638441930775)) (lf 121510733373595) (lf 3342703)) (node (node (lf 101715631349911) (lf 8634058116775067467840) (lf 101715631349911) (lf 101715631349911)) (node (lf 12953575607) (lf 7305739400187512029210) (lf 12953575607) (lf 12953575607)) (lf 16040960177) (lf 774702705502683160)) (node (node (lf 15235063971) (lf 1053959968602800214) (lf 15235063971) (lf 15235063971)) (lf 14362927298) (lf 3260681) (lf 100066027552796))) (node (node (node (lf 9739988966106397196292) (lf 819754096281436212) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 4228243499) (lf 6789122469836043321352) (lf 4228243499) (lf 4228243499)) (lf 46734814781461) (lf 3457353)) (node (node (lf 117108257235077) (lf 12214648886) (lf 117108257235077) (lf 117108257235077)) (node (lf 35737953558553) (lf 792710506137124876) (lf 35737953558553) (lf 35737953558553)) (lf 52232909938767) (lf 3219847)) (node (node (lf 1286173) (lf 981901273039798344) (lf 1286173) (lf 1286173)) (node (lf 106115691323553) (lf 936836689329520672) (lf 106115691323553) (lf 106115691323553)) (lf 2007251) (lf 837753100285984792)) (node (node (lf 1368103) (lf 1103469878763061256) (lf 1368103) (lf 1368103)) (lf 99739700883462732043010058) (lf 3293461) (lf 85768618442780))) (node (node (node (lf 112710479093893) (lf 98962892193844) (lf 112710479093893) (lf 112710479093893)) (node (lf 3959857203) (lf 8781478916191355863048) (lf 3959857203) (lf 3959857203)) (lf 48934106488855) (lf 3539285)) (node (node (lf 84023517546404981246148614) (lf 954865383637680186) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12953526425) (lf 720657310145576980) (lf 12953526425) (lf 12953526425)) (lf 1603336999258325028) (lf 12080021511)) (node (node (lf 121506840682637) (lf 128649974825032) (lf 121506840682637) (lf 121506840682637)) (node (lf 14161600707) (lf 7674674288259443916838) (lf 14161600707) (lf 14161600707)) (lf 7986798647) (lf 83570937364504)) (node (node (lf 11879620745) (lf 1103490770289606676) (lf 11879620745) (lf 11879620745)) (lf 1495239061920055308) (lf 3211553) (lf 10469965852)))) (node (node (node (node (lf 1597603) (lf 864785694508711980) (lf 1597603) (lf 1597603)) (node (lf 128654404575394) (lf 1103490772705525816) (lf 128654404575394) (lf 128654404575394)) (lf 7449747535) (lf 3309873)) (node (node (lf 3288604689) (lf 1053941275965571124) (lf 3288604689) (lf 3288604689)) (node (lf 103915996995749) (lf 8191020978444014092300) (lf 103915996995749) (lf 103915996995749)) (lf 66526426865689) (lf 3539301)) (node (node (lf 48930482233365) (lf 116561118134336) (lf 48930482233365) (lf 48930482233365)) (node (lf 12685058221) (lf 738672808166719510) (lf 12685058221) (lf 12685058221)) (lf 1071986469458493610) (lf 835595)) (node (node (lf 12953329821) (lf 1053958868151599188) (lf 12953329821) (lf 12953329821)) (node (lf 112163408068740) (lf 891813887195267128) (lf 112163408068740) (lf 112163408068740)) (lf 15973728446) (lf 7084324429206577840156))) (node (node (node (lf 11074117765) (lf 981879284820557868) (lf 11074117765) (lf 11074117765)) (node (lf 103915460010125) (lf 630578720528236552) (lf 103915460010125) (lf 103915460010125)) (lf 6107603027) (lf 3309887)) (node (node (lf 46732801187861) (lf 100063611781174) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015642841255) (lf 7305649320498383061004) (lf 105015642841255) (lf 105015642841255)) (lf 999920078253867210) (lf 3424627)) (node (node (lf 828750302635278484) (lf 128655746220096) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12819325111) (lf 6789149504627947126816) (lf 12819325111) (lf 12819325111)) (lf 1941713) (lf 810731500642664472)) (node (node (lf 8338730055520019054755) (lf 835684) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 48933703852103) (lf 3244301) (lf 102265050841116))) (node (node (node (lf 10201669764) (lf 837768494790950964) (lf 10201669764) (lf 10201669764)) (node (lf 7449600047) (lf 720650713075810312) (lf 7449600047) (lf 7449600047)) (lf 1531270608053633044) (lf 3440973)) (node (node (lf 117110136348821) (lf 100063612010550) (lf 117110136348821) (lf 117110136348821)) (node (lf 66524816023605) (lf 7674674273965792755724) (lf 66524816023605) (lf 66524816023605)) (lf 1827031) (lf 83570936971271)) (node (node (lf 18143888187405) (lf 981902372551442504) (lf 18143888187405) (lf 18143888187405)) (node (lf 869299194305052832) (lf 765702102512386084) (lf 869299194305052832) (lf 869299194305052832)) (lf 2023603) (lf 7822284261949826400280)) (node (node (lf 12215181474) (lf 1103483072902791176) (lf 12215181474) (lf 12215181474)) (lf 129207314784459) (lf 3227927) (lf 918820093944234012))) (node (node (node (lf 112160656171140) (lf 918833288083767348) (lf 112160656171140) (lf 112160656171140)) (node (lf 12550840499) (lf 7674737322161552801800) (lf 12550840499) (lf 12550840499)) (lf 103367511405016791359471638) (lf 3178841)) (node (node (lf 14429659287) (lf 12483067962) (lf 14429659287) (lf 14429659287)) (node (lf 1414164371814629418) (lf 6494019607249497178132) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 61029808136231) (lf 100062269456395)) (node (node (lf 1319067) (lf 954875279242330188) (lf 1319067) (lf 1319067)) (node (lf 1613893) (lf 882796792335859750) (lf 1613893) (lf 1613893)) (lf 16577650871) (lf 116558433779736)) (node (node (lf 1351817) (lf 134700241453078) (lf 1351817) (lf 1351817)) (lf 114912724082829) (lf 3227941) (lf 1053928081826037788))))) (node (node (node (node (node (lf 548869) (lf 810742498980167724) (lf 548869) (lf 548869)) (node (lf 1400875) (lf 1103489671851704356) (lf 1400875) (lf 1400875)) (lf 121510062301381) (lf 3309863)) (node (node (lf 647185) (lf 963869283149594676) (lf 647185) (lf 647185)) (node (lf 12282388627) (lf 5903624713299868942348) (lf 12282388627) (lf 12282388627)) (lf 1108007568553951382) (lf 3440987)) (node (node (lf 13745439023113) (lf 1053944574500454458) (lf 13745439023113) (lf 13745439023113)) (node (lf 855787295844221082) (lf 7453367392674450538516) (lf 855787295844221082) (lf 855787295844221082)) (lf 61030076604459) (lf 12885426183)) (node (node (lf 1564827) (lf 13691191372) (lf 1564827) (lf 1564827)) (node (lf 55531042054213) (lf 828755795830571050) (lf 55531042054213) (lf 55531042054213)) (lf 2007261) (lf 963853891194765336))) (node (node (node (lf 4630585349) (lf 918828890037256236) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131685) (lf 1103496271069052996) (lf 26941055131685) (lf 26941055131685)) (lf 7449731143) (lf 3506485)) (node (node (lf 1812127763) (lf 837769594302578742) (lf 1812127763) (lf 1812127763)) (node (lf 9002857885867424759972) (lf 6493929530858903093260) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 52232909840411) (lf 3359083)) (node (node (lf 48930482233353) (lf 8043744292016778559552) (lf 48930482233353) (lf 48930482233353)) (node (lf 35738356244535) (lf 7305739397988488773654) (lf 35738356244535) (lf 35738356244535)) (lf 1941709) (lf 7084252369413516525592)) (node (node (lf 2617548835) (lf 981902374564741206) (lf 2617548835) (lf 2617548835)) (node (lf 56630687899719) (lf 7674737355146901635140) (lf 56630687899719) (lf 56630687899719)) (lf 3260675) (lf 8633850931400998748188))) (node (node (node (lf 7231862348606289805445) (lf 94566053871660) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8707709974640019669132) (lf 666607517547266056) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 14295916691) (lf 3227973)) (node (node (lf 117108257235091) (lf 8634031089679745056822) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076626847213796245654) (lf 6789167508031340363788) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 14832853205) (lf 3375481)) (node (node (lf 50031738707987) (lf 1053947873035337792) (lf 50031738707987) (lf 50031738707987)) (node (lf 35738356228129) (lf 7305739403486046912544) (lf 35738356228129) (lf 35738356228129)) (lf 974899) (lf 7084369463003828371480)) (node (node (lf 11611185315) (lf 15704457322) (lf 11611185315) (lf 11611185315)) (lf 48933166948361) (lf 3244303) (lf 105563585773596))) (node (node (node (lf 1155085) (lf 864790091213045812) (lf 1155085) (lf 1155085)) (node (lf 1369129474381430800) (lf 6494019600652427411464) (lf 1369129474381430800) (lf 1369129474381430800)) (lf 1098995421161226388) (lf 3260753)) (node (node (lf 7822230218758660702340) (lf 8633941019886220738618) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101717107974297) (lf 909804096448970764) (lf 101717107974297) (lf 101717107974297)) (lf 6778806307) (lf 837764092583575563)) (node (node (lf 88521223397517) (lf 119853613269064) (lf 88521223397517) (lf 88521223397517)) (node (lf 5033730115) (lf 882795692824231972) (lf 5033730115) (lf 5033730115)) (lf 2007253) (lf 8633941001194523066392)) (node (node (lf 12416589991) (lf 134699301928968) (lf 12416589991) (lf 12416589991)) (lf 1679437) (lf 3195163) (lf 8634040082585348653084)))) (node (node (node (node (lf 548883) (lf 7822257251347178405932) (lf 548883) (lf 548883)) (node (lf 90068884478223274941366282) (lf 134701315194918) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 8707854109071898132676) (lf 3440941)) (node (node (lf 1140957193) (lf 981883682867068980) (lf 1140957193) (lf 1140957193)) (node (lf 31339638464533) (lf 6493920523659648335884) (lf 31339638464533) (lf 31339638464533)) (lf 66526426882133) (lf 3318163)) (node (node (lf 31338296188951) (lf 12885491776) (lf 31338296188951) (lf 31338296188951)) (node (lf 12953559227) (lf 6789122477532624715798) (lf 12953559227) (lf 12953559227)) (lf 1630361895557480490) (lf 116553870278663)) (node (node (lf 1827007) (lf 8634040113371674230868) (lf 1827007) (lf 1827007)) (node (lf 97926090784102505085681668) (lf 828759094365454384) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1810621) (lf 10201382936))) (node (node (node (lf 2483200005) (lf 954857685714108460) (lf 2483200005) (lf 2483200005)) (node (lf 1351106279510458404) (lf 134703731114058) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 12396576851988690042896) (lf 3391803)) (node (node (lf 14161191059) (lf 105565330604086) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424645268) (lf 7453178237092054122508) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1558297154224209946) (lf 3506539)) (node (node (lf 84122774184073) (lf 8634040102376557953088) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115691405495) (lf 6789149501329412243482) (lf 106115691405495) (lf 106115691405495)) (lf 1648378493358686254) (lf 702645112806801432)) (node (node (lf 11208532131) (lf 14362280022) (lf 11208532131) (lf 11208532131)) (node (lf 1630402) (lf 1071965570348023878) (lf 1630402) (lf 1630402)) (lf 3178761) (lf 810733702887145500))) (node (node (node (lf 581639) (lf 7896026217641687826484) (lf 581639) (lf 581639)) (node (lf 4228259887) (lf 7231799291609604079624) (lf 4228259887) (lf 4228259887)) (lf 14698569875) (lf 3211591)) (node (node (lf 99516339658901) (lf 963870383869182006) (lf 99516339658901) (lf 99516339658901)) (node (lf 35737953558581) (lf 7674611223571009454092) (lf 35737953558581) (lf 35737953558581)) (lf 14832803997) (lf 3473785)) (node (node (lf 120409073885339) (lf 13690830920) (lf 120409073885339) (lf 120409073885339)) (node (lf 4362543137) (lf 882793493800976416) (lf 4362543137) (lf 4362543137)) (lf 1666396739890462770) (lf 819738703118647320)) (node (node (lf 12148056197) (lf 1103458883646619656) (lf 12148056197) (lf 12148056197)) (lf 1663051) (lf 3178773) (lf 954848888547246108))) (node (node (node (lf 81000834017446539126980612) (lf 963869282075738164) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1581233) (lf 7305739390291907379208) (lf 1581233) (lf 1581233)) (lf 48934106587159) (lf 3424597)) (node (node (lf 47832447000599) (lf 918836586618650682) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953526453) (lf 675621313871790100) (lf 12953526453) (lf 12953526453)) (lf 128658095751330) (lf 918833285130780683)) (node (node (lf 88521223348365) (lf 15704342600) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161584323) (lf 7231952430489609371686) (lf 14161584323) (lf 14161584323)) (lf 8121147479) (lf 10201137176)) (node (node (lf 1515687) (lf 134699570364428) (lf 1515687) (lf 1515687)) (lf 44535388872717) (lf 3440925) (lf 10469802012)))) (node (node (node (node (lf 1597573) (lf 7896071249239915102252) (lf 1597573) (lf 1597573)) (node (lf 129205167038635) (lf 134701986283568) (lf 129205167038635) (lf 129205167038635)) (lf 5436465227) (lf 3211569)) (node (node (lf 2214731785) (lf 12080578612) (lf 2214731785) (lf 2214731785)) (node (lf 1387139475112755220) (lf 7305577262904345001996) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 66526426882073) (lf 3424613)) (node (node (lf 48932092846103) (lf 918839885153534016) (lf 48932092846103) (lf 48932092846103)) (node (lf 12953559221) (lf 6493992586751244533782) (lf 12953559221) (lf 12953559221)) (lf 131407411765419) (lf 116554944118795)) (node (node (lf 1297054836503805968) (lf 14227914836) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 117111747289221) (lf 7674728341350577111096) (lf 117111747289221) (lf 117111747289221)) (lf 16510730462) (lf 83570937610264))) (node (node (node (lf 11074084997) (lf 117659287601196) (lf 11074084997) (lf 11074084997)) (node (lf 97318390292621) (lf 6051162634893771505672) (lf 97318390292621) (lf 97318390292621)) (lf 1712332) (lf 3522875)) (node (node (lf 29139004497941) (lf 864791192066850870) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339772698647) (lf 7453205258689818394636) (lf 31339772698647) (lf 31339772698647)) (lf 122610245066955) (lf 3482023)) (node (node (lf 88520954912905) (lf 981890279936835648) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953575607) (lf 828746999737548826) (lf 12953575607) (lf 12953575607)) (lf 1958097) (lf 774702706844860440)) (node (node (lf 11476983971) (lf 14630551642) (lf 11476983971) (lf 11476983971)) (lf 44535120453701) (lf 3293449) (lf 819740900799725596))) (node (node (node (lf 79791760533807327459983364) (lf 7084387492795500675124) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7449468971) (lf 7231844327605877866504) (lf 7449468971) (lf 7449468971)) (lf 48933972254741) (lf 3490121)) (node (node (lf 117110136316053) (lf 128655075131446) (lf 117110136316053) (lf 117110136316053)) (node (lf 66524816023607) (lf 7231952416195958210572) (lf 66524816023607) (lf 66524816023607)) (lf 1576312102422495310) (lf 3416479)) (node (node (lf 18143888236565) (lf 14227767368) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115557171361) (lf 6789149506826970382372) (lf 106115557171361) (lf 106115557171361)) (lf 2007219) (lf 837753101628162072)) (node (node (lf 10846928735012479320070) (lf 1103472077786349576) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 99740291179273090748661770) (lf 3326229) (lf 85769960620060))) (node (node (node (lf 112711552835717) (lf 98964100153396) (lf 112711552835717) (lf 112711552835717)) (node (lf 3557187603) (lf 7305793433487435923464) (lf 3557187603) (lf 3557187603)) (lf 52232641372183) (lf 3359063)) (node (node (lf 10256777044238889312262) (lf 117660227125306) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 864792845495992472) (lf 6272631656766815633428) (lf 864792845495992472) (lf 864792845495992472)) (lf 1603336999258325028) (lf 12080021515)) (node (node (lf 121506572181645) (lf 8053899336) (lf 121506572181645) (lf 121506572181645)) (node (lf 15235342531) (lf 828753596807315494) (lf 15235342531) (lf 15235342531)) (lf 7986667575) (lf 112160387203096)) (node (node (lf 1450149) (lf 134700107235348) (lf 1450149) (lf 1450149)) (lf 114912724082885) (lf 3244321) (lf 85768752889884)))) (node (node (node (node (lf 106663500726404) (lf 954857684640268332) (lf 106663500726404) (lf 106663500726404)) (node (lf 128655344107691) (lf 1103496270263746616) (lf 128655344107691) (lf 128655344107691)) (lf 5302214727) (lf 3375413)) (node (node (lf 5436088337) (lf 98964100399156) (lf 5436088337) (lf 5436088337)) (node (lf 103915996995733) (lf 8781316788803793485836) (lf 103915996995733) (lf 103915996995733)) (lf 66526426767385) (lf 3359079)) (node (node (lf 31337759285257) (lf 954868680830386240) (lf 31337759285257) (lf 31337759285257)) (node (lf 12685058205) (lf 6789149499130388987926) (lf 12685058205) (lf 12685058205)) (lf 1062978719843958954) (lf 15704342539)) (node (node (lf 12953329817) (lf 116556286427220) (lf 12953329817) (lf 12953329817)) (node (lf 116561454579844) (lf 7674755362948341383224) (lf 116561454579844) (lf 116561454579844)) (lf 135255903944894) (lf 7895981168451274506268))) (node (node (node (lf 13221601413) (lf 11543543852) (lf 13221601413) (lf 13221601413)) (node (lf 6936768500368374268044) (lf 5534689829625983565832) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 6107619411) (lf 3350935)) (node (node (lf 46732801122309) (lf 112162400469046) (lf 46732801122309) (lf 46732801122309)) (node (lf 105015642742935) (lf 7453223273088327909388) (lf 105015642742935) (lf 105015642742935)) (lf 999920078253867162) (lf 3473779)) (node (node (lf 828750302635278472) (lf 12885884992) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1564859) (lf 7453250305681208459296) (lf 1564859) (lf 1564859)) (lf 1712305) (lf 7896017195049270280216)) (node (node (lf 1351717) (lf 15704342628) (lf 1351717) (lf 1351717)) (lf 44535120453641) (lf 3293453) (lf 837755299309240348))) (node (node (node (lf 106507) (lf 864790089333997620) (lf 106507) (lf 106507)) (node (lf 1450033) (lf 6272631650169745866760) (lf 1450033) (lf 1450033)) (lf 1531272257522401300) (lf 3457357)) (node (node (lf 117110136283269) (lf 100063612026934) (lf 117110136283269) (lf 117110136283269)) (node (lf 66524279119897) (lf 828739303156154380) (lf 66524279119897) (lf 66524279119897)) (lf 1859683) (lf 83570936971275)) (node (node (lf 1279039888305635348) (lf 14362001480) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 869299194036617376) (lf 792723700276658212) (lf 869299194036617376) (lf 869299194036617376)) (lf 1859795) (lf 7896071238244798824472)) (node (node (lf 11879637157) (lf 1103486371437723656) (lf 11879637157) (lf 11879637157)) (lf 119860459299010) (lf 3277079) (lf 116558702215196))) (node (node (node (lf 112161729912964) (lf 116560312827956) (lf 112161729912964) (lf 112161729912964)) (node (lf 12148170915) (lf 891787498916200456) (lf 12148170915) (lf 12148170915)) (lf 103367511432038939215052822) (lf 3211609)) (node (node (lf 118209782161559) (lf 12483084346) (lf 118209782161559) (lf 118209782161559)) (node (lf 1414164371814629402) (lf 6789167512429386874900) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 13208400242012121219142) (lf 954865381221548043)) (node (node (lf 1319063) (lf 981896877006602316) (lf 1319063) (lf 1319063)) (node (lf 55530236715075) (lf 891803991590617126) (lf 55530236715075) (lf 55530236715075)) (lf 8121147449) (lf 954846690597830680)) (node (node (lf 1515697) (lf 1103472079396962336) (lf 1515697) (lf 1515697)) (lf 121509793849541) (lf 3162407) (lf 1053928082765594652))))))
set_option maxRecDepth 524288 in
private def p21972 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xeb207cc47301f116ce27685b28cf710fc33d847c996713bc2b24cb1899e16421bac37706ea1592657c31f054d32b663f82fc9957102c0ba807c9953110423145ff834e181c2ff81d6994f09ec1534ca598b201b2651c13101c13286291851e993f1484298851c993b138427b4c9b811e008402a4c9986ca0ea264bc19700da16ec2fa4c9586de0e7a649c2b718e9324624183b2991f174c2de4c8d9896065a645c5e502911b3662485d30bba1b3402b4c8984ea0bf2643c3ef00d9321626684648b4f03cc5e585a68a7b14f42c84c8382ee102c03e4c81803a0e72619c5c3186531fe31b854e98fb115c0604c7b899a1642631c1b303a530ee2d4861e848715e42cb423f8486163411f4be38a4e164236cc2b71846177c63a467b8cf61afa133c26700a91b5e204807e8dab0dac1cf46d38a4a0912366c0c1091a03ca2dfc06b0b7e16ac132437182e605d42c8436f86e20dbc2b246c5849a1b0e049802b045a1b02164c10d18e90b06160855d05911b0602f8c3a8d6f106c21a46b589a22f8a359c4cf17c51a8e5d9893e8d2f017c63140598092016202ac04900a9015e024805683af01340eb406f80be01ba107c063041d0526030814880d7017c03543d780ca0f5a1d4c04f075103e602580f881e7012c07940f5809603d207bc04b01ed0f5603283d480db017c036407180be01c2108c06304211a0e36686828d231b3435146418d9a1a5a2f6c6d70bd917f636285fc8ba71b142e945c38da6170a2d1c6d30b4518de32086368c53190431446138c82184a345c6910d1519ee348867a8ce71a4433946618d22198232bc6910cad17c634885f08d5b1adc35646a58d6e1a9232fc6b70cbd195635b86548d331adc34c45a98db216a2353c6d90d4d1a7e36c869e8c7f18fc35a46818c7e1a02334c63f0cd1192e31f864a8bf31acc2fc45a58daa1692322c6d50c89153e361854e8d7f1b042a746b98d7e153a2d4c6b90a9d00462d480108b4f169c00845a58b4a00422d1c5a30021316e02480990232008c0ab8c5a98f314c463bc3330445308e0268c2298eb029c078c04b01e1303e1888c0e855715a415542ad8ad20ab2232c56708c911ae2b3846a88cf159c23344638ace118a234c56708d10aa62b482a8855f15a415742a78ad20a9a0dac569036931ce1b983ac98e3049c0cb4c5b98b601522d9c4eb003d099e2d986c50c32099a308c6b70c2131be18c824098db14ac1204c6b812601340d3822d17b2075a62bc04d0572315a347c5310b3918f6347863c98d3163c1ac45e58da6179260fc03900b9023660f808c83b301340ec45c98b9202320cac3490329319e32685ae98cb0bb41614c2384a6308a32cc6d50cb11876046861d01e5001615c800498c7008403745cd8b9a0232630c049021a03ca62fcc490cc9317611382608b87170c0464c1f983e099a61ec26f06b91aee36b86bb0a9d181e02486069863312430c4607804a01522dbc10d012e0934002c0490b6e1a3c30381d7001a001461845b7809216dc2f08c3c8c8f1b143234c17982e31322e2c5c50119316e625819498b331242de4c57814e03c2106c063041918be36b862e98ab19a431f85c08d0b1b5c34246cb8d9a1b2a2e5c5cb011919b636b866c98a709d41494c5184ea0bfa627c2e906b1077e0ef82c2989b09d414845d18ba21b542d846038d8a180a625c5f718931b142d94c478c2a099a316c6d90c5904de01a81368b771b542dd4c2198420992613c54f184e1a4a622c6010c171b543054c43811a01b42e186d30b713106049822d04c930fe019807a8b8f171c04643ab811a0eac2e386518d8a194261ec055000603c261dc06b04c2185e2dd86d50c2d177636285dc8c3b177436285c68b5716ac30e45d98da6176261cc04b004a025c0868c3780aa30760468c1d0b5d30b632685f28bff30b42ff4c35869a09822f3c6d50bcd1936369864c986717cc0cb45df8bbe1acc3024c3181e20154617c5d9185b1b4c2d74c2b8bea30a636a85d0984f1b6435c4c258b56181a354c6d70d51308e0d581d69843023460fc615183b1b4c2e14c1b807601ea608cc110c59306607f82c682bf05140af4c178d92188636b8620982b15a413d82a88c571b643154c138ace110426780d108c9304636c861e981f159c13e80d70551303621e845a8d7b03bc15d46838d7a153a2f7c5ef0cdf1b3433745ad8b5a1a0c2554c0b8d161a4431a4c098cd6301e36c8682980b05141804c03895a30062a786870d9a1af25ffc4790cd619de36c867697fb0c1c184828904392fee14985ef0c471b343114bf9887e12b25fbc5330b212fd600c801b09dd2fce0dd821c97e30c6c2c84bef891a2fb621d845897d72b8c1168b9097d30c2c5f3c1b104392f96199830697c7163c0d18be183020d625efc37307bd2f761b983e497b702a40704bd984ca17fc369861497af0c4c18546398da618e25eac3190b2104de09b805c97a7194c5e5c6b30bbd06d6188827d054d06ce0d981b50ac910c65e5843097a315e44d74bcf882e10ca5e6c12d0152038a5e5c64d0da6198a5e3c36d178d2f261b583ae978f0fdc1ef4bc58a5615545e1c4d1064216425e0c4d10b21144e289821e977f06dc10d4bbd8d921a5636b869497770f4c2584bb9888a111c00f4bb784f20c9c17e4bb5836e07725d9c9290926243a5d8c3a70795) (ReplayFast.packedGroup 6 0x1bbc294860d07ce017c0318acf0dde0f8400e836d06e6074c5648acb15760edc38881c30dd5021637785290c1a0f9c10e801d07c100063778ae10a5218341f3807f007600cc0408155010a0004030806500c6388c5998a691602059c59f8119191a0152712c5f9032d2b86377860d07ce14a403f8ad3802e0f8255bc14f097e158c185470b80c2018c66946e980ca017c5708ad3156e0d741a4870b0dd1388e1f3807f002a0872710c55d0b311c2e0e1870a9c3f15741824715838608ca376c14f1c11183630685270e251836293852900be018c376852103861c54119860d19a11bee14182c28ddf1be429086fb19a21aac32084e30a4e1bbc27886af0d16162c030806506fa0e2c37884630872110c25886f29c3b0cdc6d14e1b864a368a70cc3110609385e22b80c29c2b0adc6f54e138ac60b1a708c27d06220c1a707c579089213642424e0d89b203aa51fc38b1a6d2566247843b08f9048e0918a3e90bf256442f82df0eb1256616e82e10e791f564398959017a1f5207bc605179603da705c1a704b2075a704c443097d381e1b583ac9c0b145c6a14e03823e0152700c91d091e24fa6ffc03f00f52bbe523811315dd076627e81d89bfb13440bd4dfb899a11a26fcc16700f937de21e84589beb06fc27c4df38c02075a562c05f00ca2b12361c47701e517f61fb8bc7038b343c1cd406b845a069c12686c300d60d0c2de85fd0c0607140eb828b05620bda035c22d00d537c60ae809100d937be014815b018137b62e985e8991f00a40488c8e8b6f0ae42db406f845a01ba6f5c1a703ad2e4e1058bb68c3b187453783c7172518761e083b914d9000e04c824d0b8618742d7800300a937a61df8ba29bcf0f245cd4de583860a5c6f1cd7309f135262be8d489bc318846b74b0d877e2c326efc5831bbb16a43634bc18ad22f026edc2590009376631082969baf13346814dd58a562f526e9c3bb172d323e0ae8c8e88f315342a384789ba304345774dcf87ba14621eac36907a937360e184f8991f01b464780c09b9737145374dc989c213c26e3c31904da0d826e2c3bf078a2e4a59dcc3b05212c766888d2294c72c74531810d1675370e524811714a937060878a3e9b7f04145264aeb95d60494086811915d92bae6df8af302262baa6dfc107023e2c3a692c3211a4936f6310829297830c7c5e04dbb86660c3c1ae4db9899616426dbcd5b18a536d62da8653077e0ea400380569b67157c2b181bc9b630c4c1834daf86ca0ee41d441d984b607626d6c4cf08c536ae019805c9b53005c00e8bb908cd369e2008da586da0f7a6d1c57b0b31368618a8bc086f70dec2b24d9f836e08726cec6ad0d11349e353861e8fc30c3c69346d18c521b442c1477f9b3a1dfc39680bb0fc11dfe05b80bd0efd36763a187ad01722202601c279028a300a0b2c06902c9366e18785909b330e1c6cbc4e309e115162a285471abd0b9e1738d289b2b15ec19b859a9b27112425e8d17091536461c284f09b1f0e1c68543f189c213c41f88d8d8cc21a6a6c5c57d0909343631186411a1a0a4a68ac4e31a2a14226c4c4e30d261a9c2844d87864214ac03c824482cb05942f7845c9b0b00fc0414d8389c613cc688cd110d3936061be846696b30ad45ac4d7f864a16626bec38b1af71afc6bcc67308b135de33986be95e32bcc5788159152135d62798d738d3218926b8c273016e0a4a6b7c2730525311e6618c469adb138c2794d6b8a5a35a6271820b0a15359e1e984aa8d7b15dc35e4d658876124422d4d6389c6082c6b0c3d30a1d357e22d8d5d8526356e31486749ab3134c2cd4d5784160c0428586ad0c65355634c84f09a0315a46804d538b1e0d826a8c5310a81353e22484d9098935362bc859a9a9700fc03f4d4981fe11042318d47979212220dcc1b9037615926a2c56503760c2a6a1c3e107ca13240754d4180ca10842e14d3f84b2171a0e2c1a7038934f611b807e9a772e641e28ba2890306c410d4377889612041bb85649a7311246784cc78882331a69bc4e309ed34d633786aa9a672a6c08a8a829a6301040734c7d806231f2697c5230a3517461e384570ba2015a696c0a3014e2a122e8c5d1018134ae2d285b08c3b012c30e4d2984f60c7c1544d27865e0a0c1824d2589a201e40bd4d2389c213ca690c69f0d25347e06782a89a3b035c17882a881d7112425f40e581d6004c0724d1b8886118a68cc5210b21345e1b983ae9a2b13c41d1c6410d550e661cc80170745344e01f840106da0e6a688c6290521343e263844308c934362a584f09a1719b434a84f10a921162684c44308d1341e29b85189a0b11042334d0388821192680c3170b2133fe13d82aa99fb0c5c154460d8d4e183267dc57d01fe0b1267cc21717ad33de26483dd097933d62658cf099e715f407f848699e3053c25f4cef8d0e19bc22d4ced84de0d82675c443097933a6189859099cf053425f4ce58af2338e0c3859a99c303741564cdf817a058a66ec19102c1336e136835c99b318b42f54cd7842e146a66ac26d0a8133362988ccc99a709d41804cd180ca018c6644ccf84d20d62666c5971997063c2cc4cc989c6143a663c0dd08c9331621e84b09987019421185c2998313242614cbf807e01f265ec15d00d52ba657484fd15c932ee019807c997314ac2094cb78af2166265ac36b0906)) (q (ReplayFast.packedGroup 6 0x22b4274843b091e2cfc28447a784e615d42d447a584e60a423cdc26f06b1196e46c86b9108918366cf86fa896b08ac6644403880612d43068e310cb61e6c41989a1118e267449181c309c21e7e6ba879e8f3712d471887a5123e205445581c304e61e6c312829105a624923d2ce31132a20b40e1879b0c4a23143cfc273059e0a423cdc4e30d3213ca35cc273059e070c148465b90fe1836201860d096a38c432d88050d721f6c3d387fd0f721fe43e5838b0386138413982cf1a2213da35cc3cf1c6212d430687c3190e202427187dd071621ec3cd81c3147e1a4c35385090a5a165c2b585790f761fa4139843b0d711e6e3d2879b0aea09cc35c8e0f08761e7a404c60d0fdd1f0e2d087c90f3a1f0c72487b0900b1eac306c4cb0c1a2ada32dc4b508060f3c32d88051012245440d8943128e0e2c0e1806909c20fcc6c684f690130f3c71880bd137e26141c5884300d20fcc32e88d70c4631c2402c4030cb602f425a8e31190e0f3c71c88051012245c1c5887b0c4a19c422e854d0876383c14a81c3102d20267188c87130e0e2c43d86250ce211742a6843b1c1e0a4c14a82cf0386202243dc6991b2d20161e784031c6212d432d8e39128a0f3c71884b50806196c71c8e3a8cb70f3c32d8804896b0c3c25a480590f6201444c889d071601a427083f30cba1904278465b879e224427188790716200403483f30cb61a9c284852d1cab0cfc2ce4e538b2e14b42844e5187e636346cb4e4f885614b42a04e4d807a020a725c26f0a8139260e1827305a6344451f4e4784e60b4c1484ab789960c5455b437b86f20dea722c8dd059e2512721c03d00f9100e1898403067e387a720c7f51c7f16843e34e3d9ae60a5271dc0bd138a2364274857504e60b3c6b786250c3e1ab42d48509087614b45e885969c7302f42d088af127609cc2b88c3509d2189430f86ad0b52142421d852d048624a271bc69b0d3a18a433982950a9a1172686c67308bd100e2018313096a380a201c20701d6100c18983cf1c6212d469f8e191a1a38dc05e87f49c6f24fc46c89c104e60b3c6648d27052534362d08e1912721f1c457891319920e2c05e82d31a1a1aaa71ac52d064a1672599c36d07c112d61998b330b3612d4719c55d14d138c619e8e298af6166a643c37307c1100e265814f190d03ae075833f06260c142ab8ce9080638a270fce1f0b3538be24787e49c5b0a0c19d83049c57123c4d64e2984d6091266dc31919b5389e2bc85649a3b0c6468e4e2392d6127c3c64c0b86da118a181c6ab0c82365a075c0eb06051436268850c86070c0c63c463798160c02181c6370606380a31bc3031c32081c1e78e230ad615e42bd8e270b4222bc494893d127609cc21d84e90c6d389e4e389b9138a236421e84e904e618da711c33f0b35386644b8e178b4221926dac01b002e039a69dc2dd05a622c269ac0b30525347613482488897112c00f4cbd8aa2165a646c6730d3531e6111801d07c930260c282c497e71b24310866d0526153422d4b3f9a6a116a22cc43d198a302422c46b189c61ac4278450d867e2cca198cd3b14e50c0e109831304da0c0c286824906620fe42a08c7904da0c4c0fd83588a1b100c198cbd50662155c6d8430386062cfa075c0eb029a13242864bc599a6215e6088c4c8d630e8c287450d978a12fa075cbf30a1a03aa31bc6830d56143a286cc8d10ae0f3c26484bf0aaa156c5ea82070b36165c192852d0a1a1ac431b8c8911ca16844814857879e132425f85550ab6323442b4cad870e2fba42bcbd50b36165c29682070a1a215c2d0889690af1ac431b8325040e215c17e82790682212a075cbf3191a132425f80eb112a156c21c82070b360c944d68901138626fc13a857309c232b2646c4c9190f12fc2aa8ce898e30b3c6b74c3585a635ba5f9cbf318e2323464383cf040e050c0c281b7030e3474264859d0b3614b42bc8cbd1b6a0fdc61a8e039336347e2d0891c986b347c28686ab0d62190431b8df11b3230d26f8c9711bdf16844874db5882a0df469f850d0d561ac432086371b2e30d269fc9c71a73168449e4d1f8fe626fc4b789ad017a0e1c2468b089a3b2164448889509c6143c3588637060209c413c88510af60b2a395c0bb017a1caa678c637060132f61368cbc836f06dc1114cbd86322cfa646c0150445321e05580e899070e9c5a94c7189920c4c1818b3297e7132411c8bf2986b334c47e4bf3830e2cca59fc17d06b92cce2c885510b351b0604986c0960300c470b4ae9813636d21f8c38507e12b960268d3e95c3025c6384ad3813a30d24acc56f12b12b3e0118e0280df02946f7402b805601ba566c095190d2b2e0148cbc8d6f027c35b46ed898e1bb2564c31f1a3d2afe0148df095770c5c68e4aaf899634e234bc08f0d2d29a61878be48ddf09f470c42e7819e0b9a28ac03b19050e9628a8bf2800314840004085807a074a000c001010a0e92374c55b0b350e96032805f0a52018c56683a50a27007410e43a580be01941d283af15c90e9602f806300ca2b342948d9f0dde0e945f38abe874b0e94562806500be144c574871c8a2714a4030805f00ca2abc0318acd0b1a14d4289830302fa1ba2388c3e307c2110c1b684688dd71c2c381460d87c60f8400e837919e20882042c58d0b161614042853d0dde18341f38ad30002) (q (ReplayFast.packedGroup 6 0xf4c34484410af2398c6858d5d155d1a262d089331cc624a421f86889c03138c0a886ed0d5e133c2b38315108a070c4dc8da1130e0f4c5f484410af2398c6858e55155f050c5574be99372138c4d78e63087e3802534c5711d6d1abe3578a3f1a7d1abe0a884cf0ace0c542718be91c320ccc5348da1060a050c0a78879040e222c1e9850f0d561abc320868b09e23afc7334be9862a0374156814b17d139861ca84689ca719a42fd4d7985d21e6a557caaf0d0e1aac72984ae98ab134c7444aaf8c82188c14b82910166152c7548468947f052c53446ed829e0c54183856708861bb42ca8d0a8ddf2ee423244ad8392073c00f43a58a4e10520a8c151074a116618a8e7f0cbd0e964e08151862a39fc0a8860d095a0e940a88459155e0c5469f85a11c32138c49981c3087a3984344c8af1aba15c451f460d8b422062256c3a502a2116455784ac896b315421744ad84fa15a418a8d3f0b42138c6d089331d3610f41c58e9f09e202cc34982ad180e35e45f443a5862a39fc701415188b22abc2bc8315138e266c42289b91cda12d40a88e491c720e940a184d3112e183425681c311b21a1c139862305220b341ad4151938e138c18a86ef112e16642cd852d09a62ff40a184ad0d0e1a2431186ad0cb6054428546ef8ad238440a185991b4214b47508e9a896b271c2718459155e39b4199833d11b212d444b865b04e6187c2d48575138912d619989c709c6266c22c8aaf1372211418a85691b423a6c1e9838b0dde050c66286870d12190425a46ef84fa39b44e3830b17d2081c156850f01661aac3378e6a86b7060c1ad4303860635121d2c27d0ad239241998e390286166437784d30a5a0e9410384391a8a36742564eb784e60b4c6ef4eb58d8e160a22cce8708b234fc7018e1909c6398c6ae8eb50b4238ec40c8929115e070c21d8a3e9d6b26bc21d8e0191b23adc32d4459862a15a413e8ec71a7e368474d8e031c0216844dc89af08b212443c882f31591380649e89291c023ad2755c6950cda35b4755845a9b43149c6d04ec985ae0b543c04ec7829e0cfc7084ec5879e3322761c6250d322cfc69b4ec18aee09cc35f4ebf88722cfa75ecd731a6d3aee1c58387129d32366468d368b5b16b43494eb99aee1172750c3d31d413ade2bb827318753ad64998459122537f603a8dfc9d670e1c6bd4eb184e60b44757c0bb05253ab613985770d053aae05981bf05593aa61be84f69a8b138c2854d0b9a8a342a753c6130d393a9669a86ba9d47070c6c14ea1998a14266ce85089d3f11746468d96902f070c3d2445987a60e2c6fb84590ce2050c356881706153a761c58df7191a13e24c2c38b13093a6e4c38e998b42244a6afc273087a357a74bc03b01cd3a562b98e93887635ea748c0b102013a3e614864e9d1b301c2564e799cf23a2e01f817897df0e0c5f74e5389a6394a744c52d0b2d3a1e18a8e7e9d0b0c5473f8d3e9ab335642564e838a5a12bc26985969d0315e471c4e7f8296392273ec57909ba38e273dc0bb0ee939e603f8178955f13645574e7785ba22aa737ce6f0f2139d624c8e73893a1dba738c86505ae2142737c49b12e139b64dc843d133539ae22e899a9cd3225c438849910fd396e462849911711ce672b87390e760b5c3a2484d9106218416b884c9abb357472a4e599cb639647344e5b931a266c24989569cb3123c24c895e9caf395c72d8e589cd325c424689ae83e70d6c0f9835c9ccf222c43c8bbb112939967328497093e257a732c76f09261e0a731c3151cc3052c6054e5f8ae215bc4564e339c6638e272dc2dd1cb53976199835a9cb70b3c16d874e9cb322dc16887689caf0b4c16f82dd0e8d0f961f284129cab2364167893e9c930ccc5fe4e3b8ade15c446543a5860a0e942b24e398666166a716c2d305be1d2a463c0d1118d34d621c854d1a6a11a26bcc1431775357616982dd115d183619787e10afa0ba43064c0b85060cf41834151840e38b2075c15107c6054460580ea9a3714a46744d119ae6348a605c4cd07ca0de46054aa181de2a82686c4c71a35196e32d893e9a1708741854cd585a60b7c3a64c358ace149c2668d9a97f7124c4d4415181d6110c2638151097d058e13980b705a22fec0b14bbd977a160a5eec4c70886118c687836d00860e7259fc37d08c521ee167880c9053131c22180451037010423445138b42248a075c51301d5143621f8828880714a466a40eb8a1a206c59f89250a1a38c420183e301d621ea59fc50d167716844cd481b8a1a206a51fc273167514362868d3f0a27100c28980eb07c5269e21e899c930b26146cb49a1887626761c38d99130b35e434d47c3887a1ee621d89a68a1b100c5ee850d0af20f941bc84848a1b2674201898501d6144c71883cf1caa14b428689a10fea02f471d87b90f8625224d0ce391c7d143629383150a1926764c2840301d63864289c30f0666387c28983e481d7149c075498588060f8a48ac9c10cbf168449c44b58cbe1ab451f84b507e5231e0d0817a913b01141cf48998716342a43dc5a1102a247c49088ab038609cc419c2d31639206e44185a110c1100e201858b0dd1205e1038cc89013357422f48059a1a1a6a3edc26f05ea0d82201c40309921ba60a8833f0dd212fa3e1c273017a13a42ba85090d56188c3418c35087624c23dcc8b71166) (ReplayFast.packedGroup 6 0x5fc2434f6189ba121a3f1c5670ad2220c3c080b70fc53d7e3f180bb0f5d227e44480bb0f0d1dee3cb80bb113d1cfe1cc89e08e53159c2b4873f0e5202f43bd4f0380623c0a3e2c5670ad2246443180bd0f890236050808c9ebb09d47adc20b06013d66177879a9c67060c0be8e329963159c1908cb0999f0c6419b8cce9eaf0ccc1ac4cc199823d560c484bc9ea70c9417e4d7f8a5a35fa640c01519013d4601d80829e9f16843b04f4d8af213742cd426184c2181a7a5c4411e9315f407f84889e8f159c26385909e8b00cc03f4ca38882340c2318043194533ce2208cf28b5b10f4271838b09e20f4c2d64ca78086118a5ffcbed08762ffa393c43f1acd0496393812502b62cb25ecc22d01262f62594c4cf08d12c961728ca68e4f057409247258e4e1cbc16b8724955b11d476145cd813e1732535c3390b352946266846a8a9b153423e4125956a055c556410f824a2944088810f14e529460928a4d02522942092c127024a04345944a4b9496049c0868b249497292c0888a6a9e8700640704f41814e03ca79fc0ad01c130c60dc821a84c330c41304ca38152328a79ec02100ad3cde0098f369e7709e417f4dc1823606445758dc116b93ce62f385f4811b09440464f3780360e72589c105021e2a42325cb1905662c4a2e0c64b0b813cd604f819697b700d45ed4f33877a10ba798c319199d3cbe6d5820498df14a46374f2d86323cae17a879a9e5304c4793c0a9020136f605d8dbc9e4b02f46b74f23898e3832790c1a106361f6a78fc04503a53c7618882ac9e3703746944f198ac61574243468d8e66127441644d789ae05242f3868c9e2f2ee42314f158b1e1192789c19f066a0d7a787c3171e1d3c461718c149e1f0b8c6534efb89c61a643568efb09e53aa626c8ea89b7f008c0528157012e05246df80569e1b11cc7684daf884a36ba785c41f06d20ea2784c0a502913c1e10f821b037614622e8c0230ba13c161a985909e070d941dc8457071d3c061fe807d002e0f7a77fc5310a3538262638e0897e3133c5f84d2b84ea16a202ccd2b00b13bf634a86a91a463bee6a281bf040e090277cc07d0491335e2928cd695d310645744ec3820a3b4275bc0791d6d380618f8ec298f30c5c70045178a2e31e2015c09300552b2e0488aca9db30c4476c406b811e01aa366c10b0d993bde1e2802700ad3bd60c985ee9de700d402e4ef18d2a13e2777c1cb04913bb618e81cb054d3bae05e8c529dd30c742c8439b80860e6a773c1810b3517be21e80b908b617bc0af4ee586723b8e1ad859a9cbb0c3c72e48b58b4222d2770caef160a29cc0838b288d8b2e3c5b28adf0d8a2dda744c2c503c20b2a738cd5d1ce1395e734890f059e349a42ac8550e73395c39c4e779cee213272dc1db037936fe2f385b09a4f396c46c4b838446091a117c20b045d2d7e744848f093224325aecaeb14aa36fc5214b5b9a4e142a56ac0d11a1d2b465c08b5b045a2b1a560cac117062b541158b5e95832b04113822d15a12b06560822916b93b7e10582fc9dbb22a416c8758959b00b45664edb8362088276cc27d05512bbe577811f0212294276bc4370a813b561b6801e9da723ac24c88f09ba33b3c57a8dd1148d3b4605180f29d9f3b3c528811916213b3e082810714b9316e5a78a7b17222c2462d8b388a0f141c107437986f20f7a766c2c703160b0a3dcc6ed0f72264a450c85d0416228228fc21b0a3d0326064801e9d9709fc140801e850f0a1414346d7807e1b5a754c4491d510a1e143801e9ce739cc4ab4003809a000a737ce6f13353b2606e82ae9d8f15f460c4ec3819e0aba487c93f123a12644874ebf9d922322056c0ad015e159275ec5250b213ade2688cb89d53132c25e4e8784ea09cc4514e859d0e3a1424d849112c539de73b82d310993a8624c849f0ef53a26485849312310fee1fd85909d0f26443c0849512b53a163ba848d0f0d378e6f182909cff12240c684849cd722d43b380ef125d399e5de8d909cc70df46cb484b89c6364239cc73905c20b644254e55840e0f3c28748559cae1ce443482d510a938f636485829c030bbc6764d9d89c629a2685c2731d45335625682a6924f10f421d892696c70e2c5b14c8d991a37da5f5cbeb16cd2fa61398d7a97433a9c11a414b862a0cfc0a5830696c70e1c4a8494d83861a2240dc38b070e2532286c43d0a191bb621e843f13211abe267846488b31e3424b89a882a3054422c89c08cb736745dd428999aa214c16c874282a33a1435782710ac6054426782890cb6119423180b301a20df43768aaf0e66127c410465b9d0e196a344cebd0521196e14485a10dda196c0a884e30d5e0a0c13e85571aba20644998da103863a6c34483d318260f8c17b8ba08ddb1abc13e8e871c31196e1448151062a053c724865b0dda183232dc6af04fa0c540a78e491c310a267438d0b13721abc13e8897108a070c0a884cf05060a242ab85631caa196c5f486251b42304c34c898707c60bdc69b83d316c60df440d81d29a171abc13e8897108a054418a814f1c921bb2557c1c31c7a34da257cd9d095d28fe1c289868ddb1abc2b184cf04e2070c1418315029e130c51f80d11cae1bb251fc4cf08d205e420087108ddb133c76182908d5f28fc69f81510dda1abc2678567062a138c70085a1103224cc6d081c31d36)))) (q (q (ReplayFast.packedGroup 6 0x6bc30c861b189217e417c8a3501f2066454341af84c206bc5448bb5151a092c62e41af835e07720f1c2610b5e185417c8a3501f207b40f481e3150e2a445478a89176a2a34125822715a50be60f581e5151e2a2404c860684c3079454482610c090b260bf817d150631d4542426183e228d401282b1013201542d786390bb20b2454982610dbd0b260c0818b030e2a1c1648a8284c302641a2824f04c20cac1128227151a0be45df4729953634cc093817f150d1b7e0f78a908c0b07ac54742c985922a121dac46d003a0ed436f8a96856b0ad40d3825903ae18143018bcb0b8e002c078463d856a2a0a07cc72903022a4c0bf8259030605f45418a9d057234b407c85e10c7a30946f58a8903f22a440fa8743151d098e112826281f303e454d47b383022a4a132c24b04c91ebe12785c28e870d14196472983e22a2a36fc4751535099611382648dbb03ec1624005950634cc00246978d2e29ec1df8baa8d2f0edc1dd8a808d1b39bc2d1ce731cea127c3be40858a5209ac0424587903216844224125824a2bc2284c50914ba2d2c0898b108a13370c08a812b161d14062708502845308a41158227154d08a65518229162d13de346884485f7132c673421185f6084227ac419077a10d2273cf811461131604d83c9086a317c02b44ad807e3daa255c00f07510ffe21e8cef09550fd625682aa82132bac5ae8dc114820424524438187fe12cc6d243558876123c22d4309887a02e422d42cf87a6142425542c7845608a457c42c38a562f0a11dc06907e908d6105862d176d046e08d8235146e089c51d4235845208ac530419b861e0c2209cc62d18a1046e51c8a5f045a299a07fc449098903d60e58e00817f113466040b580fa091a042c31d03960902039c4d904850166039858901ea02cc1668361016a03fc16e878300b20a3c16980bf0f8a159c48c892b121a0e1c5058a290b12161c0bd803d0ace15a41cc839f1a4a007404240bf8b120b341b080bf115d03fe07a82cd0b1203fc0398361127d01ce02c80f500e60b34059811a80e701cc05a40ff816a01cc07f80f501660b3402c811b83ea050207fc0f50f060b3a05ac569016a225a05fc5510aae306407f81f1027102d62d080f5016a15a443240b5859a1624676405981ea1e0c02c811b1401016602c80f5059a162405a8361017e0b743b040bf8ad203d42c482cd016a0d842808058816b3e0c2b4874080e70a3c3c18a0a80b31e0c2b482c70e8a0a3c0cd80b500e601640fb8a08816b07d4505407383ee275a02cc0f5058e15a43a2828f03360d5404f85890166161c2b48745058605ec2b38781016a02fc36e86df0f2a1e0c03983c507020e2c02c8779034a34940428a0a80e715a43a285670f0202fc02a85af04be16240598587058605ec03380b50dba1b7c3ca80730b46139c11a87371a4a08ec1cc8a0680e7097c2c4858702f6019c3ca856706c6139411a87371a4a08ec03983a1140d08d611a8ea709ed0d560fb89fe8337162407a8569058e1d14166878306c2066c167ca01069a285a163c0f502361e0c50042c38fc602ec05e872e8337159c3b480bb1249047e62c869681eb0d5416380f5023e067c3c182c706aa03d42b488690302285c1a28a24823f159c2b488830e8a047c05c87af033a21a442a8181059a15442ab82c303e2276c1a289de81eb0d543c18567033603d4394878081eb066c0cf8103051e13d41aa82c7059a15442ab85670ad2249442682cf01e9066e1aa80bb017a1e440cd87f481eb306407f81e503e203d227ac9af06ab13d42b483550b423d8c43140f593ae28544eb80f513f113d616e82d309ea0d5416685570ace1ecc48c874311551ece16e84f506aa02f442787b303361f12427c2dd05a6066c3d847b389ea0b342ab8743830233ea27ac355058e15a427a82df1c3113d62b4885f09ea14062d0873a89eb1d0c2b48855059a15442ab85670b0a0a3c16e875d070e150429687650ada138427a86930d3e14040ea818105851d0e2b487b30ec60b743a147b38ad20b7c17088668e5304240bf89fc86ab162416382cd17c103d656780a3185e03d2163cf6311860d547c2884f051e1ca416685510aae159c0fb81eb13f20b1c50187b3056e233a427c2cd0aa2155c2b4888910c60b5c0f582c7109d3e1646183551ec61ca408187830ad204cc51889e701363e0c444886305ae07dc0f58a0b141e17fc12d853914653e0e3c18f8291873d8c3c188c31f070a3c0fb8a0a9f030efc51648c3944a0b342a885570ad2230c42781eb0585230e15981eb141d1ece16982dd118622b405e81a10f651ca60bf82cd0f0615442ab856903020b1442a819d0e5204244fe4a158136026450a41ad834e06b41484d8d87ea363427c4f718a960a427b3c64d0cf91e0e7c28f811ee23e0c05d8f670f053e1e0c5859a9f0b3dc47c08f83017613743c14c6798ce3c2a7c1c569112e15a424e87409f03159c7b8899b0efa127c7394f7f984e13c2513c3c70792289a7bec5bb157d3dee4ab80bd0fa53de620483989eef19343214f75881232fa77bc4e10f4d39de04d8ef6909b39dc42688c9059e24927b9c0bd0fad3dc605985671cb23dc47b1813b8276080c09e4f718ace03f472c4f6f893226527b6c0390da93dae2b386d49ed313747b3c5510aaa121c7b2c18b1e993d8e2a885550306) (ReplayFast.packedGroup 6 0x163c0598d031c052a9600d801701d1011602286d49547071c0e6801e910736dc60641398cd60c9409c47458e8a3d7c05c80b711051d163c0872f017a1d1254fc3271e7525ee13a8d82893b12744bd4261870e098254ec58f153713646728e0c953314c4039484f8aba155c2b180868c73213c26144f5818e035400f4259804e18e20ccc25903310f6604f84f4817f0f6405f45018ada14021eac41f07a9001620c800484af14ac12b4a97899a398207ac2f301e92a560978bda95270ba46674a91811e3cf2547c26d18dd2a360858f0c951711c46d74a8982ae3c22543c5211dfd2a161758f12950714a468e4a7d898e33aa0b7c16f0c091b3605186cc8a3f148428f4a798a522e0a53bcd3b1c891db63b68e848dd30c3c724463f89b61ba2304c19f06bd14be0d381d90c1218fc27e825b084e14ba2dfc0930b7d1a5e2ad8e1285930b2434b83c1077a0ee453c42c9859229dc1e383c314f929de5d383c914ed0b261648ba89503372c5cd459f89c2123c2cf4a7f81ae340a533c4d9098e383c6438cea94c314a46584a4385aa0c9c5214a5f81722bd22cfc59f17d929360a184c2949309c435d4a4384f21af2520c57b18160a0c19e8c08947b14ac6584a3b8a5633a22cfcd550ce1130627084fe85930b245d644bd89b628ec26084bd030e156c2cf4a3b8b1603e251cc57b1d9914560e5831d055e092428a821092a70c643cd818119d91db63b684931d411db63b68497093a254a3b6c76b091e1db23e2c4cd08c508a63e28229154928de13a8294946b07741024a25828a064c193815f19b23cea504c4e10851281e199835b1c71280e1878f568b8309e435d402d805a0e3c2e0806c93ff070c34a862113f33dc4279411196ae2d8415c8b18821b04340888a3c8a6b14d42c849df823a3cd2486c11d18f9230e08c8dbe90d70d142778bf5002a0382431c2751bc5217e19c8f4c909f3d540a947e3808636d41cf47c580ce08a458a822d16451ece00a801901c51d0e439886b071621b2394c5311c391b7e212847107523d9c250463d9eca3ca231cc3c715c2312c078461b823a3cd46158c7c8ba302942e8444b815e112a30ac46507eb158c222844707e9181e18c85291e8d181601d807c8beb0dd41d845e18a6232da2efce711aba225a2e5c5231b9d172600e821a8b6f0f7464f440b881614f228bc2f31c0114265d084f283a303640e845078a621662214c38b09e10ed61cb8dfa86bb0c5c78780411e210d2618e81cb164908fe295823f0492163c18985170821077e18b827b1e1e0b8c0ef835883a307440d743458036005c07041179dc2045c1a28aed024229321a2c1150216290a195c55b0ac60b1217cc20b15a10b2634b83c514fd043e0878508856b09d40e18f5d04161c540ad829484c302f46db845e84af1324108c5691dd107b618f8ce08183174c06041e98286334a091c01f17720e54594411795de045c095812283cf0c6c1ae41e3862e3c420ebc5570b2106be13e8f1c83330ae40eb41299b62367c18640f98b2e156428c40f1812e049c02b408b84ae141a005c1871e9900161db8c988007000c51a80f9150e04a45458201151e093404e8003146a07f454480f9150e04a4545800504062c4c541818b030a06340788a93150a2a743018061035e2b92002c1291516078c54e81af000a01840058a85030a061c5418a9301160ae40cc41e383c6063454141e383122a140c78a9302522a2c15c8c570333177c0cc41af884a06bc54b4199952604a45458003146a07f47058a88800b000c51a81fd151204a4545804d0b92172c5e58c2501e2001454140f182522a2c0c58a9304062a441598dea800b000c51a81fd151204a4545804d011634b40c38a93056a0012045c003146a04a454580f1056e00161018a90800704a4545804d000a2a4c0c0818b030e063c0458a8715062a146968a9d012e01840018a97035e06645e58c9318c22a4423681ff1c0e2a3c54a824d004e30da0ccc0051526063c54e808b030e0604543809700062a5c0d78a8500c204a4545804d0b6a181c54481990b9106be2108d17153106660948a8b049a078a001c0051526061c542806103022a1c04b818f153a062c5418d2d011604a4545842508ee1b0c0018bcb151e16d430381ec800b04a4545825903ce2a0c0c2818d02fe2a1454e8a8700c2025c3948005151e06bc0f485f3033107a60948a8b009a35042e18a99084a345c54b41af868e07fc54840058e52079c541817f150e025c1a4819903ce2a0c0bf8a87012e06145428061031a2a740948a8b04b201342fa85f30c16170c0028425153e06bc54b41e78e5204a454582b904b207a41648a87012e16dc2ff81e683db07dc54441e98bc230940948a8b0572376c705809903cf2a240f1c1f7151d022e0c0818b150e043454140878372088a002c087011604a45458429153a06340c78005152506be043808b02522a2c269842115320dcc6398005030a2a146a18e050a0a2a340d58210825306bc0948a8701f205fc6998a34825306bc0f18a3503da2a440948a9a83c71ca40d7c1e30bb206bc54781e903ce28d41308a9105f22a4c2da85f906562a1c04b834703310cae0bf863d059106be0d7809d01322a1c07c8a34835f06bc36f426183c61764130818b030e2a0c69680f3076a07720d7c1af069a0d143d98a86835f)) (q (ReplayFast.packedGroup 6 0x9f40a548999812302a33ac27d05e63bb225ecc110d7104e64ab81390cea132454d81390cea12f41ee84c90a4e37c468088eb12d625c44af896f10e210ec2b784e304ea3dec35f83558ce60d5225ec139097a1d0e7548d171c1d12f609c8675099237c4293831b0b221f5c62c8d0111d639644b5896f104221c410581c314223b6c50543dd8a620f7425e45b78a4e14c41ee8f070b6d19d64ab81391be219d42bc84d914d519d64b188bb1be223ac72c896b113222f43a182750cea3aec4af859f12d9258e45d8df1073204e454c8e5912d6258c040894f1d761f4c410806915c5258e2988437080522ee6f881390fae22ec7548c871c1d22ee09c8df10fae23ac72c896b1132136c6ca489992e23aec4af896f117238ec21d84e304f235ea3ebc31b099634642a887d58672141a3b8c5310d1e165c2ad8187097d19d64a8896312ee1f5c2b984e1153d0d6e0a18e0c85e3226471e4295837e2a0a09cc9571be20d6c4b286751be204e447582f10faa37c409c88eb0cea0bc43b887d310420a5443842f192e222f44b587d3028a10f445c82790ae22084178896f09c6082c441c86f0c620c02178c145087a21cc1788c0d0cd618b42d4830109be081c54342f1816602e467e82f10edd21ce2b0827f1047086c54347d592e6208c43b8b1b0386259a3b8c8730faa220c16682df05a61dc445d881b84de3c4a33ac965103637c409c88eb12e2149c268831b0b2215445e0896b104221c40e182750cea25b445c8b1d066e0b347714675887a29a4270896c852b070c05e8c0d0ce219d434c8629052a152c279413992ae206c6f8835b18b223ac09c896486b7217c72c413992e225ac21e8c5506320d6c3e9814512de21c46ce80bd1172220c2bd82cd0271315613685270a6231542a08bd507f20ce4617851886b710f418c835b15d61f4c62e88b912de1dbc13c857109c635dc1844c5d85e2254a62cc26b176e361c0d8822318af0b0c62ac55119992c4e43a850695d70c742b485270a6209ac2a0840b1ddd259e5758a3692c3081c28d413990e23dec60681391dc5257619b82e91dc5091e2958079048d0de678383791861255664f8b13150d206e40d894e917b0c5c1ad481b91d6206c6f8486f84f215c4341481b92d621bc4aa89691036259c2cf885f12b921be4b58c5712ae25844bc84e3087a0e2c6cb886f0d2615ac2bd85a904f222f24b0c43d12de2614437848f0af615e462a896098af255c394838b087a315c4bb88bd09c209e42ba8f7e98af1ca421e896d18ab0e2c270856d1efe09e445c451585de1452625c3d31a2930de07c8519031e30be2ac8506985715ec613cda310eb063c2cb486f87a60e2c2d68c551a2921b62b984e118fd1d0e43b886d10ea1d0c439859f10dd075e18981d6984b256c5b18972983316cc2b24b1b9ee6256a109c0c519a907460e88212962713ac1ef4ab781ae343a15cc4d9090d084e55b8cf504260ae20bdc17d02f51d261ca87c481930364064464b8c961dd416a88bc8c970b5c170874882230444589864b1635305e2938b1697c334640a84229898e342208dc11b158204541144bdb88320ea25e1c0dd17412ede1908079176314ac1244bad88ea2dda108c52904212eae0218e8a83af14940eb8cf8856b1a4c34e862d0c2618a415a4a07861e281a55dc0d71576158c23282f104de2c8a5d3c27904ea21425d0c4cf08d52d862bd8b60973702e41aa4b8d8af2351a5c1c3411e992d860a88b5d867a141a5acc837091e20b220ec9bf041623f2046c41d01192cd62c48360896f12dc1bc491b86260c12369cbb908d10eae02784270755113e21f891a889b159415cc44f089a007a107c06300ca2e320d5c1ab04a6083a0ccc313042e1b4a07bc2b901ee0662591c58f18d206041b04b19982e160a58bc56718f52c56199830f06092c4e15b8b589623126441043a180720e8215fc2bf03b90b1e1638002961f2f4c7a040558046025c08c805495f30c740e582ae95e311b4577ce6512e114be5d28b65173a14bc5bb4ae183862c721adcd95066e0b8c1ad4acf85ca34a2553c38b100a10a2208c4111bfe103a54fc0bd08760e2c75c4a538cde1384613466f89c2364210ac287042a13b472d45eb8af6136c2cd457d874e15cc2c686930d361a7c32b84c11c9e2ec21a3c3210fe9057e1908a530fea294c54e8aef159e0c4c18c858f120626e40a28a9f05b635743c8857d1a92266c73680bd02be18c431a866f0be21a2c22e8cdf198a0df41f68067079e32e44c3415f828a314419283470b36057c2698e8d0bd52a7e2c78a9f15c202cc5534ae193720514629861f0c4e18b42f88c510696057a54fc9b9028a114405e8eeb153e187c46c8c070c5a15f45704aef94a60c6449f4aed89c23aca575cd5b18192a7e6388c11153d2b866288325137239b46ac4aa79a06266a529c321063238fc2d08aeb15c22b3c5538a9d06420c741898319126605142c7893b0ada294c16f849f0da1294e49d856d126609d43b08a530da2357449d856d1a92247421e8c0d0cd616a427089388da31b446294a538af2243c2208d0308c6031c0a98bc91e9612242ef8ca3152a2cd41e08a5295d70c646f74ae58b4224ea570c31306322b4e2d088e48c2f00ac30b8c40847f08fc2a04acf863a0c6470c4aa786320c8418e8aa71c7e02f470c4aa78632) (q (ReplayFast.packedGroup 6 0x10ec3e585c108f6239c26981af03a202cc60689348a9b0cec3d888b5112a1ce42b882730b061b242d08c7a867716843d8833b115622b4454843b133a22c219dce5f0f62153419d82d90c9619e4350875d0eca1d7c27483a70a060adc4ac454d9252397c2c186c70cee18ac36786a50f62153421d8139133a24aa2a6c75d12421534485474784e63aba19dc66d0d2a397c16687390ea222ac3a388ad116610ec5cd84e90d760cec1388caf037e348c4584751859a1a545cb82d909d21d743af843b0b821d440da81bf1a462ac23d8cd3f0b421ec4457894185b23d3a3d8c5a1115e38ec3d885829257160c36386770c561b3c35285a10ec624ac4a0854d81de0e9c274847f09fe15342698e348f631b1c33b86c90d2a16846f8865f0ec224a449d8d97109603bc1d3837d122611f421c87c48e4b09041248bb51e5d0cee3d88724842709f410942cb86760b2a63fc09f18fd2f661688d70817f132405f4a97888a2a5a366c24d17b101ae010806a8ba3008c3664121824217423d7c09d0f5d31fe20c8f3296232c444224c7b924636f43b34c79848e395475b4c7586fe13942784b11962220b2638c3e1098531be1b7839a8d7b13342348a970d7a0df46fa82aa98d310ec4c2407580ea011a48cc31f1d911af613f8687076a3b2a2a6c0ef0a9a1af2227c44f123131862678cc688df09e47ad435b89960d6a15dc46f0575084e179831104263b62465c8cb1189317e247888498bb13345ea48cd8ade15c44664c3d831a3e1a608c4dd0485236e2b8856d11b5232e24788ca981700540e38ef8981311047a6857903163d825fac4e91aad2fc62ad8a6a83cf09bc0f34be1867e3d324cbc99706aa26aa5e0c43d1acd0c5e63c8181062d03265e081cf039203225ebc5631cfd2f0618f8caf055e036476540c9863e032476582a88f630b6417087b0975710ec6bb496784fe259a5cfc5a1115d189e0348626972f0b5c16c876492bf257c1204b1b84f2082c6024b158986343a578c5ab00212b9e1798c0e95c314ac58b4abb9b0a0f4c5734ab185ae0b643b146278172000a1aaceeb017a0d54313436183420d82526c18d0b3522e619b88b88dbb0d0436e497589b2131c6c9435186a2164219ac2eb066a25be07d82c092db38bc3ef49658fe2064c3c7495f9c8609124aaca73160a04645a542cf89d20b3a056cbf5015925362988c2a918f0c3c1978d78917b0cdc17488b984de215e1af81831b2920a618d88c690370bac40d451d9e0e1472261c443098e02ae31c80ab098520862b384430ac91f6e3b7801e8d0f037c34347d1899a1f443e9c46508c60e5427a47d1899a11145dc84f5072e11aa3b7cca708c918de22186368e7b02ac0a946878196007a31bc5671052318a29ac5351271103e266840e8a6b0b74448451597721d22284c85719110c5e18b8f588807149c5e0437984f2082c31b42cb850606340c4812905950c1e0c282ca85df14c42908378852b141c347855d03120c1a09cc13912e1058e3568b1a827337c40b18139186a0a544b582ef10ea1f4c410894f12da21c403484e103861424279825f0d3a280c30982cd04662c74103827116290bbe6f882ef02c50a566f8816303bf0ccc7198cda82c725ac6f881630af61ca419b8a9303be100c3e988eb104225b4438896f09c2070c15a84f282c7058c4b58df10a6a145414a88ea8a9f0f3c52645159be2058c28a815502720c5c60b89650886131c6878bdd019618e229ac1390c0e259228acdf102c625ac09c89750a2a22e447587d30ace133c18d8d1904f22594438844305a625341be8dac8a2b181c53087d082c725ac6f888eb02c61ca470e852d1526145445e8145104225b4438896f09c209d46ab45159be21f4c201ce1d066e04e42b384cf063614d4627416391d625ac2018163052b22e413c887105a620844b68ae110e1058e2018df111d625ac09c8a610fa6051445c8163033f0c640cf87da82c71cf413c876f12da21c40b18b1d00ce0a52201cdf111d6129409c8317157605ec2018821117225d40a28515027237c44b588eb157625d4343814504f215c421f854e8a2b148458b80810ee614544af47738ace15e42208c3112a91456578876f129e03bc0348aa9030a2ac2201cdf1062e04e42948b17080623ac45c8975157625ac28a868790be257a28ac14504f215c421f877309c61a0c4a786871775100e13685290a6214542014975827205ec3e94833838620ca39ec2d905a61cf22a7c77309c6082c2a747738ee625d424b82d909c2377a32dc145087e196a5cac27316392d0e2b38bf08c6f0f4c21f81450c6e12c243aca610ace133c43a494d904225344b74b1b9d8a29f232dc65b1ac5153e678854e90eb0c545f045e18af214c443a85e082f7159c26780dd063e1644293817a86f30de44aa4add84162252488c43f1ded192e3258edd12212b6e1058cc88e231c4431c4a9f83021672534c18919c5292e5258a6907d60fa456b4a69972a0fbc56d4a4b95ba2e7c1f68b9692e70c6c4ae417b899e11942358445073a25cc01f817a94230374567497794962d0a4b9cbab0739091e1908246827304e46f88333061e38cc61e49678f660ab20f3c19d03cd25762bd895c85df0ccc70882ef02fa39724b1c0691571255e10b8954917714c466b82170ac215645eb81890b2d07de0fb85408297) (ReplayFast.packedGroup 6 0xddc1d948678ed21d943e64861843a0c12427c97912a20f4c4b4430b817220d2182c305030e0c2a3fdc795133e26ec48287fb1dea2512086c10d14c608b44bb484b969e2d541e28a5c89d7345c1d7801d09d521260718750903332a439c481581be3c5a1edcc9507b60e62402c9050416211a1edc39f0ab20f6a32ec65d11dd0eee52a83bb1689197648b88c1104e2e4c4c540f5839603d416b45c989c213fc69084f28a3f269432e88f487b717241ed44eb89d6147a3cec96b1ede27021c1c79d0706267a3e4c79d0f63348c69b89cc87070e0c1c389888f3b0e141c3897c8ecf3afc4924765832624fa0acc159169d1cbe39787dc8ec701cc32d43bb87762d1a397c8ef118225fc51289168cb71e6439787870f161d5c3ca87790cb61cda1edc3db19411d7e3cc87870f2a1de463487808ebb0fa44a7401b80360e7a3acc13d1b551d1e3a38848821b2aa40868ab88e4b1c943ac473995de399439c412b899a104a089c11316ee045458f41138256044c590475b8a4a34723accb9d1bd229ca28dc5b30a351d46021839e84cf026413340e38036005c0714747906a1af4423473b9b1235b2010c0230042000a1dbca81076e374c53847398f2212544d747258e4a29c41de8a6e8e4b0f046f346338c662e6235ec387100a366232ec20b10690ede6e283b714d918ce53983bb1739181605f82868a2f15b42b7892c8a27244c1c5891c86b701f453c407380e62e7a15cc3870b3d074626685671475058e2248579057101ce69c85a10c0a145c0e8816306b601cc28985690c6624e435e8a9d0cb91af629386bc8cbb138c71f8e031032239449982790416197235ecd1f1c7e197c40c88e509c609e41058591099224cc32ec43d028a220a319cbe102c51816039840306b5145e0e8816306b601cc28b82cd0cea3bb4042827f0445145e289815f0ae2380c32f8257126610f448785830d92138c5248eaa8a27133453f40738c66145c0b1835b0a2615c403985df1c7e380c70c865f126602f41398d6f09c610f461d40738a2e058c1ad851302be149c2ef8e3f1c06386432f8073017a35bc135852d1df6189228bc16306b6057c60b451397c231621adc5a106b6243c302851703a2058c3e38819122601a4533893307a61af406b8d0506fa0fcc32e86410a251af631986058b4218140b1835b121e074406b8d0f1a0a0df448989391266312c2968c108c0b16841ad890f06b6160449c816302be38644898a670a5209cc6c18933037e09ac1e98241040e33243558641109637c228bc5a106b607440b18c13121d0d6e2d0835a88532e8c29f8b8e86b7058c0e886050d7a197c2b884e306b638fc40c891300d2145c7018429154e0bc44c2869301660b3421e86a71db224cc4728d6b00e5145e489844101ae299c233893307c62aea1adc1511826145c6b68e030d26206448988e51d3a18b413c820b12660d6c1804517837e145a35ec60503a2197c48984e30d7a380c55380b30e711af606b87388c67197c70c88190bbe342a302c5710bbe1cea0b1c5a102c511f662f887e889f249c227433b89c63dfa0b1c1630cbe04e470182b38e4a24a20b1c747059a074419d8c0f01ae2ecc2b881390cbe24a447284e315f209e449d8819074e082c30286790d42140c15b82b308fa11fc17e843f09a618cc0b189328c0b035c34a8605109610e435e89128e8f15c45d985830d921a543a3865f0272366470147478ae22ecc2c186c90d2a0cec0e880d70cbe04e43028d97109610e41be8dfb12251ce61798af88c0b138c2b885c115ce239222ac60504910cee39c85711766160c36484551c3215c45d9873b099a160c36486950cbe138c6cb837d06751cee2c186c90d2a197c09c884b12251ce61698e1888ab1ce470c857104e624e434a84e31b2e1aec22a8e028e733784432473188723602392c493134107467a781d1093e04e2229c4531b2d192e2b685828a8f0a442a3858288f7043c7a7433b8c4209cc75241d1973e074469c40ad815a038a0e8c65f08f60cec0e885a10ae225042c182f10d9219b43b087c712260c2449984c9153511ee19d847b0806197c4a0857105e23a6223dc5710e72160c36486210676192c2d0847a8c9715c42c186c90d2a366409c454d909e0ab223dc7630e8e219a19dcd1f067616844a0847b03a2153432f85710b061b243178695027238fc40c884b1226133460b864b062224cc58d88e48c9715e44ba81851c1915362b885830d921a545e1837d0a27365c32f447b863a072c23d82cd05ad11ee2d085710cbe160c36486950272212c36781cb063a15a413585291df6092429685410816244a19dc5710e72160c3648621067611ec2d0891f102a205c430447b86761ce40e885a10cbe15c42c186c90c421a546cb837d08f6219440b8d6f0e6202dc3ce447b8882188459480b31ade386219dcd1f0b4215c439c85830d92188434a81d114c20cec39d87590ec609cc42584e31b2e1aec3ad837d099a34d219dc5710e72160c36486210676219c5ec87c88677057c364869505ee35b40df82d784d614a439241d1867622d471d833b05ae1ec40e885130b420b5c2c186c90cda251c3b3892f128613845cd843b0f9617040a888e685af0b5c16c876683a315340e58e3b06761ec42c185a10d8e19dc364866d1c76248c73589470ece24bc4a184e11736))))) (q (q (q (ReplayFast.packedGroup 6 0xafc08740cb98e20dec26140b1810609ec0178cff03ca28e2041c083005e0bc418b80b10eda032c0e5831d05ad032e0d18f271ea21e444c3810d108a1fd445489628163020c035820f088631c406580df098e130c00e891e81070c5c0178af900d60bc40d18d0f0eda270408c80b1187e020c009881480d701ac017810584f60d0406ec57b149a0b12035c06b01ba02cc17883170eda059206ec06b041e037c18b802f05e203740e5831d1dda09fc1ad40dd8e7a02cc7a8810480d7083c1088317005e2be417880dd0cb601ac0dd80b90fe90846107802f15f20c5c0d182f101ba211432d87f51152261c03482111c9a3b6c55a8ab305aa238410588a684230aac15785631e2901ae108865b01ba20f4397806b0375083e107827b005e0a6c150829f05ae21cc107429b841e00bc57c8872841f00bc1078eed0552083c017829988f60a9a132c9af10ce0e9c4b2420f805e3bb42b4820f04ca1ecc4114265805e3bb42b4892b041e032c06f85b3005e3bb4153858d0a62239a108c9b10f2a1fec248899e841f00bc77682ab005e12020f7c7b310c105964e0811903de22dc4a48931124a23a40b282790aea13845d5411982321d3a0f7c98713360e2c22f866b0c5624ba0f6c8a711ba20344688d6311c104663ab8279023106ee46489931322268c4cf88f503261bb413c886c832723244d28835172623d20b2c9311aca24920b1c9870716380a08dcc8d1a7d04663a787790f2e1e1c3c0857509c210ec6be410d834620743e688b7122e24c44338069154101ae3e1838b08ba19ac315806b03260592082c76301ba20f439781a30fea22a40348aab1372051448140b18162261c3fa88a915722bd4034830a81bb20743e688b7122e24c4474893706f2252a058c81d0f9a245c313892480d71eec3f48a430f8100be0fd81ff005e0a8c03580b1042214a40bb8248816301ac01782a303fe07ec294845480d700bc14d80b3125a07fc0fd82f305e204e403581ed07320e0c346815116ce2e443a3821f044e2e2a035c2e500d604e4017863d05e224b414d82a30166080c0ff81fb05e60c5c2b48f5101620e0c4b380e309de389c21c844910c2087c41e811b0f021e6474f8794816315e431e80b3088225d471381bb043e20f408d879080d704e4017892d040607bc0ff81fb05e60bc4058839907061db45be8a7b16ce2e4406e815501b201ac03f8ae281bb0e0c0598f5117d61d1a058c2e5005e18f4178820303fe07ec179831701ba3d443c888450e72068c086402f925a07ec0d7802f063a1534042402f827224b410182f305e202c41c181051eca058c0fd81af05e20bcc1018139070604142bc821f073207bc0ff83e302320c7c156868d17ae2c2453d8b7d16ce2e445c5820f16560ebc0178049034e026413280a306c62bc208cc2f1062e080c17981a312821e42082c3990eda2c2453d875f0232041c5a7817f165502c60588579187a25d417980b10af207ec4968467187a0a6410182f1062e002c0828bc3099e39e2082c1a307c604e42348791130e26e469f8915070a0f4c0828b0702322d32234c4411719119e22085790ad20ab4713858f08d20406640836f09dd02c60bd81fb035e24b410182f305ca0bc418b81a30e72343c32d8dd1020202c479b8466928727344da857d1b9125063468dd09273060c77348158202205249ac5310a823c0428c492f9206236452189ae925b07fc489c5310a423b5a41ec81d10261cdc40687a9144a20f240ac76d1ba10bc640a82f1062e0d245758072902b0bc41a4831700e61494298826b1dad1a1e26d82fa896715746664105948a295c0828a4e87eb09e46024395858e2bda178c3f5170620541fa82f1072a12ca28ac0df0a2a1a1a1cacf1b0a4e09ec2bd8a39162e076c1ca8cff1226073c5dc43958ad2037c0658394896712cc18b82b38b42380c69f8915056604e240ac3f505e209ec51c81e507ea0bc413d8a3903b615ec4968cff164a163c40a492d87ea2e0c18b85a11c062454494859f8a26167c49d49219a7e380c35e8914923f3b5423144b3929a0fd618b807311560c5c039892707e9120615481c90ad2208a154c5310ad20aa41528d1909022a1c64f85590966165a154c873055211ee2c7891e87eb0fd418b80730a4214c417881b510e60aac657892101be032c28d8bbf125a080460881a31e4e11ea496cef304092486039853118222482491cc2f150d208e177855910450fd618b807305e224b44918c0f01ae0fd44398f15055124b618b85e100e524ae177855909022a1a493c53109022a1c2ac8b1292470c5c490c1390b42380c48a8929057224ea48fc4db0ee1244e78a8c14902b032c06f8569003e0dbc40a4395803e04ae2c6839506f601ec095490b91e2123c47b48b38886131c06e80aa85e30c5c172807305e222ac45985310ad2242c60b84cd054611942ad8b129217148429882ef11df1564473ca870a3222d610d801d07bd22ce2908f470546343a227c4c715350bc618b82e500e60bcc16685691156113c17888b18af22a64177444f862e0b9403988ab05e61a3448a8ad300e616dc16685a10bc238ec22788af1276160c13c84e11bb922b627085c091570c4419f829485e3168471d876d122a380c17889129153064c3fa476597ba2c52182c7650fe906ee18281bb10c1220e68b8a7d075e) (ReplayFast.packedGroup 6 0x1d820ecc2dd05c21d020e7cbb305ba03ba0e5c57b03930b2c71840df8af60a0c19e80de837710fc69541b58ade15b428b82dd110d06ce5af82dd08f906be58a8d0f1a1a0db4638414185d603440d081af1e8a05020d7c4cf105106ae5e48f48832713646ca417b900211bc42c4165817a15145f9858282b31364740414b90be03ba095c56d0ae2235208fc30f06660a5208dc3390b39041608f8c9a81eb163c12440ef910a124c43840e3834e1b340ec40df860e36c206ec4991bed035e2b281bd1771034e6118c450355033e3c583d30ef1032e0d98cb2819320bc41588310a1a22b2062c5211aa102fe05f88cf0ae6237a05fc5750aee26ca05cce2b1331021629885210a3901ae5b1899a805f01ac5f0806b062200bc60b85270ad2368413e8085039619d41358eed035e038c09c88490492080c1d8840b05910216017806b062215a460b8da104fa021405c886103de007410940b984fa0c440d781c910c10216455806b805e100c0354083874e1dd2035c02f00d6149c04181cb063a3bb4042826b04ae158413f8223126a0922041c06b020a020a058c57b0db9020e0418569062e00bc29380c90bc202c417889151c0604e41c389c509c2032c48789b9134e34fa058c0830af200bc2b48c17088202c406f829f02560ebc73f40b18106375c0174083816202cc01780830b6e02e410740b1862e0bc405c802f010616dc0358e03122a15a429384c90b2202fc0588e59027203141c381bf0392073c76d829d09de0e7c2268b8b0f62147c34d8673195a2f42062c2ab0aba3b2c02d89390281020e04180b301720c5c72c816501723964058808301a61cf406280b3062e00bc29382f10ad214c443985b30a320f6c1e789c1027201ec4dc8e0307fe0e1c26987f515c62ce454f8158810702e4058831700d60bc404180d705e20c5c4e08e590272033c1c382ab037e046c4dc40d783762492067c55d127230f409e40b9816200bc03580d7099a1852058c02f0a4e0bc42b4884501621db405c85b70992164406787b3054a306c1108ac10a4e212429f8414819f00bc05c80bf0b6e02c43b6831705e201ac4e081a302720ec40678767070e03745a7834f10cd037642280dd1a7e082c3b6839f002a004c01c8221102a2d041a78768817302c41788317017102c618b82f100d62704422802f0ad2305c09c80f51e4e0a7c05888b30b6e220c68683cf01de0df469f820b0d6102c607a8f27016600bc0358139062e0bc40588515003a0ec407789b90fea2364512879081eb00bc266806b0c2903be48488a70eae23ec06e80ef074e2c9a06ec8e9114e0b543ab40cf83461db44b88b4b04ca2e72035c02f0ad2033c293806b0193132454e859080d70c5c17882f301921a3403540d9999a087a035c06b0f2226e470187f51dea240a067c0c9062e0bcc172802f05e215a43b681a30a4e04e405c84c9017e16441d882a3019e252449888671905033e3b68791133622a452f87f48173068c3b689c1027202c43c8899b11521fd41c380b9169e212457a40c9805e032460b82a31bad032e2788d3f0d26240c422823511b1032601784cd062e0bcc1788c170546294423283970ab630f40d187390f2201746e840b18ed224c424a89450ed222dc4a4893111d224dc2ba84e101de0e9c13c867a80d71f343b488e910ce24942f78936805f01ac0a5806b005e03d4035831f01962c940e481bf05e2284456780d9036a00bc13d857b043e15a463782e7062e02b434680dd17161d0c0c980c908960dd405840cb85360c5c17880cf037e06d4065806b0e8604e448a87c9127e1a4c31686a70cba34fc0f6890317262112067c29901970a6c0df82f1036a0c5c140829b00d600bc0df80cb1592158c06786ae81970bc40da89c100d60bc418b873902f602b4065429b836a01ac18f802f062e0abc7008919016604e434689208533318403541b580d60c7c01785690a4236e407a8873125632ba07ac31f069203d2035c02f00d609f477681b503920c4443088ab00d50a060568e5901962452108c3a70b9104664c889a3074e256a056c383184901ae01780ad1dda09fc0358223010901ae2f0806a815b01ac2bc8569116202b426c84490b36061c07f8c870316122a058c1391b161f242698693180e261c4dc8e03178234fa056c0ad00d60bc42b488b1062e04e448a8383016102b6604806b80d602b406b81190166083e18b8e5902cb248409c4119805e04642598eec823304640178873124e0a6208cc06b015a034c062856905de14c429085590a3222d428d40dd827217d472c8c950706032c08c40ad805e02b467f806b04f615ec1a080fb1d11032e3d8869b1c0619cc5f689ae815b00bc03580ad01962adc1788af9062e04e41cc83831cb205940df8edb1716147c0c987c90d261a6c4c3862d0ce62fb406e8930832720144e5416580d602b40178ab71cb20bc409c838307322be415582af0ac609fc14082230b1a163c31c83b3086e0f3c08c82c904023b5c4a1852d1a2903760c98bef136a037446741199396241442389b11392082c1d38b8881bb20e45c988fa81970bc4056802f15f20c5c4e08139147e02c64c389b91a7e0f4c728884500d21fd2056c02f01072be44398927055501ae0588569041e01ac041827b0af6032c3d98317034600bc1788791147202b401a80dd021b)) (q (ReplayFast.packedGroup 6 0x12c41e780f8842702e470b420f8172183405c81df9c3216840e1823a81df07ac29740b9805e052c0ef8567099a37540ef814b186a03bc05c82a9041e15c4405420f817203bc154814b03be204409c820f10be20dc15f84931d69083e221844f106e124c2c186d10d9202cc34a8e631bf503be0ef814b186a09ec05c81df09c6052c428820f10b203bc064c88b046218c4437843f019103be10784cd088605ec3648583153603ba0bdc62f0d5205ec2a78cc8841f095c40041df841e077c05c8213046a23141398ea3105908d615182d904690a8e16a87b4842721fc42885711cd2160c3648d8f10e1083e05c814b058a14ac18c821305ae15c4139820f1b0606fc16c88f104d20904103885f131a396415185830efa1b24796862f1ea50b66139857109c63c940b286250c3e1a6422985a8841f1f7c139857109c6083c42f87e485af084c3da88c505ab349c0b242c58172084c11a82a9105a2c440b242a99d0e3a8a11ac7b504e63a8c3d040c990be221205cc14b019214ac05c856718b902e606482a9046a0b144cc87f302ca2f8405c42c581920aa411a89990fe624041aa885f13590aa60648895046b31540a540c981920aa411a814b0a4e1f54298855b0ab2146472583f70f890afe420880b106e244441d42af81c23212154c14b019230d444a83dd0faa14c42ac856b0af234bc10380ef0b061b2431782318f56214442c83f5111503260648231023e08d2118c11f112903261188213019208d642181c3046903261548571055e0afc42f8b5902ca160c40780c90d910afe139857113fe070c3648b1d0b06217c4cb890a855f0f740a542a990be232c0b288c4842721442b8885f10fe21644428213112508c63d587b504e60aa20a5c02f029503761c380dc829708c40a5808d037e0abc13982d3163a260a157c14b117d0aae15a8d6c846321e40a5c5a10296177c0a58231011a06fc11dc8af04e608ce58e893a8463385c0a5c231029608cc166895305a60b341378a0302720aac405423384660b344a94233859a02340df826f140604e41c284f90d361a74330861310022164034823b085608cc0628adc829708c4046814b037e0afc46a87a50c4a1a6415784f8857f2c7469182731d0e1a7418783330c523cac14b80b70e950a866408f1e8297023444988510ae206fc69186990d9e052c2c1427d8ede074a118c7ab04620b4c3da4231811a06fc3da8273163a1fc2046c231011a197a12dc15f064508c60468e990b420a840818231059a09f42c0857f17060234494827d1c7e0ac409c83851276372427083a70d261a6c34f86570a0213fc1e683cb03aa096c028842d040a17fc1358081076618340348abc855b10fc49942a1805e1684046823103db07b443242318462023474c4231805e09f4118857b1c620b2c13e829f867a15ec28342318b420a842b3827d0af608c414f808d1a72138c47282751d461834294826b127615b41578d971efe1a4c34e84390c52021c62982410166163c15642af870a04e2156cd2b08721192151c0b7092e15bc36842a18b4208c414f808d11ca34fc71f85131c06365c6b98eea853f253413e429d8ace14847a382ee84fb023401785df011a3a6404680730a4209f42d088af0a6209cc49d8b1d038618341358541085637c41f883cf186d0a062ac8ccc84fb00bc118ce17011b0a7440d829d046209f417a808d005e09bc50181390f3a124c3b287ef112220fc46988fd135226dc16985790502051410f8a69083a2cc213ec29d0462023413e4231863208c213ec02f11b609bc17a8a030fde224441f88d311fa3a1c169858302ca1b244ca862f053e107417e832504f90a7e4c087ef107e01a44de813909d60a040408ad9074e26a214ec29d0af60ba45038a93011a00bc1378729043e020441f829f083a2b4214ec08d1c46236c01782891122160c3648621054108c617a8269053a280c2948a8f0257302c111408d825602341348a8f12a6077c17a85a31cca244c2b385790882021a046c26f04622a14118808d02560bd413781390926280c74382a90546070c15582af13050aae1c282aa8547217c41b42318256217c732412b854608c4549812b04d22a3c5418bb51976077c1028e8702720b3417a85830d921a543108293055a19bc3bb80b70fb10ab63f880b70f1d0a8e1188a93025600bc43c889309c209a45498a8f15062ed465d820502720b34733423184620a8c17a826f14060ab4412898311da070c5428275055f2c7416988be855b04e4542838502563a1c15482ab1082202c33782d317790aae0e180691b9a363434e842b0c52031472388d7056a228a154c7b50fe220cc3d042318546023601788790f56224c270802f100201a437b86f505ea0d0c1378a03027221641c2866f0d261a6c34e86a70cc2184c11d842b018a2254105850b011a08c2151c26f05460a9c0958e2d0b061b2431089ff0f421ccc5ec880a854709bc15182a785d20a9619b8856854700bc449856d10f21d0442882d90b061b2434a866f02710a863c687ef17b2234a14fc78d05be224214ec269063214943ad8c0b197628d214dc4650ede118c79b80e0853311143a4428195321dca13fc02f18c509f617a860884f715c442842658932059212bc20b10b108d646b8b951385084e13c84e1041f123c21d8dde83df35cc6e641ed85be) (q (ReplayFast.packedGroup 6 0x7a20ebc14f03ad0a1e0838104844f089c52340ef83fe03ba141c047109907b605e81ec84ff12e41ef427b805e3862001c003072909c600a8f4284bf097c1388a5b077a2972138c3bf07822d5212fcb5114b20f245a94257840229d427e81eb14c9092e3468b048477029425384d6836706cc40340db81b62ee2114c20b16b6314a010c3bf0041089e5868b0a8043008402b421f92da1fd210dc04f00ca107c2e3421382a2087a0f3c0f900e50466023885481bf06c401781d2818f070c64e40998bb2193423b842509561b0a00dc3f907f5004e009801a810718743194025808e04640128e6516ee020c2bd82130272011c5398b77009a0ecc5ce8633077e10a45d1825f049a026429b8205174a3c7c21384fd044a1c746104083808e0ac46d5820103fa2b7c5c78b65049a31aa012c57b042622f404180c71de6011c1d98739027218cc0128a610fc5031e02382288107046445e80470e722c1406383b3173a020c35780de8233011c08c8e6503e229cc09c83b3173a0efc5d185371855046645e80470e720ecc5ce808303ce086c5308c590231086e0ed81f1004b011c39c83b3173a04e4539823b02aa079c10d8b870c660efc78f842917462d94113824b0dae00942df8ade84771ce40d1822912aa1e42114c73901060d141d88b9c82330e6411440df8232037c3bd83a7113d020e39c81a31696219c4d788a901062592087c0a9021d08d63598d52818f156c0634229815a2e6210ac0190026074a0a0cb71084a2de2023c02f042a05040238534842b011c4e042118ade15b44d541ed9c6e13e20e6c62d0a5a386c64441b98452266a0d9c835017a1ea2001c003058e08b457e41af849a1b020d5c7a9016e1cda091c145111d03ee0a28c5081bf39ec43b40478282011a06ac1c30421033629684fe818f158c766404781be00bc023893f0f220b6c44b40b183860aaa055c43b091a2672023c81b1706011c05583871be1011e0238e5901be380c2bd8139138a26bc1d3857317da2ffc33884d30d4a07342cb40ab808e380a03ac57b03d9011e40d82cd01f608d416680ab00ea011c06f80b10af6033405881b3035d02c606380d50ace02c4222857b0a0e306415e81ce816b06e405a40b1818e035427a8aa30429011e05582cd01622a5c023823a81630b3405580b100ea06cc13580df0af6244c09182290199048e09c8f370356131c2218710815701d416680ab0af613342b3802f17c60c8c19e81230df502ae03a80df015608d626e8cf2815715ec2b380ab046203360d58138815700bc066857b098e18fc09c8987070a386422184c70166159c191829d015631c469f837b04e22abc42240cd805e02c42b38139019a08c42bd81ab930e26e40d58d3e846315ec5ae82ee83570e146cb8c4b0d2614b4603859709a61c9c4d740cd8af6159c1148c81019a0a0c19e836f04622082066c2291e6e110c2638323053a1c42058c4410356341203aca61019a0b3406882350af601d412b85630161095e2b383b504fd01d60688a9700ea08ee14380b080eb034402d839700e908d606f884501be2b542bd8c130ace00bc43a82ef1372261c70c8d3f03860f4c6b6873b0d2614b460386a70b2e358c269872711f508c628384ee83b301040e941a189ba365206fc0df02830b3445c412383b61f42066c1410fa20064068831b0342033409181db0669037e01780df03b1079e2bd8283062a0cf444c40df9706037a0f2c3cf0821075614281db1d8d037e01780de839b14b426040df8272040c2c085a10afe037c70c860d127624a40e1857b09c20e9c69185c90d2614b431686770d3e368c2cb8503064a0cf426988e508fe11e462886d905f9011e0e68046836b155c16140fb839e03ec1a0832b03b608c20d9c3131481011e02d804681bf2e0c54980df005e076206fca93036a037c51e802f0366075403c83e70206089416189ef020a279a0eac20103fa2eda0dac0df03ce06d41358913056506d653080df952600bc0ec80df0af6333415940df805e386406f84cd005e06d42b382cd05ba04e468d893b1252239427083a704ea073c0ea81e503e2140c02386a10d7602c421f86051265011e03b80d5072e011a118c4cd0fa5073e1a0896e81bf09ac017808d03ca386416e81cf0a5206d409c80df1d3224ec49488e5070a1384337857d04ea1a4c7a382ad0b5107b619e86fa83b307640f64213850a076c76641df848206dc10241998172077c03c80f900e609ac0cc8c5883bf00bc0ef40d98ab6157c06c41df81f2077c306419d833a0c6c67641e784d2052a066c0cd1bf905ee24e877682970c6c17a836081f302e4064c33903cd02e606480b9005e177a06cc0d9150d032601780b90b0202e4118814b046a13342b380b901f20b4c2b8852717aa084c44a84e31002216410581390192149c44988590ace13345ea88010416138c2218a9b02f6221433c86a1074e1304281852d056e11fc269811a842708d42b3814b0a4e13345ea80b90faa156c2ac8a870436005400c8213055d08d605c80f905a6217c09c887f110a0ae44494231859a38cc72e40f981f202e4109c2cd041f0ce4137860881f302e47168850817300bc05c8073041e22ec0a580b900e60f7429885e1042638ec0a580b900e6148c74385a111ca22bc3e38933127624a40a284e1087e1afc601868b09a6) (ReplayFast.packedGroup 6 0x2bec5bb845700620f0c0708033007a29945ab8e770b62191461483931602070c40f407f800e2bec0168b2f014a01bc5618b7701c2023c5b780c1010201fc0aa801718fa0f7c2e784a5191503060038afb011e2dbc0168b2f00de2b0c5bb80c1002e00cc1ef8a65094a0f1c46180568183023c5b7800715f600b459780a500de2b0c5bb80e100fa055463e85cf0bca01c459e817501820f8c252814880e3001c57d8b77005a2cbc052861b00e22dd2060c321141a3af2047c06f158628346a58381166632fc1908ebc805b00b40c48b78805b023c5ba806f15862ddc07080c101ce059c59e809f032e17ec334802d0d6d039e060806f15860f3c0368b77000e2bec65d840116de294422b87de818301bc56183cf011e2dd40368b770836001c57d815519760f9c2008b6f0786030421786650bba2a3407340c1811e2dd404f82b6811f01bc56183cf07fa06245bc808f02aa32ec036408f811e12ec0378ac303120ff45bb82fb02fa32ec7ba8b3d14ca09645b7408f80de2b0c0c48b7907fa2ddc0038afb01c2369c5ef83df16de2dc41b1845707721b7a037c06f011e2cf2038c18d024101be1e7806f00da049a037cd1716e22ddc0038afb01c203040c38b6f08ae071458f818316f22a2c3278c2900de01c20e2cb71000e2bec0938a8d17a62a2a060c00715f60ae4007408f800e2bec01480e10122057464b8195001d01b65bb8b73000e2bec532802301c201b45ba841b098901b65bb8a65086e001c57d802301c20f9c1fe83f715862dbc1e3808f02ba056c036409996ae08b45b5853f001d02561b681c517bd00b61de8d1716e100861e18b76801f2dd404a800715f600a40708b7700422dbc1e18457159a00b42de800f018100865e48b7716ea02540038afb0052019c0708b71077a106415f83e707d62dcc1b6821b167a02641c0827f096e36945978465094a0aa4532820900410aa61b683a081332dd45b8841916ee0ef40708b79086a198c04c82d48437025407083d91c4a199a109c3bd16ed08260038afb02b6029464585ae836b001c57d8ec30bb616ec55f819587ce10da02ac00700aa2bea0c3c36d007217f2090c00715f6029458f818714ca025c2e881210bd22dbc0a484a5178d061e0c88007027a2c7c57d80a501c2307c5b78c7d0b9e17645568f4116e206062368c7282df02740ca416b95163a3c63e413f831e2de40038afb01c2060459e8187013a2cbc0ab84a7032e3ce4544412f800e2bec070818303122cf45978157032d04760ab82a28227009c078410b878e2dda082c3e708020acc21740e9894a3692073c185163d023e548808f1949026e29f853716d62dec1288c4080e30614597406d856e2cba02bc183167900ae0548035025e039a003c00716de2ddc0158a65078e04e2015c13900ae2dd4015800716ee1a34097806d086e00bc7348e5916de28341dc8b7103fa0ebc5ab879d06ee2a940da81c3162101b65bb868d1cb22dbc78c84371d8e1e740cc8971070e266a02bc00716ee2dbc009c3c30271001e01580071cb22dda003c46d020a2dc45bb801314ca0f0403883e702262f2c0748b750832042c04d8b3d08620f9c0828b71008600ac0708f0b07522dcc0038d1300ae2b0c2d8817d0b762cbc0368f4102aa2f3458f410b88320f0463f86650ca231241d4800701e103a6070840907ee2b0c0858b7280e304145b883c1005603841cd836d16e6042c7858ac30ca605bc65f85f9167a055479a843716e9004e5bb846d002604145b880430056038409b805d025e2cf40178b1f01d20554038839b086e0db45ba8b73077a3cd46168f0a80e3010c0158013005e03a40aa8b77020a2dc407083e700e22dd463f8e531e6901c6021802b002600bc07484d107ce04145b880e1141a10241fb8ac316e602440388f41165e05ac5f14071883e0da40aa85db0bba19642dd821b07ae01c42828209044a084c5b440138056004a089c5b501c20f045748a9116ea10245614105808600ac36a40a788da0eb2015c02b16ea2ddc0538b71020a044c5b783af06e60a643ae8b728227029c154410587862f245b740a796ee00ac5ba83bd027100ae21b802b16e22f2405340f396ae0384532853f16d608b408240a7941a1f142ad8563088217d2015cb7707ce1144070802b16de0ee41b286df16f2063c0c4818d05822cbc58f80a708ea03cc2ed85e30c8a1a041c68199094500ae5bb802b022604bc60f410b87820b1a015c3f716e6107c2048ac51586042c0278b7707ce2c7c23a813900560f0460f8a6480572cf458f80e1027e07f41008b5716d600ac2de85b90bba1ebc7a082ad16d9042e5bb80e1021610241fb8ac316e6047409b812d14ca2c7c1e08475058f319c548411d96ee307c089ca65078204e2085cb7701c22dbc0c1817d02fe2de45978b1f08e62c3c54540e1823a2cf4089810302163bcc57d40af81ca0384057846282170b1c58f810b16ed0b560bf8b1e858f0474162c17f16790afe04a84b500d9044e532817f02250af61e48b768573056c0be8b2e856f05f459e412783062de2016c3ef005904760938afb023a2dda093c103024e3bcc53240e7805e039a159c41716e50abe2388b76855b061c59742ab878e0f045b782a997922dc2151c189165d049e0938b76853b070c2798d73189907a607c81c3008e360a0bcc179040e)))) (q (q (ReplayFast.packedGroup 6 0x3e0068bc9001d00466eb8436801f002459e82d5001e2ddc5b7800d00122cf450681fd16ae00445618033187e32ac017853d06320c4c12d83b28023001c57d80a3009600145b98367006201940148023002100a60028b7306ce0fb40038afb08ae00c40148391014603840e080c300461752014c649004716ac04d4021951a049a007c00500122cf4506843709a2149c20981730a7900360048b3d02fe2dc458f8bad001a00145b98b71001e176c32c83d500422de42538b2f00120ada010c00900ad003e58f800715f60384768400d963e00340ca8b74801b0f9c0028b7300122cf41f583e915862dbc01f8cbf1bf20554597800715f6028c0048b3d000a2dcc00685db0bce05242538126801b001c57d8b7101c22eb4768400981c200345ba800f013e2b0c0048b6f00420f9c65f8155032e17dc011800d001e2b0c0048b6f00420f9c01f836b073900860048b6f00422f24011c00d16ea2dc4109800516e60da4328800d16ea00a45ed4021801a2dd404f800516e619945e74009801a00245ba800516e610840038afb01c20d9c1f48021005e00c404f842f0cca199c32385f9071e065c05e8870801b008c0028b73001a2dbc004842100ca001c57d8b7700de299401e8b2f030a00b201ec0a502ae129c4868ded1511008e011846d00520ecc5b84029855e0022011c023163e00a45b5853b16f6097401e4029849e00f2011c089000a2dcc0068b6f06ce001c57d80310012108403280e101463b0c2d385db0cb2008c53281b5158601240148b6a809300cc0d2800516e607d45ab81a916d208dc69e821d07ce14141eb4029800a2dcc127813f16d9008e5e585b500a900360068b1f0012008c0da808f1585008e236847700450036006800516e60024210800715f62ddc014818504762cba01ec18b16d900a623684710047381c5b8400d800e2bec0aa815d1eea2b0a004c191000a2dcc0038afb16f22ddc004841f16e200a40068a65004603c42d785d9007a2dbc65a836b163e029c761403d83222de40028b730012107c5b8802916ee001c57d800d14ca008c07885b10c8a115c1b3838f07a2230c151400d83222de40028b730012107c5b88007001a2dbc0c6802d800e2bec5bb8457032200145b980e1163e04f40518dab01022b0a014cb77000e0aac53283b3075e120c00b813d00b900360168c1e80132ddc5bc819100120aac532800d16ea003c01e8ac2801b2ddc00482ab14ca2de40c88007001a2dbc60f818d027900365bb8009055629945bc83b916e201fc1d98ac308da120c0da8b1e80132ddc5bc800715f600245328023012e03c42da85f9025d00260048b7b00da2db400680490052093c038404996f2013c5b8804b163e120c5bb800715f632d41d68b6f1b52115c387400d813e0274006402996f200245bd806d16da001c57d811d000a2dcc03285c30be603840b78f35001b2dac29d8b74801301b45b68b7716f206440028b7300ca001c57d80e10a5a09740048b6f001a2b0c014809102ba02540248a65183e04f465a8b71009e0da41d58cc304ae17cc0b78b6a809301240454095800e2bec0068ac302ba02440048b6f00da2db412e8b7716f200145b98065012a299402483c10b8e2dc42e88cb5163d02560068ac3000e2bec0ae809100122dbc0368b6d04ba2de40c8800516e6019401c805d027a32d45b8804f0b8a16ec0fe8099159500360048b6f16ee2de40c8800d0182299401e809481830f2404a400d80da2db412e8b77000a2dcc032800715f6003453280490046025c045cc1d01e100360048b6f00da2db412e8b790322001c0068b71009e022c04acb75011f102421b408b800a2dcc03280e1013e1734619866902aa041465f400d996a1d62004c06d16da09745bb800516e601940038afb01c2115c0378a65001a00240278b71010201fc561408187da323a006c00516e601945bb806d16da09740378a65000e2bec00683b916e201fc561809107da3df42e2407f96f206440038dab192204ea006c00516e601945bb806d16da09740378a65001a0274038c20116d500360028b7300ca09740378a6506ce001c57d8457006203842e385c51986174c323860b0be60e3c1f383ed158600cc65d8f4502aa08940b78c7d16d6003469e808b16d101be02483c7012e3074089406d831e2de201ecb77000e0f0c1de8dab16de2dc4016ccb50279003e0038afb02ba003a002c00700de2b0c0368033000a00b45b78401012900b601e8155000a0dcc0168b2f000e2bec052806f15862ddc070845718fa173c2eb85e50d02052425283df07fa2dd41e18181094100f60378ac300da00cc01e8b79005a2cbc5bb800715f6038403e83fd080229445ba8b6f0786115c03884a108da11cc58f821f02fe055c59e4071800e2bec05280e10cfe19f461485d918fa2a340ab82c5163d00160378ac300da00cc01e8b7916ee001c57d8b7108e201c403e83e707fa10045ba8b6f000a3ddc7814071807a2de45bb8b7108e205040038afb005a2cbc052806f158603840aa816b16de100407484d680db00f45bc83cf00d900f603f806f158600f403c800715f62ddc2008b6f08ae0ff45ba83c314a200b459787cf000e2bec0ab8056807b001c57d806f158601fc2008b6f07fa2dd4528840507ce00b459780a5141a00f403d815500e20dc459e403d800e) (q (ReplayFast.packedGroup 6 0x1f60008b4280eb053c265831b1b36155c5f240558052066407c85a100aa01d42cf8e0280eb02e407c801714c2183202ac0f900aa015e2d0892880ab17840f34031802e1832014c02f0115005e01780950116070c00b80f913fe1b2401487291706041200bc02f012a070c045801701c209cc58e8ae4802f00bc04a81c30116005c2d08e3f00620a7c0348275046500c63838709005e02541128151127a01a427180310101005e0aa80b9005e02540e1804713fe1b2401482250af6005c02a8057052e189434c8d6d1a462b9419b85071385015e0aa80b90af600bc04a80b3017a00242b3863714a23414118810480ab005c01780950386055405c8047044a0df478f88631bca076c0d88069016e01d43f082ed1e9d005e0aa80b9005e02540e1804713fe1b2401485a1011a005c1be886303da379403480090166375c46386a28053011c2c185470a8635d200bc155011a00bc04a80b9008e005c00ec0990271005e0178095008e294405982970c4a1a6469188bd1275000e1378a030005005627681dc8007000c3948103033a09bc0118015046a008c0818003033a04e400a826f002e01f402a84eb00ae119414d801d04e2043c014405782061104748808308c2045a00bcb23183e02ba00ac0e500da092a001c1030046000c00a801702fe045a00bc8bd002e0d4c02b8171003a01f62b3868d1441007609c801706a609bc782853d0a4e14a403e8a35003a32041db885f076101f6150809b0661015e137827101ca28d41118c170076076200bc26f0f363cc418d827103b228d200ac00304de040c6768dc706be0c6c00a827103b20434102401583160422001c26f0046040c02b800319da354c18d8ef3183e017404d8015023a01b45824003804607c400281031b5607f41378c1f00ba005c1d780030d6a0e9404d853715be2d945ce8b8f01c62e92001c1fd020636ac541805d002a088400b8c1f026e008c09c81f104de0f8403e808d010e000c4038827108e06ac1c28b028007008c5688003016e2282043c7ff0f520be43e0407d9b562a0c137834302aa10dc06d809c80af09bc0f8833706be05fc160402380460b7c02b402382060124011404581d20252020c5350176226a005c5e11706002c039815f15c229840468567088209a40228e43008101162bc8e7d010d01060af85290489002e530800b0af2110407e8f60807b0e1474d400b90be002a01dc52904da257a005c00b024e068c5c180c3002200bc2208f23165a01f401d8af3076a2f841f1803d1692011405b8122807700540af804100762f8453c407d8af200bc2b380b50ac23cfc5c180c30022068c03e81008247048c42e407d82be2b8403e4101824a1fd205ac5670882389c7918b830af200bc0af80b5099a2f8a05ac1270346030c008815f07c62d24294884f008a040443580b5024a0dd409d403d818600440d18073007a049c5a440cb94963a6a05ac4ef0196005405a413d8a4a32c209dcdab077504be1488094824f0c143c84121989a01a204ecf451496027436240db974236b46d980da823b11ac01c86ee815f11ac01a80ae823307bc40b40c18f1a002446989b70182357a01fc399073e00fc5d8411380f601f40af8c6c82170fdc28c410581e6079c07840f39cca168440d8bb281e32fec09c40e998a601a2073c25f1792212a070c8d901f22e7a067cd6d1129030e01782f6815f02bc23540c18936002205fc02d0b6d02ee0238a76814f0bb40ea40a39c7602fa04fc0471cad02760bd898681372064346409984ca002204bc0470bbd0256047889681230b2c714408f9122386407c88c700d2224c2b6804709c2023c70e852d1526200439488951ad21aac36586910b0613fc1dc8870811f13846e486930d4e1ca470e88950a5a142c10387e100d22a4c10588008117011c07c85de811302cc05e81b88063070c2718275041631345e286890c4a187c01886110d5a18b438a822f0a16143c644809302b60fb412e842318850206105804718a608a40e6861e80af015c011407f9ad235fc76f407184d20c641978c4e80d323ac47e8069120601c4044875300fe3b4c24984cd1a9223da03fc02f11fa2164481807101022044481807f15a502264818ad3120623ac24f802f11fa01c442c808115262042040c04713fe1b242c1856d11fd01fe47e8903152601c2034c90311d623f44768385005e01c4023807f0f7a02342d088e51526204472682a100d20ba456b407f8b4225cc472407181f22b4a037c737100e02ec41a406d8e8a02e43bf4057808e0b4446c405586323af2027c72901f1012e46380f88093008400840458ffe1fb41e987dc807b033c3cc40339c420c32016c4c90c7d00a614c87da804700bc44b4021808e03e41444011805e0462007c4d1064201e40bc8246801b007400b81d28013380c0068e0300122a4c4164009967624740048729001b00344cd4009967624744cd800911e2231c006c0f913290026017887f04ea266459d891d03d22652003c4cb03ad001609c800716de00140858a64800f001c5ba800514ca0af409c4007886e00340478ac31c0e001c1f38011008a03cc002c00d1792001c57d8b6f006200145b98367001e2dd41f48b7708ae0f0c1c786430bb2002459e80e100461dac0998021163d008e5b7800516e6003c5ba8b770786001c1f48a51129d) (ReplayFast.packedGroup 6 0x28603d89e70766139c09c407b8aa2159c2aa807b01da121c72c407b80e6038403d8a150142276a070c9e50aa2159c2aa81391cb2289c05ecbc9090901ee2b3807b13d2274c07086670bf202f407489d101be1a32074c5670f0611b472c40df80e604c40968b34817b159c0048569012e38644e989dd01be04d409889d513a202f44ef40e18836159c21a843307920f0c1f3873e81bf159c346407b879204e203ac073029601ea039c53903d6080403a80df1ed227141d9807281bf3da41d9853f01be038409c40df81be04e2071ca1b081227b2070ca2b079228b206fc3bf078214fc51840db874e2712056c06d015903560368744818715442c48ee4818315a4024c02300921e4205dc569100e21ec40e409988da159c015805e80eb159c036404380861b52039c9d913c613f44f5406d803a021c69f808700da01d4039808b0d921a5400e8d991be1021e0358ccc800f001c043408f812a32240344073803a01ca03ac01d1a3d01ae2bd806b00aa01b600e891480d70024047806b00ea024404c855b00da15e44d7843b1d8219cc22d80bd0d0e1fd203ac075015e271204cc57b11b101ae2bd88d9138215e44d78009012209cc4e2806d09c201ac74a408f8af62364048808f0af21ee44e2806d0ad600244c3809909c2270204cc2731af60e2c4e0408f8af202444e2806d0af615ac0478099001227044e380ab12e102663dc8991013204e2057c4e109d2272a047c0090a4615e43dc8091138a01b42bd856b0ab214c454381390a322ed46398099074e2dfc5d788d9011e270204cc8cf136209cc576408f89f60e1c5f440758ab2156c2e5859319ed01b62bc8e58807f14c429084371c950076064801c8043227401f401d816a023c00e802f0042026417481fb040603e404688db1c46160c364862f0cda01b4429888d0f5a1d0418488810ace01d42668dd506a2216c4018279028a0c04237820712462252036c02f004203e446d85830d921884046813900da02bc05d8754815f023407c802f0042007461a80af018102ee4528bd90f7d01b6354862f0c4203e446d802f0042007413a8c5300da159c2668c171baa0d441ab80bb016e1edc3d187f70fd6030c3fc820b08de13a42e084a90a1d030e347818d1d9d02ee3a6872d0f121cd40a2846f06021e4c1038922813300bc1378003054a00bc3a08a0300d209d4010801d01f2236c3968789028a388c2c18b190da21b240df877f0bda18bc046856706020bfc2668dd5064a1cd41af822b19b9023e13785270a66023470e81bf03f6280c07c88db005e217c078809880eb09bc61a8a0303f6023200ec4db003a1f5c6ca80f9003a02ec017809511a60f7429085310d1e0b4c0468597064a06fc2ac896100e900766ca80f9005e023c04a88d30c0e0b4c061801d0fdd030e0a680da811f365405d80d501b6050c07c802f011e234c41f89bf00d20b4c2b88f5d018618c429686cb048604142c140db89962fc425f40d59b2a02ec01780f901aa02340df800d042a036c1f08d4f119a041404cc08f11a6026403440db82fa0ce40f98a6b07c2163c2ad863881ab132406d80d50a5a046a06dc02f1b2a03e47048e0d020a023c3f788d300120b4c0b240d59b2a02ec07c802f0286030e4de883f137e01a45d38bf481770c3c19980bb023e05440618e1f17ce00b404640c38176047c0c486e881770ccc796830f12ba05640178607004203e422c88cd0b061b2431080950f1a002475888d2816b0bd410740af811e1cac004409d8242025204dc12b12bd02661698b18812300bc04a408b9706011c04585a1125215bc07985828117011c39481a1020a08442c140839be6000600085a480fb000461c405f80be288203ac0950a1201a2032c57301a9018e0e1879e80c30cf42bd829f0121017e3c189f2809f01041c38282809727dc4e8811513e1005e059800e80031c842d0871b002e0004045871e802f1c24390804f00ea012c000870900c2018c01786f9178a047c38140018e421c2400b81bf00021c24030806500c63c3c03a805f0de638746ca87290a5a134c44a84af1a8901d6000870900c2019403187191c3a3654394852d09a61c8c38e84e9095e144202fc1bf0e123c3c0e182e900061c241378a93150a1b6a025c7210dfa0b4c01786f8800300043908709002f03e438d40018e42011c00087090e52064c082864b0e39000638486c900fa00bc317804b0ace181c2638017015e00046cd40178c5e1c8407c80170131012e31785ed00be012c39080f90c5e1aa466887290135012e025872080bf018402f86f9015e1c5c66f86e1000201d203ec6c90d0a1c840308065005e01f404e88c701f2020c38c407d8d9218bc34286a9005e1c8403e80bb016a03e205dc06100c61c640578723186a1c4c5dd85491ac102d6354862f19a2231c04d407d8d9200bc03e81bf0c421ca439080f90dfa391c37c407d8d521a14317872100fa02bc668804f013502be37586f8813b1a14317806100ca027405a870b015d02d6342862f0dfe1c2c04e407d8e42012c187872100c2019438c8cc50e2e305c03e808c815f3314380409d80c201943788cc50de5026e44a870b0e090266023872100c2017c031804b0dce1c2c372835d05c63c3c0f180df158e2cc40b48c1a811735b41d18cd0810f315c4ab4083998a1c5a040c6610c69))) (q (ReplayFast.packedGroup 6 0x3c06b80050331007e00084c9006214ac05480910032003c00080d7006204140b2898f0c0e015a00cc00f00021324048828b0332022c36486a90d2a00c429584e31b2e35b41be81bf18f2168402a831904b624a200bc32100bd003e034819901161b24310809118a602cc09c866d195a000426480310a56015418c8d0f1c05000606b80910332022c36486850c5e188436382b107ce00c40138001002e003c067843f09c613942d08019028a2fe46698c510962135412a832d07ae196431d4019803a1f2a007c1991706007402b400597061f9a000c0910332022c3648005016637640df80d700622e0c000852b0b42003c47182e900e1003e00c800501660664036809101161b2434a8d9706fa138c6ec800f0f890066048819901161b2400280b30d9e035c5c181390d4a188447c82930ade152c4838019185500160cc808b0d921b3c06b8b8302721a9434a800506fa365c47c856f120e30ac2708019874e0332002c06d152e0014018819901ae13342958dfb07ca156c2af8563088e01dc00f81db00f608e403a400f88720244145819901161b2431086c70ade16a41468044800b00c40cc808b0d92035c03684cd0a5606fc778837d07ca08f403a4001800200d4036800501a20172002c0d70332022c3648621012200040598c5300da2e0c082805102720a2c36786550d2a00141be8d9700560f32002ca95099a00d402e82ed08c607c434b400180da000400c84cd02390006028802701ae04e40cc808b0d9e1954364869500020df401c8d971de200145c18105079a024406b8139033200c4007802b91f20e9c483400f83b60a140df808b0d9218bc31086c7001e314c01b81bd09be156406787e7016e05143c2802b18a100de1038cd3028a1f9c1d387fc800b01b454b801e8003066404586c90cda04e401380dd01ae02443108695006200040df8037038e35b462680df11e5000601880e100f2054c0cc82b101161b2431080910272035c6d582ed0402009c00081b7000a06b40538105009a0a4c13b8082809b0bb4002813905622e6459b80a50099029e053822281072e64026c04d06fe0e24041824d171d00060cc8dab05da00c403c807701161b2409c80d70122188434a82b1044a044c08281f1000a01340d68001170a2bfc5c08b3106fe0e2412680a50105000602680d304a6308c6cb860118ea0e243058001041a051c59b40e181c2133403640e18062035c29583e5152e01b206fc4cd0da5036e295823e80e309a418c807103bd035e4a681988063007401840cf8ade06ea061c9f9019d030621f8bf90ae6300205ec59b0b322714269852d059d02ee1a3852900bd02a60af805481430b2409c40998b1603d203ec387091a3a4a00bcc4d18a606fc00b401380262fda00dc013003501ee00980d680eb004c5f1407380260bba02fc0131b71016e0098c3080b3004c1b8405580261642011c02f0045013e29885968087004c161404180263682015c32518c9009e01389330b4226e2013c01d1371004e02a80130056159c2b480c3013d004e09c802b0026009c03985671446284c1288043143e010450e83b9143607f41cc8a0507ce185c0714041804e01040fe83b3140a009c0f88005034e040c2a8855508da02644fd848701ee063c50c4043827200ac1de83c3143a01ec50d40418056009c2b380c10eda11b4779805e8057004c0398585004e150409c80430406159c01581fd0aa615a450b8a21141627dc02380c1051e04cc5008b35069a013c02088691452079c0858398808704e40098a3300e6285c12889fd004e16142a081fd1416080c0f88a21141e030470a805b0c06186462089ef008628a4027834304c601d2009c01300ab080c01340438ace3de2009c0130182009c03985510b12159c2b485550086396404f8359166a063c09984868087004c02385690086015406180408087004c060802700b6011c2b4807d0186010402c80430176282c0e18e1880b3009c060805b0272159c2b4804f14520e641cf84ad00f210245168aa513ee036c02c407d80e6004c060802700b616242c289ef00fa07f4124407d80e6285c0098047004e15a40218a0b045a201c05d828f166a04dc4fb40438272004c2b38569001a0e7c51480c3009d004e29b8a1f008628740098a208087287c021813880f7009c2b38f6c80870ef451040139792004c50d4027804e04e402183c100f615442b385551cb201f424480bd1792289a03ec0e90ace1a3472c8569090627d406f8131013e2872021c0270ace15a402189d3014203a44e880df0262027c4ee4043804e04e4076804313c2159c3ce804b870e0022021c0270aa2159c2aa8e5901d2122402189d0804f279c03d80730ace03840138a1714520e64256836b196a0f9c4f78751113a27f44fb80a91415009e0398a1701c2345c03d80e102720f1451883b3090627f429b8a3304a2009c2b3856900fa0d0c1d782670206041c6da804a80fb01ec0708139078a28c429b8a33145e108c1d9848313fa09440278a2103f6282c03e8183140103865168139077e28c405ec53700f61544665407b80f614dc65e404f8ace15a402740a9845a0a1a050c07313b616242b385850ad20284236878313a202a474b8d31139e09244eb822d09ed02862b3876c80f701ec4f3807b146204e4050807b0aa215541e280bd1451) (q (ReplayFast.packedGroup 6 0x86413e818d012a003c00d40138312000c017800d000a0024009855d061a04a45f3818d002e006e0888030802706240028009000616645fe852d0a6e14cc2c78027000600bc00680190002004c00bc00f1c31004e01081e50e75003e00081c3006d003600280090006047c19986e91c6636ec29c81890b3900160068539054e00140068013129a000c2bd802f03920c8a006c94d000615ec0238da31c3a0cf4017801900360002002c005076604e4023802f001a14dc007872503e2073c012400f82720ba410182ed0e72068c05b80e6801b368c19e802f1c3a001409c894d000615ec0538019000201a40068e03015636640148077056a007a006c4cd098e00f401c40058b1e257400b4003801a14a4002855d0af601ac004833f00320c4c48d8b17040e0004001852904d604e4007852d1dad003e01e8302800b14a40078009062609ac19f80a70032000c00080af027216642968efd0d420014051803f09fd003e00780190002029c057802f03962a4c0238529004e00740df8023185614dc29c80db00ce2e0c015840d06820df402a8e291b92023426980691c321a4c34d8275028a18b42f880c1008605841a589288057008c01781cb008e2a4c0008019003a06fc61585370a72036c5c1802b040636ac0f881ce8047072c54980010032029c01c837d004614dc6134039804e37240348e411d361a4c0a283d31896301c74140239706008c015c3b30141008e1f18047152632ec10180ca803b01a44bd8e18803701a42c3802b1c31005e0028000802b029c00084e9005e13c470c85870d3a0194030862912521ae403d40118ab6118c03540098012006400a80110502005c26d868e802f2a1c29085310a3202fc00b8595096e016a00bc04f00d6131c3b84011802a002400c85310a42004447780728023005400480190a6214840088e4b0a3a33345e3855b0f8a01aa008c0150012006427585310a4200bc06c80170a8207dc2f08ccd00d62c5c19186af01a2004439c80ee802f00540048019010a00bc5e3801b06460054004801901b236b4043401580120064006c26b018a10dc666855b0ab201ac00b87c4801300bc04a8009006e005400680a700463c8403480010162022c025801c80470004743802f00923a8a00ac06b002a00e405c8023000201a4015c1c3189a189430f86ad0c5a00aa01cc0b5001900ae13a807e802b0024006802f005600e4000801500923c8409c8b1101521af200ac03900a609d401780510029014e1c3813880a300e47908139162209840284015807201bc27b8808801b00c4034827b0012029c2c38001002a020c0258005001a24a2025c001038615d413a84e90096188c3208683146e031c0598730809700540e1820b04ea183c31886ab0e2a08bc76f8d4515b6024c1948c46802b12f45c940098272000400180050012005201fc3a700f100560518001014e000c2948055006201a413c801514a60cec1c38e9b099a380a00ac529000601e400080ab087e009c7a38e028013028c03c8069006200bc0018e190002029c2748279011a00bc00180090f4e3ab419d861f0c620df404b829300e2022419380fb004d002600080a7005e09ac0018097087213a413c807d0b1e01c40048327167e13c4349857d0c560aea005cbb5002a2a1a002c139005e15e470c803f0386161c0058e03070e178400c84dd1a9a165c192833f014e14b40348dc91a2a1a4c1e7862d00860014628403f97c215e401f804b00d1010e0178e1900d209d407d8edf1c82161c01dc0430075012e0178e1904ea025c6c1403f999a0062006c46d03860894145803f027202b41cc8e59074e2d9c5d4800d076100fe2b9846d09c2070c13a803f0d26348a01fc06b044a18b435385a900fe024405f80188077055474d8a61011a02ec0358e03004e10f4666801907a602f41928001005e025c29480551c3201a413a8e9b014a1a240df826b01320904033820707e6020404740218e760f4c74d400380760c6413683430a52067c05c868d004205540218055015a0e64001805902ee05b46d58c5a800709b45c88317000604e41a1822515062b8c0fc81e114f62df402981ae80430c5c0cf80b9000600ec3468139063209b429480d501ca015401f8b0907321034010836b080e2a0c0fc8226807f04e402580008077026c530831904da14a4570803b181600fc63b409b99b62984136852902fa026c61a819b042e030a04dccdb0306298418c826d0a521a3c570809a81870c64719809a800300044e040bd800202f205dc001017502be00080ae817300043c8408980020222037c00100dd02de0008126815300040d940a780022712052c00102c5024600087b8811b00041a3408b80021b8a041c0010e1901ee00088ce80f300044d740778002222203ac00111d101c6000893e80db0004460405d800221f202bc001122d014600087a8809b00044344045800222da01cc001106900de0008844806b000440e403180022362015c001102500a60008838803f00043f4401d80021eea00cc9c700030074000865e802f148c1fb8d06801f0d042f54005828603fc0134001805201b40008005011a29840184005837e0014018806d027a06fc05c808b0d921a54279854b0c4200bc0974005805e079c04586c90d2a1884061400180da00c40e88001006214ac00b801f0032) (ReplayFast.packedGroup 4 0x5802f014e001400480030002011c1a18e190b0e070c688809c8007001400583430076000a002c00b0686000c0aa804110ea01ac00280bb067e001c00080270b3600642698e030b5a3a6a002c00310ea0c5402080a700160d0c0178151000a1484000805f09c2003c0068e02801f004402e400d804e10f41a18a090d26386477b80308017000c017800b009a0034020831510ea015c701800f006a05440028521008a000402f81c30716009c74e809f0231003e0058003001a21d4701806b0082015c0aa80bb067e001c0138019087a02f2006c00b000600ec0048047001601d4017804d014e00d400084e10539002e0648002800b2d84001c005005e000c04a4005801a01c2001c00d005e025c00180050012002c0168001014e1384008800d001e04e2008c82500c601b2007c3850b0e0464018400b800a002419f8027000600bc00680050012002c347859b01d616746a6806b003214b429b85330002003c1be840f002e0082007c003001a001400480150271002e0058011059a000c017800d000a00640008e19001e360c13980308023001400485210a62141c14a85590b1e14640ff8011178e0312005c189000a0024001802f002614c4283800b052a00cc2ad806b0b1e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21972 : (runProg 6 (evenMask 217) (s21972,get4 s21972 0) p21972).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3078 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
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
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h48 h64 h69 h79 h84 h108 h112 h116 h120 h127
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u84 Z2699 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2705 84) 116) 120)
  have u124 := (R u120 (R u116 (R u84 Z2710 84) 116) 120)
  have u100 := (R u120 (R u116 (R u84 Z2711 84) 116) 120)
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
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s21972 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5201 u48 48) u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z6334 u108 108),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,Z1957,Z3500⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R Z5376 u114 114),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u121 Z1271 121),(R Z6874 u108 108),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2232,Z3732⟩,⟨⟨(R Z543 u67 67),(R (R Z5568 u48 48) u112 112),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R (R Z1472 u30 30) u61 61),Z7112,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R Z2635 u52 52),Z4391⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R (R (R Z5732 u48 48) u112 112) u114 114),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨Z1720,Z7633,Z1720,Z1720⟩,(R u64 Z3090 64),(R Z4866 u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5251 u48 48) u100 100) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1074 u69 69),(R Z6554 u108 108),(R Z1074 u69 69),(R Z1074 u69 69)⟩,(R u7 Z1992 7),Z3564⟩,⟨⟨(R u7 Z344 7),(R Z5413 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1322,Z6902,Z1322,Z1322⟩,(R Z2264 u48 48),Z3786⟩,⟨⟨Z561,(R Z5612 u115 115),Z561,Z561⟩,⟨(R u126 Z1546 126),(R Z7223 u108 108),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u126 (R u120 Z2800 120) 126),(R (R (R Z4667 u48 48) u112 112) u124 124)⟩,⟨⟨Z796,(R Z5779 u115 115),Z796,Z796⟩,⟨(R Z1763 u114 114),(R Z7755 u108 108),(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R u64 (R u62 Z3277 62) 64),(R (R Z4930 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5293 u48 48) u112 112) u115 115),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1124,Z6733,Z1124,Z1124⟩,(R u121 Z2112 121),Z3620⟩,⟨⟨Z462,(R Z5462 u124 124),Z462,Z462⟩,⟨Z1388,(R Z6955 u108 108),Z1388,Z1388⟩,(R Z2345 u125 125),Z3840⟩,⟨⟨(R Z598 u108 108),(R (R Z5638 u114 114) u115 115),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z7430 u108 108),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R (R u120 Z2928 120) u128 128),(R (R Z4792 u48 48) u112 112)⟩,⟨⟨Z873,(R (R (R (R Z5841 u48 48) u112 112) u114 114) u124 124),Z873,Z873⟩,Z1827,Z3380,(R Z4977 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5342,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1203 u20 20),Z6795,(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2171,Z3677⟩,⟨⟨Z487,(R Z5504 u124 124),Z487,Z487⟩,⟨Z1413,Z7003,Z1413,Z1413⟩,(R u57 Z2509 57),(R Z4099 u114 114)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5675 u100 100) u115 115),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1658 u128 128),Z7522,(R Z1658 u128 128),(R Z1658 u128 128)⟩,(R u121 Z2962 121),(R (R Z4831 u48 48) u112 112)⟩,⟨⟨(R u84 Z998 84),Z5998,(R u84 Z998 84),(R u84 Z998 84)⟩,(R (R Z1920 u69 69) u103 103),Z3428,(R Z5015 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z5213,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1027,Z6382,Z1027,Z1027⟩,Z1963,Z3506⟩,⟨⟨(R u7 Z312 7),(R Z5388 u124 124),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u121 Z1279 121),Z6887,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2239 u108 108),Z3738⟩,⟨⟨Z549,(R (R Z5579 u115 115) u124 124),Z549,Z549⟩,⟨(R Z1497 u125 125),(R Z7148 u108 108),(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R (R Z2740 u54 54) u61 61),(R (R Z4443 u48 48) u112 112)⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R (R Z5741 u114 114) u124 124),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1728,Z7660,Z1728,Z1728⟩,(R u126 Z3206 126),(R Z4877 u114 114)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5268,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1079,(R Z6614 u108 108),Z1079,Z1079⟩,(R u7 Z1997 7),Z3570⟩,⟨⟨(R u65 Z415 65),(R Z5431 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1337,(R Z6913 u108 108),Z1337,Z1337⟩,Z2313,Z3803⟩,⟨⟨Z565,(R (R Z5618 u48 48) u112 112),Z565,Z565⟩,⟨Z1564,(R Z7253 u108 108),Z1564,Z1564⟩,(R u126 (R u120 Z2813 120) 126),Z4742⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5796 u48 48) u112 112) u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1787,(R Z7799 u108 108),Z1787,Z1787⟩,Z3325,(R Z4935 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5308 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1128,Z6749,Z1128,Z1128⟩,(R u121 Z2121 121),Z3639⟩,⟨⟨Z472,(R Z5471 u124 124),Z472,Z472⟩,⟨Z1392,Z6974,Z1392,Z1392⟩,(R u126 Z2382 126),Z3859⟩,⟨⟨(R Z621 u15 15),(R (R Z5645 u115 115) u124 124),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1614,Z7447,Z1614,Z1614⟩,(R u57 Z2945 57),(R Z4801 u100 100)⟩,⟨⟨(R u84 Z892 84),(R (R (R Z5855 u114 114) u115 115) u124 124),(R u84 Z892 84),(R u84 Z892 84)⟩,Z1836,Z3386,(R Z4985 u114 114)⟩⟩,⟨⟨⟨Z267,(R Z5350 u124 124),Z267,Z267⟩,⟨(R u84 Z1219 84),Z6823,(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2187,Z3696⟩,⟨⟨Z491,(R Z5519 u124 124),Z491,Z491⟩,⟨(R u84 Z1425 84),Z7026,(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R u57 Z2518 57),Z4203⟩,⟨⟨Z683,(R (R Z5685 u100 100) u124 124),Z683,Z683⟩,⟨(R u1 Z1672 1),Z7568,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u126 (R u121 Z2998 121) 126),(R Z4836 u124 124)⟩,⟨⟨(R u84 Z1002 84),Z6018,(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z1925,Z3445,(R Z5027 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5228 u48 48) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1049,(R Z6478 u108 108),Z1049,Z1049⟩,Z1974,Z3531⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5397 u48 48) u112 112) u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1310 u30 30) u58 58),Z6891,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,Z2246,Z3763⟩,⟨⟨Z553,(R (R Z5596 u100 100) u124 124),Z553,Z553⟩,⟨(R u126 Z1533 126),(R Z7198 u108 108),(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R Z2745 u61 61),(R (R Z4491 u100 100) u114 114)⟩,⟨⟨Z758,(R Z5759 u124 124),Z758,Z758⟩,⟨Z1737,(R Z7708 u108 108),Z1737,Z1737⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R (R Z4887 u48 48) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5272 u115 115),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z6674 u108 108),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,(R Z2053 u56 56),Z3593⟩,⟨⟨(R u65 Z428 65),(R Z5437 u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1341,(R Z6928 u108 108),Z1341,Z1341⟩,(R (R Z2320 u46 46) u61 61),Z3809⟩,⟨⟨Z575,(R Z5623 u124 124),Z575,Z575⟩,⟨(R u79 Z1582 79),Z7333,(R u79 Z1582 79),(R u79 Z1582 79)⟩,(R u127 (R u120 Z2853 120) 127),Z4771⟩,⟨⟨(R u65 Z843 65),(R (R Z5805 u114 114) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,(R (R (R Z1815 u67 67) u100 100) u115 115),Z3352,Z4953⟩⟩,⟨⟨⟨Z141,(R (R Z5320 u48 48) u112 112),Z141,Z141⟩,⟨(R u7 Z1139 7),(R Z6760 u108 108),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2136,Z3645⟩,⟨⟨Z479,(R Z5486 u124 124),Z479,Z479⟩,⟨Z1397,(R Z6978 u108 108),Z1397,Z1397⟩,(R u126 Z2394 126),Z3864⟩,⟨⟨(R u79 Z641 79),(R (R Z5661 u100 100) u124 124),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1633,Z7469,Z1633,Z1633⟩,(R u121 Z2949 121),Z4813⟩,⟨⟨Z907,Z5958,Z907,Z907⟩,Z1873,Z3413,(R Z4994 u100 100)⟩⟩,⟨⟨⟨Z271,(R (R (R Z5356 u48 48) u100 100) u112 112),Z271,Z271⟩,⟨Z1235,Z6843,Z1235,Z1235⟩,Z2194,Z3712⟩,⟨⟨(R Z514 u15 15),(R (R Z5544 u48 48) u112 112),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1432,Z7058,Z1432,Z1432⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z4275⟩,⟨⟨Z691,(R (R (R (R Z5691 u48 48) u100 100) u112 112) u124 124),Z691,Z691⟩,⟨(R u65 Z1695 65),Z7590,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u57 Z3022 57),(R (R Z4843 u100 100) u114 114)⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),Z6102,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,(R (R Z1945 u46 46) u54 54),Z3456,(R (R (R Z5037 u48 48) u112 112) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5240 u48 48) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1067,Z6534,Z1067,Z1067⟩,(R u7 Z1984 7),Z3547⟩,⟨⟨(R u7 Z340 7),(R Z5404 u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1315,Z6895,Z1315,Z1315⟩,Z2256,Z3780⟩,⟨⟨Z557,Z5608,Z557,Z557⟩,⟨(R u126 Z1541 126),Z7205,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R Z2766 u125 125),(R Z4627 u114 114)⟩,⟨⟨(R (R Z783 u15 15) u48 48),(R (R Z5770 u48 48) u112 112),(R (R Z783 u15 15) u48 48),(R (R Z783 u15 15) u48 48)⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z7744 u108 108),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z4899 u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5283 u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1110,Z6719,Z1110,Z1110⟩,Z2083,Z3606⟩,⟨⟨Z453,(R (R (R Z5447 u48 48) u100 100) u112 112),Z453,Z453⟩,⟨Z1358,(R Z6942 u108 108),Z1358,Z1358⟩,Z2336,Z3833⟩,⟨⟨Z593,(R (R (R Z5632 u48 48) u112 112) u114 114),Z593,Z593⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z7373 u108 108),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u120 (R u116 Z2911 116) 120),Z4784⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5821 u48 48) u112 112) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,Z1820,Z3372,Z4962⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5333 u48 48) u112 112),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1146 7),Z6786,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R Z2157 u46 46) u58 58),Z3663⟩,⟨⟨Z483,(R (R (R Z5492 u48 48) u112 112) u124 124),Z483,Z483⟩,⟨Z1404,Z6994,Z1404,Z1404⟩,(R u127 Z2439 127),Z3881⟩,⟨⟨Z654,(R (R Z5666 u100 100) u114 114),Z654,Z654⟩,⟨(R Z1654 u128 128),Z7492,(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u121 Z2955 121),(R Z4826 u100 100)⟩,⟨⟨(R Z940 u20 20),Z5978,(R Z940 u20 20),(R Z940 u20 20)⟩,Z1902,Z3422,(R (R Z5005 u48 48) u112 112)⟩⟩,⟨⟨⟨Z293,(R (R Z5366 u48 48) u112 112),Z293,Z293⟩,⟨(R u57 Z1248 57),Z6858,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2210,Z3718⟩,⟨⟨(R Z519 u15 15),Z5555,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1447,Z7084,Z1447,Z1447⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z4291 u114 114)⟩,⟨⟨Z703,(R (R Z5703 u100 100) u124 124),Z703,Z703⟩,⟨(R u65 Z1703 65),Z7594,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u127 (R u121 Z3056 121) 127),(R Z4857 u124 124)⟩,⟨⟨(R u84 Z1010 84),Z6178,(R u84 Z1010 84),(R u84 Z1010 84)⟩,Z1952,Z3472,(R Z5043 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5202 u114 114),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z6350,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,Z1959,Z3501⟩,⟨⟨(R Z298 u69 69),(R Z5380 u124 124),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u121 Z1274 121),Z6884,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2233,Z3733⟩,⟨⟨Z546,(R (R (R Z5570 u48 48) u112 112) u124 124),Z546,Z546⟩,⟨Z1487,Z7129,Z1487,Z1487⟩,(R Z2637 u52 52),(R Z4399 u114 114)⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R (R (R Z5733 u48 48) u112 112) u115 115),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨Z1723,(R Z7639 u108 108),Z1723,Z1723⟩,(R (R Z3095 u52 52) u58 58),(R (R Z4869 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5256 u100 100) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1075 u69 69) u87 87),Z6566,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,(R u7 Z1993 7),Z3566⟩,⟨⟨(R u1 Z389 1),(R (R Z5424 u48 48) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1326,Z6903,Z1326,Z1326⟩,Z2266,Z3787⟩,⟨⟨Z562,Z5613,Z562,Z562⟩,⟨Z1547,Z7227,Z1547,Z1547⟩,(R u126 Z2806 126),(R Z4679 u114 114)⟩,⟨⟨(R (R Z810 u72 72) u112 112),(R (R Z5781 u115 115) u124 124),(R (R Z810 u72 72) u112 112),(R (R Z810 u72 72) u112 112)⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z7759 u108 108),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,Z3317,(R Z4931 u114 114)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5294 u48 48) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1125,Z6738,Z1125,Z1125⟩,(R u121 Z2115 121),Z3632⟩,⟨⟨Z464,Z5464,Z464,Z464⟩,⟨Z1389,Z6961,Z1389,Z1389⟩,(R Z2346 u125 125),Z3841⟩,⟨⟨Z599,(R Z5639 u114 114),Z599,Z599⟩,⟨Z1606,(R Z7440 u108 108),Z1606,Z1606⟩,(R u57 Z2939 57),(R Z4793 u114 114)⟩,⟨⟨Z882,(R (R (R Z5843 u48 48) u112 112) u115 115),Z882,Z882⟩,Z1829,Z3382,Z4980⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5343,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1204 u20 20) u56 56),(R Z6802 u108 108),(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,(R Z2183 u108 108),Z3689⟩,⟨⟨Z488,Z5512,Z488,Z488⟩,⟨Z1421,(R Z7012 u108 108),Z1421,Z1421⟩,(R u57 Z2512 57),(R Z4113 u124 124)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5678 u100 100) u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1659,Z7525,Z1659,Z1659⟩,(R u121 Z2963 121),(R Z4832 u114 114)⟩,⟨⟨(R u84 Z999 84),Z6002,(R u84 Z999 84),(R u84 Z999 84)⟩,(R (R Z1921 u69 69) u103 103),Z3430,(R Z5019 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5215 u48 48) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1032,(R Z6386 u108 108),Z1032,Z1032⟩,Z1965,Z3519⟩,⟨⟨(R u7 Z316 7),(R (R Z5390 u48 48) u112 112),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1288,Z6888,Z1288,Z1288⟩,Z2241,Z3739⟩,⟨⟨Z550,(R Z5588 u100 100),Z550,Z550⟩,⟨(R Z1498 u125 125),(R Z7154 u108 108),(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R (R Z2741 u54 54) u61 61),(R Z4447 u114 114)⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R Z5748 u124 124),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1729,(R Z7663 u108 108),Z1729,Z1729⟩,(R u126 Z3207 126),(R Z4881 u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5269,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1082,Z6634,Z1082,Z1082⟩,Z2030,Z3572⟩,⟨⟨(R u65 Z418 65),Z5433,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1338,Z6917,Z1338,Z1338⟩,(R (R Z2316 u46 46) u61 61),Z3805⟩,⟨⟨Z566,(R Z5619 u114 114),Z566,Z566⟩,⟨(R Z1574 u15 15),(R Z7268 u108 108),(R Z1574 u15 15),(R Z1574 u15 15)⟩,(R u126 Z2818 126),(R (R Z4744 u48 48) u112 112)⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5797 u48 48) u112 112) u115 115),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1788,(R Z7808 u108 108),Z1788,Z1788⟩,Z3326,(R (R Z4945 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5314,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1132 7),Z6753,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u121 Z2123 121),Z3641⟩,⟨⟨Z476,(R (R Z5474 u48 48) u112 112),Z476,Z476⟩,⟨Z1393,Z6975,Z1393,Z1393⟩,(R u126 Z2384 126),Z3860⟩,⟨⟨(R u79 Z628 79),(R Z5648 u124 124),(R u79 Z628 79),(R u79 Z628 79)⟩,⟨(R u64 Z1616 64),(R Z7449 u108 108),(R u64 Z1616 64),(R u64 Z1616 64)⟩,(R u57 Z2946 57),(R (R Z4806 u48 48) u112 112)⟩,⟨⟨(R u84 Z901 84),(R (R Z5858 u114 114) u124 124),(R u84 Z901 84),(R u84 Z901 84)⟩,(R Z1839 u52 52),Z3388,Z4987⟩⟩,⟨⟨⟨Z268,(R Z5352 u100 100),Z268,Z268⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z6835 u108 108),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,(R Z2188 u108 108),Z3707⟩,⟨⟨Z492,(R (R (R Z5525 u48 48) u100 100) u112 112),Z492,Z492⟩,⟨Z1426,Z7038,Z1426,Z1426⟩,(R u121 Z2550 121),(R Z4207 u100 100)⟩,⟨⟨Z684,(R (R (R (R Z5687 u48 48) u100 100) u112 112) u114 114),Z684,Z684⟩,⟨(R u65 Z1689 65),Z7578,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z3018,(R Z4839 u100 100)⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),Z6026,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,Z1928,Z3451,(R Z5030 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5233 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1054,Z6494,Z1054,Z1054⟩,Z1975,Z3534⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5398 u48 48) u112 112) u115 115),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1311 u30 30) u58 58),Z6892,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,Z2250,Z3775⟩,⟨⟨Z554,(R (R Z5601 u48 48) u112 112),Z554,Z554⟩,⟨(R u126 Z1535 126),Z7202,(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2749,(R Z4531 u114 114)⟩,⟨⟨Z770,(R Z5766 u124 124),Z770,Z770⟩,⟨Z1738,Z7741,Z1738,Z1738⟩,(R u127 Z3254 127),(R Z4890 u114 114)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5273,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z6698 u108 108),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R (R Z2054 u48 48) u56 56),Z3594⟩,⟨⟨Z440,(R Z5438 u115 115),Z440,Z440⟩,⟨Z1346,Z6934,Z1346,Z1346⟩,Z2323,Z3823⟩,⟨⟨Z577,(R (R Z5625 u48 48) u112 112),Z577,Z577⟩,⟨(R u127 Z1583 127),Z7337,(R u127 Z1583 127),(R u127 Z1583 127)⟩,(R u120 (R u116 Z2905 116) 120),(R (R Z4777 u48 48) u112 112)⟩,⟨⟨(R u65 Z845 65),(R (R Z5809 u115 115) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,(R (R (R (R Z1816 u67 67) u100 100) u103 103) u115 115),Z3353,Z4957⟩⟩,⟨⟨⟨Z156,(R Z5321 u114 114),Z156,Z156⟩,⟨(R u7 Z1141 7),Z6769,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2138,Z3647⟩,⟨⟨Z480,(R (R (R Z5488 u48 48) u112 112) u114 114),Z480,Z480⟩,⟨Z1398,Z6986,Z1398,Z1398⟩,Z2401,Z3866⟩,⟨⟨(R Z650 u69 69),(R Z5663 u100 100),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1635,(R Z7470 u108 108),Z1635,Z1635⟩,(R u121 Z2951 121),(R (R Z4819 u48 48) u112 112)⟩,⟨⟨(R Z915 u114 114),Z5962,(R Z915 u114 114),(R Z915 u114 114)⟩,Z1879,Z3415,(R (R (R Z4995 u48 48) u100 100) u112 112)⟩⟩,⟨⟨⟨Z290,(R (R Z5357 u100 100) u114 114),Z290,Z290⟩,⟨(R u57 Z1239 57),(R Z6844 u108 108),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2196,Z3713⟩,⟨⟨(R Z515 u15 15),Z5547,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u84 Z1434 84),Z7072,(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z4283⟩,⟨⟨Z692,(R (R (R Z5696 u100 100) u114 114) u124 124),Z692,Z692⟩,⟨(R u65 Z1698 65),Z7591,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 Z3032 57),(R Z4845 u100 100)⟩,⟨⟨(R u84 Z1007 84),Z6130,(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R (R Z1949 u46 46) u54 54),Z3469,(R (R Z5038 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5243,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1070 u69 69) u87 87),Z6538,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,(R u7 Z1986 7),Z3548⟩,⟨⟨(R u7 Z341 7),(R (R Z5406 u114 114) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1317,(R Z6897 u108 108),Z1317,Z1317⟩,Z2257,Z3782⟩,⟨⟨Z558,Z5609,Z558,Z558⟩,⟨(R u126 Z1542 126),Z7206,(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R Z2767 u125 125),(R (R (R Z4651 u48 48) u112 112) u114 114)⟩,⟨⟨(R u79 Z785 79),(R (R (R Z5772 u48 48) u112 112) u124 124),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1760 u100 100),Z7749,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128),Z4922⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5285 u48 48) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1114,Z6720,Z1114,Z1114⟩,(R u57 Z2086 57),Z3608⟩,⟨⟨Z456,(R (R Z5448 u100 100) u114 114),Z456,Z456⟩,⟨Z1364,Z6947,Z1364,Z1364⟩,Z2339,Z3835⟩,⟨⟨(R Z594 u108 108),(R (R (R Z5633 u48 48) u112 112) u115 115),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u79 Z1591 79),(R Z7407 u108 108),(R u79 Z1591 79),(R u79 Z1591 79)⟩,(R u120 Z2914 120),Z4786⟩,⟨⟨(R u65 Z856 65),(R (R Z5826 u114 114) u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,Z1822,Z3373,(R Z4964 u124 124)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z5334 u114 114),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u7 Z1148 7),Z6788,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R Z2159 u46 46) u58 58),Z3671⟩,⟨⟨Z484,(R (R Z5494 u114 114) u115 115),Z484,Z484⟩,⟨Z1406,Z6995,Z1406,Z1406⟩,(R u127 (R u79 Z2443 79) 127),Z3983⟩,⟨⟨Z657,(R (R Z5670 u100 100) u124 124),Z657,Z657⟩,⟨(R Z1655 u128 128),Z7502,(R Z1655 u128 128),(R Z1655 u128 128)⟩,(R u121 Z2956 121),Z4827⟩,⟨⟨(R u84 Z945 84),Z5986,(R u84 Z945 84),(R u84 Z945 84)⟩,Z1903,Z3424,Z5008⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5369,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u121 Z1265 121),(R Z6859 u108 108),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2212,Z3722⟩,⟨⟨(R u79 Z525 79),(R Z5557 u124 124),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1461,Z7097,Z1461,Z1461⟩,Z2626,Z4299⟩,⟨⟨Z704,(R (R Z5710 u48 48) u112 112),Z704,Z704⟩,⟨(R u65 Z1704 65),Z7596,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u127 (R u121 Z3057 121) 127),Z4859⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),Z6194,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,Z1953,Z3475,(R (R Z5045 u114 114) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5204,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1017 84),Z6362,(R u84 Z1017 84),(R u84 Z1017 84)⟩,Z1960,Z3503⟩,⟨⟨(R u7 Z302 7),(R (R Z5383 u48 48) u112 112),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u121 Z1276 121),Z6885,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2236 u108 108),Z3735⟩,⟨⟨Z547,(R (R Z5575 u114 114) u124 124),Z547,Z547⟩,⟨(R Z1495 u125 125),(R Z7133 u108 108),(R Z1495 u125 125),(R Z1495 u125 125)⟩,Z2719,Z4407⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R (R Z5734 u48 48) u112 112),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1724,Z7644,Z1724,Z1724⟩,(R u126 Z3204 126),Z4872⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5261 u48 48) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1076,(R Z6586 u108 108),Z1076,Z1076⟩,(R u7 Z1995 7),Z3568⟩,⟨⟨(R u1 Z392 1),(R Z5425 u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1331,Z6905,Z1331,Z1331⟩,Z2295,Z3789⟩,⟨⟨Z563,(R Z5615 u124 124),Z563,Z563⟩,⟨Z1553,(R Z7244 u108 108),Z1553,Z1553⟩,(R u126 Z2807 126),Z4736⟩,⟨⟨Z811,(R Z5784 u124 124),Z811,Z811⟩,⟨Z1765,(R Z7765 u108 108),Z1765,Z1765⟩,Z3319,(R Z4932 u115 115)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5296 u48 48) u112 112) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1126,Z6740,Z1126,Z1126⟩,(R u121 Z2117 121),Z3633⟩,⟨⟨Z469,(R (R Z5466 u48 48) u112 112),Z469,Z469⟩,⟨Z1390,Z6965,Z1390,Z1390⟩,(R Z2347 u125 125),Z3854⟩,⟨⟨Z609,(R (R Z5641 u114 114) u124 124),Z609,Z609⟩,⟨Z1611,Z7445,Z1611,Z1611⟩,(R u57 Z2940 57),(R Z4797 u124 124)⟩,⟨⟨(R Z885 u20 20),(R (R (R (R Z5845 u48 48) u112 112) u115 115) u124 124),(R Z885 u20 20),(R Z885 u20 20)⟩,Z1831,Z3384,Z4982⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5345 u48 48) u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1205 u20 20) u56 56),Z6808,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,(R Z2185 u108 108),Z3691⟩,⟨⟨Z489,(R (R Z5514 u48 48) u112 112),Z489,Z489⟩,⟨(R u84 Z1422 84),Z7016,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u57 Z2515 57),Z4191⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z5680 u48 48) u100 100) u112 112),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u1 Z1663 1),(R Z7527 u108 108),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R u121 Z2964 121) u125 125),(R Z4833 u115 115)⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),Z6010,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,(R (R Z1923 u69 69) u103 103),Z3441,(R (R Z5022 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5220 u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1044,Z6410,Z1044,Z1044⟩,Z1968,Z3527⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R Z5391 u114 114),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1296,Z6889,Z1296,Z1296⟩,Z2244,Z3752⟩,⟨⟨Z551,(R Z5589 u100 100),Z551,Z551⟩,⟨(R Z1499 u125 125),(R Z7163 u108 108),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R (R Z2743 u54 54) u61 61),(R Z4461 u124 124)⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R (R Z5754 u48 48) u112 112),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1733,(R Z7674 u108 108),Z1733,Z1733⟩,(R u126 Z3208 126),(R (R (R Z4883 u48 48) u112 112) u114 114)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5270 u48 48) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1088,(R Z6638 u108 108),Z1088,Z1088⟩,Z2043,Z3589⟩,⟨⟨(R u65 Z421 65),Z5434,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1339,Z6922,Z1339,Z1339⟩,(R (R Z2318 u46 46) u61 61),Z3806⟩,⟨⟨Z573,(R Z5620 u115 115),Z573,Z573⟩,⟨(R (R Z1578 u15 15) u63 63),Z7297,(R (R Z1578 u15 15) u63 63),(R (R Z1578 u15 15) u63 63)⟩,Z2825,(R Z4745 u114 114)⟩,⟨⟨(R u1 Z825 1),(R (R Z5798 u48 48) u112 112),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),(R Z7823 u108 108),(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,Z3341,(R Z4946 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5317,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1135 7),Z6754,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u121 Z2126 121),Z3642⟩,⟨⟨Z477,(R Z5475 u114 114),Z477,Z477⟩,⟨Z1394,Z6976,Z1394,Z1394⟩,(R u126 Z2391 126),Z3861⟩,⟨⟨(R u79 Z629 79),(R Z5655 u100 100),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨Z1623,Z7462,Z1623,Z1623⟩,(R u57 Z2947 57),(R Z4807 u114 114)⟩,⟨⟨(R u84 Z902 84),(R (R Z5864 u115 115) u124 124),(R u84 Z902 84),(R u84 Z902 84)⟩,(R Z1842 u52 52),Z3390,(R Z4989 u124 124)⟩⟩,⟨⟨⟨Z269,(R Z5353 u100 100),Z269,Z269⟩,⟨(R u120 Z1223 120),Z6840,(R u120 Z1223 120),(R u120 Z1223 120)⟩,Z2189,Z3708⟩,⟨⟨Z493,(R (R Z5535 u48 48) u112 112),Z493,Z493⟩,⟨(R u84 Z1428 84),Z7043,(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R u121 Z2551 121),Z4211⟩,⟨⟨Z687,(R (R (R (R Z5688 u48 48) u100 100) u112 112) u115 115),Z687,Z687⟩,⟨(R u65 Z1692 65),Z7588,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u57 Z3020 57),(R Z4840 u100 100)⟩,⟨⟨(R u84 Z1004 84),Z6062,(R u84 Z1004 84),(R u84 Z1004 84)⟩,Z1931,Z3452,(R Z5034 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5237,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1056,Z6514,Z1056,Z1056⟩,Z1976,Z3545⟩,⟨⟨(R u7 Z338 7),(R (R Z5399 u48 48) u112 112),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6893,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,Z2251,Z3776⟩,⟨⟨Z555,Z5604,Z555,Z555⟩,⟨(R u126 Z1536 126),Z7203,(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2758,Z4539⟩,⟨⟨(R Z779 u15 15),(R (R (R Z5768 u48 48) u112 112) u114 114),(R Z779 u15 15),(R Z779 u15 15)⟩,⟨Z1743,Z7742,Z1743,Z1743⟩,(R u127 Z3256 127),(R (R Z4892 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5275 u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1102 u30 30) u54 54),Z6713,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,(R (R Z2055 u48 48) u56 56),Z3595⟩,⟨⟨Z450,Z5439,Z450,Z450⟩,⟨Z1347,Z6936,Z1347,Z1347⟩,Z2330,Z3825⟩,⟨⟨Z578,Z5628,Z578,Z578⟩,⟨(R u79 Z1585 79),Z7355,(R u79 Z1585 79),(R u79 Z1585 79)⟩,(R u120 Z2908 120),(R Z4778 u114 114)⟩,⟨⟨(R u65 Z847 65),(R Z5812 u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,(R (R (R Z1817 u67 67) u103 103) u115 115),Z3355,(R (R Z4959 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5325 u124 124),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1143 7),Z6783,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2145,Z3656⟩,⟨⟨Z481,(R (R (R Z5489 u48 48) u112 112) u115 115),Z481,Z481⟩,⟨Z1400,(R Z6988 u108 108),Z1400,Z1400⟩,Z2412,Z3868⟩,⟨⟨Z652,(R Z5664 u100 100),Z652,Z652⟩,⟨Z1640,(R Z7479 u108 108),Z1640,Z1640⟩,(R u121 Z2952 121),(R Z4820 u114 114)⟩,⟨⟨Z917,Z5970,Z917,Z917⟩,Z1893,Z3418,(R (R Z4996 u100 100) u114 114)⟩⟩,⟨⟨⟨Z291,(R (R Z5358 u100 100) u115 115),Z291,Z291⟩,⟨(R u57 Z1242 57),Z6847,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2198,Z3715⟩,⟨⟨Z517,(R Z5549 u124 124),Z517,Z517⟩,⟨(R u84 Z1437 84),(R Z7078 u108 108),(R u84 Z1437 84),(R u84 Z1437 84)⟩,(R (R Z2584 u52 52) u58 58),(R (R Z4285 u48 48) u112 112)⟩,⟨⟨Z693,(R (R Z5698 u100 100) u115 115),Z693,Z693⟩,⟨(R u65 Z1700 65),Z7592,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u57 Z3033 57),(R (R Z4847 u100 100) u124 124)⟩,⟨⟨(R u84 Z1008 84),Z6142,(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R (R Z1950 u46 46) u54 54),Z3470,(R (R (R Z5040 u48 48) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5245 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1072 u69 69) u87 87),Z6542,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,(R u7 Z1987 7),Z3550⟩,⟨⟨(R u7 Z342 7),(R Z5408 u115 115),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1319,Z6898,Z1319,Z1319⟩,Z2258,Z3783⟩,⟨⟨Z559,(R (R Z5610 u48 48) u112 112),Z559,Z559⟩,⟨(R u126 Z1544 126),(R Z7211 u108 108),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R Z2769 u125 125),(R (R (R Z4655 u48 48) u112 112) u115 115)⟩,⟨⟨(R u79 Z787 79),(R Z5775 u114 114),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z7750 u108 108),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128),Z4924⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5290 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1119,(R Z6727 u108 108),Z1119,Z1119⟩,(R u57 Z2089 57),Z3611⟩,⟨⟨Z459,(R (R Z5452 u100 100) u124 124),Z459,Z459⟩,⟨Z1378,Z6952,Z1378,Z1378⟩,(R Z2342 u125 125),Z3837⟩,⟨⟨(R Z595 u108 108),(R (R Z5634 u48 48) u112 112),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u127 Z1592 127),Z7413,(R u127 Z1592 127),(R u127 Z1592 127)⟩,(R u120 (R u116 Z2916 116) 120),(R Z4787 u100 100)⟩,⟨⟨Z859,(R (R (R (R Z5838 u48 48) u112 112) u114 114) u115 115),Z859,Z859⟩,Z1823,Z3375,(R (R Z4972 u48 48) u112 112)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u100 100),(R Z5338 u124 124),(R (R (R Z189 u67 67) u72 72) u100 100),(R (R (R Z189 u67 67) u72 72) u100 100)⟩,⟨(R u7 Z1149 7),(R Z6789 u108 108),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R Z2161 u46 46) u58 58),Z3674⟩,⟨⟨Z485,(R (R Z5497 u114 114) u124 124),Z485,Z485⟩,⟨Z1407,Z6996,Z1407,Z1407⟩,(R u127 (R u79 Z2446 79) 127),(R Z4041 u124 124)⟩,⟨⟨Z663,(R Z5672 u100 100),Z663,Z663⟩,⟨(R Z1656 u128 128),(R Z7508 u108 108),(R Z1656 u128 128),(R Z1656 u128 128)⟩,(R u121 Z2957 121),Z4828⟩,⟨⟨(R (R (R Z969 u67 67) u87 87) u115 115),Z5990,(R (R (R Z969 u67 67) u87 87) u115 115),(R (R (R Z969 u67 67) u87 87) u115 115)⟩,Z1905,Z3425,(R Z5010 u124 124)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z5371 u124 124),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u121 Z1268 121),Z6864,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2213,Z3725⟩,⟨⟨(R u79 Z526 79),(R (R (R Z5566 u48 48) u112 112) u114 114),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R (R Z1469 u30 30) u61 61),Z7107,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2632,(R Z4347 u114 114)⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R Z5715 u124 124),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1712,(R Z7608 u108 108),Z1712,Z1712⟩,(R u121 Z3060 121),(R (R Z4861 u48 48) u112 112)⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),(R Z6218 u108 108),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,Z1954,Z3491,(R Z5047 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5206 u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1023,Z6370,Z1023,Z1023⟩,Z1961,Z3505⟩,⟨⟨(R u7 Z306 7),(R Z5385 u115 115),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1277 121),Z6886,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2238 u108 108),Z3737⟩,⟨⟨Z548,(R Z5577 u115 115),Z548,Z548⟩,⟨(R Z1496 u125 125),Z7146,(R Z1496 u125 125),(R Z1496 u125 125)⟩,Z2735,(R (R Z4441 u48 48) u112 112)⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R (R (R Z5736 u48 48) u112 112) u124 124),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1726,(R Z7648 u108 108),Z1726,Z1726⟩,(R u126 Z3205 126),(R Z4874 u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5266 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1077,Z6610,Z1077,Z1077⟩,(R u7 Z1996 7),Z3569⟩,⟨⟨(R u1 Z398 1),(R Z5429 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1336,Z6906,Z1336,Z1336⟩,Z2310,Z3801⟩,⟨⟨Z564,Z5617,Z564,Z564⟩,⟨Z1554,Z7250,Z1554,Z1554⟩,(R u126 (R u120 Z2812 120) 126),Z4738⟩,⟨⟨(R u1 Z814 1),(R Z5794 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1773,Z7798,Z1773,Z1773⟩,Z3323,Z4933⟩⟩,⟨⟨⟨Z87,(R (R Z5301 u114 114) u124 124),Z87,Z87⟩,⟨Z1127,(R Z6744 u108 108),Z1127,Z1127⟩,(R u121 Z2119 121),Z3635⟩,⟨⟨Z470,Z5469,Z470,Z470⟩,⟨Z1391,Z6972,Z1391,Z1391⟩,(R u126 Z2380 126),Z3858⟩,⟨⟨Z618,(R Z5643 u115 115),Z618,Z618⟩,⟨Z1612,Z7446,Z1612,Z1612⟩,(R u57 Z2941 57),Z4800⟩,⟨⟨(R u84 Z891 84),(R (R (R Z5848 u48 48) u112 112) u124 124),(R u84 Z891 84),(R u84 Z891 84)⟩,Z1833,Z3385,(R (R Z4984 u48 48) u112 112)⟩⟩,⟨⟨⟨Z247,(R Z5346 u114 114),Z247,Z247⟩,⟨(R (R Z1207 u20 20) u56 56),Z6818,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,(R Z2186 u108 108),Z3692⟩,⟨⟨Z490,Z5517,Z490,Z490⟩,⟨Z1423,(R Z7023 u108 108),Z1423,Z1423⟩,(R u57 Z2516 57),Z4199⟩,⟨⟨Z680,(R (R Z5682 u100 100) u115 115),Z680,Z680⟩,⟨(R u1 Z1666 1),(R Z7542 u108 108),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u126 (R u121 Z2997 121) 126),Z4834⟩,⟨⟨(R u84 Z1001 84),(R Z6014 u108 108),(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z1924,Z3443,Z5025⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5225,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1046,(R Z6434 u108 108),Z1046,Z1046⟩,Z1971,Z3530⟩,⟨⟨(R u7 Z335 7),(R Z5395 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1302,Z6890,Z1302,Z1302⟩,Z2245,Z3756⟩,⟨⟨Z552,(R (R (R Z5591 u48 48) u100 100) u112 112),Z552,Z552⟩,⟨(R u126 Z1530 126),Z7192,(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R (R Z2744 u54 54) u61 61),(R Z4473 u100 100)⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z5757,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1734,(R Z7693 u108 108),Z1734,Z1734⟩,(R u126 Z3209 126),(R (R (R Z4884 u48 48) u112 112) u115 115)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5271 u114 114),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z6658 u108 108),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R Z2052 u48 48),Z3591⟩,⟨⟨(R u65 Z422 65),(R (R Z5436 u48 48) u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1340,Z6926,Z1340,Z1340⟩,(R (R Z2319 u46 46) u61 61),Z3808⟩,⟨⟨Z574,Z5621,Z574,Z574⟩,⟨Z1580,Z7322,Z1580,Z1580⟩,(R (R Z2850 u56 56) u63 63),(R Z4749 u124 124)⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5800 u48 48) u112 112) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R (R Z1814 u67 67) u100 100) u103 103) u115 115),(R Z7829 u108 108),(R (R (R (R Z1814 u67 67) u100 100) u103 103) u115 115),(R (R (R (R Z1814 u67 67) u100 100) u103 103) u115 115)⟩,Z3351,(R Z4950 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5318,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1137 7),Z6756,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u121 Z2128 121),Z3644⟩,⟨⟨Z478,(R Z5479 u124 124),Z478,Z478⟩,⟨Z1395,Z6977,Z1395,Z1395⟩,(R u126 Z2393 126),Z3862⟩,⟨⟨Z635,(R (R (R Z5656 u48 48) u100 100) u112 112),Z635,Z635⟩,⟨(R u64 Z1625 64),(R Z7464 u108 108),(R u64 Z1625 64),(R u64 Z1625 64)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4811 u124 124)⟩,⟨⟨(R u84 Z904 84),Z5954,(R u84 Z904 84),(R u84 Z904 84)⟩,Z1871,Z3412,(R Z4992 u100 100)⟩⟩,⟨⟨⟨Z270,(R Z5354 u100 100),Z270,Z270⟩,⟨(R u120 (R u84 Z1226 84) 120),Z6841,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,Z2193,Z3710⟩,⟨⟨Z503,(R Z5540 u124 124),Z503,Z503⟩,⟨(R u84 Z1431 84),(R Z7049 u108 108),(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R (R Z2556 u114 114) u115 115),Z4271⟩,⟨⟨Z689,(R (R (R Z5689 u48 48) u100 100) u112 112),Z689,Z689⟩,⟨(R u65 Z1694 65),Z7589,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u57 Z3021 57),(R (R (R Z4842 u48 48) u100 100) u112 112)⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),(R Z6086 u108 108),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,Z1937,Z3454,(R (R (R Z5036 u48 48) u112 112) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5238,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1058,(R Z6518 u108 108),Z1058,Z1058⟩,(R u7 Z1981 7),Z3546⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5401 u48 48) u112 112) u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1314 u30 30) u58 58),Z6894,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,Z2252,Z3778⟩,⟨⟨Z556,(R Z5606 u124 124),Z556,Z556⟩,⟨(R u126 Z1539 126),Z7204,(R u126 Z1539 126),(R u126 Z1539 126)⟩,Z2761,(R Z4567 u114 114)⟩,⟨⟨(R (R Z780 u15 15) u48 48),(R (R (R Z5769 u48 48) u112 112) u115 115),(R (R Z780 u15 15) u48 48),(R (R Z780 u15 15) u48 48)⟩,⟨Z1756,Z7743,Z1756,Z1756⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R Z4896 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5278 u48 48) u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1105,Z6717,Z1105,Z1105⟩,(R (R (R (R Z2078 u72 72) u100 100) u103 103) u112 112),Z3596⟩,⟨⟨Z452,(R Z5441 u124 124),Z452,Z452⟩,⟨Z1349,Z6940,Z1349,Z1349⟩,Z2332,Z3830⟩,⟨⟨Z583,(R Z5630 u124 124),Z583,Z583⟩,⟨(R u127 Z1586 127),(R Z7358 u108 108),(R u127 Z1586 127),(R u127 Z1586 127)⟩,(R u120 (R u116 Z2910 116) 120),(R Z4782 u124 124)⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5817 u48 48) u112 112) u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1819,Z3357,(R Z4960 u114 114)⟩⟩,⟨⟨⟨Z163,Z5327,Z163,Z163⟩,⟨(R u7 Z1145 7),Z6785,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2151,Z3658⟩,⟨⟨Z482,(R (R Z5490 u48 48) u112 112),Z482,Z482⟩,⟨Z1401,Z6993,Z1401,Z1401⟩,(R (R Z2423 u15 15) u48 48),Z3875⟩,⟨⟨Z653,(R (R (R Z5665 u48 48) u100 100) u112 112),Z653,Z653⟩,⟨Z1644,Z7491,Z1644,Z1644⟩,(R u121 Z2953 121),(R Z4824 u124 124)⟩,⟨⟨(R Z938 u20 20),Z5974,(R Z938 u20 20),(R Z938 u20 20)⟩,Z1894,Z3420,(R (R Z5000 u100 100) u124 124)⟩⟩,⟨⟨⟨Z292,(R (R Z5361 u100 100) u124 124),Z292,Z292⟩,⟨(R u57 Z1245 57),Z6856,(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2207,Z3716⟩,⟨⟨(R Z518 u15 15),(R (R Z5552 u48 48) u112 112),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R Z1443 u124 124),Z7083,(R Z1443 u124 124),(R Z1443 u124 124)⟩,(R (R Z2585 u54 54) u58 58),(R (R Z4287 u48 48) u112 112)⟩,⟨⟨Z696,(R (R (R Z5700 u100 100) u115 115) u124 124),Z696,Z696⟩,⟨(R u65 Z1701 65),(R Z7593 u108 108),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u57 Z3034 57),(R (R Z4852 u48 48) u112 112)⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),(R Z6154 u108 108),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,Z1951,Z3471,(R (R Z5042 u114 114) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5248 u100 100),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R Z1073 u69 69) u87 87),Z6550,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,(R u7 Z1990 7),Z3563⟩,⟨⟨(R u7 Z343 7),(R (R Z5410 u115 115) u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1320,Z6900,Z1320,Z1320⟩,Z2262,Z3784⟩,⟨⟨Z560,(R Z5611 u114 114),Z560,Z560⟩,⟨(R u126 Z1545 126),Z7217,(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R Z2770 u125 125),(R (R Z4659 u48 48) u112 112)⟩,⟨⟨(R u79 Z790 79),(R (R Z5777 u114 114) u124 124),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R (R Z1762 u100 100) u114 114),Z7754,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,(R u127 (R Z3263 u125 125) 127),Z4928⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5292 u48 48) u112 112) u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1123,Z6731,Z1123,Z1123⟩,(R u57 Z2095 57),Z3613⟩,⟨⟨Z460,(R (R Z5457 u48 48) u112 112),Z460,Z460⟩,⟨Z1384,Z6953,Z1384,Z1384⟩,(R Z2344 u125 125),Z3839⟩,⟨⟨(R Z597 u108 108),(R (R (R Z5636 u48 48) u112 112) u124 124),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z7428,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u120 (R u116 Z2923 116) 120),Z4790⟩,⟨⟨Z864,(R (R (R Z5839 u48 48) u112 112) u114 114),Z864,Z864⟩,Z1825,Z3378,(R Z4973 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5340 u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1182,Z6794,Z1182,Z1182⟩,(R (R Z2162 u46 46) u58 58),Z3675⟩,⟨⟨Z486,(R (R Z5501 u115 115) u124 124),Z486,Z486⟩,⟨Z1410,(R Z6997 u108 108),Z1410,Z1410⟩,Z2507,(R Z4043 u124 124)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z5673 u48 48) u100 100) u112 112),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1657 u128 128),(R Z7518 u108 108),(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R u121 Z2961 121),Z4829⟩,⟨⟨(R u84 Z997 84),Z5994,(R u84 Z997 84),(R u84 Z997 84)⟩,(R (R Z1919 u69 69) u103 103),Z3427,(R (R Z5014 u48 48) u112 112)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z5375 u48 48) u112 112),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u121 Z1270 121),(R Z6865 u108 108),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2214,Z3726⟩,⟨⟨Z529,(R (R (R Z5567 u48 48) u112 112) u115 115),Z529,Z529⟩,⟨(R (R Z1470 u30 30) u61 61),Z7108,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R Z2634 u52 52),Z4383⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R Z5730 u124 124),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1715,(R Z7614 u108 108),Z1715,Z1715⟩,(R u64 Z3078 64),(R Z4862 u114 114)⟩,⟨⟨(R u116 (R u84 Z1014 84) 116),Z6294,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,Z1955,Z3498,(R Z5052 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21972 ok21972)
