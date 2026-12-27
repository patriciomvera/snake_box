import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def s22124 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8412724187497681911832) (lf 57349) (lf 57349)) (node (lf 4228259887) (lf 9371954915616207143002) (lf 4228259887) (lf 4228259887)) (lf 52232909905995) (lf 3211535)) (node (node (lf 79174300680324) (lf 125358956118106) (lf 79174300680324) (lf 79174300680324)) (node (lf 175926223028272) (lf 792708307113869320) (lf 175926223028272) (lf 175926223028272)) (lf 12986944728738600517664) (lf 3359063)) (node (node (lf 14295408773) (lf 1117004865827602496) (lf 14295408773) (lf 14295408773)) (node (lf 129206509478091) (lf 7231916392896497319958) (lf 129206509478091) (lf 129206509478091)) (lf 131407411962059) (lf 954846689523597319)) (node (node (lf 12819112095) (lf 8043744303011894837332) (lf 12819112095) (lf 12819112095)) (node (lf 132506252353681) (lf 101166210547750) (lf 132506252353681) (lf 132506252353681)) (lf 811059) (lf 1008923970718318603))) (node (node (node (lf 1597579) (lf 13690830906) (lf 1597579) (lf 1597579)) (node (lf 1450033) (lf 9371972933313251541088) (lf 1450033) (lf 1450033)) (lf 6241869901) (lf 3178785)) (node (node (lf 1695883) (lf 128658296356966) (lf 1695883) (lf 1695883)) (node (lf 14161633475) (lf 891813890684928012) (lf 14161633475) (lf 14161633475)) (lf 15772475619) (lf 3490145)) (node (node (lf 48929945346069) (lf 1008926169741606976) (lf 48929945346069) (lf 48929945346069)) (node (lf 51132727140365) (lf 7674728322658879438870) (lf 51132727140365) (lf 51132727140365)) (lf 69826572574823) (lf 14362001419)) (node (node (lf 53330676293657) (lf 8486511196778003169364) (lf 53330676293657) (lf 53330676293657)) (node (lf 8043744303020015894674) (lf 936845485422542896) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 17114800375) (lf 1080989262411497479))) (node (node (node (lf 11074084997) (lf 15704342592) (lf 11074084997) (lf 11074084997)) (node (lf 12349374612) (lf 9150666050922397696102) (lf 12349374612) (lf 12349374612)) (lf 105785658228184424664186958) (lf 3522875)) (node (node (lf 5436088337) (lf 1117004865827602490) (lf 5436088337) (lf 5436088337)) (node (lf 15369609413) (lf 855785094202769428) (lf 15369609413) (lf 15369609413)) (lf 65428391780423) (lf 3408241)) (node (node (lf 101715631349897) (lf 1080992560946430016) (lf 101715631349897) (lf 101715631349897)) (node (lf 7449731147) (lf 6493992592248802672672) (lf 7449731147) (lf 7449731147)) (lf 140203907735727) (lf 17046683659)) (node (node (lf 11476983971) (lf 9371999948313946046548) (lf 11476983971) (lf 11476983971)) (node (lf 1761367) (lf 8781541996272953114686) (lf 1761367) (lf 1761367)) (lf 1007707) (lf 125354526933016))) (node (node (node (lf 1677795333) (lf 123159530176596) (lf 1677795333) (lf 1677795333)) (node (lf 34638576115755) (lf 5903633718300100444168) (lf 34638576115755) (lf 34638576115755)) (lf 140202699579599) (lf 3342663)) (node (node (lf 10134659219) (lf 1117012562409111610) (lf 10134659219) (lf 10134659219)) (node (lf 1712327) (lf 7305631311597431685142) (lf 1712327) (lf 1712327)) (lf 9076870067985174806694) (lf 3391869)) (node (node (lf 1279072873855795220) (lf 9371909871923351961676) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 12396716465226540220432) (lf 882793493800976416) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 1657386792662171728) (lf 963886874261880843)) (node (node (lf 3288637449) (lf 8855464093750886432854) (lf 3288637449) (lf 3288637449)) (lf 1108003719927611542) (lf 140204243140798) (lf 9150503878454858579992)))) (node (node (node (node (lf 155659) (lf 8634103130781108699160) (lf 155659) (lf 155659)) (node (lf 4228243495) (lf 8855473103149164445786) (lf 4228243495) (lf 4228243495)) (lf 104576584816600607743361050) (lf 3326223)) (node (node (lf 253969) (lf 136354072559706) (lf 253969) (lf 253969)) (node (lf 1597507) (lf 828743704692031500) (lf 1597507) (lf 1597507)) (lf 15101313184) (lf 3359067)) (node (node (lf 84023517438318590189256710) (lf 1026937269984591936) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 129207314768067) (lf 855785094336987158) (lf 129207314768067) (lf 129207314768067)) (lf 130857656139946) (lf 1053925885017407512)) (node (node (lf 14966579355) (lf 8634040113371674230868) (lf 14966579355) (lf 14966579355)) (node (lf 6107603027) (lf 8781532978078582079530) (lf 6107603027) (lf 6107603027)) (lf 1859795) (lf 1080981567642140758))) (node (node (node (lf 7158066364012550996100) (lf 15033172026) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4362477585) (lf 8855491120846208843872) (lf 4362477585) (lf 4362477585)) (lf 794717) (lf 3326241)) (node (node (lf 1433759) (lf 131957099724906) (lf 1433759) (lf 1433759)) (node (lf 55531042086981) (lf 828744804740546580) (lf 55531042086981) (lf 55531042086981)) (lf 15772442787) (lf 3424613)) (node (node (lf 18143619751945) (lf 1026943867054456896) (lf 18143619751945) (lf 18143619751945)) (node (lf 114912724033677) (lf 8191291199919214952470) (lf 114912724033677) (lf 114912724033677)) (lf 69826438324327) (lf 15301640203)) (node (node (lf 88521290481808) (lf 9371954912317672259668) (lf 88521290481808) (lf 88521290481808)) (node (lf 48933972254741) (lf 936853188446388286) (lf 48933972254741) (lf 48933972254741)) (lf 2089207) (lf 1080990363735162982))) (node (node (node (lf 13221601413) (lf 116561923440716) (lf 13221601413) (lf 13221601413)) (node (lf 16577405095) (lf 9372063014101892137072) (lf 16577405095) (lf 16577405095)) (lf 105785658223678075989245982) (lf 3350935)) (node (node (lf 11879456909) (lf 1008922871206674490) (lf 11879456909) (lf 11879456909)) (node (lf 125908377247941) (lf 8781541973183208931348) (lf 125908377247941) (lf 125908377247941)) (lf 15504007367) (lf 3391859)) (node (node (lf 828750302635262088) (lf 8043735291414593568844) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 14027448523) (lf 828753601639006240) (lf 14027448523) (lf 14027448523)) (lf 140203773485263) (lf 128652189450298)) (node (node (lf 1351717) (lf 8265123247394833252438) (lf 1351717) (lf 1351717)) (node (lf 52232641372183) (lf 1071961172301512766) (lf 52232641372183) (lf 52232641372183)) (lf 893021) (lf 139648178307096))) (node (node (node (lf 684626317392527492) (lf 131955623329876) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11585104751532957843482) (lf 828744803935240200) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 9371954918371161194654) (lf 3342667)) (node (node (lf 14161207443) (lf 1053967664244621370) (lf 14161207443) (lf 14161207443)) (node (lf 1613961) (lf 8781370837496880168982) (lf 1613961) (lf 1613961)) (lf 2040039) (lf 3506557)) (node (node (lf 2214846491) (lf 8634058123372137234508) (lf 2214846491) (lf 2214846491)) (node (lf 132505178595533) (lf 747687704002871332) (lf 132505178595533) (lf 132505178595533)) (lf 16175194289) (lf 1008922874092453972)) (node (node (lf 162730942447624) (lf 9371981935014948159574) (lf 162730942447624) (lf 162730942447624)) (lf 48934106603545) (lf 3482023) (lf 8412670144302153367576)))) (node (node (node (node (lf 1138821) (lf 9150620972045170425880) (lf 1138821) (lf 1138821)) (node (lf 12819243183) (lf 9371999951612480929882) (lf 12819243183) (lf 12819243183)) (lf 120410684874907) (lf 3211543)) (node (node (lf 81605370723245044590002182) (lf 131956428636256) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 5570617411) (lf 7010456379322219577356) (lf 5570617411) (lf 5570617411)) (lf 1859683) (lf 3539291)) (node (node (lf 10671562903) (lf 1144030862041055296) (lf 10671562903) (lf 10671562903)) (node (lf 8634058124478159274122) (lf 101165136805910) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 7315742821) (lf 475143)) (node (node (lf 1318945) (lf 8265123246295321624660) (lf 1318945) (lf 1318945)) (node (lf 14698586323) (lf 891813893100847152) (lf 14698586323) (lf 14698586323)) (lf 958549) (lf 1008926169741606923))) (node (node (node (lf 4630585349) (lf 16643981370) (lf 4630585349) (lf 4630585349)) (node (lf 16107577518) (lf 9372063005305799114848) (lf 16107577518) (lf 16107577518)) (lf 1826911) (lf 3162411)) (node (node (lf 1187857) (lf 139654083887216) (lf 1187857) (lf 1187857)) (node (lf 11953940565910645915652) (lf 7010456383720266088468) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 13134604257418382426148) (lf 3359083)) (node (node (lf 10330573015638421454868) (lf 1117015860944044096) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 112713499443340) (lf 8781650060673777647638) (lf 112713499443340) (lf 112713499443340)) (lf 110620845065368920025317422) (lf 15704612970)) (node (node (lf 1008894837821472912) (lf 9150611997831264501844) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 102762974726246480931749908) (lf 909834889216999492) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 2039929) (lf 1144042956669141003))) (node (node (node (lf 73735) (lf 125358016593996) (lf 73735) (lf 73735)) (node (lf 104465954029718) (lf 101166881923120) (lf 104465954029718) (lf 104465954029718)) (lf 123710025195679) (lf 3547567)) (node (node (lf 14026940553) (lf 1080980466318344250) (lf 14026940553) (lf 14026940553)) (node (lf 12027736546106338197510) (lf 5903651740395191353366) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16040911015) (lf 3424633)) (node (node (lf 119857371897994) (lf 8634031101774372962380) (lf 119857371897994) (lf 119857371897994)) (node (lf 14966972619) (lf 8191147090228696973344) (lf 14966972619) (lf 14966972619)) (lf 9372026984762366017742) (lf 123151745286155)) (node (node (lf 1368103) (lf 8855419057754612645974) (lf 1368103) (lf 1368103)) (node (lf 122609976631447) (lf 999906875724726340) (lf 122609976631447) (lf 122609976631447)) (lf 14093884496544902529118) (lf 1053925882802470936))) (node (node (node (lf 352267) (lf 123159664394326) (lf 352267) (lf 352267)) (node (lf 69823350956079) (lf 6493974564656153624584) (lf 69823350956079) (lf 69823350956079)) (lf 1843297) (lf 3260753)) (node (node (lf 5704458261) (lf 1117019159478976570) (lf 5704458261) (lf 5704458261)) (node (lf 58829174317131) (lf 828753600967917590) (lf 58829174317131) (lf 58829174317131)) (lf 136355549855972) (lf 3408255)) (node (node (lf 2080595991) (lf 9150593979034708475980) (lf 2080595991) (lf 2080595991)) (node (lf 16174948557) (lf 828755801064947750) (lf 16174948557) (lf 16174948557)) (lf 958515) (lf 1053958868151468039)) (node (node (lf 10994736874783047434250) (lf 9150666042126304673878) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 66526963769429) (lf 3227913) (lf 8265105198911463276568)))) (node (node (node (node (lf 1204359) (lf 9371999915328597213208) (lf 1204359) (lf 1204359)) (node (lf 16040452267) (lf 8486529217773582450784) (lf 16040452267) (lf 16040452267)) (lf 120410617757850) (lf 3490073)) (node (node (lf 1433745) (lf 128658162139236) (lf 1433745) (lf 1433745)) (node (lf 15235326147) (lf 828753600296828940) (lf 15235326147) (lf 15235326147)) (lf 15504023779) (lf 3318163)) (node (node (lf 7895918115861830975622) (lf 1035945568885194816) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 44535388921869) (lf 7674701301061115166742) (lf 44535388921869) (lf 44535388921869)) (lf 7315693645) (lf 1138752)) (node (node (lf 4362346521) (lf 8855419056655101018196) (lf 4362346521) (lf 4362346521)) (node (lf 14430134467) (lf 7231979457584931782704) (lf 14430134467) (lf 14430134467)) (lf 8121147479) (lf 1026943869671735392))) (node (node (node (lf 4630683653) (lf 14362001472) (lf 4630683653) (lf 4630683653)) (node (lf 1515685) (lf 9372026978707803340900) (lf 1515685) (lf 1515685)) (lf 69825498701903) (lf 3309867)) (node (node (lf 2214731785) (lf 136347495432250) (lf 2214731785) (lf 2214731785)) (node (lf 15369543875) (lf 720657310145576980) (lf 15369543875) (lf 15369543875)) (lf 125909316706469) (lf 3506539)) (node (node (lf 84122774184073) (lf 1117018059967332416) (lf 84122774184073) (lf 84122774184073)) (node (lf 6376005711) (lf 828753601236353050) (lf 6376005711) (lf 6376005711)) (lf 132507192090831) (lf 16643981319)) (node (node (lf 3422904355) (lf 9150621005030519259220) (lf 3422904355) (lf 3422904355)) (node (lf 14295908500) (lf 114361558040656) (lf 14295908500) (lf 14295908500)) (lf 206716307144792) (lf 112160387203096))) (node (node (node (lf 1237127) (lf 136353133035596) (lf 1237127) (lf 1237127)) (node (lf 135252682260630) (lf 130850138996824) (lf 135252682260630) (lf 135252682260630)) (lf 140202833862863) (lf 3162439)) (node (node (lf 7674638256168252833928) (lf 1026938369496236090) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8486466157489704943750) (lf 6493974572352735019030) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 131407143526567) (lf 3539321)) (node (node (lf 2214813709) (lf 8043744298613848326220) (lf 2214813709) (lf 2214813709)) (node (lf 16040845519) (lf 7674701306558673305632) (lf 16040845519) (lf 16040845519)) (lf 9372026984762097385646) (lf 954875280517398604)) (node (node (lf 1035923583015338118) (lf 8634085150467459645526) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 135804653068439) (lf 1071971067906162768) (lf 135804653068439) (lf 135804653068439)) (lf 140204310388959) (lf 8043699234030272217112))) (node (node (node (lf 1400971) (lf 131955757547606) (lf 1400971) (lf 1400971)) (node (lf 17114325167) (lf 738665111585325064) (lf 17114325167) (lf 17114325167)) (lf 53332689952801) (lf 3424597)) (node (node (lf 14295408787) (lf 1144042956669141050) (lf 14295408787) (lf 14295408787)) (node (lf 99740291179273090748661770) (lf 765694405930991638) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 109412288176133265261609002) (lf 3539327)) (node (node (lf 6375596055) (lf 9371981929517390020684) (lf 6375596055) (lf 6375596055)) (node (lf 132505178579089) (lf 882806693175001126) (lf 132505178579089) (lf 132505178579089)) (lf 974899) (lf 1117009265149542484)) (node (node (lf 128654538793098) (lf 8486511200076538052698) (lf 128654538793098) (lf 128654538793098)) (lf 12691792317210438565912) (lf 3195149) (lf 8265123213309972791320))))) (node (node (node (node (node (lf 90117) (lf 8634085116382599184408) (lf 90117) (lf 90117)) (node (lf 7449485359) (lf 8634103167064992415834) (lf 7449485359) (lf 7449485359)) (lf 52232909840411) (lf 3244303)) (node (node (lf 918813498284261508) (lf 126458467762266) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 175926223028256) (lf 855785093397463048) (lf 175926223028256) (lf 175926223028256)) (lf 12986944727638820388896) (lf 3178841)) (node (node (lf 954846693886673028) (lf 963886874261880896) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 129206375243971) (lf 7674638250666331865110) (lf 129206375243971) (lf 129206375243971)) (lf 131407411962027) (lf 963853888912556039)) (node (node (lf 14966595743) (lf 8265105231896812109908) (lf 14966595743) (lf 14966595743)) (node (lf 8855446076609906966672) (lf 999900283486847014) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 111830139851395718072385586) (lf 1008923973604081750))) (node (node (node (lf 1335443) (lf 14227767354) (lf 1335443) (lf 1335443)) (node (lf 4362477615) (lf 8855473106447699329120) (lf 4362477615) (lf 4362477615)) (lf 761947) (lf 3244321)) (node (node (lf 1302663) (lf 131956831289446) (lf 1302663) (lf 1302663)) (node (lf 15235375299) (lf 909828289194442764) (lf 15235375299) (lf 15235375299)) (lf 15504007363) (lf 3514795)) (node (node (lf 18143619768329) (lf 1026940568519524416) (lf 18143619768329) (lf 18143619768329)) (node (lf 59928820162573) (lf 7674737329858134196246) (lf 59928820162573) (lf 59928820162573)) (lf 62129856897071) (lf 15033491552)) (node (node (lf 87046201075363972919787536) (lf 8634085149367948017748) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1744981) (lf 1071953475720118320) (lf 1744981) (lf 1744981)) (lf 2040055) (lf 1144039658134208519))) (node (node (node (lf 13221568645) (lf 16107044928) (lf 13221568645) (lf 13221568645)) (node (lf 12819308711) (lf 9372063008604333998182) (lf 12819308711) (lf 12819308711)) (lf 105784551419033653416149022) (lf 3277119)) (node (node (lf 5436219409) (lf 1144026463994478650) (lf 5436219409) (lf 5436219409)) (node (lf 13758931077) (lf 936849887495585812) (lf 13758931077) (lf 13758931077)) (lf 13208400242012121219142) (lf 3457393)) (node (node (lf 828750302635278484) (lf 1117021358502264896) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 6375989319) (lf 828752502127362080) (lf 6375989319) (lf 6375989319)) (lf 140203773485287) (lf 17046790270)) (node (node (lf 15235080355) (lf 9150666041026793046100) (lf 15235080355) (lf 15235080355)) (node (lf 52232775721031) (lf 936853182003937342) (lf 52232775721031) (lf 52232775721031)) (lf 1007675) (lf 128653061865496))) (node (node (node (lf 9739988966106397196292) (lf 125358553464916) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 34638576050203) (lf 6051207670890045292552) (lf 34638576050203) (lf 34638576050203)) (lf 140202699579551) (lf 3162443)) (node (node (lf 10403094675) (lf 1144034160575987770) (lf 10403094675) (lf 10403094675)) (node (lf 14027382921) (lf 7674566193072293806102) (lf 14027382921) (lf 14027382921)) (lf 16175128805) (lf 3416479)) (node (node (lf 1279072873855795212) (lf 8265123241897275113548) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 12396716473473078771728) (lf 8191237162221244547104) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 1657386792662171696) (lf 963886877818667092)) (node (node (lf 162730942447652) (lf 9150611998930776129622) (lf 162730942447652) (lf 162730942447652)) (lf 1108007568553853078) (lf 140203706269886) (lf 9371864807339775852568)))) (node (node (node (node (lf 548875) (lf 8855464059666025971736) (lf 548875) (lf 548875)) (node (lf 7449600047) (lf 9150621008329054142554) (lf 7449600047) (lf 7449600047)) (lf 122610245066955) (lf 3195157)) (node (node (lf 385041) (lf 139652607492186) (lf 385041) (lf 385041)) (node (lf 4765294659) (lf 7010429357724455305228) (lf 4765294659) (lf 4765294659)) (lf 123709957996704) (lf 3391835)) (node (node (lf 10256777027746147745798) (lf 1035944469373550656) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 8043708269824413548682) (lf 882806692101259286) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 130857655943338) (lf 1080947482781679640)) (node (node (lf 12819095703) (lf 8855401042256591503444) (lf 12819095703) (lf 12819095703)) (node (lf 5704933443) (lf 8781541985277836836906) (lf 5704933443) (lf 5704933443)) (lf 16510632146) (lf 1117010364661170262))) (node (node (node (lf 872488965) (lf 15301640250) (lf 872488965) (lf 872488965)) (node (lf 7583834161) (lf 9150639026026098540640) (lf 7583834161) (lf 7583834161)) (lf 6241820749) (lf 3375401)) (node (node (lf 1695903) (lf 136355146301546) (lf 1695903) (lf 1695903)) (node (lf 55531042021381) (lf 7674521155976508391444) (lf 55531042021381) (lf 55531042021381)) (lf 8634112179769926238370) (lf 3457381)) (node (node (lf 48930482233365) (lf 1035951066443415616) (lf 48930482233365) (lf 48930482233365)) (node (lf 114362968260804) (lf 8781587010278994346006) (lf 114362968260804) (lf 114362968260804)) (lf 61030076833839) (lf 15301959780)) (node (node (lf 1008894837821472912) (lf 8486529211176512684116) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 102762974726248130400632900) (lf 104465953390654) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16577781975) (lf 1144040758518464614))) (node (node (node (lf 11074183301) (lf 117661435084876) (lf 11074183301) (lf 11074183301)) (node (lf 12819161239) (lf 101166210785318) (lf 12819161239) (lf 12819161239)) (lf 123710025195735) (lf 3408193)) (node (node (lf 14026940557) (lf 1026937269984591930) (lf 14026940557) (lf 14026940557)) (node (lf 8412670172895966150788) (lf 8191291198819703324692) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15504007335) (lf 3252619)) (node (node (lf 6107389979) (lf 8265096220299510841420) (lf 6107389979) (lf 6107389979)) (node (lf 14966989007) (lf 7674593220167616217120) (lf 14966989007) (lf 14966989007)) (lf 140203773485231) (lf 131948912001035)) (node (node (lf 15369281699) (lf 8412697199984778100822) (lf 15369281699) (lf 15369281699)) (node (lf 103367511432038939215151126) (lf 8781541999571487998020) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1711434936395595868) (lf 1053925882802421784))) (node (node (node (lf 1138699) (lf 136353669906516) (lf 1138699) (lf 1138699)) (node (lf 1564735) (lf 675614716802023432) (lf 1564735) (lf 1564735)) (lf 9371954918371161129118) (lf 3178833)) (node (node (lf 14161240211) (lf 1117018059967332410) (lf 14161240211) (lf 14161240211)) (node (lf 1712265) (lf 6493992586751244533782) (lf 1712265) (lf 1712265)) (lf 1974501) (lf 3539325)) (node (node (lf 2214846487) (lf 9150566957436944203852) (lf 2214846487) (lf 2214846487)) (node (lf 15101206735) (lf 828759099465662500) (lf 15101206735) (lf 15101206735)) (lf 16174948529) (lf 1026937269984591879)) (node (node (lf 1400875) (lf 8855491115348650704982) (lf 1400875) (lf 1400875)) (lf 66526963769431) (lf 3514795) (lf 8634031073187070640152)))) (node (node (node (node (lf 1204357) (lf 9371981900930087698456) (lf 1204357) (lf 1204357)) (node (lf 16040468655) (lf 9150666044325327929434) (lf 16040468655) (lf 16040468655)) (lf 122060489244874) (lf 3227927)) (node (node (lf 1187979) (lf 136354475212896) (lf 1187979) (lf 1187979)) (node (lf 6644359235) (lf 693631314334793740) (lf 6644359235) (lf 6644359235)) (lf 6913040483) (lf 3162463)) (node (node (lf 14429659287) (lf 981902372551442496) (lf 14429659287) (lf 14429659287)) (node (lf 1679437) (lf 1071957876451164182) (lf 1679437) (lf 1679437)) (lf 7315742797) (lf 475147)) (node (node (lf 2214846489) (lf 8412697198885266473044) (lf 2214846489) (lf 2214846489)) (node (lf 14295916739) (lf 936849889374634032) (lf 14295916739) (lf 14295916739)) (lf 2023543) (lf 1008926172627337306))) (node (node (node (lf 1409392645) (lf 17046683706) (lf 1409392645) (lf 1409392645)) (node (lf 131953275027600) (lf 9150621013826612281444) (lf 131953275027600) (lf 131953275027600)) (lf 53332690034775) (lf 3195179)) (node (node (lf 1140957193) (lf 139654620758136) (lf 1140957193) (lf 1140957193)) (node (lf 11953940565911115702276) (lf 693635712381304852) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 13134604257418382180388) (lf 3391851)) (node (node (lf 10330573015638421454856) (lf 1144037459110920256) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 114362968211596) (lf 828750302701420570) (lf 114362968211596) (lf 114362968211596)) (lf 110621361578709332567638062) (lf 16107044871)) (node (node (lf 123156108083344) (lf 9371972926716181774420) (lf 123156108083344) (lf 123156108083344)) (node (lf 102762974726248130400518164) (lf 936856486981271620) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1693419988264583256) (lf 1144046255204073483))) (node (node (node (lf 188423) (lf 126457528238156) (lf 188423) (lf 188423)) (node (lf 135252682408102) (lf 936845487368699952) (lf 135252682408102) (lf 135252682408102)) (lf 123710025162959) (lf 3178821)) (node (node (lf 11879587985) (lf 1117009263874179130) (lf 11879587985) (lf 11879587985)) (node (lf 12027736550504854511622) (lf 7010456384819777716246) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 16577781959) (lf 3449251)) (node (node (lf 119857170497674) (lf 8855392030659290234956) (lf 119857170497674) (lf 119857170497674)) (node (lf 16040714443) (lf 936849888300892192) (lf 16040714443) (lf 16040714443)) (lf 9372026984762366017710) (lf 125351036977159)) (node (node (lf 11745419427) (lf 9150566962934502342742) (lf 11745419427) (lf 11745419427)) (node (lf 118211661586583) (lf 8781560015069509140550) (lf 118211661586583) (lf 118211661586583)) (lf 14093884496544902529086) (lf 1116976278525181976))) (node (node (node (lf 614411) (lf 125358687682646) (lf 614411) (lf 614411)) (node (lf 69823350956063) (lf 828750301493461000) (lf 69823350956063) (lf 69823350956063)) (lf 53332690051161) (lf 3342673)) (node (node (lf 10182981044251920580612) (lf 1144040757645852730) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 58829979623499) (lf 747680007421476886) (lf 58829979623499) (lf 58829979623499)) (lf 1925227) (lf 3441023)) (node (node (lf 4228112411) (lf 9371972922318135263308) (lf 4228112411) (lf 4228112411)) (node (lf 14027432081) (lf 828759099599880230) (lf 14027432081) (lf 14027432081)) (lf 1007735) (lf 1053958868151468043)) (node (node (lf 10994736881380318601226) (lf 9372026971011221946454) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 53332287332377) (lf 3260681) (lf 8634040080386325397528)))) (node (node (node (node (lf 1597575) (lf 9150666008041444212760) (lf 1597575) (lf 1597575)) (node (lf 12819226791) (lf 8634103170363527299168) (lf 12819226791) (lf 12819226791)) (lf 999919527894007962) (lf 3440925)) (node (node (lf 1695889) (lf 131956697071716) (lf 1695889) (lf 1695889)) (node (lf 13624729795) (lf 7305676342096147333132) (lf 13624729795) (lf 13624729795)) (lf 15772459235) (lf 3342687)) (node (node (lf 1253401) (lf 1080981565829988416) (lf 1253401) (lf 1253401)) (node (lf 42336231399437) (lf 855766398478565398) (lf 42336231399437) (lf 42336231399437)) (lf 1957999) (lf 13691347020)) (node (node (lf 6509830169) (lf 9150566961834990714964) (lf 6509830169) (lf 6509830169)) (node (lf 14430134419) (lf 7674728336952530599984) (lf 14430134419) (lf 14430134419)) (lf 8523800679) (lf 1053965467436007520))) (node (node (node (lf 4630814725) (lf 14630469696) (lf 4630814725) (lf 4630814725)) (node (lf 1515669) (lf 8855491124144743727206) (lf 1515669) (lf 1515669)) (lf 69825364451415) (lf 3359035)) (node (node (lf 3288473609) (lf 981896874993221690) (lf 3288473609) (lf 3288473609)) (node (lf 117111747289283) (lf 8191075026037589147668) (lf 117111747289283) (lf 117111747289283)) (lf 15369543845) (lf 3162479)) (node (node (lf 88520954929289) (lf 1144039658134208576) (lf 88520954929289) (lf 88520954929289)) (node (lf 7449747535) (lf 936849887898239002) (lf 7449747535) (lf 7449747535)) (lf 132507192090799) (lf 16643981323)) (node (node (lf 11208532131) (lf 9371981933915436531796) (lf 11208532131) (lf 11208532131)) (node (lf 117112082825364) (lf 999913478834339920) (lf 117112082825364) (lf 117112082825364)) (lf 16712122552) (lf 116558433779736))) (node (node (node (lf 1368199) (lf 139651667968076) (lf 1368199) (lf 1368199)) (node (lf 1515673) (lf 5534689829625983565832) (lf 1515673) (lf 1515673)) (lf 140202833862815) (lf 3211591)) (node (node (lf 1543675923) (lf 1053959967663112250) (lf 1543675923) (lf 1543675923)) (node (lf 14027382981) (lf 828750302432985110) (lf 14027382981) (lf 14027382981)) (lf 135805726941383) (lf 3187075)) (node (node (lf 1812111373) (lf 8412679180088710447180) (lf 1812111373) (lf 1812111373)) (node (lf 1712209) (lf 855771896036704288) (lf 1712209) (lf 1712209)) (lf 9372022478413690945710) (lf 981896878281670732)) (node (node (lf 3288653861) (lf 8855446079352376918102) (lf 3288653861) (lf 3288653861)) (node (lf 1108007568553951430) (lf 1071978764487606360) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 140203773386943) (lf 8265060162915189489688))) (node (node (node (lf 1663115) (lf 136353804124246) (lf 1663115) (lf 1663115)) (node (lf 17114325151) (lf 828753600028393480) (lf 17114325151) (lf 17114325151)) (lf 53332555735073) (lf 3473749)) (node (node (lf 10268876933) (lf 1117024657037197370) (lf 10268876933) (lf 10268876933)) (node (lf 99740291233317385788735498) (lf 8781415873493153955862) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 109412288176133265261412394) (lf 10201653272)) (node (node (lf 6375858207) (lf 8855491109851092566092) (lf 6375858207) (lf 6375858207)) (node (lf 16175079633) (lf 891813892429758502) (lf 16175079633) (lf 16175079633)) (lf 1007715) (lf 1144030862041055243)) (node (node (lf 1053937981793255562) (lf 8634085152666482901082) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 12691900403601495457816) (lf 3244301) (lf 8634058094784834912280))))) (node (node (node (node (node (lf 155653) (lf 9150593950447406153752) (lf 155653) (lf 155653)) (node (lf 4228243499) (lf 9150612001129799385178) (lf 4228243499) (lf 4228243499)) (lf 104576584825608357357961290) (lf 3260687)) (node (node (lf 112159850864778) (lf 128657491050586) (lf 112159850864778) (lf 112159850864778)) (node (lf 1441187619047604256) (lf 936849886690279432) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 123710025113761) (lf 3227993)) (node (node (lf 1237015) (lf 981901273039798336) (lf 1237015) (lf 1237015)) (node (lf 129207314784459) (lf 792716003695263766) (lf 129207314784459) (lf 129207314784459)) (lf 131407411765419) (lf 981868290979348504)) (node (node (lf 10671579287) (lf 8412679184486756958292) (lf 10671579287) (lf 10671579287)) (node (lf 1728595) (lf 1071957877524906022) (lf 1728595) (lf 1728595)) (lf 2023651) (lf 1026938372113596502))) (node (node (node (lf 1597587) (lf 14362001466) (lf 1597587) (lf 1597587)) (node (lf 7583703087) (lf 9150621011627589025888) (lf 7583703087) (lf 7583703087)) (lf 6510321749) (lf 3277089)) (node (node (lf 1433735) (lf 136354877866086) (lf 1433735) (lf 1433735)) (node (lf 8338874188302428700867) (lf 936849886958714892) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 15504007331) (lf 3375461)) (node (node (lf 48930482233367) (lf 1117012562409111616) (lf 48930482233367) (lf 48930482233367)) (node (lf 114912724082829) (lf 891795195497594902) (lf 114912724082829) (lf 114912724082829)) (lf 69826572574799) (lf 15033171979)) (node (node (lf 123705863954585) (lf 8855446078252865290324) (lf 123705863954585) (lf 123705863954585)) (node (lf 51133264076869) (lf 882809992917844030) (lf 51133264076869) (lf 51133264076869)) (lf 17114783975) (lf 1144039658134208523))) (node (node (node (lf 10000375941) (lf 16643981376) (lf 10000375941) (lf 10000375941)) (node (lf 12819308695) (lf 9150666053121420951658) (lf 12819308695) (lf 12819308695)) (lf 105785658228184424664121374) (lf 3309887)) (node (node (lf 9731940489) (lf 963886874261880890) (lf 9731940489) (lf 9731940489)) (node (lf 15369674949) (lf 7674701299961603538964) (lf 15369674949) (lf 15369674949)) (lf 13208400242012121219110) (lf 3482023)) (node (node (lf 828746454143238280) (lf 1117024657037197376) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 7449731143) (lf 738678305724858400) (lf 7449731143) (lf 7449731143)) (lf 131407411994831) (lf 119856096297018)) (node (node (lf 15235113123) (lf 9372026969911710318676) (lf 15235113123) (lf 15235113123)) (node (lf 52232775720983) (lf 8191291221909447508030) (lf 52232775720983) (lf 52232775720983)) (lf 1007725) (lf 131951596797976))) (node (node (node (lf 10268778629) (lf 126458065109076) (lf 10268778629) (lf 10268778629)) (node (lf 11585104751532957909034) (lf 6124994647185017716744) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 9371954918371161194702) (lf 3195211)) (node (node (lf 14161191059) (lf 1026943867054456890) (lf 14161191059) (lf 14161191059)) (node (lf 1630345) (lf 720658409657204758) (lf 1630345) (lf 1630345)) (lf 1892581) (lf 3441021)) (node (node (lf 1279072873453092876) (lf 8412697194487219961932) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 14027448525) (lf 1071944679627096096) (lf 14027448525) (lf 14027448525)) (lf 1657386792527724592) (lf 981901276328181844)) (node (node (lf 1333091880531165192) (lf 9371972927815693402198) (lf 1333091880531165192) (lf 1333091880531165192)) (lf 53332287348821) (lf 1148553160883421374) (lf 7896161310237346398232)))) (node (node (node (node (lf 548883) (lf 9150611964845915668504) (lf 548883) (lf 548883)) (node (lf 11879702699) (lf 8855491117547673960538) (lf 11879702699) (lf 11879702699)) (lf 122610245066907) (lf 3227925)) (node (node (lf 647185) (lf 125359358771296) (lf 647185) (lf 647185)) (node (lf 5033730115) (lf 666609716570521612) (lf 5033730115) (lf 5033730115)) (lf 123709957996704) (lf 3473755)) (node (node (lf 10256777031044749778950) (lf 1053958868151468096) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 8634004080183119200394) (lf 891813891356016662) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 129207784521898) (lf 1116976279800709144)) (node (node (lf 14966579351) (lf 9150548947436481200212) (lf 14966579351) (lf 14966579351)) (node (lf 6107619411) (lf 1071950177185234986) (lf 6107619411) (lf 6107619411)) (lf 991349) (lf 1144031962425442390))) (node (node (node (lf 1409359877) (lf 15704342586) (lf 1409359877) (lf 1409359877)) (node (lf 7583703057) (lf 9150666047623862812768) (lf 7583703057) (lf 7583703057)) (lf 761941) (lf 3408169)) (node (node (lf 1695919) (lf 139653681234026) (lf 1695919) (lf 1695919)) (node (lf 11953868503918561476612) (lf 675621313871790100) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 1876069) (lf 3506533)) (node (node (lf 48929945329673) (lf 1053965465221333056) (lf 48929945329673) (lf 48929945329673)) (node (lf 936861435992506508) (lf 999881586957287446) (lf 936861435992506508) (lf 936861435992506508)) (lf 69826438291535) (lf 15435874315)) (node (node (lf 123156108132504) (lf 8634103163766457532500) (lf 123156108132504) (lf 123156108132504)) (node (lf 102762974726248130400632852) (lf 1071961177267748926) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2023655) (lf 1080992562489983082))) (node (node (node (lf 13221666949) (lf 119860458373196) (lf 13221666949) (lf 13221666949)) (node (lf 16577454231) (lf 101166210834470) (lf 16577454231) (lf 16577454231)) (lf 123710025195727) (lf 3440961)) (node (node (lf 10805715081) (lf 1035944469373550650) (lf 10805715081) (lf 10805715081)) (node (lf 1630279) (lf 8781587009179482718228) (lf 1630279) (lf 1630279)) (lf 16577847527) (lf 3375481)) (node (node (lf 86871821664394) (lf 8412670172889455689804) (lf 86871821664394) (lf 86871821664394)) (node (lf 16040730831) (lf 747685504979615776) (lf 16040730831) (lf 16040730831)) (lf 140203773452495) (lf 131950724382778)) (node (node (lf 15369281669) (lf 8486484176279750525014) (lf 15369281669) (lf 15369281669)) (node (lf 103367511405016791359471638) (lf 8191291225207982391364) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 2089087) (lf 963853888912883736))) (node (node (node (lf 106507) (lf 139652204838996) (lf 106507) (lf 106507)) (node (lf 35738356244511) (lf 6051252706886319079432) (lf 35738356244511) (lf 35738356244511)) (lf 9371954918370892693662) (lf 3211601)) (node (node (lf 945840594210685075) (lf 1144039658134208570) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 114362498449544) (lf 738672808166719510) (lf 114362498449544) (lf 114362498449544)) (lf 2040037) (lf 3359103)) (node (node (lf 4228128799) (lf 8412724216084984234060) (lf 4228128799) (lf 4228128799)) (node (lf 16174948559) (lf 792723700276658212) (lf 16174948559) (lf 16174948559)) (lf 132507124760752) (lf 1026937269984591883)) (node (node (lf 58827831894059) (lf 9150639020528540401750) (lf 58827831894059) (lf 58827831894059)) (lf 53332287348761) (lf 3178761) (lf 9150539907251877609496)))) (node (node (node (node (lf 1335429) (lf 8855491081263790243864) (lf 1335429) (lf 1335429)) (node (lf 11745452199) (lf 9372026973210245202010) (lf 11745452199) (lf 11745452199)) (lf 122060489244826) (lf 3277079)) (node (node (lf 1187975) (lf 139653010145376) (lf 1187975) (lf 1187975)) (node (lf 13624713411) (lf 828750301761896460) (lf 13624713411) (lf 13624713411)) (lf 7181475939) (lf 3244383)) (node (node (lf 14429642899) (lf 1008923970718318656) (lf 14429642899) (lf 14429642899)) (node (lf 44535388921925) (lf 7231979443291280621590) (lf 44535388921925) (lf 44535388921925)) (lf 7584194661) (lf 1105984)) (node (node (lf 4362346527) (lf 8486484175180238897236) (lf 4362346527) (lf 4362346527)) (node (lf 14295916691) (lf 101166881636400) (lf 14295916691) (lf 14295916691)) (lf 8523817079) (lf 1026940571136852058))) (node (node (node (lf 2483134469) (lf 13690830912) (lf 2483134469) (lf 2483134469)) (node (lf 16107577488) (lf 9150639028225121796196) (lf 16107577488) (lf 16107577488)) (lf 69825498701915) (lf 3244331)) (node (node (lf 3288473613) (lf 125351036977210) (lf 3288473613) (lf 3288473613)) (node (lf 13758931139) (lf 828750302298767380) (lf 13758931139) (lf 13758931139)) (lf 15369789637) (lf 3441003)) (node (node (lf 10330573015638421438472) (lf 1035953265466703936) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 5436465227) (lf 7010483408616565243930) (lf 5436465227) (lf 5436465227)) (lf 110621361574202983892762670) (lf 16107233392)) (node (node (lf 1335331) (lf 8634112170965712289876) (lf 1335331) (lf 1335331)) (node (lf 117112149942421) (lf 936857586492899398) (lf 117112149942421) (lf 117112149942421)) (lf 206716307161204) (lf 10201022488))) (node (node (node (lf 581639) (lf 128656551526476) (lf 581639) (lf 581639)) (node (lf 135252682408086) (lf 96765278355504) (lf 135252682408086) (lf 135252682408086)) (lf 140202833862871) (lf 3195205)) (node (node (lf 14027071633) (lf 1144030862041055290) (lf 14027071633) (lf 14027071633)) (node (lf 14430036163) (lf 7674539171474529533974) (lf 14430036163) (lf 14430036163)) (lf 15503777959) (lf 3473785)) (node (node (lf 981871590588432522) (lf 9150539935839179931724) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 14966972615) (lf 101165807894560) (lf 14966972615) (lf 14966972615)) (lf 8855513644349823500462) (lf 131948912050187)) (node (node (lf 15503515811) (lf 8412724221582542372950) (lf 15503515811) (lf 15503515811)) (node (lf 135804653068487) (lf 8781587036667273412678) (lf 135804653068487) (lf 135804653068487)) (lf 14093884496544902398014) (lf 1143997876692058136))) (node (node (node (lf 1155211) (lf 126458199326806) (lf 1155211) (lf 1155211)) (node (lf 11732417495893935505438) (lf 720650713075810312) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 53332690018385) (lf 3375445)) (node (node (lf 10268876947) (lf 1080992560946430010) (lf 10268876947) (lf 10268876947)) (node (lf 58829979639883) (lf 7010528442413815775254) (lf 58829979639883) (lf 58829979639883)) (lf 61030076604459) (lf 3473791)) (node (node (lf 6375596059) (lf 8855473095452583051340) (lf 6375596059) (lf 6375596059)) (node (lf 132506252353741) (lf 792724799788285990) (lf 132506252353741) (lf 132506252353741)) (lf 974947) (lf 1053958870366240852)) (node (node (lf 95668988559498) (lf 9372062999808240975958) (lf 95668988559498) (lf 95668988559498)) (lf 66526426865689) (lf 3326217) (lf 9150548914451132366872)))) (node (node (node (node (lf 1204363) (lf 9372026936926361485336) (lf 1204363) (lf 1204363)) (node (lf 16040452263) (lf 8855464099248444571744) (lf 16040452263) (lf 16040452263)) (lf 6510321755) (lf 3490077)) (node (node (lf 1302667) (lf 136354743648356) (lf 1302667) (lf 1302667)) (node (lf 14161600707) (lf 7231916387398939181068) (lf 14161600707) (lf 14161600707)) (lf 15369789635) (lf 3408225)) (node (node (lf 18143619768341) (lf 1117010363385823296) (lf 18143619768341) (lf 18143619768341)) (node (lf 59928551710733) (lf 8191210135125922136086) (lf 59928551710733) (lf 59928551710733)) (lf 62129856929895) (lf 14227767307)) (node (node (lf 4362346513) (lf 9371927890719907987540) (lf 4362346513) (lf 4362346513)) (node (lf 14698569923) (lf 8781532981377116962864) (lf 14698569923) (lf 14698569923)) (lf 8523800663) (lf 1117015862219309152))) (node (node (node (lf 9463472261) (lf 15033172032) (lf 9463472261) (lf 9463472261)) (node (lf 12416491669) (lf 9150639029324633423974) (lf 12416491669) (lf 12416491669)) (lf 69825364418639) (lf 3391803)) (node (node (lf 5435957257) (lf 1026932871938015290) (lf 5435957257) (lf 5435957257)) (node (lf 125908377182403) (lf 828753600833699860) (lf 125908377182403) (lf 125908377182403)) (lf 125909249589412) (lf 3285391)) (node (node (lf 88520954912905) (lf 1053968763756265536) (lf 88520954912905) (lf 88520954912905)) (node (lf 5302214727) (lf 8191210137324945391642) (lf 5302214727) (lf 5302214727)) (lf 140203907735783) (lf 16644137080)) (node (node (lf 11476967587) (lf 8855491114249139077204) (lf 11476967587) (lf 11476967587)) (node (lf 117112082825364) (lf 1071971072872398928) (lf 117112082825364) (lf 117112082825364)) (lf 1040507) (lf 117657945423896))) (node (node (node (lf 1630343) (lf 117661971955796) (lf 1630343) (lf 1630343)) (node (lf 2039993) (lf 5903624711100845686792) (lf 2039993) (lf 2039993)) (lf 140202699612375) (lf 3227975)) (node (node (lf 1812111379) (lf 1117010363385823290) (lf 1812111379) (lf 1812111379)) (node (lf 1630405) (lf 7010483406417541988374) (lf 1630405) (lf 1630405)) (lf 135805726941351) (lf 3219847)) (node (node (lf 2214764557) (lf 8634040108973627719756) (lf 2214764557) (lf 2214764557)) (node (lf 62128917192781) (lf 8191210140623480274976) (lf 62128917192781) (lf 62128917192781)) (lf 1974385) (lf 1008918476045942860)) (node (node (lf 2617548809) (lf 9150593984532266614870) (lf 2617548809) (lf 2617548809)) (lf 999917328870719638) (lf 140204243271902) (lf 8412634115505134338072))) (node (node (node (lf 9887797105876965343236) (lf 139652339056726) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 139650795946142) (lf 747672310840082440) (lf 139650795946142) (lf 139650795946142)) (lf 53332287299617) (lf 3490133)) (node (node (lf 117108257235077) (lf 1144050653250650170) (lf 117108257235077) (lf 117108257235077)) (node (lf 113813212455107) (lf 828759098526138390) (lf 113813212455107) (lf 113813212455107)) (lf 109412288167125515646877738) (lf 10200743947)) (node (node (lf 10805829787) (lf 9150639015030982262860) (lf 10805829787) (lf 10805829787)) (node (lf 15101206673) (lf 909828290939273254) (lf 15101206673) (lf 15101206673)) (lf 1007699) (lf 981902375571374166)) (node (node (lf 1433647) (lf 8855446081551400173658) (lf 1433647) (lf 1433647)) (lf 12691900407449987498008) (lf 3326221) (lf 9150566928849641881624))))) (node (node (node (node (node (lf 548869) (lf 9371954879332323426328) (lf 548869) (lf 548869)) (node (lf 7449468971) (lf 9371972930014716657754) (lf 7449468971) (lf 7449468971)) (lf 104576584825608357357961242) (lf 3293455)) (node (node (lf 112159649513604) (lf 131956025983066) (lf 112159649513604) (lf 112159649513604)) (node (lf 175926222913568) (lf 101164197281800) (lf 175926222913568) (lf 175926222913568)) (lf 15101313232) (lf 3277145)) (node (node (lf 10256524826167014998022) (lf 1008922871206674496) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 129207314800843) (lf 8191147084731138834454) (lf 129207314800843) (lf 129207314800843)) (lf 130857656139978) (lf 1026904287253135384)) (node (node (lf 12819095707) (lf 8486466160781729382484) (lf 12819095707) (lf 12819095707)) (node (lf 5839167571) (lf 936849888971980842) (lf 5839167571) (lf 5839167571)) (lf 2023635) (lf 1053959969877868630))) (node (node (node (lf 1597603) (lf 14630469690) (lf 1597603) (lf 1597603)) (node (lf 62126769446959) (lf 9371981940512506298464) (lf 62126769446959) (lf 62126769446959)) (lf 6510321741) (lf 3293473)) (node (node (lf 1695879) (lf 139653412798566) (lf 1695879) (lf 1695879)) (node (lf 1613893) (lf 5903633724897170210836) (lf 1613893) (lf 1613893)) (lf 15772442819) (lf 3391845)) (node (node (lf 48929945346057) (lf 1144034160575987776) (lf 48929945346057) (lf 48929945346057)) (node (lf 112713566560397) (lf 936831191771381782) (lf 112713566560397) (lf 112713566560397)) (lf 69826572574767) (lf 15301640199)) (node (node (lf 123705863905425) (lf 9150593983432754987092) (lf 123705863905425) (lf 123705863905425)) (node (lf 51133264076821) (lf 891817192172601406) (lf 51133264076821) (lf 51133264076821)) (lf 17114783959) (lf 1080990363466727526))) (node (node (node (lf 11074117765) (lf 17046683712) (lf 11074117765) (lf 11074117765)) (node (lf 12416508055) (lf 9372063010803357253738) (lf 12416508055) (lf 12416508055)) (lf 105785658228184424395685918) (lf 3326271)) (node (node (lf 10805715085) (lf 981901273039798330) (lf 10805715085) (lf 10805715085)) (node (lf 14295801989) (lf 8781505944386189901844) (lf 14295801989) (lf 14295801989)) (lf 16040911075) (lf 3506545)) (node (node (lf 828750302635278472) (lf 1144050653250650176) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 7449862223) (lf 6494001599448057430048) (lf 7449862223) (lf 7449862223)) (lf 131407411994799) (lf 128649974464523)) (node (node (lf 1017906985415508131) (lf 9372062998708729348180) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 48934106488855) (lf 999903577189843006) (lf 48934106488855) (lf 48934106488855)) (lf 1007709) (lf 136349643374616))) (node (node (node (lf 10268844169) (lf 128657088397396) (lf 10268844169) (lf 10268844169)) (node (lf 11585104751532957909018) (lf 6493929528659879837704) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 8265145767599913156766) (lf 3244363)) (node (node (lf 10403111059) (lf 1117015860944044090) (lf 10403111059) (lf 10403111059)) (node (lf 1712325) (lf 8191075027137100775446) (lf 1712325) (lf 1712325)) (lf 1974503) (lf 3473789)) (node (node (lf 1302559) (lf 8486484170782192386124) (lf 1302559) (lf 1302559)) (node (lf 123709085573325) (lf 828753601907441700) (lf 123709085573325) (lf 123709085573325)) (lf 16175194321) (lf 1008922871206674443)) (node (node (lf 162730271342600) (lf 9150621006130030886998) (lf 162730271342600) (lf 162730271342600)) (lf 66526426882133) (lf 3449251) (lf 8265096191712208519192)))) (node (node (node (node (lf 548899) (lf 9371972893730832941080) (lf 548899) (lf 548899)) (node (lf 11879702695) (lf 9150639022727563657306) (lf 11879702695) (lf 11879702695)) (lf 122610245001371) (lf 3162391)) (node (node (lf 385055) (lf 128657893703776) (lf 385055) (lf 385055)) (node (lf 5033746499) (lf 828747003226963980) (lf 5033746499) (lf 5033746499)) (lf 15101198496) (lf 3490139)) (node (node (lf 10268893331) (lf 1117009263874179136) (lf 10268893331) (lf 10268893331)) (node (lf 8634058124478226456714) (lf 936849887629803542) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 7584194667) (lf 1143997876691730443)) (node (node (lf 14966841503) (lf 9371909876321398472788) (lf 14966841503) (lf 14966841503)) (node (lf 14430150867) (lf 855785096081817648) (lf 14430150867) (lf 14430150867)) (lf 958565) (lf 1008926169741606919))) (node (node (node (lf 2483101701) (lf 16107044922) (lf 2483101701) (lf 2483101701)) (node (lf 11879694480) (lf 9372026976508780085344) (lf 11879694480) (lf 11879694480)) (lf 761933) (lf 3457321)) (node (node (lf 7600842271574581133446) (lf 136355548954736) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11953940561512599404548) (lf 828747003763834900) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 13134604257418382426180) (lf 3457383)) (node (node (lf 48930482233353) (lf 1080987063388209216) (lf 48930482233353) (lf 48930482233353)) (node (lf 114362968260748) (lf 1071939182068957206) (lf 114362968260748) (lf 114362968260748)) (lf 69826438291503) (lf 15436177510)) (node (node (lf 123156108132496) (lf 8855464092651374805076) (lf 123156108132496) (lf 123156108132496)) (node (lf 102762974708232082422267924) (lf 891820490707484740) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 2023639) (lf 1080992562758418538))) (node (node (node (lf 13221798021) (lf 123158993305676) (lf 13221798021) (lf 13221798021)) (node (lf 16577257623) (lf 101166881873968) (lf 16577257623) (lf 16577257623)) (lf 140202833862875) (lf 3522881)) (node (node (lf 11879456905) (lf 1053958868151468090) (lf 11879456905) (lf 11879456905)) (node (lf 12027664488512300269574) (lf 1071938082557329428) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 16040911047) (lf 3408249)) (node (node (lf 981871590588432522) (lf 8486457149184428113996) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 13893198023) (lf 792721501253402656) (lf 13893198023) (lf 13893198023)) (lf 140203773452463) (lf 136348770959418)) (node (node (lf 125355399856260) (lf 8634058128869695373398) (lf 125355399856260) (lf 125355399856260)) (node (lf 122609976631495) (lf 8781587035567761784900) (lf 122609976631495) (lf 122609976631495)) (lf 69826438225983) (lf 1026904284635594776))) (node (node (node (lf 221195) (lf 119861129461846) (lf 221195) (lf 221195)) (node (lf 69823350956091) (lf 6125039683181291503624) (lf 69823350956091) (lf 69823350956091)) (lf 9371950412022486253726) (lf 3244369)) (node (node (lf 1220629) (lf 1053968763756265530) (lf 1220629) (lf 1220629)) (node (lf 1663051) (lf 6494001593950499291158) (lf 1663051) (lf 1663051)) (lf 2040049) (lf 3383707)) (node (node (lf 6375612447) (lf 8486511192379956658252) (lf 6375612447) (lf 6375612447)) (node (lf 15101206733) (lf 936849888569327652) (lf 15101206733) (lf 15101206733)) (lf 974965) (lf 1035944469373550599)) (node (node (lf 10994520702000933650442) (lf 9371999949413457674326) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 66526426882073) (lf 3211529) (lf 8043744270026546003992)))) (node (node (node (node (lf 1597573) (lf 9150638986443679940632) (lf 1597573) (lf 1597573)) (node (lf 12819226795) (lf 9372063002007264231514) (lf 12819226795) (lf 12819226795)) (lf 122060489179290) (lf 3326231)) (node (node (lf 1302673) (lf 126459138850916) (lf 1302673) (lf 1302673)) (node (lf 14161584323) (lf 720652912099065868) (lf 14161584323) (lf 14161584323)) (lf 7181492323) (lf 3277151)) (node (node (lf 14429708439) (lf 1026938369496236096) (lf 14429708439) (lf 14429708439)) (node (lf 51132727140427) (lf 7453340372176197894166) (lf 51132727140427) (lf 51132727140427)) (lf 7584194637) (lf 524299)) (node (node (lf 2214797329) (lf 8634058127770183745620) (lf 2214797329) (lf 2214797329)) (node (lf 14698602707) (lf 1071957878195994672) (lf 14698602707) (lf 14698602707)) (lf 8121147495) (lf 1117012563684425818))) (node (node (node (lf 4630618117) (lf 14227767360) (lf 4630618117) (lf 4630618117)) (node (lf 3959840803) (lf 9371999957110039068772) (lf 3959840803) (lf 3959840803)) (lf 69825498701911) (lf 3260715)) (node (node (lf 5435957261) (lf 128649974513722) (lf 5435957261) (lf 5435957261)) (node (lf 14295802051) (lf 7674566191972782178324) (lf 14295802051) (lf 14295802051)) (lf 15369789605) (lf 3457387)) (node (node (lf 88520954929301) (lf 1053967664244621376) (lf 88520954929301) (lf 88520954929301)) (node (lf 5436465223) (lf 720660608680460314) (lf 5436465223) (lf 5436465223)) (lf 140203907735787) (lf 16107266160)) (node (node (lf 2885984291) (lf 8855473099850629562452) (lf 2885984291) (lf 2885984291)) (node (lf 14295908548) (lf 936859785516154954) (lf 14295908548) (lf 14295908548)) (lf 1693419988264583256) (lf 10201071640))) (node (node (node (lf 1122439) (lf 131955086458956) (lf 1122439) (lf 1122439)) (node (lf 135252279607446) (lf 114357464399952) (lf 135252279607446) (lf 135252279607446)) (lf 123710025162911) (lf 3227973)) (node (node (lf 14027202705) (lf 1008923970718318650) (lf 14027202705) (lf 14027202705)) (node (lf 15503909063) (lf 8191048005539336503318) (lf 15503909063) (lf 15503909063)) (lf 131407143526599) (lf 3506553)) (node (node (lf 2214813717) (lf 9371900864724097204300) (lf 2214813717) (lf 2214813717)) (node (lf 16040714439) (lf 999900283084193824) (lf 16040714439) (lf 16040714439)) (lf 9372026984762365821102) (lf 136348770959424)) (node (node (lf 15503581351) (lf 8486511197877514797142) (lf 15503581351) (lf 15503581351)) (node (lf 122609976533143) (lf 1071965570348023878) (lf 122609976533143) (lf 122609976533143)) (lf 14093884496544365527102) (lf 7896125281440327368728))) (node (node (node (lf 1269899) (lf 128657222615126) (lf 1269899) (lf 1269899)) (node (lf 11732696719620923834398) (lf 828752500516749320) (lf 11732696719620923834398) (lf 11732696719620923834398)) (lf 53332690018337) (lf 3391829)) (node (node (lf 117108257235091) (lf 1117021358502264890) (lf 117108257235091) (lf 117108257235091)) (node (lf 99739700883462732043010058) (lf 7674611229068567592982) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 109412288176133265261609034) (lf 3506559)) (node (node (lf 4228112407) (lf 9150621000632472748108) (lf 4228112407) (lf 4228112407)) (node (lf 123709085556881) (lf 855785095410728998) (lf 123709085556881) (lf 123709085556881)) (lf 974931) (lf 1080980468130512980)) (node (node (lf 1053937981793255562) (lf 8412724223781565628506) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 66526963769369) (lf 3178765) (lf 9371909843336049639448)))) (node (node (node (node (lf 1335435) (lf 524346) (lf 1335435) (lf 1335435)) (node (lf 16040583343) (lf 9150612004428334268512) (lf 16040583343) (lf 16040583343)) (lf 6241869909) (lf 3522845)) (node (node (lf 1433739) (lf 139653278580836) (lf 1433739) (lf 1433739)) (node (lf 15235342531) (lf 882806691430170636) (lf 15235342531) (lf 15235342531)) (lf 15369789603) (lf 3440993)) (node (node (lf 13745439023113) (lf 1144031961552699456) (lf 13745439023113) (lf 13745439023113)) (node (lf 44535388872717) (lf 8781505945485701529622) (lf 44535388872717) (lf 44535388872717)) (lf 69826572574827) (lf 14228217940)) (node (node (lf 6510092321) (lf 8412724220483030745172) (lf 6510092321) (lf 6510092321)) (node (lf 14698569875) (lf 8781541988576371720240) (lf 14698569875) (lf 14698569875)) (lf 7986798679) (lf 1144037459110920203))) (node (node (node (lf 10000343173) (lf 15301640256) (lf 10000343173) (lf 10000343173)) (node (lf 1351829) (lf 9371999958209550696550) (lf 1351829) (lf 1351829)) (lf 69825364418591) (lf 3506491)) (node (node (lf 3288604689) (lf 1053954470104891450) (lf 3288604689) (lf 3288604689)) (node (lf 14295867589) (lf 7010555462912068419604) (lf 14295867589) (lf 14295867589)) (lf 1892455) (lf 3342703)) (node (node (lf 101715094446217) (lf 1117019159478976576) (lf 101715094446217) (lf 101715094446217)) (node (lf 6375989323) (lf 6125057710773940551712) (lf 6375989323) (lf 6375989323)) (lf 140203907735759) (lf 17046683655)) (node (node (lf 15235063971) (lf 9150639019429028773972) (lf 15235063971) (lf 15235063971)) (node (lf 14295793812) (lf 8781532989073698357310) (lf 14295793812) (lf 14295793812)) (lf 1007723) (lf 123155503644696))) (node (node (node (lf 1122313) (lf 119860995244116) (lf 1122313) (lf 1122313)) (node (lf 16711622809) (lf 666607517547266056) (lf 16711622809) (lf 16711622809)) (lf 140202699612367) (lf 3260743)) (node (node (lf 1812127763) (lf 1026940568519524410) (lf 1812127763) (lf 1812127763)) (node (lf 13356277897) (lf 7231844335302459260950) (lf 13356277897) (lf 13356277897)) (lf 131407143297191) (lf 3375485)) (node (node (lf 6241296397) (lf 8855401037858544992332) (lf 6241296397) (lf 6241296397)) (node (lf 12396644407632502292496) (lf 7674728328156437577760) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 62129856716849) (lf 963886874261880839)) (node (node (lf 3288653833) (lf 8634103164865969160278) (lf 3288653833) (lf 3288653833)) (lf 1108007568553951382) (lf 140204243271870) (lf 8633995044390051610648))) (node (node (node (lf 112709673787525) (lf 123159932829786) (lf 112709673787525) (lf 112709673787525)) (node (lf 35738356162593) (lf 828759097586614280) (lf 35738356162593) (lf 35738356162593)) (lf 12986944728738600517712) (lf 3539285)) (node (node (lf 14295441557) (lf 1026932871938015296) (lf 14295441557) (lf 14295441557)) (node (lf 120410416455883) (lf 7010555464011580047382) (lf 120410416455883) (lf 120410416455883)) (lf 109412288176132714901618730) (lf 10201686040)) (node (node (lf 10805829783) (lf 9150666036628746534988) (lf 10805829783) (lf 10805829783)) (node (lf 16174948497) (lf 936849888703545382) (lf 16174948497) (lf 16174948497)) (lf 811091) (lf 981902375839809622)) (node (node (lf 3288719403) (lf 9150593986731289870426) (lf 3288719403) (lf 3288719403)) (lf 1794139) (lf 3162383) (lf 9371927857734559154200))))))
set_option maxRecDepth 524288 in
private def p22124 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x327a35ec06d19411aee2de8c4880c7014403144ff8b7e13fa27dc5bf09f513f62df84fc89f316fc27c44f78b7e13da202c5c1080901f6036807c83e301c40f842d180aa0b4217cc07305f10b3e02a82ce85a70154169410980a60422085c05302150436029810c820f014c08342f780e60bda1d7c591075d0ece2c883b2876316441d843ad8b220eb22dac58d0b6917462de85d084cb170c13244098b821022203c5c1080d09a62e1826884cf170c13345b98b1a16e21d5c5910755174e2de85d28baf16f42eb41f380e207ca259c58f096512be2c784ae8963163c258406980b201a2354c6d30d511a8e37186e08d0b1b2c342460d8d9618322ffc6db0bfd198e36d86ba8ca31b6c331464f8ca2193a320c6510c81187e328861e8d431a8c350468f8d461a3a33ec6a30cf91876351861c8d6f1b1435b46af8d8a1aba355c6c50d551ac637786b08c93192435f469b8c921a6a339c6490ce51a5e35e86968d0f1af434346258d7a189232ac6dd0ca9172e37585ca8dd31ba42e546e18dc2172a36fc6df0b951b9e37385ca8dcb1b942e54cbf818a00f462b4c8b8b82322a2eac5bd0ba931d602b8c74984701e46114c1f80f2307a185c07b0615021e03a8086861b01ec18641d980b607620fac07903e907de03c81f683f301e40fc4bf580f22fd2041c0750105021603a80848233016408c414f80ee053a0a6c0770299054e03b8152997b087c6394cbb894e00a265cc17f0351020603a8080981b12146064cb7808e32d603a80c701010b6602e82d89967060c2374cb1872e106234cc5370bc5191634c8644995f21fc21b886e8cd319243344069807e01a2656c025059532ae0dd81ce97ef0b5c1f0460580f22fda048c6050121050602081409953035c1a580ae8bef17dc03e4ca78276016408c801318e901a609c8068994b19642f64ca38cb6199636e8664861f01ec1874c5f8122317c084431180f60c42311c62303453286015807c993f01441684c9d8cd60d82304c6090121326e11e825499330144091810885f713d417d4c8f88f2323a364c5f10cdd17fe2ff80908b071b8c3648582992f096c12a4c9580a200c40314c9388f20d8a648c5cf04ed190e35e864298a7024462981a28c731a6431c41fb80f207ea32bc6cb0cad198632486608bef17dc04846018c020242234c09108d20d7a647c09106c611a623485fe991b17c42fd4c8b883a0e342198406991310cc51041ef80e207ba0f1c1e30c5e1b5263cc58d18f1321e13782808c7b1b8c31e4c858ce619242fe4c83819208ba636c075019231b2640c6d10c9931fe2da8c7d8b961b3c37186e08c5f1b143174c63812e028c63145b78b1a0e241fa841f0b6d17ae2f5867c98f71a7c2404c798b2a16d2378c6f10d171b8c34546d18da61b42303c607012119de37186768bab167421b85d498ef031c62d46ed8dde1bb461a4c75819a04ec0344c73869a02ba638c0c518d1312e04b809d1895315606681a88c6707c40488c550c6518c636d86308c47188c2f8c6cb0be118ee377863a8bf31b742fc4c6f8baa2fe62e58bf90dd931b6023808098d71b7431945f78bfe1b6c2fb4c6980ea00f40404c678a3e228a301c60301211976365865c98cb0d442374c63807e01a2630c07b069202ba62ecc5d0121184e365861298bf184c365860298bb1814269810698b701d4625460f8db6183a626c091189a17b262cc8a90a42228262bc05700d107ee0de81fa8cb31b6c32c4c558dba1802629cc4d0c41054603b815098a3025c117460b8dba182a627c079189d305603d8c148d671b8c3594c4f842e07e20aac07701ce0552626c6db0bfd312e02280808d87016c10d81bb03b117a62f486c2989316542e98be797ce16ca623c2c5076d31161ad832a988701dc0aa4c4186aa11ba5f4c59517d130fe29e85de987b0afc1db4c3b8386162a2dbc3ad0cfa16dc2f5c5eb0dad30e6214819b090130de089825682c3052c0b04c358b2a30b22f3c6d10bce19341404c338b4609742dd4c31982e00a2617c22b113530b62de85d48c37186c33cc6d30cf118662f586188d131bbc3444c2b8d121bbc3664c2981a608ba340c6ef0d01309e2c58c25804600942554c23842e07d2610c30506551a7e36886d30d3d307e0de81f487c70a6c1f14c1d80f60d3c14d831088d7302c23583e08003001c0028001066e0f1c16781090c2b197c269c6bd0c29132626484d30b1511ae0c18c0b0b4e11aa053c0a1014e00a260dc58f096630662e586a90da61b9260bc1bf0b1530561a88310982703340bf813b035130461ac80ae981f03941d04c0d8696302e0c18466981303340bf813b035505060668057028201a2349c6db0d2506ce09b80e1020506b60d980970359301e2d085ba980b02a40d74c0386be1964234c6db0cd50f8e03d834f06150f761f1858707b9119623480ab08c930062e582810dc21b8c3254bff839a072c0144bfd88421704179851317f710142e5868917f31bbc36f4bf7843207e25fac1c103e92fce2c685b509622fc636786a78dc61a9a5f7c587030a061c12a4bed8b821084179840897d70dac1be80ae97d316d42e98be78d9a2f9637786ec97c716342cc83ef0b6d097e12f85ba829f03ac0a74be197c226941f389da97c30fac1f8898a97bf0e4c1ca802897bb10742e08433071a10122d9c58d0b65) (ReplayFast.packedGroup 6 0x4945344a0d814a028c02d805904fa0942504c2810df3193c37c497b83be07745b5497580b6016412b47af8be6197c167800700c51eb62c481c68037005c00d8021004e1ea65ef83ba8ccf0cd418a82f7055a195c333455b813602642ed855a8f4f0c9c3a6c29506151cde2d485de8c0f014c0bc86068e6b0a8c2c5463f826e046218ec40f07c5058e69685b880bb375466e8be908aa087c0b1874d04f6121c02e8bea82c7375466e8be9043e165c39b87a90e6a09ec3d38a3b0a9202bc6ef8a091bc609ac22a85790aee15cc2c6814b04ce18fc320861d0d1e172c20482ef02c60c744ba47379baa33745f4873504f6377c6f1826b0af215dc2b9858d0a9a150c506814b04ce18fc320861d0d1e172c20482ef19ba2fa410f87ad0f5e02bc22a816312f60c761bb848b1a220cba0b1c31d02c51cd66ea8be90b2e1cd42a688a28e6b1cdc2c98dd519ba11545f4821f1bbe13cc13d85551bce16346f1851b0e6a221c6ec88568e6b37a41bb8735015d37a6245832f0e6a34426f3c311094637961cc858a9bc737542c98d1d1bb6377e6ea8593072e11546ef8d6a9bc3162c280c3530a020a8c1864ddf88aa377668183de9a3b1154243838f1a3a0f6a6edc423085a26626ecc5730aea0bcc2898dd78dce1adc27b4dd58b3221e2346c6b70d19374e08c82589ba3016c0ec801f015d373e36786a7095d373629e8dcb8b4a17726e4c5970b65371e1c78dc58b5e162a6e1c495095d370618283309b7f16bc1ed4dbd883a10d42024dbb8a3a125c27b4cad802632b26dcc049010d36b621680f11b5930fe2d28c3e9b6f0dbc2474ab580f601d46db4aaf8cfa0eaa544cab5155e05645444db786de0cba395c07b00f21464289872b19921cc25fbc5ab17ed36d603d807506ea0cba63fc58d18fd36ce24a84b09b6301ec03b844f082d36be1c483ac9b5701ec03b8daa9b5b0e1c1f483ac9b570e4420c44c7898e162a6d4c6e70bd215826d3c6e71b4b1aac2574bf997f2174a20dc07b00ee0e5c22e841a9b4701ec03c8cd89b431cc428787369b3f10d42034cb180f601dc6584c8d8056018c64686bc9b3b1d741f887589b371d941f887929b3317ac1d64d978bd21b9a69fcd3f0dc92ac62c685b30d9e2a4635386a30af612c2545ca8b156205745484a8b82ae05645454a9782b62a5a6cac215038207626c9c20f1b1d36460e2858a9b1f06ec0ec4bd1852e0e3c27282ca96c701cc19f85fe96c32d8423a847d16c52d865e8847916c136362cd85d29b1706040574d8981a6060c0574d87841a307a6c2c0251ae62f7c0814d838a2a35ba376c6ed0d9936065f885b485ab0b54014405d80b201726bfc5631afb17a436a4d079a0e0b3a378c6f1080d017602e83dc9af7100c17b4d798d421ba26bbc079042e02ba6bac3a907f1317e0298c5e9ae7128c11ac5ad0b1506de0ff81b703e108c611a8099046135c629085629adf124c2584d6d8b2a16da6b5c397082935a615f83be9acf0e4461e4d6587220eda2ddc23b0b75358e35486b49ac31b9c2f485649abf19f43744d5d886a10742404d5b87220ee26acc30519fd13f628884fc9aaf19dc35384af0afe0eaa27dc50f09f509a613782689a9f165424d83050826353c2834d558b5e09526a9c2c5077d35461bd848e9a9f146c21885d09a9b0e3c1dc4d4b859212f26a4c0e30299351e1ba848e9a8b16bc089825489f7147c27d4d43860a104a6a0c61d0dd134fe33c83ac9a7b16542d94d3b842e09f269cc6550cd934de24f849d005134d61c884129a6701cc038850f09f5058e0b18191091134c60c3814c9a2b107c68a4d2f8a8202ba696cc81050534ae1ba84869a530dec2434d278322122a692c21f0aa9348e1f38d1a9a430a9c1954d1f830e33e268ec2db076d346e63e85b289fb01cc03884fc9a331b4435a44fd892a13f268bc3530aa934561c484089a27169c2f24d1180ea031c0574d0f8092020a59ec30f06220a541994ad795ae05c46874ad795ae2b4c0bc8b3c95af05dc0b9817b15ad343e0ba81731639343625085069a1702d418d803700f9342601882d11a0f32940314d05807a020a681c18501ce05320a7c40d029d340625d83b9059533fe1cb844b082533f60718cfb82fa053267cc14d02a203ac2094cbb82fe06c226dc4a91975135e26b84db0b1533de255858a99eb034c0d44cf3815206a2678c5a90bb933be22a848699db034c0d480a9045d0a7e14f829d0b1533ae1c783b699d314fc2ee4ce787121012628c0a918a133961aa82d899c70ce42ff4ce180b2062c0574cdf8056018a66ec5a708aa178266dc5490bb9336629b850a840f081c3014cd78bda018a66ac02f00c530460c78c108aaf15642ab84a10a19334e1c78c3c99a311f41af4ccf85160b3a666c539015d32f60c580591979330e1ac8cc2999709342c54c11843e3042664c49b0a19330e2ed8cc2998f133c16c4cc5982e073a64ec5ff1939330e10f855899830a2c1684ca18b4e177264fc64f0b95326628a86a2992719ac1af432981960ca40414c6f8b96193c141429985320a5c2c54c4982ea17fa5f4c5a708aa1772377c0cd0dd704f4371c03f18ad1b8606580808c87011c0404637818e06a213ac6370c8609d22fbc06d0bed1b762de8c6e8db702f41af46d38672324a17dc07305f51b2e2de8be88d8b05ac64c46bf866e)) (q (ReplayFast.packedGroup 6 0x16fc4e04ef587120e1c4894ecb9d961b7a779c09b08dd3bc61c4838d13192fb61bb8367015d1a363468bec9ddf0fac4c24e298b1a38a275ec5bf08423af2707c4a31c1d3aa675480289ddb10ec4384eeb81823272376c5950dd93ba61f583f110b92fc62888bf09dcf14444554ee59b3216e26d9c51110cd2fc62d98bf11b65360e1fa83e70fe11bc62ce838d08761bc46164a278d52360a511ca23144e28ba771c35d1af1226644c850f0a22226a4e8c435086e2742770c435086e1fba75ac4351d693b7e24a84f898cf14a46334edd8b7e30646e14edb8b8216fc4424ed986a2119a76bc3530e6a0c42728c3651ca13b5634684f69da7009c1d04e778762392c6e14e759cea39da768c29f05b139962c78e64955f0aa45574ecf87322ffa6bec3991cbd31161778c448acb35f42b24ecd8a3e3ac2690c2ef1a413b2e34484069c8310dc72046c78d421b1a764c22b0ac5289e28e8a26972f14745cb4ec78b7a16fc5234ec586a20c32691c5bf0d4526462cc8d2292c70684143494b92c6252c213841d1291252e4a5842113213b0e24c8234942316fc5084d9f8712367a760c8670a1e21a275fc5c10b7e265a6fdcc1d07b50ebe6fd83ae978f0de41974bc58f8e0fb443d4b5d8136119a5accb59178a11f45ae4b5988ee11d45ac4ba188f22e825e1cb5b178611e45e347d78fe60bcc3eb4e599cb20cc275ec6df0d122fb275dc8ad0a1e22c242ac8550a26143c42b4eb9910e143c4424eb79156144c42c4eb5886e244a2e9ca090ba53ace28788909d6335fc63c4eaf8a421582756c43707d62f9a508c5bd0b822842708c5a51c2122a621b8c3890ab22a428b8854913322a428a88989d570e342024e57886a395a754c5ad1d4f12942c54ea5887610d44ee4ea38b12161c0ea84e09a37163468d4ea18876275263dcc7b0b6525e62ca859712f13a7e2d5858a9d3b144441f4971885e10a44b84e9b885210bc4b64e998722013c02583bc9d2f108c21489909d2b146c110856c9b0314446c08dc2955f370c356caaf0d593a4e1c48e91870e274a5eecbdd0b653a3e20f842b12c93a36294859b0ba1258e20f842b084a258a745c37b091939b673686ac9d131abc2614e878926165c5f94e858b5a095a741c3971b7d3a062d582d707b539fe2cb85b49cfb011c043473585421cd273dc3e707e2275273ac5111ce939e624b852909ed39de44c851910a939d628988509ce710b4214842f129539c602380829cdf067c6374e6d8cfa0eca735c34906a615b2734ca1f07ca278a733c29b069e0c32732c5bf092a1444731cc190961398610f856c9baf16fc24a85111bad397e2d3858a97bb1b3c3458bdc9cbb067c0cc88009cb716ac2704e5986220d241994c2b9856102272bc4371395395667e84889c5316647144e53830e09f2728c373015d393e1cc80289c9b044c1ee4e4785460c422c1c5bf092e165c2c18e469c9719f43564e498b4a1382710c5971c422fd2715ce410de738ac3794155830a05525b0c5bd16c1391e36785b49c8b1a8c36785b89c87124c28a8da69abf357c1d84e418b3614842e849419c8226f249ec9410a4224f2720c5211369288e28f8529144538fe28f8529136d38f6607858a9c770e6c2c549d78876275a71cc4351be938de0618c9c993f144449445b781e216da142cc9f05091a7e34f85b89c6b14744dd46ed8dda16ca27fc4970a5213fa719c437090138c633e86d71a7938be16084bc9c5b0dcc16183329c571b4463c4d8d8a42363268cc2190ad92f360be80ae96c31a8c3678c7896bf08ac6b04acb8b2a2fca55dc6cf0b651f3e0cd87ce89f7346427d47e587d61f9255bcab708ea11f45b083a915752ade55b8bcd08ee2d7a55bc3a9159611dc55b4e2987d6346a680c04f1a0103ce01c80f29c3702f470d47af817a1eba333c28d0ccd0f362cc83cc806b00d403e46d381821b4a17dc34105f51b2e2c686ca9c1b0cd47064dbb831237aa31fc17f0c7d34762d38d1c97eb143c6dd46bd81661af20a7c189029d085610a8bf49c4f0d6410c80ae9c4b17ac5f14e2384d61cda079c3a901e5388668c85b29c3f032c0424b3786a608642828554952f11746b543cd87ce0e1c1e64a9395262a5c59b459f8b3e16642ce8a429c3b16bc1eb825698830f3c6204e1b88fa0d8a682c0c51a09386601f80e10272040a70bc1bd039d38561c884149c2706246a4416188460582708c58b0532383e252802897cf16545f385d09c1b0a3418a82f68aa733c413e45518aa202b42a9420f841e0762705c0490101382618f8037016e0cdc1458e09199e196c32e86550cde0ab41f9835e9c130c7c01b80b707d20fb41568d3906bd381e1f483ed07de269a702c519095d373e2cb84931b9e16d22f3c5e70b7135e66bc84829c070e842c54a9382ba055c5494e018b0e09626ffc179079204226fec5890779349e2188d269bf717ac2dc4df98c2e1a6c2234df78b3216ca6fac6ed18f102960528095046536be20f8dae8013197c32e84d30c0600240844df3892a14442584df18b1216141f04def814a02541174ded893212f26f5c40f188537a624984ae9bcf16542e84de3860a141a6efc26f1869376614782f69bab176c12c4d2d870e0eaa684c22b050d2dae1458d08969b076c0ee8a8095e7016c02c805714fa2bcc0918b4c94d319541564a3b950e) (q (ReplayFast.packedGroup 6 0x1d765498a8c85930b2479f475b858a33aa3a2c5c10b861d123acc7590eba10743ad47598842109c3c947579e6e1d9421087588e1b1c343ce8dab0ef20fcc04e8093003a00443ab81b10342040c55cc0f115713ee607f8d529f6f03fc6a64fb58aaa177276ac2f30a263b542024fb3840a31722abc5570a153ec61608f3e9f5f01ec03c850c9f5b027c04e827c9d4f16947534fab885210b4464441988322f0c2094fa98852241a500c4291401248621484231241113617f844d08253e9e03c807b199127ee214842313f5328622e8ca09f4b10a43514fa38552370a7d0c44b090d3e7e06d810a9f3b19643414ca5994a3d6a7cdc6590ca53e6619b8c031eb53e5e2498da6992b02f464a4f95834a115c2444f938a223b72230c46119d13e461c088069eb30df4403c1a7091d1ffe01c8f588ff31fe43ff88069f1f0b5c72d4f8d89423e2e2a185089f13038c6dd4f87831e119a7c2c5c318013e0e13d811885430a8420583109f030e441dc8d578832384c2094abb9aae2aea7bfc045010d3df616483b69c7738ec01444638b4e118c2f0409180a202ec0ff80909ef70e3c2d7811307c13dd621a8de695db353402683b6951f3dd45768a8e9ef3038c07284149eef0dd41954f7582ba2a3a7b9c58704a53dc60b680c10c112cce2a8855506b21782559c48701aa122254ac591085a1a8a546ca8d1566056455c4a8f952a055c5474aed82b62cca51dca3b025e048c5884a6794ce04bc0918b0494cf3dc45334a6394c604bc5764f71824a2a02531ca79024a298a7b7c1d9049230ea06fc0df021136466c881f49edb0d44207874c9ed70d443a64f699b22308a629c20118a53d9e265858a95a705b45694f658c4a068a798c3c707f10b46147833d05a12f0e0c4814c96b32d645e14ba181ce2e82519c0cd0361286650c89ab07e228ca16cc34f05360b62504cd8d0456282277ec437033e066c3e64ec59d8a24cc0cd87d49d8b067c0cc88069cd70a547624535868e14d2718c44f082937de1fa842d1a3534ce08981468bd717ac6fb4361866a0d821d9c42d01e20eca5fac38707ce38c41d64ab184b63cc46aa46f58b1e2ac42ba85731cc519a607f83ba8547162420a841905463b122c1c3510615100620087bf07e21eea29cc86b11260fcc3e3440187ee0fd4430431790ba3bf213ace6b0a72141a130c6af0de908961cd83e083df108c35141b98a3e16542c6849718f21b2c3798eb10d9e1b540bd822b044a08b435986af0bd234cc5fa84f909863abc19f8055051e18240dc86690b062d84200831705ed06e613081b904ea07ba6fdcc151bf53d8e0278a5e9aab096c6aa4f4b87ce3d2c69e401982fa053400c8d109e4705e41e28f229ec30d0c6674f5f866e0f1c6674f5d819a123a7adc33d051e0b3a0e2c1f903ea07142834f5985163d5e1d482ac9eab126c2844f538a6e1422576c12315d93d4637c8e909e9f109c3514f4d85de141a645c505061931ee0a58c8a983330647024425884a0fc463d4d999b3216ca7a5c6cf0cee34b26fecdfd09791ebe19b87ae9df3144477c4edf8a223b7a74bc42d1d2d370e2888dc2806b02d401a4f498b7a238a47cc5bd11f118fe070863e9b0b009c6c24c5d80a63172004c0530011341e1d482b08d8b048c3d784d30d8a00340028d069523163c5484f478332186a697c5a50a9e177a2b2c5650b6916861158c0084bf168412f453f8a7e34ba30dc423071203c41d6861b02c13d16227848a9e87067c214848092ff25fc522851712f925fe287851312fd3d06284821509c13cfe03a807b06613cf603b807b08313cee19f84031bb13ce608782569e6f107c215875a89bb13742c54f3588621222799c18f04f93c561c8839518853a960be8c429bcb3a9478a89fe93d316bc6f2459f8b3e27a2798c1bb186d083629d820d0ad93cbe2258d6a978b2f1444948f98b8616fc47c48e38b82170c47142bd857a006a2bcc5791859297e03d8a5e84cf09bc1334f2d869611b2795c42509053ca6049809f045d3c9e1cb8dc494d702b4535420d841a084c2844f25841a07d25d0c18502312ab65d08b4e94d7026c1174a5f852a00a2324ca6b1572297c0918aac8c8f14cc32486469e47036c0844a6b9e4629ac0948ae49e47047408f8a749e430a841854ecf84ae094c0c58118972b371471d8ece950f2a1c5ca81df17013bce04b8ef29aab044c61b8d551de3086c0ec4e458b1a3912748c26f050529de762841892f73bc4748899a91e323c453b897b16cd3c7e487826f11a53c7612b8f1b81d2162a78cc099012e09f271dc5af1c753c5e286853b03e90ca602483289e2706340a34a7f912a222c219887c91e33c4c53f45d7843a07622e8c5d10bae166c478826f127d3c5621b89d2924f10cc4934f1383c2076c53d4c378b5e30da788cbab172a09fc5aa4ee184de09923fccee10ff210ec3f847ff8ffe10cc3fb4a7f96e625ec53f4f0f924a10d44984f0d81ca162a785c18308d93c260c0827c9e0f09bc6c649e98b2e27a2782c51718fd1bce3798de69e070e7418643a58b2a163c6c083a516c13c060c8848e8fd71fac1f383f50fe52cf64e1881b07d227c217ec32f167a0bf460a485d90ba0f9c1fa87bc90bb21741f787ba8fd726241f787ea9dff0e2420f8eca9dfb21ac43d83e90f8d3bee37782ec9df3125427b4ef78b7a) (ReplayFast.packedGroup 6 0x143c4a9490d921614a44864a31944a28ac7468a30a07b12f47f882a29197232c4d94c9f993e24b254bc44b1a5520561cb845d152e169c6ee42098412202c2888814841314542878808840b08241028b708fa31f444968199100535ae1cb8e5e9943340c6b54a178a6e328207ecde5142d03de07b80fd0051362e06a8d8a992305ec6484a8d883e2a32814c59b20513fd60608ff4812301c40484dd9867a37627f1c3151fc540ee19b8cce80bb11c402e4f61808232aa66fc0b319bd3c8e0908f229cef0f0c7b0459f8b62167a230c5a708c12bb61c78aec9b0b00846c243a58a220e922e8cde70ba126462c88990955f14445574e2d8a2239da2cfc5950b3d367e20f8d9e80ff01fc7165039818e343a3f3c40f0fcd30c60258c3081bf05c406f503783b207f462e4c918416324281ac2190a0a07ea819c58704ad40c61b78e2585820caa61cc49307ce38923e8c19b033e1f42142c5c305092aee21382a907e22aea34fc3f70d3e30e279bc4271e6d40be22f8ce89c4b3894696502d85ae0bb26ebc5171bad404e0ea81c6985b164469f46f98b3a09bc64386f918593b2e211814b1d9535fe6bf85b49d33148436545ab8b22404a1edc2d70b560e3c1ed4e4b81e236625b0c58d16c1362e1a68d8a9c4b392c2574c67885a03c47128a9297c706645f18c811d2131661c88e991989291e6338c589483291c52085291489291e28f85211479290e5218a490a3a291a815c511108140a624b85290989409e0b7816d0dd933e667c84169ff3150c6864f838b52094c7c182569b830c146ab839f020601340228dc09b1b143428382190ab118ce038863284c314846c6826109891a3612a825704363fe2091cb4915e2048c53d45bb8b0e16ea27bc2f30d1a13da812c4351871408e2e18830a0130e5c6a1413380a6014409945d584de1752362c3370d8907de24d90091fe237040de804703ed3f262d284590a9a177216acfc91b7e045416a5021802a008c0814cf3813233ca80fc5c30d453e761a1847707860b3c7ce83f8a03b16942f0408d8cb617bc167808d00c5406e1a4830a9af70cfc6bd50198156025c2b58382a02f024c04e81ae9f2b1b942bd84ae9d530aa473b4e4f81ca393a6a0cd731d5105866a081609d4b038c7524edd818e2d1e022808296830e7c1ce8bfe967f14644404a719bca28c2537c30519b129b65368a6f14e207745a34a6f83c2076c5374a6d968229b40ef8b3e9c0f008c00981ce9baf0d742b04ccd8a6e177a0f1c5b50456078a29dc53b199935161548e0497e715ec5f94ce184b603ec120453d84b6351202ec53d00ba2fa42cc886e986f06640b149cf8aee15cc2168d3e826316e409886190dad1dfe2a781d70efb096c6a28f9504f91d9602580410289153e12d8c3680bb017429e44df89be0f7229ec5951115017670390170a7a01742a7887e8e0b0ccc19782950621153e2a7854d0a7a1df422a8d1d19ba0b5c1ee8113049609145598ce1046600443b2870518ae0fd4543477d8a36153c2a685990efa1dfc4e785db04f62acc05749cf8b26178422d85990efa1dfc5f5848f1a2216644e7850f0ae6163427282fd139625642178da91bae0c5476e5013885a404a80bc5971105404e0788d3e9c0f165c2a1888280bb01744fe49dd915e224c1ae88589307381c4ee83f507ee260a4eece072026277280ac36f0665404e70383f3131940465878ac31db3047c5424d83886627ca4e6c9cd086e27e250ac9fd13a228523f2c7e5100a1fb41f287f48fcf062476c47e58fca360c3f347e587e21f92807c58704a940362eb85089f2302a40ec4b559f8e3e440574a3b94762d52805c18f08d94026182850c83ef020404c80cb184207da803c42d0852269a370c32b0dc20cc277fc5c10b223bfa802c58504a5400e19c817b0bfd362e10f8d8aa003038c6214ff7817e3fda671c0c119c53ffe2a8855906a614327fec3011a19111e23c84469ff70fac1f889029ff330ec0ec40438086315a7fbc2030c053fd619b816b024a0f1c7fa800b1f853fd6092816b078e0022660c33719813fce0bb8fc29fe3126c25e4fe788ee3f9a7f7c16d1fdd2d8e0b78b629fdf09fc0d1421381ae084a26ec4d705b1136626c84dc98e705bc6474213842631ca7f6c0b91fd704bc031400980120b3a7f4c4d503b13f961a18fe49fcf0f0c7b084470d2e197a7f2c3c905a50a8628482a09fc70cd414682f89c6f157c71b4c8f8672323a7f0c057019e02ba7efc16d040217fa7eec071040a180a7edc18d02313f661a882a09faf044412a4d3181ce34c2263c4cd098d3f56057853f19d20d2c2b64fd38a32216a7e8c5190f712a3e1fa83f7133d2a265478a889197242413788ca95cf2b8c23a8ae696ab2d54539812715b53f3e459889507e221b27e6c127025a04bc5534fcb906e20f41f888448a73100429c4117822e3f262d783de9f6701c47d94fc788b233a2646c0b3191913d618a836109ea19b433282f886c30c541b04fc5817a0d8c36480629f87317c0048fc1801a0b3a7dfc1a50911253e216842f129d3e161378f849d7b144c75e4fbd833e058274fc38f1d3d3eee0e48ee384b609023c1c4271dc51d262e185bf0e911da63b483e707e21e0a3b4c76307d61da26bcc5bf1af13cde1ae848295270e1c1f383ac951b0e2407883ac8f2701ec03a8371065d)))) (q (q (ReplayFast.packedGroup 6 0x175c6ca804103b2026462b81cf1eaa046c107801b0392074402f82eb05ca13b427581e70bae3bc46ca8bd917462f245678b8d17ae0cdc061817701b601c481b41e79482167c2d986d50c5e079a127c22b115d09262c78591136101f619a831906be321403e41e393e608ac48f41b993d238ea0b8c9830fc905065608bab174a2eb45d383c70752262a09fc3a91f3903de77885d70e6d006e00d84eb1ec1006e0dd8ae703b202b409f8471015206e42d485af08da168c12485850b0e006c0fe809f0bae3bc46ca820f18aa0b9417582e901ee35940a040f789e23d54238846d01ee00941528c43061e2b5c1898f7d18c62c1c56a81e302e201c412786ef11a9093e23a8b2f09ba2c9207bc47100ae03dc0a0cb070282078e5818475160903de07b83ba828311c40a041b9803606ec5738ef1192e31520b8caf715f62ef457c414199162c3a00dc13f03762b9c0ec80ad0152027c2eb8ef11b2a083c62a82eb05d201040e481d100ae31d409c8247049e043c08981cf1a6e00a42768f5509d62cb400d8be10bca05040b8859f1ff616cc3668be50d02078c0dc838703cb0e3448241e3923e246c48c89130a423dd20dcc3cb1d6a249a0b8c4710bca2904487891d128e0f945ed414196b211c47888ab713e206e478f89c6827f06ec57381d9015a02a404f85d71de236541078c5505d60ba402081c903a2017c02b813f039e13b47aa84b709d6050463a8247049e043c0898b2d0052006c5f0848d0bca05c478889f1045607943158be5037229c451841b98b3e078a0b8c92f125624c449689330287143c0dc414198aa04fc0a08191028505065738041037604fc0e785d7095a083c17282eb05d205c40a08ae315b22a9c5708ae515d22b7c061803905160ea45dd8d39056105c65878afd018605c432b866f17762c4a0b8cb0d16162c440b88aa884ef0ea401c82b082e300e41458d06827f06ec57381d903fa175c7788d95041e315417282eb02360ba43778139027e41143a88b0d15b6015413b817116562c0c57b8b19068a02fc038816d18a509de584827f15f905c6060833700aa09dc57f8b1f162a2bd458e855f17760a2c038866b09ea17fc58b8f8902e109de060816d0346189c31086290c8a17fc339827700e21cb41b1852115f51d46218848d0ea22aac58683c30f0224545808ada95572aac58c4b0182de0d0c1e180550182180c639865d0456333c5804751964e2b945978b251e222c6c58280c102da01543a8855f191d2b9e0208c4895ab10c456a847715cd2b56593847915c92aae0bd8ae316562c9c5918b21068e173c7f348d596562c9c56a8b2115ee2aac2e783a904c62352334cbdf0cd12cb62c58b29873e3172583cb2d16522c1c5de8b3099172c4c5de8b1098c72c6457f8b1b177a2c7a62ec39d005131560208c570132363c624c4e51955137602a84dc97c3177c2374bd3866e0cec19a8bd2977b157c4f84bbb8676157c1b14bb982ee3eca0a1c25b02852ed609c80e118c604625d4c48f0306121a59ac3b5181d2b7621084970a3a3b52569cd5106f63bea568c5e10912362c2434a298b7a170c47e49f197c228b44f883e5138505c6514817102d605dc59a4a29945205a40b98adc94532b4c5684a23944628a25c9c215189e094a5c3c35319152dbe03c8e2696c701bc6244b53878a037a59dc33501822d8c6494ac39d422882542c31f09b918361cb83de89bb0cec71b4033958600cc6818b3b04823b640ad8aa481d70f5c176403381d62e4c0198b53196e31c45b781e1150903ae0198c6d048100ce1208ac3154a2d4c0198b9302b62cec67d8e0709d608c2019cac3154a01b458780b5006606f460f8c23043202a40fe8ba9177a05dc075815b167503ae5a98ac3161e036c0a88c5518ba0d041a38bb880672a945618b53161e056c59d817d02a2315430685fb006603340d78487081e2edc68582e9176500ce2fd8b5315862e1c0ad8b3b02fa33ec62a815101d602d40198b0f01b6014c54280630bda183c808840f177605e46ff8a4302122ed41a383c109ba2ef2808cac3006602d403e8313004a2edc6858d0117652ee65dd840f176d183655285f10c1a337c542460d8c1a036c32e817d019a06bc5dc848701e6103c5d98bb705be2ed41e38f5a98ab046c62a901096a72b0c5a9905702ba2a9282bc2411db3011c04080c716a62b0c76c8b0f1a06055c59d4ed995860314542802d1db2036c32180b1018e018c5a985ed02d6183c08346158c2a037a521c07103fe180a520ca4114852a6e038806d1535328e6ec8ca31eb539b621582a91cda3512705c32f1c160caa82ac89d0a322162773cee7113913de1c6814b09ed414e2d4844f0bc134361828d0c9a973df42c48d4aa0a30bac1994f9383360fcc30d4f0f8b1e145480f4eff8b1e3e4a69fc18902a1251e2188f0f0bc2251a0b0c3890296170c77f8d3f08ee0582827c5150dc941361f88daea09709bc6405049937a144c4a94e6186a60c2a2bcc6910d1e190437b8578822f115c08b4a5b9f9a04ac0928a5a84fb09f41088e6099030a0c6408c78a08f162408a80eca08b16bc1f09043a01e086c8194ab3956606a42444d6d81e235b2737c4291cdd3cbe13785798af2099a4d4c42913513776797844b1bb941060cf8e90975b2ea45c7855f1759309e613814c9f5310b47d4503f92a2) (q (ReplayFast.packedGroup 6 0xde41b480ae9607026c05581ae960330947864a7d8b5209ec53e480190020fc43f44aff8a323d3a57ec027002e073a57dc42f12992b1e2e18ac695872b0c4fb4af99c2a0d4457bc3911aad2bd613d827906d92bce11d825695df0e442c54aeb82963af21b6c36d06fe02ba574ceef133d2b9e70383a095cb0e741cf830d19f6105a489c0171225201e080880695c710dc4394ae19e020a0a4e7c0f1139d2b7e6558ac095b73f2453a845a95b3038c0a94ad788aa297a56ac44b1d052b4615a832a900f03e4014445b88b61adc4034451891e122422886b68067108c019454d8a9a02ba567c26f0d752b362de85bf146d2b262df8e6e958f16fc4744ac581c2095a560cf1d1d9d2afe16b8f7a9577038c0814ab78b9e2d6a555c3f51c951836225860c95530c242834aa78b1e369a552c42918fd116e22d8fbe832733340c985dc8d632ccc2ef46a58d4a1ac476f4807900e02ba551c6ad07712a8607f8fba94bf297c2ee4a9f8722356c718844f1ca92a762d28a410b152a6e07f8ee28bc7026460241818bc606042a94a85813602ac0d44a8195022a1418c8315153d2a165d8831f15452a065528bb706362eca53ec45b0bc129d613c8d2e94df181462785e494db048412c4a678b3231fa3d4c0c90109015e02b87a894cb015c5b7407780ae01da152c0570549298e02b8b2c94c3015c5944a5f80ae2b420dcc0570371297602b8c3094b7015c5a04a4780ae393a520c0571c1d0b5602b82d49463015c6a04a0d80ae2d5229dc0570a7527a602b8c609307015c7b1421380ae084a4bac0571fa9251e02b8d368a7f015c29f493380ae297a497c057172924b602b8bec9257015c728492780ae3842489c0571b09235602b8d888fcb015c6bb478180ae34423a8c05718211c8e02b8ca88e2b015c5ff40af80ae02ba35bc05717d500a602b80288d5b015c5ef467f833e342233dc199050d19d62538d7c8ccf113c7188f03082d085e29b830514de378c0e28585042e333231dc5a90c89187e29b8cf08bef0aa461c45eb8cce15822c0c42b055217ac2ba85770d5a381217ac0ef048107b670581ed01010aae1ba8d2b091e0bf40638cb51c1607b600b8c1483b712847a04197809232d20c9c193042e07143788f68832733642c08f5282170bcc08541658712107c0788e2d0556052c6d7861b0cf619d433f819703261adc344863b0c3e1024203816505ea10c42fb81ed03b51bee0118ed28de3161c790808919b51b1e2a581f483cf0aa40f34669810e36e40238ff08cb7162c26dc05709b5191602b844f1b622b442d5462b834e3d122d5c44f0bb91606253858289f3150c6e544dd8d8e375a159c44f0911099622e83de83b7169480e85dd04d6146c132858109f106c62e08bfa83430aec1db412581c20462090cf1b0231029614582ac814715cc2be8d98812b0e1c616405b88663b2a02cc3890b55015e322862b09ba028c04a805900ae048402d823d0352192202dc1210c56028c02b805b14f20acc0528a8080b7016c31580a303be19a4052ccf50149016e09086450c56028c02d8af316d233d41598b74824318ac05180950352191426e805900ae049411e8a5b02410496052864500b6016402b8a6d14ce04bc0928a6303b62992052c1a11aa202920d0c6450c561c54051809500b6015c39181b103421bc4090865b1bde29b2378c7150c8a1c8c0d080a30c5602540d8805900ae29d43248af30cb607745a246698c8a016c334812716da07745ba466980b6016457581dd15dd196e11e84dc8c8b18ac37d462f866e0b3a090c05900ae3f34530812114b90ace02d8057056518a62cb86288c57096c26e46298a1e14746bf45eb8a322aea187c3e70bd610b418746278a32124c60c44dd89ba283230bc4931b4918461e38b8089bb16a44ba446386f615b21e5c50f0a3a15821ddcde30b12350a187c3e71a590ace0ed82b183c229f213bc0ff1ab5083e1c882bf0779079e2c78e4282ef09ec23141419dd221c41f388608217370c083cd631df101de03b8bcc80133f0c0058008820b038c6f5408988160d44790405f88f22cea002c23f000900ce0a586f080370d14169400595ce01040dd81d90132315c778801b020a00142d48c96800b06ec57385d71b2a01040ec809918ae073c7aa84ad02363bc4107801b00be041c01983c7068a0bac27684eb148205041458ccf0cb6197c32e865509a619bc13b810b021a0014044817705622b1455f83f11775050657380410376076404c8c57039e13ac175810700660d1400d805f078e079c2eb8d951eaa046c0fe8ef1041e0ba46388141153a2e6c5cc806d016e3fca0a0ca4703c500ce01981bb15ce01040ec809918ae0ba412d82e5175d00ce08381e715ce01040dd81d90132315c0e781fd013e175c7788d95041e006c174805705d60b94275825b0cd231c454d8053006605045c88aa102ee2a12083c05f03762b9c2eb8d950082076404c8c57039e3d54256811b03fa02b4778820f00360ba417582e5061e2f545cf8ac917822e2c5e580c301b60ea401c81771772041c5e986110caa09dc159828906260c32187c3c707760c3c5df8b9d17122f3c0bb80c300e20cdc7e143bb9f3e04340bb8ac6861f0a2c30886170caa198413b8f5f15990a966f881b880bf017c0f3cae7008206ec0ec80991562315a02fc1bb15ce) (ReplayFast.packedGroup 6 0x145441748c5918a0f9c1f888d68b4f17042e18826832714dc2d38a170325322e29b8192991310a43df4c85908631d628a883e98c70dec5cd4c618a3220d262ec4db15dd315628c884e9267126c0e3893298a710c428d83ba98933a1c20e405994160162620c2b7100d281640689b1140a23ac7a38938928322bc28a889c8c2f1b9c30b894098731454448437d86fa123a5f5c2e7091d2e6e5d481a9091d29c65f58b9a8a07136c28180790561270614f80a71da1250677f8a3c8ab3270471f89408aa3026404d85588a07154426d8503013e29c24e0c9c51c6a27020d3c1a7028d30c643185191091269e4d389c306ba255260cc9c30a3e271a608c42d0846266a482c42d12092fc62c28bf08e5716f42e188328e371cac38d42198a1a08642834c05833606644984aab8d5a2aaa249c49317e52ffe04c808097f720140cf87d297e7163c7314bf19e2e141a184c02506112fb67498c2c91c317042e188e097d714543e0882b10c622047c9888c97371f14417886911223e4c44348df8b82170c46f4a2d945a346a3cdcd9d07e21e6c5cd87989427322450347698ed21de43ce83e50f1526360fa8a7889ef266c469895509ee2632184c3090831186e4e1881b1426186c47d4a71894e0ac40538558941720444dc83f31449016640889b900b2282a516c99f17e2268a476c5c311d9226e44d85170a2a214244dc89b0a32215a4fac9c3142623ec40d8f93145903f66f28a7101fa10cc4fa4b758e9a36325b6c4a11d3d232624c88c881db09140764b69893e12f25a6cba104a12c4604f8d8e824f2e040938af092673fc44998cc8961b385c1584a799ffe142210cc21903e90ac6284850b00f6136a0efc2b1169a29e40ef8b6c85632dd41588b68945f01345884a15804a005c08147838b221e0a4edc0ad17c1041e0838df293a302e40d1496f83960734586496792ce276c517843b1429259e4e88d831429183607884931cd9109e2d781130c1910762138967083a25ba4cec42313392f7e217884897af34ac1ba8f771752319231bcba90c6d130e24b85291d1a0f0c261490997ae24225edc3bf076e0dec6948ad31752310256acd6715a92f664f283ef101d2f5e1f3891697ab10bc211884c8ccf10bc45e45ab94fa16a422785ab19f20d4c1868667004a05325e9c5a90b5524162118904922310b44884bcf8d4e1acc6e18d211df1264e216842313252f3621689848c5729f47e48a75125a18ac05747959b56108c3ca49f9884627e248cc5970b32246254bc5a90bc10dde63b808106ee123a4d1c42d13452216216842310ce09dc44242fd8b6a1b3c36886a7173909961cb85a704c907b66a38375152e34ac0d381ed05f92f2e43683e710f92f2607f8d68978326cc1f389e480af072c0e680568eb336ac3ac4bbf89ca0b04818836f202a0b645decc7105d92eee173848697730b6417641e59dea07925dbc51118fd29de1c88a771c292e9615f8ba49393108c4e44bb38a22144c3ee4bb1833620f25d7c42d106d2e3e0ef8b8e975b03c421680a315292c065808102974f143c421436b974e0daa5d5cad7174f028459942ff85fe33cc3c04ba586de0edc1958fd9090d1f3e72e87cf12512b5e2d38ad68b030fc42c04ba381862eea2e2c5730b89111e19c844685430d441504b9581822e52362c0b90d892cd60c38150852f0a5c59a42498b1a09225cfc5c31d952e762c78f9489eb0cd427a4b9b8a323aa22e2c5c517e502fe05f8fde973305bc671444782de111a5cac33719a12abe2158aae97231f442888e5d0f9e327a5c6ce4501463afa5c5c42f0fbd2be657b830d0156352457c494b9db6252c722457d8afa39125c4c04d05952aae5b783b68947128c6be49a38852268a500c42314012606211898092072a544e041e583ca240a3e5c42d10c515f62e185730afa16fc4678aab0f9525a6211842f12d12dbe16382b7100e2a8a54fc8f9153e3b6a5adc5b90d9e1a9c368858d1c8a3e545634b59876e0efc1c98806939f16344e78df696ab0e4c38a436b88aa2ccc1b5848a964710bc5914b45872e112c7404b41854e0c3a598c5bf01292526216842f084625221b5c36b16622cca59dc42d085226824a8c42d085e25424a9c42d12a52696216842913492cce66e8d2517d12cc61be82d719ba11545f48cbd07b92cbe4d783e713c1257e4af851313d52cb621787dc92a710bc4a94afb857e0cca561ce5715851086747894d0842264a574c42d15f5275e73d8ae8939b273421a89d6937726cc1fa880e902726ec1fa8812951f2a544dd4801951e2002595c18f03160f72594c42d085e255a49bd02b1d3a24da593c04b00512c966d98862933f10a4216899e884f108421389f89647108c4b248f58b8616fc47a4b2181c23f6a506c5410b5229f45064b1f8b8616fc4164b1d8b2e261a58dc27b1fad2c662cc859710e92c5e2a4830a96233c340814a5fa07e145c824445b88b6116452f48a39622228a58ac5a90d622c542ef48b78b8616fc45b4b15843a09622a0c2790a821cda589c2a71e952b5667f8e6715a92c4628788a0961f3ffc7aa4b0d847a015a464c5850b121a3407081190152062c4644b0b822a2c12584c25b1e721c52245ca85091524566ca900c9193127c0ec9004918b23141f588c8920f3fec48a83e7120d2c1e0e68ce0960b1c5424e892e86d3))) (q (ReplayFast.packedGroup 6 0x1cbc27841e7877229f431d86e10b52162c1208ab303ce15046458723184a04642318f6f1ba9079e18b81e68c1b0dbc195901506221e047a243e98e5e079a0b2ce75197a0fa44bd88170f8e059443541e79292092444d8cbd0c3623841f4860d03ce1a8c4b5864b0cf5274e04b8b5c934f0904121873689b313642eb46e18b52162c761849f01ee16a42c584b70dc216a42c583b909363b0c4d384eb137305c411881df197e0bac1998e7310aa2c7c7228783115e25ac4aa88a50a3a279a4d3c5a9096a162a370c5a90b16127c76183b90dc2266e2eb893f9de2177a370c4b709d61b82391cf2919ea1c8c24746e1893a29f45598ce5096a206c1758699862e2762076c5df030e03b2011c0230b5233fa011c2150b52152c2c48023037a307c61180a914d9008e2a5869900461b8427884f989f2102c7fc46e18a82085c30f853701120712011c54b0b5224fc011802707420efc2d486e10a860b740ed46e18b5213c46b48c8a8d33152c10a899b072213ac37082310d31266e2c485a9127e008c6a9880c92ff2f542d3454b8b523da46c8854b0e6d24e61e782ec91ef401c1248ee711ee24e22d0c8ab108a22bc2df85a0927324e450f49439cca243a49ccee712722b2451a48f79cca2a444a1864b11ed14fe2b380d90a7d0db629b836d0ad925f6455887b166221aa4b5c24f108913262508543099239224aac591134e294a498c0f501f600a2352c6a51be523de141819f1125239e60b8cf687cb239c46983e511b915262a58549015d22fe4cd89c31372255456e89be8b4b16942a184f90bbe22fc7c3484990d2145c42448ef86e215b2475c6c11d9123a61c7849b1cbd230646e88e711a623ac47b897d1181236e4bd8a0f13a627fc4cd893112d51ce66d58d651882356a0b2caaf0e7222240b28830918b170c4628a5514ae157c52c45a78b4e3912467c49915dd22fe1a88ff889ef25fc4dc89c30a3a13da2fbc8cf11d222fc47785f711b525f61c3893187ca2aba3c1c97f128626fc4be8a2b121e29144fb8782924b39a44d846278552189a48eceb91b5e3b02487c9ed14560f944df40a38b8616fc05188ce856736c41598c9f19fa296c71848df808a0cca401c80307ee0fac3de48c78f820fbc439437d8dde0df462b48bb845629423d4c7a91c3e15b20fbc2c103ed1a667f882e903bd154e29b83710ada29ac62884670d3208442a9457b97aa31fa0f2c5b518fe1b3c2e0857b0b86237c35388c71a8a22ea02dc8e1124a243c48e88b9126207942c8805a93ef067c51549e790e2279a4ecc23103bd23967038b0c89ef13dc4df487190b2145c45748038f7e0fbc438440993b20fbc401438d92da275450d89f711ca052c1c682f3081128164b88c491d35137626e8f3693eb15b46368d870666013c15842bd857a2bf240dc2ed1eba2e6a398c5430e6118ae6d88bd30c56150c2d5429d8942150c6658e49053a0e82107c391041e36ac75388068f3b30e44464797925a0cba3bcc5a916351d3e50a902117e1058660887790e9e1e5c0b0879c8f171e2c3bc87690129203665484bc8c37251459e881b0332186a02cc2491282238460889f50916016451386e4891720346888a0486230c4460a848a86ef35a415f83772029205e4a188f7141e26fc7a3881683032a140c04a259b4612a4363418199e615540c04759843e1d620d2cf590349185e2c7861689ef26e424b84f693cf408c67d49e393ce26e41f28a2490232be439a8af6900b16a412a8fdb0bc11ff61588b170a190fa64f1880d140a0fa44d847f5983622723f6c3bf05ce2aac0498b9a83cf1f8440881e70fd910ce40d87e110221fd43fe8805102e0e342198adc9a2326c41f98a1e9a17170c2df88f693bb3adc45589dd1af2224a683c8ab1dfe227267fc605189e177a3e9c7d3117224944878f931261338e6718c6e99f727746d4493f83ea308c05480ad0a962f842f249018b16140420c460d8fa624fc480860d121d33e600b80150a9615240fa830b0a1933c61e882450bc1061e0a8818703121782671c1990f8d291e0148a4701c20f7a66dcbd51c8932a614c8e0298bb18ec155461d86f633ba258c58d0dd2346c30e867d0aee165c2584bf1895638f2554cfad20091e667e9889e8eb3394c79984148e630ac403c84db155200a2397c5370e5e322c2b685851e4a3d4a397cc8b20362fc2383c58d0e8a334c44d87590dca1aa4257870707ee1e62385c78907de1c2a228c5610e62147439741a5815e06942284c458b5219140b8845d072e106c16a4acf94fa115455946e18b52191440a81708d8f136c01487350a0e1b1c28642bb85761cd437049c59b5631724d4c6f511be3912481c57517e515662ac86cd17ca10b467143cb8ab21b345f286d50bd21b3c2e383cb12063c1c66d49a1995216e21e5c3cb188a38824cec5b31a361b542bd85c301461abc26288cc9217269459d8fab1f523c1c21689a889633a5c1d68995121623347de89a085eb163435386a30af6170c2df8ac70962233c0e482f501452346216899c8ab310b44e28559159e2342671c82310ca3c1c4364cdb885a208a668c56106b62f3a654cca910bf10b4211885e997b16e42c6889b129232a636885a70dc9113e8298a7d089e2f4c13c8d1719f12ee65dc832a993f0acc32282410b0e33f47184c8f913639cc35148d79056) (q (ReplayFast.packedGroup 6 0x404c79f88068217042c386801702420b1c0118c3d0b123e2c10a85a90a86076c172810111ca2762011c017058e244c090810b0b520c2c2c483910b4a0ddc01181d5202608f456040238046201a1bbc60503f2313c53780a913b50c2e16381210216005c08080f90b52162c54e84a100471cf44018022858f13c4090c10b035a005c07c85a9030204844898499061608f438a8ac1013a001408c82c68617005c07c818102423b0c1da8dec83033df46a582c916a9048600b810101f216a409089c51021048600b80f90b5204842c58393030208f438a8b111581060600b85a90242162c14b84bc8243042c00b810101f216a424f849d128e2704053809318ae0e0c16282ec8217005c08083770c76005c2d48a7d01f20464085891302420a5c2c4810106fa2acc0c08cff047608fc560901309aa201c40d8485058f28ec37f41818c76005c4898a7d156611641858ff88243040407c83b7124e024c1738b9a821713c408582c71ef9042e2d48a7d15661164768801701f2046431d810b188e0a5c1c98121162a09e442a8a9f10360d6c35b873d0b1a1c2c2288bd51b2d042e00b85a914fa2acc22c8ed101f2046431d810102160a5c1c98121162a09e442a8a9f17aa391440d873d0d6d04867d387151fe1042e2d4858b093625d44a340239b560fa2010ce65102d005e01084e70042005c01185410b1216a43784023821600841b880170b12008c7a98c5d030205c40d6838504820484470864917720a9c012c0250f8d04862d48121031a091454b40258b721b3c33b87bb085a0eaa010c0170bee0e7c01085a9021600946b48171035a1c8c2f081c9004216a40118017021600942c48f8b086635a40b88899035a31c402380811956025c090864904b21efc13584290afa23da2fbc017021610cc6b487fd0bc3008408580251ad2240426889a688671394012c4f10216005c2c48e2f004a3ec452d4025802e16240858e2f039a00840c085a90866178401285f70102026404d89d31f6917de1608e588bc300742c48e2f039a072c2d483a11952270439a85e102422c5413c892b177a0cb22f0c5a9015209ec3584433802e16240858e2f039616a448a84328043042c00b8589004618ec53e8ab308b217847c58a751fb206042fb801d803a00841d045f7925a1e5c3c0848e8bc3042c00b82c70e5e042a163c5a90b1229f409087bd1c5d06066b4810b8216139c0c08017021616a416385f7035a05c42f08e7d1c0e1c8e3ae8d03029e053413d85e509a209622f0c2c70bee05c40d681810046005c0858f8d0b1216a480983e9073e1c8c3ae814f029a09ec2f04723846236e46388e1f010a1ea417680991fd117de011810b1f1a0b1c0c08086858f008c00b810b1f1a06041c882c70e1a0fa2163c017030216242d483bf058e08e40278ade858f0efc00b85890046042c80982c70fd90606272810b821606043918e7302e2005c2c4802309e23d4c73a85f710df06b442287c703322ae443545f79c8a170c2df85f68e47042c38683bf1b72005c1c8839502a6042c0d6875c8e1b200c5e2418189d6042c00b85890b52060457781711ce61c8c52d870d0e363e9c2be47238462005c2c485a903022bbc0858023048212f417487a9048e090c58a85e1011233220c0c4eb03011bc66c7843384722b020c0c023002e25ec6a9810b10aa08c40b881ad129610cc02d824f02cb06645a7410b802e16242d4863b03023f1c768810b12fe05941bd881a821725fc1df82a714fa2acc0c085410046005c378863b0e46118c28d89bf13ba2f5473a8edb118e299c437884b021621da4dfc9bf13bb22744558859021622224dfcbd51cea2d6a4bfc4eb03011ff657e8ae68de318ec2c486f10a19060627885a9002e162453e81210c760e140118d5312f62c541358279062e060227bc4f7137d060642a8edb129225d435b81810862391442287fd117d06060c0848c92f71bc4664497590aa3b6c66d873c8f7b072c11c87bc8ffb164467147bd8b122b0482181d887d31b844b8889d0f8e163c1f446e1913225fa306cedb1cea336a0b2ccad195103b62848cf90ff9005e37087bd002e08e40b240178f7a3a9c00b83b90c1a03b42738901846223843d4460d89b2269a076c63b0b52162c3de84a1002e3f2453a8a7d048235cc26380ed06de18345cd82c30126249a3dec0170dc216a42c587bd182e2bf40e784ab008e013c80a821709e11ef600b87bd11c332fc17490508f7b16a437080170772079c397817109e2085c2a081ad0f5231441178c2701921d723d4c17103bd085e10b85528e5f18ec53e8ab309e215041558db50e460db20f3c5a91876175c4d340ab829a02ac18641659c0e3e0c0b2824b100905962d4858b0472132c12b4017802e16a42c586e10772059427381e68833274c233822f014225d20f3ce7302e209242508e75163e323c36781e70b720fa6422819913b9079e3df8b1f0f8e38a43de4165877216a42c5801709421b8427380878c760c5c0b240178dc216a42c583e9184a005c15189010832103c2ee40178b52162c37083b907d2079c0b881ad030e1cbc2558017010d1cbe2d481870772079c0b881ad002a021e043875c87d31b840f383b909e205c40d685a90b16008c25484a707d214dc66c861f0f52103c3ae41e78dc216a42c5863b03ce305c30dcafd0956) (ReplayFast.packedGroup 6 0x35841ae897680b305044a5403f8b5212dc2c5801d08b500a625c8ca880473e9c36340219aa613c200bc1cf003e16a422d40138042139c0098815002e085c29c80170046085c0108029042a3e3401f40298042139c0098815002600840118029002e085c29c803f9d2e226407b40298942150c7c7402591320dda00bc0131a3a00846e384a509222db401184a3002e03e40808807014e024c20d8c5709ce334c049873d07061b8438382a72059008e2728021802616a40108023004a07240dd8d8f0d86175c04f80a90a823374689845d02a20164582892f022a326c8234025804600846ca80130b5200a401f81770a8211846e881d90126070c8108c3b1e4e3d4c4d38241070a3b5c123824319ba05941b48705065631c41538539035a1924012403f89e200a627580230042004c2d480292042266a014cd950b52079c4d382410b120e5c1cc839b043a090c71780ed0d61008e01080130b52371c1c781c309b224fa010c021047e00840149021142a061c01180130b52064c58084ab002200fc02680451b8a08f408581ad02ee16a41858af512721772085c0130c3a008a014c1930b52061c0118013071e20542308dc71c8e124468e854102ee008411d825304d6076c1108f29045e3f846418bc7076e0a9c0d68edb00521f1c6028b4314e607745a440299cea1634085802883b7004c66985a90476094c0098d1d035a0e3c6e3846102ee3dfc1db81db0532007c25541db8a8202bc57a82e901b1064e2758022830f004c011854102ee00842d486751b46333429b8a1704d62fa42ee843102420db41108539041e179c0ed41219b8e12a4403410b883a373c74d402998021b9c63f86ab0b2e12bc49a4023804208fc009881509e2008c009836b0216008450a85a9005238bc16085891bf6048429c89d8824332fc175832c805314e4014410b8eb6004a011c021004613c2014c855129600a207bc5a7005300a44224023802616a447481208043005c00985a90046042c0e4881501ee2bf410b819311ce08f413581871dce122c76d8e970042124c50540219d2e00820c3c539030d08f62d48f7319e209620c9c0131c0e05dc2a081931b4614dc1b489f4842f2b3c00941879db63a5c0c389371c89061e0c38162841f1f4c014c0291111076e3db869f1079042e009802308c2150400b881501ee2b3c0b2810b0a7223841b887051906077a0c3cb911c89042e00b80230026205456781ad02ee054423085411b460db405780c90215059600981930a7221bc73a894a81ef13ac0114029906221ac7a387c68047005c00980290392008c40a8acf00b314e402c40238052004c011826508362c2a011c029002e004c01180a11f4e2ccc29c80130052008c0508fa7166603da02cca7100b23a5c4d440f78052005c0098e97004636842d3873c80472c14011892e805313c400988150462005c07b8e2f093612741b584b51cb231c401440f78b52004c40a82410462005c07b858909360dac0b2824507c20b940144165835a061c3588099010a042e29c875c81ef004c1188017097a0b9c1748cef005314e40ef40238b52411c08a815104f6096200bcd4d0027005c11f80130a82005c01190210052139c0ec4029802e004c2d48029187e09ec0ed4029847a005c01180130b5200a41b884eb042e2c0402688de805316a400b8023204203dc11e80130052042c6668f5304f6162411d81250d19042e00b8a15171215042d48b010e9e00fc81787a91da208bc06b82ec8053005c2d4802911922b02014c23b002d008e0098541002e16a407c8101004608ec15d8f83100a085413d824b0052042c6e6820f0831042e2d48101057608ec2a0868d03b2085c1c883b5003e39641b4808798e22ee2014c5a9057636d401481c315de3d4c1554023802e040407c80130b52008c40880871b9a30fc489827b0216075440380a70126318c2334087802e16a40098023102203e42a0810b03b230ec1da8b6902ca0b1c135870d010d0c2e2b4853e858f08ec40241658b523f1c7688ad2821716a400b80f904763b3a043cedb1cea183444e88930b1e39bc4224023820203e44e28c8a8027005c11f85a9002e008c009808706160df4077810b02e206b411882c7134a3ea4115816519110b1e0b88899058d042e0858013002e008c50a85a9062e13445e9437d942a12846e08e3c821716a400b80230026021c0858231047a05c43d48bb504b21394135824911320df48038fa9186e32221bec57d0b4108f611e801686ef09244d08c110b41042e50a8dc1181e1322043c0870026008c00b80ef042a3e3442a810b0b52004c04382151f1a005c0118a150b560c5e6078f668617126451784bc810f004c00b8023204203bc2d480f71f1a2154043810b82e20c2a043ca150b56303c761808681ef07d4611810a8027005c11f80170046408407b82310026005c011823d0f5213c465f82c120a108f62d48a7d03b70494579410b82160962090c49b145e3fc2009c0170046408407b80170046408407785a903b6004c11e885502421914622830b9ce60b1e2be897c8243215418b8120847b16a400b81db1e1a126c27841db802e008c081803f0d31048676d8949171a2fb427b410b81520492011c017020216a40908023187a1624085823d15bd042e2d48017058e244c011820f02160ddc61e83b50b12))))) (q (q (q (ReplayFast.packedGroup 6 0x3d40238b930ef23524322802101fe092407782a705322e241b8879312621eb420a85db0ada088405180a782823b9c8038d0b13c63e5c49240a380b23b9c803897c80b3179c45b89371f52246468d40478a6e289430f85070816162a014c04700522cec4d1899f1b922f3c36740478b923b94592403f9dce401c6858617185a26c2014c0a31c89005e0108005002616a40148e0715fa005c01f83a10b16305c47385530c3500fe0098005004200a400b85a904b615046c7825304d6307c3bc80ff077216247a98419077e1774674804f1dae073c00f80af00ce0efc1538edb039205240c88cb7178e39d401f89710fe900fe76d858d007e248436f8c1b0d12245c49488b518f6248a01fc58d140a31ba00bc541141a004400b40298b520014009825b0ef21504771802904ae04dc09c8d51083217742b488f0804b1da40ef402189d600160098021000a153c08981d504b603640128765039d00960108013000a153c10a8f8d01b2226412d8fb70492044c01281d509463b8c0778931102a058403d8745202e3a5c374867d028e2fdc16b83851c9a10c417582e9065600fc6ce8d9b0f362ff43ba403f875a1c7a012cbe908aa137a00ec9431249001602380250042004c12d801d000a1344076401d8026096c02c8779004a0364703814d0b52008400e80f70c56094c1358279007e3e3407d8589014e01941728067039e392400f854c814f226412d8249039205240c88cb7160606bc06a82ed0666133c7398ae50862029c460884512d60a12053c8990462041c05389f0820f0bd434e86cf090216cc2ba85730b322fcc4ea40fb8b16331420a8f3d0546117c03f80ae80b3004c12d8779004a0364703814d0b52008400e80f70c560724153804f05d20b746558059039e3a8c12984f90a36176c20b82ef01f6268c083899e81f722641188d0701f623d445d88b681f7306c4eb8a8681ef233c62c401d804a007400280210026134411f825b01db1cdc125814480b33b0c662401d803a011e11f8024803b00940108059008e007c008801d1d86073a023c0210026096c2d48f3900b200943bc815101b22bf41d08adb153a131c02385dd13a606bc54440d989ca008202cc0250042016400f801109ca073a02cc01304b6009415e85a9046207240108b0915b635a42d283bf054e0ba45438bd51db6226c60d889d0b1a1b7c344838d07d621ca012c0130042338477180ff01ea1394012823100b207543988899042a18ac07785a909961344531858b0bba0a8403a8749070a0364739833105ce0cba06cc7690f1630b468d85990ec50166009862b04b63b8c07a80ff19c216a41298e85027200fc02c8a411462071c530403f989e13e42a5402580263b8c07f80d9007e08540108ce101ea139412485a9099613442c58f8b19521cdc2ee82a1070a2264135843113a602041988025028224944608b9f11b50366009803f00423b8c07f85a90996162c00e8ada807f004c12d80211dc603fc07a84e501de16a41298e85026e0a7476d803f0026096c77180ff0b52094c07a8e85053a2264124877901b2028400e8467098e177206cc0131dc603fc74b825b1d0a04e411880f519c216a45208a311952303c14f84e105da146c1ad8da913e22a1a01fc48f06b63b6c44c824915b636dc39e87190eae1ba433e8b5f007d02b66388c771a650086009825b00423edc558854f0b52044c3468d551dc603bc29e826b09e20e5c1c281c31b2a38bc25e897b10aa0a9c17482dd1db62eac6998e4d1d2e064421880ad117e16446af40ad8b1a1ba433e83b118de20da010c02109e100a677180ff0b5200a412585df0bae1bec61d402984b6325c34686fb1de10086010801304b61de42d480290d86072c6c781cd192e175c04f80ad021e179438a894717c20e742c540298026096c01087790b523b8c67080ef01fe03d4011858b1c5e203425e839d1efe0a9c02d82e905ce0acc014405b813e074c49840299ce60e141188d9503a2076400f80290d622154135824b028e0644581855500b627c4053890f13c625ac5cb40a78b1a241c4628c6e80b72c7c4be8d1b185a166458e4029870a08c4158851b0a9203640c8802913e2050443883e512d6170c2b189551b2d00a6014889310b21374457402980522c644ce4029875e2122011c1c3128e027c0ec402189e216a4009825b04ae008409c80fb1e72008c1598029039627040e585a9096e12ec53182ed012602847d883828053004c12d80210b52095c01182b3046204dc09c80fb01fe1de479c814d04a609e4014805b207a3ec44958bb880b716a4009825b04a609e40fc8231096a162c0e38a6100b31da454340299f4e3fc449981f705ce3dfc06c80af0a920c1c0e240238026008407d825b0b523ce402d81cb138203fc014825304f2095c09c8779096e162c1768023003a1adc495805880b7004c12d85a904ae008409c80fb01fe03bc79c880d0936251c24e849f1db601d46d089c1096a0bb472c835b0e7a1d5c2c686e90dce19f42f48451007f1e245498776804313c401f85a90026096c79c8ee303960734011844f00421de40a684b714c601d480b87690eb900fe2d4801304b63ce477181cb039a008c010825304f21de425b803f0b160e8400e873500b224ac71240599d2e3b6c42a805909ee1e0c02d88af045616444498cfb0a3a) (ReplayFast.packedGroup 6 0x4c01f85b1000a02b40908b6113ca16640b28c7e815b16c40028121007e004c41f87990043165401f801310e620ac5f180ad15363b8c0778020824304840a681d9002600fc0ed8b2315aa3a6a0ecc03f00262ba40ed814d83b2048601f8013029a077c0ed8dc7094e1e5409041df807e004c57481db8b6200140e2cb61113d05362d88005029a00fc00981c5153607743e785b1000a004c0ed889e83bb0e3c6e284a9094e2db46a68aed024203e4281809318c507160e285b1000a053401f8013111a227c0cf81dba09620aa0e2c5b1000a00fc00980f502ee30c444f88811ada1f020bbc0a7113505962de88ec829b004c01f883e81eb14f40a6821b0a9d00fe2d8800502ee216c07a803f153605dc5b088351042412c0cc8164824304846a640f58b6200140098799038a05dc63c86d90c9e076a01fc03f1ce616c400281dd16c203d20eec5b1000a004c3cc8c790db2193c01f817703b73184410904118a907660098e74807f05dc0e285b1000a071c4ab8b291186170c63f8991007e25e44b0877f0fc5071e0b08b60838b05dc2d8800500261e646308c790db2193c00988211136070e1378c870d96088428d846282ef10bc0e18a9b0b62001428c8177054e33ac5b0858d1aca3d2463f85cb0b32167c32787f7123e139c0f1867a838710bc2d880050a322d840bb82a910d90686250823483272d84423418783d63b820bbc58d05fa15d42b98da682cb10bc3dc41638a862fa20b0c42d17bd05360a1877c828b0e4c0d0414384be001208bc0c118e5043e14684f4821716c4002410788120fac1fb87f281f717ac77c4017802e207207bc5c5120631fa07ac89510b6160443640ed9aca2f6a06cc58d16c2238c35140ad9fa21f02053c37b1f41008e011885a808f011c1f38a5e80fb02dc03e40a38a2e20d204ec51b1e99019e2de85bf13dd011e023850f0a2e257202dc1d504b101662c4868c808f297c1f3895e80833e046ad8d65052a2be2014c46d1e5a0d642b6402783a629e2011c517116100761828de31b1a15441a68e0a803308ac314401389ca00a42d8800500263b8c01184eb1c5e12f415c82e9008200645e580590b620014009802304b612f415c8ee309d6009c02d8d9514f100662d880050026008c25e82b91dc60ba4020859f09d638bc014858d00ce16cc47c801d10aa31f2009c0290b6200140518ff109d623e4009804710ba02b42d78e2f0b1200642ca8b610b6a1b345f2890b1bba217a00cc5b1000a204c73f85970d9a31fc5f288d11bba242a009c0a309d63fc401485b1000a027471785890b0a127405380d90032036445180131a7a1b5c35086cd17ca1b3c33b80ed01ea03dc2188be71d1a38ac5118f43127903de65083de81eb3b04078891c81db40c41b790151b6e045c17f831081b334f45b08559175d006601480a31fe213ac04e80a71a7a1b5435785950b62004c4518ec101b210c47f884eb1c5e162424f849d092200640d689b903a23bc481484c50fa22ada00cd03106de4054188844d09121054679801881b334f43668be51d1a38ac63389ea814f16c400288f91d7616e42be86cf12220f2c54740a3805216c400282c10146029c47c84eb015b16c4002801d10aa0164409859718fd029e2d880050052028c160849b09d60b9c42e8f2716ea026c5cd840081470b0401485b1000a019c275809d8b62001400e88550af9019e24d84eb05d208c40ef8d95122a074c58740598b62001400e885516c1011e00983f51d81010612d854f0a7a34cc02d8f08807f0fd44e74023893e127412d8ee319c203d44988023155100a61628ded058a33ac54d82c51bfa040407c85b1000a12f42c28947004602747d68dd2804f3fc427582e9046223c2012c3ed1151008663c86cf0cee1724618802117ea15fc42583b1055221ca010c5b517ea1b3c35388731a8a212a00fc8210a2e20ba00ec94f1652254c0a18950802f0fbc4f940138f8a143c3e14005800a139c0098017000a1184089854f04b615043bc85a91aaa2ac46ca8dd10d1a070c77183971ea600741bc80ad0e090076009825b000a005c7db854f1aaa2ac408985a90d1a3b8c00f8d9503863d4c1cb8ad709d63a5c76d80ef070a0074010889d10b20924452862710d5008674b8e7504923b6c37381e50d56165c50c886511423e8c429401d9cea3a5c76d801d185a21aa00ece971db612c200bc00509ce00942d480210082004c002801704b615046c7863b04a609ac62c81c9004e0504803801c804f092401f802700521bd42e38b3b0b2e28b2020c013000a005c01080251c0e16a412d85410ef2368c023836d047e01046148148807f401c6858ee70dce1aac44e8e651ade28f2014cac7133e3912013c93702c6067c4478511111900962d48005002e40bc76885410026096c3bc80251ba2009c033837f05d9009e2d48005002e004c6708ee301ea011c322802101fe092415380a7002600142a085a9002e009477180ff004207641538c3b070a338407a80470c8a03bc01f801304b61de400285410b52005c81780251ba23b8c07f802103b2009c5c4837f1876338407a80470c8a00a411085691c460162014c38501de15b428d8028804b004c12d85a9000a005c771864501fe40bc768825304ae04e405182ed15ea15ac01240a380263b8c2d4825b04a609ac002801719c2)) (q (ReplayFast.packedGroup 6 0x2df4039800b170a080c2af811680172df414780c7169203245b980c514f601540658b7f17060ce4058851b00162de46dc831306be017c33682010cca2ddc79d8d1f1671002e018827b062a19bc336805f03c2195c33281ff055e1a947f14007818e2d240b780c916e601540658b7f067202c400385ed0bea17c432c8673148602441af8ba316e20a241898b871709001e0638b4902de03245b9805501962dfc19c80b100160d7c1b18ba3062615745c281bd16e2290c003865d012106f65c38b37099a1cd2003c0c71692031453d800706d102460658b7f01922dcc5d18b85067202c41af83130a020d8c2ae80c7169205bc0628a7b01361afc25f8b370aa22dc42e680910d2e11141ff8f210b52162a005c0c71692031453d805501962dfc19c80b10cde19ac32e81bd17320d645b1800b0236048c59c82cf07822e82047cb83065a0d745be808f153206f606280c916e6080c0ff8b8516e240d4478408f97060cb41ae8b7d01962dfc19c808f0bf617f42f88673069a2dcc06980cf06d9023e5c1832d06ba2df414d8093011e29ec06780cd16e62d2410181ff170a2dc45c385050626307401a815d16ce2af47bc81bd164d023e1ae8b7d06ce2dcc069808e86cf0a6c10181ff170a2dc45c383130d79023e1ae8b7d011e032c5bf833901622d241b385ed0bea1a4c339835f06c60c4c1f183ff088611141e0852705b22e1426b841106150d9e1b58b4886bb032c5bf833906ba19bc33685f10cca0d9c5b980c901a6033c54c836d969229ec1b5c02b06d33fb45c0436781962dfc1008b77068638341ff8403166a2ce21aec0cb16fe02c41af831506850cb60658b7f17060ce41968a99018a03240638a7b16e60d741a68b7d05ba09ec5bc435d94f62d240658b7f01620c441ac434d81962dfc058835f06260d321acc0510cde19ac2f88b990006018a1a6c3e301962dfc0588363174615745c284cf0a020b646b58550865b032c5bf8b83067202c4036832d15e2014c0bc85ff0c1219ac34d835f06260c645be83e307fe110c1e28b80865b01b40658b7f17060ce4058832d1692033453d8051069a2d8c8018b391a622dda1a6c0cb16fe02c4335835f063e0d0e16e8b78866329ec01580cb00fa2dfa196c06d01962dfc5c1833906620cb45cc433181962dfc05885ed0cd60d7c18f8b7917020b7c53d802b1fd50cb6028831785ca29ea06bcabd01ab04145be40d18a0a3f64263855a819702c406580d1153229ec015831700c603545a480cb1532035c18ec15d1579035e5c085ed0cb2032c54c80d51692025c06b82e116f60b9c5bc8e77170604160ac810516710c066dd8b3881af2df406b82d185c22dea06bcb810bda19641808b8501a229ec02880cb153201b406a8b4901ae2dcc04b833d1eb60b4405f83c1078612fc5bb8b831986176c1c08028862f034453d80d516920c460978b8086032e0406b8b730406034453d805101962a64015806d01aa2d240588fed0bda0c045c1834702de17fa180c0d101962a6406a8b4914f600ac7f683010617056459c43018bda035c5b9820301a229ec02880cb153201b406a8b4901620c0405f85ff16ee05ac183cd3115e10c061a2834116f62df41b9831c8347049455e40bb8cd6188405d847d034608ac70d42ff8e2a004a17ed00319250be6207858285eb066c2148482840f01c410342c78a560be215ecf510ba90aee1188b728573143c76642b3985e20fa02dc58700b50ac679381188557038414c8a5c854b22340cf883e854706f40fa8d871a3109861308ac313c90a862ca8c7e853b0fac5ee429785823fc424d84eb09ca363404d83650c860cb20ecc37503b215b2142c31f1806330204ec6cf0d9a1a2c5f2809c816b02d452140279b2a009c48a427b866a0c5436d42798c1e19641e483431f8237fa132c03100c6325405c8b4a84c32b0c509425f8f6e08ac3e241d59752075424341e78b0e079a12ac29705d9087e5bd83431705087610f8f5483f3067c79541f78b4607e40fb821c80b3161402c424b8b360982051c0a31085091e1b78487174a2ea40f5846e83ab3bcc0ea424589360072121c5bd0b82281a0ddcba71081044e0dd81128483163c57f423d84de10d40ef814b0af108d65f78f14845f10a4216886083f307e410ec2411c0e086e76786c31b1e095410bc0a90231083e241847f1dfa3b120fbc1f701f216ec61d8ece83f340840fbc1f71de22b1476741f784aa094c7c8812483d7026c18083671c15079e2c48ac083cb2d3420a41d598ca382a0d3cf9b0149044e2eb8d930ad901960898bf705ae403c81990431c9a2cac0ea8453054a02bc03281a683c7145428f8cd083bf052c6cf41dd8d76314c37641db88620eea0ecc51b179d05de3288c9281db0afc076414d818611a204ecf75013a36f2090c423085227f207bc423085221fa077d04d1b3e055c6ae403f8a3210bc07b40218b62004c01f80ad11fe00844b6819f000a25cc82588bc8043004c01f80ad11fe16c4002897318f21b64327802115d22a6c3ee81991d22199a010c013007e02b42d8800512e62d8473a80ad002600fc2d8800512e623fc5b080ef129a2a6c0ee802081df02b4009803f0b6200144b98b6118f21b3c33b812112b62a4c63380ef1dc61f72090c0ad002600fc2d8800512e6165407a81770fba16dc4b240ad885e) (q (ReplayFast.packedGroup 6 0x2a6418f8037001e01ec5be828d00fa0ab41f98b8080970c7c2fd86bc801f29ec18f803701622d244788091157a012c05f80c516f6049c31f85af001e0f4c60b829f148d031655e811b014a0e8c08140bf957a038409340bb95320b945c08e0916f502c608d8003062229ec0588af1023a1b8c55e40b181622af40958b8081630c4453d800300d1026e18c835e812705745a44091825a2e02044c15d012100d60ab8b38805f3a941ff840f1c1a2df2007c3d7024d002e16e8b7a800f11f409786231fd9000e0658b7f0162001c5c0800f14f600d454c80c9018e2dcc5a4847d025e002c5bc8003012600bc0448fed16ee17cc13f816d1ec9024e19d8337066a2e145bd8b7d079e0f541938de08113000c01a8a9900162de40248b81001e29ec0638b49025e032c5bf847d01922dcc00380b1005e3fb47e285f50aba157c3398b8506be330c1898bd1098d00be00183c100162de401a8a99018e2d240078a7b000e032c5bf8093005a00bc55e8b6701122dec3628af107b20f44155400380162de45c0800f14f600d454c80c7169204bc0658b7f08fa03245b98051000e02c404b809301122dec19b809b170a080c2af8ba31fea3f143358af1000600b401780bf0bfe2af45b38b7702d203841268b390532297420690008137032c5bf808916f60cdc01a8a991702003c53d80c7169203245b98007018a3fb400180bb01362dda05dc12f00a205b405f80ba818b032c5bf803515322e040078a7b018e2d24097847d01922dcc00380b10be6189404d8fef16ed026e04d85db091e402a044c34300172e040078a7b006a2a640638b49025e032c5bf847d01922dcc003800b04ca17d43398ba304f62e145be829b1c3a133c6724035801e29ec5c0800701962dfc04b803516f2022408d8127025a382455e8b7b07ae0492044c089001e323453d40358112003c53d8035191902d619a8b7c806b024c04d8007013200d45a488d5001e29ec5c080970236049c0968abd024a03841ec83d10532297447840898126026c0038099006a2d2446a8b73001e29ec03680510862032c5bf80b114960c4c18c832106460c7c5be8b79052a39ac7b582f909e62ce40448b850676080c2af80b519be17b433185ff0a6614c40b9859b0db902d60078a7b1702024c08d8127025a2af402680c501c2136a044c313000e032c5bf831916fa0c7c5bc829505f22ce473584f31ed60224049809b013200d45a488d516e6003c53d81230a022dc42c581ff0bb202d40f986350be2337c478811b024e3404062c09701c20ac205ac2630eb22dda01ac00f14f600ac5c0800701962dfc23e8fed0bea19cc0ac8b39016a2de40628313063200d2062c0cb16fe02c404b815d06be2af419a80d4816b003c53d8b8100563fb42fa867301962dfc23e8007012e09ec0ae80d68123041455e405f96fa0ffc19a81771c19003e00782e516f5003e0628a99019a2d245c0800701962dfc02f8b79001e0c4c18c8b7d052a0be4185400f81962dfc0668b491702001c5ca866d0cca031454c80cd1692057455e8097001e023e0ac83ff20022ce202fc0cd1692031454c80cb16fe0c7c01b8b950cde197432b8f5f014a1ffc57883a31c322af201acf6d16f9003e04b815d1bb2035a005c0c7169203245b980c514f6032c5bf8b7b066e0154058809b013200c45b58063097e17b42fa85f10ca219cc005855d0abe2e14661855516ee13cc0b68fdd1fc62dc42828b7c8017032c5bf865920760f040638b4901922dcc19b805501620d841b18b7d08e21f9c59c806f02d202fc7fb8a4316ee2e140688b70800f032c5bf8b83000e11d45c040079706023c5bd8007153200d45a480cd00160cc45be400b819a29ec00580cb16fe0ce4058800f06be19b42fc86bc801f034c5b980cd14f601b402a80cb16fe0ce4058809b012e0c4c18f81230a022de45b882950e9a07fc18684f3001e18d463586390be218043038cdf02ea2bc408d8b3901ce0ac2007c1ff052a01540f881b7036a003c5b38983073e017c05a817502f22ce40738af080bf197416783c10792340431f8af0806b01b402a80cb16fe0ce4058816f006a2e64301866b00be0d7c53d831f05d22de201ac00b01962dfc19c809114f6033c5b981ff16e2045c337866d0cba19942fc803516fa0a3c18c8f5b1af60bdc1e4812996720ffc0aa8af0806b032c5bf80990a0a048c01a81fb16cd048e189831f170e0a545bc411781962dfc058835f06c60c4c18c855d037a2df2048c16f0016146c0658b7f067202c404d8a4b149a017c337869506be0c4c18c832106460c7c5be8b79052a1d345c383ff040a1114221859d17f1017e01585f106d1002e02a80cb16fe0ce40588b8500162dcc06980cf169229ec0488b7d051e0c641af805f0cde19b408b8665058d02465c2800b16e6033c53d80d3169201540658b7f012e02440f086d30cde19ac2f881170d26337c29784470236048c09483c1034507860058b7301a62d240b780cf14f6032c5bf83390162026c2918527050a2de408b866f0d2a0d7c222831307fe1d3208bc0970cba17c400d8fe519be0f04578811b0252068a048ca7b00562d2403680cb16fe2e642f68368801701b402a80cb16fe0ce40588203174619ac2ff900316c605e45bb83071671001e0478b7b00aa2e0c0658b7f0192031c5b98b49000e) (ReplayFast.packedGroup 6 0x19ac2f880b516fa00dc54c8cdf14f601a4371813d15e22d241e3816b001900de1938b4680570b745bd803700562e0419b804d000211c400780bf14f602f402f80bb06be2a645be831319be0b2c2f98687097600841fe83c107860f1c5c18af105f218fc59c8159169102fe1ad800100061b8c09e848e80572e0419b8003052a28545be80b50cde02ec53d813d056a2d24687802b172902ee0008471017a017c015835e816b2e04007865d0be23d6c1e080cb14f6001e66f8006806f000c01b8295028a2df46878a990632026c1748a7a806f0e8c5bd800f000602d41748a7b006e02f45c08337000211c402f835f15320c4c05d40b5876a0e8c5bd8b81066e0004238800f07820fe434186850cb219bc7ad8b7d1b7e112c1a885830f4e0c4c54c80b706bd026e0078c8c80bf0ca45bf8003168e000423880bd0011012e1ff8152806f19bc2f880cc80530004238800f00bd00261898327016a0d7a000c0370002000c0048325168d0026000800905d629ea004ca9900da000401b834900122de4007800300a2337c05985ed0be219641708b8116f639dc5c1804b070615ac2b38b73170a080c1a28603199e059c1e089e90a8200a2025c00f0626323201bc037000f001c54c4037800600dc034800914f62de45be800f0636323201bcb7d00122de4000800f00062bc417082eb17022dec53d83c7006202c47ad8a990cbe19845a384d30bea0c4c06f8fed19462ce401b8b48805f0c4c18d8d0515310026173800196fe00245c0847d169200040178b82801300045c18009005f060c00181ae80570c6454c4009805e2de41748008801b196430782cf001a0422004cb7f169203040008b83005e2de4026800f14f6001c54c802b19be051c2fa818d0ce604145be83350135001e0018c5a80032dfc5c08475086200bc5bc804d0012003c0038b4903662bc41e2800114f60b7c09e83dd0fe100060078001001500de1ff8ea4800302f40bc800104f2335a003cb7f170211d4218802f16f20134004800f000e2bc41e280370fe22aec1ee8b3905be033c5a9403783220ba40a3402b80122aec185400782de2dfc0608339170211d40178b79001e000c0348a7b00a200dc369835f0aba0c4c6878a9900da00ac66f80070bda02fc5cc403782de0304007866f0ce20d642f8862519be33544e88a9904462d9c6368b72805f2e045bf800f000600bc5c18475067200dc5a4804b15e201a453d805f992a17d433980d2809705bc060833908ea0f1400780c506be19bc309810c806f2dfc0178b8306722e0423a800f000600dc57883c5009605e459c8ea502fa0ffc0d58443027a1a5453d85f11929012e0178b8317022dfc01b8af1078a003c5a980d109a62dec2f98c95062d00de0018137197500be02f8b490dde000c153805f1692035c578818316fe003c53d8c95035617b43078651005e2ce406f83c1009600da06bc63f00d203aa02fcb7f170211f406080c501aa2ce407181891b76017c62140d58006056406440d3818a1b6a068c6152075031600183130189033e53d800f0006134c2f980cd99be032662d8a98817f07f4113823316e500de23283ff001e29ec64a85ed0ca238345be83511e163c4c2364009970200245bf8037017e2de46b280cd16f60bb406480cb878e032c09c8af0819b003c1728a7b192a17d433980cd04f62df416c83e3099e0c4c5c2833b0db5032605f8d6516f200dc5c0800916fe0e8c00780c916f60b9453d8c950be61a1c1fc80cd88fa11d45a48b8306aa302a064c0bf16f22e040048b7f0746003c166903b05da197c34383f908fa11d45a48b83027a032205fc037170200245bf83a300060afc15b82e905ba29ec5bd80910177003c66f85f50ce602ec1e183c717062bc431f8b4902b22e5459c831905f22df205dc00f19be17cc34385ed0c1e02c41fc8b7d08fa11d45a48b830c7e0be405d8af0806f002405f8b7b19a60f045c08b7f0746003c0018b47153200dc5bc82b705d229ec3d780b109a61a1c5be83f908fa11d45a48b8303060be40d58b39026e037c5784037a07600dc18f81a6817f334c5bf83a3001e000c17282dd14f62de46b28031192a0f8c5a385ef16fa2a0432a80be81970f0c1e38b8316422bc2064c1831465031e64a8315051a29a42f740c5863e02465a38a98801303fc17380c716fa33ac6b28b8116f202441d1800f0192002460380c501962a6418d87db07d61f82065c09100062d1a062c7d70fdd00265c08b7d001e000c06482eb05c229ec5bd80c5067a2e0c1a58c0d08ce2c841c18b4902ce4064578853701722dcc1e38b8504060022064c00f08ca1fe45c140c781220d241738d651e420eda062c28f001e0f0c7ce80b116923b7454c409181220b4205fc28d055902465c083a3001e02445a482bf16f20edc6b2828b071e3e745c1836508ce063c0c682508177037c59c4091857e0242058cca519bd02465c0800f16f20edc6b2838f181a3a9431f8b8316722bc41e286151ced012e6038004801f000c08d80b11692003c0258a7a801f003c021c2eb16fd003e0588b490236000c0d4800f023632fc0588b4902fe2bc40078a7b023e31dc55e400f8122003c0938a7a801f003c5bc811b0006010a048c0b11692046c03ec0031971012e65c8126801f003c08d80b119da2d22007c0bb14f62a6402586570176)))) (q (q (ReplayFast.packedGroup 6 0x6c19f816f006a00ac53d8001157a0ea4146800f05c63e745bd40378096006a01ac03500360b840258b7a806b022c01a8a7b00022af40178b790072006c00780630be61a1c5c084771ae900d60038b7d005e2de4146801b00022af400782e316f604fc5c0402f800200f455e401b800e2df400d833d066a2dec5bf802f05b62de2017cb83000e2df400d833516fe0d045c28b8100022af40178a7b005a3fb42f786550bda18c400183a9051a0ab4189831b05e22a640ab807516720624532821316e22dcc0db8e7116cd00be0038b7d00360cf45bd833505c62dfa00dc02f170a006c5bb816d17022e0c0038b7d00e6000455e8003008629ec01680b9006a081401b8a648087000c0068c69153100be017800d153100d60288034805f006c5bb820b02da2e040038b7d00e6000455e802f14f6014401680b9006b31347f6402f805e2de400d8b7704162e0416f8b7b00aa00d41948b7e806b001c5be80730006030423e80351ee100260048d0e805f006c5bb820b02da2e040038b7d00e6000455e83a9005629ec017805315e2057454c804d000e2df41468001157a00e415686530ca20bdc1ff815702aa2ce2017c00716fa01cc5c0801b16ee05b4105802b14f600bc0608042805f001c5be807302da082c0158a7b051a000455e83a90072180c32b802f055900ae02880b9189a00aa00dcb811706001c5be8001157a000c0c7801b06961f945b8804916f200e41d4828d00be29ec02880b9005617b42f785f10ca21954156831b153201d43a88b85040e0bec0b4816b0251017e175801a809b0c4c682404980022af400d803d8652057454c401b9702001c5be8001157a003c0018b7f001a030423e8a99003629ec01680291fda2de42fa8035809219cc00480828037003454c8b8116fe03045c1800716fa000455e801b16f60ba45bc8315006a0c543ff401b800601d43a88b85031e001c5be8355015e1f941088b7116e6157c08782df16f10036000831c800f000455e801b153201341938b79064a2dfc0038b3901ba000c0408001157a2e04007803d0019013600d8a9900060212003c007009900d632b866f1729001e01a8b7f00362a641778c7114f602f4003403580362a641928e1e8037000455e809305de00d400d8b830306017c59c840f02a100d601a82e3006a0d3c5c08001157a2dfc0ad8b3918262bc402680b706720f14034403585d62dec5c08001157a003c5bf80b702b6057c59c8c1315e201dc0448b8308ea00d2044c40f06a2053c235407780022af40078471006a01365c1840f1a7d00d61e3833702f209e4026866b0d060d8c1af83fd0a2e2d8200dca7b0166001e5c08b7d00f6000455e8a7b005a0144007800300ee2dfc23a833900c63f142f685f30bea196430786630d0e19cc791835f15e20c4c00d808916f20ea473b83f916f60f0473383e305b213cc6ad84bf099e00d45c280af03fa14d421f80070ece17fa00dc6930cb20ce423a8b7d00022af4007834f06a62dec5c283c300361304290862f07f20ff429185b508820a441d38b63185502265c0807716fe11d453d8339001e000455e802d00c617d4339835f06261d341ff8a7b17022dfc0008abd001e00b403185ed0d26196423a83391f8a0b745bd83c30c5e0b4c2218441052605ec125403580022af40bf8185006901de53d82e71702000455e802d001e2de403185ed0cb239dc168406d994a018a034c06d00022af4007800301b605e462f81fd00ee024a02fc00102b62af2026c0db079237e46ff404b87862e02003c2dd000d00de0008abd0306062401ac035169100a664a86c904f5001e0008abd000e2bc406d8b7916fe2e0400782e5001b29ec64a85ef0c1603ca003c00702fe329c5bc8b7f08e2003c53d8c950bea19cc13d8b7d05b2133c2738b8517460aea003cb490002001c1728148800f000455e8ba1006900060018001001a2de40038af100522dfc062804b1c3200da025cceb0c7e123a014c02905a100c61708b7e800f00c459c800701aa2d22003c00d16f200040018007170612145bf80c50dde00de53d809b0191001e0188b391702003c0018b5309a617cc00386eb14f5001e0078006806333f47098b8302f22e041e2802916f600345bc8001001e2d2424682e314f600ac2f6860f021900ae0188fec805300345c0800108e2003c01483a3076e03940158af1078e3cc434186590c1e09e47ad80df17060c045be402b805200341db80e51aca33ac1d18b7905162e0400780030c7e05545a48b391f3a2e0c7ed813914f600c405c80630bde1954052815906260242014c003019200ac000802906de2dfa015cb81001a2de40078003168e2a640158b7d063600dc5788e1914f6337c05885ed07820f0c328863f170637645a4818d011d00de0158b7d067a000c5a38a99001a2de418d8b81001e0f1c6678ca30cbe0ffc26980df15b22ce2015c003168e2a640148b7f059a000401b8af10056087c2428b4902b23e2459c403780522dfc5c0800d16f200040078e1914f6337c2f686591cee2e0c242818d01122d22015cb81001a2de40008471001e0f1c667865f09a61a5c06f8b3901c636ec5c181790096110a014cb81001a2de4000847100060cdc06280b700520d7c53d866f00d219747af8af0801b00341738b7e801b0b745bd8b81001e000c19b802b0cde) (q (ReplayFast.packedGroup 6 0x2842ab40418a1239842864039822a16bc16e8224803330145fd401793ca23641378916800b010400b8005011e011c01c8019002603fc58381cb1545006600c804913be14544f540498a22143c4f040198082005c00c8b6113de27945508e648073023c01c8041000a0064275804916c227bc4f28eff1cca0a9c0e48d6517ae0082024c00510ee13ac002851110e5011e00c878d0f0e2d84288850f0f0a13ac43c40058082005c00c85b1000a09dc5088a6701fe3ee46b48e74808316c400280470b320f9c02085b50daa1b343578be5009224244d68bc100a2020c05289aa8093011c1f38039010e166400c8bb7008e0f9c433404790ee011c2d8800500322f2c2888b60808f21cc020c04f009213ac02380190b6200140338040809f0f9c01c808709d60124023804e810f3bdc31d8ebe809f166400c8c7e80932efc01cc5b1000a005c0a080ff1f72096c54d83b9046a161c1df804f19563dcc12b8f19022206bc0408a88802f16c4386804909d6023c01c85bf0032021c00b850f18fe13942cf408790ba0124275801916c20b141db839503022152024c08f0072012442e801917b22d84287809301da021a049cbb30a260fbc4ad408790160fbc4f0403990ba012401c82c5076e0e541c9801301260fbc04340938e121c52043c7870e29012642e80190092041c047808707de27bc5b085150a3227ac076895c810f12b440c8b610412146407687de8093006404785110b7e01065b08c7f0077166443e403993be0fbc4044019812600e400c804100760f9c2cc80491b020a9c047803b0b3216d436786d50bd225244688bd703c6376a024c423132d010600c8039012601041f78423009225a45e487fa809316642da86cf0d4e37cc0e48ba50041010601c8093085e108c5d28958803300e400c803b085e108c4ac8041139500ee2168980803300ec01c809307de0f9c2118049132613942758905132a00644cc4049974a108c2178b231f721f62020c14505923df41ca82fe807700e4049896908462efc501403980820fbc2cc80391ab635946b382a7058a00ec6c080ff165900ee13b8b8a807301041f380930c7621b4020803b07ce166401c85c7010e026c3b6876b13560124052c4e7165d026e27584e5136e1dbc3968048810f14a424b859918f21bcc36a83c31d1100e62e385c9135a25443b8877309d60c4c27289bd007226d201dc041012618ec04d803b110a1faa01dcc790d9a2f9436a85e90d5e1b3c35986a7012616641f383ff0b9236046f980510076021c434851f01f5021e1b78d2b09ce07645e78431119a088437c890c8083024c31d85c90082021c5e6809b014a165463c86cf0d6602c41d28d81015a0a9c4c58f7709ce0bbc73c8986816310b44c440ad8b8e0e943b0875f00910296216898e8137172401089511652072424a8aca810f026c04980a506de13940438332814b01040b0409b80820b040b040938136023c049409b808208ba049c0930852280437989fb0a52147c4fc84e70241024e5088473140227ec4e48595084616d43c8878f0daa1b3402486af17ca259c02884e713f102465278c00811f30cc002408d811a1edc0cf87be811b06645d8408b8b1e3262044cb6f16b1021628c86a708560aa45ce4041872230f402040498a1e31e42ca851f05720a8436a8aa50d961bcc100842f0bd201242b0408384560ae203eca510dc901de2cc85b30dae1a843668be51c663ab47208437204e14bc2968eeb08fd01d612e81f680db166414e4069873a0c22031c41f19cd017e2a28ffc80a3166c261404d87ea2eb2025c1430efd010e31e8186807331e436a85e90a421b2c71580391d5e2a94021404981860ce417e404382f60ce4100814c807b15bc2e9400f99a6003a01cc5211d6100de524826f128900d618980ac806308ac7c2402f8b0e0e5410d402d94d609d2014cb8f1505006e41888b304de2112007cd67048d00360028a48801714542ae810b113e16542da86d90c9e31d46178c8711ad002613786ca800f3acc44740039e320962000c00306862e040008abd001229ec0168003000e2df400783a9018e00c2004c2e5000700a40058b7b00122d240038b7d00022af4007800316fe00346048a7b005a02f4036400d80062dfc0148b7b000e2df4238800d18e22a6405b83191f3100360018b7f000e2df45bd833d003629ea001c02900162dec0048b49000e2df40008abd001e000c2388b81001a04ec53d80b115323d6c194865f16f21a1c6ba4003805200245a4800b000e2df45bd828f00022af40078003181229ec0168b8101622a647ad808d0652197c32a8b790d0e1ffc1d4831307f639c4056402980122d24005817f000606bc5bd8b8107862e0c0048b490016001c5be833d08e212145bf801b14f604ec006401b80122d240038b7d00022af4007802d017a00a40318b790bea19cc1af8313063240e454c400d801201f45a4400b96f62bc4308800716fa2dec5788f5b00022af4007865f09a63e7a004c01b005e2dfc23c80c1000e2df419f8001157a00245bc8039051a0c541af866f0cae3d5c5c04009801600bc0068a9900362dfc23c80c1000e2df4001828f006a2de45c083c30c5e19740044035800e2df4147801b005e2dfc23c80c1067e0c541af866f006e197431740098cde0022017cb81000e2df4039802f16f2) (ReplayFast.packedGroup 6 0x2062568c611cea3f4c28488210a360022026c081010a023c0268161085a0dbc436882304de026a026c08f0e56021401d86d10d9e12b42c6804d0d461464288808d10da1e644568d5906de21f45a08c20811b00ec36c864f011a22640e1882c811b02c4411882f1042029c1bd808d104902c601d86d90c9e1b345f280091bbe321c28d843104420eec231889a810b023c01d86d10d9e163441b842d103e211c7878085203e210c41a902b014e0dec41c808d96263082040c08f095a003c7a484230102023449b8192811b108c047803b0da21b3c2c6804d00ee1444416808d11590206047800f095a108c058809f106e0dec059859516c216dc63087b7010236da059c08f108d02c60078423011e3d2401d86cf0d161b44256804d00e6146405888330f3222c4436814b0712345420382ef08622eec7bb40b1811e003c2798595011a208c41788210b6e0dd43da8d51010302040ea408d80761b6432786cd17ca1b3c31e814b0012412c6ef8c8704ce09a428d8347040606540ce8221046e118c3998632811300ec36c864f0d9e1b44414883d011a023c117889501123c3c0048c871122146c11088ee811b00ec367858d011a003c03b800318a9023613b883d10520234825808f1129027e642809f106d02b644d80728143003c53f84351dd9027e04783ff083e01ca044c861010a213a008c003011200440e78020813732046938df4812f027c1404081811e025c032c25b0a7a02047d68064812f023c2f18f090a7902062a78d550a7a074c784407587e2120202ac1db001d014e41b88cb0505013e1828de30a160854802404d8b1e413a022c637091d00be001822e803305ec00585b102e206b401d86d90c9e1b5c35086190d9a1a043678677045e083c19c80450266021c4b188371b5a245c00c8511005d011619c817b008a0a1c043805300aa1c041e68702808b1f5421b87cc805f05ec19c835b0266021c55689630ad22d942e7820b0c8e324200cc8371236145402640039ace00bc5e48cd3000613a403a400380060dbc1b8808f19a611945e481ad001e00bc04680190b1a00ec02286cf16ae09844b3851500ed011611d8d688033119400c402f857e0b24017896f1a9500be2728bc9057e334c1db802f1a95000e6b3804500060afc0278c1d05d9013e15f832a808b2f2465f8afa800730f400182bf06560c0c5e48afb197e334c2c48509013635a200cc0fd0031000e02282bf077a0e5457d8bc919a6000c0fa82170105000e2c380150382020404b8002808b0afc1db8afb008a0afc79f8bc919a6161c35681c1008a02046258003809e023c001409b81360952027c125009e046204fc22b10ad02660098a5b1a9d003e04c84e9013e220404c888309de221c047888b0a4220ec0078515011e222c2de808b11d5026604c8888813f02642768888813300ec36c864f0d9a2f9404c808f1116209c41d8e911bbe41040c884311d1621fa04cc08f111616f405080991d720a8204cc887013e023c02380a1111616542de8c7f0a2a220400981cd0396126c27282c1131a220c04c8e2b010240544978cae814b26345ff90148143023c007409f97aa027c0478b611115027e04f85c9011e222c2ca85bd110e3c14426409f89d6027a007c0f717aa003c42f4071867201c204fcb3f109901be339806e81370d5c663409393ae2492048c43900e1021e10080c300e100fe1f5803e8107308c10a8e0080f720bc287882c80ef17040f7407380760364367403b811e01cc63c803b0b6901ce2da859718f201cc03b8d1d00f61eac6758aed1a9a0e3c2c985770b1a03e466982b70cb62be4479888b12f22bac51f407b80e6334c03980771a3a31e45a2888b07b610c4211807300ee347463c807b168a222c3cc8ceb054e0e3c2da85770ae615d42c68aa7036225cc17981a1146d01ee3ad807280ef31e4047889500ee023c03985b918f20fdc55f87c880ef023c2da859718f2229a039c5b918f216c40478fcf011e01cc2da85970b7231e407a881280e7023c2dc8c7910da1d0c1fa87c904b6019201fc03f00ed00ae01f802a80e300fc64e406f807e1822035c8b10456211a033c2ef00c50176528809080af13c425d82ec80a31cf41628057020203e462389470726014202bc2c500ae37f200cc019035a25ac1188b5080a31c5425e404f872a0ef2024c92f002500fe02880490d9e16d42cb872d0b3216e463c803f0e821c840b1872507e20fdc38e8abf0df9012604787130c7a1c5c037807104d21d0201fc04900a201bc039803f09fa1ad435c86d10d521a3c63c85b50b72370c00282a719d6013c035877b1a2a0fd402e84270e1d013e028804f07e2023c3cf403f80de01c404787b10e2e00fc028404980a21c5c024806f00e2023c3d8803f98f21b3c31e803e8093023c02880490d6a1b4463c85b50f4a165c272872c8093023c02480670e810126028808f00f61ecc63c86cf0c7a012203dc08f00f61cb4271872880f701cc03884ff0e8101e62878d2280d701442dc800500d62b5a033c05100e601c427d8c7880a330cc39d404f811e1dea024c06f00e21d2c1348754807f09a43a34035806a072401f8313011e3a6c446889f107e0a942de804f05660124820882a809319343688048809f0c4c2c682870c96193435186d11136012673f84e7112d011e03c807b013e))) (q (ReplayFast.packedGroup 6 0x644218832f00ce014a00bc371060a01141974015956a0dc4047825b1eb236dc6958ba90a760194659827d009d004e005855d00060c4c01d808f002213ac00989b30f462254026893a802700140058013011e13ac001822f062600ec36b86a1000e00442d88019002a09ac29e8093002e009421b8f42804b004400b89350ea600fa00cc00b09d600ec36c864f002220a404289288027002c0018313011e001400884eb00262234008800309d6200401d86d70d4200643f480250d3e40940388984803300540088003011e13ac400822f062600ec36b86a10f9e2d8403a8d5d00e20062009c0111366203c03088948017023c0058049011e001401780470936004c4978bbe805f002c002808f008e00bc00780490936004c14b892f05de2254036887c8093004444f402f8016023c00380050022091444f400b800a023c023803b0d9a2f940038011001600bc04c8896805f16f4003800b0b1a00ec3678003005e08bc3518005011e011c007804b09360122025c011135602043ce4049801e000c117803b0d9e1a2c0478007000a004c14b892f05de21d44e68eaa805f001c002808f005d002e002808f000e002c017c01d0936004c03781cb0582029200ec0070b6213c2005c5bd000a023c0238003062600ec3668be50d9e001c008858d0016007404c83050b12104c2188e2b143a1e844d78fa5009a3212005c595000600ec3668be5011e003c01785211c563a647ba80a104d6218429e800a805f003c0018005002200bc24d8048805f003c002808f008e000c008802f05de0a5c024ca1d010226ba017c00f00761b3c345808f002200bc4308a1d00c6004c4978966805f0044040806d135e01244c5400b810216dc3df400995d2356c591400789ca139c0038005094216b4008808f113600ec367858d02ca1a8c008800915de2ba2004c011164602b2003c4e70006023c0028007094216b42c5803b0d9a2f942728011001200bc025851b113e002c6f3404b8942142468686fb074203a4041400b886200241b7847109ca023c0088005000e227c00589e10876003c1828c21065e0b0c65a848c80171b2c0bd831300761b542f4801100161c9c43985630ac210f4116820100a90026272808f0022001c01d86cd17ca001425080091bc6146c44f8de715c62232004c003045e023c0028007094216b42c5838500761b3c34584e50022003c37d8261080a0bbc10c4007800a128474f8f27001e13940478011048616b42c5838500ae012c2ca84e7000e08bc3ce8c7e800f001416b800709ce128427280110012017c7d782b306de3c9c0078e9f0b5a162c01d86d90c9e027c140828704d60644246845707a202bc02d807f0371012e04784e5002228844d9841f0096139c4dd8a390016391202bc0050942003c047803b013a00ec36c864f09ca0044273893b0cfe28e2004c00509423c9c74f808f09ca004421084e70159001e250854703ae396a002c00500761b6432786cf011e00242c68057000613ac11788f90d46001c75d81bb208201ea02bc0050012023c009803b0d9e163411f88f91aa608bc35184eb10a90026002800909d6023c272806b115a22c431488a68013001427585bd0b2a01dc00488550af5002603b800509d616c400484e5058240541b78e2518e2307402b4077800a004c00284eb011201dc0e58739177e021a044c06f0009021e42a81c680ef0e5c2d78c17089632c41cb82d48013004c002c005011e000c0108afd00ee002453b40778022000c73a8b230389002600280030042381c5e180050006008457e8e071cea00ec3678009015634d2004c58d00ed0016002808f0022002421681c4801300444314005800a2c94008808f113e31e4367867700121b64327882b126e021600880848013226473a801103da1f041fa8a8d014e003a002c08f0022021c0028e7511320dd4415889f001224da002c00500222b3472280110f95021e1178011000a2b347228011113e00ec36c864f002224dc4158085a0822232030c3f10b721b5c35086190d9e19dc21480110d3e066c54680f1076636b417a813502620eb419c806102f20e2c15784490d26194a040c3f11a7a1b5c35086cf0d1619dc077407188624024007406f839a004a02ac06f06bd013636c864f0dae1a841f8819f1e8607e41418287067205ec043400980761b643278c871d2a0022017c36f06062b4200ac03b0d9a2f943658c351c72146c02a40118102023c3958085002211c401d86cf0dae1b6412086a10c9e00bc00a8003045e022c038402f802211c4040808f095a3214423804d005e2d82042c081011e12b441788d7103e20cc115859518f215945b086d90c9e342423d8010810312b42ae8011007611c436b86d90d42193c047803501021c4440f88331042067c2ca8003050e0a0c4118201045209cc1f881f901221092040c01108e212b401a808f00761b6432786d70d421b3c34586770aba16c42c68429203e01c48158847009a000c1b888371f96077c00781dd184209ac15383b3061e1edc29e883880e310a423885b12082067c39f885b050e0a0c0018223045209b44368fcf03f201c403a404d907a00ec395883504821b3a00ac82110b609bc04b4011811212b4047804d0022000c00a80211c2e07240df80850a320202042c03b0d9e1a9c2c684b3054e359403bc077001d) (q (ReplayFast.packedGroup 5 0x66047801d0032005c0098049004720dc013800f001200ec115803d0061006600e8027001e164400c851f004601e44754023805a00642c8801f004e003c0184017803e003c01380670b7a13ac12486a30c96023c00b802106f6006c5704017803639ba007c00f009613ac01f400f811e005c03280010a2200740118007004a004400c8371003600cc0078058804b006400b80210022001c00f80550579005e0328047003e0194000801706e216bc288801d004a017c031858b058600e426d4025804a0e2404780190022172401b814b1a5610c402b406589d6008a01bc025002208f4010402380ca008a005c0370015019600f808f00320194027801b1411019628a84e50001018e007832a806b1d6c6198001071e35340808c33000600fc07c808f00c600d400b8a3100c9018e1c78d4d020230cc07c80631b89019e047801880cb013c2c780270dca1aa467582a71bd1018e00b84da80c30104600400f860a003a02fc397001d016e28a8ec880a313b40284057880e1a4434786410dee3cba013c42f004e000c02b40599eee0cbc0cb8bea80af10b40124055833e007a000c00111390146000805080a700043e34037800200da006c0010019006e000801a809f0004452404d8002093a025c00110e101260008c18808f00044a04045800228a2020c00112d500fe00090548077000478f403580023b1a017c00111b900b600088b8805300044a2402780022162012c00110d5008e00088ae80430004449401f8002211200ec0011155006600088b2802f000439e4015800223f2009c001138d004600088308017000447d40098002234a003c00110f500164e180018012002c047803b0db2193c000825b000a008c051801f190e3a440cc825e800b0044002800b0042072c7d3808f00de2aac01d86d10b1a005c594872b0dc90006002808f0022001c004849b001600840e58fa7004e2634009823100de2aac334803b0db2193c368858d04a200046818015002e01ac594807c802f00140088fa700de002c01081cb1556071a00ac0230146007c748826f151500060478007000a0024008849b004e002c01081cb1f4e26340098251000208c40378aab01c2386417f802900d225240398023014609bc00f4013815234ec10e4011803a0026005800909d6004401a88508013001c1bd800b0042001408984eb15fa00ec3668be50d9e023c00885b10b1a08e411f82a302ca002435187990e36004c016820d0a12010428d80a7034a1b2c2e881e704d610c40f24013a00a01640c5827c801700ec36c864f0d9e1a2c04780050022000c0058371002613ac0f58015002e003c6a88d2b008a) (ReplayFast.packedGroup 3 0xc33000201440024001803e019c001800104de0042001c003000900062de803f004e00042c78005006a007c0038c6f0b3a39bc0c886dd1e6a0082002c00f002e009c004800500521644026808f001a16f40058c0080130064013800f002a20dc0478013045600240118031190e146c2b882490c96010c7aa4015803e006c0478591004e005c0078045152a1b94316864b0d8219e400e826b045619ec6848053032a096c29e8025002a00bc1388387012a0ec46b8804f0b5a1394129800103a2016c0f48525005500961378066803b009c047804500c1006e0138017001e03c4029808f04b608c4020801b00b9))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22124 : (runProg 6 (evenMask 217) (s22124,get4 s22124 0) p22124).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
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
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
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
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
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
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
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
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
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
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h14 h20 h22 h28 h64 h84 h90 h91 h94 h100 h108 h116
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1539 90) 94) 126)
  have u86 := (R u126 (R u94 (R u90 Z1544 90) 94) 126)
  have good : Claims4 f s22124 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4883,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u7 Z1137 7),Z5822,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2306,Z3384⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z5286 u22 22) u86 86),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6835 u108 108),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R Z2477 u64 64),Z3716⟩,⟨⟨(R u90 Z486 90),(R Z5606 u96 96),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1900,Z7240,Z1900,Z1900⟩,Z2757,Z4009⟩,⟨⟨(R u71 Z739 71),Z5753,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z2076,(R (R Z7593 u28 28) u108 108),Z2076,Z2076⟩,(R u57 Z2946 57),Z4595⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z5224 u22 22) u86 86) u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1182,Z5842,Z1182,Z1182⟩,(R u62 Z2356 62),Z3469⟩,⟨⟨(R u71 Z326 71),(R (R Z5303 u22 22) u86 86),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u65 Z1703 65),(R Z6994 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2544 121),Z3762⟩,⟨⟨Z550,(R Z5625 u96 96),Z550,Z550⟩,⟨Z1939,Z7267,Z1939,Z1939⟩,Z2830,(R (R Z4219 u22 22) u86 86)⟩,⟨⟨Z777,Z5769,Z777,Z777⟩,⟨Z2131,(R Z7723 u108 108),Z2131,Z2131⟩,(R u121 Z3045 121),Z4681⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5243 u22 22) u86 86) u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),Z5866,(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,Z2422,Z3596⟩,⟨⟨(R u7 Z343 7),(R Z5540 u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u100 Z1750 100),(R Z7128 u28 28),(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2630,Z3827⟩,⟨⟨Z589,(R Z5647 u96 96),Z589,Z589⟩,⟨(R u7 Z1993 7),Z7400,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2860,(R (R Z4251 u22 22) u86 86)⟩,⟨⟨(R u65 Z849 65),Z5785,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2189,Z7781,Z2189,Z2189⟩,(R u62 (R u57 Z3130 57) 62),(R (R Z4778 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u20 Z155 20),(R (R Z5270 u22 22) u86 86),(R u20 Z155 20),(R u20 Z155 20)⟩,⟨Z1458,Z6749,Z1458,Z1458⟩,Z2444,Z3651⟩,⟨⟨(R u65 Z415 65),(R Z5564 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u116 (R u100 Z1850 100) 116),Z7195,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,Z2665,Z3874⟩,⟨⟨(R (R u14 Z675 14) u30 30),Z5724,(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨(R Z2053 u36 36),(R Z7464 u108 108),(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R (R Z2899 u52 52) u64 64),Z4555⟩,⟨⟨(R u20 Z982 20),Z5804,(R u20 Z982 20),(R u20 Z982 20)⟩,(R Z2239 u108 108),(R (R Z3260 u125 125) u128 128),Z4857⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4890,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z1146 7),Z5829,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2320,Z3390⟩,⟨⟨(R u7 Z304 7),(R (R Z5290 u22 22) u86 86),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1659,(R Z6891 u28 28),Z1659,Z1659⟩,(R (R (R Z2503 u108 108) u110 110) u128 128),Z3733⟩,⟨⟨Z515,(R Z5611 u96 96),Z515,Z515⟩,⟨Z1914,(R Z7248 u28 28),Z1914,Z1914⟩,(R (R Z2767 u118 118) u125 125),Z4036⟩,⟨⟨(R u71 Z746 71),Z5757,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u57 Z2089 57),Z7666,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2961 121),Z4612⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5228 u22 22) u86 86) u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z1199 20),Z5847,(R u20 Z1199 20),(R u20 Z1199 20)⟩,(R u62 (R u14 Z2364 14) 62),Z3475⟩,⟨⟨(R u71 Z330 71),(R (R Z5307 u22 22) u86 86),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1729,(R Z7043 u28 28),Z1729,Z1729⟩,(R u121 Z2551 121),Z3778⟩,⟨⟨Z557,(R Z5632 u96 96),Z557,Z557⟩,⟨Z1963,Z7284,Z1963,Z1963⟩,Z2836,(R (R Z4231 u22 22) u86 86)⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z5773,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z2151,(R Z7736 u28 28),Z2151,Z2151⟩,(R u121 (R u91 Z3057 91) 121),Z4700⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5258 u22 22) u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 Z1376 91),Z5872,(R u91 Z1376 91),(R u91 Z1376 91)⟩,Z2427,Z3613⟩,⟨⟨(R u71 Z363 71),(R Z5544 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1755,Z7157,Z1755,Z1755⟩,(R u116 Z2642 116),Z3835⟩,⟨⟨(R Z598 u108 108),Z5709,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u71 Z2007 71),(R Z7413 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2865,(R Z4408 u93 93)⟩,⟨⟨Z864,Z5789,Z864,Z864⟩,⟨Z2207,(R Z7793 u108 108),Z2207,Z2207⟩,(R u62 Z3191 62),(R (R Z4783 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z5274 u22 22) u86 86),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1471 u30 30),(R Z6754 u28 28),(R Z1471 u30 30),(R Z1471 u30 30)⟩,Z2450,Z3670⟩,⟨⟨(R u65 Z428 65),(R Z5573 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u116 (R u100 Z1860 100) 116),Z7201,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,(R u116 (R u100 Z2700 100) 116),Z3878⟩,⟨⟨(R u7 Z707 7),Z5728,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z2059,(R Z7497 u108 108),Z2059,Z2059⟩,(R u116 Z2911 116),Z4564⟩,⟨⟨(R (R (R u20 Z995 20) u28 28) u52 52),Z5810,(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,Z2246,Z3335,Z4862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4896,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z1163 71),Z5834,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2339,Z3424⟩,⟨⟨(R u7 Z317 7),(R (R Z5295 u22 22) u86 86),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u1 Z1674 1),Z6923,(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2507,Z3741⟩,⟨⟨(R u91 Z525 91),(R Z5616 u96 96),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1923,(R (R Z7253 u28 28) u108 108),Z1923,Z1923⟩,(R u62 Z2777 62),(R (R (R Z4197 u22 22) u86 86) u93 93)⟩,⟨⟨Z758,Z5761,Z758,Z758⟩,⟨(R u121 Z2115 121),(R Z7690 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u62 (R u57 Z2971 57) 62),Z4623⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5233 u22 22) u86 86) u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),Z5852,(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,Z2401,Z3517⟩,⟨⟨Z334,(R (R Z5311 u22 22) u86 86),Z334,Z334⟩,⟨(R Z1736 u36 36),Z7059,(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R Z2582 u52 52),Z3801⟩,⟨⟨(R Z569 u28 28),(R Z5636 u96 96),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R (R Z1975 u110 110) u118 118),Z7291,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z2848,(R (R Z4240 u22 22) u86 86)⟩,⟨⟨(R Z809 u96 96),Z5777,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z2161,(R Z7742 u28 28),Z2161,Z2161⟩,Z3071,Z4719⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5262 u22 22) u86 86),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u91 (R Z1388 u89 89) 91),(R Z6495 u28 28),(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,Z2431,Z3620⟩,⟨⟨(R u71 Z367 71),(R Z5548 u93 93),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1788 u36 36),Z7173,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u116 Z2646 116),Z3860⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z5713,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R u71 Z2018 71),Z7441,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2872,(R Z4443 u96 96)⟩,⟨⟨Z917,Z5793,Z917,Z917⟩,⟨Z2228,(R Z7812 u108 108),Z2228,Z2228⟩,(R Z3232 u64 64),(R Z4834 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5278 u22 22) u86 86),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1562,Z6782,Z1562,Z1562⟩,Z2454,Z3692⟩,⟨⟨(R u14 Z453 14),(R Z5579 u93 93),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1874,(R Z7217 u28 28),Z1874,Z1874⟩,(R u116 (R Z2714 u84 84) 116),Z3882⟩,⟨⟨(R u7 Z716 7),Z5736,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z2068 100),(R Z7568 u28 28),(R u100 Z2068 100),(R u100 Z2068 100)⟩,(R u57 Z2937 57),Z4573⟩,⟨⟨(R Z1046 u22 22),Z5814,(R Z1046 u22 22),(R Z1046 u22 22)⟩,Z2254,Z3353,Z4869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4900,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1171 71),Z5838,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R Z2346 u110 110) u125 125),Z3437⟩,⟨⟨(R u71 Z321 71),(R (R Z5299 u22 22) u86 86),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u65 Z1695 65),(R Z6961 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2535 121),Z3756⟩,⟨⟨Z541,(R Z5620 u96 96),Z541,Z541⟩,⟨Z1928,Z7260,Z1928,Z1928⟩,(R u62 Z2789 62),(R (R (R Z4204 u22 22) u86 86) u96 96)⟩,⟨⟨(R u14 Z770 14),Z5765,(R u14 Z770 14),(R u14 Z770 14)⟩,⟨(R u121 Z2123 121),Z7697,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3021 57),Z4652⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5238 u22 22) u86 86) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u94 (R u90 Z1325 90) 94),Z5861,(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,Z2409,Z3524⟩,⟨⟨(R u7 Z339 7),(R (R Z5519 u93 93) u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u100 Z1741 100),(R Z7078 u108 108),(R u100 Z1741 100),(R u100 Z1741 100)⟩,Z2596,Z3808⟩,⟨⟨Z574,(R Z5641 u96 96),Z574,Z574⟩,⟨(R u7 Z1986 7),(R Z7322 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2854,(R (R Z4245 u22 22) u86 86)⟩,⟨⟨(R u1 Z828 1),Z5781,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R Z7759 u28 28) u108 108),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z4773 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5266 u22 22) u86 86),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u91 (R Z1393 u89 89) 91),(R Z6699 u108 108),(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,Z2435,Z3642⟩,⟨⟨Z386,(R Z5553 u93 93),Z386,Z386⟩,⟨Z1817,Z7191,Z1817,Z1817⟩,Z2652,Z3864⟩,⟨⟨(R u14 Z654 14),Z5717,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u71 Z2023 71),Z7456,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2876,Z4516⟩,⟨⟨(R Z966 u84 84),Z5798,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2234,(R Z7845 u108 108),Z2234,Z2234⟩,Z3254,Z4851⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5282 u22 22) u86 86),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u91 Z1597 91),(R Z6802 u108 108),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2463,Z3710⟩,⟨⟨(R u90 Z476 90),(R Z5583 u93 93),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1894,(R Z7234 u108 108),Z1894,Z1894⟩,Z2741,Z3886⟩,⟨⟨(R u7 Z723 7),Z5746,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z2072,(R Z7589 u28 28),Z2072,Z2072⟩,(R u57 Z2941 57),Z4584⟩,⟨⟨(R (R Z1073 u86 86) u93 93),Z5818,(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,(R Z2264 u36 36),Z3373,Z4876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4885,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z1139 7),Z5824,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2310,Z3385⟩,⟨⟨(R Z295 u78 78),(R (R Z5287 u22 22) u86 86),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6839 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R Z2480 u64 64),Z3725⟩,⟨⟨(R Z488 u78 78),(R Z5608 u96 96),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1903,Z7243,Z1903,Z1903⟩,Z2758,Z4013⟩,⟨⟨(R u71 Z740 71),Z5754,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z2080,(R Z7594 u28 28),Z2080,Z2080⟩,(R u57 Z2948 57),Z4596⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z5225 u22 22) u86 86) u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z1187 20),Z5844,(R u20 Z1187 20),(R u20 Z1187 20)⟩,(R u62 (R u14 Z2358 14) 62),Z3471⟩,⟨⟨(R u71 Z327 71),(R (R Z5304 u22 22) u86 86),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u65 Z1704 65),(R Z6995 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z2547 121),Z3763⟩,⟨⟨Z551,(R Z5626 u96 96),Z551,Z551⟩,⟨Z1940,Z7273,Z1940,Z1940⟩,Z2832,(R (R Z4226 u22 22) u86 86)⟩,⟨⟨Z783,Z5770,Z783,Z783⟩,⟨Z2136,(R Z7729 u108 108),Z2136,Z2136⟩,(R u121 (R u91 Z3048 91) 121),Z4689⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5244 u22 22) u86 86) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z1372 91),Z5868,(R u91 Z1372 91),(R u91 Z1372 91)⟩,Z2423,Z3610⟩,⟨⟨(R u7 Z344 7),(R Z5541 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u100 Z1751 100),(R Z7132 u28 28),(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R Z2634 u52 52),Z3829⟩,⟨⟨(R Z595 u108 108),(R Z5648 u96 96),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u7 Z1995 7),(R Z7401 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2862,(R (R Z4252 u22 22) u86 86)⟩,⟨⟨(R u65 Z853 65),Z5786,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2194,(R Z7787 u108 108),Z2194,Z2194⟩,(R u62 (R u57 Z3131 57) 62),(R (R Z4780 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z5271 u22 22) u86 86),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1461,Z6750,Z1461,Z1461⟩,Z2446,Z3661⟩,⟨⟨(R u65 Z418 65),(R Z5565 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u100 Z1851 100),Z7197,(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u116 Z2693 116),Z3875⟩,⟨⟨(R (R u14 Z676 14) u30 30),Z5725,(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨(R Z2055 u36 36),Z7465,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R (R Z2900 u52 52) u64 64),Z4556⟩,⟨⟨(R (R (R u20 Z992 20) u28 28) u52 52),Z5805,(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,(R Z2240 u108 108),(R (R Z3261 u125 125) u128 128),Z4858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4891,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z1149 7),Z5830,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2332,Z3413⟩,⟨⟨(R u7 Z305 7),(R (R Z5291 u22 22) u86 86),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u1 Z1663 1),Z6892,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2504 u110 110) u128 128),Z3735⟩,⟨⟨(R Z517 u27 27),(R Z5612 u96 96),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1919,(R Z7249 u28 28),Z1919,Z1919⟩,(R (R Z2769 u118 118) u125 125),Z4040⟩,⟨⟨(R u71 Z748 71),Z5758,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u57 Z2091 57),Z7672,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),Z4616⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5229 u22 22) u86 86) u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z1200 20),Z5848,(R u20 Z1200 20),(R u20 Z1200 20)⟩,(R u62 Z2365 62),Z3508⟩,⟨⟨(R u71 Z331 71),(R (R Z5308 u22 22) u86 86),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1732,Z7048,Z1732,Z1732⟩,Z2556,Z3780⟩,⟨⟨Z559,(R Z5633 u96 96),Z559,Z559⟩,⟨(R (R Z1971 u110 110) u118 118),Z7286,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z2838,(R (R Z4232 u22 22) u86 86)⟩,⟨⟨(R Z806 u78 78),Z5774,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z2157,(R (R Z7737 u28 28) u108 108),Z2157,Z2157⟩,(R u121 Z3058 121),Z4708⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5259 u22 22) u86 86),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z1384 91),(R Z6409 u28 28),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2428,Z3615⟩,⟨⟨(R u71 Z364 71),(R Z5545 u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1763,Z7164,Z1763,Z1763⟩,(R u116 Z2643 116),Z3854⟩,⟨⟨(R u14 Z609 14),Z5710,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u71 Z2012 71),Z7418,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2866,(R Z4411 u93 93)⟩,⟨⟨(R u90 Z899 90),Z5790,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z2212,Z7802,Z2212,Z2212⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z4822 u93 93)⟩⟩,⟨⟨⟨Z194,(R (R Z5275 u22 22) u86 86),Z194,Z194⟩,⟨Z1553,(R Z6760 u108 108),Z1553,Z1553⟩,Z2451,Z3689⟩,⟨⟨(R u65 Z431 65),(R Z5575 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u116 (R u100 Z1863 100) 116),Z7204,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,(R u116 (R u100 Z2704 100) 116),Z3879⟩,⟨⟨(R u7 Z710 7),Z5730,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z2061 100),(R Z7512 u28 28),(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R u116 Z2923 116),Z4565⟩,⟨⟨Z1023,Z5811,Z1023,Z1023⟩,Z2248,Z3337,Z4864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4897,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1165 71),Z5835,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R Z2342 u110 110) u125 125),Z3425⟩,⟨⟨(R u71 Z318 71),(R (R Z5296 u22 22) u86 86),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u1 Z1675 1),(R Z6928 u108 108),(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u57 Z2509 57),Z3750⟩,⟨⟨(R u91 Z529 91),(R Z5617 u96 96),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1924,(R Z7256 u28 28),Z1924,Z1924⟩,(R u62 Z2780 62),(R (R (R Z4199 u22 22) u86 86) u93 93)⟩,⟨⟨(R u14 Z759 14),Z5762,(R u14 Z759 14),(R u14 Z759 14)⟩,⟨(R u121 Z2117 121),(R Z7692 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3018,Z4624⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5234 u22 22) u86 86) u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1233 u84 84) u96 96),Z5855,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,Z2402,Z3519⟩,⟨⟨(R u7 Z335 7),(R (R Z5312 u22 22) u86 86),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1738 u36 36),(R Z7064 u108 108),(R Z1738 u36 36),(R Z1738 u36 36)⟩,(R Z2586 u52 52),Z3803⟩,⟨⟨(R Z571 u28 28),(R Z5637 u96 96),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z7297 u28 28),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z2849,(R (R Z4241 u22 22) u86 86)⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z5778,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z2162,(R Z7743 u28 28),Z2162,Z2162⟩,(R (R Z3092 u52 52) u64 64),Z4727⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5263 u22 22) u86 86),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u91 (R Z1389 u89 89) 91),Z6513,(R u91 (R Z1389 u89 89) 91),(R u91 (R Z1389 u89 89) 91)⟩,Z2432,Z3632⟩,⟨⟨(R u71 Z368 71),(R Z5549 u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1790 u36 36),Z7179,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R u116 Z2647 116),Z3861⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z5714,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R u71 Z2019 71),(R Z7448 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2873,(R Z4445 u96 96)⟩,⟨⟨(R u91 Z954 91),Z5794,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z2230,Z7822,Z2230,Z2230⟩,(R Z3233 u64 64),(R Z4836 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5279 u22 22) u86 86),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1563,(R Z6783 u28 28),Z1563,Z1563⟩,Z2455,Z3696⟩,⟨⟨(R Z464 u26 26),(R Z5580 u93 93),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1879,(R Z7223 u108 108),Z1879,Z1879⟩,Z2719,Z3883⟩,⟨⟨(R u7 Z719 7),Z5742,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z2069 100),(R Z7578 u28 28),(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R u57 Z2938 57),Z4575⟩,⟨⟨(R Z1047 u22 22),Z5815,(R Z1047 u22 22),(R Z1047 u22 22)⟩,Z2255,Z3355,Z4872⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4901,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1172 71),Z5839,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R Z2347 u125 125),Z3454⟩,⟨⟨(R u71 Z322 71),(R (R Z5300 u22 22) u86 86),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u65 Z1698 65),Z6975,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2538 121),Z3757⟩,⟨⟨Z546,(R Z5622 u96 96),Z546,Z546⟩,⟨Z1931,(R Z7261 u108 108),Z1931,Z1931⟩,Z2825,(R (R Z4212 u22 22) u86 86)⟩,⟨⟨(R u14 Z771 14),Z5766,(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R u121 Z2125 121),Z7707,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3029 57),Z4660⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5239 u22 22) u86 86) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u94 (R u90 Z1326 90) 94),Z5863,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,Z2413,Z3589⟩,⟨⟨(R u7 Z340 7),(R Z5534 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1743,Z7079,Z1743,Z1743⟩,(R u116 Z2602 116),Z3818⟩,⟨⟨Z577,(R Z5642 u96 96),Z577,Z577⟩,⟨(R u7 Z1987 7),(R Z7357 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2855,(R (R Z4247 u22 22) u86 86)⟩,⟨⟨(R u65 Z840 65),Z5782,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z7760 u28 28),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R Z4774 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5267 u22 22) u86 86),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u91 (R u90 Z1423 90) 91),Z6731,(R u91 (R u90 Z1423 90) 91),(R u91 (R u90 Z1423 90) 91)⟩,Z2437,Z3644⟩,⟨⟨(R u1 Z389 1),(R Z5555 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u100 Z1845 100),(R Z7192 u28 28),(R u100 Z1845 100),(R u100 Z1845 100)⟩,Z2656,Z3866⟩,⟨⟨(R u14 Z657 14),Z5719,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z2030,(R Z7457 u108 108),Z2030,Z2030⟩,Z2877,Z4524⟩,⟨⟨(R u20 Z971 20),Z5799,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z2236 u108 108),(R Z7850 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3257,Z4852⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5283 u22 22) u86 86),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u91 Z1598 91),(R Z6808 u28 28),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2469,Z3712⟩,⟨⟨(R u90 Z480 90),(R Z5584 u93 93),(R u90 Z480 90),(R u90 Z480 90)⟩,⟨Z1897,Z7237,Z1897,Z1897⟩,Z2743,(R (R Z3982 u22 22) u86 86)⟩,⟨⟨(R u7 Z725 7),Z5747,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z2073 100),(R Z7590 u28 28),(R u100 Z2073 100),(R u100 Z2073 100)⟩,(R u57 Z2942 57),Z4587⟩,⟨⟨(R Z1075 u93 93),Z5819,(R Z1075 u93 93),(R Z1075 u93 93)⟩,(R Z2266 u36 36),Z3375,Z4879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4887,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1143 7),Z5826,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2316,Z3386⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (R Z5288 u22 22) u86 86),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z6843 u28 28),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,Z2489,Z3727⟩,⟨⟨Z493,(R Z5609 u96 96),Z493,Z493⟩,⟨Z1905,(R Z7244 u108 108),Z1905,Z1905⟩,Z2761,Z4020⟩,⟨⟨(R u71 Z742 71),Z5755,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z2083,(R Z7596 u28 28),Z2083,Z2083⟩,(R u121 Z2955 121),Z4600⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5226 u22 22) u86 86) u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z1189 20),Z5845,(R u20 Z1189 20),(R u20 Z1189 20)⟩,(R u62 Z2360 62),Z3472⟩,⟨⟨(R u71 Z328 71),(R (R Z5305 u22 22) u86 86),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1706,(R Z6996 u28 28),Z1706,Z1706⟩,(R u121 Z2548 121),Z3775⟩,⟨⟨Z553,(R Z5630 u96 96),Z553,Z553⟩,⟨Z1954,(R Z7274 u108 108),Z1954,Z1954⟩,Z2833,(R (R Z4227 u22 22) u86 86)⟩,⟨⟨Z791,Z5771,Z791,Z791⟩,⟨Z2147,(R Z7733 u28 28),Z2147,Z2147⟩,(R u121 Z3055 121),Z4691⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5245 u22 22) u86 86) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u91 Z1373 91),Z5869,(R u91 Z1373 91),(R u91 Z1373 91)⟩,Z2425,Z3611⟩,⟨⟨(R u71 Z361 71),(R Z5542 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u100 Z1752 100),Z7140,(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R Z2635 u52 52),Z3830⟩,⟨⟨(R Z596 u108 108),(R Z5650 u96 96),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u7 Z1996 7),(R Z7407 u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2863,(R Z4392 u93 93)⟩,⟨⟨(R u65 Z856 65),Z5787,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2196,Z7788,Z2196,Z2196⟩,(R u62 Z3181 62),(R (R Z4781 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u100 Z182 100),(R (R Z5272 u22 22) u86 86),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R Z1469 u30 30),Z6751,(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2448,Z3663⟩,⟨⟨(R u65 Z422 65),(R Z5566 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z7198 u108 108),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,(R u116 (R u100 Z2695 100) 116),Z3876⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z5726,(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨(R u100 Z2057 100),(R Z7485 u108 108),(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R (R Z2904 u52 52) u64 64),Z4560⟩,⟨⟨(R (R u20 Z993 20) u52 52),Z5806,(R (R u20 Z993 20) u52 52),(R (R u20 Z993 20) u52 52)⟩,Z2243,(R Z3263 u125 125),Z4859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4892,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z1158 71),Z5832,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2334,Z3415⟩,⟨⟨(R u7 Z306 7),(R (R Z5292 u22 22) u86 86),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u1 Z1666 1),(R Z6897 u108 108),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2505 u108 108) u128 128),Z3738⟩,⟨⟨(R Z518 u27 27),(R Z5613 u96 96),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1920,(R Z7250 u28 28),Z1920,Z1920⟩,(R (R Z2770 u118 118) u125 125),Z4044⟩,⟨⟨(R u71 Z749 71),Z5759,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u57 Z2095 57),(R Z7684 u108 108),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u62 (R u57 Z2966 57) 62),Z4620⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5231 u22 22) u86 86) u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z1201 20),Z5850,(R u20 Z1201 20),(R u20 Z1201 20)⟩,(R u62 (R u14 Z2367 14) 62),Z3509⟩,⟨⟨(R u71 Z332 71),(R (R Z5309 u22 22) u86 86),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1734 u36 36),(R Z7049 u108 108),(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z2560,Z3782⟩,⟨⟨Z561,(R Z5634 u96 96),Z561,Z561⟩,⟨(R Z1973 u118 118),(R Z7287 u108 108),(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z2842,(R (R Z4235 u22 22) u86 86)⟩,⟨⟨(R (R Z807 u78 78) u96 96),Z5775,(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z2159,(R Z7740 u28 28),Z2159,Z2159⟩,(R u121 (R u91 Z3059 91) 121),Z4710⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5260 u22 22) u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u91 Z1386 91),(R Z6411 u28 28),(R u91 Z1386 91),(R u91 Z1386 91)⟩,Z2429,Z3616⟩,⟨⟨(R u71 Z365 71),(R Z5546 u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1765,Z7166,Z1765,Z1765⟩,(R u116 Z2644 116),Z3858⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z5711,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R u71 Z2013 71),(R Z7419 u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2868,(R Z4412 u93 93)⟩,⟨⟨(R u90 Z910 90),Z5791,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z2213,Z7809,Z2213,Z2213⟩,Z3211,(R Z4829 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5276 u22 22) u86 86),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1556,Z6779,Z1556,Z1556⟩,Z2452,Z3690⟩,⟨⟨(R Z436 u89 89),(R Z5576 u93 93),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R (R u100 Z1866 100) u108 108),(R Z7211 u108 108),(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,(R u116 (R u100 Z2706 100) 116),Z3880⟩,⟨⟨(R u7 Z713 7),Z5732,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z2062 100),(R Z7518 u108 108),(R u100 Z2062 100),(R u100 Z2062 100)⟩,(R (R Z2928 u118 118) u128 128),Z4567⟩,⟨⟨Z1038,Z5812,Z1038,Z1038⟩,Z2249,Z3351,Z4866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4898,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1167 71),Z5836,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R Z2344 u110 110) u125 125),Z3427⟩,⟨⟨(R u71 Z319 71),(R (R Z5297 u22 22) u86 86),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u65 Z1692 65),(R Z6936 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u57 Z2512 57),Z3753⟩,⟨⟨(R u91 Z535 91),(R Z5618 u96 96),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1925,Z7257,Z1925,Z1925⟩,(R u62 Z2783 62),(R (R (R Z4202 u22 22) u86 86) u96 96)⟩,⟨⟨(R u14 Z761 14),Z5763,(R u14 Z761 14),(R u14 Z761 14)⟩,⟨(R u121 Z2119 121),(R (R Z7693 u28 28) u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z3019 57),Z4628⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5236 u22 22) u86 86) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),Z5858,(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,Z2404,Z3521⟩,⟨⟨(R u7 Z337 7),(R (R Z5515 u93 93) u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u100 Z1739 100),(R Z7072 u28 28),(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R u116 Z2589 116),Z3805⟩,⟨⟨(R Z572 u28 28),(R Z5638 u96 96),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u7 Z1981 7),Z7298,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2851,(R (R Z4242 u22 22) u86 86)⟩,⟨⟨Z811,Z5779,Z811,Z811⟩,⟨Z2171,(R Z7749 u28 28),Z2171,Z2171⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z4770 u22 22) u86 86) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5264 u22 22) u86 86),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u91 (R Z1390 u89 89) 91),(R Z6519 u108 108),(R u91 (R Z1390 u89 89) 91),(R u91 (R Z1390 u89 89) 91)⟩,Z2433,Z3633⟩,⟨⟨(R u71 Z369 71),(R Z5550 u93 93),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u100 Z1793 100),Z7183,(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R u116 Z2649 116),Z3862⟩,⟨⟨(R Z651 u93 93),Z5715,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u71 Z2021 71),(R (R Z7449 u28 28) u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2874,(R Z4459 u96 96)⟩,⟨⟨(R u91 Z958 91),Z5796,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z2232,Z7826,Z2232,Z2232⟩,(R Z3234 u64 64),(R Z4837 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5280 u22 22) u86 86),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1574 u27 27),(R Z6789 u108 108),(R Z1574 u27 27),(R Z1574 u27 27)⟩,Z2459,Z3707⟩,⟨⟨(R u90 Z469 90),(R Z5581 u93 93),(R u90 Z469 90),(R u90 Z469 90)⟩,⟨Z1885,Z7229,Z1885,Z1885⟩,Z2735,Z3884⟩,⟨⟨(R u7 Z720 7),Z5744,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z2070,(R Z7584 u108 108),Z2070,Z2070⟩,(R u57 Z2939 57),Z4576⟩,⟨⟨(R (R Z1070 u86 86) u93 93),Z5816,(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,Z2258,Z3359,Z4874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4902,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1174 71),Z5840,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u62 Z2351 62),Z3456⟩,⟨⟨(R u71 Z324 71),(R (R Z5301 u22 22) u86 86),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u65 Z1700 65),Z6984,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z2541 121),Z3759⟩,⟨⟨Z547,(R Z5623 u96 96),Z547,Z547⟩,⟨Z1934,Z7262,Z1934,Z1934⟩,Z2826,(R (R Z4215 u22 22) u86 86)⟩,⟨⟨(R u14 Z772 14),Z5767,(R u14 Z772 14),(R u14 Z772 14)⟩,⟨(R u121 Z2126 121),Z7711,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z3030 57),Z4668⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5240 u22 22) u86 86) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u90 Z1328 90),Z5864,(R u90 Z1328 90),(R u90 Z1328 90)⟩,Z2418,Z3591⟩,⟨⟨(R u7 Z341 7),(R Z5536 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1746,(R Z7097 u28 28),Z1746,Z1746⟩,(R (R Z2611 u118 118) u122 122),Z3823⟩,⟨⟨Z583,(R Z5643 u96 96),Z583,Z583⟩,⟨(R u7 Z1990 7),Z7367,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2856,(R (R Z4248 u22 22) u86 86)⟩,⟨⟨(R u65 Z843 65),Z5783,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z7762 u28 28),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,(R u62 (R u57 Z3125 57) 62),(R (R Z4775 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5268 u22 22) u86 86),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u91 (R u90 Z1424 90) 91),Z6733,(R u91 (R u90 Z1424 90) 91),(R u91 (R u90 Z1424 90) 91)⟩,Z2439,Z3645⟩,⟨⟨(R u1 Z392 1),(R Z5557 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u116 (R u100 Z1847 100) 116),Z7193,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,Z2657,Z3868⟩,⟨⟨(R u14 Z663 14),Z5721,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z2044,Z7458,Z2044,Z2044⟩,Z2878,Z4528⟩,⟨⟨(R u20 Z973 20),Z5800,(R u20 Z973 20),(R u20 Z973 20)⟩,(R Z2237 u108 108),(R (R Z3258 u125 125) u128 128),Z4853⟩⟩,⟨⟨⟨(R Z270 u22 22),(R (R Z5284 u22 22) u86 86),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R Z1603 u93 93) u96 96),(R Z6814 u108 108),(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,Z2472,Z3713⟩,⟨⟨Z481,(R Z5586 u93 93),Z481,Z481⟩,⟨Z1898,(R Z7238 u28 28),Z1898,Z1898⟩,Z2744,(R (R Z3983 u22 22) u86 86)⟩,⟨⟨(R u71 Z733 71),Z5748,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z2074 100),(R Z7591 u28 28),(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R u57 Z2943 57),Z4590⟩,⟨⟨Z1129,Z5820,Z1129,Z1129⟩,(R Z2267 u36 36),Z3380,Z4881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4888,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1145 7),Z5827,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2318,Z3388⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z5289 u22 22) u86 86),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z6844 u28 28) u108 108),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R (R (R Z2501 u108 108) u110 110) u128 128),Z3729⟩,⟨⟨(R Z514 u27 27),(R Z5610 u96 96),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1911,Z7245,Z1911,Z1911⟩,(R (R Z2766 u118 118) u125 125),Z4028⟩,⟨⟨(R u71 Z745 71),Z5756,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u57 Z2086 57),(R Z7647 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2956 121),Z4608⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5227 u22 22) u86 86) u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1191,Z5846,Z1191,Z1191⟩,(R u62 Z2362 62),Z3473⟩,⟨⟨(R u71 Z329 71),(R (R Z5306 u22 22) u86 86),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1712,Z7038,Z1712,Z1712⟩,(R u121 Z2550 121),Z3776⟩,⟨⟨Z555,(R Z5631 u96 96),Z555,Z555⟩,⟨Z1957,(R Z7283 u108 108),Z1957,Z1957⟩,Z2834,(R (R Z4229 u22 22) u86 86)⟩,⟨⟨Z802,Z5772,Z802,Z802⟩,⟨Z2149,(R Z7734 u28 28),Z2149,Z2149⟩,(R u121 Z3056 121),Z4698⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5246 u22 22) u86 86) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z1375 91),Z5871,(R u91 Z1375 91),(R u91 Z1375 91)⟩,Z2426,Z3612⟩,⟨⟨(R u71 Z362 71),(R Z5543 u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u100 Z1753 100),Z7144,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u116 Z2640 116),Z3831⟩,⟨⟨(R Z597 u108 108),(R Z5652 u96 96),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u7 Z1997 7),Z7412,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2864,(R Z4407 u93 93)⟩,⟨⟨(R Z859 u89 89),Z5788,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z2198,(R Z7791 u108 108),Z2198,Z2198⟩,(R u62 Z3182 62),(R (R Z4782 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u100 Z185 100),(R (R Z5273 u22 22) u86 86),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R Z1470 u30 30),Z6753,(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2449,Z3665⟩,⟨⟨(R u65 Z424 65),(R Z5570 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u116 (R u100 Z1856 100) 116),Z7199,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,(R u116 (R u100 Z2698 100) 116),Z3877⟩,⟨⟨Z705,Z5727,Z705,Z705⟩,⟨Z2058,(R Z7491 u28 28),Z2058,Z2058⟩,(R u116 Z2910 116),Z4563⟩,⟨⟨(R (R (R u20 Z994 20) u28 28) u52 52),Z5809,(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,Z2245,Z3333,Z4861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4893,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z1161 71),Z5833,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2336,Z3422⟩,⟨⟨(R u7 Z314 7),(R (R Z5294 u22 22) u86 86),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u1 Z1672 1),(R Z6922 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R Z2506 u108 108) u110 110) u128 128),Z3739⟩,⟨⟨(R u91 Z522 91),(R Z5615 u96 96),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨Z1921,(R Z7252 u28 28),Z1921,Z1921⟩,(R u62 Z2774 62),Z4047⟩,⟨⟨(R u71 Z751 71),Z5760,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u121 Z2112 121),(R Z7688 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u62 (R u57 Z2970 57) 62),Z4621⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5232 u22 22) u86 86) u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),Z5851,(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,(R u62 (R u14 Z2368 14) 62),Z3512⟩,⟨⟨(R u71 Z333 71),(R (R Z5310 u22 22) u86 86),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1735 u36 36),(R Z7058 u28 28),(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R Z2581 u52 52),Z3789⟩,⟨⟨Z564,(R Z5635 u96 96),Z564,Z564⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z7289 u108 108),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z2843,(R (R Z4236 u22 22) u86 86)⟩,⟨⟨(R (R Z808 u78 78) u96 96),Z5776,(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z2160,(R Z7741 u28 28),Z2160,Z2160⟩,(R u121 (R u91 Z3060 91) 121),Z4712⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5261 u22 22) u86 86),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u91 Z1387 91),(R Z6493 u28 28),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2430,Z3619⟩,⟨⟨(R u71 Z366 71),(R Z5547 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1787 u36 36),(R Z7169 u108 108),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u116 Z2645 116),Z3859⟩,⟨⟨(R Z647 u78 78),Z5712,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u71 Z2016 71),(R Z7440 u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2869,(R Z4416 u93 93)⟩,⟨⟨(R (R Z913 u84 84) u86 86),Z5792,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z2226,Z7811,Z2226,Z2226⟩,Z3231,(R Z4832 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5277 u22 22) u86 86),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1557,Z6780,Z1557,Z1557⟩,Z2453,Z3691⟩,⟨⟨Z440,(R Z5577 u93 93),Z440,Z440⟩,⟨Z1871,Z7216,Z1871,Z1871⟩,(R u116 (R u100 Z2709 100) 116),Z3881⟩,⟨⟨(R u7 Z714 7),Z5733,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z2067 100),(R Z7526 u28 28),(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u57 Z2933 57),Z4569⟩,⟨⟨(R Z1044 u22 22),Z5813,(R Z1044 u22 22),(R Z1044 u22 22)⟩,Z2252,Z3352,Z4868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4899,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1169 71),Z5837,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R Z2345 u110 110) u125 125),Z3430⟩,⟨⟨(R u71 Z320 71),(R (R Z5298 u22 22) u86 86),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u65 Z1694 65),(R Z6942 u108 108),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u57 Z2518 57),Z3754⟩,⟨⟨(R u91 Z538 91),(R Z5619 u96 96),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1926,Z7259,Z1926,Z1926⟩,(R u62 Z2786 62),(R (R (R Z4203 u22 22) u86 86) u96 96)⟩,⟨⟨(R u14 Z769 14),Z5764,(R u14 Z769 14),(R u14 Z769 14)⟩,⟨(R u121 Z2121 121),(R Z7696 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z3020 57),Z4644⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5237 u22 22) u86 86) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u57 Z1253 57),Z5859,(R u57 Z1253 57),(R u57 Z1253 57)⟩,Z2407,Z3522⟩,⟨⟨(R u7 Z338 7),(R (R Z5517 u93 93) u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u100 Z1740 100),Z7077,(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R u116 Z2590 116),Z3806⟩,⟨⟨Z573,(R Z5639 u96 96),Z573,Z573⟩,⟨(R u7 Z1984 7),(R Z7303 u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2853,(R (R Z4244 u22 22) u86 86)⟩,⟨⟨(R u1 Z817 1),Z5780,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),(R Z7754 u28 28),(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,(R (R Z3094 u28 28) u64 64),(R (R (R Z4771 u22 22) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5265 u22 22) u86 86),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u91 (R Z1391 u89 89) 91),(R Z6675 u108 108),(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,Z2434,Z3635⟩,⟨⟨(R u71 Z370 71),(R Z5552 u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u100 Z1799 100),Z7185,(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z2651,Z3863⟩,⟨⟨(R u14 Z653 14),Z5716,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u71 Z2022 71),(R Z7450 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2875,(R Z4464 u96 96)⟩,⟨⟨(R u91 Z961 91),Z5797,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z2233,(R Z7829 u108 108),Z2233,Z2233⟩,(R Z3235 u64 64),Z4850⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5281 u22 22) u86 86),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1578 u27 27),(R Z6796 u28 28),(R Z1578 u27 27),(R Z1578 u27 27)⟩,Z2461,Z3708⟩,⟨⟨Z470,(R Z5582 u93 93),Z470,Z470⟩,⟨Z1893,Z7233,Z1893,Z1893⟩,Z2740,Z3885⟩,⟨⟨(R u7 Z722 7),Z5745,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z2071,(R Z7588 u28 28),Z2071,Z2071⟩,(R u57 Z2940 57),Z4580⟩,⟨⟨(R Z1072 u86 86),Z5817,(R Z1072 u86 86),(R Z1072 u86 86)⟩,Z2261,Z3372,Z4875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R (R Z5222 u22 22) u86 86) u93 93) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1175 71),Z5841,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u62 Z2354 62),Z3458⟩,⟨⟨(R u71 Z325 71),(R (R Z5302 u22 22) u86 86),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u65 Z1701 65),(R Z6993 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 Z2542 121),Z3760⟩,⟨⟨Z548,(R Z5624 u96 96),Z548,Z548⟩,⟨Z1937,Z7264,Z1937,Z1937⟩,Z2827,(R (R Z4216 u22 22) u86 86)⟩,⟨⟨(R u14 Z774 14),Z5768,(R u14 Z774 14),(R u14 Z774 14)⟩,⟨(R u121 Z2128 121),Z7717,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3032 57),Z4671⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5241 u22 22) u86 86) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u94 (R u90 Z1331 90) 94),Z5865,(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,Z2420,Z3595⟩,⟨⟨(R u7 Z342 7),(R Z5538 u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u100 Z1749 100),Z7119,(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2613,Z3825⟩,⟨⟨Z586,(R Z5645 u96 96),Z586,Z586⟩,⟨(R u7 Z1992 7),Z7398,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2859,(R (R Z4249 u22 22) u86 86)⟩,⟨⟨(R u65 Z847 65),Z5784,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z7775,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,(R u62 (R u57 Z3129 57) 62),(R (R Z4777 u22 22) u86 86)⟩⟩,⟨⟨⟨Z141,(R (R Z5269 u22 22) u86 86),Z141,Z141⟩,⟨(R u91 Z1430 91),(R Z6744 u108 108),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2441,Z3647⟩,⟨⟨(R u1 Z398 1),(R Z5560 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u100 Z1848 100),Z7194,(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2658,Z3873⟩,⟨⟨(R u14 Z670 14),Z5722,(R u14 Z670 14),(R u14 Z670 14)⟩,⟨(R Z2052 u36 36),Z7463,(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z2888,Z4553⟩,⟨⟨(R u20 Z976 20),Z5803,(R u20 Z976 20),(R u20 Z976 20)⟩,(R Z2238 u108 108),(R (R Z3259 u125 125) u128 128),Z4855⟩⟩,⟨⟨⟨Z286,(R (R Z5285 u22 22) u86 86),Z286,Z286⟩,⟨Z1614,(R Z6829 u28 28),Z1614,Z1614⟩,(R Z2475 u64 64),Z3715⟩,⟨⟨(R u90 Z482 90),(R Z5602 u96 96),(R u90 Z482 90),(R u90 Z482 90)⟩,⟨Z1899,Z7239,Z1899,Z1899⟩,Z2745,(R (R Z3984 u22 22) u86 86)⟩,⟨⟨(R u71 Z736 71),Z5750,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z2075 100),(R Z7592 u28 28),(R u100 Z2075 100),(R u100 Z2075 100)⟩,(R u57 Z2945 57),Z4592⟩,⟨⟨(R u7 Z1132 7),Z5821,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2295,Z3382,Z4882⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22124 ok22124)
