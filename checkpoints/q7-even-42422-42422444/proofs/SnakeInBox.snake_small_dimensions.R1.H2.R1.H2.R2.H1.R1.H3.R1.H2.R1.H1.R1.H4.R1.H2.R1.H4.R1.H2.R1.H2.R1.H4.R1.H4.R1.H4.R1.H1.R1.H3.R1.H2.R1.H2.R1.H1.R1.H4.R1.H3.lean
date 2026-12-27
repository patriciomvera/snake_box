import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s36674 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3440941) (lf 8191210135125922136086) (lf 155653)) (node (lf 1026919682161262724) (lf 126453166243942) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 125908377215173) (lf 1026919678603984948) (lf 125908377215173) (lf 125908377215173)) (node (lf 15101305037) (lf 1103475376321282056) (lf 15101305037) (lf 15101305037))) (node (node (lf 614411) (lf 3244383) (lf 8191210142822503530532) (lf 614411)) (node (lf 1062946280693907596) (lf 963869282075574312) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12175256455500821782538) (lf 9150611981338590085174) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 195719848296484) (lf 1103500668310323256) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 12013723795) (lf 136348770959400) (lf 7305766438277950718008) (lf 12013723795)) (node (lf 169328347856932) (lf 1117010363385823272) (lf 169328347856932) (lf 169328347856932)) (node (lf 101553901350691461298487312) (lf 8486529200181396406336) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 13503584177088541343790) (lf 7969741112153366380552) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 1286285) (lf 918844284475113544) (lf 1286285) (lf 1286285)) (node (lf 105015911211163) (lf 9150539918246993887276) (lf 105015911211163) (lf 105015911211163)) (node (lf 8191327264458147414166) (lf 981901275455766612) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 991329) (lf 7453250294686092181516) (lf 991329) (lf 991329)))) (node (node (node (lf 1204363) (lf 3277113) (lf 7010501423015074758682) (lf 1204363)) (node (lf 127005875364007) (lf 981870486713860124) (lf 127005875364007) (lf 127005875364007)) (node (lf 56630687899719) (lf 837769593765707830) (lf 56630687899719) (lf 56630687899719)) (node (lf 105785658228184424395685918) (lf 1103512759985618956) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 6346382602072256233604) (lf 3285391) (lf 7231952430489609371686) (lf 6346382602072256233604)) (node (lf 12819243183) (lf 1035927976698888232) (lf 12819243183) (lf 12819243183)) (node (lf 114912724082885) (lf 7822320309438543102010) (lf 114912724082885) (lf 114912724082885)) (node (lf 13208400242012121219110) (lf 1103512764146368586) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 116560313417860) (lf 819754097288069172) (lf 8781541992974418231352) (lf 116560313417860)) (node (lf 105015777091763) (lf 136347495825448) (lf 105015777091763) (lf 105015777091763)) (node (lf 14430150867) (lf 954873079682203720) (lf 14430150867) (lf 14430150867)) (node (lf 2007251) (lf 7674674271766769500168) (lf 2007251) (lf 2007251))) (node (node (lf 14966579355) (lf 981896874993221643) (lf 14966579355) (lf 14966579355)) (node (lf 106115691405487) (lf 1026915281496997932) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332287332425) (lf 981902374967394390) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178765) (lf 7674728317161321299980) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11074084997) (lf 3293511) (lf 7674728324857902694426) (lf 11074084997)) (node (lf 10920724719606218145828) (lf 9150539909450900865052) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1646665) (lf 8486403093894271664182) (lf 1646665) (lf 1646665)) (node (lf 6510338129) (lf 1103503965503078436) (lf 6510338129) (lf 6510338129))) (node (node (lf 1695883) (lf 109960223064075) (lf 7969930279830390702118) (lf 1695883)) (node (lf 62126769446953) (lf 1026926274868150312) (lf 62126769446953) (lf 62126769446953)) (node (lf 8707800064226900869260) (lf 981886981804605498) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16711983305) (lf 6124994647185017716744) (lf 16711983305) (lf 16711983305))) (node (node (lf 5973155863) (lf 98965375664180) (lf 7969930293024530235454) (lf 5973155863)) (node (lf 9076653869361651826838) (lf 7822239236948668891180) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564368595) (lf 1026930673720262728) (lf 14564368595) (lf 14564368595)) (node (lf 8121147447) (lf 7453376393276635529224) (lf 8121147447) (lf 8121147447))) (node (node (lf 1335331) (lf 1026938371845161046) (lf 1335331) (lf 1335331)) (node (lf 12953526449) (lf 8412580087702768582708) (lf 12953526449) (lf 12953526449)) (node (lf 136903762043081) (lf 8486511200076538052698) (lf 136903762043081) (lf 136903762043081)) (node (lf 3424537) (lf 7674584207470803320854) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1630343) (lf 3293521) (lf 7010555471708161441828) (lf 1630343)) (node (lf 26941055131685) (lf 864785690750451752) (lf 26941055131685) (lf 26941055131685)) (node (lf 13490512069) (lf 8265105215404137693238) (lf 13490512069) (lf 13490512069)) (node (lf 6913024035) (lf 1103492970789290026) (lf 6913024035) (lf 6913024035))) (node (node (lf 1187981) (lf 98965106622504) (lf 8191183127821809025072) (lf 1187981)) (node (lf 3959857203) (lf 1008918473160097832) (lf 3959857203) (lf 3959857203)) (node (lf 14027448519) (lf 918839884616663104) (lf 14027448519) (lf 14027448519)) (node (lf 130857723248842) (lf 6272631650169745866760) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 6862900449933387776138) (lf 100064014286859) (lf 7969930297422576746566) (lf 6862900449933387776138)) (node (lf 8120639529) (lf 9150449846254446313516) (lf 8120639529) (lf 8120639529)) (node (lf 103367511432038389123694614) (lf 1008918475173527628) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16712130777) (lf 7453160222693544607756) (lf 16712130777) (lf 16712130777))) (node (node (lf 29140078370853) (lf 1035951068658057312) (lf 29140078370853) (lf 29140078370853)) (node (lf 8338874188302428700867) (lf 9150539922645040398388) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1558295504352788506) (lf 123153758945376) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3309861) (lf 7305703369191469744150) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 286739) (lf 3178801) (lf 7969876227838769135638) (lf 286739)) (node (lf 30239321546787) (lf 136347495825419) (lf 30239321546787) (lf 30239321546787)) (node (lf 117111747289221) (lf 1035926878798266420) (lf 117111747289221) (lf 117111747289221)) (node (lf 14832738461) (lf 1103489669972656136) (lf 14832738461) (lf 14832738461))) (node (node (lf 1663115) (lf 3440993) (lf 8191237164420267802660) (lf 1663115)) (node (lf 3288719403) (lf 1035926877187244072) (lf 3288719403) (lf 3288719403)) (node (lf 14698520779) (lf 1116992771199991862) (lf 14698520779) (lf 14698520779)) (node (lf 125909316706469) (lf 1103490773108179006) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 12147990675) (lf 900814492534374444) (lf 8191210153817619808312) (lf 12147990675)) (node (lf 12148170917) (lf 119855223881768) (lf 12148170917) (lf 12148170917)) (node (lf 123709085556937) (lf 1035933474928508992) (lf 123709085556937) (lf 123709085556937)) (node (lf 131407076245678) (lf 7969759126551875895304) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 2080595991) (lf 981894675969933323) (lf 2080595991) (lf 2080595991)) (node (lf 104466155389082) (lf 8412679162496524402732) (lf 104466155389082) (lf 104466155389082)) (node (lf 9076798001593970114710) (lf 1008922873220038740) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 794689) (lf 7010555458514021908492) (lf 794689) (lf 794689)))) (node (node (node (lf 1597587) (lf 3277119) (lf 6789149501329412243482) (lf 1597587)) (node (lf 1035927981531652230) (lf 85769423487004) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 98531217821735768226848774) (lf 7527136373262611120182) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 123710025162959) (lf 1103490770423824406) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 7527046286980775231620) (lf 3359091) (lf 7969822193439333613606) (lf 7527046286980775231620)) (node (lf 16040452267) (lf 864793387331960872) (lf 16040452267) (lf 16040452267)) (node (lf 121509793849541) (lf 9150485882748046737466) (lf 121509793849541) (lf 121509793849541)) (node (lf 15504007335) (lf 6051162634893771505672) (lf 15504007335) (lf 15504007335))) (node (node (lf 5838725143) (lf 900818886352863243) (lf 8781560007372927746104) (lf 5838725143)) (node (lf 105015777091735) (lf 7084360466799689891884) (lf 105015777091735) (lf 105015777091735)) (node (lf 14698602707) (lf 8265105225299742343240) (lf 14698602707) (lf 14698602707)) (node (lf 2023603) (lf 7231979435594699227144) (lf 2023603) (lf 2023603))) (node (node (lf 12953313437) (lf 981901273039798283) (lf 12953313437) (lf 12953313437)) (node (lf 105015911309487) (lf 94566456623148) (lf 105015911309487) (lf 105015911309487)) (node (lf 5973385289) (lf 9150593984532266614870) (lf 5973385289) (lf 5973385289)) (node (lf 3293453) (lf 7969930265536739541004) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221601413) (lf 3162443) (lf 6789149506826970382372) (lf 13221601413)) (node (lf 90067113590792198824411146) (lf 8412724189696705167388) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 48933703852103) (lf 8265060179407863906358) (lf 48933703852103) (lf 48933703852103)) (node (lf 15101321437) (lf 1103483074916057126) (lf 15101321437) (lf 15101321437))) (node (node (lf 1433759) (lf 837755296490422283) (lf 8781650069469870669862) (lf 1433759)) (node (lf 91882494649641645491159056) (lf 105561572507688) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1695823) (lf 1008908579568877626) (lf 1695823) (lf 1695823)) (node (lf 136354878750920) (lf 7231799291609604079624) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 153937533927432) (lf 954863182198259723) (lf 7674737355146901635140) (lf 153937533927432)) (node (lf 3825655861) (lf 819749697698054188) (lf 3825655861) (lf 3825655861)) (node (lf 14832836821) (lf 1117002666804641864) (lf 14832836821) (lf 14832836821)) (node (lf 7986798679) (lf 7674755336560062316552) (lf 7986798679) (lf 7986798679))) (node (node (lf 6644097059) (lf 117655261069319) (lf 6644097059) (lf 6644097059)) (node (lf 5033730115) (lf 864790092957876276) (lf 5033730115) (lf 5033730115)) (node (lf 136904298930377) (lf 1026940570264436826) (lf 136904298930377) (lf 136904298930377)) (node (lf 3195163) (lf 6494001593950499291158) (lf 3195163) (lf 3195163)))) (node (node (node (lf 2751602697) (lf 3424597) (lf 7674638258362913259556) (lf 2751602697)) (node (lf 1351104630041640972) (lf 963864884028997672) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14027399365) (lf 9150548930943806783542) (lf 14027399365) (lf 14027399365)) (node (lf 15369789603) (lf 1103486374122078256) (lf 15369789603) (lf 15369789603))) (node (node (lf 11879456905) (lf 112159246352424) (lf 8191210149419573297200) (lf 11879456905)) (node (lf 12148170915) (lf 1117004865827602472) (lf 12148170915) (lf 12148170915)) (node (lf 14966972619) (lf 954868682575216704) (lf 14966972619) (lf 14966972619)) (node (lf 130857051963562) (lf 7231862342004387381256) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 8043618172539877081226) (lf 954865381221548043) (lf 8781650087062056714310) (lf 8043618172539877081226)) (node (lf 136902151184567) (lf 900814490990870572) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610110881991) (lf 1035940071998275660) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007277) (lf 6272586616372495335436) (lf 2007277) (lf 2007277))) (node (node (lf 88253503491431971867082756) (lf 1117015860944044043) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 55531042054213) (lf 8412679166894570913844) (lf 55531042054213) (lf 55531042054213)) (node (lf 122610245066907) (lf 1117018059967430756) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260711) (lf 7010591492808599076886) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1138821) (lf 3375413) (lf 7674755344256643710998) (lf 1138821)) (node (lf 88858040197222780681601030) (lf 9329164400) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7822338331541218279556) (lf 7379535399074901999670) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 53332690034767) (lf 1103500665089097736) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 81000833945388945089052676) (lf 3424613) (lf 7969930278730879074340) (lf 81000833945388945089052676)) (node (lf 3154468903) (lf 837769590141796392) (lf 3154468903) (lf 3154468903)) (node (lf 1679437) (lf 7527136375461634375738) (lf 1679437) (lf 1679437)) (node (lf 130307497435301) (lf 1103500669115629636) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 14295474309) (lf 963864884028997643) (lf 7674728341350577111096) (lf 14295474309)) (node (lf 34638441930791) (lf 1117015860944044072) (lf 34638441930791) (lf 34638441930791)) (node (lf 941365585509941392) (lf 1116998269160849472) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 974931) (lf 7305703361494888349704) (lf 974931) (lf 974931))) (node (node (lf 6375596055) (lf 1026930672914726923) (lf 6375596055) (lf 6375596055)) (node (lf 69823350956091) (lf 963864886713696300) (lf 69823350956091) (lf 69823350956091)) (node (lf 66526426882133) (lf 1035944470044786772) (lf 66526426882133) (lf 66526426882133)) (node (lf 3318163) (lf 7231952416195958210572) (lf 3318163) (lf 3318163)))) (node (node (node (lf 872488965) (lf 3178821) (lf 6789194537325686030362) (lf 872488965)) (node (lf 22542605918217) (lf 7379517370382741323804) (lf 22542605918217) (lf 22542605918217)) (node (lf 118211393151171) (lf 8412580088802280210486) (lf 118211393151171) (lf 118211393151171)) (node (lf 1008928926708973774) (lf 1103478676735262756) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 81605370723245044590002182) (lf 3408249) (lf 8191210143922015158310) (lf 81605370723245044590002182)) (node (lf 8781505959783715651750) (lf 1116994970222805032) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 121510062301381) (lf 8265096210403906191418) (lf 121510062301381) (lf 121510062301381)) (node (lf 16577781959) (lf 6789032397843495747592) (lf 16577781959) (lf 16577781959))) (node (node (lf 118209782210711) (lf 963869282075574283) (lf 8191327247407931654200) (lf 118209782210711)) (node (lf 105015642841239) (lf 7896017206044386557996) (lf 105015642841239) (lf 105015642841239)) (node (lf 14698569875) (lf 8265123239698251857992) (lf 14698569875) (lf 14698569875)) (node (lf 1108019663920054450) (lf 8191210127429340741640) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 15100780689) (lf 1035944471588290644) (lf 15100780689) (lf 15100780689)) (node (lf 864796144299327646) (lf 7896026217641687826484) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 8120967257) (lf 9150611998930776129622) (lf 8120967257) (lf 8120967257)) (node (lf 3244303) (lf 7010456384819777716246) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1105927) (lf 3440973) (lf 7674593222366639472676) (lf 1105927)) (node (lf 11745468587) (lf 1026906485403975708) (lf 11745468587) (lf 11745468587)) (node (lf 44535120437257) (lf 9150503894947532996662) (lf 44535120437257) (lf 44535120437257)) (node (lf 123709890961617) (lf 1103496269055787046) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1187857) (lf 963856087935844363) (lf 7305793452179133595690) (lf 1187857)) (node (lf 864788446912544912) (lf 981894675969933352) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 7449747535) (lf 1116994970223247418) (lf 7449747535) (lf 7449747535)) (node (lf 16040960203) (lf 8191029983444245594120) (lf 16040960203) (lf 16040960203))) (node (node (lf 50031738724379) (lf 1008906381149601846) (lf 7969930296323065118788) (lf 50031738724379)) (node (lf 3825655849) (lf 837764096207568940) (lf 3825655849) (lf 3825655849)) (node (lf 1761367) (lf 9150539935839179931724) (lf 1761367) (lf 1761367)) (node (lf 16712130775) (lf 8191327221019652587528) (lf 16712130775) (lf 16712130775))) (node (node (lf 15235063971) (lf 1117010364661170262) (lf 15235063971) (lf 15235063971)) (node (lf 13624713411) (lf 8412634130898297126964) (lf 13624713411) (lf 13624713411)) (node (lf 1117015867454570696) (lf 1117012562812010586) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3326235) (lf 7674593214670058078230) (lf 3326235) (lf 3326235)))) (node (node (node (lf 79174032212100) (lf 3359063) (lf 7231952429390097743908) (lf 79174032212100)) (node (lf 130303739125925) (lf 1035922479140667432) (lf 130303739125925) (lf 130303739125925)) (node (lf 13490495625) (lf 981884782781349942) (lf 13490495625) (lf 13490495625)) (node (lf 1859779) (lf 1103496269726875696) (lf 1859779) (lf 1859779))) (node (node (lf 14027202705) (lf 123151745089547) (lf 7674737344151785357360) (lf 14027202705)) (node (lf 12282388627) (lf 1008922871206674472) (lf 12282388627) (lf 12282388627)) (node (lf 16040845519) (lf 8412697187890150195264) (lf 16040845519) (lf 16040845519)) (node (lf 15906676941) (lf 7969732104954111623176) (lf 15906676941) (lf 15906676941))) (node (node (lf 156132597514252) (lf 102263910432826) (lf 156132597514252) (lf 156132597514252)) (node (lf 136351858475188) (lf 7896125292435443646508) (lf 136351858475188) (lf 136351858475188)) (node (lf 119311441649815) (lf 1117004866230616140) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523735103) (lf 6789140486433576091660) (lf 8523735103) (lf 8523735103))) (node (node (lf 125906229436579) (lf 125351842578443) (lf 125906229436579) (lf 125906229436579)) (node (lf 97926681079912863791333380) (lf 963869284760207412) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 999920078253801626) (lf 126452293828710) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3457321) (lf 7969822184643240591382) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1138823) (lf 3506485) (lf 8781623039076013375510) (lf 1138823)) (node (lf 88859811120685952352403462) (lf 136348771008632) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412670172896167501956) (lf 8043618185729653817398) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 69825498701855) (lf 1103483073171226636) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 95118293049477) (lf 3359079) (lf 7305703377987562766374) (lf 95118293049477)) (node (lf 7449468967) (lf 954863182198259752) (lf 7449468967) (lf 7449468967)) (node (lf 44535388872717) (lf 8412580091001303466042) (lf 44535388872717) (lf 44535388872717)) (node (lf 61029808365607) (lf 1103500669249847366) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 116558702723204) (lf 94567329038380) (lf 7453376419664914595896) (lf 116558702723204)) (node (lf 34638307581975) (lf 1117018059967332392) (lf 34638307581975) (lf 34638307581975)) (node (lf 1728595) (lf 918844282663174216) (lf 1728595) (lf 1728595)) (node (lf 679987) (lf 7010591485112017682440) (lf 679987) (lf 679987))) (node (node (lf 1564831) (lf 1117002666804314123) (lf 1564831) (lf 1564831)) (node (lf 69823216705591) (lf 9150593961442522431532) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510288983) (lf 1117009264277127252) (lf 6510288983) (lf 6510288983)) (node (lf 3211529) (lf 8191183108030599725068) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630618117) (lf 3162439) (lf 7674674281662374150170) (lf 4630618117)) (node (lf 31339370061861) (lf 9150422815860589019164) (lf 31339370061861) (lf 31339370061861)) (node (lf 8486430125394151096454) (lf 864791192469504054) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1008928926440472734) (lf 1103490771363348516) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 1433745) (lf 3187075) (lf 8191237165519779430438) (lf 1433745)) (node (lf 62126769446959) (lf 954868679756480552) (lf 62126769446959) (lf 62126769446959)) (node (lf 121509793800333) (lf 963872582355566650) (lf 121509793800333) (lf 121509793800333)) (node (lf 9076870067985174806694) (lf 7453115184498247565320) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 963870386419851398) (lf 98963563118603) (lf 7674728344649111994430) (lf 963870386419851398)) (node (lf 7010591510958326464662) (lf 810742499382820908) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 186922882998354) (lf 8486511190180933402696) (lf 186922882998354) (lf 186922882998354)) (node (lf 2007221) (lf 7674728314962298044424) (lf 2007221) (lf 2007221))) (node (node (lf 123155906789520) (lf 116556688949259) (lf 123155906789520) (lf 123155906789520)) (node (lf 1581121) (lf 819754096684089396) (lf 1581121) (lf 1581121)) (node (lf 119311441764553) (lf 1117010363386036310) (lf 119311441764553) (lf 119311441764553)) (node (lf 3162391) (lf 6493992586751244533782) (lf 3162391) (lf 3162391)))) (node (node (node (lf 581639) (lf 3178833) (lf 7453250307880231714852) (lf 581639)) (node (lf 12550791339) (lf 85770363600924) (lf 12550791339) (lf 12550791339)) (node (lf 12101460469257547055112) (lf 954863184077553718) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1013431976714764496) (lf 1103478677137915946) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 3288473609) (lf 85769423388683) (lf 7305739412282139934768) (lf 3288473609)) (node (lf 105564995960976) (lf 1117002666804314152) (lf 105564995960976) (lf 105564995960976)) (node (lf 6375989319) (lf 900825486107148352) (lf 6375989319) (lf 6375989319)) (node (lf 16040878283) (lf 7231817306008113594376) (lf 16040878283) (lf 16040878283))) (node (node (lf 102815008792731) (lf 100064618741814) (lf 7674755370644922777670) (lf 102815008792731)) (node (lf 66524279119913) (lf 8043645201829859950636) (lf 66524279119913) (lf 66524279119913)) (node (lf 52232641372183) (lf 9150548943038434689100) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577650871) (lf 6272568601973985820684) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013887651) (lf 119854284357643) (lf 12013887651) (lf 12013887651)) (node (lf 14161600707) (lf 7896161325630509187124) (lf 14161600707) (lf 14161600707)) (node (lf 52232909840411) (lf 1026943868799320160) (lf 52232909840411) (lf 52232909840411)) (node (lf 3490077) (lf 6789167513528898502678) (lf 3490077) (lf 3490077)))) (node (node (node (lf 109960827576452) (lf 3440987) (lf 8191183121224739258404) (lf 109960827576452)) (node (lf 130304007577741) (lf 819754091852234792) (lf 130304007577741) (lf 130304007577741)) (node (lf 7969930299079227113608) (lf 9150593966940080570422) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 195719848542276) (lf 1103489673193881656) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 1269907) (lf 126452897726504) (lf 7969930285327948841008) (lf 1269907)) (node (lf 1482805) (lf 116556688949288) (lf 1482805) (lf 1482805)) (node (lf 62128917192781) (lf 8412724209487914467392) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826572574823) (lf 7010510420318724866056) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10537361549) (lf 105560632983563) (lf 10537361549) (lf 10537361549)) (node (lf 34638576050203) (lf 918828890439909420) (lf 34638576050203) (lf 34638576050203)) (node (lf 118211661586583) (lf 8486466160781729382484) (lf 118211661586583) (lf 118211661586583)) (node (lf 1040497) (lf 6494001588452941152268) (lf 1040497) (lf 1040497))) (node (node (lf 125906229436549) (lf 125352782102539) (lf 125906229436549) (lf 125906229436549)) (node (lf 125907840311491) (lf 8412724202890844700724) (lf 125907840311491) (lf 125907840311491)) (node (lf 14832853205) (lf 1103464381204840456) (lf 14832853205) (lf 14832853205)) (node (lf 3244331) (lf 7305766419586253045782) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 286725) (lf 3457325) (lf 7305793441184017317910) (lf 286725)) (node (lf 8412526040113556504708) (lf 126452293746699) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111478853765) (lf 9150611980239078457396) (lf 117111478853765) (lf 117111478853765)) (node (lf 15101304989) (lf 1103478674856214536) (lf 15101304989) (lf 15101304989))) (node (node (lf 1155211) (lf 3277151) (lf 7305793448880598712356) (lf 1155211)) (node (lf 1062944631225090188) (lf 981883680853491752) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13893214411) (lf 1026920779055136822) (lf 13893214411) (lf 13893214411)) (node (lf 15369789637) (lf 1103503966845255736) (lf 15369789637) (lf 15369789637))) (node (node (lf 14161207443) (lf 9060728872) (lf 7453340390867895566392) (lf 14161207443)) (node (lf 169328549208100) (lf 117656200593448) (lf 169328549208100) (lf 169328549208100)) (node (lf 101553901350691461298454544) (lf 1026926275673751616) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 110621361578709332299202606) (lf 8191102041038283653128) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1810589) (lf 954873081225707592) (lf 1810589) (lf 1810589)) (node (lf 102816351084699) (lf 954857687458938924) (lf 102816351084699) (lf 102816351084699)) (node (lf 9076798002144061571222) (lf 8412724220483030745172) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 991297) (lf 7969759128750899150860) (lf 991297) (lf 991297)))) (node (node (node (lf 1335435) (lf 3359035) (lf 7231862351899992031258) (lf 1335435)) (node (lf 819750800901554310) (lf 1008892084880736284) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 98530627489893313900199942) (lf 9150422830154240180278) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123710025195735) (lf 1103472078725873686) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 7526974222789667537028) (lf 3309935) (lf 7305739406784581795878) (lf 7526974222789667537028)) (node (lf 16040468655) (lf 100063074762792) (lf 16040468655) (lf 16040468655)) (node (lf 121510062301387) (lf 8043681238323460374586) (lf 121510062301387) (lf 121510062301387)) (node (lf 13208400238163494748198) (lf 1103500669920936016) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1237015) (lf 837768496066019380) (lf 7674755362948341383224) (lf 1237015)) (node (lf 101717107957927) (lf 8456634408) (lf 101717107957927) (lf 101717107957927)) (node (lf 14698586323) (lf 9150539933640156676168) (lf 14698586323) (lf 14698586323)) (node (lf 2007219) (lf 7969822176946659196936) (lf 2007219) (lf 2007219))) (node (node (lf 12819095703) (lf 1026932871938015243) (lf 12819095703) (lf 12819095703)) (node (lf 106115691405471) (lf 1035922479812231212) (lf 106115691405471) (lf 106115691405471)) (node (lf 66526963769429) (lf 8412724221582542372950) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195149) (lf 7674737324360576057356) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221568645) (lf 3342663) (lf 8191327230915257237530) (lf 13221568645)) (node (lf 10920724715757726105608) (lf 954848891365916700) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 44535120453701) (lf 900819988549009462) (lf 44535120453701) (lf 44535120453701)) (node (lf 1585320401457315920) (lf 1103512761596231716) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1302663) (lf 117656804573195) (lf 8191291208715307974694) (lf 1302663)) (node (lf 91880723694654925561987088) (lf 1035933474257109032) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 8707854109071898132620) (lf 8412724206189379584058) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136354878750920) (lf 6493929528659879837704) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 5973155849) (lf 900819990092513334) (lf 8191327250706466537534) (lf 5973155849)) (node (lf 9076653868811560468630) (lf 7896026213243641315372) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832804051) (lf 1026930674659786824) (lf 14832804051) (lf 14832804051)) (node (lf 8523800679) (lf 7674737322161552801800) (lf 8523800679) (lf 8523800679))) (node (node (lf 2617548835) (lf 1026938369496236043) (lf 2617548835) (lf 2617548835)) (node (lf 106115624272048) (lf 8486367063997741006900) (lf 106115624272048) (lf 106115624272048)) (node (lf 123709622493385) (lf 1008926170815397978) (lf 123709622493385) (lf 123709622493385)) (node (lf 3490073) (lf 7969732112650693017622) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1122313) (lf 3342673) (lf 7231916400593078714404) (lf 1122313)) (node (lf 26941055131661) (lf 900814488306286632) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027399367) (lf 8412679167994082541622) (lf 14027399367) (lf 14027399367)) (node (lf 15504023779) (lf 1103503965905731626) (lf 15504023779) (lf 15504023779))) (node (node (lf 11879456909) (lf 98965375057960) (lf 8781478938181588418608) (lf 11879456909)) (node (lf 3959873587) (lf 1026932871938015272) (lf 3959873587) (lf 3959873587)) (node (lf 14966989007) (lf 918839885556187200) (lf 14966989007) (lf 14966989007)) (node (lf 130857723248810) (lf 6493992579054663139336) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 8043492070650799079562) (lf 100064887291958) (lf 8191291226307494019142) (lf 8043492070650799079562)) (node (lf 94300641436780481776877608) (lf 864785694911365164) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 122610110882003) (lf 8486529206778466173004) (lf 122610110882003) (lf 122610110882003)) (node (lf 16712130745) (lf 7674521151578461880332) (lf 16712130745) (lf 16712130745))) (node (node (lf 55528357437477) (lf 123154362925152) (lf 55528357437477) (lf 55528357437477)) (node (lf 1613893) (lf 954862085505450036) (lf 1613893) (lf 1613893)) (node (lf 122610379350219) (lf 1117015861346893920) (lf 122610379350219) (lf 122610379350219)) (node (lf 3162407) (lf 7674638250666331865110) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 548899) (lf 3211569) (lf 7674737329858134196246) (lf 548899)) (node (lf 30239724216359) (lf 136348770959472) (lf 30239724216359) (lf 30239724216359)) (node (lf 125907840311429) (lf 1116991671688364084) (lf 125907840311429) (lf 125907840311429)) (node (lf 8265136760400524181660) (lf 1103490769484300296) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 1155085) (lf 3514795) (lf 7674737337554715590692) (lf 1155085)) (node (lf 3288719399) (lf 98963563118632) (lf 3288719399) (lf 3288719399)) (node (lf 14698537163) (lf 100064014762038) (lf 14698537163) (lf 14698537163)) (node (lf 15906676933) (lf 1103496270666399806) (lf 15906676933) (lf 15906676933))) (node (node (lf 14295474323) (lf 918828887084204043) (lf 8781505964177399201848) (lf 14295474323)) (node (lf 12416622757) (lf 1026943867054456872) (lf 12416622757) (lf 12416622757)) (node (lf 114912724066449) (lf 1035933475868033088) (lf 114912724066449) (lf 114912724066449)) (node (lf 62129856716849) (lf 6789194527430081380360) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 4228112411) (lf 1008916276754251848) (lf 4228112411) (lf 4228112411)) (node (lf 102816283967642) (lf 8486466138791496826924) (lf 102816283967642) (lf 102816283967642)) (node (lf 1777753) (lf 1026937270790029396) (lf 1777753) (lf 1777753)) (node (lf 3162371) (lf 7674638245168773726220) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597603) (lf 3309887) (lf 7010510430214329516058) (lf 1597603)) (node (lf 8486322024707295297670) (lf 1116978477548240924) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217821735768159698950) (lf 7822284278442500816950) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 123710025162911) (lf 1103496267982045206) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 253969) (lf 3391859) (lf 8191183122324250886182) (lf 253969)) (node (lf 12819226791) (lf 981886979388424232) (lf 12819226791) (lf 12819226791)) (node (lf 130305886871749) (lf 900822188511789114) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577847527) (lf 6124949611188743929864) (lf 16577847527) (lf 16577847527))) (node (node (lf 5838921751) (lf 918833285130780683) (lf 7969930289725995352120) (lf 5838921751)) (node (lf 101717107859607) (lf 7379508371979579588652) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430134467) (lf 963880278936961096) (lf 14430134467) (lf 14430134467)) (node (lf 1859795) (lf 7305766411889671651336) (lf 1859795) (lf 1859795))) (node (node (lf 15100797085) (lf 1008922873824018516) (lf 15100797085) (lf 15100797085)) (node (lf 105015911309471) (lf 1116987274044571692) (lf 105015911309471) (lf 105015911309471)) (node (lf 8120901717) (lf 1008923972731666518) (lf 8120901717) (lf 8120901717)) (node (lf 3326221) (lf 6051225692985136201750) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1351813) (lf 3195211) (lf 7010510435711887654948) (lf 1351813)) (node (lf 10994466657705893576714) (lf 1008892086894460956) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 44535120453641) (lf 8412634131997808754742) (lf 44535120453641) (lf 44535120453641)) (node (lf 123710025179345) (lf 1103489671985922086) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1695903) (lf 900805692213133323) (lf 7010555475006696325162) (lf 1695903)) (node (lf 91882494649641645356941328) (lf 918844280247222312) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 5436465227) (lf 9150611983537613340730) (lf 5436465227) (lf 5436465227)) (node (lf 16644882632) (lf 7305586267904576503816) (lf 16644882632) (lf 16644882632))) (node (node (lf 1269787) (lf 963870384875814966) (lf 7969885260326791331908) (lf 1269787)) (node (lf 66524279136309) (lf 9150404810258172526636) (lf 66524279136309) (lf 66524279136309)) (node (lf 14564368581) (lf 109959619412040) (lf 14564368581) (lf 14564368581)) (node (lf 7986798647) (lf 7969930263337716285448) (lf 7986798647) (lf 7986798647))) (node (node (lf 11208532131) (lf 117656804786262) (lf 11208532131) (lf 11208532131)) (node (lf 5033746499) (lf 900818889037381684) (lf 5033746499) (lf 5033746499)) (node (lf 1008925627905638600) (lf 1035947769519194202) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3244315) (lf 6789149499130388987926) (lf 3244315) (lf 3244315)))) (node (node (node (lf 4899086345) (lf 3473749) (lf 7969786163542802956324) (lf 4899086345)) (node (lf 1351106279510409228) (lf 981879282806915112) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 114912455598217) (lf 963870384271835190) (lf 114912455598217) (lf 114912455598217)) (node (lf 1892579) (lf 1103489672657010736) (lf 1892579) (lf 1892579))) (node (node (lf 14026940553) (lf 116557292929064) (lf 7305793455477668479024) (lf 14026940553)) (node (lf 12148170899) (lf 112158642372648) (lf 12148170899) (lf 12148170899)) (node (lf 16040714443) (lf 963875880890449984) (lf 16040714443) (lf 16040714443)) (node (lf 1941733) (lf 7305649318299359805448) (lf 1941733) (lf 1941733))) (node (node (lf 1286173) (lf 981886979388424203) (lf 8191291228506517274698) (lf 1286173)) (node (lf 136902151184565) (lf 9150485875051465343020) (lf 136902151184565) (lf 136902151184565)) (node (lf 135804653084887) (lf 1035940072937799756) (lf 135804653084887) (lf 135804653084887)) (node (lf 2007261) (lf 7453178237092054122508) (lf 2007261) (lf 2007261))) (node (node (lf 88255274378863047984037892) (lf 1117015862219309152) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 55531042086981) (lf 8486466143189543338036) (lf 55531042086981) (lf 55531042086981)) (node (lf 122610245001371) (lf 125352782200932) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309863) (lf 7231952421693516349462) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204357) (lf 3391797) (lf 7969930271034297679894) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 136347898544135) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412634141899923931268) (lf 7527109351664846848054) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 69825498701915) (lf 1103503963624030216) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 81000834017446539126980612) (lf 3457381) (lf 8191327236412815376420) (lf 81000834017446539126980612)) (node (lf 4228243499) (lf 864791188308672552) (lf 4228243499) (lf 4228243499)) (node (lf 44535388921925) (lf 7822284280641524072506) (lf 44535388921925) (lf 44535388921925)) (node (lf 9003074083391570215076) (lf 1103503967650562116) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 14295670941) (lf 1008900880973791243) (lf 7969876246530466807864) (lf 14295670941)) (node (lf 34638441930775) (lf 123153758814248) (lf 34638441930775) (lf 34638441930775)) (node (lf 1008921229322190992) (lf 7822338331533634011208) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 974899) (lf 7453277314084833198088) (lf 974899) (lf 974899))) (node (node (lf 6375858207) (lf 1035937874518523976) (lf 6375858207) (lf 6375858207)) (node (lf 69823350956087) (lf 981879284283686956) (lf 69823350956087) (lf 69823350956087)) (node (lf 5973401685) (lf 1035944470984310868) (lf 5973401685) (lf 5973401685)) (node (lf 3350935) (lf 7453313345080875483148) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 3195205) (lf 7010555466210603302938) (lf 2483101701)) (node (lf 31339370061863) (lf 819740901605031964) (lf 31339370061863) (lf 31339370061863)) (node (lf 127008023044291) (lf 8486367065097252634678) (lf 127008023044291) (lf 127008023044291)) (node (lf 8265145767599913156766) (lf 1103483074781839396) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 1187979) (lf 3449251) (lf 7305793449980110340134) (lf 1187979)) (node (lf 1450033) (lf 102263037575208) (lf 1450033) (lf 1450033)) (node (lf 130306155323589) (lf 954865383100809274) (lf 130306155323589) (lf 130306155323589)) (node (lf 16577781927) (lf 7010393326728413020168) (lf 16577781927) (lf 16577781927))) (node (node (lf 819742003734659206) (lf 981883680853491723) (lf 8781623057767711047736) (lf 819742003734659206)) (node (lf 105015642742935) (lf 8264952087519248678956) (lf 105015642742935) (lf 105015642742935)) (node (lf 8043744303020015894674) (lf 981894677446475848) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2040053) (lf 8781505937789120135176) (lf 2040053) (lf 2040053))) (node (node (lf 15101075613) (lf 116555749425163) (lf 15101075613) (lf 15101075613)) (node (lf 864796144299262110) (lf 8043600170231632674868) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 8120901705) (lf 1026938371241181270) (lf 8120901705) (lf 8120901705)) (node (lf 3260687) (lf 8191048005539336503318) (lf 3260687) (lf 3260687)))) (node (node (node (lf 73735) (lf 3457357) (lf 7969741127546529169444) (lf 73735)) (node (lf 102815948431523) (lf 1035913683719208988) (lf 102815948431523) (lf 102815948431523)) (node (lf 48933166948361) (lf 918834387998048310) (lf 48933166948361) (lf 48933166948361)) (node (lf 15101305049) (lf 1103500667102363686) (lf 15101305049) (lf 15101305049))) (node (node (lf 1140957193) (lf 981870486713761803) (lf 8191327239711350259754) (lf 1140957193)) (node (lf 105564995961004) (lf 1008916274136809512) (lf 105564995961004) (lf 105564995961004)) (node (lf 5302214727) (lf 102263038017594) (lf 5302214727) (lf 5302214727)) (node (lf 16040960171) (lf 8781325793804024987656) (lf 16040960171) (lf 16040960171))) (node (node (lf 50031738740763) (lf 1008906378532012043) (lf 8191291225207982391364) (lf 50031738740763)) (node (lf 8120639543) (lf 9150422824656682041388) (lf 8120639543) (lf 8120639543)) (node (lf 52232775721031) (lf 8265105227498765598796) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712130743) (lf 8781623031379431981064) (lf 16712130743) (lf 16712130743))) (node (node (lf 11476983971) (lf 117656804900950) (lf 11476983971) (lf 11476983971)) (node (lf 14161584323) (lf 918833287546896436) (lf 14161584323) (lf 14161584323)) (node (lf 1117015867454554312) (lf 8486529217773582450784) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3375389) (lf 7969741119849947774998) (lf 3375389) (lf 3375389)))) (node (node (node (lf 900799099506311300) (lf 3424599) (lf 7305739405685070168100) (lf 900799099506311300)) (node (lf 130303739125901) (lf 94565516541992) (lf 130303739125901) (lf 130303739125901)) (node (lf 14564335817) (lf 8412724203990356328502) (lf 14564335817) (lf 14564335817)) (node (lf 1859747) (lf 1103500667773452336) (lf 1859747) (lf 1859747))) (node (node (lf 1204243) (lf 123154631229480) (lf 7969885249331675054128) (lf 1204243)) (node (lf 12550824099) (lf 1026937269984591912) (lf 12550824099) (lf 12550824099)) (node (lf 1712209) (lf 981890279399964736) (lf 1712209) (lf 1712209)) (node (lf 15906676909) (lf 8191093033839028895752) (lf 15906676909) (lf 15906676909))) (node (node (lf 156132597514252) (lf 1116994971498381370) (lf 156132597514252) (lf 156132597514252)) (node (lf 136352328261814) (lf 8265060173910305767468) (lf 136352328261814) (lf 136352328261814)) (node (lf 135804250415255) (lf 8043744303011894837332) (lf 135804250415255) (lf 135804250415255)) (node (lf 8523604031) (lf 7010501415318493364236) (lf 8523604031) (lf 8523604031))) (node (node (lf 99517413499013) (lf 125353654616164) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111478853827) (lf 8265123228703135580212) (lf 117111478853827) (lf 117111478853827)) (node (lf 990912328639266970) (lf 1117019159881777254) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3522857) (lf 8191183113528157863958) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 1204359) (lf 3522869) (lf 6125057707475405668378) (lf 1204359)) (node (lf 100617059360931) (lf 819740897712603164) (lf 100617059360931) (lf 100617059360931)) (node (lf 1630279) (lf 8264979114614571089974) (lf 1630279) (lf 1630279)) (node (lf 69825364451415) (lf 1103486371706159116) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 112710479093893) (lf 3408231) (lf 7674638259462424887334) (lf 112710479093893)) (node (lf 7449600047) (lf 981884780365135912) (lf 7449600047) (lf 7449600047)) (node (lf 12248998395249496195084) (lf 8486367067296275890234) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 56631493189671) (lf 1103503967784779846) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 116560313417874) (lf 1116987273641295883) (lf 7674737348549831868472) (lf 116560313417874)) (node (lf 93696104730989123407855654) (lf 125352782102568) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5839167571) (lf 918844283602698312) (lf 5839167571) (lf 5839167571)) (node (lf 1666396739890462770) (lf 7231952413996934955016) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1826975) (lf 109960223506504) (lf 1826975) (lf 1826975)) (node (lf 69823216672799) (lf 8486529189186280128556) (lf 69823216672799) (lf 69823216672799)) (node (lf 66526426882121) (lf 8265123247394833252438) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227913) (lf 8781478918390379118604) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630814725) (lf 3211591) (lf 7969822186842263846938) (lf 4630814725)) (node (lf 26940786647049) (lf 900805694897848348) (lf 26940786647049) (lf 26940786647049)) (node (lf 8486466154191170060422) (lf 7822320307239519846454) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1004422578034032798) (lf 1103492970386636836) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 1695889) (lf 3219847) (lf 7674737338654227218470) (lf 1695889)) (node (lf 35737416605737) (lf 963875879145439272) (lf 35737416605737) (lf 35737416605737)) (node (lf 130305886822541) (lf 9150548933142830039098) (lf 130305886822541) (lf 130305886822541)) (node (lf 16711999717) (lf 7674476113383164837896) (lf 16711999717) (lf 16711999717))) (node (node (lf 7896026205551422750854) (lf 98965375549492) (lf 7969876249829001691198) (lf 7896026205551422750854)) (node (lf 9076653869361651925158) (lf 6863008545114027376684) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 186922681647172) (lf 1008916275210747976) (lf 186922681647172) (lf 186922681647172)) (node (lf 8523817079) (lf 7969876220142187741192) (lf 8523817079) (lf 8523817079))) (node (node (lf 123158188507292) (lf 981902372551442443) (lf 123158188507292) (lf 123158188507292)) (node (lf 106115691389105) (lf 8264979113515059462196) (lf 106115691389105) (lf 106115691389105)) (node (lf 136903762043093) (lf 117656200806486) (lf 136903762043093) (lf 136903762043093)) (node (lf 3227927) (lf 6789140491931134230550) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1122439) (lf 3211601) (lf 7674611236765148987428) (lf 1122439)) (node (lf 12550758563) (lf 1116978477951549468) (lf 12550758563) (lf 12550758563)) (node (lf 12101460473106039078920) (lf 9150539923744552026166) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1859683) (lf 1103483075184492586) (lf 1859683) (lf 1859683))) (node (node (lf 5435957257) (lf 1116978478823964700) (lf 7453313364872084783152) (lf 5435957257)) (node (lf 105564995944592) (lf 109959619084328) (lf 105564995944592) (lf 105564995944592)) (node (lf 7449731143) (lf 900825487046672448) (lf 7449731143) (lf 7449731143)) (node (lf 16040878251) (lf 7305604282303086018568) (lf 16040878251) (lf 16040878251))) (node (node (lf 102814874558611) (lf 100064887177270) (lf 7969903275824812474438) (lf 102814874558611)) (node (lf 8120639541) (lf 8412580083304722071596) (lf 8120639541) (lf 8120639541)) (node (lf 103367511432038939215151174) (lf 8412724216084984234060) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1117028512710705334) (lf 6493929530858903093260) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 15235113123) (lf 1117012563684425818) (lf 15235113123) (lf 15235113123)) (node (lf 15235342531) (lf 8043735278220454035508) (lf 15235342531) (lf 15235342531)) (node (lf 1558297154224275530) (lf 1035951067114553440) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3522845) (lf 7969759134248457289750) (lf 3522845) (lf 3522845)))) (node (node (node (lf 106507) (lf 3473755) (lf 8781478931584518651940) (lf 106507)) (node (lf 130303739076749) (lf 864790088797028392) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663051) (lf 1008906380545622070) (lf 1663051) (lf 1663051)) (node (lf 195719848542244) (lf 1103490772705525816) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 1466515) (lf 9060614184) (lf 8191327243009885143088) (lf 1466515)) (node (lf 1387139475112869924) (lf 981902372551442472) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 62128917192777) (lf 8486511185782886891584) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826572574767) (lf 7231871349203642138632) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10537361549) (lf 105562176995392) (lf 10537361549) (lf 10537361549)) (node (lf 1414164371814629402) (lf 7896161321232462676012) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122609976533143) (lf 963886876006727764) (lf 122609976533143) (lf 122609976533143)) (node (lf 1040481) (lf 6789149493632830849036) (lf 1040481) (lf 1040481))) (node (node (lf 810742502000967812) (lf 125353654730852) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 125908377182403) (lf 1008905280094470196) (lf 125908377182403) (lf 125908377182403)) (node (lf 14832853197) (lf 1103466580228128776) (lf 14832853197) (lf 14832853197)) (node (lf 3309867) (lf 7453340372176197894166) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 548869) (lf 3506477) (lf 7453367393773962166294) (lf 548869)) (node (lf 1026919682631049348) (lf 126453166358630) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 125907571875973) (lf 1026919679543509044) (lf 125907571875973) (lf 125907571875973)) (node (lf 14832804045) (lf 1103483072902791176) (lf 14832804045) (lf 14832804045))) (node (node (lf 1269899) (lf 3318163) (lf 7674728330355460833316) (lf 1269899)) (node (lf 1062946280693858444) (lf 1008905279020367912) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 120410282221763) (lf 1035927977370370102) (lf 120410282221763) (lf 120410282221763)) (node (lf 15369789605) (lf 1103512762938409016) (lf 15369789605) (lf 15369789605))) (node (node (lf 12013756563) (lf 8456044555) (lf 7674701319752812838968) (lf 12013756563)) (node (lf 101716973740197) (lf 1008926169741606952) (lf 101716973740197) (lf 101716973740197)) (node (lf 114912858317001) (lf 9150611986836148224064) (lf 114912858317001) (lf 114912858317001)) (node (lf 16040911055) (lf 6494019600652427411464) (lf 16040911055) (lf 16040911055))) (node (node (lf 14832345229) (lf 954873077803057163) (lf 14832345229) (lf 14832345229)) (node (lf 104466155454634) (lf 8043744281021662281772) (lf 104466155454634) (lf 104466155454634)) (node (lf 9076770979996205891734) (lf 1008922872280514644) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 925793) (lf 8191120057635816423436) (lf 925793) (lf 925793)))) (node (node (node (lf 1597579) (lf 3506491) (lf 7453223280784909303834) (lf 1597579)) (node (lf 1035923583015338118) (lf 1026906483658653724) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98531217785703672605851654) (lf 837769594705231926) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123710025195727) (lf 1103478675795738646) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 7527046280383705464964) (lf 3408241) (lf 7453313359374526644262) (lf 7527046280383705464964)) (node (lf 11745452199) (lf 1116992771199516712) (lf 11745452199) (lf 11745452199)) (node (lf 130306155323595) (lf 8265042167208377647162) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040911075) (lf 1103512764549021776) (lf 16040911075) (lf 16040911075))) (node (node (lf 3691175955) (lf 864790093830291508) (lf 7969903268128231079992) (lf 3691175955)) (node (lf 101717107957911) (lf 136347898544168) (lf 101717107957911) (lf 101717107957911)) (node (lf 14295916739) (lf 954873080621727816) (lf 14295916739) (lf 14295916739)) (node (lf 2023651) (lf 8191183105831576469512) (lf 2023651) (lf 2023651))) (node (node (lf 14966579351) (lf 112157702848523) (lf 14966579351) (lf 14966579351)) (node (lf 106115691372719) (lf 1035922480751755308) (lf 106115691372719) (lf 106115691372719)) (node (lf 6510288981) (lf 8486511197877514797142) (lf 6510288981) (lf 6510288981)) (node (lf 3244301) (lf 7969885229540465754124) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1155205) (lf 3408201) (lf 6272640672762163413028) (lf 1155205)) (node (lf 10920724719606218129416) (lf 8486466129995403804700) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 48933166964805) (lf 900819989488533558) (lf 48933166964805) (lf 48933166964805)) (node (lf 123710025212121) (lf 1103475378334548006) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 1433735) (lf 774704900767711243) (lf 8781587019075087368230) (lf 1433735)) (node (lf 91882494582086001678942224) (lf 105560632983592) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8707854107422429315212) (lf 8486511182484352008250) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16644882660) (lf 6789077433839769534472) (lf 16644882660) (lf 16644882660))) (node (node (lf 153937533927446) (lf 900819985864507403) (lf 8781623061066245931070) (lf 153937533927446)) (node (lf 1515577) (lf 8264961094718503436332) (lf 1515577) (lf 1515577)) (node (lf 14295916741) (lf 1035937872975020104) (lf 14295916741) (lf 14295916741)) (node (lf 8523800663) (lf 7969885227341442498568) (lf 8523800663) (lf 8523800663))) (node (node (lf 2885984291) (lf 1035945571099918422) (lf 2885984291) (lf 2885984291)) (node (lf 1597507) (lf 864790092018352180) (lf 1597507) (lf 1597507)) (node (lf 136904298930389) (lf 1008926171754922074) (lf 136904298930389) (lf 136904298930389)) (node (lf 3522841) (lf 8191093041535610290198) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2751537157) (lf 3375445) (lf 7305703376888051138596) (lf 2751537157)) (node (lf 24741897609229) (lf 918828887084204072) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564270279) (lf 8486466144289054965814) (lf 14564270279) (lf 14564270279)) (node (lf 1876195) (lf 1103512761998884906) (lf 1876195) (lf 1876195))) (node (node (lf 14026940557) (lf 100064618266664) (lf 7453340386469849055280) (lf 14026940557)) (node (lf 12282405043) (lf 1035940071326973992) (lf 12282405043) (lf 12282405043)) (node (lf 16040730831) (lf 8412670166292385923136) (lf 16040730831) (lf 16040730831)) (node (lf 130857723052202) (lf 6789140484234552836104) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 8043618172539944263818) (lf 900822184887795723) (lf 8781587036667273412678) (lf 8043618172539944263818)) (node (lf 106115288719541) (lf 7822320301741961707564) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311441748167) (lf 1026932872743518284) (lf 119311441748167) (lf 119311441748167)) (node (lf 16711884985) (lf 7969669056758351577100) (lf 16711884985) (lf 16711884985))) (node (node (lf 55528894308389) (lf 123152819290123) (lf 55528894308389) (lf 55528894308389)) (node (lf 46734412161093) (lf 8043744285419708792884) (lf 46734412161093) (lf 46734412161093)) (node (lf 122610379350171) (lf 1035953266137808996) (lf 122610379350171) (lf 122610379350171)) (node (lf 3211559) (lf 7969786155846221561878) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244337) (lf 7969885235038023893014) (lf 77978150488493595035746308)) (node (lf 56628540153895) (lf 9060728944) (lf 56628540153895) (lf 56628540153895)) (node (lf 125908377182341) (lf 98964503134260) (lf 125908377182341) (lf 125908377182341)) (node (lf 1826911) (lf 1103492968507588616) (lf 1826911) (lf 1826911))) (node (node (lf 42334217805837) (lf 3375461) (lf 7969885242734605287460) (lf 42334217805837)) (node (lf 4228259887) (lf 1116991671687872552) (lf 4228259887) (lf 4228259887)) (node (lf 14698504387) (lf 1116992771602710582) (lf 14698504387) (lf 14698504387)) (node (lf 15906676901) (lf 1103490773510832196) (lf 15906676901) (lf 15906676901))) (node (node (lf 14295670931) (lf 954857684640038923) (lf 7305793459875714990136) (lf 14295670931)) (node (lf 1098979476296319140) (lf 1035951066443415592) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 123709085524113) (lf 1116998268758130752) (lf 123709085524113) (lf 123709085524113)) (node (lf 1657386792661942320) (lf 7010555456314998652936) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 6375596059) (lf 1008916274136809483) (lf 6375596059) (lf 6375596059)) (node (lf 1564735) (lf 963864885774172204) (lf 1564735) (lf 1564735)) (node (lf 53332287348821) (lf 9150611997831264501844) (lf 53332287348821) (lf 53332287348821)) (node (lf 3187075) (lf 7969786150348663422988) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 7231871359099246788634) (lf 7158066364012550996100)) (node (lf 26940786663461) (lf 85770363011100) (lf 26940786663461) (lf 26940786663461)) (node (lf 118211393167559) (lf 7896071254737473241142) (lf 118211393167559) (lf 118211393167559)) (node (lf 122610245099727) (lf 1103473179177041956) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 385055) (lf 3506547) (lf 8781478932684030279718) (lf 385055)) (node (lf 16040452263) (lf 1008908577555300392) (lf 16040452263) (lf 16040452263)) (node (lf 112713566560397) (lf 9150503897146556252218) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911047) (lf 6272523563778688778248) (lf 16040911047) (lf 16040911047))) (node (node (lf 84023517546408279781031942) (lf 954862082686615563) (lf 8191291218610912624696) (lf 84023517546408279781031942)) (node (lf 135802102669479) (lf 7527082324569524437036) (lf 135802102669479) (lf 135802102669479)) (node (lf 14430134419) (lf 9150548940839411433544) (lf 14430134419) (lf 14430134419)) (node (lf 1859763) (lf 7674701293364533772296) (lf 1859763) (lf 1859763))) (node (node (lf 15101075615) (lf 1008922871206674443) (lf 15101075615) (lf 15101075615)) (node (lf 7084410014100092207262) (lf 7084369478396991160372) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 66526963769417) (lf 8486529212276024311894) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162383) (lf 6125012669280108625942) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1613957) (lf 3244363) (lf 7305658340891777351716) (lf 1613957)) (node (lf 10994520702000933650442) (lf 8486529180390187106332) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 48933166964745) (lf 8486421108292781178934) (lf 48933166964745) (lf 48933166964745)) (node (lf 15101321433) (lf 1103490771497566246) (lf 15101321433) (lf 15101321433))) (node (node (lf 1695919) (lf 918820090991050763) (lf 7969786166841337839658) (lf 1695919)) (node (lf 106114751783085) (lf 954873077803057192) (lf 106114751783085) (lf 106114751783085)) (node (lf 5436465223) (lf 1026922978078392378) (lf 5436465223) (lf 5436465223)) (node (lf 16644866248) (lf 7674521149379438624776) (lf 16644866248) (lf 16644866248))) (node (node (lf 32437673631771) (lf 963870381587218443) (lf 8191246189211708604484) (lf 32437673631771)) (node (lf 35737953558569) (lf 819749698637578284) (lf 35737953558569) (lf 35737953558569)) (node (lf 14832804037) (lf 1117002667207360584) (lf 14832804037) (lf 14832804037)) (node (lf 7986667575) (lf 8191291192222633558024) (lf 7986667575) (lf 7986667575))) (node (node (lf 11476967587) (lf 117655261069323) (lf 11476967587) (lf 11476967587)) (node (lf 6644359235) (lf 9150485879449511854132) (lf 6644359235) (lf 6644359235)) (node (lf 1117015867454570708) (lf 1117012562409291866) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3277083) (lf 7231871356900223533078) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4899282953) (lf 3490133) (lf 8191147092427720228900) (lf 4899282953)) (node (lf 97318390292645) (lf 1008900880973791272) (lf 97318390292645) (lf 97318390292645)) (node (lf 14564270277) (lf 8265123229802647207990) (lf 14564270277) (lf 14564270277)) (node (lf 15504007363) (lf 1103490772168654896) (lf 15504007363) (lf 15504007363))) (node (node (lf 1450129) (lf 117656804573224) (lf 7674728336952530599984) (lf 1450129)) (node (lf 12550856883) (lf 963886874261880872) (lf 12550856883) (lf 12550856883)) (node (lf 14966972615) (lf 963875881829974080) (lf 14966972615) (lf 14966972615)) (node (lf 1941709) (lf 7453223270889304653832) (lf 1941709) (lf 1941709))) (node (node (lf 156132597514252) (lf 1008908580441292858) (lf 8191327260602071187536) (lf 156132597514252)) (node (lf 105565532897460) (lf 900814491930394668) (lf 105565532897460) (lf 105565532897460)) (node (lf 122610110881943) (lf 1117004865827897420) (lf 122610110881943) (lf 122610110881943)) (node (lf 1941725) (lf 7969687071156861091852) (lf 1941725) (lf 1941725))) (node (node (lf 99517413499043) (lf 123154363039840) (lf 99517413499043) (lf 99517413499043)) (node (lf 55531042021381) (lf 963869283820683316) (lf 55531042021381) (lf 55531042021381)) (node (lf 999920078253867210) (lf 1117018060370149476) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3326247) (lf 7305739397988488773654) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1335429) (lf 3424565) (lf 8191291199919214952470) (lf 1335429)) (node (lf 88859811120682653817520134) (lf 136348502573176) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412670170696942895236) (lf 7822257256844736544822) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 69825498701911) (lf 1103512759717183496) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 95118293082253) (lf 3506533) (lf 6789167522324991524902) (lf 95118293082253)) (node (lf 7449468971) (lf 900819985864507432) (lf 7449468971) (lf 7449468971)) (node (lf 44535388921869) (lf 7896071256936496496698) (lf 44535388921869) (lf 44535388921869)) (node (lf 1892455) (lf 1103512763743715396) (lf 1892455) (lf 1892455))) (node (node (lf 14295670917) (lf 1008900883859898412) (lf 8191237175415384080440) (lf 14295670917)) (node (lf 31339772698647) (lf 1035953265466703912) (lf 31339772698647) (lf 31339772698647)) (node (lf 1008921229322158224) (lf 7896125307828606435400) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 811091) (lf 7674638242969750470664) (lf 811091) (lf 811091))) (node (node (lf 1302683) (lf 109960223391816) (lf 1302683) (lf 1302683)) (node (lf 69823350956063) (lf 981879285223211052) (lf 69823350956063) (lf 69823350956063)) (node (lf 53332287348809) (lf 1117009263874408532) (lf 53332287348809) (lf 53332287348809)) (node (lf 3514795) (lf 7674674273965792755724) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630585349) (lf 3227973) (lf 7010591495007622332442) (lf 4630585349)) (node (lf 26940786663433) (lf 9150404801462079504412) (lf 26940786663433) (lf 26940786663433)) (node (lf 127008023109831) (lf 864791191529979958) (lf 127008023109831) (lf 127008023109831)) (node (lf 1008928926708973726) (lf 1103486373316771876) (lf 1008928926708973726) (lf 1008928926708973726))) (node (node (lf 1187975) (lf 3473785) (lf 7674728331454972461094) (lf 1187975)) (node (lf 26941189365801) (lf 900825483422728232) (lf 26941189365801) (lf 26941189365801)) (node (lf 114912724033677) (lf 9150539925943575281722) (lf 114912724033677) (lf 114912724033677)) (node (lf 15503777959) (lf 7231754255613330292744) (lf 15503777959) (lf 15503777959))) (node (node (lf 963857191810515078) (lf 1008905281637974068) (lf 8781650079365475319864) (lf 963857191810515078)) (node (lf 135802505322647) (lf 810742498443296812) (lf 135802505322647) (lf 135802505322647)) (node (lf 1744981) (lf 9150566955237920948296) (lf 1744981) (lf 1744981)) (node (lf 2007269) (lf 7305793433487435923464) (lf 2007269) (lf 2007269))) (node (node (lf 15101075601) (lf 116557561593940) (lf 15101075601) (lf 15101075601)) (node (lf 864796144030826654) (lf 8412535051706494795828) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 103972048137830297584173128) (lf 1035945569556414550) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 3293455) (lf 6125057705276382412822) (lf 3293455) (lf 3293455)))) (node (node (node (lf 188423) (lf 3490125) (lf 8191102056431446442020) (lf 188423)) (node (lf 11611234467) (lf 1035913684658733084) (lf 11611234467) (lf 11611234467)) (node (lf 48933703852041) (lf 8043735279319965663286) (lf 48933703852041) (lf 48933703852041)) (node (lf 15101305041) (lf 1103503965637296166) (lf 15101305041) (lf 15101305041))) (node (node (lf 3288473613) (lf 1008892084880637963) (lf 7010591507102250238000) (lf 3288473613)) (node (lf 97318457409680) (lf 1026930672914726952) (lf 97318457409680) (lf 97318457409680)) (node (lf 6375989323) (lf 1116994970625966138) (lf 6375989323) (lf 6375989323)) (node (lf 15906660523) (lf 6051225685288554807304) (lf 15906660523) (lf 15906660523))) (node (node (lf 85231410240267290920763402) (lf 1008906381418037302) (lf 8191327254005001420868) (lf 85231410240267290920763402)) (node (lf 4362543157) (lf 837764097147093036) (lf 4362543157) (lf 4362543157)) (node (lf 52232775720983) (lf 8486466156383682871372) (lf 52232775720983) (lf 52232775720983)) (node (lf 16577781975) (lf 6051207673089068548108) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013854883) (lf 117656200593419) (lf 12013854883) (lf 12013854883)) (node (lf 15235326147) (lf 9150503893848021368884) (lf 15235326147) (lf 15235326147)) (node (lf 1794139) (lf 1026943867859796064) (lf 1794139) (lf 1794139)) (node (lf 3391773) (lf 8191102048734865047574) (lf 3391773) (lf 3391773)))) (node (node (node (lf 900799099506311300) (lf 3178841) (lf 7674674287159932289060) (lf 900799099506311300)) (node (lf 97318390243469) (lf 1116987273641295912) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027399305) (lf 8486511180285328752694) (lf 14027399305) (lf 14027399305)) (node (lf 1876069) (lf 1103512762401538096) (lf 1876069) (lf 1876069))) (node (node (lf 1812127763) (lf 125353386082344) (lf 8191246178216592326704) (lf 1812127763)) (node (lf 12550824083) (lf 116555749425192) (lf 12550824083) (lf 12550824083)) (node (lf 53331750395977) (lf 9150566950839874437184) (lf 53331750395977) (lf 53331750395977)) (node (lf 15906480301) (lf 6494001586253917896712) (lf 15906480301) (lf 15906480301))) (node (node (lf 19059154956) (lf 1026926277485690944) (lf 19059154956) (lf 19059154956)) (node (lf 136352328261812) (lf 8412634126500250615852) (lf 136352328261812) (lf 136352328261812)) (node (lf 122609976631495) (lf 8265105231896812109908) (lf 122609976631495) (lf 122609976631495)) (node (lf 69826438225983) (lf 7674584201973245181964) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 125906229502117) (lf 1117018059967332363) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907571876035) (lf 981883682330198068) (lf 125907571876035) (lf 125907571876035)) (node (lf 999919527894007962) (lf 136347898544240) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162411) (lf 8781478923887937257494) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1335431) (lf 3359031) (lf 6272631660065350516762) (lf 1335431)) (node (lf 127005338427555) (lf 900805692213231644) (lf 127005338427555) (lf 127005338427555)) (node (lf 56629748359235) (lf 8412553067204515938358) (lf 56629748359235) (lf 56629748359235)) (node (lf 69825364451407) (lf 1103490769752735756) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 112711552835717) (lf 3457383) (lf 7969786164642314584102) (lf 112711552835717)) (node (lf 11879702699) (lf 1008906378532012072) (lf 11879702699) (lf 11879702699)) (node (lf 1495239061920104460) (lf 864793390553235514) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 65428391780423) (lf 1103512763877933126) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 116560313335940) (lf 1116987274916986924) (lf 7969885253729721565240) (lf 116560313335940)) (node (lf 93696104730989123407855638) (lf 126451354222632) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6107603027) (lf 7896161336625625464904) (lf 6107603027) (lf 6107603027)) (node (lf 2023669) (lf 7305739390291907379208) (lf 2023669) (lf 2023669))) (node (node (lf 10671579287) (lf 954875276826345483) (lf 10671579287) (lf 10671579287)) (node (lf 96114251527134608588390430) (lf 1026915280557473836) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 5973401673) (lf 981902374027870294) (lf 5973401673) (lf 5973401673)) (node (lf 3293449) (lf 7453340366678639755276) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9463472261) (lf 3227975) (lf 8191210137324945391642) (lf 9463472261)) (node (lf 31338833158153) (lf 9150485866255372320796) (lf 31338833158153) (lf 31338833158153)) (node (lf 8486466157489772093574) (lf 8043681236124437119030) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1843297) (lf 1103496268921569316) (lf 1843297) (lf 1843297))) (node (node (lf 1302667) (lf 3416479) (lf 7969885243834116915238) (lf 1302667)) (node (lf 62125695672361) (lf 981890277923356712) (lf 62125695672361) (lf 62125695672361)) (node (lf 8707854109071898132676) (lf 963872583295090746) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15504023753) (lf 7969624018563054534664) (lf 15504023753) (lf 15504023753))) (node (node (lf 3825393673) (lf 1116991672963498036) (lf 7969885257028256448574) (lf 3825393673)) (node (lf 9076653869361651925142) (lf 7084369473998944649260) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 186922882998340) (lf 9150593976835685220424) (lf 186922882998340) (lf 186922882998340)) (node (lf 8121147495) (lf 8191237149027105013768) (lf 8121147495) (lf 8121147495))) (node (node (lf 123158188507280) (lf 1008923973335646294) (lf 123158188507280) (lf 123158188507280)) (node (lf 12953575609) (lf 837768494254080052) (lf 12953575609) (lf 12953575609)) (node (lf 123709622509769) (lf 1117010363788755030) (lf 123709622509769) (lf 123709622509769)) (node (lf 3277079) (lf 7010501420816051503126) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1237127) (lf 3244369) (lf 7969759141945038684196) (lf 1237127)) (node (lf 6862972516324592599178) (lf 810742494416699432) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912455614661) (lf 954863185017077814) (lf 114912455614661) (lf 114912455614661)) (node (lf 6913040483) (lf 1103489672254357546) (lf 6913040483) (lf 6913040483))) (node (node (lf 5436219409) (lf 85770362912779) (lf 7674674293757002055728) (lf 5436219409)) (node (lf 1466419) (lf 954875276826345512) (lf 1466419) (lf 1466419)) (node (lf 7449862223) (lf 8265060184905422045248) (lf 7449862223) (lf 7449862223)) (node (lf 16040681643) (lf 7674539163777948139528) (lf 16040681643) (lf 16040681643))) (node (node (lf 120407060603027) (lf 1116992772475125814) (lf 8191264204709729747014) (lf 120407060603027)) (node (lf 4362543145) (lf 8486367059599694495788) (lf 4362543145) (lf 4362543145)) (node (lf 103367511432038939215151126) (lf 8486511192379956658252) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2039929) (lf 6789077436038792790028) (lf 2039929) (lf 2039929))) (node (node (lf 8338730055520019054755) (lf 1026943869403299936) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161633475) (lf 8265096207105371308084) (lf 14161633475) (lf 14161633475)) (node (lf 1558297154224275482) (lf 1035951068054077536) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195173) (lf 6789194535126662774806) (lf 3195173) (lf 3195173)))) (node (node (node (lf 221195) (lf 3539291) (lf 7453340379872779288612) (lf 221195)) (node (lf 792728653582860428) (lf 900818886352863272) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 99739700883462732043010058) (lf 8486529194683838267446) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1603336999258325028) (lf 1103492971728814136) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1728659) (lf 9329049640) (lf 8781623053369664536624) (lf 1728659)) (node (lf 169328549208114) (lf 1008923970718318632) (lf 169328549208114) (lf 169328549208114)) (node (lf 101553310987325458780586000) (lf 1008911877164236864) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 69826438291535) (lf 7305658325498614562824) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14832345243) (lf 105561572507659) (lf 14832345243) (lf 14832345243)) (node (lf 1414162721943142426) (lf 8412670155297269645356) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 135804653068439) (lf 9150548947436481200212) (lf 135804653068439) (lf 135804653068439)) (node (lf 1040449) (lf 7969741114352389636108) (lf 1040449) (lf 1040449))) (node (node (lf 1026919682631049378) (lf 126452897808486) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 117111747322053) (lf 9150593965840568942644) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832853149) (lf 1103472077786349576) (lf 14832853149) (lf 14832853149)) (node (lf 3375405) (lf 7674701301061115166742) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 548871) (lf 3522861) (lf 7674728322658879438870) (lf 548871)) (node (lf 1368103) (lf 136348502524016) (lf 1368103) (lf 1368103)) (node (lf 125908377247941) (lf 1035926877858742324) (lf 125908377247941) (lf 125908377247941)) (node (lf 14832803997) (lf 1103486371437723656) (lf 14832803997) (lf 14832803997))) (node (node (lf 1400971) (lf 3342687) (lf 7969876235535350530084) (lf 1400971)) (node (lf 1433647) (lf 1026919677798285352) (lf 1433647) (lf 1433647)) (node (lf 13758980291) (lf 1035927978309894198) (lf 13758980291) (lf 13758980291)) (node (lf 130307497681061) (lf 1103489673596534846) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 14161240211) (lf 810742500255236140) (lf 7969849224932702535736) (lf 14161240211)) (node (lf 12416622771) (lf 119854284357672) (lf 12416622771) (lf 12416622771)) (node (lf 123709085573321) (lf 1026926276613275712) (lf 123709085573321) (lf 123709085573321)) (node (lf 16040911023) (lf 7674611221371986198536) (lf 16040911023) (lf 16040911023))) (node (node (lf 1302559) (lf 963880280480464968) (lf 1302559) (lf 1302559)) (node (lf 104466155454618) (lf 8265105209906579554348) (lf 104466155454618) (lf 104466155454618)) (node (lf 9076798002144061472918) (lf 9150593983432754987092) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 925761) (lf 6789194529629104635916) (lf 925761) (lf 925761)))) (node (node (node (lf 1335443) (lf 3522875) (lf 7969732114849716273178) (lf 1335443)) (node (lf 1035927981061849222) (lf 1035913683047612444) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 98531217821732469624815622) (lf 7379562420672666271798) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123710025195679) (lf 1103483073842315286) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 7527046286980976582794) (lf 3482023) (lf 7674674288259443916838) (lf 7527046286980976582794)) (node (lf 12819226795) (lf 100064014286888) (lf 12819226795) (lf 12819226795)) (node (lf 114912724082829) (lf 900822187572265018) (lf 114912724082829) (lf 114912724082829)) (node (lf 15504007367) (lf 1103512765085892696) (lf 15504007367) (lf 15504007367))) (node (node (lf 3691241495) (lf 900818890580885556) (lf 8191264197013148352568) (lf 3691241495)) (node (lf 105015777091751) (lf 6715425585324827770924) (lf 105015777091751) (lf 105015777091751)) (node (lf 14295916691) (lf 8043744296414825070664) (lf 14295916691) (lf 14295916691)) (node (lf 2023635) (lf 8781478916191355863048) (lf 2023635) (lf 2023635))) (node (node (lf 14966841503) (lf 963886874261880843) (lf 14966841503) (lf 14966841503)) (node (lf 106115691372703) (lf 1116987273641852972) (lf 106115691372703) (lf 106115691372703)) (node (lf 66526426865737) (lf 1008923971792142422) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260685) (lf 8781559983183671934988) (lf 3260685) (lf 3260685)))) (node (node (node (lf 11074117765) (lf 3457353) (lf 6494001601647080685604) (lf 11074117765)) (node (lf 1400875) (lf 9150548916650155622428) (lf 1400875) (lf 1400875)) (node (lf 40136939708425) (lf 7822338321638029361206) (lf 40136939708425) (lf 40136939708425)) (node (lf 123710025212113) (lf 1103478676869480486) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 1695879) (lf 819740897712504843) (lf 8191327237512327004198) (lf 1695879)) (node (lf 91882494649641645491191824) (lf 1116998268757737512) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 8707854109071898083468) (lf 1008908578629353530) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15436906696) (lf 7010438362724686807048) (lf 15436906696) (lf 15436906696))) (node (node (lf 1261056277933637640) (lf 954863185621057590) (lf 8781650082664010203198) (lf 1261056277933637640)) (node (lf 31339772813353) (lf 8412535047308448284716) (lf 31339772813353) (lf 31339772813353)) (node (lf 121510599237829) (lf 1035937873914544200) (lf 121510599237829) (lf 121510599237829)) (node (lf 8523800631) (lf 8191246156226359771144) (lf 8523800631) (lf 8523800631))) (node (node (lf 2886000675) (lf 1035945571368353878) (lf 2886000675) (lf 2886000675)) (node (lf 4765294659) (lf 9150449850652492824628) (lf 4765294659) (lf 4765294659)) (node (lf 136903762026697) (lf 1026940569324912730) (lf 136903762026697) (lf 136903762026697)) (node (lf 3162395) (lf 6272640665065582018582) (lf 3162395) (lf 3162395)))) (node (node (node (lf 4899020805) (lf 3391829) (lf 7453277329477995986980) (lf 4899020805)) (node (lf 26941055082509) (lf 954857684640038952) (lf 26941055082509) (lf 26941055082509)) (node (lf 13490512009) (lf 963870383332311094) (lf 13490512009) (lf 13490512009)) (node (lf 15369789635) (lf 1103483075587145776) (lf 15369789635) (lf 15369789635))) (node (node (lf 1187977) (lf 109960223064104) (lf 7969849220534656024624) (lf 1187977)) (node (lf 12550840499) (lf 112157702848552) (lf 12550840499) (lf 12550840499)) (node (lf 13893198023) (lf 954868681635692608) (lf 13893198023) (lf 13893198023)) (node (lf 129757540335786) (lf 7010501413119470108680) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 8043618171440365453450) (lf 918836587893719098) (lf 8191327255104513048646) (lf 8043618171440365453450)) (node (lf 136901614297269) (lf 7896107278036934131756) (lf 136901614297269) (lf 136901614297269)) (node (lf 119311441748119) (lf 1026932873683042380) (lf 119311441748119) (lf 119311441748119)) (node (lf 1121531563521802424) (lf 6051225687487578062860) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 55528894341157) (lf 1117015861950873696) (lf 55528894341157) (lf 55528894341157)) (node (lf 55530505183301) (lf 8265105214304626065460) (lf 55530505183301) (lf 55530505183301)) (node (lf 122610245066955) (lf 1035953267077333092) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227943) (lf 8191147084731138834454) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1106053) (lf 3309873) (lf 8191246163922941165590) (lf 1106053)) (node (lf 56628540137507) (lf 8456634379) (lf 56628540137507) (lf 56628540137507)) (node (lf 8412670172896167502018) (lf 1116991672091082804) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 53332690034775) (lf 1103496267042521096) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 80999653353768227677749252) (lf 3391845) (lf 8781559996377811468324) (lf 80999653353768227677749252)) (node (lf 7449485359) (lf 98964502642728) (lf 7449485359) (lf 7449485359)) (node (lf 8043708269824413548682) (lf 7379562422871689527354) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15369543845) (lf 1103496271069052996) (lf 15369543845) (lf 15369543845))) (node (node (lf 12147990661) (lf 963864887317676076) (lf 7453367412465659838520) (lf 12147990661)) (node (lf 1499191) (lf 123152819290152) (lf 1499191) (lf 1499191)) (node (lf 1008921229322191048) (lf 105561572900928) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 974947) (lf 7231916385199915925512) (lf 974947) (lf 974947))) (node (node (lf 4228112407) (lf 1026930675263766600) (lf 4228112407) (lf 4228112407)) (node (lf 35738356244535) (lf 9150548925446248644652) (lf 35738356244535) (lf 35738356244535)) (node (lf 48934106603593) (lf 1026937271729553492) (lf 48934106603593) (lf 48934106603593)) (node (lf 3195139) (lf 7010591487311040937996) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1089541) (lf 3547567) (lf 7453250302382673575962) (lf 1089541)) (node (lf 31338833174565) (lf 810733702350274588) (lf 31338833174565) (lf 31338833174565)) (node (lf 127008023060679) (lf 8265006136212335362102) (lf 127008023060679) (lf 127008023060679)) (node (lf 122610245099679) (lf 1103475378200330276) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 647215) (lf 3252619) (lf 7969849215037097885734) (lf 647215)) (node (lf 16040583343) (lf 102262098051112) (lf 16040583343) (lf 16040583343)) (node (lf 121509793849485) (lf 918836587021303866) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040911015) (lf 6493884492663606050824) (lf 16040911015) (lf 16040911015))) (node (node (lf 118209782145171) (lf 963869285364187188) (lf 8781587028970692018232) (lf 118209782145171)) (node (lf 105015642841255) (lf 7822230229749414133804) (lf 105015642841255) (lf 105015642841255)) (node (lf 14698569923) (lf 963880279876485192) (lf 14698569923) (lf 14698569923)) (node (lf 1728691) (lf 7969849198544423469064) (lf 1728691) (lf 1728691))) (node (node (lf 12953297041) (lf 1026937269984591883) (lf 12953297041) (lf 12953297041)) (node (lf 864796144299327662) (lf 7379517383576880857140) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 6510288969) (lf 1026938370301657174) (lf 6510288969) (lf 6510288969)) (node (lf 3211535) (lf 6789095455934860443670) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13221798021) (lf 3342667) (lf 7453232293481722200100) (lf 13221798021)) (node (lf 102816082665643) (lf 1026906484464451612) (lf 102816082665643) (lf 102816082665643)) (node (lf 48933703852101) (lf 918834387058524214) (lf 48933703852101) (lf 48933703852101)) (node (lf 15101321425) (lf 1103492970520854566) (lf 15101321425) (lf 15101321425))) (node (node (lf 7600842271574581133446) (lf 954848888546885643) (lf 8191183124523274141738) (lf 7600842271574581133446)) (node (lf 106114751766673) (lf 963880277192015912) (lf 106114751766673) (lf 106114751766673)) (node (lf 6376005711) (lf 1035930177333149754) (lf 6376005711) (lf 6376005711)) (node (lf 16040960227) (lf 7969669054559328321544) (lf 16040960227) (lf 16040960227))) (node (node (lf 32437539397651) (lf 981884780365135883) (lf 7969903274725300846660) (lf 32437539397651)) (node (lf 4362543159) (lf 7084387488397454164012) (lf 4362543159) (lf 4362543159)) (node (lf 9003002018649834406084) (lf 954875278705459276) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712130791) (lf 8781587002582412951560) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013838499) (lf 117657073221718) (lf 12013838499) (lf 12013838499)) (node (lf 13356277955) (lf 900818889976905780) (lf 13356277955) (lf 13356277955)) (node (lf 1117012018962530504) (lf 119855224062042) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3293467) (lf 7305658333195195957270) (lf 3293467) (lf 3293467)))) (node (node (node (lf 79791760605864921497911300) (lf 3539285) (lf 7010591500505180471332) (lf 79791760605864921497911300)) (node (lf 130304007577771) (lf 1026915279751708712) (lf 130304007577771) (lf 130304007577771)) (node (lf 119310502109321) (lf 981884781841825846) (lf 119310502109321) (lf 119310502109321)) (node (lf 15504007331) (lf 1103492971191943216) (lf 15504007331) (lf 15504007331))) (node (node (lf 1712273) (lf 123154362794024) (lf 7969876242132420296752) (lf 1712273)) (node (lf 12282388643) (lf 981901273039798312) (lf 12282388643) (lf 12282388643)) (node (lf 16040714439) (lf 8265123235300205346880) (lf 16040714439) (lf 16040714439)) (node (lf 1941677) (lf 7674584199774221926408) (lf 1941677) (lf 1941677))) (node (node (lf 19059154970) (lf 102262098051083) (lf 19059154970) (lf 19059154970)) (node (lf 1116998273120780468) (lf 7822338316140471222316) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 135804250415303) (lf 112158642667596) (lf 135804250415303) (lf 135804250415303)) (node (lf 16376496348) (lf 6493992581253686394892) (lf 16376496348) (lf 16376496348))) (node (node (lf 125905692565667) (lf 123153758814219) (lf 125905692565667) (lf 125905692565667)) (node (lf 97926090784102505085681668) (lf 9150548929844295155764) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 999920078253867162) (lf 1117019159479058534) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3408169) (lf 7674674279463350894614) (lf 3408169) (lf 3408169))))) (node (node (node (node (lf 1597573) (lf 3473717) (lf 8191327228716233981974) (lf 1597573)) (node (lf 88859811120685952419553286) (lf 136347898544139) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8412670172895966150788) (lf 7896044233139708969014) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 53332690001951) (lf 1103478675124649996) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 112711552868493) (lf 3539301) (lf 6789194543922755797030) (lf 112711552868493)) (node (lf 4228243495) (lf 918834384642424872) (lf 4228243495) (lf 4228243495)) (node (lf 42336231399437) (lf 8265006138411358617658) (lf 42336231399437) (lf 42336231399437)) (node (lf 61029808365639) (lf 1103496271203270726) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 98966516678788) (lf 94565516541963) (lf 8781532985775163473976) (lf 98966516678788)) (node (lf 34638307680279) (lf 125351842578472) (lf 34638307680279) (lf 34638307680279)) (node (lf 1008921229187940496) (lf 8265060189303468556360) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 811059) (lf 7969786148149640167432) (lf 811059) (lf 811059))) (node (node (lf 1302679) (lf 109958679560203) (lf 1302679) (lf 1302679)) (node (lf 34638576148527) (lf 8412724198492798189612) (lf 34638576148527) (lf 34638576148527)) (node (lf 66526963769431) (lf 116556689178708) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178761) (lf 7969822179145682452492) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483134469) (lf 3342661) (lf 7231952423892539605018) (lf 2483134469)) (node (lf 31338833174537) (lf 819740902544556060) (lf 31338833174537) (lf 31338833174537)) (node (lf 7896134315035445444742) (lf 9150449851752004452406) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1008928926708908190) (lf 1103489671851704356) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 1302673) (lf 3539321) (lf 7969876236634862157862) (lf 1302673)) (node (lf 62125695688745) (lf 918839882200645672) (lf 62125695688745) (lf 62125695688745)) (node (lf 130306155323533) (lf 954865384040333370) (lf 130306155323533) (lf 130306155323533)) (node (lf 127008828350631) (lf 7305541231908302716936) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 963870385950048390) (lf 1026919680415924276) (lf 7305793463174249873470) (lf 963870385950048390)) (node (lf 135801968320663) (lf 9150395803058917769260) (lf 135801968320663) (lf 135801968320663)) (node (lf 1531272257522516036) (lf 981894678385999944) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2007253) (lf 7453367386077380771848) (lf 2007253) (lf 2007253))) (node (node (lf 105563720745104) (lf 1117009265149542484) (lf 105563720745104) (lf 105563720745104)) (node (lf 860289795624386718) (lf 819754095744565300) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 123709622509781) (lf 1035945570495938646) (lf 123709622509781) (lf 123709622509781)) (node (lf 3326223) (lf 6272631657866327261206) (lf 3326223) (lf 3326223)))) (node (node (node (lf 319495) (lf 3539277) (lf 7010528450110397169700) (lf 319495)) (node (lf 12550774955) (lf 1116978477548830748) (lf 12550774955) (lf 12550774955)) (node (lf 12101460473106039095364) (lf 8486457137089800208438) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 15101272273) (lf 1103512761730449446) (lf 15101272273) (lf 15101272273))) (node (node (lf 5435957261) (lf 1026906483658555403) (lf 7231952435987167510576) (lf 5435957261)) (node (lf 864788446912544912) (lf 109958679560232) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 7449731147) (lf 8412616123096857378880) (lf 7449731147) (lf 7449731147)) (node (lf 15906463915) (lf 6789095448238279049224) (lf 15906463915) (lf 15906463915))) (node (node (lf 85232590831888008332066826) (lf 1026920779659116598) (lf 8781623064364780814404) (lf 85232590831888008332066826)) (node (lf 3825639465) (lf 7896071249239915102252) (lf 3825639465) (lf 3825639465)) (node (lf 48934106488855) (lf 963882477960216652) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781943) (lf 6124994649384040972300) (lf 16577781943) (lf 16577781943))) (node (node (lf 15235080355) (lf 1008926169741606923) (lf 15235080355) (lf 15235080355)) (node (lf 13624729795) (lf 918833288486420532) (lf 13624729795) (lf 13624729795)) (node (lf 52232909905947) (lf 9150612004428334268512) (lf 52232909905947) (lf 52232909905947)) (node (lf 3440925) (lf 6494019608349008805910) (lf 3440925) (lf 3440925)))) (node (node (node (lf 109960827576454) (lf 3359067) (lf 7969822192339821985828) (lf 109960827576454)) (node (lf 130304007577765) (lf 94566456066088) (lf 130304007577765) (lf 130304007577765)) (node (lf 14564270217) (lf 1008906379606097974) (lf 14564270217) (lf 14564270217)) (node (lf 55531981545509) (lf 1103486374658949176) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1237139) (lf 125353654517800) (lf 8781541988576371720240) (lf 1237139)) (node (lf 6863008549520194945170) (lf 1117009263874179112) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 62127843418185) (lf 981890280339488832) (lf 62127843418185) (lf 62127843418185)) (node (lf 1957999) (lf 6789149491433807593480) (lf 1957999) (lf 1957999))) (node (node (lf 1286299) (lf 105562176880704) (lf 1286299) (lf 1286299)) (node (lf 1531963) (lf 918828889500385324) (lf 1531963) (lf 1531963)) (node (lf 122609976631447) (lf 8412679184486756958292) (lf 122609976631447) (lf 122609976631447)) (node (lf 1040505) (lf 7969732107153134878732) (lf 1040505) (lf 1040505))) (node (node (lf 125905692565637) (lf 1117018061242564708) (lf 125905692565637) (lf 125905692565637)) (node (lf 117111747289283) (lf 981883683269722164) (lf 117111747289283) (lf 117111747289283)) (node (lf 15101305051) (lf 1103458883646619656) (lf 15101305051) (lf 15101305051)) (node (lf 3195179) (lf 7231979443291280621590) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1597575) (lf 3408183) (lf 6493992588950267789338) (lf 1597575)) (node (lf 127005875298467) (lf 963856087935942684) (lf 127005875298467) (lf 127005875298467)) (node (lf 56630151028807) (lf 8486340043499488362550) (lf 56630151028807) (lf 56630151028807)) (node (lf 105784551419033653416149022) (lf 1103496267310956556) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 112711552966797) (lf 3539303) (lf 7010591501604692099110) (lf 112711552966797)) (node (lf 11879702695) (lf 1026920777309929512) (lf 11879702695) (lf 11879702695)) (node (lf 1495237412451287052) (lf 9150449853951027707962) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 61029808136231) (lf 1103496271471706186) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 954862087519223940) (lf 94566456066059) (lf 8191246182614638837816) (lf 954862087519223940)) (node (lf 93696104703966975552176150) (lf 126452293746728) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6107619411) (lf 8265096218100487585864) (lf 6107619411) (lf 6107619411)) (node (lf 2007267) (lf 7453313342881852227592) (lf 2007267) (lf 2007267))) (node (node (lf 12819095707) (lf 963882476215304203) (lf 12819095707) (lf 12819095707)) (node (lf 106115691405495) (lf 9150611975841031946284) (lf 106115691405495) (lf 106115691405495)) (node (lf 8120901719) (lf 9150566962934502342742) (lf 8120901719) (lf 8120901719)) (node (lf 3326217) (lf 7305793435686459179020) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1122437) (lf 3260743) (lf 7305793443383040573466) (lf 1122437)) (node (lf 31339370061833) (lf 900805695837372444) (lf 31339370061833) (lf 31339370061833)) (node (lf 8486466157489704943750) (lf 8265042165009354391606) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 53332690018385) (lf 1103500666968145956) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1433739) (lf 3383707) (lf 8191246172719034187814) (lf 1433739)) (node (lf 62126769446957) (lf 1008911876090232872) (lf 62126769446957) (lf 62126769446957)) (node (lf 8117504253868195217548) (lf 981886980865081402) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16711999689) (lf 6051207670890045292552) (lf 16711999689) (lf 16711999689))) (node (node (lf 5972877321) (lf 98964502642699) (lf 8191246185913173721150) (lf 5972877321)) (node (lf 9076626847213796245654) (lf 7527091331768779194412) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311307530437) (lf 1008916276150272072) (lf 119311307530437) (lf 119311307530437)) (node (lf 8121147479) (lf 8781532959386884407304) (lf 8121147479) (lf 8121147479))) (node (node (lf 123158188490896) (lf 1008923970718318603) (lf 123158188490896) (lf 123158188490896)) (node (lf 12953575601) (lf 8265006135112823734324) (lf 12953575601) (lf 12953575601)) (node (lf 136904298930391) (lf 8412724223781565628506) (lf 136904298930391) (lf 136904298930391)) (node (lf 3408153) (lf 7231862349700968775702) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1368199) (lf 3260753) (lf 6789194542823244169252) (lf 1368199)) (node (lf 1417261) (lf 819749693805658152) (lf 1417261) (lf 1417261)) (node (lf 119310502125765) (lf 8043744286519220420662) (lf 119310502125765) (lf 119310502125765)) (node (lf 6913024067) (lf 1103490771766001706) (lf 6913024067) (lf 6913024067))) (node (node (lf 9731940489) (lf 94567328481320) (lf 7969822198936891752496) (lf 9731940489)) (node (lf 3691421747) (lf 981896874993221672) (lf 3691421747) (lf 3691421747)) (node (lf 14027448523) (lf 8412634137495366893632) (lf 14027448523) (lf 14027448523)) (node (lf 15235375275) (lf 6125057697579801018376) (lf 15235375275) (lf 15235375275))) (node (node (lf 120409073885339) (lf 100064618856502) (lf 8781560015069509140550) (lf 120409073885339)) (node (lf 8120705081) (lf 864785693971841068) (lf 8120705081) (lf 8120705081)) (node (lf 103367511405016791359471638) (lf 1008918474234003532) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1693419988264353848) (lf 7231799293808627335180) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 1351717) (lf 1026943867054456843) (lf 1351717) (lf 1351717)) (node (lf 15235375299) (lf 954862084565925940) (lf 15235375299) (lf 15235375299)) (node (lf 1558297154224209946) (lf 1117015860944175200) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3227941) (lf 7231916392896497319958) (lf 3227941) (lf 3227941)))) (node (node (node (lf 352267) (lf 3211615) (lf 7969849213937586257956) (lf 352267)) (node (lf 1062946280693907620) (lf 954862082686615592) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12175202411205714526218) (lf 1026920778115612726) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1603336999258325028) (lf 1103496270263746616) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 10403111059) (lf 136348502523944) (lf 7231979461982978293816) (lf 10403111059)) (node (lf 1387139475112869924) (lf 117655261069352) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 101553901283135817486237712) (lf 1008911878103760960) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13503521126143398363182) (lf 7674593206973476683784) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 121506572230797) (lf 918844284206678088) (lf 121506572230797) (lf 121506572230797)) (node (lf 105015911276699) (lf 954857686519414828) (lf 105015911276699) (lf 105015911276699)) (node (lf 9076798002144061571270) (lf 963886876946251860) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 991345) (lf 7010528436916257636364) (lf 991345) (lf 991345))) (node (node (lf 1026915284114751620) (lf 126451354222603) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125907840344261) (lf 1008905281033994292) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101305045) (lf 1103473177297993736) (lf 15101305045) (lf 15101305045)) (node (lf 3391789) (lf 7969849206241004863510) (lf 3391789) (lf 3391789)))))))
set_option maxRecDepth 524288 in
private def p36674 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17c0cb832b02654b2e0e582ad00be4b2a971c0ed053e0b52970c197019d33be6e2877d19dd4b7e0e581fea5bb10bc2c247f78fee093296dc05b008201d296ccc210722322a038c05b00e148e627686b88f67038491c40b18f6602c2918c03d00b648c28e9c04123a54b5e3bf8dcea5ab138c06752d3a486024a904d209026501e60218078a5a30a8c16c52cf88964b3638584fea5971abc11252c98c9a1612963c8390f2d4b1602980810f264a9a961c7eb11351ebe058884b0f5d4b061489222a57f110428a52bd9076212e45d884aa577021c14e80cea57303b40dc52b7878206da95ac05f053e033a959c45109f94abe0c5807d255d4ac605d80cd05a94abe07a8319248d4ab60188092a55702ec16c52a78996014c1e592a6a553014c953c44b08491ec63d880b0a54b216427f52a381c2033a3d8c7b10f3601ba3dbc7b701614a862a585d2a53f02dc455c0c905a91eb63d680b0840b081410947eb917a22ac38d47a9811e1ea43f5529d87222a428d9c04b23654a6e3cd880ca5331dd41ce4829914220a294bc0b701920b62919c00d016248cc3c747fb910a1fea94ac5710d7120d64578834a5270734140522581ee4892421c82d1085490e92180b0a52307340fd528f8f5e02c291ac379016248d40aa524183964902946c7771bd5484e07b805d24254a2e3cd87a484930de4124482380be208a944c07f049149b602d926ca50f0f0419d5285853e4a0e07682d8a503218c41687aaa4ff1fec3d4c8850f51496e04180e304ea496a93ec04123491e463c88862a4f70a7c1115279848249de40b87f1914e1fc293ac0b7018601c2939c05d01ee48560cb813290470a7c90a437b85c20dec41188bf10220bf2938c4630a211ed63da80b090cf22f4433526f85c20bf2936c0e900e149ae17082faa4d30b8c1cc837aa4cf139406747e381be1f8a912c05d03464892932c30b03f5482600992088fef02c491987f68feb22e43fa526380b603ac23a80768fcf22bc3f3524d80b649323cdc8af0f35491e02a80b1248e04b2930c8bf1045497e06583b68f4722ec3d1525d90120b12914c71b2452223292dc047014149663f2925791761fda927c057249d490e3d688b90f411f8e041803d01411e4e421879181621e4c3db478d8fc61fac3c687910f2e210492152558f6202c2921d24300dd494e05884250f6220f6457883ca4a31fac4428840a49f071c109524d81ce01c28cfc041233d491692280b09017023c16187a31176202a038c03f00e1492e01f8072a493022426f80ce8f7722bc3dd52478f7622bc3d852458f6a0b1c407c791101d490e0028424a43f03840418181243d1ee645c87b8a4830aac02f832704451f3645087cca47f0664067523d83ca368a916d22d0fc548ee155833ea47306040db523791721f8a3e4c8bb0f9120e645c8838a46b1f24919c8bb0f5d05960428164a463037c038522f81ee04ca3dec7bd11421fa2916c8b90f2d48ae0cc83b2a45322fc45452278f221faa912c329026508163f580b10f221ed20fec1fd002a0812911c1c70421488616188098162202445c87aca43f0114050521d83320eda90dc0b7243302e41db521780be0aac90ac1cb0445484e0d18132a423017c15581cb0449483e3bb8b6ca41b005c01581faa417481c905446b808611aa905cbab0ef22e9a904c0e700e105a60428168a40f1ddc3bf8ba8876313b432c43af876203241d7520581960eca901c73707fa18142a751f3a3e6208a900c7370b761d9a8ffc1d503ae1cc28fec15102dd204e45e88128ab71d24210855aa3f7033431c51f98ea61ccc1b48766a3ef46e401651f585822e7240ec8bf103947ce45f8810a3e3147429c51ef82560c72434c7d70f8722cc43447958f2a1f0a8f6c06d0b3a3b3a8f5c04b03fd21de45f8876a3d32194438c8bf10e1479e17e91e58fae20564598814a3c71de45d051e18e9a16648efc12b0ab94776153825c8a2f1bb42fd84890979143e28780bb0a2d476e2c791d98a3614da8ebc013005210428eac1cf039a0e2a8e9c05b01d201c28e7c5ff239d474630091cf837606e40cc83c2a39b03ec08b519187ae46428e5c0f7022d47263538730a38f045c0138200a38b02ec06581b8a387018421c8755086d01ce02d80e700e5470621c91bf8d4e1ac439851bd85ce0c328ddc0c1018e00b28dcc1cf03a21cc22c0c7550b0201842738438a36f01842738436a36b1d4431851b38616045a8d8c7650ba546be07e8532a35b180426151ab8e4a1cac2c151a989c6469e0cd8632a34b039c8d1c05b00e111be073805b08de01ca8d0c0f7023106fe30084c6837706fc05b81baa33f016c23a8074a33b1bd43b7519b8c9e138c28a51998d9a1b1c3a78766a32f016c2388074a32b03b41e082d8a3270a8c38451918112139c24745878b0e1c9c2c0518f8caa1dba8c6c19b037219243b751898b0616043aa845c8c6b02241e8918888bb1384030845d079e10e2318c635019618c28c5c19b0c9e138c31b446b80b603ac2358072a313128426f848ea30f14ac296872f0e420c348c2c1f903e200b28c1c6f50e424606304876ea2ff074c12e488f917a223a8bec72122f71bd48bcc6010edd45de283850d019d45d60838162a2e71494293802ca28f451c89f869f216145c60e982a5045545be307851f0bb50d36106834d0481) (ReplayFast.packedGroup 6 0x1dba9eac5ff0a9d4f4e29485ee824303e40b0411b8242004c08d53d18a46480a9e7c2a707694f36291854ea7970f5c21c44198e2e19fa207c40f002e10629e4c81b05f54f1e39686929407137c97549ff94061de44ff53c585ce0e2a9e1c867111e19e438a8536a7831d6419e53bf880e1a4a9ded1f324dd4eee12b838aa773199437053b78bf612242f653b58bfa057c2f753b38c26177a9d8c07d01024e749d7c51d275b21e43e18538a75720cc42d53a98cd2199c01653a78a4617b29d2c1b10356033a9d1c2570dc54e8612b838486fb0b841be539f810201ec27c849ca73b14742f0539b8102135c3d652a381064a8a9ccc01303f54e5e2fd85f2a72b0f3c22f8436a5874b0c35053938092028a9c8c30b207b012c1004fb39f6606249c84fb39f663ec40c8903c9f67063c0c581931f654e460c6818b20014e3e3d1883a9f17036c06980d91f154e36212938ba58e01ba96ac19b01de4b529c4c7390e6a08029c3c66b0dc14e16223844d21dd4e0e01e80a2a70303fc90a537f8c5a14a42f6537d833a03fc0b0537b8dea13122f4c5e922e94de605d866b26194dde07491978086465a9bac0f9032a05dc0b052cf8522071c967537381ae00e424c8092a6431bac990416582c2059408385eca6e30334288536fa31e06ea45ec291038e0de418c88bca6db065c1df81bca6d74d9490f8181008a09e413a81bb26621cdc8c75369833206f297dc03300dd45ae33992faa2b345ac26784d922b145ae8b584cd22b94d9e2ea863aa6cb0f04076921f0302011413c827501464cc49b1c6050e6e1dba9b0c6070edd4d7e1ed83d90e614d7603f82930fee1edc0058843084548d603f829324691fde03f829306f21fda9add2af08214d662708438917b22f41265357854203b41df82d0a56f03b495b535585ca0c329a9c0f105b14d46276843ea69f118421c534d804204ca9a5c78514154d2632781bca68f009c08b52b7832e4ada9a2c1a502654d0e37686e6a6830ecc99b83b4a67f0a8c16a52e180ba4b8299ec0c9036d4cd61df80ed26694cee0768510a67306640db533785da0e2a99ac2a105b14cce1d180cea663046409080fb06194cbe384932d8cd61b9a995c5b90a42480a994c3c708454c9e9578414a64b13c498651a98baa46a2991c33506621cc2990c6650dcd208627684368fd320843f4531f8932024298ec4e1086d4c6e1828200a63303840db53178d2a1b2a98ac3cf08214c4e0158412a62346e40ff530f8e661dba952c7ad25494c3615787088e032214380530b879e10fa984c79b00dd4c1e2779305879e10e2981c78f102122f645e87f8a6030f1c21252ff8dde09fa97ec3cf08c21052969c3cf08294b3e047927f04954b1616292c18f0e0b0a959c0ef03714abe1ea83d30e614ab60c687aca55312ec3b75265903a204213dc27b0edd4746145822d239f035401b82671015471e346876ea3830d0409a48bf8082468a45ec7e72581028602280a086831d6419d433986721ca41a0480b80f6202a3d4c07b0f5122ee03d92d2840b015c10248b980c24702459c0dd259d22be26992c48f1b01643c645818b02160a124c07f049122b606d92b291530a5c95748a78c124742451c607239d228602591c6913b1334954489180f64ab2445c04b24c901be029806e82ab01f40aa421180ae0842049c07b0125092e03f824a82af01f40ab442780b2109a212c0590849023e03d808e88ff020423f442380b2108a215c059085510a602c8428842b015c10a421980ae0862109c0570425085e02b8216825b0154096447d810211f2240c0810901024603d8090849b01fc1264873916621ca3e0c8b30f81212645988908fff22f43ff47d5917a1f523efc8af0fbd1eb645c87ac8f1722e43c5482f91722122413c82f104d206e417881a900f20bc40347f3905e1fca3edc82f0fb51f1641787c490db222c4364855911621523ecc88b0fb12266453889c90a7229c4294847914e211a449c8a711251e3e45f878e910f22fc44c482d905a221a431c82d10c520de4168836910b221445147e1910a1f82441c8a1110520864508820801b22ec0064833917620ca3eec8bb0fb91c6e456871a8f1f22a438d400d8f1e00323c5c78b00194b0602b92c0a4f7017c93d52018ea248028eec08723b9466e077919a891f022424740a9810602a2052c0830149088e02f82228457017c115422780be089a112c05f044908a602f822884bb021c12e517f810e45fa21cc061087104ce02e81328273017409c413b80ba04ea03bc05b00ed028e04180a2814f020c053413780ba04da09ac05d02691a4e39a86928a9f1cdc2a7407580b601d2186c73906191d9e3998766a2eb02148ba4163810a058a0b0c08502c1059e04281668877018421d443d80c210f221bc061086d46f639c91bca36f0f5c8db519f81d6467a237c04308dd45c602f91708143060405052fb8ce200b297cc6ed0edd4bde40b8803914e200a917c05d245d02860708083014602848bd81b8a42b017490a520980ba065c90444bd8dea12f28d4c64f23514bd6329876ea5e7066c32681b8887f018421f52f1833618ea977c6370c724bb629485f2a5d703bc288482b910a20aa5c2c6151709213e416884ea4471e843e3c8b90f8d1ea614580d52446098c3d452e980f603541338037011d4b9e0148416a5cb)) (q (ReplayFast.packedGroup 6 0x250c1068992a94325443c28958a93f1bcc0fa93c7a78e0c32a4ec01b001e1bc4a4dd4390c120462470d49b06920d44470549b91ca0d5c490549980be0174172833ea92f007c007841500be017402d8ecd1dfe3ce418a8943128e0fa44ab5495846a4362a49c69f1e21524622388e6a91f031c05a8514a3d3146c9ee91e923c1523623b8076840b0a2c102478d8f1a084aa45c72b0e5e0772a44c19d0ae204d2a43c3c7088a108aa42c1c30532084aa41c11d022e51ae303854e815f10940578212a61313f4984885c807b00f4a355481a37610e2a3fc4ef087151f606580bb037951ee256947987a2123a3e7c28f01aa49520aad1ff044500061bc82630f9e0554000800904991f3e3e787cd0ff61e9c1248003011d0936144824ca8ef062407a812ca8eb01540c887b4a8e70ef41c254718a560f7e1ef8730a8df03ec00a82e9022d51b61488218a8d7037c03a546986ba0d545465467881a012c34954658b7a19649fd917692db02344b654638a4251863ac8730a8bf171c901545d87d214f4435886f1126206c33f94478e2e0bfa996c7110e26511a973c19927f14b0e0f282ff102e2064449886d0cf61c5429c527990aa2252502c7590afd280630985da939f1bd404f8280936b0fd4202802c92db05d4434853a92c7004c973495b809202a249dc089010e4cb2479c511200d227ea2f945d11b6517c3b3889f12da515449d8089010e23cc99088f691e719d436385c90f0a23ca44fc8db28aa25b4a2f893b113e1de44b1489f91b651544b6945f1276227c3bc8a04913f5154106874b0112020c04386ef0dce0a0414186e50cb60acc0ef86f70d42227c3f98351048124ee044808712b623f450082e3041a1d2c49d89f30cba1bbca2e86e50ece1bdc36385c10b8e4b0c4e7851b136924ee04180870de625c4140828312760acc0ef834724f249aaa2fc089010e4c843624973a792225a4b8c083010e1bcc0fa828292db25c43bf897328be1e144b6504b8626412aa2fc021002206cca2f85c50231517e46d876728bb030405f8089010e1c943a788e2a8b70fa41a8806d1e3551660f18680a65f022404386e5018202fc0448087265d515ea2986c6a8ab236c05f80bd01660edc16a83c2a8a71704a175451a8a23d8c2498f5ea8a3125424b9006a89f44248008315216150de0118222a86716fca1751ef8112021c9908083004a004437691ee8e371c6c4368536a7c7182426148e38e121ba246dc8e3208a236a96ed437103147be26284c30a121052822c77f0eee2842810c5c30a9d3e2633d8f679126205a4e8c2df05f925563aa92dc923b16ac3af491984ca09847c449159ee6098c83048e3a69a02fc05980890022021c011873306d6468c11189d107820ef40d98955122a248c471891903f6241c48e81e3264224da48ec0871ecd24661e08087123a4f8a48ac36b077a06cc1e080b30022468c39989eb0c0e1dbc810891d122a1e1448c491d8022008c48e86f304014086008802304be07ec822878512e223f40439020a08b021c4b688f3204307847b3cf6720420de48258ee7046a4182810d0571f6e0c6482249eb8042004408e495592aa1e144ad49db811202142fc902093a30084008836b022d26de05e80b3037125763a691ee9203146c2c9853891b702f40598973120227ac46d815113b625742fb81b892bb25cc48089eb11b605444ed895d01120214a1985f10be6274430685190a4626dca26c74d0256164c2ae91e90a71512e0108011023127ae0d989eaa89314742d294478a72511617e9443903621ba7b3c083010e02147b3901d04c6407a810c5230be524760418087078209f2480c0890022021c011891d04be240499081fe9203510c48e8901010a51141de9020a88b022404381e3264227daa21d44512b92476a21891ca88b0e6450c54438106021c1e086ef05014d3605e934ca8831a94398534ba7120a0a4f5d34b13d550fe0f193dea87b02fc05982d4a877008c0ff54398e721dbaa1bc86d0a7150d628a84c2a867022404292eca863499418e542f8ea21d9aa16c2a503a6089256ec29f2851076e5798add07ce2b320ecc1d903b61cc2a15c07f05121ed2a14c1cb0449509e31c80b70a2550963268638a69f0f3c9a7542389ae0f2c34f842aa84317ec9e941e98462070c0f4541f8af20f6421f541d833e0e040b0541b81da48faa0cc60109561dbaa0bc3c105a5505607694138336033aa08c4ef0879503e14e826d281b073412e540b80524fcc8b98118a8131ddc3bf8df0a80f1dfc3bb8d4aa80b500ca0287790efa3432a02cdf50f0e3442a01c77f0eee1e0c68753fb80ba4feaa00c04f264d4ffe1f583e5131d4ff637486ed091d4fee0308586a7171334225938b08514e6e018849501214a262ec847c849b098c126448188aa1144804429580960472126c08f24fe4a220a9c7a70121001e26b829501ae125404887a10fea20bc23f8481000e002c9cd815304994fe604382a7019d4fde37686e2a7eb013c01653f38cda4fc63ab8730a7df0b3c37a809705014fb614481c504c2092a164c70b05914fae2b893e9833a03fc09d53e789da10f29e5c4e727950b6e3a983670ecd0b4e16d80b905a54f960c1876ea7c709fc1408185830a09ea9f0c39f05da0e129efc65d0cf54f7628d858d0a714f6e443888ca7b3223c33d53d78bfe) (q (ReplayFast.packedGroup 6 0x3fcc31985f90ede52a4460897f09f22652460c92700ba52d437a8fbb03ce24221f6c0c3016a017c02e8fcb0692529c49342098ad604942e385bb0412262c4a183ed130d08262b581250b761d940a9820909f6272c4ac83ed825615ac2e3876502a6017402d8ec506a226c2104c951137a27f447741258ad61d940a9805d00b6007c0078921138a238447d8415024a25444c589ab04122772092c56b11f6172c2a8801f001e054c4e284150eca0494473805d00b6239447588f504130fa478d83151d9104964e286c70d2a04944a184fb12b1049600f800f082a018402e805b00a20d441048ec51e363c7409284cd078e110c21488c11306263c41d83ed001927f602e805b02560d4476248e1924215ac47085cb11f71afc864878513fa23ea470c153124227142b58765003e003c2e0841511c252e24f0c127024a48ca470c06108961144470910c938b27848b688ee91c33f344e288e09f9b04f4030805d2006112c4ab49c5803e003c20a949d082124862b5876502a61ccc02f805d003e006c00789210aa217044e28fcf244604f47e681190822264c8c0522380be007c00d800f21421054208949d02393f3e06d80c3016a018402f8451006a250c7e790a3099a0f1c21181b9030220ec0b58f7b0f464c7a7e7c03508a2036c030805f00ba04f41a88fcf00de13341e3900f8f2e20e421149c580be016c030801b001e3bf4266811d023206040b581831d5650e406b89931df6110c1e380390932108c4e0d38f0121264e00f800f0d1610524abc94306a2239a490c56b0eca017c02e805b12423bdc76094a506a25282490d4c1018e030c31985d50ad6172c236844100be1d940a9806100ba006c00780db12423f3c7e684cd006a04640c0816b1eae4c7c24c87ab125f218c27e878509fd248606d80c3016a017c09e94a5214201940dc8177030205ac8148f7b263e03d40c4922302ad23e6030805d00b6447c7a3813d201d23a6379876e8ad723a4a4b91f9138a24bc0a9805f00ba006c0078921128615ac47c836b0ec627847e9812b1382261a490c6c111f323a4a4b8921125e017c007801d0ad60dac10088f920a60f0411d909c91f308c411a83c120d523a64e2892f02a613cc030805b11de239c23c86c10d7e0f8c47d88f511f213e432e88e90cf20ff444a88eb129721b429e4921938a24bc06180b500b63d449ff894b037a017402d8ecf0036003c8fc836b12422704a52492186d647e402f805b1e020174767800f003a264c1008ef1045a3c5c1dd8f2f063224840f28956938b24bc0a989c500c2016c7a8844b22cd45b636089b191ce13ec47d492f925e525c1b5856a928f1d4c1b39498925f525c49787630ad524be8fc89b1125e251c35f916d298a5242a63cee3027e3ee24f0c6bb1326278427d89fd92b208344fe50998aae3ed2826d04d04764262a62c75113a5530e030805f00b6112422a8efca97f07944b949938d761b044c954bd845a08c478b497392e64f7aa5dd29b058926c676889d3136124be00d800f125e27064e9811c926b0b7c0f2865d27be1d2c914492f9da21b04497800f003a080402f805d0b322544477893513ba04ac0f28fb4925f003c00e820100be017402d88ed125e27040f28edf217f04fc7da4ed19da226f42d789869da316642ce898a93a7018402e85210b09251e4a386bf136326c42d485a5131526c64d585af1305251e4e989e10b4a26c4106894693c3254410689e093a723bc2d288ea9297031c06187510c71054e4a58153138b031c061863900ba031c06180610ea2161429486369297252c0a9806100be0174007801d0b0e271476890bf202e431ca4b836906d65294118909304021b044e950bfa17e525e06180b5037942fe02f805d217e3f540a989c51da2252c1b4916d0d7e274a8b6c599219325444f0820d11dd42fe0a989c5027e3b46030805d00b63d4476885571e8d271602e815300c2161ca5d494b82a6018402f805d00b64ffc2c389c51ea23c947688f031e8e0c542ab894b202b1d4c3b349c582a627143b349d380ba01842c380c7016a14548b6901522c611342ab8986938b054c9ff94970e9e01740308587018e031402f89030e1208dc86390bf1faa43242ab89c513a61be44e5490392061de447d549780ba01842c3805f2262447c7f990ab0aae1d9c3a78753292327144a5820d11d94ffe06380c327fd15ae06380c300ba15aca489497027e4ffc7f95497a922031c06193ff226152462b580c70186017409e8143202e4ffea1786388ad7031c061805d00b650bc31c8f511e4a05047684153a97e52f406380c30c6e175431c85bb0ad61ccc05a806100ba007c00d800f037205ac2fe876f291e1d9408e818102ee52643758415292e524488d8fef1f2a40e4888803101a603d40c4844702ae260c3e693ff02a55246030805f00ba04f47e89007201608dca48549780b6525c79054bd80b652fc02e8765291e52f2a5fc0c70186170431c94bea983030c05a805f00ba016c00d800f1e063f5409e90ab023a0dac0de54bf80ba016c3b28473297b44b480a813d1e9952ee4e9877b137952e64cd877b131552de3b794b5801e007437886f5040552ce40982fca96309b416854af8bfa1dbaa56d26f103221b448054aba88649baa54c0c3016a529e08981b8a94b23b409588e4a94708d4118905e9327) (ReplayFast.packedGroup 6 0x18402e8951138a25fc22a900b21e215547d1497f80c22714306801d22c243cc228914b12ae26c432c89dc92a3191c306801d088e1134225915121f2255c848865912fd1f06220805d1f421f048648447089a254479e89e720113cf620f90c908820b5c7d08447089a456c2ac84410c1a4fec79e8fa32709456e02f8f3d216d43267d087c10882018402e90c91c52403422989e7200543267d087c10882031c05a8061027e3a648c786ed0a213e8e11a88ec9f4302d422080c70a223cf495092f89e7b45b48644eb78ab223b216bc441018e02d4030805b05ae191c79e8f1d1e4638142228eb71e353cf63238441018e02d4030805d0a2a3cf488e813f1fd93cf63238441088e11344a8911313cf279c8c7464780c24ffc323844d11cb112c8954647a23a16b622a911a85af107c81f82d689773a5c2288e8c85af1834220876f018e031406180b5078206f432c933b0dea0b5a20fc441018a16b4472841f1e7a112c223844d0c8e12ec7d0919522553e86220844b088e11343238951018e031405a8fa30a21191ea4891550c8e454225dc41f1e7a16b447284ba9d47079c4c9c303121f3d9c34044bb8882111c2268951121e12ea4a8d16d1d21243e226844708821dbc4f3864f22a912ee22684470896110402f805d00a2007c007801d21823a8c8a8912b202643e43b7895701b208d434589932122104c4a8803309221bd425d8fa904ce243c95f4f3d8b5a239420f806100ba3cf47d08455027e402a7d0c9c500c21104062805d00a2007c007801d223a40348b08e9908a2036c8a5949112ae42340198fa10ede1a2c8ca841312a243cc24894190dea12ec145915b1f4a132ca4c514d8522493a4f3c0c7016a279a79ec41f0b5a23943278f3c9f47467416a4f3d8882031c05a806122ce3a6c2298455229a458c75bd2231f45107e47285ad0882018402d8f3d27fe107c7a289c51e86113c79a805b00c200744ab8eeb292201747658e0b1e860314028801f001e3e843b7868b232a104c4a88f110922506425d86f501ba0a2c7a08eb7099600dca4cc267121e22ea20fd3ff00b61104062805f00ba014400f800f003a52647088ecf1e023d2c2218f3b2922255c77881c31f421dbc34591950826254478b849109761bd406e828b045a3af401b8267083e243e094890ea933016c2208449088a3ce4a48805b1c1e007c007876f292f1a2c3768412a923007c007854d0c0210429ffc06100b63c7479184491e413cf62d688e50c9e3cf29c6c26724b94afe14581c304ce107e45d8093083e1e943f38212a543018402d8e111c161114704495192a25314361516d803e003c39b873508293cf6220806100b63d447a38449088a3d3479e916d2447007c00784b10a9a10428b6c05b00c23d1c7a884451e7a11247a68e130882432606380b51f471dbc4f3c4b30a2123962d6865711c9263e2a5898e91cb279c220805b003e003c7d190c91e9a110c4728f3ca19319342d6498fa192263a8a9c6eb0d9943262a58992a07f006c0078fcf8e721cdc08e4fcd9e92125c75d4fa380b6279c03085ad0c9a3d1a4f3c5ad13ce111c228865700c219348b149e793ce16b2472c54b11c93e8600f800f11c9279e220801f0036003c4f3854b082a104408c89fd8e6a1bc48c049e780c2279c225864d2299279e32b864d22a5278622086ca91cb105420886f1131d16b62d6812511ca279a4eec0c3016a01840dc81bd02d606041dc91d11f49274e05a92be938b018402f90bd298642ea4d8d08d08aa422a472c77f13c5222606380b50a211f06220948e8b5b18f42d64643902e1fc412145ad8b5a23942d7864311121f040a449ab8e561c942c2498f8036003ca4d811c930f1ce48c049838d9a1b2c3318692924f031405a86cd0de60b5247fc28b00a21ed491389e1042116b64728441124e16b447f8987088e049495089829317030c05a805f216a525c0dc83c103020ee40b590ed23a23e824c1c0c7018a030c05a805f0a2a42d48ca94970372060411890ed077205ac4c18fa0930f031c06280c3016a018402f8515217608c48ca94970372060487883b902d63e8c4c1c28b239d23fe2d68441024a249c2e985490e6e239400e8983088e23fc06380b500c2145484549838b5a110409292a111ca261c2d68441024a249c2e985490e6e260a4c3c0c7016a14548424983803a23fe8e393908b5b1e042d6844d088e249c4728441024a031c05a805f003a1454860915112ae424411888fe92ff017c860828b0462030c05a81b9037a05ac0c083b9239e3ea24abc68f272116b609289570b5a1dec50a495791ca110406380b500c214548b049518eaa274a4a1c8130605249e47284410b5e249ca47912a924f110409280610ba6152c490d48f1213446c47dc447222123e689b88a9207d23d6345876e91df1bd404f84c691cb13ec09288e491d70ef40de48e7879611f2472c781140d23861f68f1c918308347e540038016000c9c6456b8cba19e21f6c44b08a244320a9c5fb2871049600d800f024a251c0a9811c84131e1450641538ad61d940a980c7018616ec2e38639297223e402d844b0886152c79e41258ad61d940a9806100ba049410483ed08961144460813d0a96400a460c0610a9644321f6c56b024a171c2dd876502a61ccc06380c300ba262c4a1898702560fb44e2898f12ae)))) (q (q (ReplayFast.packedGroup 6 0x283a320c8570dd627c449c890b00f6020403f86ef122e079c134880510aa127c1f3899707d626cc24e87fd10ee01f436b89991ed2190430685eb0bbe2762320c4f300f601fc4c68f850c8220024ccc6d710ae1bac4f88939121601ec040807f0dde245c0f38269100a215424f83e7132e0fac4d987fd24c226444b7887700fa05c430685df13b217ac80e91d511b3011c1014171810201ec485807f122e09a44028855093a13cc3fe9261132225bc3ec887700fa263440081711332276432085de82e301f403d817111b1279603e807b02e1000e34f800293bf27943bd8a0e935b057c2f849998eda057c2f7872f0715264603e807f06f926363b692a092fb13c4490c2a9019d246e48d8eed046a419a48dc22d04623c4a486c4ed0ad24e5246bc2df0692479c0b848578dd61bbc49c88d710ae201c3bc890c91af24e448f890b273e20040d9893911ae046c040807b1216127c1f1939f10021bbc03e807f12364f540cd921f0a4624847b586d71ed1235e46b891f8ef21e1c4be48d79272235c3c28800921b01ec03f891f131a27e246bc9390eda243432c81b3010201ec48584f3093a215c40387db00fa01fc37786eb02da235c462898d83ce09a2489c53502352436485891b121a2634375858b010201ec489899109ee21461f288510939244e2e48912931b162c485808100f60fac24f885190a21f0c29e490d80fa01ec03f86ef0dd624344d781e704d220143ec81b302e2233a48dc90b010201ec2e185c50dd6244c377898d09ee0f9c24e88511092246a4c6c77f1331246e34081e71235244e3bf89f49003242c3b6808100f601fc37786eb1226277c0f3826910021ff4402881510ee215424f83e307ce0fac4d692a90a9e26344f4835b06054aa603e80810a32148c2f089d6a543170c32c49a38396088a4c6c9a313be26341f585c71359268e2e485c513220fac4c2490b8dd6242c37689a292371dfc48d524f85da0cea911c1e50cf5242e91186ef0dda242a911c07b00fe079c1348801102a212433d8717060146c62e28766927f1c9c3b34939927e24e28b6ca0524e5456e3c28938a2a716e42a7493f8ef224fa868c29f045143260f1824327be413644787eea083009c0098200a07f0c8c1134fa38396089a7d0d3fd0dc53e7e06c80029f170b9c1c3478d878e109a001c0030f193cf60e3946c9da3012c08f4eb78eb21d5c21d49e787d60fa456549e183860a5c10840df81be4e0a4eec68f13a707340ff498f8a4617ba4c5c66f005925fe1e4849308f925461c583b6924f1ab4a3f492182ee45d205ad04d046a02d2484c0e729191ece0cb87b291ff1bb433884870dc123e600b83d128e20b94a4148f381ee0c9409948ed83460ed2444c25704fd20ce392871f0e5647fc14f82248fcb113c24c803901ae13341e387e5290e20ec41e883310ba0fbc2d284fc8fcb113c24c803901ae164c2cc83ef275613f23e0c5930b32167c6c3479380fa01642a9818d0f26521a3c8c3c7099a126401c937311761e94094883d08451946074948c8c8f147429b44bb8fca084225cd2270425107e2ea8632883b17ac0b142d78ca21dba063c5330e61030e393872f068502d611890648013031c20e80b508821454004895100c2016c0618f1d1e36110c79040c3883e183402e82d70186107405a81b9088201843b291b10ba2150408985890eb20dc220ec2d70972191c81f8441083a1dba25cc00912a20b5c030805b1e3a3c6c22186571e4101462218ecc80130b5c0048657018e274c004c0510012254416b806109761dbc32987c080a312e4028845112a20b5c220806112fe242225cc2d7088210763b29152840b099c04940518012254416b841f0882018402e910d1d1a400c0c8898f2292036c2678765040a194c3b7841d00c2017c859892721d608d41458051262e084a20ec06100be42cc00e81c703864344841827111150146030805f21660a2c02887e7244e4954a15807b21a23e7c139921e840b01848a48765099e036c22085d10aa2018402f90b300ba400c06180b5037a06e41de817711f10026102806d0896111c20f895100ba10748038559001223b220ec2050cae0b5a102c2050896111c4a88441083a40fca47898b210a1f0418594b6883b11040308920840b11044a884470896031c05a805d11e601b41028eb7083d081620f860d0896111c4a882d70882018402e888922221d9400485d30a8216243aa876513c10026225844712a2017c85a91110aa20b5c00d800f0b6e046408e830b210a08c40e1841f0896111c4a8805d200e0644888805f216a13640628177030246548208f8b21da01f4004841d0409083e25c92a880130a2c11a80d900a24954033883d11fe10ac004820f248d14063c88500938b110436649bd838608424d8c86f10360c0a4c7c44105ae25fe32b948e92a30b5c2a582d70882007c007898f082123ae39787290b11230e4618f1d08a64432461c44d088a3c6a16bc2d70c8e1f0606180b5030606e2323c01b001e180c2ff811885af107c30693fb00be017402d801d05ae1f04323895112fe13644d88f171e963b3c78080dd0516110c2ac8f3b1186255ca3a8ef1244e070c116821106323cbc32c80c3016a23aa4d8c60d27f6110432c8ed092ff018402d860d27f601747a18f451d9618fc2aa865913792546323860d27f6) (ReplayFast.packedGroup 6 0x1de463b555daaba36aaaafd4430a755486a9088108a1704ac285555d8ef2369aa69c1e729a5556e1f583e91a3155666c087f385be0d24a5b450b8a1617721a6c8970fe60d32aabc0b11106187aaaac2df06920bf2a75c1e529d5534ea698b38aaa7181ca7e55518c2618546ce4b858c262e12aa7c1e704d24bde97b8302aa9b3e2c0cc93ce975f0d445d7554b841a4322aa4c8130f7d53d610686a08a1753d42ae45058a0a142aaa3c02b0a65551616f83492891550e9578412aa834d7c21f553f87d6191ca9ed3ab0d0154ee2c1858509da18daa9cc015004e0472a9bcdc50ef2370aa9ac2df07ca5112a99c045023954c62d785991a3954be2d485931a5154b62d78d22aa5714ac8c2552989f601b47a55527a9ea45baa92c2bf057a2af2a91c52b0e61548643b85dca9b30b7c0f094d8aa3f0b0453551e18a3e183c8f0551d864e0e129e7c38b279e0e1aa8dc78b10620fc2a8cc015005610429f8c7350cc64fc2a8bcd6107ca34faa89c5a50b5234f28c4d273231154462748638a86b020c04480b3018250d200cc0850032542aa87d50307094076a87901d0b621f046be550faa265444a8755158c2a47a2a89cd751b0e166c68f55118b22169c694550f9a7a163c6d4473d8e761d0439e8c86aa1b04d419c550b870e0e24043950291eb1cd447a5509810a021c1c45507816602f40de55058b3e16cc6944633817618caa81c2f305ea00b2a6bc24729ad54060f082faa9ff19a43319480a9fb14842dd854ea9f7077c18154698a3e51a2a7cd4f729f211442218eeaa9f33f042ac908aa9ef420c2ac8fbea9eb21cc43c54f38c1e31aa536c1e714d953c60148017022d53be3ab866f0e6153a6036814886b31cac39394e886970d2c1ac8a9ea9db08d479054eb83ce29aaa74c21f0d71539e3968384a9cb17e4291854f07a2538e0268412a9c31d54398504da09a0902a6fc1e703c22bca6cfc51d0a36367aa6ec1e703ca2982a6dc7811bb153661a382faa7870fac9e154d782960e22a6ac7510e61212642493dea88b511429e494b92962252a69c1e514ed53463a983690675533e1f58678a99b205c44993dea9970b7c3a5878ea9930b7c17d54c59ece0c0aa61c757067d4b7696e89d0a98314a450242d181da4cf416854b7a88a2402a5ac86f0f8a0522a54c12b10de1f140a252798eaa10bc2bf449f893e49e433f54a7808e02a21efc3dd07bd40be1a3902ea94b2eac3bd8b9894db079453654a38b22168c6d154a1811a127a7cec7811f3952766f6877b1bad526e176839f070d526602380a2a923225444b881b10da0c0438c853aa91f0394051548d83ca4f7a8ecc3eb23b145b68b68586a9131d3c35c54718eaa1ae2a36c10b005951a630d85daa8c7032c1da4cf581f2045a4e5ca0d13c618544e547838f061df43bb8cf48f0733dc3c18dd0a89b2b4c3c48ab49b0b36143c2877f1b0d36166c287811b2950aea1387790eee3652a13cd970efe36626f1cde30ef21dec6c24de39b2e1e146c44bff97fe378c3bc87771bbd378e5ff8de10efe378a5ffc77b0f0a1e046fa4bfba84a2fec3bc8bfea84b1dec3c28c0ca8371e043c1877719fd50660cf83b2a7ff00a400b811ca7fb005c100450b8a16033a9fdc52b00594ee6300930ea75f14ec9d5c86d11294e7e19e938b833a03fc0b1538591624e0e409886705fa4db638c8538a69703bc28a45a18b4228069d78a00a63f186c4d651ed825647b2500c51d14014c5e01682f5261314b439852a581ba4a9295fc0c9037947ce1be91f324d5339e95f8ce90ef2339a95fc77d0f0e365a65cc391197140fe95f87870f1240fa95fd2bf0ef61de467e52bf9a1e1e1467f52a987d2476a91ad2350f0e1e245fd5235977e1e145e251ef8d721afc21b40c5818a00b28f3c5090b9219628eac34b13a145fe2058a1583ee1a4a503ca070ef21dfc50a4a07941a1ddc503508fa11e1de43c38bc8a11f30343be8bc4a0fb1ddc3bf8c0ca0cf40843bc877f181d41666ec87791ba940fe6f0877d19f940be4d8853ca04b118c35c86c4a04330343bb8c0aa03b16842d1858d1a593e9e3c28d969f3b1ddc5ff4bef8b4616345f74f8581b64c22000c28d00013e060c592348fef062c3fb480b81aa202a3d4c0570f511e4e26c879292331da49a5424d81aa093248ac91912291f3e03d87ce859303741644f6b89c6509a7b4c0db271522ce26888b2915f036c45748898dde2222789c0ed26d9081601b820493f308dca5149f586be51a24f8c73728c507a601981e893b3035c98f49b38542506a4d6c51b289926660cd942484930a4c12449978bfe40824bfc5fd135925be0ea903e922f132c4bf441d83421072477c60911dd242e151919491b318048f74891832e04d242bc0ff291120ce069889090030b9c1c247fd8dd64ee23b8c6a9106519062dd94c48bd306842f445df854a45fa0b8c93900fa020403d807f10ae1bbc375891713e2079c13487fd24c226444b7864102e23e047b586d307023e9c3b88f9c82e3190442b86eb13e224e4485807b010201fc377891703ce09a44028855093e0f9c4cb83eb13661ff4930899112de21dc248807d100240bc82c8171008e183405485df02be2762400c64110ae1bac4f8893900f6020403f86ef122e079c13487fd24c226444b7807d0da6096c46c908f204a0e0483e87718ee2)) (q (ReplayFast.packedGroup 6 0xab4114566f834604e2a5dc0d9297601bab36c04f040559ae9c08588a96b52d429e566989d2123ab0ec72f0e52160a4f0c7392c391fa6376930e86c70c444f087e906c5599e661839918e559968b9854eacc714b42c2566186ca4d52b2fc04f2c1d017602e950b01fe00b27cfc28b1f3d597696a84e10afd596e0ca8160a59b037496647b180a61ec2b2cd1ff044d237e043808304fa237ab2bc96f087e5504015832d044d521e26c9486acab134c1e58422883b03fc20e56538cca1b8a4c7c5f9131d21164338844aca30364037564f84be023ab26c66b274508264f182090ef6278ab25cfe90ab24402b24d10b0d3e44027eac31306223f52b23c72d0e4a0cfab22c2e10f1d590e77b869f1e3959069ed86a293db150439849e393c61de44f6563fa746095ca7353a38dde4e8a8f3c60123cd56ae3b480a085930a3c164537b813e4deaa11c5fd2b5545fe37a917ea77f1bc49df420581aa08129e9c5f727a505762fe815ca79b17e49e6540b81ee22429aec02b281523e61ee88f88f2301543c8525183164d72260c2f3070912fe260876d097d278618889e0842f1a7ca119251042d58f616782cd019d58ee02691d7023158e60a885dc88230134208563781de499ab1ad1fd23ca49bab19c51d0a7221a48fe563185465052b17c6e30bbe1ae2b16d61905a958ae0418089098958a609785852bfa160ab13c12f067d57b6a9695ec8033021404380bd017e4d0400c400181aa00029bfc5fd26fd031605f80c4ac4b1cb4392833cab8f069c1d9537fab8e17cc9bf81a1019d4afe05c92beac4706540b45621809a0472afdc2f102d13446afd8d10ac3f427c1188f18ac0300b40ad950aaa4714ac1f04bc78eb2548a4facbc713ea5802b0ec2e527e54f4e31193d2ab77012c0fd445980da1162984c7552611432e04280870715415eadd913a9eff43fc88a8775222d245648a90cb1efe099c82b560f8112583a866c1a7070d3e367c190cd1f1a09948354f83ac3a09841338f82ac3b3ddc131905c96770e4c1c88b3a9557184c555561baa5a5182976d2ed0be2138c31c55bba2aa1dd48ab415d82ba56eaa30c52928c1586614e82a30dc5585e14e825cac2b010c0395613a0ee3e5c13390de833b067409a49d980722762b06c7772c1958463c083611625346e24c8d1aa733009c9cc560f87a200b2b06c35b06c22a3ab05c3dd091d582619f833b034604d2b03c7352bee54ae39a95ed2a55581679190df046a42a2ac3c0b72b0d580e1558224ac030d6c1b08a7aabff54442f955fd89da10e2afdccd5071e3232afcc2e5238157de1729460a383470419c50f19e2a43b422390f0abaf04248c255d58eae54b43984c37abaa30da608c39118214a761e795e695532aa494e8a9293f3575c77289f9209154162d89504abeb078412055f3867e57c60818730abdf578c89655ed8eb24c22af5c109005957a61b9830cabcf0ba4175802caa5b0bbca9655e58ae657862b38730abaf5784aeb552d85e200b2554c39307322aa264fc2ad04491c462d585b11a3d14de3888536986f327c1cc8c36aa2742a483b82311e45361ea89952d1b0d578e89787752209578611d822d1ded577e3ac852d05e21cc29f1c09f27c5577650287592bb71cbc19d4c1787220e4c60b55d986aa2a3aa98c5a52a61575e84b89f91e152f1e5e389f506ae2b1a649cc93069e0d745524c93986e0d445634c2b99260e6461555d587260e4461155cb8ea6572aae9c603261d574607d80fd0e61573e377876eab1b1cecac655cd9d8a0c6478c55cb85e20ceaae4c19b0c714dee304937aab8f17f42f655c585c20b7c60d55c399160e3c66955c18eca4442addc5310bdd273e3bb8cd2803f05fc00f903e82ff1cd4adf401f8dde05fc00f87352b7e095c33286ef0dce1b8c27595bb013e18244e7828323261af43478515098d05fe39a94ae803f095c33286ef0dce1b8c27580890e6a123c00f82570dde56ec999838902b2033c166828102fe1dba999c3a1266556fe37795bd8c061dbaaddc095059e0a02adcd5bb0b5256e2addcd7f0b3a3492adcc5931a5d2db65b6877916d1348e16d940496f7348c2d485931a592d9e6ca85931b712d965b285a70b222d9a5b2cb7b0b362d92252c4a50edd56deadb877d0ef22d7aadbcba90f0e2d8aadacce70b52164cad9cd2b0ef234ba691cd7d0b3a348a803c90f05f5400e3bf8c8a9d93401c764844b20054d162c293450afd56c639d873f1b7556be39d8741191556b63ae86ccab57057c2f955a98be618eaad3c0b9016e0ed2ad2c1e703ca29d2ad1c3cf0875093601c824ca3bf186c8ef55a182563fc2acfc2a107695676458875ea3bf147c8ef559b8ef22f3aacccd4b0efa3362acbcba703ce302a6a6cd4d0ef23522acad58f1ba1564e0d99404ab23078c592558f8ef23732ac6c7450e8e31a2ac5c84b10b556263f98bce8a17186c28f850aab0f02ec31d5581ab0256163be95838f0e373aac0ccf72aff1de4679557d87ce51621a5c34b06a62ed26bbc5971aed55ee3aa8731131719b44c55579809e104cabbc02b03fd2f1e4fa8bc6aaeb10d435c55738a5619b4a7055718a564fcaab7d28109f955b69d58646aad720bc3d0525d81ba1c2c147925caad3078c7e1450b8e9a142aab3c37323795516aa28dc6a0b34164ab2c77b0f0a37aaab1cc7b2ac3) (q (ReplayFast.packedGroup 6 0xf3c21b575f806a1144b9e575d8d5a5042250c4df094117962f281628feb00cc11d806f0f2e1fd49f6531b809e1a3c98d93f4858b0a2416244a188d212842885745853a5d12a58c29d29615d6e225973caeb308c40e180332e7a07ac3f0879c842b0854babc03324595d568ff8224858b09841625301899a110c98057538cca1a4a6c3c3cf1b0d5d4628886010a295d3e3778284a4cf03c4933574d89e226628d3c4e9234d5d2e231931c86b30bbc1ac94eeae9308d4b2852678546499a994c44326515d1e35a82248c43154ca438621110620faba2c26d05a95d0e06d87b09f43179c7d0413b834604ea970c0ed25c15d0626583c908fd1ef62b48998843308643de9476a54b1c2c952573f820257c2916d22d00dd4fd695793f4a90b069409a5227845a10ac34f8841244e5212b9ec0db00dd5cee02191a488571a7c1e384db08554b269648588a8831aaca204d8788c2249a688cd111e76112c8a84d118886111c7a547119b0e16cc3884ccf861a33360258118993329446c78ccd2c663722619cc33199e0e3c6434c1f9906341c1c78ccc983b30746188399193130761c9839118392d5661983930722307a5a7c56f0aca1cc259dcb3b167a2d3c1cc8b6296772cec5a6838f16a930de61b8d10ae7330bc1cc8c96ae6f02dc8d14f5bae6e09941308f5aae6f3d541318fb8ae6b54b49e05733802a028c13e573182621d642c1572f9c1212b4706572d8e6a1ce40e58200ae57013c20b56f78e661ce4b7b57298e661ce41ba89f51c315bde1ba89f51cf1375e399873906ea27d471944ad80921cd439b84ac823f013408f44ad87a212b25cbc7330e6e1ce45cb8dd70b1a165c5f04dd7972e1ccc39c97292ded2e5e39a8733172e5bdc2c88dd703ca2c425cbc7350e661cdc2c68597172d5ca62c88bfcae4f1ccc39c837513ea38127eac3451faa513a9d6c38b033e0e122edc51d275a176ab92c3910726306ab91c10502c15c86112834281d703ac03b4c1187263042674cc5d196e0e3c674571f997a31ac1c78cecae3b29eca6e8ac080f303a403c571b81d201dab8cc4a90bc65a72b8bc01500561052b8ac52129c15c261c89708ae231bc4b8857138bfe50e2b88c605080e58aab87c40122a55c36008802304015c2e377893aa8631bd48c0480b8062202a919c74d025650c20a7c51f299505360a6814f24654cde0438085266d3abe93b926a9d5b3ab4b858ea904c23abab85c26304ca3b8ab84c083010e2452471c0c1017e022404388e2a78b152c20a4f05810e02149e24ead9d5a3b841338f04ae0f14a42fa46438c860bfa9cbc0290a5e4e5cb4785ecae0b021c0449320942b1bcc2068a149113095c444828301c6028ab81d1bd00965b7a13ac7350e7209d2b80c4eb26195bfe07392daadfb1cd439986ccadf71ddc60654df82d65b9a48cc7230046021c008808321962464a2a51a78bd6469a5fcc0db01b239c210ac1c3046208525cbcd8d03ca2bda599ca8517f2078c5994a6d94da2e5c0f08b0aa47b48f457e427584ea07f25bed4df0e6a1cdc5be8a66a9bf1cd439b94de96fb07945be4b2f83c62cbab7cce7f0fca39eab7bc7350e6e1ce46c18af103ca2f72b7ac15f293548a612b93e08cf348a433c56f38ed65b9406756f18e662ffa25cc84103860a2c25c56ef85320a2c73a56ed83860a2c1094831907220c2256c4ad082d5bae25a9392add31974a6556e781ae595424a89c0adcb18a4a325667acce3762164c0dd05915b8e3ab8342adc31bbc33586e2adbf095c12d81feadbb18143f454f58e9653d2b6dc19525715b6693b95f4a6c31cdc9b0432f8d725b541978730adaf0aac90b822303aa0c32b6ac2ab02a95b4eae8802cada31cdc19d833f034657cc4f88134ad9f094c1c5508b9dde11348455313802a4c4ab66c04501515b2e022802d021602a2b64c2e906195b1e07381b8ad8b114487756c38c0a101c2a755edabda00b2b18c4f12c6125fe244897ead8313c42749386a19b068486656bf8a52582a323c457108a191ab5ec20d05c60c6ab5dc05300aa016476550f7899a134487b56b983964e42b5bc7370bf21dbab5ac76d050159963039664ad6717fc2db9637809a153a962c26701aa1f9c40692c4a2a714848a955db810e0aa4b1b4c9b8e4e576a619cd0b19360e6461956b18556088a001c4db00055abe069806ead5b138421e56ab81de196265ccceb197236ea601c01700e92ed658c8a8d03ce29d25a3c1e103c6300a593cb27176a07845a34b2783ca078c5935437a86e033ab54c30b11410cb61148225065a47fab53c02508255a963bb877f14b15a8eae88116ad4346e49c8569f81ea055a0ecc1d904b905960cf838102c95a762749478ad3717540b1566d8d1e59b2b4cc1d923b94a6e94d82c2ad2f104c0148116ad2b0a5c3d656938796134c2125691816e032c288568b80265a2aa4bc0290026525a5a8cb3524de2d42b47c1a102c15a36572808d14e12026027802d07f659b2164c28f10120b22b45c02908255a26268826724b9488603f828904c24882b43cfbb06223ed2b42cf5706223d7241bc8370f555a0e37795d283a7074c1528222ad0359641148103019204cab3fc229019204e20cec0ff033959f627383d7087d59ee02592deacf314842c1567785464aac8c956538dd6594ab3ac489272d59ce07b8136ace3) (ReplayFast.packedGroup 6 0x34b6a828d2d0b5e36a27fcc5530aaa3fe222bc58f23b6211422b58438176032c0db5841af4e1ae2c1fc527022d60f6b61872b277d60ee12a867303b960e61ff86caaa930d5caa458378b4a58cac1ac5bb2a2160ce3c28296b0631e1c6635549a4de5524a74c5af29d160beb0c9352b05b0db4900582b982232aac14d52d005a19cc4f856a780225a9ac13d07721be08b4854581981ae6062b98c4eb091d18ae31597309153132c4545825823654ac08b5823abfa26aac10c7791a05607e0cb9814b03b1c1c9c35735a322582c2c2523b817e54b491d52fd809e1a3c97e555780fa176426a9556a4771d6491d9734b0331254c0c581b8a424f52ac2d58519ed606626588bab02f11040375815ad5606dac09c6a7269d52aea5591f0b0231cb4bea57fda20a4354385910aafe70c942c24d178b52169468b4a87950e2f041ab8ac0852f0a5c562835717890a5e1ae835515150a4e14b82932129510e29e94432fb1307ea218300950f0d741aa8a86983b307460f57abaf5617cabc8c10502cd1cee3a0873b18d55c5607797fc8bcb064c2f253978e6e5c52242c485272d4d260cd9348a59b1344966400183160002473c4d311cd5e162499740add703c4bf956b38c025e12994c4cd2651054e37a81528f7b13b43de56af80625abaa43c553290d00660128018a74f17e49d355f783025e42af9c1772f2554ae29096b281cb0394b75535d804a4d72a7fc2e52a55409681286cc91f31d6447c479188861e42928c05924a14dfe294937ea9df0bc4af9525d89a249728f7c74f23dd085e14c8216a3bf1d148ef54d385f2534a00cc0110031347639c95f696f734745bd538d8cce53fa698c2ef29dd349e6938d370c2a34c2490c6e10dce13bc490529981c24e4a8fbc04b23ed458608b811b009a4f328a4c055031e1ed2101c04b005a045c14a820307f6599279ac0d52719179614d929883433c047788ebd23a23c5a0bec1a101f205f42f24d119e6a34442268449088a3ce279ad1611e6a114c2278f429e6b452422a8f34a2c345848a548e191c2446ac07c5ff0b8a1962c06c1110216262ac05c2ab0451476632e91d92756533aa8dc5bb2f924802330c65d0cc2546ab5ec74b2d79602623289268c73066c31c45e98bd21612c03c2e312b9601607b8134b007198c9df5801885e1d54290857eafff1974a7a57fd89ca055aad0c59f2b4146268c493d4aff7207443257f98e6e4f5aa68c3eb0a3625b28b0d4d122c15fdeb5585110cb146b60e88685272101262078415009246b2bfacdcf02a22962bf9c4e50a294b1611692c4afe31d542c257ef83460ccc91757eda38204caa98c1e103c630026bfc5ab1afd54be37386e11aeb0aa43844d1d8b66167c2d58d1c9a3f54c4a978d1f0b3a35d29e2c6050a9d3ede2a58fd69eb701349e24f599f6e3d6c7ac57eba7323b428c4d1890cb15fa633194e0afcf03b40de57e58b0a03dc9a257e3841a04ac18f57e182565e2abefc22905560e12beec25b03b95f6e026854b23ae0472becc2e106015f5ea668302afab0cf419f82ab2ea95f4e34586c6afa30dacbe657cf82563fa2be6c30d0e521d9aba9c6eb0a4a149c8c285452ea558e630d9638af971974a6757c98a42153c026841300520f541e7857f0b0a069409988f313e1581e1729606af8f1bb48c057c58a525962be1c6eb2ea55f0611f8efeaf7f106c2c257bd899a13fabddc1e7111e204ca23867aa3b316348ec57b9a09241bc18c8fbaaab72b241a88c389a9f556c69083e71a9d4b0e1ab92c2af6f1ddc59157b58efe5ece3bc8b24af631d745ff57af88e6143abd6c2e1200d4a76357967080c3018494e57ab82c2059c0d085eca00b3ce424a8f3693cf514480241db93ce076c5714fd7809a4ffc20a4fb781163d6c7db82671fad270606b803113824a9abd4c35d06a2309abd3d35f086d5e9600a802702314cf605c933c83b7076c4f383e515a95e8e087810913154c9e0269326af430c2c14a49e793ce076abcfd1912f3611e2bcec38f0732336abcdc4df091d4a2626a9288a01f5d6c266900ea7f703f49fd579989c2161abcbc6ef261d5e569d481f52845058e07c8162a91f0114a47579381f206540b1579181c2028e02280a2af1f36acbc6c7851b755e2e1a481452a922742bc4c5ff17fd5e1e39c95e70e6130b660b8c2ca8f71b9c14184eb28f55e1638e919c91ff00ac12e82a911fd5dee0f2977b06055e0e78590dd08a2435abc0c027002607fabbfc6ef04ae0a0aae0d5c122a15df60259660aef73d9c33e57798e764b5a971c6f505091f06172836507864b8c19d45b18f825de42d585b11ae9504e04484e928255de63e08da90f8216946be57778c1e36eabbacdc32aa2373aafdc2ed2bf518e68e2863891d31cd4474577381920892af0c28f239d534668884511e891b0e33586650d851dc6399875323f2534419e83c30ee257840ce53f58dea144202fc05f27e9544629096c2a8471bcc34953b5a76a5444a11577185be52daa88d0cd2a215dbe2cf875eaedb069c31c576b8dde095c37353e389124d0a91fc6f527c540b639687250675408e76c902d0462408a3e8c4cf03261eb20abc2af247d001626780d7092a17640ab87d10f9a213c3d3847d000a0242bb4c70909d61b9abb3c4832ecb1bb49c353f583964fd2136c26d05a55d8e34a8428aec3))))) (q (q (q (ReplayFast.packedGroup 6 0x184c30d8d288b03161c2c084332795501e3bd8d3a9a9b1804c504c8fa80e3532613c7050e0e033a608cc11184e3044bce8c8e982360ac1c78c111889011e0238200afc34d7c45c57b985be25cab74c5992fc15b46bdc8c42aa430544a9053718a3e5ba2907c5212af53f363b682849f7702e49b846a58d5e1a94b684f938bb2239a569cad70f0a2b4a7c8c9e71d6a04f475ccfbb1d7212542498f909d73443c24c8f929d6b3ad47e6849309323ae27ddcf952246125c8884f8d9fba3eec11d8ec496d73e349078b6a95b32b5c3bf8ad8a9cb0b6413e53a7a9ca4e9ac20c72b0e5e6102531c26714c5029e07180a6869b078ca1f82bb06990026004988292fb00244be5877801261da808c00920213d860048f60abdb0024af65829801260a28fbc00923ed48ee004923a92430024490575380125d4ac06c00930195c56004971484070024101579580125e52a09c00928254fee00493fa931700244c5557b801255eabd1c0092f455e1e0049786a4930024924531b80124c6ab2fc0092cbd499e004926682af00240ab56f380125bcaaeac0092ba94ea600493a8a62f002498b56cb80125b2a404c009101159960049664abb70024aed550f8012543aa1bc009286d58f6004963cacbb0024b2e5631801258c2b00c0092c014dfe004937eac1f0024b0754ff801253fab0dc0092c35575e00495d6ac0f0024b03533380124ccaa36c00928d9579e00495e6aa5b0024a96450580121412a81c0092a05542e004950a936b00244da52e780124b9a95dc00925754d76004935ca82b0024a0a53f980124fe24d9c00913654a8e00492a2a74b00249d252d580124b528c2c0092309461e0049186819f00240675177801245da016c009005945ce0049172b14b052c2ee49b192020d544d858a3833a0cf2c50c6f52871627e69e93a2ab3b0ca4b3753c3a7865672c4ec6f5261d626e7b3943eac5f19acb1758538c121fa29d5d3ab12015ee63c28c3eaa8f009caa3573f82a202340b954e784ae539cbb5449f88f6127ab3ac6d70711145e054895b008e5f0a024c0490a2d4f8e9f183812ce94f8e376848927c61b94335932492ff4edc4bf872b02cb17ec24493e302ca17c28b5c7311a7b00248b54d2d9a7a34b2b43c6f1037d49fe0ca8177036d0fde19381d284cb0fdc9e24249abee060408b811b01fa480a01bc03704ca0714047927f049157ae2ac938ea973002408795eaa1275cfc09a50058cd61bbc37485df29113ad68028eb4a0ab111c85a504baf72412cb438fbc940f0a64c2949e3878e0fba4e5c6f11329266e37689958c0250e24afd11d21521a7c8994959a1263d4411890c6928f08f411b9054920708b46ff46619dfe3bbc320c22d1e290e5e37786e284170b8c1058397063508262d5894a803717248fc400980120822007c895011a1f640ba40098cc2006c0078009140e19048fc89471183171408e464192b2257a004c00906a2240a00ec08d04d5002650380090c820074a1994532971049609588c0803b0074330801b001e04940d981188c83266c104401d8c820074092c9e3024a1e144e5401d932a171c2ff86c10039266e330836b0cc2006c007899a932b00244ca499b8366045a00ec6610036003c00e81b3022e50e4be886ef03fd26564ca877913356266375876e9f9308c47e458979d5a3e3409f8f58b12b0d0c3978584a88f1754247513f911e204ca239222a00344fc80052e3813e4b8a83dc5591fc9283683d90728cc319843be86610f0e28324acc77912b1624e1198ee2b1231b34c47c6c725431d3c3b3507b8d3e41ea4bdc5ff254125de2ff86588cc325dc4bd465f8cbe1982c46c23b1e01622e89f8ffe92ef1de44bb588984b60e2ac43c73107060762815d03520560c547d858858dc21b9c15481d8b1071cdcae8854523ed4996932831ea9b712544194b338eee536a536ca6d1665191e27d83e90c8d0b2626882c8b10362047ca80dd1f0d620606a80d721b961fe27396bf236d307e60f853c9a931ddc6a44831893200e422183c7260220c41f855fb8f464dca0b4c5eb02d1179e2f384e92c1505a6afd838502d161f605e8f05076561ee5d482bb1a1d61e626d84288e071344147870b0e0561de3ac858513561cbcaf6587585760b045d3473b8e7e1ceac39c4cb092a13f49408092b0e30e6464e5253878e494aaf6cbc72bd943d62ab855521e944fe89f85590aaa44f289fd13f0aae450ac37cded0ef237a2c36c557271d494e02c84db24a561ae3bb94518efe35ba808c7311ec314c4297802c93c30f744f049e7a8a2279c7b08499202161a62c885a315f9619e86c85571fb9619626684d10996457a563cb2114ea0afc563586389a21c2c281586181fa3b42c2fd81f0b0561760cd8658b0b715148d7411f9da2047c3495859aed613ac9d142918a96046a0e3c1c70522092ac2bc6ef0ce60954371538fa6524e3c9b9497d810e25f2956c07d25590dfe0cf837f2e4561562258f9eb0a7034c0015851816e032c28a467d8cba079433e58238c26183c697504b862a412ab69d8232355016e02d803f2da5613ea698a8f03c6079459c584d8a52160ac25ca5b0ef2295ac24c9ad1b714a9626892a4b08f01fc1449254b08b03c428a4d3d8aa254142cc8d3ca57b079c4b948e791ce4af4b2a5277a4ee09128edc2572ca5252e1f5894b299d) (ReplayFast.packedGroup 6 0x1d5cc64599781da22ae45581b8b32b1ac49af91bb2f4d664e11f823d046e411acc8ceeb1dde110c774598b8ef2310ac11d98b1dfd34a6b6a99909a4f34a469398231a7d664692f91eeb31f0c24666598d8ef21e1469f598b9df6110c77e52f5a5ea172a85dc23720ab4154228844b2165415682a90bab3132b5c3bc8adab30f4d2c21e8d10b30b3d2c0a08ecc9d6704f48058ec89d573aa475583631d65402e22884472015660e90c83c2b30313b4bb048fb86ca3c1446d43b187625e9a470c7791ae10fb647083ed11f63c82cbfc5af0b3a36a22d6c5ad1e42112478e45ad889a16b2cbec50f1a2165ee2ac9120aeeb65bc69d41259a8a310c695812515ad51be411927b28de0c32336c7390cd927b63c28c7a8cdb3c14173866d13d95546aa89774b2f31cb41f0466d8cda19bcc5b597782562c02cbacd7d0256316acb3d967222565ce0368146b2e31de46414feb881e3fac762806d03b55dde9258ec498f304ac63c57759b4e378430d9774aaa35544bbb977487db0fb42218f1ab2df1dec6a5525f819a497acb6c083011212facb5c30d0096468235bc6b7067d65a60958fdcb2cf3c8c223911ca5530fa4a9e92a8b2871a3cca1445b89ee116acb2c68d0d8d658e8e2934ab2c3527c0fa992e9fbb3fd47f7870b1fb9657e27b806d08b565763549602b2b717fc2e485210ea253f423097e4908b19744a5445b87ca116c422853c88af0f942108456b2b34ea4a9689f0a633617498c4a4f949e05446e34bdda7e6262caea4bd98e2a14ea2d1c08701060a0a2cbc5a317b2165c5ee595783ea25c4a4f830d07ea1014af3595587164eb40b159538de650e24c1c6f1130565462ff970eb29f1004c70594d99b21de466d594b83ca5322ca4c2fb0e261d7aca3d5e7061965163319396b2876414186594185762e32c9fc433327b174c9a24b57857a2d5ac86c5d3321964ee0468f96978708345e15939a42e074c40054dd846a4352594d4dd2e3a078c594581b8eaa14842db981ab26f1ce4ade5935a2e6094ca4558fba77e5c44c7d58e1821a0454bca43d987b2153ab2ec0cd2cb962f633198e0b1073c14c4158638e4a62f2a4ec0dd30c53e862748fa096672ccca4e58fd8a8a63f2c2dc3d330b512162fd8484a69303bc9a459338306152408d414d80fa0532962c28b258951eea3d86e28ee30da43b848f9805223e2a8dc7512a35333e1728ccea54b0a3c952565d81825972a7fc72b29fd1e4606b8790a01f112c80749c1892a27027d0c3dd1f41188626c8620842b08c410a4005831a0012444c6ef111164c614f832cad97020cb6540038532000a1b1c22f06c50176a84805c9f3f08d47cf5753ae0a5d4abcac9712f29543ea84950eabaf575cc85592f809a4cc2c20c727308164863aa872d3242579a8a8d15121de1c2c8ab592da55e64ae0268416aa871ce408a9542b2531d5421785210b724d12c93c731255e15142085925b23a265a623c3e9188d648e3bb8d7eaaf71ce4290952b021a55ea79ac07b1e6961f605f987cb24310cc35c590f805210ccc87591f8732601ac8ec3f3316d35ee2de8d7ab2370d4c1b08aa2ab430d4cad058018b72600293cc5ab18b135ee294862324f12f9e2cf85ab1af5168e2d1859117cd5c1e07c9160acd759acb835919a58e5a4ac8bc2df1841528e7f4813f1e3105667c5880102b209640674c338c6244c25aacb55186535dea518d76833f16ac6c74121833e0482c8ac755085e16e4c89c5212fc964461ad835314f132be671838f195d643e2959344b21b1cbc1759344b2170c3408795e6999b0c34bc08cccb2131c5433f51898c464622a4cd49904fd641e37a9362afeb5fd4669590587f60ba4c5b520f8e6e483ac0dd81b08665f92bd5c5f72f55640e3be8d02b1eb50b4c7a5901aba20462c78c3fb31e163fe3ae942ab1fb03f4b1057b78efe5edac7dc6670cd262dac7cc0cd087d639e392872d0e561cd4bea80f7026a03240d198e6b1ef15c49e058f5844a0a7c13f58f39be213e46ee58c5817203342895869b0d26312c78c663081a360ac77c0ef0a2563a63ae89f48c5714842db862aa2a7454c2dc85f931d2160ac76c7350cca577ac75d42d193e1b8ac74c1a72a75639e3348225205958a63ac9628a933526414058e5a30a199cb0358e38c1e3772c70c6672da551b61f9946cb1bf17dc3b758dd8f122b0ac6dc36106be2b02c6cc02b002e07fac6bc98f09d26332c6ad40b067111762dc852122a611748b658d385ca0d94b30967b06756346b30977d03fd633e17283650679633629185f931975eac07c85f2b193601419f4d6794a22e840468d66b18f1cdc29187309b071cdc8b995d49aef35dc6c158c595da165c57858c387520eac067535d802e4d72c60c19d1f1562de08a98b6b1470bb4c518386b17f09fc0238280b17b1cac35b8588b03754ac209981a9a5f16cc6974d7f8b3e35fac5dc4e12f4d62e60da80cea73f0bb41cf939f293561de66797a5025e61daa60c62329815486a90926eb16f043401658b58ef2379ac59c77f251962c60ce8342b15f0a343e858ad81ee0cfac55d4ef2c1162a6a968730b14f02347ae54e1a7f65382c50c52b2af5627e07c8118b1070b9c08793bb02b6627ac26c51d2abe49ba90cc199243206e28c4c5210bfe4622c15c5b7303546262db9188af3b188cc264d299a4e)) (q (ReplayFast.packedGroup 6 0x174cbd2873913060fe420595e7005a03dcc5e93090d955d46065922eae2700a420a56eb86d61b32b6ad6d509ea13ec57356d5961e13dc57046c991f60dac69683070d92174c08681151063483c36546c986ca49cc1de836b0d921c44bd2963b10625f0c84e81db2276402485b8319153a1e0455246c991f634b4290810d022a1b249d4962d0d1634b429086c9021a23ec08a93a92c5a1534a1c562d8a9e1db434946c9822a0434696830711f60dac90786c8ac0b06bc03b546f8366172a696c1030366040c69681130b9534b60818d2d2fa251bc346959d83064c3aa37cd2d06d6623a240d01309023b3a878c7392b7a2ffa805c66331cd34b60818a0783662ffa472c3652cf66322418d99f0445000e11880028cdb65dc552412583ba25f435c4103824a19b41b5810303e21b32081c103024a20c42a688bd86d61b343459438906304941b586c3af861b32336c125020619b447d836b21e21b32336c12506d61b34be1830b024b492c09245d1833a0ce22d6c5ad11c9049609281030ba21b34b8299432f851746081830d05d21cb4394872f237a5984be88ec90b8a152c2a497c32f2e4c3c36394bd316e17448db86ad0dd2667c12e45d18e5a1cbc1f086d129110c168db94110ff904968058103024a1a3c36686c7254219b42a39796824b040c805967328de52f409286cd0d861b2cba986eb03e222f4c5b83e1090e145cabc97130d9a1b2c45e86950dd65d4c33a86c30e721744696850f1a2220c41849441060a08fc503557983a64a74b294125a01651bc08196732dba485c33686c70cca1bac28b930f2d6e17fc8e2850f087a55e43b39987236a667c18295f30e12049456955798206402ca37866d0d8e1bac7cb466da42e19ac3a792a10d7619b42e298d9238a47bc90c83c32a0b03b499f546f82061bbc0fa86cd0d8e4c3c2a492a0a017040c80582e50d9a1b2cba993f0a0170b9439c91f90ea615242a0873123725e5c33298d09d931ce4a3796d507852dee5bd8ef680a33b248058050a1871a3cabc4f039e06430aa5ecf0528a94bd69088add07853d667c88a969d973d6409e8eac80a3014476552f1809e104a85ccf05113d3116cc58c449a5b42e469652b3a78a5c448b950f187f662da85dd055046642ec78890f108863c3a8a1cae121a71dec57550c78efe646a85cd50532fd406630284c49f2f15249874f039e06114485c4a07a08640647cb813f1fda3d745038ff49f2f3e5c88e8a07226540660a1813d201a40645038f64a087410c854813f1f95410e0a1813d1fa5405e77e84451df53c26ba187b101a63e52769c50f30a25bac92497649a535f0cb0793208207492c08146ab802e10ea081cd2902061ce436686cb0d861bacbe19439335e58ec35584a90dc13af64cd8bfe9a53040cbd296610e720dacbe8830d237a64bc3b085cb0e5e1cb499897c30022005c3638653036a06b4bcb8c271a2a34a48db83c32c2e1ba268ad489065e49ec1e148e5a23a23947914c4baf6e311ebd98b2096f7428c22590a695a308bc7814acbaed21b8a081c30b020520c679d8f4b1e8a20c475e48bda36e1ab43fe45cfab3a6302081c8bd0d1a1a1434781f903ea040c39c8acb0d96173c5bd99a702326404c9c80f90d623e2c1d18305256608fca5e4acb820622f434686850d1e07e40fa81f10e721aec98798eb188e6674cd38119320200a407c876108763e2c1d18305243e4acc6888acb0dba312c32485f7024a2a545678acd15b64c7c56841259a2208fc68a8ed31e4a3c2c78d8ed71e3a620409282b70f253b4e0a08351330a3b0c769870b188534560a1813f1fba0492625cd1f2c092b2e18284bf1f222b2c6898d150b2608fa623c8012ca60e84bb448bd8e721b34363866b0e9e012cc8046e5988e312a182c0ed2c590aa6154825c820f1b8c37280891a79040ec4692f50d9a1b2c36181f103ea1a3c34685cf331e0c141de8b7b2872040c12e80b9019a6074ba891b73345040e34781f903e25c1439c93212ca6633c8db87050d5e1aaca2091852022040c08392f12c16266c25784a3332a3c24693914321f6431c821901721a608d445e598fa5ea1b3434681f903ea07c436186cb311a1ce4cc786e323ba0f0acc7c6ab3201633e990965307ba510297ad88d0e720dac1e1819925ea47e43b387250e9e497c1db9199261a0a9c34686e2a5eb1ce4c67868d25e9633e1b585cb0ca65e5ccc7588d878203b4a07988d0d9a1b1c3a7999d319e1d9ac46c1f53119633e1df80ed0e72172c3b08653319e1dbcbcb88230dd64cfc363866b291246dc374588da67e594aa5ecd1115b1427684e94bd1de208d4835509da13a623482959af809a6402cd6cef12122112c8465823809a1052784cf4b1e2e3cec7678ebd1e123d14c118f50a567463c95956c5ad8a43e2cd4d9a91e0166ae02591b90e6247dc33381feb35342dc22890c0b3331a3cabb582384c657aab02cad3047f581411f8233046e3c5a11fcf01047e427285ed0bd1e013f567ea944f1fe60c648555055a0aa608accad963333234440149994aaef55dc20a52179046485c1e159a7aefa627ca4d59a58052005c08c55a18efe1ddc64595a11b75668e6888c8eb3431ac4bd350bda16e111c85e599f817203240dc599dace60b94cb5599b89c26112cccd1c532c610dc68858c985ca1d5c19d83a705ca) (q (ReplayFast.packedGroup 6 0x34b418a920102a6658404e804d333264ba04ec125062a054c696920132c2027485c918703f21bc43a88739278e1a1449d8730846f121c99041538d8e02760928d2d062a48040fc873913061bd404e830d2f4a07cc47d409d83f20c5469681251306054c37a87510d7650bc39782dd0e5a0b9cbc88ec9136e07cc026809d05060a1414e82cf1da612fc23d86dd2912106c2b8856924320494696942f0b1648043ae83b905f20d8c11b8c990b4240acbfa8a0108b21e1466444599496378c27d83e9227108de11b87792ee908de3238a1b046e2acc22c8ad30c2613ec65f4459a056378c22c84fb149e0fa41a890fe846f08dcaf74459aac2412c815874708b2516c6df4459a3e214740a8886b10ca1e3c52488470cee116250dd109128e3cc2323ca1b289e191c5118aab1559288e51186130f0a2c1a511ca232c662c12323caf10c262bba1b1ca9106c6191c500cd251a7e32ac69b9837147d191e3238ca5194628046504647873255845188c3b306e30f21b1c64706c6412c559823720e9191e64c8b6b196e334c660864719912dae5258de307d2408c3c297f49497292c6c496331b8916866128a3718e258cc62e436386c62acc1cc8ad309f632fc2d08cb295a7330ca2d8cb095672acc60a8c1b0b423062559d56109f628cc637963318b12a465698a1b15662a448254ab395f22a665598b092c6628b2548c36307322abc27d8aac94372a6c50d8a9d153260dc5484363abde0d8c7818775218926de69687510e5a480439c990093071aec9008ccd12770b9cccb998291f724ecbcc4315862a598456c8d2d062a5df4b3081f9024a1d641728739130618bccb588fb3201260e39c8521021a46e4cd5971103fd18be1728ccc862b1b2c0fc83151306021c0418f0528aa5ad431748318e725d9218ac1f9062a20c4ccd8d1b13064f2c4db925b00962dac25f4d1b8022020c0448f0528aa12fc4b892d296d70f3c969843903ea4ac24dbc1251a5a0c3439787292d89260e418831503f2049469687391306012c18489b703da5e624dbc3090eaa26dc6664983824a0c3403089830d9926de1848739230e66ac39880f711f7174cc5e483191f620c436548fb9e0a51544b886cc906334b418a812511f60c3402597a5106123ee6968755321920c63aa93fb0ba65f92317cf050c5e5152372c30926bd0c560fc86cb1a5a3ea418a462f8dea50d218ad8fb0d9907e60928d2d0e7207e4b30977d05ca1d6418a9201320265ac19f86a925e90c5669681f90eb20b94bbe81250e720c549af862f0dca57f42e9990132d646aa372cd2d024a07e4bbe83150c5e1d6435bc2e50e726404cb586b68c5f0b944f8810d271a1b3218ac6cb1a5a07e4bbe8125062a0b945b543158232008447d41f9824a34b439c88310ea2480418a862f0dca1b1c0fc868532011b96696942f0e72607435682e724320f0ca0796e1332d18be6968125285e15a42b89201237a4cc400b8927238a10e435d86b5330634b4092920126620114c97942f0b16143c1dc82f9077e0edccc496d120960d442f1862f04625732317d0ad213e3dec85090ab0eea346a2f1cfef220a0c6485343b78eba143c31783b700da3fac78c8ef70632178a1dbc23700da0d4475583b71e523bec1b18ee8846f474411e823720a118be3ae850f03b65b5489c95c1210a0d8c85a45e39e363ac479083b789321b9218ac8311a5a04943a892010e7218bc2f183c3333e06640dc83b70096640408c868526f25e04b2686c680a30fb482a8051136e0c547ac5505954650f63c28a9c8bc734b43a89201285e1ce42f182cf04ee07cc987860b0a5250f48c68588a87b14a49c0934d0ada65ac2fa848d2bcd178e696875124021ce4a1e95050d8e07e48c386850d1a1a3c398930f05d6579c30595230bc648542c45505a42e1d4490086bb199a1cb4a8286b88c5f04944188d2d240264bc31797c30d8d18be186872d0e5e4804bd291bd0ea21ce468a998324024cc40228011061a1cbc3a89505238a58f4bcb86ef0c160a0c31786dd2cd55b162e99331002e51feafe84392ea2160a8e8ceef045e3bfa85dd50532413ea61848b6bb28a1b324dbd0bb07d920c63658d2d0eaa20c439c963b0d9a198cc80804b2f8520c64db883106120ba40868d2d316e1b2c394852108664d142a586c290630494186883115b307d43664831821a045469694bd106123ee17287390ba661da1fcc75513161ae2030c04d00c1049609283f913fa5baa092c3c1024906862718510824b0494b7583f911f60dac69681132a32475c39c810f060e4ea4a3f412587f25bac08988fb06d60d9469687390212043c185830727525e54365975303661b2c0b583b90ba61c4428781a9035e48540c081250d6a427456c81a1213a66a4b6a96c51f52474484841258d961d546888587024a074c5b543f987820fe2c60c54b2c75623e14f8154b11b08c4860581d8d4e2d3a8e4c75523925f92abbc04f2aed5ece33286eb12415e6633594e0aecb07c4ba9c66329c10fe618583f8a8ff538436548bda79651fc3fe46c9a8f254ba205c66b272d0fe61fc899b2dd60fe42058d2d0b6e58ecbe1440b87f234b41b296eb0d920dac36586630eaa1ce4183963b0d261db439881b524e6102c32c857533451b2669685ff117a60aa205d19b2f3214421fcc8fb06d634b436496eb31f6) (ReplayFast.packedGroup 6 0x42ee39c93108c6702dc31941c7a4b2071a77ec78714c1343605a8efd045a3c425b0d8751a1a61d45b0505585ce6552815cfdb2805408e37586c49fd73facbff4ffb8e960834b20943e9fd74f6ca1f4b61857a2d82123c24708f64c82781cf031af9276e4ed991d27993f6e35e80509f6324046344fa9844e3e8cb644f7d90ca207418f4f79861a07b4c5b4f59ae0a6414be14ca1af86100436548e3b0725f0a0eec10d022a3284b5b88e31a7a0772781c3eb1ab11636c348b111602163457b4ed3811a3de2764c08d041a3df2763c5092f353aae08a920e9b8f0434c944da98f0e37aa434c869120131e663c8da8818f031c3494d9f9b3e14ea659c2af196536568bb84788d9320c406686c887f30fe46b64cf999f21e1c3c48dd487c30f840164cf999f21e146814d1585ce345444441dd8dae07726c4c51d185534b618399269a5300b49fd80f70b05346e1738d15a77605ecbbf488991120114bbf489f8146523c05d889e99d332dcac381a115e1330e019975a818f4abc0634cb7afee032cc0a45d18ba20e1a1f0cf6107c132cea0c95c70bdd238e47198b69963276c61e4ca58cba1a82651c4f12a5d328629185f90226632a64cc741278532563769362871f0e3cb929738992313c432c4c3d9a7a631a61dc66503ba34a2616c39107263082615c3eb275e533a60cd381279e068c1c341bf809a01140df4c1799963204c038db097cf0e149d683b496cf2f9c5b34b6b8a962daa60ad3cb260e1b82115c0cd0455304e278863a96df36f40958c8c96d76694c114af1b0ba06da56cc1151461191e339864692e32bc456c897095e344dc794844d22752b7632b814095b3114c2228f2a95a72b4c1cc839319212b4e60983911851191e69e8647010e041a218c4312a5d2ace7fd85d91f6114be0af85fd0a5e12342f94aab819a518a548c52b29a923fe9ed867a8db71cbccbc44878ce223fc243438f999233fc1c78c7a8d9f02e405d87088c8f34f436d86cf017e191a527d71f185a0e6460b8c9487c312341f04a4b8ef2640a524cce9147f30ac1c883931829050e376934305521b820a0c1430282528a0dfc5090dda06fa518d1733249288e3c3877d1a95286e644812b1b71280661c89b78ef230d20a1cfff1e5e04f488341418282050c76349ad8e5a1cbcc82962c93074e04909838692e33cbc223913c92771a049ef83eb1ad1238e24698cc913f10fc23c4847b18a11e2418c25d1595208e27787c189ce1ba2361cdbd135a366235bcd9530923222344cf651fca098c7ed467791c657b2323c671020e46ec3844487890e4d0a317d17332011686aff85ee88b3362c8f88dc687f30fac6ca43b78ef631da092c3a31f1502762c184650b110146925805080c34d7c2c2405180a2598404e81f500c25c2c363406180a20b946968061024a1ce4b30809d03ea0c54ab886c6813b018402896610e72027434693e4813b0144bbe966128760144bbe82e51a5a1d6403081250e720424b3099ab25be1cac19f95e523f21b32028c061036601840928d2d013a014408981f502121bcca4f8971230e0c34c8583cf0e525674c9e4051813a01840928d2d0e721b34089942f2862143c20783f9010e020c04480b3017a02fc0608f05113e4d34a1b8459076e09f4028830930390ede0928d2d0d9a018404e87392862143c089840f07f24d3422c80b3017a030405f9437010650bc1dc82f9077e0edc13b93e488b302240418f9113010ede207858b076d0fe60308d2d0d9a044c04e87392862103c0928751062a00ac01480170a561b1c4c584331a2a548c27581a9035e055cb1e83c2862b642c0fcc1ed2971027604e94bd00c20494aeb8667002e00a469691870e7207e417398a10e621d4436541f9a97a0184092809d2bae005c18a81f900560f0c8ee8d2d0e72461c3a886670e6200a41848d2886c713ec62741f9813a52f403081252bae00acb0b8d2d0cce005c01481f8862b52f40308125013a575c696918702261b2c0148755327d07e63758d292ca6586418488312ed102760308125013a043c084830d297a34b439c86cd0ea250bc0d481af03f247dc36392170aca309c1fc41f98a5619c4398409d85ce0274a5e8061024a34b436383c3035e5b5c92f8157021e648204ed4bd013a208c03081251a5a1ce418a8109021e07fc0e886cd285e2d3c36381f907f10c56184809c83f306bc99f415387ce0fa45b7409d824a018418687290e5e043ca5e8d2d0e72623c85d86c680c302740928d2d00c25984bbe81530eb20b9439c8d4d03ea07e4667996b0a5a4b2435b97d483f3550cc154153813a04940a983c31a5a01843ac82e52efa598439c81f9067e072c18a96030cc64e5cc80431580c259846968759024a0b9404e81f92cf60cfa0fccd2d2cc21d64172977d0e7265ac290982b13e246e434481fe82a734b4030875905ca598404e8125077e06b40a987c1305635340fa954282a71d64172977d2cc21ce4667990132d6008419f8add0cc6618c31786292c79018604e81251a5a50cc0308ad900c2012c18494bd013a04946968153106250cc365406180c204940fc88e932c21534c7041f9813a04946968153a8661b32030c125061a1ca4397809d1a5a50cca5e927325920184361409d824a34b439c83150ea2480404e977d05ca5e94c80996b2c4a657419f409d824a)))) (q (q (ReplayFast.packedGroup 6 0x17424dac40d07f665624b6c5230bf226d4c63411faba2047a324d38b06711626a70802d0e5e10cc2c442eb8a4258dca789629022d06960d2898e83bb086c56540a7af62290c0538a410dd61cd433297c32e0a077435e840507ea54b4c6f82eb16c219dcc9142eb8e6a1bac3b786eb03ba029c52097c30e6a56f4230858b07c6648c3248a050a321ddc17594510eba481c4b6942a83bb0774520ca4114871bac39a93d694832904063960c9483031c51cc75d20ce1d04a1546c9aa321b2251ac46908da1962053c0a72f61127e5098bfe814f127c0534a138dd61cd4ade491d97ea1e145f940a7814e031cc888361014d166e566859b15d922de1068d928e834cb49c2875e814f029c063877f0e822edcad792790ebe22c4409886714251d0605398ff018e1dfcb7d874113a2206c45b891c9457557c4e8495b81d20a12053d7b1018e17fc05385c32e1e1d741b8875bace65682053c5ff11d2029c06381c986c26442053c77f018e1cd43ae8a2b014e5c6c0e486632b5e5edc1b8875b103622dc3af895b2a561d54b51475b8eb628d40f08302946b28bc5e98bcb011a3ac2515ca2b2d9a031c3bf81c90eba0dc49258a3513f2286c35986b53226256a51acad715ce28a453985b3327528ae063877f039256bc2ff94030e6a1d742c585b70ebe0dc4458924b10261d6c3b783c30d1659bc0da865725e628ac51a89f929b2078435a8c4318ce53e483c4a35aaaa2a8a515ca8b176e2fb40958f8c943741dc791823b21bd284e4e882fd26da31624e5cd3f09ee35824dad7230b41258e2728c9092b716cc2cf8d2a8fff293c608842116a91d6e59a91d516911b0e35691910ff9031e3bb80c70d86638435b80c70d866384a118663280659841ff875d0e7a1bcca4f83450e6a1d7c458886723e24b5cc6f8bfe8d87031ca018051329e1b0c3bb86b68d870f8c063940300a2655c1a296610d7a1cf43af88b110ce653c3bb853d07fd1ade2d583fe8c4f0144a01449f8366500a1afc0512809031e06394030eba281a104d42d2a3907763bb85b30b5634920e4c75d0d9505361af83611591031e063875d2cc25012063c0c7029a08243ae81c903ba5f0a1ffc77f1b2d077617389832f4a014439a840507fe26d433286eb313e0774984846d08c20e1c2c3876f2e324c943fe4209a37a1d741b941c9829a46f417380c70eba559c086811500a24ea420086bd0d261db4b87875b318e0ef4af98f8a829b031c3ae80a913962ffa063d4bd280502a63bb83530152031c3bf8777029a35bc0e48777093e317410485ab0e1e4f0a24fc74104d50bae2d58a4284d71ddca1585ab1afd07263bb8b331906359c5288d8f0e82067c3af88b10faa219c0b991f102964f4c6e4414d8152031ca0280511b8e1b12063d4050efe1ddc645877f0eee35bc05480c72f6e3f6c02897a5044e5b343bf877728562ffc6f88ba914b216f42d58ec882076454c0d40c780a216e44d691aa815302a439782dd05d20bac063814d0206258c09b826b068a64bcb6681c9093e0d446348a3516963144a688c5a893f28ac5748af714ea19b41f5808d1ebd09ae3bd86c30d6e04dc3bc958d12b609ac3ff849f16962a94628862703c60faca9e47ff8b9a16c463c8b112ad2529224fc7ff148e35645c78b011e06078c046953d0a76367c38a849f2f551ffe3ff886512011ffe40e8a1b063909ae5208d5117022bdccba8d7d03c6023440f8fbd1eaa1ffcb5887e304d63ed411a8ebe92b736346d88c172ff6240235bc7790ee61ada361cc23199632d465d8b53195a2ac40f183eb026e28e4095895b1f7d189e7d88c5a841717dc2f741c999020d4458c4103818e02a40818c36829b031c05482eb029a04dcb668626829b031c52d8d71175602345928cd501520b747ac8dbd1b32146c646874d1426296c5b783510d8624042c9886510de2074438878f0f8a1f6c105831f0abe0f340a3817303921364032806902993d667ac80a8987b587c83740c7818e258c61e4d7f8efe365c9e1986a987b431c61e435386c20d4c553496381525014028872f05d264945ff40c781520bac17480c72805040e17582e9018f01444da97c28153031c0818d7f002602a407b8fab12c647426bfc103061a35fc7d5c73903bb5f0c89c963b0d7a1d6a081c10d018f031c0ee8fab2d9a04dc08c804d020647463138779188e37a45d38a1b07f2078c7df4d7d9afa647c62d41038d7a040c61b4fab83ba031ca028051061a1af46bfc345187b1ddc39d8d7f28561dfcc3593c3251930de1d7837305a630da313ca5b1ae22eac5b78c3d242d07760638fab280a2ffcb2d98d7131e014408a8a310c4e077410e98b899271dfc6694c37958e30dc64990d49f5704dcb66816723a2483c9098a390ef2311c6e68de914ae2e9c50d815103c63eaa51ccc231472332c65d8b53195a2ac409581e3242f02347aa521399aa296c6e88b6f187a05447d5520f826e059c8e897b7240e1ddc3bf8deb2fea36ec64581e302563eaa758c06d1d6147460638fdb2bd130f66f695911755031e362875b018e30f439c9138987b045461e40c78d8a1d6c39c80c7235757a402884012f85461e2cf8dba96c30954a3d4ac796c22b1a063c6eb0cca031a282c505098d23ee37788fa93571a9c4d551398cca66bcbe14083810e020c05980bf29c94316b8291852f85) (q (ReplayFast.packedGroup 6 0xcbe1d281af0cd6309c06787c10d7108e64b680a50cd606a411c8179a56205e211cc6b50d5e1d4c399834523f21afc2e583c30a820cba0ecc67514da2fec3bd94d2814b25b433a834503521b1ca2980a5256205e41df8f0282f306bc95a40a5868a25b4c2991f90cea1b1c2e3846508da11dca2981a90ee207f42c587530e660f0c1d280a51d620764a059647159653bc3b6848b1d5a08e40bc85a116ed3ab6cc998931dbd2dde31891431bc654fc1f58afb29ee422211cc48b02d619d40fe811d005e08e4cc98ead1d523b7c7708ee301aa4b3a11ccecb0471122e33a8a6d045e434c24581e70ef62a3a245ca6914e24764533423996ee299a117c239045e08f477a40a5868a25b40d481af07860e94067985323f219d436385c708da11dca2997af0ea61ccc1128333002a47fc052954709163e448a18d8f86ae2fea4b6d997068a25b4900811a96e7159c991496d8e6647e47af866b068a1afc7b6875312da0bbc6c7496da3f20d147af86bf0b961ccc33587710cea07f43a983c3074a0e9c8ee909312da18c47d091c52dba4d2c48492a31f7e1ab4a788b6b091e2dcc7d5867514da1e145fd877b06ae2c8a7dfc66b29e247ba7dec7851f631de45894fab9de604f47e24fa18cd61abc35a93f70dd20cbc8e2960a9edb009c00980292bbe360c2e54f5fa3f219d45ebc6c70b8e046a5e9ccd50ef233425bccbd30ef22f5a5bbcb77129619745d1877917492dde5bb877916f13d666c88eb38ef2364a5c2c2f12c4d059624485fb276e17c4393872b0e5e06740b2833c8ee30bb41cf877129352dce1a28d271d663e447568b79170a2dca781d5cb2a193b262e291f89d631d4c39981a58e561cbcc554167833a06940b34bef85da4e82338c6712da52f865fe8bef17c136668419085089666420b3c5f90a4616820a6c67502ce0534008802303fe0d149aa960c829b05340b386752c1a0b946cc83451d6206cc6664eb18cea059c0a68d992c1a5984bbe81ff03a2274cb3d834500a20b942ff85c313e2502c19c83a5074e45dcc5c897b12c613a43744adb86c22a122d3cadb15f24aa4581459b8b3616442d38ace965319d45944157820e1b9c27581569bd72b5c1f48af4999f07245914167ac1a0d149aa97b1029a01440f681f30eba19d436281b302ce1d5c1a28cce9b8f1d5c667c2e50e72333ccb580fd29860cf435786b50d520cba4f0c6ef13c24e1a6cfd87d0d5240b26ccc7772c21363e10f96089b1b0e7c9274d7fa8da59926bed83f2405359e08194029ac3056c1c5404989121bb40244ca399461b826acc4650d7135469c085829a5f34ac8fb41038eba2ffc0d981029a5700ac9fe4ccb88d211cc2a74cbb83fa02a2081c77706a6040a65acd4d1999326612b8be682075ec464c899b0205326664c8cb491b31bd430088d90ede1c8c38f873a996b1d74656d42b0b5628e264ccc950205324e8be89968eb71224bb594e70e561d6a39dc257274261649f79332820719d4081459f84ae59343838be683931dec587419f8fb205ca081d7b130d6500c3bb8353033e014462d873b0096040c0f68167a08a28c2081c73b033e014462d85c300961ddc3bf875d294e5e044e98a59240e02340e490552fea059c7b686c50b3e040c6dd41c9a31259cc18595a0833f61ac0e4875d20fa2ffc62d819f0e2607f2648c2e1322d067e62d81df0eba067a60bc2f3182d05363bb814c8a770fac29d4c818cd6575262dc75d18b6501263cc59115f1316e62d96612c1a02a2634c0df272611e262dd0c7015131463bb877f230d30deb1b96970a9d308e32e8ffa95231ccc5484c178ce65f725c0c40725652d86b8297b296030d1cca546b7846a1ada528c72b1f4109962928264932714848a946a58eae1a924bfc18d2aad1176c00845c8493011412447f5a00a4e1a3add3e312fd1ade26698548b9b03643fa45378dde5c2cb60963c84d71734740419fa8560fac4c940a9af62067c3bb853701521c4c1358c9330d65edc3ae81e52f5a0faca15426b8efe02a49148713033e1d74135419f814e1d745998777014e02a437785372ff2067a29bd7b120fa1ce4054853720fa1adcb30873b8eba1dfc135d5af04d51c4e39b85378dde4f5a054c75d17fe02a4b3086b70eee14dc38994d3240e5eec458877f298a1a0433d83e30e1e60ac8c3875e8e2702a4b30907c8a6f61ac39d94d30eba14dc3ad889710360bec389826a8a6f2e0c1f585370d011d6e340875b07d62be23add45907d663fa39dca8f17c62ce45eb83eb28b214de44a886d0b560fac29b93c2833f363c0cf87408d6f029cc5940a981525ec21ffc1e5166902a6bdb875d07fe02a41ff877716021d7435b8371014e481c39d85c3322a1d6a39dd81b0e7629443af88b12f762f5c44797bb2afa2f3a35bc777014e1d741b881b317010ffe053877716c2308c35b88b1111e51641ff83eb28a11ade35b8c1698472d345bc8b830b56326260bc75f0efe56ba054c051022652f405482e7237a2b6412d947297e710bc2de97f0971f0fac3404b81980a2e846b381e12d9a3dc25b0c77f1bd52d4e0f297b89697169ca154b01814e1d743624aed825e5f52558c2ed31620e1a53ac0d730e526d6b8297c331da26d2528c59f1a5d291e0669204948702d46868eea9483087c1a14a058e566042324d3e1293650b432445d18eb2) (ReplayFast.packedGroup 6 0x4bd4c6a8485074a477429f4aed884202347d24adb814a0d149aa4ad18b42501254cc1f526a916864fa80a5068a1d4c17285a103e24d52542cb1b0eee2c624fac0a513ea01241a28a85150f636c58c835d1a092a161728753091604345df935493eb02944fa805100361b124fac345014a59844fa81ed00922ae459949f580a20b940248345199a285459948c18cd223844cb40a5918202940248a870d8227d2052c0a51b1d230654c8d8f118227d4052c1b3014a363c389811a9183012435d8a850ef2230254cc6cb014a363cb4183451e06363a14bc29716412a1658b8357180128562e391f8928f50b4b0183848ccf1cd43958667128d278697a98f4928f1d64a968aed005923ee097862f24760892334c6f30cd207bc34948e18e5628548b948c196360d5c602462f8eb22e12052d60d153202943178c470ef20a5a3c0c401132d029605281b3014a3b2408d46c98b6e5442261c75323610d6e4708d6c86ab0124c3740a586aa0d6c05243558f0202961aa80a506aa1e142618b208c5f2c941ab8c0e86b70d6c56d453f8cca2b2a052c0a51621130e1aa8296881b139c4904355950a103435d8354881b10349cc829503fa1a347cb91f8881b130c3b8840d06aa1b0439986eb30a65f0c33294af0d9110368fc85c7081a1b1a261c11b0986103620697c289872f5c8fc415382a6251c568440da3f21a0c3a98733081a14fc1fd98a886ab012482c414dac1e130a024c355029a012450c877914150d56460835505ca1ce433a8345165618bc4f09355021e2ddc0f688fa96ef043c08493550eae0b9439c98d913a607fc96f94c3067606cc098875723ee15e41ac82af02ee4d024f0c62f165623041aa82e5009219d41a28b7726aa07cc0f693fb13c265ac5f986cc93c34d540f681f313c12dde3178b2b11820d541728675068a3334172957a93c328c4366462f96561d5c460835505ca1ce433a83450cd662ac110821f0c5e2ddca5c89e10e0a4e92317c04906aa0b945958757068a1ce433598ab043e501439c82e50e625df43174b79adca62e2595c049158b19d43624a2f821a3aaa460c04917fd19268f28174890b0e7c3248757273d116e95c83c286ab0124833835700920534623429786ae302a052c35717f9012602480bf017a00840118753068a02941728f0515720a5ca19813507660cf214bc0231572541a052c049004200446c783450ea623043b340498ea61ccc33a8345014a50cc3b385c90b8a0a5c1aa804905ca122c22d8ac500a20d742428cdb1dc11216adb8cdb03c64aa4675445b814a0d143a987670b8a01242e4845a80932a6405282970bee5e5c1a280a50ea61d9c2e4877106aa0a5c2e2943303662f7c1a2835700920ffc5e592a917d901262c586750092566ccaf8b78809312140244355868a1d4c05287670b9228bc1aa4ac59b8e043c9aa97a303da4042517c0510c9736640b2cb230efa2b12024c1650c9601221aac355014a0a5c2fb979686ab0d5405245df9d962bd22d3c1e503c62caa245c2e50bbe16840f69354852f0d143a980a50ece172433a86c71bd63d7c14b445b80a2339a14bc0a50b4e0d143a987670b1650cc5f1845b052e1dc40d9848b0a72219443b835717ea2fb46068bbd2c7228ba22dc0a50b4e116c5f1448b8a3a146c1ab8be488b737ac1a287530ece17242c5877908b60d5c5e7445b8ef20d14a19848b03ca08f422d97970c022de25f1c0a5068a1d4c3b385c517bf2f8c5ef4deb868a1d4c3b386750b8a50cc7b682e51bd5336e3bc87872b6e33b466d81e325513db67b681b315313db61a28f038ea61d9c2e2811a97bf0d5c5ef4be38ef20d5c5f14b2f83ca2cba2d3c0a5068a1d4c3b385c90cea1b1c2d38f031ebf5a0c6e3c7530ece17146e34f038ea61d9c17286750b8a50cc6f5cb77199936663bc87871591169e05283552d06169c54cc2970ef23ab22d3c0a5068a1d4c3b385c50b161dc42d38af5160e28a4b198aae8b4f3b2c3bc8a9886ab0d143a987670b8a1724a1985a7052e0d543bc878719b62ca46cc45a78ea61d9c2e485c50b1650cc3b885a707fe2a2c57a8aaf1bd6510a2d3c779309e169a765c77915f10d561aa8a7e814b0d140528d8f26aa07b47654ee186ba3362765d03f15730b943a9805128a61afc2d0435586aa2ae2758cfb1161d3ab6756835706ba2f22756d5d91591363e6c78ccf9f7a333a6ccd2a915752cd616082bb16690ffe6cc83ff14e536660f181e71515177e1728b770bbd2efeb04921128520cf4064813496ef0b949aa810f02124b7cb044b738e5e0bbc17896371afe045a542d83312db25b41ae8357177d25b65428355157d1f063be8abe8bbf5e942d0c5a12c0662b4b0445a1867a0cecbb99804814b029481f448b87d24aa4340956d1b410e9e3c2877b164502963a98675068a0294172966100a25e04b3d94532c1108e63bd8779161d08be5148779145907663098b0282f30e9c098833882a7251c77940cf845e3ab2052d1f90ea60d144b680a50cd608e40a980cf26ae06bc19c933f2529033e33581a9078606bc1d28c272aea033a0a9c96d035205e405286b50ee21abc3a9962f0bbe0d1411c92010e6647e433586bf12da614cbd78675035207f41e1890916e60764ad58675081e3b2c5b681531b3108e639980a5068a25b40d487710ea608e47588f032d32))) (q (ReplayFast.packedGroup 6 0xdb43bd8d3b0b7e637caaa820d0e8e204440e8b93063e0c6c6538123071a1994a7398590e262364b9a4ce999ae33a4cb78d3b03660db2674ccd702360d1466b8bcb1886336cad989d110321f6435d98351a320fec51d808d02e90fee29085bb0ea2554c1fd947f2fc9339616f820d24ca536266dcc4302561aec6a28d4b0e8e335c5e582df068a336c18f820d15ad336e6218cd71796207c409955499af0144acc4cb79a9601246478a230ef6336469d805106d23b24a198bcb1a4252b4ad94c4783ea031a608c3670211303e15e820d2db253625c9c3992d792ac6176820915612b0638b922295332a645604b5bb35a422c22a84491dd52906397872714812b066818ac1057a2d6a31acb9305762c1a0fbd69d0c6a19620f7c1f703de00b2605c36d0ea60dd2601d68506260c647bd4bfd826a586c0994be7940643ca5f1c73123720414b2f4bc18ef62c0a4dec28b045a26f2562c49908862b125dec75931292b163d28835107a0f1c98083f10d2a2b12108c1c3045a4b14145821096532ca4b8e8bc103c22d6a554caa90b8201dc03980b7002604ca4fcc22d1e19033e06789f896ef3c7c79285d91dad2a4e39a8a9296af61141424b2b885e1d54bf244cb8996562c48b4acdad4e5a2c989931a95770354c2341dda85a0774c7544cb8996124c4564ab988865ef2554c1370272004cb9b44a5940643ea251c4a309492a1e39c992c940743d47f385531fc102d650180b5150e08b468685571d812a1e77585571d7d02d605a823b046a4262542d27f2a99280e54385571f723f24761498b9ff240024b8c7791605150e23c865909da5502141c251050512de6a087791a850f8613b82d2876313849a5437386e629a455d82bf15fd0dce5428b5719d50876554810f95921e1c591410980a20dcc3b2805106e62ae42a18113249659cc18583070e9e1ce41a286bb264e0424087821d253a1ad43548d1107625f1c28743b18e721d3c398924b02264c9c68881d300a2574c1f09431096e074c5288970843b043c089874f0e721aec993924b043a347c84e97c70a1e5b540ed95c0843b1ce430192f90e721d3c9258113264e180c1d898bb04390ec61d88d10821f1aec089924b00a2043c0e9929d0d6a1aa44c58d1f14a2280ca264a5183a62f9c1558800940730441d790e720fe08ec797498b8e721d3c3988113264e492cae983e128622db44c584b7312d262e30186590302294425f43e180a20f8450186e887c3180c32c81770bce55343fa410f8226492c028810f1a3e4274a26410f8e72180c97c81130e9e1ce4993810f159908763a7866b0d721c14975410f80a2492c84e81132b6904262a1811300a20dcc55c874f060e1ce435d932724960b4c5fa94312f4e042499d8d108213150c55c805106162efcbd183730e720b4ca1881130e9e0c1c35d9327021e04249259673159a0f8493d821d23290f8639c874f00a22fd4bd38bbf05a6522496880b72b4e346cc1d968307c2304431b8b768a8701445de805106e61d942a140f185a64d4c0788b2a8a8701441b98ab9060e2f8c39c874f021a04544c58731318e01440dd854300a232546744be380a20dcc55c830700a22f8c0dd4bf5819a4aaa5f1c6bb0e9e1ce45ef8be317e7180497c4be38e724c9ccd2924b00a22f8c6748cb70c4a10dc9a48d1097c7669439c85f7235e19ac3984bdf80a22f5e511994c977f02fc05982d8977b02cc05e81b6970b610c21e4b779a4e4204798823121612b3e5f382a110012b365668a95159e076c095859320112ae655c86c696674a5cbf34b2b819a4fd2588c1d321a209f2579c0132e252b6e54e812b15f9256e918895b00ed2b5639c8d2c95a351f49a54ab995a2044c55c805106e6013418387390ec627f49ad4ad19572013402883730e722b443b1868332012b4639c854d2fa61dba55cc30b2f8525c61d78971312e2cea549c6f122f12a1e6869064950b0b04ca049f7952604ac55d49f5887a10ec05d8c029187230ccb3493789ba136c88f48f789ca1c221b0c6eb0a7d0d5623984be834b1c9c0d2432f8a82616c23c417989e248e2052d6a5309501260529705014a0124197817912e90cbe1ae88f682f301240528023068a05e447b8ab906c227da0bcc049014a24dc1ab88f6814b27d41aa80a5068a05e4331960726a905e61aa80a505ca1ce44fa9571068a2b6c025832f009202940bc89f506aa0b945178a8515b6012c54383450e725e0416992df1316530caf286bf24962b4456a85a9047d2b565608787162d05e60bc80a513ea0d5417283452efa598439c9571065f07b4a70802d0d5218ba0bcc0a513ea0d541728a2f068a5df4b3087592cf6634c4e98ccd02f20cba4fac345014a27d41aa8adb0ccf012c0f886672c0d27d64fa835500920d14a2b8a8695a3335c1ae8ad493eb0d54052834500a2514c36245b18d1e4d521aac5b106aa27d435d940495332a6415d91f4953329bc15f8b1693eb01242d889f4950b2bcc1ae8ce493eb292c58d835d1a0d16c61aa80a500a21af4052835500a21afc02485b106c22a122d8c0a500920d5402886bf30dd0d562d08354890b06cc2d84355814a12141a2935506aa1a341a2935505ca04245df875321e10d561a2935505ca04245df875306a916861b097b6890b2b442d08345014a27d456d868d153207c439c8bff31be) (q (ReplayFast.packedGroup 6 0xa3c38592a5116618643808860849702dc05c80bb01de429c9518f7b01ce3bdc018805301da425c31f90a9099e34cc06888330f4a1eac41e879b10c65abc66184ff056e22ec30b93290852428434a868f08da1b1a099c0ef214e03b484b80b7017202ec9518f7b01ce3bdc2678d330796125409994db0f4a1e8441e882f2caa183c23e413381de429c24a8d3301a211fc426882f0f362164b5782bd09fd038e07790a72156133c69980e3214603847bd80e701da3bdc84b80310126429424a838114ea0ad47c2409381ce3bdc0769097012603bc85384cf1a66034400584fd10b61e8c41982631a81002e076909701ce01ec02c80ef214e133c69980d1017602dc0598e490922126436e86d9214242541e894790512002c3fc92570ff61e6c9479475198606347e5804f205203fc5fe400b84c60a2402c824b27da070400590492cbe04cc55d818d032240a407f8fca826720f421185510ab2502c7e54093a15a371c03d805901de429c2678d3301a202ec05b8e4905660a3ca4e885d10b621643cd87a30f5a1f4495680e71986064484f90291dee0e047e58031214a03fc0498491093204cc0ce90a1066a5afc8dc965e99873bdc0678cc32091038e8558d4501c642946e3828f0512350485640e381de429c26780e310b6212c6e3828f215a03bc8538d872f0a4282071cd3301de429c06884fd092a124c7bd90a101c6425c1478d8c9a8b3664416c0ef214e42ac2678d3301a202ec03d8d451f9601540c887ad0f6e216441684fd0922126424a90a1214a46442ea861f0aa215546a4d3952151351607790a72156133c69980d1017602e405980e725c23bdc84b805300620e0485283d71a8a4ab48148d4900de3e143cf849910c64284a4e8d8d9b0e42b26a4c0b3019e03fc7249381033a1d642bc91f69a8b34cc07790a701a2216427e949d093242b46c390a087033bdc0188053212e01ec07790a7099e34cc06880b9092a29d427e8f8504be098c42c80cf212a4ab43e8940d20520e0484f4d3381de429c69990a908aa352a699cd4501de02ec6a486ad01ce34ca6a4cd45017635246c690a1269e4e5434a85711f96363c6e3c0ed212d363e6c78d9981c23dea6c7c0ef214e42b4385828f21561344068807b28ea1bfe44286fe9b1b03bc85384511a97039c77b4d4981de429c6a28441017624342b490a1086e114400b80731ded351622080ef214e2dec85184432c2a42826a1cd872145350636e90949a77118c45c409381260244131816b283a4252699cef7214e2dec228934f21410d2e0248103069534b615e81e306a20834826943e9a431afc0284d198eca43ca334c7651a3e42721bec6690d8254621a0d185018d08dea968340803f007c11b4247a4de204443b9261273a091c1be4d0dac32526266dc6492aa933660a8926899af0dc4719467f8cfe2f664368bd8996f0d94a1698d4994f225c16f83472791310e6f787791be5122e1b3875300a22fcc35f8a1509152fce028836b28a52f2e0248a8f06922a9a5dad13532f63fd25d7c6cf00ed2e7e88491010aa6441a5b4c57f0b0e14b490a4acf85ce2b3a5a3d0c121f208d47a54b198d1e103a55ac0b52139262e4c5988a8ab716742ad4a958792125c944956b012127d62a59620890311044fa95a308765ab40148137090129f600a934691b31754318475b91b21dc43ad8a3b8e6a1b123a3c74717691d6e3ad876f11b21dc481145d1873e0bb42e88d8c944704448b948d991b257cca4d47478e8e2d1cad28b3691b31d5c46c82ed21964f8412d8f612efa5bd433598c7023523663ab82ed0cd6631cb7a9229073e4fc4c69811a8eb71d6c2fb88d88eb71d6c3b6876b2b7a23663b88bfe8eb75e4ca4d474796322d1c5cf459f8b3e01440248747175e29f23a3c04906ae0d2454a459f9446167a39dc1a727f1167e02497a915690c766a5831d1a9108de332917f0e6a1d6c12b93a32ed608dca8795032e024eec39d93ad0b3e45d4640431d9a96501c6538a2319b201445e58b6918860b7c51d874511b25554408881d12ba56cc363831d081654ac8e6431d944633640288bcb0e8a35045b48c431476236416f9555102220744ae95b3196e1d446a58747063a048cbce8d330e66348428e8a2b17e6353a65bca2319b201445e58b6918860b7c2e285bf1a4256cc46c94b6994f06ccacc4b69996e1dc46534a3b9a96343451d87e90c02501a51dca3b19b62da46a58cd718860e4c66c805117960e64653838d0e8a350468c808d0692235ca6b954e9a1b352c66b8c43072633643bd81b31a753416303951a99b7336c6a58cd718860e64653839319b20e341c4814b070a1cb46828a3b0e8a01445e5877b1a76235c04597972efe6164bb585f70c0234ac2474d059a961ccc3bd95bf1a75336e6a58cd718860e6412b8ca699af32dc6828ca68e8b1d1466b8bca8e8b352c46c8745280d2366024834918851d1666d8ca70e8a348446c94332b665dc46218d058ee25662674c2df02562b5ea5987bf02891d166a588d9286656cc3a284c30b8a59cc62187670d760d2409587271a8a2b5c9258ec527aa5b0c1068ce520861a3c5b495f71621336e46c8d4b05c25dd465b9433188656cc1a4839912ba207c40989d091b323641b4959891b3336cad98ce916d21bcc3a886bb1a8a335c5e58c4305be0d146a5873315ae) (ReplayFast.packedGroup 6 0x425c7bd81330f365abc11d883d00a6126401c83e300f613cc0718087002200840449095214a12fc13183c91302041453a83ef2146169423290a8826712643d2884d10ba20cc9668263215a425436e97412149038e84b8ef700a6126401c83e300f6392441e879b2d5e033c11d804b01c60414851813324e6502c3ac82b70af215c48dc8d290dca520a099c0531c923f2c821846502664a9485698092eba0f1429583db169e15bc1f883090cea34ba099c191025242ac2b495b2820b0f1c266842513c64ca41f887490a6a154432e811928164f640bb8fcb113640a40c492a51949038e029802901e603dc07c8fcb208640a40c492a5215a602485183c7099a109499483f10e92197c47f8ca481673dec005807708ee119c85487e5214502c63df81488127134426790ad2c6242aa021c72d0e52152ccd7400b816e02e405d92a31ef6039c77b80310016010c85580e30e521cbc69980ef214e02cc72480fb2be640a40c680930162073c18491f7078a08040fd86750d1e097c850849926e620dc1f840b1816e02e405d92a31ef601ec0738ef7006203b484b80ef214e010c85584cf1a66033c82496af1e12099c3cc828f05121e8c856909529b61b74852409381da425c05b80b901764a8c7bd80e71dee34cc07790a700960134067904921425abc133928b26e5002e02180e30e5e03bc85385d5012617bc3b685fb01c23dec07380ed212e002c025804d019e412414290a104ce1264532400b81c6175400580930086263c0b5872d0e523924c8040939b32371c071800b02d6041405b81610706425403f837f213e0a4c02190ab03260acc1318d4b01de429c02190ab099e038c39687290e5e34cc0688e4900c6014c0189743303222ec06790a509322f8c850400b81de429c02190ab099e038c69980d101c23dec03d80e701da3bdc84b80530062024c31f800b2152428c1c083ad1f9602c4b4f9029026610a4047909f315e1e82058c03100a601ec3e587cd0f361e9c05896af056a023a214c0e302ee0dfa1d6c1010ae222421c0c0430016428c85580ef214e18fc85480e3031a06440c990291f96427c19893ea812703b407380e11ef6010c85583ad015a20b41c090a3012642921d6c0d101de429c69980432156133c0708f7b01ce3bdc076909708520cd485080e30c3e15441d68fcb02022242214c031110221fc441879b0f46217cb57808f057a140a1d6c043215602ec2a885590aaa35248514335893255bc4ec40438086038c3968729016e39240738ef7066a428484990430c9a152c23685ca866b0cd481480b7017202ec9518f7b01de429c24c807b01ce3bdc02980b3282a425c02180e30e5a1ca46998e4921263f2c8218189254a5d348564335816e02e405d92a31ef603bc85384990166505484b80e71dee010c071813310661e84125882f0c9a18cc8d385d50669092e12590428267038c39687290e5e02e4724825f04c604ca19ac9172149010e0738043214203bc8538ef7056e428c19a856d21521f946cc43358aa2010c85080ef214e3bdc15b90a3265220ec3d18035078e403c07187290e5e02ec05b80b90b0a4a8c7bd849908510ade2b4857b2085010e07790a7008613442668d43215904cec439094808704cc02190a901c602dc05c80fb009a152c08c811d035e0b9c17283ac808704cc071858b00863bdc821833124e5010e2c580e30e521cbc0598043056e16141e795032a5a486a15bc0e30e521cbc19881010af64d12099c0e3017602e4059909f01c23dec0739415212e0a34099818b031e40a47e5824ba7020bb49ba41339dee00c403d80e31a6603443d880cf039e013c34783090401038e6cc80e71dee04cc85480e301de429c05b824b2142410c3f290a30af66012125c24b016602ec07180b9282a039c77b813301de429c05b8e492086601407b857d0af615dc95791f7040a428a125c0e301de429c24884950932429485083d12d3a039c77b813301663924821804d049603dc69e424b816e02cc02680f717f904ce07380e11ef603bc85381332146038c69980bb016e02e40598ef70c9a50541258205066a428415b90a5133218dc2a885d511cd0cd60ef80b3017602e4a0a909701de429c26680311a6603441e383352d5e10a43d287ab107a20d4431932926020fc49668749194a4f6c9ef4429816602ec05c9415212e03bc85380d110660af455c885d107a26642a89328866b24bc3cf4205a12e4124661928b04090ade1e8846d0d1e3d6a125c0b30176038c05c813321460384a0a8f7b01de429c24884950932429485083d104961e6c19a8cc28497038c0708f7b01de429c24c90a1016602ec05c9415212e34cc42e82b709f2092a15bc49101c23dec07790a701c6125485285e71a6602e4724949d215a1b6436e94410da25da2125c46d063904ce07180bb1c9215a423299a127cd038e07790a70176392485580e30c7e42a400590a308ca04ccbae843d308246fa099c4650ade1594bf0400b816e02e405d80ef214e42ac9518f7b01ce3bdc01880ed212e18fc8548d3302664294125849109f2126400590a1215a0f4414782b72976033c19ac68f08da4bc215bd0a70932428484b825f04ce098c8249095009e2772125c133214a02dc05c80bb01de429c9518f7b00f6039c77b805301da425c2678d330496098c84a86dd215a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c00290a70cae0244c2881b8812300148538657000e3dec0558ef70062034c005816b0126145428784c909c2137c24890a3214a02441e587a1105e11fa055c00b00ee001423a90a68147046c08b80fd0a9d024e0028473214d001e0c08005214e002c9188ef7000e06e432b90432bee14240594007a4623bdc0298005214e03948508187032a066c0cc90292156427c03e936b2bee425c24884a701b20a3485283c909aa1ebc9444005800e038c002800b012606e430080a28127038c002819902ae06ec9b283c2800f001490f800b01c604cc0ab81b7012602ac05683b91c92001406f80072146097c3b7827b04f2425c067929b1985055e0029231000e428c0cb8fcb033642ac2ac80e3000a13cc77b8b7b208657dc90f8d4d0236170c2db95b28127001490f8e49000a038c06f8ef701b60ee400390a3099a016413d876f209209cc13c809281bf037c8ce87e28267001491880072146002c07181b9032e3f2c0cd90ab0ab20654814807d0332427c0c391c50376667c2668059000a13cc77b8b7b01b657dc9b28491212e4a9414690ad24aa1c2441e976281c706040024093a12e033c9109094800f0014918800509e6002c7248ef7000e57dc90f86f5012602cc8218039095e1dba059c04503021ecc02891ca8127001490f8045030257dc003800b0126065c8d08c930371024e77b8465208500e690f8045030257dc25e8549114e496c9984007800a392410795f6800b392401c90a1000e001405e80cb02663bdc821804d0a96024c1e7845f272a608c8e184390aca198cbc395d113e9024e01c90a1000e04cc77b90431f96152c09f8005032a40a407a8199213e066c85580b3017a024c0c38f7b01ae01ec27990a316f6156407190a507a211b4c1184112b661a0ca109251212a1b74856947105361dd46a392471a6e349434e8697062e175c38d413380724284005919681c712547c94005800e00e4850800b000a410c8cb8ef6800b02cc0038fcb00aa3dec06b800b1c924cd484f80e3036e5f9c93f816b03061934814876f215603d400240e39c9200e485080b30a960134071865303661dbc08c93310d2209dcbc040e38166001c7e58e49001600e4850846f1dee4cd484f818f00aa3dec06b81b902d605dc9f2902901ea038c8558005899e00147c090a50dae4252071c0d700f6002c48690a3099a3e0484a829d12fa504c85690a50536490c9cd4007a816065c917862f0aa2065c059803921423dec005804d232e04cc0718085010e02248149095214a001c0b581b7022e0efc17297ec800f3bdc01880d709e64e6c00387a5215a20f46c390a316f65952099cef7006201342a884f307a60f541e883cf1a3a42948518b7b29be472a071c04d266a08da059c03921423dec00591971dee00c4059816b026642a48218455281649cc07185511c9223e41e790a52dce428a071c0b3001600e485091971dee04cc8549043281649cc3ac8551009a03dc22a816b1ef600c406b80e308c2428cb7390a5011208dca96818d0e561484c7e85b1062a642cb9589d30956055a0c6c089009a39248b540e3809a05ac7bd8ef70062392407198230826044c2a2849101221e943cd96af019e05a6b868d2e826704cc7e580b302d63dec00580392142465c77b803109e63924a0580f724e6013408285510ae615c42b393552372428c5bd960f2dce4292099c0b302d6002c01c90a1232e05dc81481890a963dec0998ef700a6425c03d8d8725fa42b482480cf2d1104ce2368ef71ef613cc8518b7b01c63d6c36383d10d2a270485240e3a12e3dec347868b2092033c1428a628167002c01c90a1232e425c7bd80b30e1642b46c390a301c611b4c608b6b09221a3c102410581ee27d2071c00b232e3bdc8218197036e502c07b9273009a468480a8521022e0b9468e86a511465984a1c86870d8902ce7bd800b007242848cb8ef700623924059844108da11848218197037206dca0580f724e601348d0863d2982654429081170eb2228c1fe81f72cc24c44852825f14e902ce00580392142465c77b80b32086065c0db80f7009a014408b40b3801600e485091971dee02cc036831c8167002c97990ab099e00e485091971dee014c84b8f7b01ae01ec27980b316f6361c856828f01c618f4082925d1e6a140412f90490922430a082c18d032240a442b8fca81c706e40dd818707720b22059c03101ae5cf450e879d0f3e203c43184ff0a0618f404681bb07720b2a01cc00b0072110422880771ded00e67bd849907c613cc0598039020a4cd4071410581263bdc029849901ae01ec7249335213e041412f93730f561e8c43188ad0c7a2ccc09992b9030e066c0cb928f21563f2c82182932bd609bc851876f08ca0144c994133859a097c9b987a1213e024c72481a92c7a04cc149826f27c904ce84f80d700f6002c3d687d1031e062c8558fcb205213a407f9381033a4dfcbf682ed2c45041699a909f01263bdc02980d700f6002c082816b13b21e8441782d5253e0a1c14e87ad0fa2063c0c590ab2f0a3f2c81490a501fe05a49c04105a66a427c0498ef700a6126406b807b0016041442d885910960b5414387ad0fa2063c0c590ab2f0a3f2c814841d21490416456863d1155038e84f8085010e0224a849029212a12fc1bc8966807302cc77b8f7b212e04cc41a80b31dee) (ReplayFast.packedGroup 6 0x7947c4478f83ca0c0cbbd8bd910311c6ec1e80a68e2319941828a9111791c162d48de28e034274521844d1df227e477346e5b07a1b1a36cc22313465cca368d69130b9001e02694f1022e001ca7146a58b8a1a749ea85ff0ece304456a86832a351a76393852118221d9a34dcaeb0d2f1de400d46678d826622245c0510d82122a0e4c6670cc6581a00dcb2300360722348c0492ab50f5e86583d68d0f0d1c60742838dde0a0a338cfa3162119a620088c08cbf19ac338455f8e4a157a323c0492f51068607781a086970d2cc74463383125a7a2dbc7052ecd16263aa85888a0b58ac28240618a5601822b0d82b1325157e38f8a0484130c8c104455d8cd6191a19dc30913590596027999882b33c140ac401b82ca06cc51488fd066e1574545836b1a42014458e85c900365f443b38aa30d82077c393833b162e2bd432e838328be29cc573800f801e19ea2aec55f066e0be408d8ec915460d244e88811103a0b7c2ae8aff12ba0e342e294f1279a1354591804d0732542c557455f866e0be408d8ec915460d244e88811103a0b7c2ae8aff12ba1d34095831f10e22c1c28f878f16461dcc8ef85610b3a1a6ccc486bf16391576514833705f2046c7648aa30692274440c87d90b8a53c439988fd0ea21484a95982b0b6e4624bf281170c522c1cc098027262e05bc0a88aae86770c3c5f9805106d6348457f9673163a3ea42c9812b0e9a2c8c19d851b10d6219444988710aba157c3068615161e17248f38fd30d822b9c34d94cf162d0cee5f9890115fd0cdebdb8b2080bb0b9419d833d03960cdc02e436986d248022dbc5210b6e54ac0d991cb0b05187e1a896bc8c334344c0583c28c2f1e1428145d7b0f62c8a2e8c2bd057e2b222d8c65715a10cde1738739128e0ccc19b95713145165e5fa933a8afb0af40f092772a0115de3608d388ae70794803456faefa598417283650e7228bc8b981cb034915b67d481f7841a07da2b3c7651e1514560f282c1048a44fc3f7450399921de4663450187ce07944878b0089f3306c6628aad06a213e4106850117765714a5f450186d6081227cd831192d13ce4d88de289af626c58044d58b8a5c1a19ac0d7066912f62e185c717fd12bea9391e0894f4efc05344958bfe546a23fc75b020511f620085ff0b86012c051445f88be135426e915e88bf457426b916888bb1cc4a9696588853240429e83e52b65091e0a88246883b537478c44138e6a5fa21fec23114190fc65938a7914be079c54f43ef8efa0f6ec278b1b1742078460243d7a6660e121eac91b209d0f26c6e8b0c86a7023400e81730fb22012071c0e306a60d4459240e38092038a1e2c77918b10ed6613964c86a701241a98c8c875b01245dc835717950d8e27a83628743012461c835d154d0e0e08a8ad9005607b4ca343818ef2321a1bfc77917d9038e3bc80e286632edc1068a8a862f1d7447180a6849f093c1d083888597011407c817b022d0b2602784130b8e5caa15bd33d25050ad63bd8a9c853b1e1c645427b85ce2a12139d4b1159d098e0cc83b484973c9c11a90e2846f590c793420fadfe256a102cfa9000907de1a8800483730664b63418d88c2568a0b0c2bf057a29ea0abca8103c62cc2099c0cf0d7e19a207eced5203608d480f40e399120d4459040df95f222dc62e40b389c234ea055c11b0232012c8de4093b2ae0b52048c4e124e100de2cb8be080171afc9a840078d065742002c00b000a429c0558ef7012242a48218197281649cc3ac8037000e06f48fc87110a4259749a54007801602ac77b80912086065c85480f724e6024c814803728161d640038f7b0062034c00290a71c92193c85593d3015a05ac0d9918f0166037c9aa83092bf24cd4c3e909731ca5c54a0090ad21420a3c54a8793214a428c25183d72f35037e00290a7012202ac77b9043281649cc3ac80370016065c07b80ad1c92463c059816b01264f4c32790ab2052001c7bd803101a64ffcb1090a1152a4294251979a81671954327982b0a4212ccb2e97f6815b06dc0289824812749fc0bb85d102c100de0558ef70122410c93980f7032e0014853800b015a141c0498037010a05dcc618160806f00dc84b80ab1dee02448218197000a429c05685070016024c9fc90950512193c855863d2816154493980071ef6034c0298e4920524f4c4bf90a511f23b1a049c005214e02b432790ab0a1218f401b909701563bdc04890432816154493980f7032e001c7bd80d300a6427cbf68c9b2bba0a3404940ad8016001485380071ef602ac77b80912086065c01b9097281649cc3ac80f7037206f40b58177077240a4056909f193657e4000965d212a63bcaed932b215a0a5482480cf2bc102b60558ef70122002c8218197037205dc814818302d606f4a0592730eb203dc0038f7b0062034c00290a71c920e94198876f24924bb4852918b2156117454a90a109665884c96869126a900de0558ef70122410c0cb8005214e002c01b85090a0e4aec99a8005214e193c855863d01563bdc04890432816154493980f7032e001c7bd80d300a6427cbf68c9b2bba0a4c049c24b04164644814897f214900de0558ef70122410ca0592730eb203dc0cb80071ef6034c00290a7001606e4789816b02ee427c64d95f92052597495d98ef212a4cac01b82952091024600290a708e6)) (q (ReplayFast.packedGroup 6 0x744f6801d04165f4402580510d82274c3a292a123f20e04a17869b2816487c344480796062c4c9ee8af88d1315b453b8b03162604ac2cc86888d37007410587672fa2012c02886c113a663649508725285e4ac48c9843f0d36474c9fb98ef2e5611e234dc20b253e007408992b8803b082c3b387292fa2012c02886c113a61d140ef92a123f23ea41c087250e4e06cc666920327aa0f8c0da867d27be225444b8855100e20dc1e182b3267e1ba423d869b03ee2d3451b801d18a520de007838104165f440ef91f925423ea402886c10e8a19f49ef8897100e225442a87670e4e06cc3948ccd240617fc9ea8a3507c6012c4e98725264a1ba423d869b0ada2d3451b891318a51a6e5168a7729421a6a33ecc8303ee2c6a105c00f041647e433e877917711d163bc800e8cfb0e0410592a123f219f42cac697151d08f609585ac801f082c1c092a1285e47e42ca800f047a2edc600812b0d8216b418e423d80a23ea400d86c103ee31fa007c59507021d9c39392a123f2197411e874500a242e47d497d10036077c0fb8c770366003c62c88f90a3630ac627400f94660e0c9018b49001e313a3a2c20b07024a848fc8bb7003619f630c81f68b5b10842ce84812ce6403211ed1f925420e04105877b181a08f4645459584160e04950942f23f2319c5f6823d9f5207dc00d420b847a082c17c83810ece1ca4393942f23f2006c2ca85ad041a322c63383570cfa316408d81b318ee52b430a8c2122624ed48da467da7aa4f34aa88c328b5b47e4950820b003618641ab80048b2b082c11e82f907021d9c39392a1285e47e42ca81b327aa046a2cac01b114e319c2cc8c768ad7410414a4347841a0d1c002423d8ad6082c17c91f9106e31fc33e86c10d161a3c3a2973b003608f40d997f9023508f6a1792a12b460e048fc8c67084231dc448859516b616b411e8f44906f082c1c092a123f2229c00d467d8ad6082c950942f23f231fc5a486c10d1e1d14ad1801b106e07841ab90728ad7082c1f18381003619f4182c1e5112e206c1ab830284171de41c0820b0d8247e49508305114e228c1f18349963655547b3856a84170c144518381254250bc8fc95a30416243448d8dab08420d242ce911c923747e4a1783051146082c48684fb069216bc895850f094212c4987490dab66167c69f812b0b3259cc7f844a18966143a105d24b121a06cca1792a11146568c18282f90ece1c9c8fc804d2ce6045c07c83491fe240ec0da812b2b6616b432784a1041644c489285d91b4124364518733233250bc34595b90bfe4c3a182d42f23f231ac48686c1188a16741c0942f23f231ac3608c4508420be49508304921b47e4641838123f20be455381e5075a5f5a451c3810ece1c9ca1791f911461de4635890d190619745539223112a21b44f693d5121f240462e490d914650bc8fc877918d60be41c087670e4e4a843608c4508422434182c3ad060924362ca858f18f64f5462e4305860a4472455c3f12fad228e1c08767254250bc8fc88ab0d820d244518ccf0e4e4f5416f877916062be458d851b0cba30ac95e8aeb2d6629da455c349115522de85e901708a61134859422b887610f4015822a91571ccc8fc92a10702229c8cc942f254222acb7f97c29157662418288c287030e0495088ab116d23fe64388e78ef631d2459c77b190d224628784b13139054e0a9800520f208c4792438191661c4c44882f90ece1c9c45993d50366013408b80272cda23fc95091f90e66493411388e7019e0f8c2ff82f926ae1dbc3458381190a2e8ca98904a87030e0416f8347209615cc0f08b9a91cf1a5c58f48b3a54222cc6c888b311224a84a1791f91b6a1fcc64248c19b6e321c6c98d47163e146c2c7834725b922ce44892a1285e47e43bc8db7190e1fcc6c94891a54222cc7ac88c12fa2077c02886c10ece47e495090b9112206cc473872727aa23fc1c1945f07c65b34487891b18fa293458a8b9b121a358a48dc681112e201c3bc8b1f1ad629545d28913857a0072487c01b190a35a45298ba3121b04ac1a898a691834a8446048ffa85e47e4b394891a54222446ee87791bb5224647392a1285e47e44488c87163e59cc47f4891a54247e444888e723f250bcb398779003623fe09583510b323fc2473d2a1285e238a459d2a1285e22cc471cdb70ef236d2459c5352542146c47180512fa21b040ef88b311ce376c6f288f911fa35a2473d2a100a21b04be881df11661de447348fd87d654f429d48f980a21b043b38729036632d2473cde71bba4eac34083eb133635aa459c77b1165238e4418912918330243bc8c06916f3774459c7851be122ae3bc877b1bb50dfe1bf8bf09147083445148a7841a0d1c451c619000922463bc8c84910706cc5fd48819d9e3d442ac8f4490ff53c421b439187223082431c1e117112186937850290bf194c474485786420dc2426c9e7027e3ad241bcc850842319a1aec35106ba30d241ad703281d20ce63f943f190902ae07c937502ee02aa119c833046653b2419d7c1000920b60fa830c900b0b9439c935d1ef11fee10682048ff3083462447e394ca0afc55b47d180da2c123e6d24b1e951f2e17f871918551ece22086c68a7f19941cb853f0d9e34323d7c7510e720c1c1b393270d3a472436347ab8d6a3e8a3d3c023002207ea3c9c65d1602) (q (ReplayFast.packedGroup 6 0x181497c40d1801e0524034836b01a211640228d7c82fb003c07ec36b023503460349299001e48c404e814900d20daca78889e813b052422c932b2bee47e400781490ea21164290806932261184a7e817d0eda4cac9e6836b29e210b42478a7d044e118c23386c12d521ccc1de83c124e64274142809d231a034442680fd0ada2cb40f18bd08adb07940f08b7481fb03f42958ebf1dda3bbc76f88a91dcd14ae09f8fb5046a3ee20bed38102fa0272280c0572d290cc61988c0688b3003c1b5806902350c6e9c085e90b0d0bfe8b8896f2fbd0bde3479400829305243a88069001e0dac8fc81af835e083ec89811a835f53c421c95fd0196046c9179678829356cc036814900d2003c1b5834523f206bc92594f1087629f4113820f041a2ec463085af29d21efc1e0881329f64272107ca7d023656cc39988b71e021d8c4ab85af000e3b7c5fd983d247906be0d7800f2b6601b48fc814906d62ec41068069068a1ccc08d85ff041e2cc4864989917d1083e007836b023617fc47486c6835f01a4007836b023656cc0368149001e0d148fc81af041e0c6c5a1420f8bfe5e5a0d7c00f0bfe05241a2979705be56cc036820d0c8617fc10786eb261d0526ad9800f06d60d148fc8beb18ca555403688190f2a0524a748da50bfe492cad9800f06d647e463281af068a01b40a4800f06d62fac03491f918ca35542808dad05be01b41a282f7009a045cbcb8d5517d62914b668b8b273207840468ea885ef01b44e38beb0146153c00a88e108b236d20d7c00f068a0dac03491f918ca56cc03681490c0a06bc051804b0dc906be302836b17d60d141f184071b5a3a8cc4e8b8a82932facaaa88190f2a56cc6bc85a90291048e0f283eb05fe205c40c88930cfd01a6091806930a606ba105c77907b506be35f8751001e47e4399866b03660ef40d481af100e309c1fd82f72b9e1bbcb7085fd0dc2074c105953a85ef1ccc8fc800f0cd60fec1de8807035e06a461386bf2c0a0f043a886bb1a0a06cc287840f06d607f49ff95d1030606040bb811d261e005417b91c90a561ba40e9909d0e0a213468b8d128a5714a4c3f96690b0d0bde3a8800f06d647e4397961d05ee54ec316967525dd0fee90a810126110dfe33586ad23221b82105c66b30fe1b7435c406980d2048c105800f068a47e4c29837f0d8e0fec295831d190a36446b485a92a6914ae034812306fe47e436383fb30a606cc3c286c71aba15dc28784f700da1c143e6437fb0a6082c8fc86c106fe14ac2b698b48d0f1e14295456da3f2003c1bf834503ca15b462b8c4d07d615ce47e87190ae515b68fc837f1d66003c1a282df0ae60fac3bc8d6a8a5732146f28d9103ca329c49d44d7801e0dac5fd4123824601a435f88e288b315f45c54123b0a6048a1bec20f02ae2fa2107c1e510c5048e0d98069001e0dac8fc81230d76003c925850f2b660dac1a291f900da083c5fd8da31aa60f9c63082df0ae5083e2d78f4b09f613d46ab41238a1e56cc1a28beb1b6a31946aa86c71b4a01b416f84f70b5e15f47a58b8b0de6083a034c69500d2048cad986c700da116403481232b661a548fc873313fa1bcc9b0820f2b7a347c1be850f044e3d2c780820d06c6318222cc069024656cc8fc800f041601b41a2831b16860b7c106864303ca2e244fe81b3171a56cc5b884f7170e143c2d787cc8637078418188170fe2090c122820d057a319a091c0690d2a003c1b591f90ea21b1c1fd812327fe5f940d495fd245e160a091c0690d2a1b1c39787110dd627f4294852b0e561d448fc8b692cd2328a034c20b001e0dac1a291f900d21d8c36081fd04820dfc18d845916922e74106865d07fe5324091881088b3082c360800f00d20dac0fe91f9068a09041bf831b0e6611648f1412385be1d2c40e888729960c7c351851902465efa22cc65d03ca488c5a988971682206c3e597c7167d0c6e0078763068a47e439981e106360c0c40b8893287e1a1ccb8431b83c21a5418d94c510650c6e0f086950e960834a6c8ce5102e206444987f110da50fcafa82430566018c09f909d2f8a1162120c2410636319c26b8dae86371a1c3bc8c6a84832d0c5a98b8880d3082c007834523f21ccc1dc86c10ada0dfc3508745286201a4093c1e50d363162034c1e50cba01a462793df1ece1f2a034c25f041a0b7c3a581e50cba250ca6486430fde207c44d881700a601a4120831f06365ffc3518893051a049c26d94cf134a49123a2d1f91b1631fcbcb96830bfa55146ea46a1801e1b0410583450d422d4c3bc8744900f542446d474583661e146ec46a1836647e4344456d877247e400783450416097c360856d0ef21d0c63389cd139236bc16f820d0cba07944a186430fde207c44d806904820c6c18f86a1051a063c37e92448d37329c9ef456da3f215b463546898f0a558a2b6c20b001e0d145a98db286ff1d441bf4381a0825e821bfd55308c2644a105c00f06d6220a00ec00f06d60dfa007c381254250bc8fc820b00a242e47d497d10d82077c3a2801d001e0e0c33e93df112a21b4344856d121e31aa344cb0312022be2007c20b2fa200740f6874503be01443608381285e47e40078b1b154e2c0c58993df111a2254438886d100e276c8f08b08801f1d1410592a123f23ea41c0800f03ee31ea007c785001d00763a2800f23f2) (ReplayFast.packedGroup 6 0x5cec11c91f9003a1544b39809d031a0f0455a42398472055c34693608473003c1b581fd02ae181cbcb422f81a2002c28791f9003a1544b39809d1a4e16748f68b4706c6558a0abc157001e1ccc3b1822f0d0a57448d9422f801e0dac4508156841f1aec21d997c82af4934007836b14fa53c400e855123f259cc005809d0782667c8e2815704461afc21f8ab482fb1ccc35a81ae82c71184410400b8366003c0be836b001613540d68162801706cc007817d0bfe002c00e855123f2034404e836b0e66083c32c898f2d561dbc1de83c1045e30dc393872f0a4a62ec1c3979b0d8e144427287f4845f492c2a896730d765ab428880cd045208ba107c17d0bfe4c3c375820e845f659455a420f82fa17fc8fc80d10016003c1e0820f0366492c00e85512ce602741b58c370e4e1cac29285230bce208411781fd18262ad40e986e8845f06d41e086c7182618ec35c80cd03a61b62107c17d0bfe002c06886d0837f08a455a417d836605f2005c00f06d6002c2ff86030235002e36081b3001e0f048fc801d0aa259cc35f809d06d64934a788a7d1142089c55a800b2e9619620d7c229019a595a0c2c6f52771034606886010fd10346007836b01a2614c08d4175a49605d2068c00f06d6614c53e80d11702012cc1e40d1801e0dacc298a7d003a15448fc967301a2492c13296a902ad05d60f08b2723da2db20abc09d003a154400791f90782667c8e28223086e2ad20a7d1b7263a12fa068d85301a103f616f874d2fc5000600791f902d602741de83c1030205dc83f909d20d63ddc81381d300024172068c00f0d820dac3029203313a07f43978727003a15448fc96730d7e15b453e8227013a00742a8800f0e660f048e295411569027600e800f06d60d148fc809d01a206142cc859d33121b0435f815701fa4f446be81bf17f6083c54e40fd801e0dac2ca91f9001e007406881850b3a662435f815706d61b042cc809d0aa20d140d780fd041e59cc38981fd2aaa5b34408814f144a289c9b88a20829f20643ec8811025605d4117808d15ca053c571422f94de29c40a7c65d029e53ac535921715bd083e16f8b05161a2c2c4e8851f0cba4c0a07ec1af01a200740c2859d33124f341f186bf0d8203f400d41af81a2003c00e81850b3a662435f86c10b320dac1a291f9153a2a8454f87131155061606881850e26003c1b58185035e00741a291f92a0a2fecb7489d1160a204443891df16250616007801d06d60614095822f23f2003c1b5801d0aa259cc04e8a7d111606140958fc30782487c107422faf162972107cf6504ce3f920c2c00f06d647e404e801d01a206142a8967314fa53c4445820f07e2297c90f8f77011a325454b420f8aa21aec360983d331210ecb65820f152e297c5768aa0841f1544095823d2d1a3d920d7c0d10e6617e4ae74185813a08ba0a4c7f31bc50346007836b0236027600e809d0b26177c8fc800f003a044404e859d33121afc360859906d60d1406883bd036605dc4038b0b17f635fc16f802b2a1613e49378811103a25741cc8b1281a3007404e859923f2061204ec01d0aa247e404e86bb01a21b04b39924b33124d8400d814902561e140c2c1b3153905267678481201a111c345900881a3027435d9853001e00741b591f90292034453c8a8914fe04ac360855133120f942408421229640348eb813681a3034457c81b30471034600791f9003a027435d8551068a52dc16f8aa101a216b433340d1836603420abc7490e9a2a820a4c09d0d76614c00e855123f22a5c572823d0ccd034600e91f902ad0276007836b003a47e41dc83bd078206cc068801d0aa247e400781b307721ccc1de83c12ce6052412f816b1ffe3f94146809d1f8649f4767818510163d9204ec28d02d60272068c5512ce605ac0fe80d102af15440a4c3a715b503467e18fff1fca0a3404ed1cf03023d9200ec01d003600744b88069801e00741b591f900d2034404e40fd8ef20d2458f40d18ea21ccc08d820f0a424cac9e28409029206ba04ec3a7001e0dac04e80d10d82006c7588ecb0ea21ccc003982a81a3027466791f901a2656c2ef40d1892a177a04ec00f0a6a03f2034c01d0366333a00ec069013a034400e41498d4e5a8a068d1f9001e1d3c1b587330236644c29086a72ba2045c8b0804d2c6e4f143b6837e803b007404e86bf2b661aec034800f06d60d148fc94f1023603442a694e300da05246318daf05be15f4c4e8b88829347e40078345013a1d3c35d801d01a20f8c1b586bf2b6601a408d854d29e2538c026811700da03ecc7e96a9249659cc39981e512863a8c75f87ef313a57448df83bd0782090c5a186a906321c02068c00f00d2027435d96a90d7e492c1b594f12b66052403680d08293027400e86bb03ca36bc3bc8db281a33bc47748445089e3bac98e8eee813b003c1b580690aee2284007834523f202740688c6506d62fac0348a4513a220643ec8817112615dc6d681e508b235544e38a7d044e046ca7881490d0219ec1f1865b279a055cbcf81750782125c1ea41578e661d8c02d40d182ae003c8fc8345013a15dc1e0824101a25d3a0abc00f23f20dac0348a7d044e0d1404e80d10aee59cc5d8820d02ae0f04ba7415797d2055c24790bf20a515de36081488adb046c01f8d7c891f2ec45f58b312a962fa222cc73308b2)))) (q (q (ReplayFast.packedGroup 6 0x2041b58d2109163ea44ff877b08b10206204845722b605c4040807d08ba45bc9d989d5000216ec4dc445d80021ccc03e808100f621e443d887d10e6214c3ed882702de264422e89ff0906123c24085bb119e2614be3899d09ea1272247c0810a3e183c257855b128a1dc44b24483800202042e385c112d2269c3b8848e88bb120c35f845c891f12bc4a4445d8002261422e85bb2b65120e0008733010201ec220845d090216ec46797c7133a13d424d83e70d7626ba240c9a726c2234222ec0010102154425785cb08ba4d84463445d8ee24d8446444578002162c9d844098002162c399807b12660c8420489bb0b7617044d4898902e210444b58771129e115c66d89a12302234a22bc08100f6123a204c32112661024208896a881324cc3b896e9129d0fc60b689e913ae10244df851f00fa020422b85e117f621f4413899107e2140a22bc36b1a42122c7d488f113fe07dc4a944098002162c20443f193de00042c5877112a60fc44df84098b764ec46f143f18002162c03e850a82db0fc422b84090ee200042c5873300fa01ec190845d02e24c3ca5785fb0902120c2e0849502da1f5c40a87c30a7a14e438c82fd12520f944954495810201ec46588cd091f13d44284483890623744689515118d120e03e807b02da1f5c3e193dd1262336c4a6448180fa01ec5fd895311ae235222ec4570812378c0b896b688131dc41b58d211f52102222cc96103ee241222bc45706d634842458619081327fc22c81f7081111664b0877b12a5115e4ef861713be1ccc0b894af17f601f403d8991104a1f640b9877911b910469de8990881324143bd88f088071dec50b43f1942e1dec4f44021804200a47bc978087ab1de468443adacc25df41b293e1073e32dc3ac805c841f149c2918525041e0444016437f85ce29421b4c5230a5e4ed4088950286c701243af99490e1e3e221afc6eb0d8d0c86190869717950d262df8bfa86430d441ab8049176e1de41d640678b922fea032c06700ca662217fc86117f50bc66ed820d18ed0bae2908b2a85234a4c142420f80561bbc339820e847b021c11c422f8dde08040e8820f84aa08e20dcc02d2a065b3a099c133022d05f6c158bfe807f0bec8104011802206e417886ef02fa4d8408b40118dde013402580452a56004499586052032131c2418b56802306e402586ef0e5a01141078285002216ec900832506460c845de961d23220dfc27691930dc100460dc804d00961bbc3969467008a083c142803f002e0044290822f0b725e7c370823d085e1b1211ec7590b0a11e40989266845f01240be81b905da0134025872d0222083c62d952b007e005c1178291232208f2148c50f0dde1cdc370876f0a92249c688423d809259a4bcd88eb064a0fb211cc6e32e621b9a107c6ef2d6d06e6107875902fa27c40dc86650dde148439b81690b4645aca95903e841f0da44f88665041d08be69a8bcd195258d451e420f88161b120dcc9f10cca19cc20586ef0eb204bc0858133041e197c0dc87590ac1083e39b85492b9d06e69e083432d7263d20bec5211a3a0454377810d0ab9055e1ff8b9c826704bc3ac813302ae1184b31415788da04ce29680290026008409998232d163d6c39b810d0c0a32041754133802614b409782f100521d6439a8133247618bc209975482671cd4009812f0eb2049c14898bd2d45049e1b3835e81fb0ff411b40d18462421204ec81305f63e72038c04f008211e2023c1b9078500763aa990e801f2b149b9400b8396011a000c00f02ae0dac08d818101fa003c1b5815700e21aec1c086bf003a15440058d1f0236492c068850f081e1d3c04e91f90e66074c0be86a91a22574425b8001023a169c00a827d059a088a07ec00f06d6055c03886bb07021afc925801d0aa2002c04e83c1026501c607e807101ce03f60ab800b01a2027400e800f06d60d148fc81270d822fec1178de31202219440e820f187e03f469c420f8aa24ffc208820e845f003c1b5801d0016055c5fd814923f2007404e80d10016055c09386c10a1e154468f822f188254a4642422f81a2055c00e91f90f0a0c7462c8c4f06c6115a093c00f06d6049c0058bfa824f007404e823d05fe08bc007836b003a002c0ab91f9068a02740688239047a0bfc3c2812685ff47e4007834506d6007404e80d10016055cab28238847b47e4007834506d6007404e80d10016055c343823997f6378c28d82391ba635740f288fc84731d241178c7312020b7c095820d1ef908be9d5948c82eb1564804415782ae08f4a35801d0aa21494088800f234a0f0411c809d23f259cc068800b02ea0bfc363822f156a5d2c84e93cd2f3e135cafb85190b322134ab18d5d126a356a117c17d108e08a20bac0d102ae08f4afb8111001e46941e0823923f200742a886072ce6002c35f850f2f2e05d40e9817d312e34445b64175a3f2003c1b5801d013a055c11e86bf0aa2181cb39823905fe002c9e68111234a18c426b979702ea0f0411789590a563bca17fc2392f8608f60ab823d0d164d8211ed1f9001e08f43b1836b0e660d2435f840307e60bfc11388db03ae63f422e4349a3f208f494e80d103a6002c00e85512626089c11186a9019a57249d394790dd108f6007973b047247e400e85512ce6034404e823d0d761afc1e08ab504830f3ca71423d801e) (q (ReplayFast.packedGroup 6 0x484903877f00921ddc1b2907d09761d7c1b1932d3166365c36480a7273206cc8d944bb8efe1d742d585b31b2e323cca8932b19750e0e6cb952b305606cc09941218efe1ddc508812103661dfc02483830976149ead88c510ebd12ee3ae8049002232b21c1c0490eee01441728365070665ac9e084bb1b7504860d9851f0a021dfc02487770eba296425d8dbb002250ac2d596330ebe5de409093d286c7079c1b1451f8eba049a280c77f139d12ee39f976e823f1cd408f400d801a12ea03dc07b0a01144603d92528a1701ec8a444f980f64a9220ac07b0f61003603d800c881701ec3c543a580f61eda1a3c07b251d0d0603d87ac867f01ec92a433d80f61ed210fc4f12ed9075e1d298d48347175c2e88b63058229da093c75b28090316a95813280432f7c0938020816713641a34021804202cc0288049018a0fb42d888c2818b5bfc9aa402185ca1ce406287570042198c34593f1324e15144c399ae804303143ab802105ca014439c81a3009a03dc99385450e62367c5ee40c58d8e0b94365868f06ce0c32010c1270041017e062822480430b9402881d70eae530c19e987d061a087c3ab82e50e72017c17b82e531e200820ebc2e503ae0cf43a986ca83af0144c3e86cb0abe0b9439c8753067e4abcb0192113216005416d854b320102ce20581d701660f3c0288415068261f427c434181660f3c02882e51d6e142c0eb840b0a3e14441a0451f879e142c75b82e500a2147a20ac3cf0a163adc1728051082a147ebb080cd148e5d1c1a144158a160f3c75b82e500a21054288c0cd148e10d4b9044158e72604caef440b81660f3c75b82e50e72102caf884150af23472205c0b308161a9cad1440b8166075c0979813079e01348dd41d78166142c1e782e500a2009c205866f03ae10e40658a4723820d9c3654415aec2032c09a440b804e008c00a850b079e3adc17280510e7245ac2888439086e087c2058579082a2904a7f8c3b054e48aa288c0230176032c2738b6112421bb4989450b8a1619cc288825b1045142e78283cf0e72142c00994970a3e3054aef8d832ec216dc98a451f8cca04345794511879e0b9439c8439086e34c410f8579024e530a285cf0509f3013401640b381660b9439c84f926bd0d0621c82e50e7246fc2bc86b52dc5068e1b386cc8167049c0d180b30d6a4d62059d359263a1ce417294c30af202ca0d1d24b05ca01441a081a30d8e10ec21c80c1019a032c0e491bd05b60eccc7b41a39d6e0b9439c91bf0d4e1ad4a778c9b2986068c2bc81348683012475b82e500a21ce436586cd0cc64fc435a882d29de326c169987d2f060d0456344f98ea61ac4365435d87d607942b9835186a20d7226bd8711a1d1356555976c896f12dc1e14273875e569c13944cf8ef630221dbc10331650d761ae83a18b42038a1aec049099e0e84645835d000217241db43a186420e840288646899f012426780490742167c00085c90d11133e3c38779187112de8de883510010e861d08320895f171434e93d48743110402883a100921de41ae416582ca353458c43a188820c8402883a0893b27f4363449b83c2244a24bc6130c36318224ac77b0805123e3bc840289071df41f8448188061dec677445d8eca3d1222cc5c50001115e90085bb00020db2218c63519e5019e033800088531fcc636414998aa05246b94409aa4a547c5ac4403a5ae374420080012b0910061f88bf7080631c496b8dd1080234dc2e085c72ab23682201c3f117ee4b5c6e884011a6e0124ac18cf700021dc450a85c119823604a568da087e34b5c6e883f1091656121f8cb0918e20d441f8958484ab07b410f82552915100620092d71ba1100620186bb2b0a37246e78b0908021104028800117ee0c840f2945d08123602201c7b30dd61104925958500021d94584844100a20c845fb806d1b96373c214877119820b842be8b9508ae11642188f1d08423684a198402886319949e588bd0862504222cc23727961ff222bc44100a22fdc21489e103ae0772214cdcb1612229c63844118ace3c5a204c5c508071e146e244018b1616cc2ce8dd11b4201a4ac243f196120c3c96b8dd11a420eec1068dca87770dac6908204868f0d1c26e84cf22c90d1e8b184d122d10bf6bd0873723ed09c6220922c83f30c94080c1012429061613889d282e71b14365868f08f105c6200810d02e2149486241718802265c5ff416d86e20d1a04bc2e72742095c97f8d1b2efe46f41dd82a105b2025c444407b80f61ddc3bf8a0e803f095c00f853e80f705b403d891f141d05b63be807b12f201ec48f40818ea62ac203fc1f9052901f6385801a80f702040d9808102da0bf403f80010b9201442df858b00f606140b8840280f701f403d88c507e224420b8c73302e2637c03e807b276210a4469886f0fb605ca201c07d00f623344cf83f190d205ca17ec08102da00042e285c900a201f403d892d119e0c8417e407f8002172402885c500fa01ec03f892d064206cc46782fd882225a43b888d7129101fe00085c900a224e4000858b0b7e172402882fd00f601fc19084112a9e0fc4437881b2aaa06cc4648771118d0fc6000858b276217242df8733085224044dd89c311a2267c37894ae85fb27943eb88150f860fc429c871906420bf21f8c901126105b650b8779141102060b683f10806) (ReplayFast.packedGroup 6 0x2e620d3c0031c6238b47178235229902be7368e471cd60f1c11880ae81e709d4b7e8059006e064c20b8469007603cc07fc0ef25cd03ce15584690882000c3b4827f01e61e5c07f876b0e6a1ccc3b48739096a0d440cc92a30e8e0b3ca02413b84765942079c2ab08d2110441c813b01e6397472f878d290e0f1cb4985511cc6109473081a709b602248bb821f1cc904ee2208e391c6e5a4ca438e3b1c82022496a40f39072014c2208003038a06a47368e6b078e1e3420585510aae03cc7128333027506a6220873304760364144826100de1e7440782c3077250120c9c6950a9900de3998735006e1a543624037adfa118c70584691c1209d46fe8e110006380c02c87350e3e1c7439980371bfe40941578193045a12e20c9c4410f1a5a4ca438b971c1a384c28681a7249100deb7e82751bfa016400187350e661da439c80370a1206a470283f7064e09fc1b78cbb0e8d00de02c87330e6a1b14b7e82751bfa384439080372fde25520c5c0031cda5bb4726405980b21cd439984730d9901662a6869504ea000c20b96fd088201647188dfd1c7238fc234803b1c6e0f1c07f8797107248dcb4984251c76136c72186af1c5a08d48a686dd1c5d03fe0018e3101b21ccc39c806f2e920d44716813f1c660dc41958e2280b35bf422084170a9a1a54001871d0e4212141358e031c0e382c23480591c120f1c0c5822d1bfe1abc70a84db084a20f407f8e130afe064c3ba80370c7a18820c5c26b2dfa11a4704854d082e382c0018e03090a110434a818b1bfe5bb43f68843290e1e342138e128317382c2348e09078e016470384410d2a1c7439086af1c2a136c212883d01fe384c2bf87750aa62c0a07fc0031c061c8427180ff0f9e37dc327819b254600dc1108b2a81ff138c3b587370ed21ce40c7818b1bf237ec077918b0c9e03fc2f585132a661312135d6fd0882105c2a68695000600cc1358e6d1d1208ec06c828d00de1e5c91b96ed1c9a1abc74e85cd076e397c74d8087054a4b52135d6fd08d200cc2a684172dfa12142208695000609ac7438e6b051a08ec06c806f0f2e20e491b84151d265bb472586af1d2a61e4213c64f172d10560c9841484d7110434a80030e720f1c2138e6909760d441188e671c8e1abc73a826b0536000c288818f1c4a03dc97244bb8066110434a8003096a1e5c41c9237084a02bc26d8e470d5e39d225ac4410e7201bc135c24904d5109e1e3803308821a5439987370476036400d806f0f2e20e4213877918f22c92242c4410d2a000c7088e731d3211a4019823b01b23a4403783c70f2e20e491b842509b63a9c3578e53015f070c05744178e6a1ccc23186cc882b113426c8414876f064c26e841484d7000c06c80d31c2d00ee1358e09007637f219ac0030e6a1da439c81cb0656074cc5f81fc84eb09d4166c7350e721cdc1c04275835209d473c804f00061cd439b87690e7207f46959389082e12d4148427580061cd438f871d0e6606a47338e05006a1b34362846308821a5473d8131000a1ae411a97491f3e1e5c26992371cfa453436e8e5a8007000cb7e426b806a00cc71b41bd89761d1a098c04b2e5900de39a87330e6e1ce401b858d172e07946bb8db080071cdc39c811b04d60b340b580ed0352110409887330e724a5c1ba9727037a4b4474283351c3209d46eb83b71d0211942398e7b1cfe036c001928500090ede0d483b6866b1ccc39c837503520cd41db8e80866b18f4220846508e611b432689371cfe0cd473c43b7827e502c713426b835204c43998737078209aa166c1a902621ccc39b93770ca2119c23a9231059a0f042428e80859b06a4399873906ea5bdcb9496f91d0109ae0d9848504d504c609881a98e720c82098c5590e3a1c8c0d48131059a4a1a167c50501510b361df8558826306a42ac8723059a1cd439986cd03520ccc2ac832b01da153435a8e7b0d5e3a1473b8131053e0c3c1dc86950aa21104c3c82d5107e20a42f285371d050b361e083bf278106a61db96fd0ab20b3c16689190e6606a406596f317fd06a62ac89192c7a06a439b873902350ede2ac87350e661ce40fe83b70e8e335a1dbc735076d156639994048a9b1ccc51d431d8e661ce481081e50035026618e998d191e2f5c0008bdf063a1de42cf85bf0b8a56cc04c877119562f3ca568d248133323c5eb80010b7e56cc2e28bdf063a1de404c415b8d2a229a00fd32f003d026669295891889025604a809917de0bb4c6193bb30b2056c69e454981aa099c161453d85a6417a179c2f33111139627292ea8a5f2c940f18dec8a5b0664acf41c7838e3cf2121c3511d5e090a295cbc31759140634f911e89771ddc1ed41218a3e0482253ca932f610d8e1f682d71185048609080ad1162204c024836329f6029a1b1c3630d7a04843ae84a7097640742cd81e10a4e2d9225dc12106c6129c25d85010efe2bd40f08b7f0a4f180447445018eba12ec1b18d84897704840248740894f04840248383815a250c45843638242198c2538049015a22c440981df24d614020dad6ff2c2a1a4a090d07d0d7a0082056d4030eba2ffc3bf80490a4e04843ac9045097602b4b30977d05ca06cc0e490bb0a423332056c7770efe02b42d58382815b1dfc83e80490eee0484903875f06c64cb4c598d970d926544053862b036a4e640d980ac8977))) (q (ReplayFast.packedGroup 6 0x205c40c9445113221b41f485391b7e1c546e18b050d76051c6e041498ef604c20a3c6f929e904c6200800081e704c4079840282771e54cb9413181ba026401b8be518be366caaa832110321e54a748afa81e71dec06e80990002162c01b8bfb18da0c84aaa812b10321e543e8814681bb00042e385c90b8204c40a4840301ba03ca098c03700cd03ce3bd8d9a81bb1dec21440378276037401b85c9000203ca07fc7790315037602c958f07e100de028878300a203fc1f880dd006e04c40c78051013201b467383e90b5252d201bc037031f01440108351157a0d3c54d4037831e014404c82d3032600dc9258f0b00da192a01bc0ff00a206ec01081090eca00dcc154193881210c20c7c05101fe063c37a86c70e9e1a940dd418f80a250e42ff848081ff01641f8958f0d8203fa09dc13b07e21dec6e1418b8efa33ca09dc77907e104c602883f10efa2af207fc05101e70fc4241957e81bb1df467840af8dde4cbc402406f841a0eea02cc777080500ee0b88020806f1ebc6084003a49a000a007c44f0131002e32e977a8007002c01b80030e6a1ccc2a68695001e00ec02c8e031cb2391c5fc914d246e1e5c4e280030e6a1cdc39c92fb00de38c401790410239016600780030e6a1da439c805903fa62fc00a90411f9d00ee007854d001600dc00187350e661da439c8351007607f414080af01fe383c6ff8e051c021b34220828b01ba1cd439c81fd04be1a54399972706e20ee41878f3d0fda1f9c421880d058e1c2c70a86ad01e503fe39c873506a21cdc11a8381000902be001800b00760d441668e66801f003c0e6804b2711003e00180591c62002c72381c31c0600cc01b8bf91ce21ccc01d83370a9a1a5439a87370d9a003c220825f25f60854bac87970f3220e491b87dd042607a4b77877f05be1ab457b8e6d1ed24c0444e874d0a360f3433c40598e66002c01d83370a9a1a5401b80030e6a1da402c80af1c1e37fc38596ed1c2a1fb4366800f0d5a210c220828501e7382cb4993012e5d02be2a68733001600ec19b80590d2a00dc00187350ed22fe40578e510e16395c366800f0d5a11041428e4d25f61e5c41c92a72602393c2568e4a815f1534399800b00760cdc02c80330d2a5bb491b8797015e5d2202cc695001600dc6fe8e2d1c7a1adc3858e390d5a390a01dc03b00b237f411a8e2c80b308ec481403b8006380c71882311c8d003e2a686950e6a1ccc3668441001e002c0018739066e00ec718877f0e8d00ee34a870b007637f47168e430d6e1ab471c403b8e6a1ccc39c81bc801f002c01b80031c1e39447388e3d17f208d4bab96ec80171cd439986c5001e00dc39a87330e721ad400581fd0076383c6fe86af1c2a1c2c810801b07fe07845ce403b8d6a02bc005800f006e016401d40af8e6a1ccc4e240598d5e026439987350e7250141dc81fd0d2a11b402c80af0e16390c753823b00661d1c0798e9d0b223da2079c7370e722df453f40af8e3a1ccc39c872100360d4411d8e331c7e02bc2c2832b06e102be399873716cd01667528e971c7a0a3c11d803302761e5c3ce8839101e5a4c2a48e9f095a387a01dc7330e6a1ce435a800b03fa003c34a80370d5e1b3401d844101e63a5a01dc03b0d2a1cd439986cd0882016474e8e951c864c04963813a80b31c2c00d823b1c7238dc9808841107a221442e87030ef65272005c25f001e1a5401b80030e6a1ccc3b487210016383c35786cd1c2a1c2c00d83511c0a02bc02c846d1bfa09fc708831d03a637a4195895518a102be707870b051e382c06e8e09260221044078885058e1df4381400b801e00dc39a87330e72014c0578e970d5e1b3474e84410e16006c1a8823b1cf638e402c800b24820cd47468e1d1d1238a424c818f09f102be357825f001e1a5401b87350e661ce43668441015e03cc07f8e95006a4c0441d88430f461e7c9b9813b1c42002c72140ff800600dc5fc800f0d2a1c2c00d8351047603fc0988e3281ff097c399873906e20c9c19580ff0262388a07fc28f0e6a1ce407f8e351d0e002c3c88e1a81ff1c2c14784cd0dfe142a079c00317f21ccc39c8ea51d1e0a3c28883211cfe0dc4193832b1d16063c71540af80061da402c828504fe12b40578e3d1d3e00ccc8c813a815f02bc7218ea1006604ec96392a6815f074c024828f0e16006c11d8e3b1c6622bc1fb832b1c6a063c711400f8d2a00dc00187691ce2380c35a86af01b639b473a844b001e03cc70b80ff04fe074c0248e6707ee0cac7348e250536063c28888af015e39aa07fc003006e1a5470186b51cda1abc73a8e7101e6385c0078e3121ee1cd438f87330ed21ce4a028747069602a41ed8e67092203fc73584ad0dc103fe02980db00061ccc39c9301107a21741b88ab9064e0cac37d8e691c4a063c19f40f3800639c40078e310e6a1ccc3b4873901160a140de400f80061cd4399873900b25cb400581fd1cd600bc70b825f001d02be2568e6e80b3013cb964037adfa11cc01b96fd0a0e5bc201bd6fd04ea1cd439980371c7e118c24286c4806f00dcb7e844100b209d40018193082e11a401d80f301fe02bc3cb818b1c625d24716418b8882000c09d8e47046212d2057c0030ed209fc41c9237034e02bc399823b01b204ecb76818b0f3a392c722880f0f1a521c13082c50aa239543c2864f18a2) (q (ReplayFast.packedGroup 6 0x36f2109c01f1919083e00f8cd08353007c6444193803e296a0c5c01f15d105b600f8b3682cf007c546415d803e2a92056c15d006d02a62918036814f0bb4135409d8c02100200fc77f003e0274946401f8352007a01fc1d3044e602c260401f814e16840b68c5b03be007c0b383830315007e0549705014e02b4377803f0b421d74bd88669003e1dfc3bb942b19a629642018247006d05b6bd880a90a4e02b2053c0a720f902b6053907d015a059e053811a815b029c05681fd192a316a056c77f014e00fcbdb920703c2059c18b816d015a062c23e97b0815b168405688b1102649ac4e7416d807e0c5c05397ea82cf500c01f875b2af25edc3bf80a70eba1ddc645816d1be1029e054803f014e1bac3328c4702ce316c0f897052c0e0774a01875b06ca075c41841678dda2654bd840a78eee029a098c0cd045d04860908ba305822d72090c2bb057a3422081c2bb1869031e5a482c11679029e80180a9007e55e406397b728120c2c0fb406d8dde19ac12896190e0e0ac201fc09d316619acb8286eb2056040c09098ed094e029c01f82cd058e07bc11c86c3252204c428f84f8807f040c09082ef094e029c815866b0dd65c1435e97b102ce07ec008952d08660b7439781df013202b445a87f11162204cc7697b70b421d74474803f0b6601b41098215064a1914212416781321684a958192826319ac383822128e100a60138013005223ea081c5a10d7a0264313818b032502be33e8de6815362cc04ec09d0092359a04ec1030a2214dc04e872b0a4a148c0548c5b0dde109c11c8087009645ca054c537013a144408185230a4a1cac377823d041d02766b380a90a6e02b4458888f0c4e02742888c5b03be1a041f18997283502a62888c5b013a02b4458888f0a5614dc28881030cea1d740ef868107c60f9c04c89970376265cb8680110c0e044481e83750262615c0e5836902ce32cc19c409d8a5602b4458888f0a2202a40ef868107c614dc1f38099132e4f7c08186750eba11fc17f80af0a2214dc054852b015a22c444781df0d020f8c1f38099132e19ec38b809c884f005401381ed022d0bfe0ef88130cea044c81e829b05fe250c26740af86ca02bc36242898512109a29bcd6731fe02b4458888f0a2214ac5c781df18b514aec35851182060374bd8450b9af600da02ed6612efa0172041d70d0105069e0d380368207040c90345098bda00da081d4030206012405688b12f765ec4433888f0cea1d743bb877f20422844b30977d0036077cc6c943f1be2266c2138d6f0ade03cc6cb4505931e00da27cc015002e097411c436985da0da408581110eb232c2269c5bd1b290fb61878ad3195d068604c87bd03420fb21f2c3e501310d1e3e4834688bf4564269845e89ef172400044e38b1e026226dc9010b2652a226cc5c100011336300821e898b1514c1144bb8d521acc13544b980da026225ac59700021b32256c09907ca35ba251c05105ce02acaa6449fa22a443c2ec9036892b079c181416183ce0582198c52b0f0e0cc223cced90bb23cda0a6cd1108f20262027c40f009e2bcc30086f50299124614094e2891f1bac9b0448599d61de4676400380064dba1fdc00307f506be00181ae85ef000c17b40078006001a021c0030085120e00198ba8903000c251444f80062b32218c0030a85069600181a48853000cbaa4169800605a2213c003190110960018588882f000cadf4415800645aa209c00332590186001806087bf000c1ef440b800619da204c003237d100e00198de8803000c97c43f7800657921f8c0032f310fa6001990087b3000ccd743d780062f721e6c0032ae50ede0019308873f000c988436f8006621202dc00300b50d8e001919c86b3000cbd3434f80064c9a1a5c00306b10cde00195d4866b000cc98433380065a82196c00306590c76001968085af000ca1842cf80065962166c003178d0b1e0019460858b000cae842c3800656f2152c0032a810a6e0018d30851f000c8ff415580060552146c00326bd0a2600193f28503000c95740a18006028213fc003117109d600191b884d7000c3984261800240fa12cc0032b9d038e1a580e2845f09641eb421f80061dba10ac0030eb25fcc398421380065bfc0ef80991e4609142e9868f0d960d8c16b86ad1e421c2c793418b831656b4bd880030bfe471a0e2c4130d9506a63ae849e834f000ca57418bab5a029c0c586270eba069c38d98030b161cf43af88b110261ddc3bf906713a2322a0d3c18b0c4e02640c9c75d169628e20c7c5fb006d062e313960c806f00dcac081b3092a54da0a4c43b031a0f62037c35100dd025604a977e828f16bc04c413b80065f1a098cd2b045d01761b283ad073e1d5c02e41098042042207fc4f7013103161f48098806f100c01b80fe80b317fc06294fc806f00dc02c959481bb000c8bd4037826203743b88a15013200dc09d95370f0a32fcaa4801a806f00dc48e813b80021714098c0370235037624780dc81e70facc84853a81bb037402c8dcc81bb00dc000858b01ba026407985c50b7e04c45d98bdb17ca2404095832110de2a0c3e299728263123c00080f30b7e3674098848f0fe631ba098c00101e6171406e80990b1600dc62a83210256555440c813b15dd03ce06e80990002162c01b80f30b7604c40a48bfb18da378caaa82df0642) (ReplayFast.packedGroup 6 0x5bc17383cd0eaa0ef40088131013a19ac1db969b05e61af402d8a8709a501a683383bd280a2ffc362805102de2a4c2de81bd0dd6005c2168629020e4fec8b6401d888e4402008c01d00d20044366415da9c6153a099c1952d35045e1f3824680d30074a02801100a2123c00e852100d254ac08b80fb038904567f7912b027e492c7904011803a01a4ca886c50b72004417540a786060c041a882df02b901a600e8bfe80b34eb4b4d838a803b004400e845680772adc3be8aea804b3d242ec8f4c803b16ec034801102260074cad81ba803b007401286c6803b16ec008875132261484595801d086a4804183827e804b00ec35d86c10ea216ec0088521022a0434c89938d04d60ba419d8025290100ee2dd8069305a004600885bb00d200ecc15903e8077016434789b48023029c02c803b0eb2004429089b504ea07ea053d52b17fd02268888f21088e446a02cc7590022148402c8115073e598402c80210b72348a043c4c10561016602c80870bfe16ec034903e810f5e2402cc17d0b7601a402c808712ea1df44fd408782fa021c02c85bb00d233e2043c17d29fa04cc085804d1a7a05f42dd94fd286601342908759010d01660be94fd00b204ca043c26b042a0f3ca96405980b205f42dd87590a42196c05394fd240209a410a80870112361c37441e78a5e298202cc05902fa16ec03481e7246909a6085804d002260a424383f31a09079e0be94fd03ce0f8c1ab41e7a9fa0f8c2dd80690022012400d8ea31df901660be94fd009a0f8c2dd80690eb200440248521286618ac02c810b03fa09a4be483f308c20b4c0bb8585244a23cca8581e7082909a60be813b00b1079e0f38907124a248cb84894083cf0d5c0f388de82fb0e64099817c82970b8417d91f3102e052c0a88803015215841348577011a122417743e78ef608f21b7c0a905361d5c33586eb28ce0dbc2468d82878315d42b1814c820f009c0158673020d0ef678283e6874702242bb4107805a096c08386e709d6511a1ccd59317fd07be2cc912282bf159c0af8399015a00dc044872b07ba1bcc0dc81ef009a1a4a1ccc15f0ace15f21b8d3ad071603e4b4d41bd8d8a2a4c36286650dd654bc10f85ff0abe511c3628a13334905ce36286f306a605cc365852703660dc40de97c30ffa0fd4a2343718d961b140d981f508fa046a1a9c55f043d0bfe24c9373250222b20b9c6cb01761b1429386f303661c4c12c866502e61a4c20293931f9a0f0499841738d8a1bcc33282ff0d96141c05d817285ff032c05d80c1081905ce45f86c510be05ca0dec6f31aea14fa0b6c3a1241602940548c950f02487c2cf801f02da3d740f1830b1ea9067e83383990ef20b8c9058c4b052e48cca6c418b8b3e02920b7c16f036602920b7c75b0abe100410f86eb02da0144a5e81ad037a200412d8ad90dae05ac1738131033e0bfc2e791772d9a007c0b799a53256062c0f1920a8317062c20189e682df1d6c2af8401043e1bac0b682e7026252f40289177037a0e1c400814b03a61b5c36986d502de15bcc5c416f803e157c32c85090e4e05bc6ac87d71092129a17fc55f0ada51920dec75b0abe100410f86eb02da0b9c09894bd02d60ef40cfc2e700a2157c10f8ccd096e0e8cc5c91770ade26320b6c16b07420dc40fe81bd2d9a167c7b84167833e0bfc0b3816d20420af41a9419f860620642cf819e8b4750ac40c886d23e1079e0f38f890929168640e991f0ef20c5a2cfd20b011a0d6a2cec0a52c6a11fa2cdc4b91dc9099e7ca90dd04ce41d22ccd12d0bb240e22cac5610a1116463be84848a03193c077927f0a09107e0cd841e89ff137ca2344fd8a0244d20a1c489031e050c2bb8509004e5a3a00bc017002601348624441888213fa221c44109f90da6220836888471104211409988860262224c4490131111e22380988897112c04c444d889a0262228c451013101ae035809888a7114c04c458f8b52026227dc4fb01311116222809888ab115404c458d8b3a0262210c421013116262ea860a8a671754299457f8baa18da01bc5ef006d15f62f880368aef17cc01b45738bea00da244c489006d123624680368adf189401b456d8c4600da0afc15f006d14c629880368acf17f401b45618bf200da2afc5f7006d14a629480368a471a3c227412386a2048a1c0c30b070104ce026813288fb05c423e432f8a460cba2aec3511f19156e1a895f4812b4cdc04a451586a214521dad70b076915661a88b92898b0d44864424586a209121e9c3d3098904c605c81308a5b0efc2964163879e058a0b8c6c102e101a62a880688073038401c43fd86a20ff2197c521065d15361728b7282d341040b4435786ae5dea20ec351083915261a895128a870d4450d453986a230f229bc351304d14be3be8a768a57439481985d921d1147e8a2913b20fe439c8579227227914463be8b288423084400244f98f12121227ac4f50131133e17a8d60803f007cc3744c1803e14ba14bc01f052d129e00f8c4286b7007c1ad447f803e2f4a213c01f2b2d0fe600f83f8884b007c5b74403803e19b21f3c01f12790e0e00f8a0a86eb007c50c4369803e16d218bc01f1b710bfe00f8bd485df007c6b642dd803e295a166c01f16490b1e00f8ba68563007c5d54247803e377a11ec01f1be908e600f8d70845f007c66a4221803e))))) (q (q (q (ReplayFast.packedGroup 6 0x5c08c408585ce0084028954d003e0b9c071810913560edc09880850a520144010837f0ec601840998f050287305ca5c41318616038ec4882e7061a1a3c07141279e16114c86b40a785ce0c343b080a701c7007c02880210946044c25781ba814f152c17b40a58842459a042c01f2f9a0c1c3b1826a80d317fc130801e80b7610c97597f730ba4d9a02cc085074500a625c8f0a803f501400f8bff0bfe029c014821f0dde05ba014c05b0cd601a402c801f014e02a401480a500921d5c13582c7070640841078a0700360dbc0a196cd05ba07840fe80e302ce052c7b8837910ae3dca052c0690052016400f8011047a0c5c107819f035101a6014906700b619ac02c801f014e02a450381430742482c62580a500d20d6a053c01f17fe1c4c90580a706b6325400f40a7940e00a48338c4b014a023409381e10c92029a093cbff005201243ad81b30b3a419a091c0972825045e7919113088e4472079c489010d038e16382ef011a0b7202dc13100b50176347814c80b71b2c00f805b17fe17fc2e189630379016e02e805a810f02a42ca405d8d8a00a4342868d003e594ca33929080b7007c65086c48053007c0288171002200a402c805b0d89016600f871317fd00a65ff80590052007c0898c950e26029402e83a1003e00443bc920b06b611fc0d4973f0b421f4a02ec01f00a21c4c0898029002259cc625877902da0c5c09581a880b3007c08980511e0a2b64013805d02de096c02c405d803e3c1456c82e700b900a600f80112ce61094389802880bb094c1b881268053007c089819300a2325411c83a102e25b341588087011a3d541858f5c803f045c5ff801f01c603cc01486c5133608e41668213094e083402e82b1057a55e45098517037a064c9588ed2803f5014079805d01c6509c5ff80510d7a048c00f808711fa266c11c411781e6038ca13805d280a0144b30977d03be045c37b8151003e274c0ff81d127ee08e447e8bff02461b120a8c6f701e60b94a02977d06ca5984028805d0d7a07c41d686eb0cca594c0ee840b10620a9cc6a4117a80a03ccb30805100ba045c95881510d7a07c41d691932c2e594a0a8c05d022e4ac4a0280f32cc2077c071942700a2007c5ff899b037a048c47e8238822f5014079966103be0b94bbe836501c60b341a894270052017415882bd06ea438c9658117003e5e0436283d70a3223f475e8238822f5014079836501c60174b30837500a21af40f881c9075a0aa40eb8360812f03248fd405da856025c1ad805d20ce045c0fa801f03be2ffca02805d20ce0144014817311fa1de4091411780521de408b809717fe509c11c940500ba419c7ed801f00a206cc0c981230a7621bc3ed8d150dde08bc8fe83528247147428d850b0441045e098940481c71de4014409780ba3af4833406983c24bdc24d405d87320be408d4029822e00a454980291336408430094052856007c02e8069041e0d8c16380e316ce05bc2d1849480d30c5c810829729590176a0281b313364084a02942b0c02017410782e10d8a007c034850b0ada0374062824f084e162c60f406985ba5014a15860100ba083c4cd90210a3a054403480e3047a1dcc1bd406985ba408414b952080b72394b304029a856016c0148901062d00a6a028bff012e03cc0918069041e095425382c700360bbc11e80290352156440f8a130faa0b74b9f8268805300a4a02405b84aa129ca028bff012e03cc091801b047a219440e805b00d2083c2ac81a900530d94bbe81b30052046202dc86f0fb62194438887704aa50145ff809701e6048c00d835105f208f4177831716ce09a402d946923be11ec0d48a130cca1bac28b8ca306ca062c7cc42698abe1baca1c4255a80a03cc02886bd012d048e7ed817281e750145ff81b30235025ea1582ef003e0fe404b81232042109c07994910831048e00f8097058e006c0f182ef285650145ff86c500a209a447e405b858e186c0d9831705ba016cb9f820e812f50145ff86c505de007ca158c4b06ba4084028823d03660b74134853b10ca21dc091827f062e4984435889307f20e0c12a81a90d02077c04b8cd9041d09fe30d94690bba11ec33581512ed6083a134c51b0a3a142c18b4255aefa0b94144825507e1093e29480370a124df42c0424785e645ca0d0c6bf000211640d097af0276658a0d0c6bf1a4206b4000876506421164123824f034209fc0088321038a46dc13482e98a8205dc0f7859484ff1afc69081ad0002091c12787650642068400881c5236e11642a0859504d205dc0fd42698022471443f424f8d7e0044690832100021d940d68247038a46dc01c84be848f152c00041fb893e11445bb41c5813202220d6c909000105f6471861b31c5026604c8f1b0896443204cc09908a23c72098c17317fd049e5ff81238abe0962083c257070a0bd4b1f94e709d60e2437783b52d36464c244949880bb01a41cc88e90d8a1d540838f0500a216f4217805d063604941278b78820f0e64008811a80d30e6403440f387d60c04a48881910da03ca034d405002201a4a158bff02de147409381a900b602741ad82df28560be414b801b1456048c1f1801f2fd65f0a034c12700b61de4158806906a25ed2034c779042602944e8881710062ffc04e835b09365ed202cc2e700b1016e0349067280a01442178bff035a) (ReplayFast.packedGroup 6 0x41c683c301da0c340a581df23a65d140bb8181006e14641ee9185297211cc0e0813b003e00e41c683c301da0b541518bf3028659cc690802f2cfa5aec30c808506a204947ea8311062602cc7608fad1fa23f1c06d87f6810b007c01c838d078603b416a82a3071234845f9802f2cfa050cb3986190776024c042812481270e3460185e306323f5406b8faf1fb202cc3fb4085803e00e40a180510002171c69080af012602140a840af878a3172049c0390286008447e96670ef6320a021c039071a0f0c0768021333e0b5400f8039071a0f0c01080510002471495c8d2117e600bcb3e81432ce6186412f919301260c3493a9365008611cc244816d077602bc0a9816702ca05c407e816e82e3007c01c814307762fccb398d210c320e34010820d31e6178a0b6c351015d04960a180212a0902be0108cce8127007c01c838d078609dc987818f003e008401c838d078603b40288001238a144c5f981432ce63484017967d24b64ae4b6d8125281e464c12f999f012618642e3858b334a0b241cb865b199e0d441dd816702da059406f894b015d05961c68f7f2bde1dd40b2416f91c631d430a8c8682db3f5486784fd038d059e1a8838d02a23dfcaf781650eea3f5427e8c4c82cb2ed4890938f1f3505466b5820d18a500be00f8039071a0f0c02880010b8e2fcc0108151333e18e4b6d8093005e15cc3978531061a33340f98118805f007c01c838d004201440008bf302a218e4ccf81432ce6348430c83c301da171c0b28589287211dc236847305aa09e4017835101c63e447ea8a96805f007c01c838d0786054402880010b8e00840b285892872667c07682d504ee4cc4017827904de097c2328bf30c724714690919308e6117c0a1967308ee5aec23692b9030e5b6c30c82f907760a4c5bb81ef1d72036c19e88bb0fc207a47b84165803e00e40288001071a0f0c9b2846d06a905460c1801f0072014400085c70156007c01c838d004205445f98097028659cc69086190afa05941a8801b01c63f54a1e4165803e00e45f9802102a2025c0288001028659cc1c68fb302ca0f0c15182871a420ee41dd805708ee11b42398b77093e117c0f7803501b60cf419f83a510561e6c427981702ce05f410684970739059ebc2912682cb007c01c805108ca00020a8c01f00720144000846500720e341e180ed05aa007c01c8d21028642e40288001062a052c23686da8297007c01c838d07860c3413b959c812700e41c683c301da024c02841438916007a09ec6bb003d04de3bc83911869040e61c82c1191503e634f94952c8501867628f1d046e00ee2ab88e2807340fc010c01f007200ec1c681030d8200847c588011e0a03e40e6804b146200b40c295d33349008600f8103004200e435f8fa30076018410e8b5506a200141068a010f0e4b62081c01f0076018401080392866005c9258a4f043a0d442c684b91e4617145248103183a03140b28f1a8207007c01d802100c2005c10e84b906a2492c01c81f50d760b4c59d8fa316aa3c2c0fb82bd020500ee030803a8143028409b8f2b08a644f209bc445088e3cba050d13b1e52113489b40858ef2313a030c01f09ee014201dc0210076013e1d795a704f500ee00f94330072008401d91d3009e194c1f0821e809f59cc0a04021803e0b6c2e480208077007c01c9433009e59cc01d86530109013e00f8061007207b4a199673007617142e4924b15ba3534afb804f0142007c01c830906a21074002820513461d3c35f8fbb0d4a104c3d581c480c300e48f581cb00c20d44002924d0839018600f803931b250ccbc08137007617247ad80608143076c79490ff027a3fda030c01f286600e4bc081370b92492c56e801b00c20714bae97fc80c3006c3c387790d2100ee92681408073007c01c85c92f9900e600f91bd00a20084925814b0e9e1aec3b385c50072292410e8c1d06a212e40628ee51e36078c2078d4d167500e600f9433004259cc0a5874f0ece171435d91bd00a20ebc925816715ba01848db80a1079e00e47c884bf0075028602884370182642cc214061803e02840288021249646f41d7814b0d761d3c3b385c502ce4a0c03097a526620114ba7814280c3007c9258021237a01441d7814b0d761d3c3b385c502ce028494186530c9a4dd40309433061a574c0c0872f0e5a5d3c01b86b90da624540a840a1803e0184028814b0e9e02fc05c80c9267a5e8c61386b880c3007c0288021249646f41d7814b0d761d3c3b385c502ce50cc0e9928500c203249ba864d0ca60284186827d122a1cbc0a8803680c3088c0aa8015004600acc85806082cf0d4429c80a70d6a0a7c93d93532e2e07120a5c01f004246f402883af249650cc0a585c5022659cc5c2814124960084028821d0ffe0d4425c8f1c8297007c925802100a246f4a19814b043a1ffc1a884b91e3a08ac21e8bf5019d052e00f814b06be574a0a8ca6914ee299c98f8a5e829701449258021237a0ebcbd299a52896089c29c9947008a01340a1949f0d8d050e99e83af05a2097448a81e682630b4c4c583730a55038e07181d915f9038e307861b1625029e1a88f1920de08ec86a4017803e005c3b280a6810b1a3410f40618e5615041f4401785ce01440108c19003e0144010837f05ce3c1407181090ec6018409880850d8e5b4c0a182c50022)) (q (ReplayFast.packedGroup 6 0x4e0ca2287bf018a035c0a240e38f0a334a06dc2e105be309206bc01f00ce136406b94ad2f1d035e612812b1979008682c86c1004212e41d34021803e00e40d980670002162c0108de28167007c03380010b1600e4a558de28163007c0008473003e06ccc29850e8127024c7a340af88720712049cf410bb23b6a033c01f010a019c04940ad803e162c23684732b81024e04280390236007c049803928de0002049c01f010a0d240004085803e0dac00e407d81a6605a028d39904ea202201cc01f0002171c01c81a10a8e011ebe9821e8073007c00080510ca21d9401c8459008d014600f803908b2000400885c703420144a78843b0eca0c84cb181c48073007c00085c708b2068401c849d0a1d00e600f80010b8e492c02883210eca068401c8011038a46dc9f38087003e00442e381c5236e05dc0fd82e88073007c3038039261d010e27d80ff15c100e600f81a10002171cbe94035803e04ac16f801d064200042c58ad6805f2b049614021a70602c200ec021003a050c81f401d804200741a88cce803b00bc01c801d237a487200ec039005e487400e8035003e012c17385c701561b04b6f838a806b007c01c8085005f024c03e802f006a59cc7f44035808600d403e88e3025622ca049c043006a01f4471802f004231d4b3997ce80fb007ca29801c8087007c35f801d803e00e4017924b012e3c64021874f00fa055435d83d321fe1ad400e407d80fa025c017924b1e32014401c8005016643fc056841d26a62fd48829761012502b6010801b015a02ba059c097005e492c78c8021088e114488083b1220902be017924b1e32014488284550896441c880975d272a2fd4bfe407d803e010c04b802f24963c64008807d21fe02bc882844b22021aec2199822815f00bc04b807d21fe0084056c50f094212c4a1c407d8086025c017924b1e32008422384512202441421a934a8087025c017924b1e32014401a8039004208a4002804321fe11448829353083a0f22021c02f012e010c8808051004251f49824043807208a40028097005e492c78c8051006a0084225910526a61074586805131b900d601a809700721a541148005005e010cb2493cb0ffa1b1a021c6950086015e2778708808700bc9258f190d2a440422588f7220900d600f9453003e1a5401c802f006a015c00080430e122aac27884ef173d010e02b80350042010c059801f0d2a00d402b80432cfa000401c802f00fa4fa44769035220644242ec893f0ae501f601a8057005e02b48838fe90aaa4422021c01f000200e434a8229000a00bc010964911da13540214057806a00e434a8229000a008403e9673015e119423b846d08e608dc06b88d92eda13242748057222e44bc89480db0996124c48b882f10b21e14220405780ae0a6434f8fed2236443488c80db122e213c09483a481af00e434a8229000a015c27e8bb509ba0a6434f8fed223644340c880db067e1e6cbaf823507fa43641df8272815f001401784652c9101f601a80390d2a00bc03e8709019613c427781392c96442203ec01f0b8e00e434a80d6806b007c01c8695006a01f42e380af01af1c24065925f05ce02ac4a886c12e0502be34a802f0e1223dc26484eb09de44148819101079611b421190ff1076212cbc2407d803e00e4017802100021c24aae88f7155613c4057403580721a54114807d01ae0014232803481af007c01c869504520014017802100021354b2480b389da572203ec02100fa1194aae802f08c602b4057d109220e18fc88240ad803e000401c826280fb00e434a8229000a00bcb2480ad006b11dc2368473046e00bcb2480352242446c99a90d9046a01f201ac69f222e44bc99a8035078e092c80740ad803e02160008262808700144af84fd0aaa154c7f64039803e00e404b82af054202145f996730086007c5f9800108e6006c7ee8125025625c2021c01f00720a8404280430002025cb6b8005055e092c23280f9003e008401c808517e6348404b800105420abc239967311c602b43bd8c8732d237c2056cc7532d2376a04bc051002e0eba01cc0210072014495f40938896440201cc02f004201bc04b9109019204e47f4819100aa00e414380cd0172021422d8043078605ac0ac8f190546442c26e818126ea3e3c81a80d3068e18ca037d453003d00e600f80210072348495f40398072024c056806f00421fec0be4039803e2fcc01c4093815a008404980e2815b007c03780c9019a00842bf802f22120a84b6b90e1000a4afc5f9967300863fcc792823502562f0456d406f80de024e00f8bf3010b008495f406f81920334010857f010a00bc88496d7000a0a848708021257e010c79282352a09010e0d6801e805f007c010838d00722fcc69083c301da050c017967d0246010c037808501260a8c6678351077613f447f409380de008401c8143012602b41a882b4815b007c010803917e634841c68143005e0f0c0768123008601bc04988e7010a59f41dd84fd09d61c22049c01f004200e45f98143071a0f0c076802f0246010c037808508f6014400085c70b16176c62e4085892e53cc63d406f803e008401c8bf3071a0f0c076802f0246010c0a196731a4218647ea80e300de05f2021c01f0072014400085c70086159c042872f015600da042c01f008600e42b380ad1a4200bc0a190b900a2) (q (ReplayFast.packedGroup 6 0x2b3a056c697024a023c00f8085001a0c2c92692731f823b3411d82310d7e3f8c8688fd0815704fc9268f2c811f00040428017012e492c047838f1e5a12e43e0408f803e02cc9258085012e005c2df808f000212e40458f2d0b1e28fa047c0012496021404b8017043a3cb48a0813f24e63ff2045c01f001a1d947a5408986da0032035c06901520572032c00107a9014e00e832080a30004288402980361de4087400d803a0c84926800d005204540288053236e022402dc9f51f6e007c3b080558d060b12029c01f003a0c840068029022a64cc02985c50c9a02ac0f7857c80a70004028801d0642003401481153266172c0dd947d0a820ba40bb841f0aed014600e8321001a00a4926811532663c8425c80110156014410f8053038a15a42b2912d006e184c08740538d163eda028c001003e0074190924d005250cc008947d27fe003408a9933043e014435d868b015d014600f80112866378c00e8321249a00a400681151e4212e47db9111018a2c2a014c01f001a0074190940b002250cc014912b0b1e378a014c01d0642502c926800d0ae20414044400d8002007c00e8321249a3c84014830f001a065c0288011286604bca3e92bf16661afc95190dd1f2a54e414a8225042241d2028d40b001b000400f801d0642493479080290ea60c3c0298fef027e44ac2e485c70b8206ec95f8b332a7202ac0c090dd20723e5407a803100a2446c35f86c1015a08941e38005034a08cc145800d02d2070c83a4051803a0c849268f211fde04fc232912a80530004014805b1f2a4afc59990dd00aa014202dc001030206ea028c05124e63fba028c001003e06ec0b58b33257e00c4069801d027e44ac0bb9507207201442a880110b8254e4111800500b6012c00f801d002254e43a8811d27f60b14342816880b7062407a90dd0062022c00e907504ce070c97487a50f761f7c09681e903d60b7c0a5405580c608cc11d89a320e901460008b3321ba06240dd816b28fa015456d89f700360ae415f808f0f421f1c1a086330c22107c89640298002007c01485c50b9250cc00e83212ce6492c08d8fef1e4205ac25c806b00ca043c4fb864d030202ac8968f9513d640e4000801b00a243745fa928313660a8caf1405180aa0ae415f808f0f421f1c956861d0c6500a600f9433003a0c8489590152ce63fbc09f924d1e41002e00f800100521b1c00880b3001617142ff836d01fa1c9c2a796c32fa6574c02d4029800240fc000801f0e9e0044059836d01f9002e005802900021c4c0dd40298002007c02886c105a6068c00585610152043c1a8924b0052007c0a987650a9d054e000801f00221b040598c0b080e001a028c00b003e054c028801d021a0c1c2b080a92c6e01643b1841482a700040288561015258dc1ed81fd239649340d182d3298e054a05ac001021e0d440d1853c8167042400e4051803e00042e281ba8017002c2b082588017000400f81130152004408781390b8a02cc9ea924d2816058c1f1800b02aa2f2405a82bd30f5002e00f85c501524f541f1810f06a22ce402886bf0d822e940058ba080a3000400f8011172215840548059021e0d442c684b91e463d14605842100a22e9477886bb07b5055600f85c507c6043c15d8125016b007c0008011021e0d4475181e10606205c3f882450ab612e410386c103fa36cc16980b502a700040fe83db03460b4c8354151803e00743b28068821f0004087414b9bc603146f18bfb0b1e51120a4c58f1e5d051e22a8f1c828b01a40088148828716340a38daa8273000481f40f38c1a186c07941298002610c0cd9366824b000484741238002164207ed1b1003d023604680d780020214847408d8efa1a5c00080d700221214095801f0002035c00885c72ce603e407e8069192a1de4684820d04b2000467096cd16be078c0468f551f463d5a07ec01f00021b04c1040f98d7e007a071c0010375035e00089b6816700042808976810b021400f40b18892290a042c3670039019e00f80010b7e1d442af85290ada617a01cc00119cd00860f280c5205d000600f80010eca0082017c86b112600ba01ac351018a1e3a010c021010a00e408d402181661de400f8021016606cc09d80b1010a00e400080351bc6545c4e5832101ad00d63c280b2804302cc3c2801f01c6136401087710366019c6d5803518f5038e3bc80b3807206cc6f180850642007c0d98001016604ec2c580e30ef6357c1f294b50972006a071c01f036602cc09d80b1000202146f084ad1ade13d406bd7db222102ce00f80210ee204ec03386c1003602cc01a8c4f06ba31fa059c01f00361afc26c806718ce056c471402181ae1dec06b80e3003e035c05980490366008402480391bc6007c03382e10002162ca569445018a1364bc640d7803e02cc02480390366019c000858b1bc6140c17080d7296e51146d584d92a2e03144fe8dd881af01240d9801f00ce0b8401c8de30002162ca5b94450ef2369c26c83e5018a357c4fe8dd4816702cc3bc80b3027606cc06b877b1abd035e00f8067192200e40d980010b16021419080d71bc652dca228da709b20f9206bc77b0167021419080390366378c05981b301ad02ce0d980b301f2140a059c1b301f2376405986eb034d03e603380db036600e482c86eb034e51247d340d7803e019c06d80010b16) (ReplayFast.packedGroup 6 0x434411280852a7100060008136820700040814131800204c2147c00109f1031e00080c682430004090428b80020fb200fc411003d0a2622e801e8103020400f42878002135a141c001148d09fe000933884f700041b9427980022efa001c001000509de68c801e84eb000495f427380021f8a138c0010b6109be000896c834700040d1426d8002165a134c0012b3d099e0008c0a84c7000454c426180022b4212ec0011665096e554801e81e30004078425580020f82129c00117e90876000821c849f000494b42498986007a11ec001170908ee80a801e8473000464c423380022aaa118c001071d08be0008a4e84570004525422380022bc2110c00115a5084e00098428423000493f420f800260ba103c00130290816000981e83ff603c00f41fb80024cf20f9c001183907c60008b5483df000459441ed800229220f5c0012ced07a60008cb883cf00049a441e38002541a00cc0010031077600095a683b30004a3e41d780023ab20e9c0012b6d073e00093ce8397522400f41c980024a0a0e3d433003d06f6a17801e8377172400f41b78b82007a0d9c5bf003d06be3b1801e835b1d4c00f41a98ea2007a0d3c74f003d06960008ce28343000467d419f800230a20cdc0010909064e0008cdc83230004670418f8002337a0c5c0010765062600083ae830f0004681418580020b620bec001036d05ce0008bc482e300045e4416f800234220b6c0011861059e0008c3482cb0004169416380020db20b0c001157d05760008ac282b71d9400f41598ece007a0a9c00114c104be0008b62825b00045af411d800230ba082c00119f903f60008c3881b3000468740ab8002341a044c0011a15020e0008cfe80bf171400f403380023272018c01f02aa0034b5c8eef1e2a1afc08e942d25fd002600f8031001a1d9435f80090066020c044832b00be00040318bf5053e0cd411298fd005654e40a68011087d017e02f90f88113007c000800d010600cc35f86c10ec61d9484d8bf505a602240b4824905064652044c06331fa0534a0f93350185020e00080890067007c35f800d0ec61d9403182f9010a00cc087804f0022056c03ec1af065e0b3a019c01f001a021435f87630eca00cc87c909b063a017e09f8fe28067007c000800d0616021435f929721a248bc055813f1fa1002600f8001001a1d940188029046200cc0048085061641a48489297245e0562004c01f000208c435f8331003e0004360805f01060034004838102a62ccc834405f80020b4c0fe90688013007c000800d0d7e1b043b1876500c6004403481650a9a34ac19991ad00120572019c0290462003401883450066017c03e94c5003e000435f93df1a1101f600f8031005200341188033068a1afc1818817112601f4046c77d1be101f602f823127bd017e000801f05f208c435f86c1001a1d8c3b2806313e63794681820d18fe1e246ea8153002201a42a68165086234ac8d6800880670d140198943114900ce00f80010d7e0d1401987790f0e5f5c6854033803e000438686bf0d821e1c68086f91a0d00c600f80d900be08d404680310066070cc0b87990f3a1f7440786c1003601f407e800102c208d4096407d800207ac12f8a988063007c046805f001a04143b2801f001a054c0429539023604bc000816b001a0214187823501b2424409f824902ee4afc7e08f75244a0c94018807d0f520e1c3cc905b0f46593c12e4153803e0214006811b00c617243608603070219648488165027e3f0407b857b2c420532082c001011a017c11a81050019023602f8153003e00042e38069002208d406c800d02ca00cc0b19817061e1e64b39836d0f460be4089810f011a287c97480e302564c647b14165a12204fca058fc082c708d406c803304e226f20a9c01f0002171c03486c10022018c006830b27225c346959041039e074460582fd00120cbc35f815282bb0cbc0a9c43102b9017e0a9801f00021afc00687630b8e01a4008806302b625bc02f854f029a10c4292815da8fa10fa02fc01f0002171c034804d07e61514214805f0172042c57880e282b7430409f940b1fa1017e147805e82a7054c0ad95390052007c006823b20a21d9435f9091044e0cac0ac415b803e003417c8085009e043c11d90510eca1d8c35f831d2122056609f8fc082ab1b0400f40d3803e0c2c3b189570d820ccc0e780d330c1054e00f800d025f1b041c0412d81b20a2c960411d80022a640f2804f034504562c78038820b0db407ec10f05f2013a07ac01f00021aec54c40ed80020ada069c68f0826460c0fe40ad80024e84169404f8ef6013a047c00126d1013e0928697009e02b404780ab0002007c042800d01da02be000808506fd023e00f808f010a034c000801f015a021400680f5015e03b61d780ec81eb000400f800d117e569c076c765228102be0008085015e007c0068765168d02b604780ad06160032069c6bf1f4502b6000801f071a021405581d310020e3c2e486bf212208a48688227017243e400a823b2346022a055c01f001a1d9484890c1046208b4045926d21f1013e34b8125015a0004042813f01a6013c05540d3800200341858085249a3bbc069837f04f63bfc076864081a7007c000800d06163bbc183808f010a0e3c51f8593149e1d443608c1d03c62cec6a68ad308260fac79c40af84da)))) (q (q (ReplayFast.packedGroup 6 0xac07c801d03ae043c11d90d1000a04dc02b400b837a00740eb8071005604e411d8159034e434412981eb087a257c604800b118101c6015807100ea003413680f1099901d60de8199005600740eb800f089204cc074807900ea1aac8864071837a050a015c199005501be2248445089a003486b846b1e1500ae015805781121e1c6f8402b80de0554087801d03ae00ac002820d00ae018c038405781be01bc0aa80b5021e00740eb802b000a083402b80c90172033c0d881df055e04e400e81d70476105c5dc8c83020e036c4b940df80de0554087801d0056015c0668467019e34ac21f81c704e901be0158057019a02e400e81d7021e1b1c037818d019e03dc347800d024e04647dd81a327964dec0bc402b80ae0aac066823b01be00740eb90d521be089c0ea802b285a06f41c2843f2cfe619c11740df80ae08ec11382ad30ae068a02bc19d021e00740eb8005041a015c031806f02aa01c611d8c8b1772320c28a80fc80df043c00e81d7000a08340378537037a08ec63581030842138c86c814501bd01be087820d0d8e00740eb919f25b61a3c00680bb0d9e054c34f81bd003a075c087843d0476040c86c4057821e033c11f806f003a075c47b8057001a04240388155040202d40e681d10dde2b2a037c10f047e033c00e81d7000a083412581b103723c2c07d815508c61184695800d21ae134403780b504be0702037c06f087d070600e84ed09ce438486d863f09960bfc2ec8f87059640c207dc0fb024e138498241b9821e08ec08141b1800a092c11b869f292902d600e81fd07b602d20cec23b0451064e6af8ae10582064a021c0430a1e00320ccc1a702b1063e11f8fa30a85063611f92db0a6d062e1138229005663e20c1c779011105ae210911c82a744cc0079116828f0bb40c5413382a604cc0c681472239054e0a9800f08aa3c6a0a9d11308a23c8a099c44908963c8a08fc0112ce5046608c8f1d08a6443208cc445089a3c6a07bc00f08aa112478d93051e39034627a80f680bb492c08f86590abe1804301813d0232054c11d822702f2053402e816b23ae03440cc8133039d05e60de823c82d70464113814d00ba475c0688133070d054e08f86590abe180430181af02a605348eb86830a460a0413585330b0e4b9495b809482a706bc08f86590c0604f414682130871025604a8028823f1964301876d0e521cb4397815903f2160c059811e823300ac08c813d087257f406581388233009c00a8075029a546437881390c026174161817c81f7003422a8f0a81a3062400680d108aa112478e8f2b06a20872068c1890a920874797844b227902c61a280b101a203ec00f410988aa112478e40fb888e09da07bc28b0442314a068c44508a63c42058cf0f21d611348774027805602ec05884370022009c00a813903620462058c13901de039c0a680b12e2e2a4ca8c40b1802202cc09c81b114f9025604a80b1213902565a38a43089a198202ac323097500260048138809701a447a403182f60154b104009801a056c004804b006200a2025c00d008e012a03ec77d02a5012e03e924b0096053404a8307051a57f421c80cb8cb2060c109409582364ffc30195fd0cb101f60d4810904cd012e0bd97d30d060b141ec99372c41011e9258069028a011c0a64031801a492c0d3813d0062004403481ff0212502cc2e8163009663f4cc0829b01ee025425d834309224cd455a990700f9025602681a70e5a03ec176832302f2583c9ba95a8809701a40a681690a9d00c60d3813d0d2a0034925838102f6053401886ad0d6a1db40b58659009602540b48f4f1dfe058c08d93ff08120a64068830f02ee20841928edd0aa20864065417b9fae0c1c1a74031801a04f41c0924b029a1ad401880950586046a04ac085002e02520b5cf39216a00c411a825521d905a6276872f07820d6207bc68f02d1034600681c103864e4477740cb9d9a114c80940958312013c8a084531e59013e0f680c503e5012e229988d017d0096012803880633ce406890b4804b03141f2818e801300a40048031009614d400884bd192a013c9268eff1e96009476680950c7a03e40ff80cb1e86034e27680ac8197155c1b488e310ea1a7c3dc8f4f041a51dc76e86cf04210096008800d2ce603dc1929805033a521413380cb1dba141401283df288d02b60348011087e4c2c292854e812b3bfc25e80690022055400681e303b2058c133825d0a9a3c5407c822d054a3bbc1978168809f012c0188009001a0c2c089924d1dfe3bbc11680ed1e29012e0188009001a013c025808506160c1c9268eff1dde08b478a824f04d202b2025d24d009e00c400480951dfe0ddc0aa800d1e2a08b4777804b272234ac820970d03fa034c76881b90382073479c816b02f63c1c1268eba812b013c0aa800d02ca0e040b180950235013e0188009249a013c0aa800d07023bbc08d8eff045a3c5412e841702c9013e77f82f9010a013c0c48f2d01f207c409bc20d053a03f205fc00d02b6424203ec27b06fa41a2018d24d0012055400696b90062004409b81af01f201f4006896f285a002478a84bd1e963254008832b1d9a0a5405f80b9019a086c1528f43029a155c026827b1afe31a413e4295801a25bc25e806900220894196802b0a8a0cbc149c43103b210fa09bc29f039100c601880f9053e) (q (ReplayFast.packedGroup 6 0x1b1c0e380130d6a10dc12980ce802700740008139000a002c02481bb24963edc13881c48017002c002813904920074006c17f0235002e0148005027209240e380010376012400e81650026003409e800b00b654e49ff900b2b7610ec34980cf038a1bc47dd8224802705940028249000206ec024801d0cea07f425c801303de07945978b35018a435c0138f0a802700040dd80050092492c772400d800a09240e380010376012400e816504c6492c02d93ff1e16435c2288447001a4c7486c400b800a06b403b8073017202dc00a8013044a04d4b048147067100160028001003a002c0108011036e15c401783210076071457992148077000401081b703660982017c021000206dc0d98261000a00040108571036e002c00e8321038a1a0c08083f6804359cc002400b800a096c0004005800a03e40058ccf000a492c09e800b04ba00bc006800b003a00845fd826f008a00fc01d84b91d8a3c2c0c980ff18ee375409582df1b4e00440a5403f803a09bc0fe8a6d0b3500ee37a809f247e23bc97182912082597a017c00b04c100863c48021007d00b615e80c68043000400e80210072004425e819b064200b409584b92eed00b600084bd001600bc00d4021800a03e401680050002162c01d801b027a00840c3403b801600be27d826100190016005800100ba010c0db84bd005e001401d819b007247a401fc78502cd00ee005805d00861e24002c001097a007419081b717f6378c01f805100a6238c63080051b5500be0058001008612f400e8321036e0174022802f17f6378c030803f00a200ec471800518c100ee00e8bfb1bc600fc028860d064200042c5861b00de13cca5681e103ca140c5a2815f007501be00e87f317f500fe00e8bfb0642066c0d08161023a52b40fb803f0a05018600081b700de066c0b08061023901be00084bd1bc600745fd8321036e01446d58053803a000425e8bfb036e162c27981e502aa00ea028ca9d0fe62bf2017c00b0002010c0db8051199e000402184bd036e162c3c4819b0072014c0308155120200bc0b64061803a0c8402982df0e9a04aca59881f063e08340444053803a05c2028c615051d0016106839300a20012021c05d001601bc029850f001a010c002980b21a259c47d1803f00c2006c05380d1046101be09d804480c3003427d82312ff9010e030806f008613ec3fc8d5c80df006c6b4820d189d018627a80ff05e2006a02ec90900010146c0590d11f46029a022c00b01c500ee6398ce91b4500b600e942480170074000805f0016046a013c46f0001002e00081bb2496000432b800b001a000400e832100be071c0dd93ff004e026421d8437034e04f435a80c1019a02ec0c286a7019e0b1403f81fc804f000400e81bb00b5002e005800d005a000400e83210376009c10e8f1908a2016c87f4027805a043c000801d0642017c0e381bb003254e49ff9601002601340228027013210ec27684ef029e04f40ed8f7e805b0074190823303ba0624005800d25ce133c013c00100be071c0dd801d27fe588421b80988017195c000c03b003a0004005815503fa009c23a8463047600b40cc81bd003600f41a8818f00e2033c839967f0aae157201ed53102ad002e0058138805b00040b2400b804e193c0008165033200b401e800b084201060908a7102ba0afc00d403d80a601bc86f400b801606f4091402d8002009c0b28053033206f4b56802d04f64362016c053004e06640de96ad223e44740ac87270476002c2aa861b1fda19549f48036804f066400e8321000200740168061001a002c03a803d004e0594020961300f901060068061005a010400d80ff00ea04e401e800f2e76006c00081652d0e09cc86b4041801a018403a801d0002009c03c8051001500b609c800d00c20d4400e800100ea0174013d2db0f4e48349cc8041004e00b202ec0610d8e00040b28351047606f402e90df0a6e09ec090818b02d50176006806106a205643928727037a1124007807b221a58b49f3805c80f7018400683512c2a01d203cc1bd20ee112400790732b4641c2030c001001600740b2823b02aa07f40158029007601841ff905f02421df40b3879302e501c600e800103fa05940de837d04f6417a030c77d030d00ee3bc800a800308ec00e8321000100ae1a88028800306f4b39803b00560664038800104664c342968029000a06f411f807b087e06c403088e3046a619a000c139000200ac0cc81eb007601c420b815902aa1ca49d0801d02822284067821c800306640de801d000201e405693ff087d01ee00e80cf02aa34aa03cc001027213b427080ca800301c40cc963f000100ee0cc807100f2093c12981eb01d209a495d9209007600041c2872902b100ee233802a800300140058001037a3fa4b2491010076441a03cc13901ba04e431e802b08ea0034238846724fa097c91898811f9a09f4c2e865901ce25f405a807b241201e203dc00d005601c4002800b04a2504cc328eb9088601ec42c40b584661cea03dc07b072a0e6c0cf400183e20874106800080f3441c8808f8f21fe61b47f4402b833200ac0ac86c70e4a1bcc0da402b833206f403a800d2d5a00ac36397d30d06083c0cc8075001a06f4b56802b02721b1c0bf80e50d1e5f4c1424075837a04ca038c1990476089cb3898568057046408b400b8016) (ReplayFast.packedGroup 6 0x3b8c91892632e76119c7b7906920c61f9483240318066021437c801b02aa00f40fe8165008604fc0248fb9003a00c40cb980520c2411c3ba869f20da15ec5214049807a098c9ef88971036009c59a8172808700cc04280130dfa1be434a804902aa006c0b281fd007a41ac1318051213a50b49ef804b112e206c90f8f830085014600d801300c648c4931973b08ce3ddc05f9087211a035424c869f08821314afd885a8093004c37c86950dee006c36384b92ca61ff43758665036a50b49e58f010d3e0142019c6f90dee0184024877d0065012637c801b009212e40aa80d7045607940364049810a049437b80610df2006c37780130e861a543be803300de077c0f2818702aa1ff433281b52f864f2c1f18071033600440298039009214a2038c4210b1a3d12037c6f700c200cc00d86ef00261a54bec824310221a6434f96450a3201b40c381550ffa19940da93cb00a63d142c6819a80db5334bec4061b0ae1bbc0428bef23b60ea412b81c9317d01663bd810480ab1be43be805500b202cc008803924960c3c04b801700360a1c02ec4b90b1e004c797405980aa1df418786f90e86006c106805903120a1c01982e30c3e207c447801b0d2a004c0178155030e1974a1f87eb025a14643779439059e054485780390b4a14742af810480b3006c106830f0dee0b9c0578983002600bc0aa8059030e04b40b284c5184650fc20d888d10ee01740cd85870b0a183486685190a5262940e7405d80c6011455a40558efa015437c817280b712e40a4405985ce08e4c4181fa80ab0be4187803a801f4934007400181620002015c02b09b5014e10a8000803f00ac00f405185120002027c0810001013656a800080970824000404980566132021c02b16a100c61958000805f06bc000402780560c0a00ec3290001003e0108545009a003c00081af00d20164017801d004e15da017c001021a0c1c20a4027800206bc0aa833300d2016464a95f70022502c0b1854d006209ac08586df01da09f4c4b81d2801f00840008545009a00440d78469004e058c007810b006202f4060802f03c500c6034854d082900be9b3897a804f044c00740218096002200ec17719e9003e00880e3025207fa004c6c7000f00040d3815b027a03e4925802f004e002400880b3001e5a9c227800709220904c0681630646072c4858094801f00040ad800900d2004401780f92496153c0a68525006100260008027005e03e4925813d02b6103c0a686b5001e008400e800900923c3c22a90ec803b42d422a8efa8013003c07c924b005e04f4013840f003a002479c8f3f0e16006c1168ee9000204f41c04025810a025a004c02101f200bc22a800880430004007815b01f2492c017813d004e103c0a686b5003a3cec85b8025004208d48774025800203e49258027027a103c0ad802f029a1ad4024400f8002056c07c924b005e04f4013840f029a1ad4012800f0086114478b804982ca465413c8253136601b2021c00f027a03e401381db249600bc25c808a801f03e4017800f0011009e013809d01c500ee0b18000804f000464a80f9027a009c0d3817a804f182401780270dda131a013c0010086056c07c924b005e053401d84330d4e1ad4cb6860901c2026c19b8579004d010e00081630dda261a01dc00102b603e4925802f029a46dc0c084be8063000401780f902b6208421b865903b100be00080f9005e00440598163000200bc008815b00620994ba580f92336492c01d940b00860b5ca0b80b1034609ec2c680f31102459c223915480870004017801101f209840ad803b28164f54397803104ca5d2c077919b2496069c13f80ed068602c438986af034609ec2c680f31102415c223916680770004018802f02b601a40214031800203e401780110166056c03480ef2336024428792eb09ca5a440608163040e0d2cc0681cb14460152017c00101de03e48cd815b034e00bc0488031010a2da40594031800204f407c802f02b603bc048924b096a103c058802525d6137c272919b0072000407c815b0062163c25c8f3a806300040b1830f021e163c8a59057229e455c1938329216e00ec10b402583b600941608d4f1aca0f946c5402f81f200bc270934b0062353416b811a80630004a0b80f9249604f40ad8031009201440428017012e013c87384531e1901460fe805120d6114c771405187de07ba024c0010062505c09e804903fa014c02881ef0f0e006ca988b9c80a7000409e8031009207f4a0b805300a30144831405384160ffa028c0f9027a00bc1e798228093000407c924b282e00bc353813d02b6069c04280b307f605ec7878fdf027e43ba022c30b000100c600080f9233600bc356813d02b603d401c81a3018a00c40fe9577010a025c2c790568063000407c94170d6a492c000815b0b1e4274014402f800203e48cd815b034e00c45b48085005d010e259821e807f2f9c2528a0320f500ee271914b02ea4552018c00101f202cc925919b034e0984300811b05ae505c0bb8031090215f400080f902b602c40d180f5007209ec08a80c50c364552017c13b0235009e00281ad018605a432c808e8043103c00d81db22a1007607c86ad09ca0012009c15b0001002e3be8da8800b00040ad814c8003007409c80050492002c2b580050272092400e80010052002c9ff81bb2496))) (q (ReplayFast.packedGroup 5 0x12e49268ef12a724e643d38202803f08ac00ec1250052523409283050051006625c801903d65c6c7a94019a1fa2ebc00f4015b2a600bc33297c30ffa12a40264011800200e42c9819a801f00cc61695c2800f12e400f4005800200e2001c1a91aa200da000c00101f2004c034802f0022003c2a7872f0a4a493400182930009000e0098069001e153c00180ef0422001c00a8023048d001e0098069001e03bc108854f0e5e000c003827f070d001e0018019144500060098007000203bc02340078026001c0a24001800600fc00880b30076001c027808f00060044059803b000e013c99a801d26c26594025803d2496004c088802127aa0004c9a827b03462ad434b403f82fa065400880b3000600ec176817d07560e1a01ec003002202cc99b803a800700f4042800302aa00fc092800b03ca00a201fc00302aa00f407c8c95027212f400789970e560044034872f035a493421885070152149427f91a908c6502c0428029024a002c0138f67007d002e005822b015500fe9ef88e32a5e1bbc0b28121007d000e0098069000600842a74003802601a4024803d008a02140088007235203bc09c804104fe07ec10280c3044a005405197d30005010609c8007008205fc3634041807a06b402280110e5e120c09c81ab300a01248d4800700260594021803f0346010430d858d0149010e0098007007a1b1c0228165035a00443978483027201248d4806901d6066c13d8001080e5fdc141878703d2010a024c04503ce158405480130a9e021c1e888f5043e12ac03540458272017c023403d807a18f401d811301c500f601e823100be17fc008822f000e047c02a800f0a9e1c9c3978525043a00ec9268113008a10c40fd80ed2e9606fa023c007008d010e02f8007028a0084028403d8022014c01e80490022010caae4049897a01a4008803d01f2238c64a81890a6a11a423184751996557405485252ce6143427f803b0422193cafb8113008a04c40fd80ed0ce223dc8a3851f06d221d441c8ab3027e11e477c809308563cca01ec189002200f402480552ce6325425e801108c63dac4c540558022014e059803a80930624024405181d60282024c05f000e193c08f898b09c202b201ec03d0087017c00385ff0cb2034c01d8113001e088c0738004807b0624009811f001e01a400380110a9e02a40ec88d9015a262a019c28702cd00c63bc80308037006c02a86f900631df40b3401b8df200cc02180310d2a1bdc00d81650d8e594c3fe86eb0cca06d4a1693cb0972163c2c6803d0072004413d403da9263bd2018c033010a1be4021803d00c600c201ec01b02aa00f40fe81650092) (q (ReplayFast.packedGroup 4 0x246b74013821e004c1a68ba8802700340428c8a8023000c02b8787001a0014087865d010a03f4696812f00261694008808301ba019c6c481a480270034087808501fa34b40978005108a0694004cd4d01c5000e02b800d021e021400480030f0e001407e8d2d025e0b5c42281a48007001400187870021000e09c8013001a043c32e80850c060b0c0018c2b0f0e069407e86f51a5a04ba001c0850a3214742b68002801f36246b7400981b2015c3c4800d021e02146458de1069a180c12c81d2800f0554000c01d010a492c00b800f0052007c000858f001204f400c82c1000e05940f581f50029006600e800f0052021400b801f097200042c78013249604f40f895791e02083407e801b00320acc01681f52139007e00e80252496004c014805b0009003e002801d004a005c92580850052003c02e401d801a007409e801f011a05ba00fc01d027a00343c38182803b002c0148005006a0492000c00103d90036006801d00150036000801f001a04e200fc001003e00a400e8165034600845d08b8302aa163c9258006804300740058125003e00a40d181e10042205c013402182aa12e43f88244803f007c01440198b1e006200fc01f000a006c000801302ca055434a802103be163c25c924d1ea64274a9c8c9e8043000400981550b1e) (ReplayFast.packedGroup 2 0x101f2001400180650efa000a002c003000a00340428030800b000c003800d00521df4002801b2ffe3fac44d888f2f961de409681911a9a0162003c0070456000e00180070015000e00880d90022015c0068003010a322c009800d0cba00140158dbb001216946f080dd001e019a004c0051296)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36674 : (runProg 6 (evenMask 217) (s36674,get4 s36674 0) p36674).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h12 h64 h74 h76 h80 h84 h94 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u16 := (R u80 Z758 80)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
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
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s36674 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3530,Z7262,(R u1 Z5 1)⟩,⟨(R Z914 u84 84),(R Z4700 u120 120),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1752,(R Z5405 u120 120),Z1752,Z1752⟩,⟨(R u126 Z2388 126),Z5982,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3753,Z7536,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1126 u94 94),(R Z5079 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z1895 u53 53),Z5497,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6554,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4184 u84 84),Z7734,(R u65 Z427 65)⟩,⟨(R (R (R Z1313 u10 10) u30 30) u58 58),(R Z5163 u84 84),(R (R (R Z1313 u10 10) u30 30) u58 58),(R (R (R Z1313 u10 10) u30 30) u58 58)⟩,⟨Z2054,Z5638,Z2054,Z2054⟩,⟨(R Z2849 u53 53),Z6814,(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨(R u80 (R u74 Z689 74) 80),Z4472,(R u80 (R u74 Z689 74) 80),(R u80 (R u74 Z689 74) 80)⟩,⟨Z1487,Z5275,Z1487,Z1487⟩,⟨Z2237,(R Z5767 u127 127),Z2237,Z2237⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6976,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3585,Z7311,(R u65 Z28 65)⟩,⟨Z961,(R Z4913 u84 84),Z961,Z961⟩,⟨Z1773,(R Z5428 u120 120),Z1773,Z1773⟩,⟨Z2426,Z6098,Z2426,Z2426⟩⟩,⟨⟨Z294,Z3823,Z7589,Z294⟩,⟨(R u71 Z1163 71),(R Z5097 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1951,Z5522,Z1951,Z1951⟩,⟨(R Z2635 u52 52),Z6670,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R (R u74 Z492 74) u76 76),Z4254,Z7753,(R (R u74 Z492 74) u76 76)⟩,⟨Z1368,(R (R Z5190 u84 84) u120 120),Z1368,Z1368⟩,⟨(R u121 Z2112 121),(R Z5669 u120 120),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2952 121),Z6843,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z746 71),Z4523,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1581,(R Z5302 u127 127),Z1581,Z1581⟩,⟨Z2253,(R Z5795 u127 127),Z2253,Z2253⟩,⟨Z3372,Z7011,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3649,Z7372,(R u65 Z64 65)⟩,⟨(R Z992 u52 52),Z5019,(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z1818,Z5449,Z1818,Z1818⟩,⟨(R u64 Z2462 64),Z6390,(R u64 Z2462 64),(R u64 Z2462 64)⟩⟩,⟨⟨(R u71 Z326 71),Z3927,Z7623,(R u71 Z326 71)⟩,⟨Z1200,(R Z5121 u84 84),Z1200,Z1200⟩,⟨Z1973,(R Z5565 u127 127),Z1973,Z1973⟩,⟨(R u116 Z2706 116),Z6751,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u12 Z556 12),(R Z4312 u127 127),Z7787,(R u12 Z556 12)⟩,⟨Z1392,Z5212,Z1392,Z1392⟩,⟨(R u74 Z2166 74),(R Z5695 u120 120),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R u57 Z3022 57),Z6863,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z811,Z4598,Z811,Z811⟩,⟨(R u80 Z1649 80),Z5346,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2276,Z5818,Z2276,Z2276⟩,⟨Z3434,Z7210,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3694,Z7513,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1077,(R Z5060 u84 84),Z1077,Z1077⟩,⟨(R u116 Z1847 116),Z5474,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u57 Z2522 57),Z6470,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4126 u84 84),Z7694,(R u80 (R u71 Z362 71) 80)⟩,⟨(R u57 Z1242 57),(R Z5141 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2010 71),(R Z5605 u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R u117 Z2766 117) u125 125),Z6794,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z646,(R Z4367 u127 127),Z7823,Z646⟩,⟨(R u12 Z1414 12),Z5245,(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨Z2215,(R Z5737 u127 127),Z2215,Z2215⟩,⟨(R u116 Z3105 116),Z6911,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z875,Z4654,Z875,Z875⟩,⟨Z1706,Z5380,Z1706,Z1706⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z5851 u120 120) u127 127),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3495,Z7241,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3545,Z7268,(R u1 Z15 1)⟩,⟨Z919,(R Z4723 u120 120),Z919,Z919⟩,⟨Z1756,(R Z5411 u127 127),Z1756,Z1756⟩,⟨(R u126 Z2394 126),Z5998,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3760,Z7543,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5083 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u117 Z1905 117),(R Z5506 u120 120),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2596,Z6574,Z2596,Z2596⟩⟩,⟨⟨(R u74 Z472 74),Z4206,Z7738,(R u74 Z472 74)⟩,⟨(R u74 Z1322 74),(R (R Z5171 u84 84) u127 127),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨Z2067,(R Z5644 u120 120),Z2067,Z2067⟩,⟨(R (R Z2876 u120 120) u127 127),Z6825,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z716 7),Z4483,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5279,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2241,(R Z5773 u127 127),Z2241,Z2241⟩,⟨(R u64 (R u62 Z3280 62) 64),Z6983,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3610,Z7322,(R u65 Z32 65)⟩,⟨(R Z968 u84 84),(R (R Z4918 u84 84) u120 120),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1790,Z5432,Z1790,Z1790⟩,⟨Z2432,Z6206,Z2432,Z2432⟩⟩,⟨⟨Z298,Z3833,Z7593,Z298⟩,⟨(R u71 Z1171 71),(R Z5102 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1955,Z5530,Z1955,Z1955⟩,⟨(R u116 Z2643 116),Z6717,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u12 Z500 12),Z4267,Z7758,(R u12 Z500 12)⟩,⟨Z1373,Z5195,Z1373,Z1373⟩,⟨(R u121 Z2121 121),Z5673,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2957 121),Z6848,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u80 Z787 80),Z4559,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1590,(R (R Z5311 u120 120) u127 127),Z1590,Z1590⟩,⟨(R u12 Z2257 12),Z5800,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3378,Z7027,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3661,Z7491,(R u65 Z68 65)⟩,⟨Z1044,Z5036,Z1044,Z1044⟩,⟨Z1823,Z5457,Z1823,Z1823⟩,⟨(R u80 Z2484 80),Z6410,(R u80 Z2484 80),(R u80 Z2484 80)⟩⟩,⟨⟨(R u71 Z330 71),Z4067,Z7631,(R u71 Z330 71)⟩,⟨Z1207,(R (R Z5126 u84 84) u127 127),Z1207,Z1207⟩,⟨Z1977,(R Z5571 u127 127),Z1977,Z1977⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6756,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨(R (R u12 (R Z572 u10 10) 12) u16 16),Z4331,Z7798,(R (R u12 (R Z572 u10 10) 12) u16 16)⟩,⟨(R u12 Z1397 12),(R Z5219 u120 120),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u74 Z2175 74),(R Z5705 u120 120),(R u74 Z2175 74),(R u74 Z2175 74)⟩,⟨(R u57 Z3032 57),Z6869,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z827 1),(R Z4609 u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u1 Z1666 1),(R Z5351 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2285,(R Z5827 u127 127),Z2285,Z2285⟩,⟨Z3443,Z7216,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3710,Z7517,(R u12 Z158 12)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5064 u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u116 Z1856 116),Z5479,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u121 Z2542 121),Z6498,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4146 u84 84),Z7702,(R u71 Z366 71)⟩,⟨(R u121 Z1270 121),(R Z5146 u84 84),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u71 Z2018 71),(R Z5616 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6798,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z651,Z4383,Z7831,Z651⟩,⟨Z1427,(R Z5255 u120 120),Z1427,Z1427⟩,⟨Z2220,(R Z5744 u120 120),Z2220,Z2220⟩,⟨(R u126 Z3204 126),Z6920,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z885,Z4667,Z885,Z885⟩,⟨Z1726,Z5384,Z1726,Z1726⟩,⟨Z2334,(R Z5860 u120 120),Z2334,Z2334⟩,⟨Z3503,Z7248,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3563,Z7278,(R u65 Z20 65)⟩,⟨Z938,(R (R Z4728 u120 120) u127 127),Z938,Z938⟩,⟨Z1760,Z5419,Z1760,Z1760⟩,⟨Z2403,Z6014,Z2403,Z2403⟩⟩,⟨⟨Z269,Z3778,Z7557,Z269⟩,⟨(R u7 Z1141 7),(R Z5088 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1924,Z5510,Z1924,Z1924⟩,⟨Z2605,Z6614,Z2605,Z2605⟩⟩,⟨⟨(R u74 Z484 74),Z4219,Z7743,(R u74 Z484 74)⟩,⟨Z1346,(R Z5176 u84 84),Z1346,Z1346⟩,⟨(R Z2079 u120 120),(R Z5652 u127 127),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z2940 57),Z6832,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z723 7),Z4491,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1557,(R Z5284 u127 127),Z1557,Z1557⟩,⟨Z2245,(R Z5780 u120 120),Z2245,Z2245⟩,⟨Z3326,Z6993,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3632,Z7343,(R u1 Z36 1)⟩,⟨Z973,Z4954,Z973,Z973⟩,⟨Z1802,Z5437,Z1802,Z1802⟩,⟨(R Z2448 u127 127),Z6358,(R Z2448 u127 127),(R Z2448 u127 127)⟩⟩,⟨⟨(R u7 Z317 7),Z3859,Z7602,(R u7 Z317 7)⟩,⟨Z1177,(R Z5113 u84 84),Z1177,Z1177⟩,⟨Z1961,Z5544,Z1961,Z1961⟩,⟨(R u116 Z2647 116),Z6721,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z538,Z4279,Z7763,Z538⟩,⟨Z1379,Z5199,Z1379,Z1379⟩,⟨(R u121 Z2128 121),Z5680,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6853,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u80 Z799 80),Z4570,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R Z1602 u127 127),Z5318,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u12 Z2261 12),Z5805,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3385,Z7179,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z88,Z3674,Z7496,Z88⟩,⟨(R u117 Z1053 117),(R Z5046 u127 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1831,Z5462,Z1831,Z1831⟩,⟨Z2491,Z6430,Z2491,Z2491⟩⟩,⟨⟨Z334,Z4087,Z7660,Z334⟩,⟨(R Z1229 u84 84),(R Z5130 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u7 Z1987 7),(R Z5584 u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u117 Z2748 117),Z6761,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z609,Z4342,Z7808,Z609⟩,⟨(R u12 Z1402 12),(R Z5232 u120 120),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨Z2189,Z5715,Z2189,Z2189⟩,⟨(R u121 Z3047 121),Z6878,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z847 65),Z4616,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1692 65),Z5367,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2293 u76 76),(R Z5837 u127 127),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3449,Z7222,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3716,Z7523,(R (R Z188 u76 76) u84 84)⟩,⟨Z1109,(R Z5068 u84 84),Z1109,Z1109⟩,⟨(R u116 Z1860 116),(R Z5487 u127 127),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6514,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4163 u84 84),Z7713,(R u71 Z370 71)⟩,⟨(R u121 Z1277 121),(R Z5150 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u71 Z2023 71),Z5626,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z2815 126),Z6802,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z4412 u120 120),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R (R Z1444 u76 76) u84 84),Z5259,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2224,(R Z5752 u127 127),Z2224,Z2224⟩,⟨(R u64 Z3220 64),Z6949,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z899,(R Z4683 u120 120),Z899,Z899⟩,⟨Z1735,(R Z5389 u127 127),Z1735,Z1735⟩,⟨(R Z2345 u125 125),(R (R Z5867 u120 120) u127 127),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3512,Z7253,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3569,Z7289,(R u65 Z24 65)⟩,⟨Z943,(R Z4732 u127 127),Z943,Z943⟩,⟨Z1764,Z5423,Z1764,Z1764⟩,⟨Z2411,Z6062,Z2411,Z2411⟩⟩,⟨⟨Z290,Z3784,Z7581,Z290⟩,⟨(R u7 Z1148 7),(R Z5092 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1937,Z5515,Z1937,Z1937⟩,⟨Z2626,Z6638,Z2626,Z2626⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R Z4244 u120 120),Z7748,(R (R u74 Z488 74) u76 76)⟩,⟨Z1358,(R Z5181 u84 84),Z1358,Z1358⟩,⟨Z2083,(R Z5660 u120 120),Z2083,Z2083⟩,⟨(R u57 Z2947 57),Z6839,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4507,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1566,Z5296,Z1566,Z1566⟩,⟨(R u12 Z2249 12),(R Z5788 u127 127),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3352,Z6998,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3642,Z7357,(R u1 Z42 1)⟩,⟨Z981,Z4977,Z981,Z981⟩,⟨Z1814,(R Z5442 u127 127),Z1814,Z1814⟩,⟨(R Z2452 u127 127),Z6374,(R Z2452 u127 127),(R Z2452 u127 127)⟩⟩,⟨⟨(R u71 Z321 71),Z3866,Z7609,(R u71 Z321 71)⟩,⟨Z1191,(R Z5117 u84 84),Z1191,Z1191⟩,⟨Z1968,(R Z5556 u120 120),Z1968,Z1968⟩,⟨Z2665,Z6725,Z2665,Z2665⟩⟩,⟨⟨(R Z544 u76 76),(R Z4303 u120 120),Z7771,(R Z544 u76 76)⟩,⟨Z1388,(R Z5207 u127 127),Z1388,Z1388⟩,⟨(R (R (R Z2159 u10 10) u46 46) u58 58),Z5688,(R (R (R Z2159 u10 10) u46 46) u58 58),(R (R (R Z2159 u10 10) u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6858,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R Z4587 u127 127),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨Z1606,(R Z5326 u127 127),Z1606,Z1606⟩,⟨Z2270,(R Z5814 u120 120),Z2270,Z2270⟩,⟨Z3422,Z7204,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3689,Z7506,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u117 Z1064 117),(R (R Z5055 u120 120) u127 127),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1842 u52 52),(R Z5470 u120 120),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R Z2501 u128 128),Z6450,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4111 u120 120),Z7690,(R u7 Z340 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5136 u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u7 Z1995 7),(R Z5595 u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u117 Z2757 117),Z6771,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z628,(R Z4358 u120 120),Z7818,Z628⟩,⟨Z1409,Z5239,Z1409,Z1409⟩,⟨Z2207,Z5723,Z2207,Z2207⟩,⟨(R u121 Z3060 121),Z6905,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4639 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1700 65),Z5373,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2310,(R Z5842 u127 127),Z2310,Z2310⟩,⟨Z3456,Z7228,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3737,Z7528,(R (R Z193 u76 76) u84 84)⟩,⟨Z1118,(R Z5073 u84 84),Z1118,Z1118⟩,⟨Z1866,Z5492,Z1866,Z1866⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6538,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z4170 u84 84),Z7723,(R u74 (R u65 Z418 65) 74)⟩,⟨Z1288,(R (R Z5156 u84 84) u127 127),Z1288,Z1288⟩,⟨Z2044,Z5632,Z2044,Z2044⟩,⟨Z2830,Z6809,Z2830,Z2830⟩⟩,⟨⟨(R u80 Z680 80),(R Z4459 u120 120),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1461,(R Z5267 u127 127),Z1461,Z1461⟩,⟨Z2230,Z5756,Z2230,Z2230⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6960,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z910,(R Z4691 u127 127),Z910,Z910⟩,⟨Z1744,Z5397,Z1744,Z1744⟩,⟨(R u126 Z2380 126),Z5962,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3521,Z7258,Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3531,Z7265,(R u1 Z6 1)⟩,⟨Z915,(R Z4707 u127 127),Z915,Z915⟩,⟨Z1753,Z5406,Z1753,Z1753⟩,⟨(R u126 Z2390 126),Z5986,(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3754,Z7539,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1127 u94 94),(R Z5080 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u117 Z1900 117),(R Z5498 u127 127),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u116 Z2589 116),Z6558,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4186 u84 84) u127 127),Z7735,(R u65 Z428 65)⟩,⟨(R (R (R Z1314 u10 10) u30 30) u58 58),(R (R Z5164 u84 84) u127 127),(R (R (R Z1314 u10 10) u30 30) u58 58),(R (R (R Z1314 u10 10) u30 30) u58 58)⟩,⟨Z2055,(R Z5640 u120 120),Z2055,Z2055⟩,⟨Z2850,Z6815,Z2850,Z2850⟩⟩,⟨⟨(R u80 (R u74 Z691 74) 80),Z4474,(R u80 (R u74 Z691 74) 80),(R u80 (R u74 Z691 74) 80)⟩,⟨Z1490,(R Z5276 u127 127),Z1490,Z1490⟩,⟨Z2238,Z5768,Z2238,Z2238⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6978,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3589,Z7312,(R u65 Z29 65)⟩,⟨(R Z964 u84 84),(R Z4914 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1787,Z5429,Z1787,Z1787⟩,⟨Z2428,Z6178,Z2428,Z2428⟩⟩,⟨⟨Z295,Z3824,Z7590,Z295⟩,⟨(R u71 Z1165 71),(R (R Z5099 u84 84) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1952,Z5524,Z1952,Z1952⟩,⟨(R Z2637 u52 52),Z6674,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z493,Z4260,Z7754,Z493⟩,⟨Z1369,(R (R (R Z5191 u84 84) u120 120) u127 127),Z1369,Z1369⟩,⟨(R u121 Z2115 121),Z5670,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2953 121),Z6844,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z748 71),Z4531,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1582,(R Z5304 u120 120),Z1582,Z1582⟩,⟨Z2254,Z5796,Z2254,Z2254⟩,⟨Z3373,Z7017,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3651,Z7392,(R u65 Z65 65)⟩,⟨(R Z994 u52 52),(R Z5020 u127 127),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨Z1819,(R Z5451 u120 120),Z1819,Z1819⟩,⟨(R (R Z2476 u16 16) u46 46),Z6398,(R (R Z2476 u16 16) u46 46),(R (R Z2476 u16 16) u46 46)⟩⟩,⟨⟨(R u71 Z327 71),Z3939,Z7624,(R u71 Z327 71)⟩,⟨Z1203,(R Z5122 u84 84),Z1203,Z1203⟩,⟨Z1974,Z5566,Z1974,Z1974⟩,⟨(R (R u116 Z2713 116) u120 120),Z6753,(R (R u116 Z2713 116) u120 120),(R (R u116 Z2713 116) u120 120)⟩⟩,⟨⟨(R u12 Z566 12),Z4322,Z7791,(R u12 Z566 12)⟩,⟨Z1393,Z5213,Z1393,Z1393⟩,⟨(R u74 Z2169 74),(R Z5697 u127 127),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R u57 Z3029 57),Z6864,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4599,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5347,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2279,(R Z5820 u120 120),Z2279,Z2279⟩,⟨Z3437,Z7211,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z141,Z3696,Z7514,Z141⟩,⟨Z1079,(R Z5061 u84 84),Z1079,Z1079⟩,⟨(R u116 Z1850 116),Z5475,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u121 Z2535 121),Z6482,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4128 u84 84),Z7696,(R u71 Z363 71)⟩,⟨(R u57 Z1248 57),(R Z5142 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2012 71),(R Z5607 u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u117 Z2767 117) u125 125),Z6795,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z647,(R Z4368 u127 127),Z7824,Z647⟩,⟨Z1416,(R Z5246 u127 127),Z1416,Z1416⟩,⟨Z2216,Z5738,Z2216,Z2216⟩,⟨(R u116 Z3106 116),Z6912,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z877,(R Z4662 u120 120),Z877,Z877⟩,⟨Z1712,(R Z5381 u127 127),Z1712,Z1712⟩,⟨Z2323,(R Z5852 u127 127),Z2323,Z2323⟩,⟨Z3498,Z7243,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3546,Z7273,(R u1 Z17 1)⟩,⟨Z922,(R Z4724 u120 120),Z922,Z922⟩,⟨Z1757,(R Z5415 u120 120),Z1757,Z1757⟩,⟨Z2396,Z6002,Z2396,Z2396⟩⟩,⟨⟨Z247,Z3763,Z7547,Z247⟩,⟨(R u7 Z1135 7),(R (R Z5085 u84 84) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u117 Z1911 117),(R (R Z5507 u120 120) u127 127),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u116 Z2598 116),Z6582,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u74 Z473 74),Z4211,Z7740,(R u74 Z473 74)⟩,⟨(R u74 Z1328 74),(R Z5172 u84 84),(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨Z2069,(R Z5646 u127 127),Z2069,Z2069⟩,⟨Z2888,Z6829,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z719 7),Z4486,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5280,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2242,(R Z5776 u120 120),Z2242,Z2242⟩,⟨Z3317,Z6987,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3611,Z7323,(R u65 Z33 65)⟩,⟨Z969,(R Z4919 u84 84),Z969,Z969⟩,⟨Z1791,Z5433,Z1791,Z1791⟩,⟨Z2434,Z6214,Z2434,Z2434⟩⟩,⟨⟨(R u7 Z304 7),Z3835,Z7594,(R u7 Z304 7)⟩,⟨(R u71 Z1172 71),(R Z5107 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1956,(R Z5531 u127 127),Z1956,Z1956⟩,⟨(R u116 Z2644 116),Z6718,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u12 Z503 12),Z4271,Z7759,(R u12 Z503 12)⟩,⟨Z1375,Z5196,Z1375,Z1375⟩,⟨(R u121 Z2123 121),(R Z5677 u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2961 121),Z6849,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u80 Z788 80),Z4562,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1591,(R Z5312 u127 127),Z1591,Z1591⟩,⟨(R u12 Z2258 12),(R Z5801 u127 127),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3380,Z7174,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3663,Z7492,(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z1046 u53 53),(R Z5041 u127 127),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1825,Z5458,Z1825,Z1825⟩,⟨Z2485,Z6418,Z2485,Z2485⟩⟩,⟨⟨(R u71 Z331 71),Z4075,Z7634,(R u71 Z331 71)⟩,⟨Z1208,(R Z5127 u84 84),Z1208,Z1208⟩,⟨(R u7 Z1981 7),Z5575,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u116 (R Z2717 u84 84) 116) u120 120),Z6757,(R (R u116 (R Z2717 u84 84) 116) u120 120),(R (R u116 (R Z2717 u84 84) 116) u120 120)⟩⟩,⟨⟨Z599,Z4334,Z7799,Z599⟩,⟨Z1398,Z5220,Z1398,Z1398⟩,⟨(R u74 Z2177 74),(R (R Z5706 u120 120) u127 127),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R u57 Z3033 57),Z6874,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4610 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1672 1),(R Z5360 u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2290 u76 76),(R Z5831 u127 127),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3445,Z7217,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3712,Z7518,(R u12 Z159 12)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5065 u84 84),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1857,(R Z5480 u127 127),Z1857,Z1857⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6502,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4150 u84 84),Z7705,(R u71 Z367 71)⟩,⟨(R u121 Z1271 121),(R (R Z5147 u84 84) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u71 Z2019 71),(R Z5622 u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z6799,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨Z652,Z4391,Z7834,Z652⟩,⟨Z1433,Z5256,Z1433,Z1433⟩,⟨Z2221,(R Z5746 u127 127),Z2221,Z2221⟩,⟨(R u126 Z3205 126),Z6926,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z887,Z4668,Z887,Z887⟩,⟨Z1729,Z5385,Z1729,Z1729⟩,⟨Z2336,(R (R Z5861 u120 120) u127 127),Z2336,Z2336⟩,⟨Z3505,Z7249,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3564,Z7283,(R u65 Z21 65)⟩,⟨Z940,(R Z4729 u127 127),Z940,Z940⟩,⟨Z1761,Z5420,Z1761,Z1761⟩,⟨Z2404,Z6018,Z2404,Z2404⟩⟩,⟨⟨Z270,Z3780,Z7561,Z270⟩,⟨(R u7 Z1143 7),(R Z5089 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1925,Z5511,Z1925,Z1925⟩,⟨Z2611,Z6618,Z2611,Z2611⟩⟩,⟨⟨(R u74 Z485 74),Z4227,Z7744,(R u74 Z485 74)⟩,⟨Z1347,(R (R Z5177 u84 84) u127 127),Z1347,Z1347⟩,⟨(R Z2080 u120 120),Z5653,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z2941 57),Z6833,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z725 7),Z4494,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1560,(R Z5289 u120 120),Z1560,Z1560⟩,⟨(R u12 Z2246 12),(R Z5782 u127 127),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3328,Z6995,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3633,Z7344,(R u1 Z38 1)⟩,⟨Z975,(R Z4963 u120 120),Z975,Z975⟩,⟨Z1805,Z5438,Z1805,Z1805⟩,⟨Z2449,Z6362,Z2449,Z2449⟩⟩,⟨⟨(R u71 Z318 71),Z3861,Z7605,(R u71 Z318 71)⟩,⟨Z1182,(R (R Z5114 u84 84) u127 127),Z1182,Z1182⟩,⟨Z1962,(R Z5548 u120 120),Z1962,Z1962⟩,⟨(R u116 Z2648 116),Z6722,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R Z540 u76 76),Z4283,Z7765,(R Z540 u76 76)⟩,⟨Z1384,Z5201,Z1384,Z1384⟩,⟨Z2131,(R Z5684 u120 120),Z2131,Z2131⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6855,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u80 Z800 80),(R Z4579 u120 120),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R Z1603 u127 127),Z5319,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u12 Z2262 12),(R Z5806 u127 127),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3386,Z7185,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3675,Z7497,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1054,(R Z5048 u120 120),Z1054,Z1054⟩,⟨Z1833,(R Z5463 u127 127),Z1833,Z1833⟩,⟨(R u80 Z2493 80),Z6434,(R u80 Z2493 80),(R u80 Z2493 80)⟩⟩,⟨⟨(R u7 Z335 7),Z4091,Z7682,(R u7 Z335 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5131 u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u7 Z1990 7),(R (R Z5585 u120 120) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u117 Z2749 117),Z6763,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z615,Z4343,Z7809,Z615⟩,⟨(R u12 Z1404 12),Z5233,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2194,Z5718,Z2194,Z2194⟩,⟨(R u121 Z3048 121),Z6880,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4618 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1694 65),(R Z5370 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2294 u76 76),Z5838,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3451,Z7223,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3719,Z7524,(R Z189 u76 76)⟩,⟨Z1112,(R (R Z5070 u84 84) u120 120),Z1112,Z1112⟩,⟨(R u116 Z1861 116),Z5488,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6518,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z387,(R Z4164 u84 84),Z7714,Z387⟩,⟨(R u121 Z1279 121),(R Z5151 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2030,(R Z5629 u120 120),Z2030,Z2030⟩,⟨(R u126 Z2816 126),Z6803,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),Z4416,(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5261,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2225,Z5753,Z2225,Z2225⟩,⟨(R u64 Z3221 64),Z6950,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z907,(R Z4684 u120 120),Z907,Z907⟩,⟨Z1740,Z5390,Z1740,Z1740⟩,⟨(R Z2346 u125 125),(R Z5868 u127 127),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3515,Z7254,Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3570,Z7307,(R u65 Z25 65)⟩,⟨Z954,(R Z4906 u84 84),Z954,Z954⟩,⟨Z1765,Z5424,Z1765,Z1765⟩,⟨Z2413,Z6066,Z2413,Z2413⟩⟩,⟨⟨Z291,Z3786,Z7583,Z291⟩,⟨(R u7 Z1149 7),(R Z5094 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z1946 u46 46),Z5516,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2629,Z6642,Z2629,Z2629⟩⟩,⟨⟨(R (R u74 Z489 74) u76 76),Z4247,Z7749,(R (R u74 Z489 74) u76 76)⟩,⟨Z1363,(R (R Z5182 u84 84) u127 127),Z1363,Z1363⟩,⟨(R u57 Z2086 57),(R Z5662 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6840,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4510 u127 127),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1572,Z5298,Z1572,Z1572⟩,⟨Z2250,Z5789,Z2250,Z2250⟩,⟨Z3353,Z7000,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3644,Z7358,(R u1 Z45 1)⟩,⟨Z982,(R Z4999 u120 120),Z982,Z982⟩,⟨Z1815,Z5444,Z1815,Z1815⟩,⟨(R Z2453 u127 127),Z6378,(R Z2453 u127 127),(R Z2453 u127 127)⟩⟩,⟨⟨(R u71 Z322 71),Z3868,Z7613,(R u71 Z322 71)⟩,⟨Z1193,(R Z5118 u84 84),Z1193,Z1193⟩,⟨Z1969,Z5557,Z1969,Z1969⟩,⟨(R u116 Z2694 116),Z6726,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z545,(R Z4304 u120 120),Z7772,Z545⟩,⟨Z1389,Z5208,Z1389,Z1389⟩,⟨(R (R (R Z2161 u10 10) u46 46) u58 58),(R Z5690 u120 120),(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R (R Z2161 u10 10) u46 46) u58 58)⟩,⟨(R u57 Z3019 57),Z6859,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),Z4591,(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨Z1637,Z5333,Z1637,Z1637⟩,⟨Z2271,(R (R Z5815 u120 120) u127 127),Z2271,Z2271⟩,⟨Z3425,Z7205,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3690,Z7507,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u117 Z1067 117),(R Z5056 u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1844 u52 52),Z5471,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2507,Z6454,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z341 7),Z4116,Z7691,(R u7 Z341 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5137 u84 84) u127 127),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u7 Z1996 7),(R Z5597 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u117 Z2758 117),Z6772,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z631,(R Z4360 u120 120),Z7819,Z631⟩,⟨(R u12 Z1410 12),Z5241,(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2210,Z5732,Z2210,Z2210⟩,⟨(R Z3069 u127 127),Z6906,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u65 Z856 65),Z4644,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1701 65),Z5374,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5844 u120 120),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3458,Z7234,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3738,Z7530,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1121,(R Z5075 u84 84),Z1121,Z1121⟩,⟨Z1871,(R Z5493 u127 127),Z1871,Z1871⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6542,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R (R Z4178 u84 84) u120 120),Z7727,(R u74 (R u65 Z421 65) 74)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5157 u84 84),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2047,Z5633,Z2047,Z2047⟩,⟨Z2834,Z6810,Z2834,Z2834⟩⟩,⟨⟨(R u74 Z683 74),(R Z4466 u127 127),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5268,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2233,(R Z5758 u120 120),Z2233,Z2233⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6961,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R Z911 u84 84),(R Z4692 u127 127),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1746,(R Z5400 u120 120),Z1746,Z1746⟩,⟨(R u126 Z2382 126),Z5966,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3524,Z7259,Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3533,Z7266,(R u1 Z7 1)⟩,⟨(R Z916 u84 84),(R Z4708 u127 127),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1754,(R Z5407 u127 127),Z1754,Z1754⟩,⟨(R u126 Z2391 126),Z5990,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3756,Z7541,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1128 u94 94),(R Z5081 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1902,(R Z5500 u120 120),Z1902,Z1902⟩,⟨(R u116 Z2590 116),Z6566,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4187 u84 84) u127 127),Z7736,(R u65 Z430 65)⟩,⟨Z1316,(R Z5165 u84 84),Z1316,Z1316⟩,⟨Z2057,Z5641,Z2057,Z2057⟩,⟨(R u117 Z2863 117),Z6818,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u80 Z693 80),Z4475,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5277,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2239,(R Z5771 u120 120),Z2239,Z2239⟩,⟨(R u64 (R u62 Z3278 62) 64),Z6979,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3595,Z7314,(R u65 Z30 65)⟩,⟨(R Z966 u84 84),(R Z4915 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1788,(R Z5430 u127 127),Z1788,Z1788⟩,⟨Z2429,Z6190,Z2429,Z2429⟩⟩,⟨⟨Z296,Z3827,Z7591,Z296⟩,⟨(R u71 Z1167 71),(R Z5100 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1953,Z5525,Z1953,Z1953⟩,⟨(R u116 Z2640 116),Z6686,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u12 Z496 12),Z4264,Z7755,(R u12 Z496 12)⟩,⟨Z1370,(R (R Z5192 u84 84) u127 127),Z1370,Z1370⟩,⟨(R u121 Z2117 121),(R Z5671 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2955 121),Z6845,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4543 u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1584,(R Z5306 u127 127),Z1584,Z1584⟩,⟨(R u12 Z2255 12),Z5797,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3375,Z7018,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3653,Z7489,(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z996 u52 52),Z5024,(R Z996 u52 52),(R Z996 u52 52)⟩,⟨Z1820,(R Z5453 u127 127),Z1820,Z1820⟩,⟨Z2481,Z6402,Z2481,Z2481⟩⟩,⟨⟨(R u71 Z328 71),Z4055,Z7626,(R u71 Z328 71)⟩,⟨Z1205,(R (R Z5124 u84 84) u120 120),Z1205,Z1205⟩,⟨Z1975,Z5567,Z1975,Z1975⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u120 120),Z6754,(R (R u116 (R Z2714 u84 84) 116) u120 120),(R (R u116 (R Z2714 u84 84) 116) u120 120)⟩⟩,⟨⟨(R (R u12 (R Z569 u10 10) 12) u16 16),Z4323,Z7793,(R (R u12 (R Z569 u10 10) 12) u16 16)⟩,⟨Z1394,Z5215,Z1394,Z1394⟩,⟨(R u74 Z2171 74),(R Z5699 u120 120),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u57 Z3030 57),Z6865,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u1 Z817 1),Z4602,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1659,(R Z5349 u120 120),Z1659,Z1659⟩,⟨Z2280,(R Z5822 u127 127),Z2280,Z2280⟩,⟨Z3439,Z7212,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3707,Z7515,(R u12 Z155 12)⟩,⟨Z1082,(R Z5062 u84 84),Z1082,Z1082⟩,⟨(R u116 Z1852 116),Z5476,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6490,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4130 u84 84),Z7699,(R u71 Z364 71)⟩,⟨(R u121 Z1265 121),(R Z5143 u84 84),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u71 Z2013 71),Z5611,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R u117 Z2769 117) u125 125),Z6796,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨Z649,Z4375,Z7826,Z649⟩,⟨Z1421,Z5248,Z1421,Z1421⟩,⟨Z2217,(R Z5740 u120 120),Z2217,Z2217⟩,⟨(R u116 Z3117 116),Z6913,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z879,(R Z4663 u120 120),Z879,Z879⟩,⟨Z1723,Z5382,Z1723,Z1723⟩,⟨Z2325,(R Z5854 u120 120),Z2325,Z2325⟩,⟨Z3500,Z7244,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3547,Z7274,(R u1 Z18 1)⟩,⟨Z926,(R (R Z4726 u120 120) u127 127),Z926,Z926⟩,⟨Z1758,(R (R Z5416 u120 120) u127 127),Z1758,Z1758⟩,⟨Z2401,Z6006,Z2401,Z2401⟩⟩,⟨⟨Z267,Z3775,Z7548,Z267⟩,⟨(R u7 Z1137 7),(R Z5086 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u117 Z1914 117),(R Z5508 u127 127),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u116 Z2599 116),Z6602,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨(R u74 Z476 74),Z4215,Z7741,(R u74 Z476 74)⟩,⟨(R Z1336 u94 94),(R Z5173 u84 84),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2074,(R Z5650 u120 120),Z2074,Z2074⟩,⟨(R (R Z2901 u52 52) u54 54),Z6830,(R (R Z2901 u52 52) u54 54),(R (R Z2901 u52 52) u54 54)⟩⟩,⟨⟨(R u7 Z720 7),Z4487,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1553,(R Z5282 u120 120),Z1553,Z1553⟩,⟨Z2243,Z5777,Z2243,Z2243⟩,⟨Z3318,Z6988,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,Z7324,(R u65 Z34 65)⟩,⟨Z971,(R (R Z4920 u84 84) u127 127),Z971,Z971⟩,⟨Z1796,Z5434,Z1796,Z1796⟩,⟨Z2438,Z6350,Z2438,Z2438⟩⟩,⟨⟨(R u7 Z314 7),Z3840,Z7596,(R u7 Z314 7)⟩,⟨(R u71 Z1174 71),(R Z5108 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1957,Z5540,Z1957,Z1957⟩,⟨(R u116 Z2645 116),Z6719,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z519,Z4275,Z7760,Z519⟩,⟨Z1376,Z5197,Z1376,Z1376⟩,⟨(R u121 Z2125 121),Z5678,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2962 121),Z6851,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u80 Z794 80),Z4563,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1600,Z5314,Z1600,Z1600⟩,⟨Z2259,Z5802,Z2259,Z2259⟩,⟨Z3382,Z7175,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3665,Z7494,(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z1049 u53 53),Z5042,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1827,Z5459,Z1827,Z1827⟩,⟨(R u80 Z2487 80),Z6422,(R u80 Z2487 80),(R u80 Z2487 80)⟩⟩,⟨⟨(R u71 Z332 71),Z4079,Z7639,(R u71 Z332 71)⟩,⟨Z1210,(R Z5128 u84 84),Z1210,Z1210⟩,⟨(R u7 Z1984 7),(R Z5576 u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u116 (R Z2718 u84 84) 116) u120 120),Z6759,(R (R u116 (R Z2718 u84 84) 116) u120 120),(R (R u116 (R Z2718 u84 84) 116) u120 120)⟩⟩,⟨⟨Z602,Z4335,Z7800,Z602⟩,⟨Z1399,(R Z5221 u127 127),Z1399,Z1399⟩,⟨(R u74 Z2180 74),(R Z5707 u127 127),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R u57 Z3034 57),Z6875,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4611 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1675 1),Z5361,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2291 u76 76),(R Z5835 u120 120),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3446,Z7219,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3713,Z7519,(R u12 Z161 12)⟩,⟨Z1103,(R Z5066 u84 84),Z1103,Z1103⟩,⟨(R u116 Z1858 116),Z5481,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u121 Z2547 121),Z6506,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4154 u84 84),Z7707,(R u80 (R u71 Z368 71) 80)⟩,⟨(R u121 Z1274 121),(R Z5148 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u71 Z2021 71),(R Z5624 u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6800,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R (R (R Z674 u10 10) u16 16) u46 46),Z4396,Z7843,(R (R (R Z674 u10 10) u16 16) u46 46)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5257 u127 127),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2222,(R Z5750 u120 120),Z2222,Z2222⟩,⟨(R u126 Z3207 126),Z6928,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z895,(R Z4670 u127 127),Z895,Z895⟩,⟨Z1732,(R Z5387 u120 120),Z1732,Z1732⟩,⟨(R Z2342 u125 125),(R Z5862 u127 127),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3506,Z7250,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3566,Z7284,(R u65 Z22 65)⟩,⟨Z941,(R Z4730 u127 127),Z941,Z941⟩,⟨Z1762,Z5421,Z1762,Z1762⟩,⟨Z2407,Z6026,Z2407,Z2407⟩⟩,⟨⟨Z287,Z3782,Z7568,Z287⟩,⟨(R u7 Z1145 7),(R Z5090 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1928,Z5512,Z1928,Z1928⟩,⟨Z2613,Z6626,Z2613,Z2613⟩⟩,⟨⟨(R u74 Z486 74),Z4228,Z7745,(R u74 Z486 74)⟩,⟨Z1349,(R Z5178 u84 84),Z1349,Z1349⟩,⟨(R Z2081 u120 120),Z5654,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z2945 57),Z6834,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4502 u120 120),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1563,(R Z5291 u127 127),Z1563,Z1563⟩,⟨Z2247,(R Z5786 u120 120),Z2247,Z2247⟩,⟨Z3337,Z6996,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3635,Z7353,(R u1 Z39 1)⟩,⟨Z976,Z4964,Z976,Z976⟩,⟨Z1808,(R Z5440 u120 120),Z1808,Z1808⟩,⟨(R Z2450 u127 127),Z6366,(R Z2450 u127 127),(R Z2450 u127 127)⟩⟩,⟨⟨(R u71 Z319 71),Z3862,Z7607,(R u71 Z319 71)⟩,⟨Z1183,(R Z5115 u84 84),Z1183,Z1183⟩,⟨Z1963,Z5549,Z1963,Z1963⟩,⟨(R u116 Z2649 116),Z6723,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R Z541 u76 76),Z4286,Z7767,(R Z541 u76 76)⟩,⟨Z1386,(R Z5205 u120 120),Z1386,Z1386⟩,⟨Z2136,Z5685,Z2136,Z2136⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6856,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u80 Z804 80),(R Z4580 u120 120),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R Z1604 u127 127),Z5321,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2263,(R Z5808 u120 120),Z2263,Z2263⟩,⟨Z3388,Z7202,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3677,Z7498,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u117 Z1056 117),(R Z5050 u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1836,Z5465,Z1836,Z1836⟩,⟨(R u80 Z2495 80),Z6438,(R u80 Z2495 80),(R u80 Z2495 80)⟩⟩,⟨⟨(R u7 Z337 7),Z4095,Z7688,(R u7 Z337 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5132 u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u7 Z1992 7),(R Z5586 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u117 Z2752 117),Z6765,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z620,Z4344,Z7812,Z620⟩,⟨(R u12 Z1406 12),(R Z5234 u127 127),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨Z2196,Z5720,Z2196,Z2196⟩,⟨(R u121 Z3058 121),Z6903,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4619 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1695 65),Z5371,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2295,(R Z5840 u120 120),Z2295,Z2295⟩,⟨Z3452,Z7224,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3725,Z7526,(R Z190 u84 84)⟩,⟨Z1114,(R Z5071 u84 84),Z1114,Z1114⟩,⟨(R u116 Z1863 116),Z5489,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2560,Z6530,Z2560,Z2560⟩⟩,⟨⟨(R u1 Z398 1),(R Z4166 u84 84),Z7715,(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),(R (R Z5154 u84 84) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2041,Z5630,Z2041,Z2041⟩,⟨(R u126 Z2818 126),Z6807,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R (R (R (R Z678 u10 10) u16 16) u30 30) u46 46),Z4448,(R (R (R (R Z678 u10 10) u16 16) u30 30) u46 46),(R (R (R (R Z678 u10 10) u16 16) u30 30) u46 46)⟩,⟨(R (R Z1446 u76 76) u84 84),Z5262,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨Z2226,Z5754,Z2226,Z2226⟩,⟨Z3231,Z6954,Z3231,Z3231⟩⟩,⟨⟨Z908,Z4687,Z908,Z908⟩,⟨Z1741,(R Z5394 u120 120),Z1741,Z1741⟩,⟨(R Z2347 u125 125),(R (R Z5872 u120 120) u127 127),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3517,Z7256,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3572,Z7308,(R u65 Z26 65)⟩,⟨Z956,(R Z4909 u84 84),Z956,Z956⟩,⟨Z1768,Z5425,Z1768,Z1768⟩,⟨Z2415,Z6074,Z2415,Z2415⟩⟩,⟨⟨Z292,Z3789,Z7584,Z292⟩,⟨(R u71 Z1158 71),(R Z5095 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5518 u120 120),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2630,Z6650,Z2630,Z2630⟩⟩,⟨⟨(R (R u74 Z490 74) u76 76),Z4248,Z7750,(R (R u74 Z490 74) u76 76)⟩,⟨Z1364,(R (R Z5184 u84 84) u120 120),Z1364,Z1364⟩,⟨(R u57 Z2089 57),Z5663,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2949 121),Z6841,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z742 71),Z4515,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1578,(R Z5300 u120 120),Z1578,Z1578⟩,⟨(R u12 Z2251 12),(R Z5793 u120 120),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3357,Z7003,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3645,Z7367,(R u65 Z62 65)⟩,⟨Z984,Z5000,Z984,Z984⟩,⟨Z1816,Z5446,Z1816,Z1816⟩,⟨Z2454,Z6382,Z2454,Z2454⟩⟩,⟨⟨(R u71 Z324 71),Z3875,Z7614,(R u71 Z324 71)⟩,⟨Z1195,(R Z5119 u84 84),Z1195,Z1195⟩,⟨Z1971,(R Z5558 u127 127),Z1971,Z1971⟩,⟨(R u116 Z2695 116),Z6727,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u12 Z554 12),Z4308,Z7778,(R u12 Z554 12)⟩,⟨Z1390,Z5209,Z1390,Z1390⟩,⟨(R (R (R Z2162 u10 10) u46 46) u58 58),Z5691,(R (R (R Z2162 u10 10) u46 46) u58 58),(R (R (R Z2162 u10 10) u46 46) u58 58)⟩,⟨(R u57 Z3020 57),Z6860,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),Z4594,(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨(R u80 Z1638 80),(R Z5337 u120 120),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2273,(R Z5816 u127 127),Z2273,Z2273⟩,⟨Z3427,Z7206,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3691,Z7508,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1070,(R Z5057 u84 84),Z1070,Z1070⟩,⟨Z1845,(R Z5472 u127 127),Z1845,Z1845⟩,⟨(R u57 Z2509 57),Z6462,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4119 u127 127),Z7692,(R u7 Z344 7)⟩,⟨Z1235,(R Z5138 u84 84),Z1235,Z1235⟩,⟨(R u7 Z1997 7),Z5601,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u117 Z2761 117),Z6774,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z632,Z4364,Z7820,Z632⟩,⟨(R u12 Z1411 12),Z5242,(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨Z2212,Z5733,Z2212,Z2212⟩,⟨Z3071,Z6907,Z3071,Z3071⟩⟩,⟨⟨Z859,Z4650,Z859,Z859⟩,⟨(R u65 Z1703 65),Z5375,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5846 u127 127),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3489,Z7238,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3741,Z7533,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1123 u94 94),(R Z5076 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1893,Z5494,Z1893,Z1893⟩,⟨(R (R Z2584 u52 52) u58 58),Z6546,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R Z4180 u84 84) u120 120),Z7729,(R u74 (R u65 Z422 65) 74)⟩,⟨(R (R (R Z1311 u10 10) u30 30) u58 58),(R Z5158 u84 84),(R (R (R Z1311 u10 10) u30 30) u58 58),(R (R (R Z1311 u10 10) u30 30) u58 58)⟩,⟨Z2052,(R Z5635 u120 120),Z2052,Z2052⟩,⟨Z2842,Z6811,Z2842,Z2842⟩⟩,⟨⟨(R u74 Z685 74),(R Z4467 u127 127),(R u74 Z685 74),(R u74 Z685 74)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5271,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2234,Z5759,Z2234,Z2234⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6967,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R Z912 u84 84),(R Z4698 u120 120),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1749,Z5401,Z1749,Z1749⟩,⟨(R u126 Z2384 126),Z5974,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3527,Z7260,Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3534,Z7267,(R u1 Z11 1)⟩,⟨Z917,(R Z4722 u120 120),Z917,Z917⟩,⟨Z1755,(R Z5409 u120 120),Z1755,Z1755⟩,⟨(R u126 Z2393 126),Z5994,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3757,Z7542,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1129,(R Z5082 u84 84),Z1129,Z1129⟩,⟨(R u117 Z1903 117),(R Z5502 u127 127),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2593,Z6570,Z2593,Z2593⟩⟩,⟨⟨(R u65 Z431 65),Z4192,Z7737,(R u65 Z431 65)⟩,⟨(R u74 Z1317 74),(R (R Z5169 u84 84) u120 120),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2061,(R Z5642 u127 127),Z2061,Z2061⟩,⟨(R u117 Z2864 117),Z6824,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z705,Z4478,Z705,Z705⟩,⟨(R (R Z1496 u94 94) u125 125),Z5278,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2240,Z5772,Z2240,Z2240⟩,⟨(R u64 (R u62 Z3279 62) 64),Z6982,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3596,Z7316,(R u65 Z31 65)⟩,⟨(R Z967 u84 84),(R Z4916 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1789,Z5431,Z1789,Z1789⟩,⟨Z2431,Z6194,Z2431,Z2431⟩⟩,⟨⟨Z297,Z3830,Z7592,Z297⟩,⟨(R u71 Z1169 71),(R (R Z5101 u84 84) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1954,(R Z5529 u120 120),Z1954,Z1954⟩,⟨(R u116 Z2642 116),Z6698,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u12 Z499 12),Z4266,Z7756,(R u12 Z499 12)⟩,⟨Z1372,Z5193,Z1372,Z1372⟩,⟨(R u121 Z2119 121),Z5672,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2956 121),Z6847,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z751 71),Z4555,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1585,(R Z5310 u120 120),Z1585,Z1585⟩,⟨Z2256,(R Z5799 u120 120),Z2256,Z2256⟩,⟨Z3376,Z7026,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3656,Z7490,(R u65 Z67 65)⟩,⟨Z1023,Z5027,Z1023,Z1023⟩,⟨Z1822,Z5454,Z1822,Z1822⟩,⟨Z2482,Z6406,Z2482,Z2482⟩⟩,⟨⟨(R u71 Z329 71),Z4063,Z7627,(R u71 Z329 71)⟩,⟨Z1206,(R Z5125 u84 84),Z1206,Z1206⟩,⟨Z1976,(R Z5569 u120 120),Z1976,Z1976⟩,⟨(R (R u116 (R Z2715 u84 84) 116) u120 120),Z6755,(R (R u116 (R Z2715 u84 84) 116) u120 120),(R (R u116 (R Z2715 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u12 (R Z570 u10 10) 12),Z4330,Z7795,(R u12 (R Z570 u10 10) 12)⟩,⟨Z1396,Z5216,Z1396,Z1396⟩,⟨Z2173,(R Z5701 u127 127),Z2173,Z2173⟩,⟨(R u57 Z3031 57),Z6866,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u1 Z823 1),Z4604,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1663 1),Z5350,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2282,(R Z5825 u120 120),Z2282,Z2282⟩,⟨Z3441,Z7215,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3708,Z7516,(R u12 Z156 12)⟩,⟨Z1088,(R Z5063 u84 84),Z1088,Z1088⟩,⟨(R u116 Z1854 116),(R Z5478 u120 120),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u121 Z2541 121),Z6494,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4142 u84 84),Z7701,(R u80 (R u71 Z365 71) 80)⟩,⟨(R u121 Z1268 121),(R (R Z5145 u84 84) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u71 Z2016 71),(R Z5614 u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u117 Z2770 117) u125 125),Z6797,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨Z650,Z4380,Z7827,Z650⟩,⟨Z1424,Z5249,Z1424,Z1424⟩,⟨Z2219,(R Z5742 u127 127),Z2219,Z2219⟩,⟨(R Z3120 u128 128),Z6918,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z882,Z4666,Z882,Z882⟩,⟨Z1724,Z5383,Z1724,Z1724⟩,⟨Z2332,(R Z5856 u127 127),Z2332,Z2332⟩,⟨Z3501,Z7245,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3550,Z7275,(R u65 Z19 65)⟩,⟨Z932,(R (R Z4727 u120 120) u127 127),Z932,Z932⟩,⟨Z1759,(R Z5417 u127 127),Z1759,Z1759⟩,⟨Z2402,Z6010,Z2402,Z2402⟩⟩,⟨⟨Z268,Z3776,Z7556,Z268⟩,⟨(R u7 Z1139 7),(R (R Z5087 u84 84) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1919,Z5509,Z1919,Z1919⟩,⟨(R u116 Z2602 116),Z6610,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u74 Z483 74),Z4218,Z7742,(R u74 Z483 74)⟩,⟨Z1341,(R (R Z5175 u84 84) u120 120),Z1341,Z1341⟩,⟨(R Z2077 u120 120),(R (R Z5651 u120 120) u127 127),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z2939 57),Z6831,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z722 7),Z4490,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1554,Z5283,Z1554,Z1554⟩,⟨Z2244,(R Z5778 u127 127),Z2244,Z2244⟩,⟨Z3319,Z6992,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z35,Z3620,Z7337,Z35⟩,⟨Z972,(R Z4949 u120 120),Z972,Z972⟩,⟨Z1799,Z5436,Z1799,Z1799⟩,⟨Z2440,Z6354,Z2440,Z2440⟩⟩,⟨⟨(R u7 Z316 7),Z3854,Z7601,(R u7 Z316 7)⟩,⟨(R u71 Z1175 71),(R (R Z5112 u84 84) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1959,(R Z5541 u127 127),Z1959,Z1959⟩,⟨(R u116 Z2646 116),Z6720,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z535,Z4278,Z7762,Z535⟩,⟨Z1378,Z5198,Z1378,Z1378⟩,⟨(R u121 Z2126 121),(R Z5679 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2963 121),Z6852,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u80 Z798 80),Z4567,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R Z1601 u127 127),Z5315,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u12 Z2260 12),(R Z5804 u120 120),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3384,Z7178,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3670,Z7495,(R u65 Z71 65)⟩,⟨Z1051,(R Z5044 u120 120),Z1051,Z1051⟩,⟨Z1829,(R Z5461 u120 120),Z1829,Z1829⟩,⟨(R u80 Z2489 80),Z6426,(R u80 Z2489 80),(R u80 Z2489 80)⟩⟩,⟨⟨(R u71 Z333 71),Z4083,Z7649,(R u71 Z333 71)⟩,⟨Z1222,(R Z5129 u84 84),Z1222,Z1222⟩,⟨(R u7 Z1986 7),(R Z5580 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u117 Z2746 117),Z6760,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨Z605,Z4339,Z7804,Z605⟩,⟨(R u12 Z1400 12),Z5222,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2183,(R Z5714 u120 120),Z2183,Z2183⟩,⟨(R u121 Z3046 121),Z6877,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4612 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1689 65),(R Z5362 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2292 u76 76),(R (R Z5836 u120 120) u127 127),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3447,Z7220,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z164,Z3715,Z7522,Z164⟩,⟨Z1106,(R Z5067 u84 84),Z1106,Z1106⟩,⟨Z1859,(R Z5485 u120 120),Z1859,Z1859⟩,⟨(R u121 Z2548 121),Z6510,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4162 u84 84),Z7708,(R u80 (R u71 Z369 71) 80)⟩,⟨(R u121 Z1276 121),(R Z5149 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u71 Z2022 71),Z5625,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6801,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R (R (R (R Z675 u10 10) u16 16) u30 30) u46 46),(R Z4411 u120 120),(R (R (R (R Z675 u10 10) u16 16) u30 30) u46 46),(R (R (R (R Z675 u10 10) u16 16) u30 30) u46 46)⟩,⟨(R Z1442 u84 84),Z5258,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2223,(R (R Z5751 u120 120) u127 127),Z2223,Z2223⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z6948,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z897,(R Z4671 u127 127),Z897,Z897⟩,⟨Z1734,Z5388,Z1734,Z1734⟩,⟨(R Z2344 u125 125),(R Z5866 u120 120),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3509,Z7252,Z3509,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3568,Z7287,(R u65 Z23 65)⟩,⟨Z942,(R Z4731 u127 127),Z942,Z942⟩,⟨Z1763,Z5422,Z1763,Z1763⟩,⟨Z2408,Z6058,Z2408,Z2408⟩⟩,⟨⟨Z289,Z3783,Z7578,Z289⟩,⟨(R u7 Z1146 7),(R Z5091 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1931,Z5514,Z1931,Z1931⟩,⟨Z2625,Z6634,Z2625,Z2625⟩⟩,⟨⟨(R (R u74 Z487 74) u76 76),(R Z4243 u120 120),Z7747,(R (R u74 Z487 74) u76 76)⟩,⟨Z1353,(R (R Z5180 u84 84) u120 120),Z1353,Z1353⟩,⟨(R Z2082 u120 120),Z5656,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z2946 57),Z6835,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4503 u120 120),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1564,Z5292,Z1564,Z1564⟩,⟨Z2248,(R (R Z5787 u120 120) u127 127),Z2248,Z2248⟩,⟨Z3351,Z6997,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3641,Z7354,(R u1 Z41 1)⟩,⟨Z978,(R Z4965 u127 127),Z978,Z978⟩,⟨Z1813,Z5441,Z1813,Z1813⟩,⟨(R Z2451 u127 127),Z6370,(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨(R u71 Z320 71),Z3864,Z7608,(R u71 Z320 71)⟩,⟨Z1189,(R Z5116 u84 84),Z1189,Z1189⟩,⟨Z1966,(R Z5550 u127 127),Z1966,Z1966⟩,⟨Z2655,Z6724,Z2655,Z2655⟩⟩,⟨⟨(R Z543 u76 76),Z4292,Z7769,(R Z543 u76 76)⟩,⟨Z1387,Z5206,Z1387,Z1387⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5686 u127 127),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6857,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),Z4584,(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨(R Z1605 u127 127),(R Z5324 u120 120),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2269,(R Z5810 u127 127),Z2269,Z2269⟩,⟨Z3390,Z7203,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3679,Z7503,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u117 Z1058 117),(R Z5054 u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1839 u52 52),Z5468,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u80 Z2498 80),Z6446,(R u80 Z2498 80),(R u80 Z2498 80)⟩⟩,⟨⟨(R u7 Z338 7),Z4099,Z7689,(R u7 Z338 7)⟩,⟨(R Z1232 u120 120),(R (R Z5135 u84 84) u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u7 Z1993 7),Z5592,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u117 Z2755 117),Z6769,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨Z621,Z4346,Z7814,Z621⟩,⟨(R u12 Z1408 12),Z5238,(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨Z2198,(R Z5722 u120 120),Z2198,Z2198⟩,⟨(R u121 Z3059 121),Z6904,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z853 65),Z4623,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1698 65),(R Z5372 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2308,Z5841,Z2308,Z2308⟩,⟨Z3454,Z7227,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3733,Z7527,(R (R Z192 u76 76) u84 84)⟩,⟨Z1115,(R (R Z5072 u84 84) u127 127),Z1115,Z1115⟩,⟨(R u116 Z1864 116),(R Z5491 u120 120),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2570,Z6534,Z2570,Z2570⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z4168 u84 84),Z7717,(R u74 (R u65 Z415 65) 74)⟩,⟨Z1282,(R Z5155 u84 84),Z1282,Z1282⟩,⟨Z2042,(R Z5631 u127 127),Z2042,Z2042⟩,⟨Z2825,Z6808,Z2825,Z2825⟩⟩,⟨⟨(R u80 (R u74 Z679 74) 80),(R Z4458 u120 120),(R u80 (R u74 Z679 74) 80),(R u80 (R u74 Z679 74) 80)⟩,⟨Z1447,(R Z5265 u120 120),Z1447,Z1447⟩,⟨Z2228,Z5755,Z2228,Z2228⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6955,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z909,Z4688,Z909,Z909⟩,⟨Z1743,(R Z5396 u127 127),Z1743,Z1743⟩,⟨(R u126 Z2377 126),Z5954,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3519,Z7257,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3574,Z7309,(R u65 Z27 65)⟩,⟨Z958,(R Z4912 u84 84),Z958,Z958⟩,⟨Z1771,Z5426,Z1771,Z1771⟩,⟨Z2423,Z6082,Z2423,Z2423⟩⟩,⟨⟨Z293,Z3792,Z7588,Z293⟩,⟨(R u71 Z1161 71),(R Z5096 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5519,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2632,Z6654,Z2632,Z2632⟩⟩,⟨⟨(R u74 Z491 74),(R Z4251 u127 127),Z7751,(R u74 Z491 74)⟩,⟨Z1365,(R (R Z5186 u84 84) u127 127),Z1365,Z1365⟩,⟨(R u57 Z2095 57),Z5665,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2951 121),Z6842,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z745 71),Z4519,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1580,Z5301,Z1580,Z1580⟩,⟨(R u12 Z2252 12),Z5794,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3359,Z7009,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3647,Z7370,(R u74 (R u65 Z63 65) 74)⟩,⟨Z987,(R Z5001 u127 127),Z987,Z987⟩,⟨Z1817,Z5447,Z1817,Z1817⟩,⟨Z2459,Z6386,Z2459,Z2459⟩⟩,⟨⟨(R u71 Z325 71),Z3881,Z7615,(R u71 Z325 71)⟩,⟨Z1197,(R Z5120 u84 84),Z1197,Z1197⟩,⟨Z1972,(R Z5563 u120 120),Z1972,Z1972⟩,⟨(R u116 Z2700 116),Z6750,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u12 Z555 12),(R Z4311 u127 127),Z7779,(R u12 Z555 12)⟩,⟨Z1391,Z5211,Z1391,Z1391⟩,⟨Z2164,(R Z5692 u127 127),Z2164,Z2164⟩,⟨(R u57 Z3021 57),Z6862,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),Z4595,(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨(R u80 Z1640 80),Z5345,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2274,Z5817,Z2274,Z2274⟩,⟨Z3433,Z7207,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3692,Z7512,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1076,(R Z5058 u84 84),Z1076,Z1076⟩,⟨Z1846,Z5473,Z1846,Z1846⟩,⟨(R u57 Z2521 57),Z6466,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4124 u84 84),Z7693,(R u71 Z361 71)⟩,⟨(R u57 Z1239 57),(R Z5140 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2007 71),Z5602,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u117 Z2764 117),Z6793,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z635,(R Z4366 u127 127),Z7822,Z635⟩,⟨(R u12 Z1413 12),(R Z5244 u120 120),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨Z2213,(R Z5735 u120 120),Z2213,Z2213⟩,⟨(R (R Z3095 u52 52) u58 58),Z6909,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨Z864,Z4651,Z864,Z864⟩,⟨(R u65 Z1704 65),(R Z5379 u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5850 u120 120),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3491,Z7240,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3752,Z7535,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1124 u94 94),(R Z5078 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z1894 u53 53),(R Z5496 u120 120),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6550,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4182 u84 84),Z7733,(R u65 Z424 65)⟩,⟨(R (R Z1312 u10 10) u58 58),(R (R Z5162 u84 84) u120 120),(R (R Z1312 u10 10) u58 58),(R (R Z1312 u10 10) u58 58)⟩,⟨Z2053,(R Z5637 u127 127),Z2053,Z2053⟩,⟨(R Z2848 u53 53),Z6813,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z687,Z4470,Z687,Z687⟩,⟨Z1485,(R Z5274 u120 120),Z1485,Z1485⟩,⟨Z2236,(R Z5760 u127 127),Z2236,Z2236⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6973,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R Z913 u84 84),(R Z4699 u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1750,(R Z5402 u127 127),Z1750,Z1750⟩,⟨(R u126 Z2386 126),Z5978,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3528,Z7261,Z3528,Z3528⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36674 ok36674)
