import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1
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
private def s37836 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 918828887084204043) (lf 155659) (lf 155659)) (node (lf 57727112241161) (lf 6862999535715749363752) (lf 57727112241161) (lf 57727112241161)) (node (lf 6375989319) (lf 9150548943038434689100) (lf 6375989319) (lf 6375989319)) (node (lf 1630363545428901930) (lf 7010528441314304147476) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 3288473609) (lf 8264843990133075312664) (lf 3288473609) (lf 3288473609)) (node (lf 4228243495) (lf 8633886968994110799916) (lf 4228243495) (lf 4228243495)) (node (lf 135804250415303) (lf 8634085152666482901082) (lf 135804250415303) (lf 135804250415303)) (node (lf 991351) (lf 7010528447911373914144) (lf 991351) (lf 991351))) (node (node (lf 88520954929301) (lf 8412670144302153367576) (lf 88520954929301) (lf 88520954929301)) (node (lf 1107986125593821334) (lf 7896125296833490157620) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 630813) (lf 6493992579054663139336) (lf 630813) (lf 630813)) (node (lf 3178789) (lf 8191246172719034187814) (lf 3178789) (lf 3178789))) (node (node (lf 2214830105) (lf 9150395794262824747036) (lf 2214830105) (lf 2214830105)) (node (lf 127008023109831) (lf 8486457137089800208438) (lf 127008023109831) (lf 127008023109831)) (node (lf 127558718357668) (lf 8781325796003048243212) (lf 127558718357668) (lf 127558718357668)) (node (lf 3457383) (lf 8560226106682844512324) (lf 3457383) (lf 3457383)))) (node (node (node (lf 882795696851353736) (lf 837769590141796363) (lf 882795696851353736) (lf 882795696851353736)) (node (lf 128104984289445) (lf 8264961092519480180776) (lf 128104984289445) (lf 128104984289445)) (node (lf 6510223437) (lf 8855491109851092566092) (lf 6510223437) (lf 6510223437)) (node (lf 7449960551) (lf 8560027923010472411158) (lf 7449960551) (lf 7449960551))) (node (node (lf 1812127763) (lf 8855193843688383250456) (lf 1812127763) (lf 1812127763)) (node (lf 62125695672361) (lf 8043699245025388494892) (lf 62125695672361) (lf 62125695672361)) (node (lf 53332287348761) (lf 8634112177562782056544) (lf 53332287348761) (lf 53332287348761)) (node (lf 2039929) (lf 7305793446681575456800) (lf 2039929) (lf 2039929))) (node (node (lf 50031738740763) (lf 8855419023669752184856) (lf 50031738740763) (lf 50031738740763)) (node (lf 991257) (lf 8043744285419708792884) (lf 991257) (lf 991257)) (node (lf 1008928926708973774) (lf 7305703361494888349704) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3178801) (lf 8781541985277836836906) (lf 3178801) (lf 3178801))) (node (node (lf 1008894837687255184) (lf 7822338307344378200092) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 5973352517) (lf 9150566945342316298294) (lf 5973352517) (lf 5973352517)) (node (lf 127008828350631) (lf 8191075021639542636556) (lf 127008828350631) (lf 127008828350631)) (node (lf 3506545) (lf 8781623070961850581072) (lf 3506545) (lf 3506545)))) (node (node (node (lf 9887652997286160605194) (lf 1008918473160097803) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 129205167038635) (lf 8412670153098246389800) (lf 129205167038635) (lf 129205167038635)) (node (lf 1080987069898670224) (lf 8412724220483030745172) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 62129856913457) (lf 8560262110191096102934) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 954862087519273109) (lf 8264952076524132401176) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1080961229026295952) (lf 8486484153190006341676) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 123709622509721) (lf 6051162634893771505672) (lf 123709622509721) (lf 123709622509721)) (node (lf 3219847) (lf 8560036937906308562980) (lf 3219847) (lf 3219847))) (node (node (lf 88521223397525) (lf 9150666008041444212760) (lf 88521223397525) (lf 88521223397525)) (node (lf 4228341815) (lf 8855446060660679245876) (lf 4228341815) (lf 4228341815)) (node (lf 123710025179345) (lf 7674737322161552801800) (lf 123710025179345) (lf 123710025179345)) (node (lf 3547567) (lf 8560181059691454447664) (lf 3547567) (lf 3547567))) (node (node (lf 125906229469349) (lf 8265105201110486532124) (lf 125906229469349) (lf 125906229469349)) (node (lf 129206509478091) (lf 7896125300132025040954) (lf 129206509478091) (lf 129206509478091)) (node (lf 8121032807) (lf 7674701295563557027852) (lf 8121032807) (lf 8121032807)) (lf 3359103))) (node (node (node (lf 385055) (lf 1080987063388209163) (lf 385055) (lf 385055)) (node (lf 97318390292645) (lf 8855446054063609479208) (lf 97318390292645) (lf 97318390292645)) (node (lf 972894631594852500) (lf 8486484176279750525014) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 132506789224625) (lf 8191147086930162090010) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1677910037) (lf 9150404799263056248856) (lf 1677910037) (lf 1677910037)) (node (lf 12148162724) (lf 7896026217641687826484) (lf 12148162724) (lf 12148162724)) (node (lf 122610245066907) (lf 8191029983444245594120) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244303) (lf 8191291207615796346916) (lf 3244303) (lf 3244303))) (node (node (lf 6375596059) (lf 8264916049926136627228) (lf 6375596059) (lf 6375596059)) (node (lf 175926021586976) (lf 8412553067204515938358) (lf 175926021586976) (lf 175926021586976)) (node (lf 15504023779) (lf 6051198665889813790732) (lf 15504023779) (lf 15504023779)) (node (lf 3391835) (lf 8560181067388035842110) (lf 3391835) (lf 3391835))) (node (node (lf 127005875314855) (lf 8634103132980131954716) (lf 127005875314855) (lf 127005875314855)) (node (lf 114912724082829) (lf 9150620990736868098106) (lf 114912724082829) (lf 114912724082829)) (node (lf 136905372803303) (lf 8560226075896518934540) (lf 136905372803303) (lf 136905372803303)) (lf 918820090991050763)))) (node (node (node (node (lf 548883) (lf 1035922479140667403) (lf 548883) (lf 548883)) (node (lf 2751766537) (lf 8043591156435308150824) (lf 2751766537) (lf 2751766537)) (node (lf 14027448519) (lf 8855419052257054507084) (lf 14027448519) (lf 14027448519)) (node (lf 129207851638955) (lf 7969885233938512265236) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 5436219409) (lf 9150287705672744402968) (lf 5436219409) (lf 5436219409)) (node (lf 11879702695) (lf 7822239236948668891180) (lf 11879702695) (lf 11879702695)) (node (lf 9076798002144061571270) (lf 8634103167064992415834) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 974951) (lf 7674638256163890004000) (lf 974951) (lf 974951))) (node (node (lf 119307280507017) (lf 9150539907251877609496) (lf 119307280507017) (lf 119307280507017)) (node (lf 3691421721) (lf 8486421107193269551156) (lf 3691421721) (lf 3691421721)) (node (lf 53332690034719) (lf 7969732104954111623176) (lf 53332690034719) (lf 53332690034719)) (node (lf 3227943) (lf 8560262118987189125158) (lf 3227943) (lf 3227943))) (node (node (lf 87046200935750735069642768) (lf 7896026204447548293148) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 126458200178887) (lf 8043744286519220420662) (lf 126458200178887) (lf 126458200178887)) (node (lf 57731273252903) (lf 6272586616372495335436) (lf 57731273252903) (lf 57731273252903)) (node (lf 3441003) (lf 8191291226307494019142) (lf 3441003) (lf 3441003)))) (node (node (node (lf 581639) (lf 1008906378532012043) (lf 581639) (lf 581639)) (node (lf 1044931881915957412) (lf 9150404808059149271080) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 7583965201) (lf 8265105231896812109908) (lf 7583965201) (lf 7583965201)) (node (lf 132507192090831) (lf 7969786155846221561878) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 46732801155093) (lf 7822194189957278826520) (lf 46732801155093) (lf 46732801155093)) (node (lf 91882494582086001678942224) (lf 8043735273822407524396) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6510288981) (lf 9150639026026098540640) (lf 6510288981) (lf 6510288981)) (node (lf 16712016089) (lf 7969885240535582031904) (lf 16712016089) (lf 16712016089))) (node (node (lf 120407194837147) (lf 8634085116382599184408) (lf 120407194837147) (lf 120407194837147)) (node (lf 1414164371814629418) (lf 8634040095779488186420) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1008928926440472734) (lf 7231979435594699227144) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3473717) (lf 7453340386469849055280) (lf 3473717) (lf 3473717))) (node (node (lf 1351717) (lf 8486421093999130017820) (lf 1351717) (lf 1351717)) (node (lf 5973254153) (lf 8855446061760190873654) (lf 5973254153) (lf 5973254153)) (node (lf 8781695141208057757862) (lf 6272640659568023879692) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3424627))) (node (node (node (lf 95118293082253) (lf 1117009263874179079) (lf 95118293082253) (lf 95118293082253)) (node (lf 1053944579064430763) (lf 9150539916047970631720) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 6107619411) (lf 9150593983432754987092) (lf 6107619411) (lf 6107619411)) (node (lf 1657386792662138928) (lf 6272613645666841002010) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 84022336846697872777953286) (lf 8855247886883911794712) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3959857203) (lf 8412724198492798189612) (lf 3959857203) (lf 3959857203)) (node (lf 136903762026649) (lf 8190984947447971807240) (lf 136903762026649) (lf 136903762026649)) (node (lf 3482023) (lf 7969786163542802956324) (lf 3482023) (lf 3482023))) (node (node (lf 720662262378037388) (lf 7527028272577902870556) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 105015911309487) (lf 8855464075059188760628) (lf 105015911309487) (lf 105015911309487)) (node (lf 123710025113761) (lf 8781541966586139164680) (lf 123710025113761) (lf 123710025113761)) (node (lf 3342663) (lf 8781587024572645507120) (lf 3342663) (lf 3342663))) (node (node (lf 15369347237) (lf 8265123215508996046876) (lf 15369347237) (lf 15369347237)) (node (lf 128656686547147) (lf 8265096210403906191418) (lf 128656686547147) (lf 128656686547147)) (node (lf 7584161893) (lf 7674728317161321299980) (lf 7584161893) (lf 7584161893)) (lf 3473791))) (node (node (node (lf 1302673) (lf 1053968763756265483) (lf 1302673) (lf 1302673)) (node (lf 96768634470564) (lf 9150611973642008690728) (lf 96768634470564) (lf 96768634470564)) (node (lf 52232775721043) (lf 8412724221582542372950) (lf 52232775721043) (lf 52232775721043)) (node (lf 974899) (lf 7969930273233320935450) (lf 974899) (lf 974899))) (node (node (lf 1677910025) (lf 8855274908481676066840) (lf 1677910025) (lf 1677910025)) (node (lf 1499191) (lf 8486322028001467220020) (lf 1499191) (lf 1499191)) (node (lf 122060489244826) (lf 6051252706886319079432) (lf 122060489244826) (lf 122060489244826)) (node (lf 3162391) (lf 8560289139485441769508) (lf 3162391) (lf 3162391))) (node (node (lf 10805829787) (lf 8855211860285916020764) (lf 10805829787) (lf 10805829787)) (node (lf 1613893) (lf 9150422830154240180278) (lf 1613893) (lf 1613893)) (node (lf 55531981545509) (lf 7010429357724455305228) (lf 55531981545509) (lf 55531981545509)) (node (lf 3408225) (lf 8560226103384309628990) (lf 3408225) (lf 3408225))) (node (node (lf 1035927981531660455) (lf 9150620974244193681436) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 936861435992506508) (lf 7896161338824648720460) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 132506789388457) (lf 8560289126291302236172) (lf 132506789388457) (lf 132506789388457)) (lf 1116978477548142599)))) (node (node (node (node (lf 1351817) (lf 819754091852234763) (lf 1351817) (lf 1351817)) (node (lf 7046832169) (lf 8633886966795087544360) (lf 7046832169) (lf 7046832169)) (node (lf 14966972619) (lf 8634085144969901506636) (lf 14966972619) (lf 14966972619)) (node (lf 129207784521898) (lf 8560262109091584475156) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 10805715081) (lf 7527028270378879615000) (lf 10805715081) (lf 10805715081)) (node (lf 12819226795) (lf 8412535047308448284716) (lf 12819226795) (lf 12819226795)) (node (lf 9076798002144061472918) (lf 9150621008329054142554) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986798647) (lf 8781442900588476366880) (lf 7986798647) (lf 7986798647))) (node (node (lf 720660063086346376) (lf 8486466127796380549144) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 991287) (lf 7896161325630509187124) (lf 991287) (lf 991287)) (node (lf 105784551419033653416149022) (lf 7231871349203642138632) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195179) (lf 7969786166841337839658) (lf 3195179) (lf 3195179))) (node (node (lf 88521223381137) (lf 8486322014807327686684) (lf 88521223381137) (lf 88521223381137)) (node (lf 7047012421) (lf 8634040096878999814198) (lf 7047012421) (lf 7047012421)) (node (lf 108203214755541699262988326) (lf 7674539165976971395084) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3285391) (lf 8560262136579375169606) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11342651529) (lf 918836583665713163) (lf 11342651529) (lf 11342651529)) (node (lf 1044931881915941000) (lf 7822338313941447966760) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 132506252353741) (lf 8855401042256591503444) (lf 132506252353741) (lf 132506252353741)) (node (lf 131407411994799) (lf 7305793441184017317910) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 117108525703317) (lf 8855211858086892765208) (lf 117108525703317) (lf 117108525703317)) (node (lf 97318390276241) (lf 8634031084182186917932) (lf 97318390276241) (lf 97318390276241)) (node (lf 66526426865689) (lf 9150639028225121796196) (lf 66526426865689) (lf 66526426865689)) (node (lf 210014640652350) (lf 8560226086891635212320) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 119857371906203) (lf 8634103130781108699160) (lf 119857371906203) (lf 119857371906203)) (node (lf 105015911276715) (lf 8412697181293080428596) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510338129) (lf 8191210127429340741640) (lf 6510338129) (lf 6510338129)) (node (lf 3440955) (lf 7305793455477668479024) (lf 3440955) (lf 3440955))) (node (node (lf 55528894341157) (lf 7896161312436369653788) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047094281) (lf 8855464076158700388406) (lf 7047094281) (lf 7047094281)) (node (lf 1908841) (lf 7969759128750899150860) (lf 1908841) (lf 1908841)) (lf 3408249))) (node (node (node (lf 13758603405) (lf 1117010363385823243) (lf 13758603405) (lf 13758603405)) (node (lf 26941055131685) (lf 9150548923247225389096) (lf 26941055131685) (lf 26941055131685)) (node (lf 1744981) (lf 8634112170965712289876) (lf 1744981) (lf 1744981)) (node (lf 16175194345) (lf 7010528444612839030810) (lf 16175194345) (lf 16175194345))) (node (node (lf 100615985504407) (lf 7822239225953552613400) (lf 100615985504407) (lf 100615985504407)) (node (lf 12550856883) (lf 9150593961442522431532) (lf 12550856883) (lf 12550856883)) (node (lf 1117012018962530456) (lf 7010429355525432049672) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 3227913) (lf 7305793448880598712356) (lf 3227913) (lf 3227913))) (node (node (lf 87971467526284) (lf 8412471988117571960860) (lf 87971467526284) (lf 87971467526284)) (node (lf 105015844192414) (lf 9150620987438333214772) (lf 105015844192414) (lf 105015844192414)) (node (lf 15101272225) (lf 8781587002582412951560) (lf 15101272225) (lf 15101272225)) (node (lf 3490125) (lf 8781650074967428808752) (lf 3490125) (lf 3490125))) (node (node (lf 56628540153895) (lf 8855419025868775440412) (lf 56628540153895) (lf 56628540153895)) (node (lf 1679437) (lf 8265105217603160948794) (lf 1679437) (lf 1679437)) (node (lf 7047258153) (lf 7969885229540465754124) (lf 7047258153) (lf 7047258153)) (lf 774702701744422923))) (node (node (node (lf 1695903) (lf 1117024657037197323) (lf 1695903) (lf 1695903)) (node (lf 1433647) (lf 9150666016837537234984) (lf 1433647) (lf 1433647)) (node (lf 52232641372183) (lf 9150593984532266614870) (lf 52232641372183) (lf 52232641372183)) (node (lf 1666396739890462770) (lf 8191327230915257237530) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 2214797333) (lf 8265060162915189489688) (lf 2214797333) (lf 2214797333)) (node (lf 34638307581975) (lf 7822257255745224917044) (lf 34638307581975) (lf 34638307581975)) (node (lf 745557) (lf 7231844327605877866504) (lf 745557) (lf 745557)) (node (lf 3293463) (lf 7969849215037097885734) (lf 3293463) (lf 3293463))) (node (node (lf 10671579287) (lf 7822230220953321111580) (lf 10671579287) (lf 10671579287)) (node (lf 125908377247941) (lf 8265060179407863906358) (lf 125908377247941) (lf 125908377247941)) (node (lf 1603336999258325028) (lf 7674512144379207122956) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3391845) (lf 8781695118660283990078) (lf 3391845) (lf 3391845))) (node (node (lf 2751782949) (lf 6641602578033813061672) (lf 2751782949) (lf 2751782949)) (node (lf 1695823) (lf 8486457149184428113996) (lf 1695823) (lf 1695823)) (node (lf 1080992019110461608) (lf 6051225691885624573972) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 819747494782369803)))) (node (node (node (node (lf 1613965) (lf 1053941275965161479) (lf 1613965) (lf 1613965)) (node (lf 97318121824393) (lf 7527091329569755938856) (lf 97318121824393) (lf 97318121824393)) (node (lf 16040845519) (lf 8634103159368411021388) (lf 16040845519) (lf 16040845519)) (node (lf 7584211051) (lf 7231844335302459260950) (lf 7584211051) (lf 7584211051))) (node (node (lf 14027071633) (lf 8264898033328603856920) (lf 14027071633) (lf 14027071633)) (node (lf 16040583343) (lf 7822257251347178405932) (lf 16040583343) (lf 16040583343)) (node (lf 5973401685) (lf 8486529217773582450784) (lf 5973401685) (lf 5973401685)) (node (lf 16712130743) (lf 7674701306558673305632) (lf 16712130743) (lf 16712130743))) (node (node (lf 972865490711134344) (lf 8265123213309972791320) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 8120606761) (lf 8486457135990288580660) (lf 8120606761) (lf 8120606761)) (node (lf 123710025162959) (lf 8191102041038283653128) (lf 123710025162959) (lf 123710025162959)) (node (lf 3440941) (lf 7674701312056231444522) (lf 3440941) (lf 3440941))) (node (node (lf 725166411895472272) (lf 7822257242551085383708) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 5436399625) (lf 8412697182392592056374) (lf 5436399625) (lf 5436399625)) (node (lf 131407277777095) (lf 6125039685380314759180) (lf 131407277777095) (lf 131407277777095)) (node (lf 3408241) (lf 8781695123058330501190) (lf 3408241) (lf 3408241)))) (node (node (node (lf 221195) (lf 1053944574500093963) (lf 221195) (lf 221195)) (node (lf 90068884478223274941366282) (lf 9150503887250951602216) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1080987069898670284) (lf 8486484175180238897236) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1080995317645164718) (lf 7969885235038023893014) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 12147990677) (lf 7527082313574408159256) (lf 12147990677) (lf 12147990677)) (node (lf 797232803100295312) (lf 8265105209906579554348) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 8120901657) (lf 9150666053121420951658) (lf 8120901657) (lf 8120901657)) (node (lf 2040033) (lf 8781623044573571514400) (lf 2040033) (lf 2040033))) (node (node (lf 18143888236557) (lf 8855473066865280729112) (lf 18143888236557) (lf 18143888236557)) (node (lf 104466155454618) (lf 9150566944242804670516) (lf 104466155454618) (lf 104466155454618)) (node (lf 53332689952801) (lf 7969876220142187741192) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375425) (lf 8560172052492199690288) (lf 3375425) (lf 3375425))) (node (node (lf 99517413531813) (lf 8486457122796149047324) (lf 99517413531813) (lf 99517413531813)) (node (lf 58829979623499) (lf 9150620988537844842550) (lf 58829979623499) (lf 58829979623499)) (node (lf 57731273498665) (lf 7969786150348663422988) (lf 57731273498665) (lf 57731273498665)) (lf 3539321))) (node (node (node (lf 385041) (lf 1117012562409111563) (lf 385041) (lf 385041)) (node (lf 1351106279510458404) (lf 9150566937645734903848) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 119311307530437) (lf 9150639019429028773972) (lf 119311307530437) (lf 119311307530437)) (node (lf 16175194289) (lf 8560054946807259938842) (lf 16175194289) (lf 16175194289))) (node (node (lf 117659959230615) (lf 8412535036313332006936) (lf 117659959230615) (lf 117659959230615)) (node (lf 3557187605) (lf 9150666019036560490540) (lf 3557187605) (lf 3557187605)) (node (lf 6376087627) (lf 7231799291609604079624) (lf 6376087627) (lf 6376087627)) (node (lf 3195149) (lf 7674737337554715590692) (lf 3195149) (lf 3195149))) (node (node (lf 4228128799) (lf 6641602571436743295004) (lf 4228128799) (lf 4228128799)) (node (lf 516145) (lf 7527109351664846848054) (lf 516145) (lf 516145)) (node (lf 6913040483) (lf 8781695088973470040072) (lf 6913040483) (lf 6913040483)) (node (lf 3359063) (lf 7969876249829001691198) (lf 3359063) (lf 3359063))) (node (node (lf 88859811120685952419553286) (lf 8634085118581622439964) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535388872717) (lf 8486511182484352008250) (lf 44535388872717) (lf 44535388872717)) (node (lf 108807751488355205487820840) (lf 8191264172823892541452) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 1116976278524854283))) (node (node (node (lf 1140957193) (lf 6715317487938654404632) (lf 1140957193) (lf 1140957193)) (node (lf 7449485359) (lf 7896017206044386557996) (lf 7449485359) (lf 7449485359)) (node (lf 103367511432038939215052822) (lf 9150639020528540401750) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1859795) (lf 8191093047033168429088) (lf 1859795) (lf 1859795))) (node (node (lf 2214797321) (lf 9150503878454858579992) (lf 2214797321) (lf 2214797321)) (node (lf 135802505322647) (lf 8486340042399976734772) (lf 135802505322647) (lf 135802505322647)) (node (lf 794701) (lf 8191075019440519381000) (lf 794701) (lf 794701)) (node (lf 3490077) (lf 7305793449980110340134) (lf 3490077) (lf 3490077))) (node (node (lf 14966579351) (lf 8412526031313100505116) (lf 14966579351) (lf 14966579351)) (node (lf 125358554316997) (lf 7896161326730020814902) (lf 125358554316997) (lf 125358554316997)) (node (lf 127558718603460) (lf 8781316788803793485836) (lf 127558718603460) (lf 127558718603460)) (node (lf 3539301) (lf 8560181070686570725444) (lf 3539301) (lf 3539301))) (node (node (lf 26940786663433) (lf 8264916056523206393896) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449747535) (lf 8043744298613848326220) (lf 7449747535) (lf 7449747535)) (node (lf 1925227) (lf 7674566191972782178324) (lf 1925227) (lf 1925227)) (lf 1116985074618007563))))) (node (node (node (node (node (lf 286731) (lf 963864884028997643) (lf 286731) (lf 286731)) (node (lf 3288670245) (lf 7527082322370501181480) (lf 3288670245) (lf 3288670245)) (node (lf 7449731143) (lf 8265123241897275113548) (lf 7449731143) (lf 7449731143)) (node (lf 1630361895557480490) (lf 7969849205141493235732) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 5435957257) (lf 8412417942723020161048) (lf 5435957257) (lf 5435957257)) (node (lf 7449468967) (lf 8855247897879028072492) (lf 7449468967) (lf 7449468967)) (node (lf 119311441649815) (lf 8855446081551400173658) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147495) (lf 7010555469509138186272) (lf 8121147495) (lf 8121147495))) (node (node (lf 119307280507029) (lf 8486457120597125791768) (lf 119307280507029) (lf 119307280507029)) (node (lf 1107989974220062870) (lf 8043699249423435006004) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1826911) (lf 7231862342004387381256) (lf 1826911) (lf 1826911)) (node (lf 3195173) (lf 7969930279830390702118) (lf 3195173) (lf 3195173))) (node (node (lf 6509830173) (lf 6863008536317934354460) (lf 6509830173) (lf 6509830173)) (node (lf 14362984647) (lf 8634031089679745056822) (lf 14362984647) (lf 14362984647)) (node (lf 1892455) (lf 5903651734897633214476) (lf 1892455) (lf 1892455)) (node (lf 3342697) (lf 8191327254005001420868) (lf 3342697) (lf 3342697)))) (node (node (node (lf 73735) (lf 954863182198259723) (lf 73735) (lf 73735)) (node (lf 128104447385737) (lf 8412535045109425029160) (lf 128104447385737) (lf 128104447385737)) (node (lf 7583965261) (lf 9150639015030982262860) (lf 7583965261) (lf 7583965261)) (node (lf 7449960527) (lf 7305658333195195957270) (lf 7449960527) (lf 7449960527))) (node (node (lf 1220629) (lf 9150341748868272947224) (lf 1220629) (lf 1220629)) (node (lf 7583703085) (lf 8265060173910305767468) (lf 7583703085) (lf 7583703085)) (node (lf 8120901719) (lf 8855473106447699329120) (lf 8120901719) (lf 8120901719)) (node (lf 1693419988264484952) (lf 7674728328156437577760) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 85232590831888008332066826) (lf 9150566928849641881624) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11511308763640348606488) (lf 8265105214304626065460) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 8265145767599913156766) (lf 7674638242969750470664) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3375413) (lf 8560262121186212380714) (lf 3375413) (lf 3375413))) (node (node (lf 2617548835) (lf 7896125283639350624284) (lf 2617548835) (lf 2617548835)) (node (lf 7047094341) (lf 8412724203990356328502) (lf 7047094341) (lf 7047094341)) (node (lf 131407143297191) (lf 8781370831999322030092) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539313) (lf 8560289163674697580624) (lf 3539313) (lf 3539313)))) (node (node (node (lf 9887797112474236461066) (lf 1035940071326973963) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 129205167055019) (lf 8486457129393218813992) (lf 129205167055019) (lf 129205167055019)) (node (lf 1080987069898653840) (lf 8486511196778003169364) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 62129856716849) (lf 8781623039076013375510) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1237015) (lf 8412526029114077249560) (lf 1237015) (lf 1237015)) (node (lf 1080961228892078224) (lf 8634058105779951190060) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 136903762043033) (lf 6272523563778688778248) (lf 136903762043033) (lf 136903762043033)) (node (lf 3252619) (lf 7969759141945038684196) (lf 3252619) (lf 3252619))) (node (node (lf 88521223397517) (lf 6346436651858344083484) (lf 88521223397517) (lf 88521223397517)) (node (lf 516155) (lf 9150593965840568942644) (lf 516155) (lf 516155)) (node (lf 15101321433) (lf 7969885227341442498568) (lf 15101321433) (lf 15101321433)) (node (lf 3227975) (lf 8781541988576371720240) (lf 3227975) (lf 3227975))) (node (node (lf 15369314469) (lf 8634040082585348653084) (lf 15369314469) (lf 15369314469)) (node (lf 129207314784459) (lf 9150503897146556252218) (lf 129207314784459) (lf 129207314784459)) (node (lf 66527500754985) (lf 7969849200743446724620) (lf 66527500754985) (lf 66527500754985)) (lf 3383707))) (node (node (node (lf 647199) (lf 1117015860944044043) (lf 647199) (lf 647199)) (node (lf 95119232770189) (lf 9150593959243499175976) (lf 95119232770189) (lf 95119232770189)) (node (lf 117112082825364) (lf 8634058128869695373398) (lf 117112082825364) (lf 117112082825364)) (node (lf 16174948529) (lf 7453340374375221149722) (lf 16174948529) (lf 16174948529))) (node (node (lf 18143619768329) (lf 7822257240352062128152) (lf 18143619768329) (lf 18143619768329)) (node (lf 12148162708) (lf 8043600170231632674868) (lf 12148162708) (lf 12148162708)) (node (lf 122610245001371) (lf 8559964864919107715080) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260687) (lf 8191327236412815376420) (lf 3260687) (lf 3260687))) (node (node (lf 4228112407) (lf 8412490002516081475612) (lf 4228112407) (lf 4228112407)) (node (lf 4765294659) (lf 8486340043499488362550) (lf 4765294659) (lf 4765294659)) (node (lf 15772459235) (lf 6124985642184786214924) (lf 15772459235) (lf 15772459235)) (node (lf 3277151) (lf 8781541996272953114686) (lf 3277151) (lf 3277151))) (node (node (lf 100067236446375) (lf 8855464061865049227292) (lf 100067236446375) (lf 100067236446375)) (node (lf 112713566560397) (lf 8855491099955487916090) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789404841) (lf 8781587004781436207116) (lf 132506789404841) (lf 132506789404841)) (lf 981870486713761803)))) (node (node (node (node (lf 548899) (lf 1053936877918584843) (lf 548899) (lf 548899)) (node (lf 7046766629) (lf 8264952085320225423400) (lf 7046766629) (lf 7046766629)) (node (lf 14966989007) (lf 9150566957436944203852) (lf 14966989007) (lf 14966989007)) (node (lf 130857656139978) (lf 7674755343157132083220) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 10805715085) (lf 6346436649659320827928) (lf 10805715085) (lf 10805715085)) (node (lf 12819243183) (lf 7896026213243641315372) (lf 12819243183) (lf 12819243183)) (node (lf 8191327264458147414166) (lf 8855464095949909688410) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 974935) (lf 7969786161343779700768) (lf 974935) (lf 974935))) (node (node (lf 88520954912905) (lf 8043744270026546003992) (lf 88520954912905) (lf 88520954912905)) (node (lf 8120623157) (lf 8633995059783214399540) (lf 8120623157) (lf 8120623157)) (node (lf 6510338135) (lf 8191093033839028895752) (lf 6510338135) (lf 6510338135)) (node (lf 3260711) (lf 8781623047872106397734) (lf 3260711) (lf 3260711))) (node (node (lf 88521357631641) (lf 8043600157037493141532) (lf 88521357631641) (lf 88521357631641)) (node (lf 126458200178887) (lf 8265105215404137693238) (lf 126458200178887) (lf 126458200178887)) (node (lf 61029808136231) (lf 6493947545257412608012) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457387) (lf 8560226107782356140102) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1122313) (lf 1035927976698888203) (lf 1122313) (lf 1122313)) (node (lf 8560081976655523119240) (lf 7822257249148155150376) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 101553901350691461298487312) (lf 8412679184486756958292) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 132507192090799) (lf 7305766419586253045782) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 46732801187861) (lf 7895981166252251250712) (lf 46732801187861) (lf 46732801187861)) (node (lf 97318524526761) (lf 8265096202707324796972) (lf 97318524526761) (lf 97318524526761)) (node (lf 66526963769429) (lf 9150666047623862812768) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905708339416) (lf 8560181050895361425440) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 120409073885339) (lf 8855446045267516456984) (lf 120409073885339) (lf 120409073885339)) (node (lf 1414164371814629402) (lf 8855401024664405458996) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1004422578034032798) (lf 7305766411889671651336) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3277113) (lf 7969849220534656024624) (lf 3277113) (lf 3277113))) (node (node (lf 29140078370853) (lf 8633995046589074866204) (lf 29140078370853) (lf 29140078370853)) (node (lf 7046995977) (lf 9150593966940080570422) (lf 7046995977) (lf 7046995977)) (node (lf 9076843046387410583718) (lf 7010528436916257636364) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3473779))) (node (node (node (lf 112710479126669) (lf 1117009263874179083) (lf 112710479126669) (lf 112710479126669)) (node (lf 128655344107691) (lf 8043744278822639026216) (lf 128655344107691) (lf 128655344107691)) (node (lf 14430150867) (lf 8486529211176512684116) (lf 14430150867) (lf 14430150867)) (node (lf 1657386792661942320) (lf 7674566195271317061658) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 84023517438318590189256710) (lf 9150395792063801491480) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3959873587) (lf 8486511174787770613804) (lf 3959873587) (lf 3959873587)) (node (lf 136904298930329) (lf 5534689829625983565832) (lf 136904298930329) (lf 136904298930329)) (node (lf 3383707) (lf 8191147092427720228900) (lf 3383707) (lf 3383707))) (node (node (lf 87971467575444) (lf 7822176177757792567324) (lf 87971467575444) (lf 87971467575444)) (node (lf 105015911309471) (lf 9150611980239078457396) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101321377) (lf 7969930263337716285448) (lf 15101321377) (lf 15101321377)) (node (lf 3457353) (lf 8191327243009885143088) (lf 3457353) (lf 3457353))) (node (node (lf 15369412773) (lf 8412697168098940895260) (lf 15369412773) (lf 15369412773)) (node (lf 1053962173398221003) (lf 8486457139288823463994) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 62129454227497) (lf 7969876222341210996748) (lf 62129454227497) (lf 62129454227497)) (lf 3506559))) (node (node (node (lf 1433745) (lf 1080990361923141643) (lf 1433745) (lf 1433745)) (node (lf 96768634470540) (lf 8855473075661373751336) (lf 96768634470540) (lf 96768634470540)) (node (lf 52232775721031) (lf 8486511197877514797142) (lf 52232775721031) (lf 52232775721031)) (node (lf 811091) (lf 8191291202118238208026) (lf 811091) (lf 811091))) (node (node (lf 48929945346057) (lf 9150422813661565763608) (lf 48929945346057) (lf 48929945346057)) (node (lf 4228309031) (lf 8633895980591412068404) (lf 4228309031) (lf 4228309031)) (node (lf 122060489179290) (lf 6125039683181291503624) (lf 122060489179290) (lf 122060489179290)) (node (lf 3211543) (lf 7969786164642314584102) (lf 3211543) (lf 3211543))) (node (node (lf 10805829783) (lf 9150359765465805717532) (lf 10805829783) (lf 10805829783)) (node (lf 5704884293) (lf 7822338321638029361206) (lf 5704884293) (lf 5704884293)) (node (lf 57731139018789) (lf 7231790286609372577804) (lf 57731139018789) (lf 57731139018789)) (node (lf 3490145) (lf 8191327250706466537534) (lf 3490145) (lf 3490145))) (node (node (lf 126456052433063) (lf 8855491083462813499420) (lf 126456052433063) (lf 126456052433063)) (node (lf 114362968260748) (lf 8043735291414593568844) (lf 114362968260748) (lf 114362968260748)) (node (lf 136904835899561) (lf 8781695091172493295628) (lf 136904835899561) (lf 136904835899561)) (lf 1116978477548142603)))) (node (node (node (node (lf 1613961) (lf 837768490630152203) (lf 1613961) (lf 1613961)) (node (lf 7046766601) (lf 8855247895680004816936) (lf 7046766601) (lf 7046766601)) (node (lf 16040714443) (lf 8855446073854818779212) (lf 16040714443) (lf 16040714443)) (node (lf 1071985919098699946) (lf 8781623037976501747732) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 11879456905) (lf 7822176175558769311768) (lf 11879456905) (lf 11879456905)) (node (lf 16040452267) (lf 8633895976193365557292) (lf 16040452267) (lf 16040452267)) (node (lf 9076798001593970114710) (lf 8855491117547673960538) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986667575) (lf 7231979448788838760480) (lf 7986667575) (lf 7986667575))) (node (node (lf 7969714099905612644488) (lf 8634040080386325397528) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 434217) (lf 8043735278220454035508) (lf 434217) (lf 434217)) (node (lf 123710025195735) (lf 7305658325498614562824) (lf 123710025195735) (lf 123710025195735)) (node (lf 3309867) (lf 8560081977201117233194) (lf 3309867) (lf 3309867))) (node (node (lf 123705863938201) (lf 8633895967397272535068) (lf 123705863938201) (lf 123705863938201)) (node (lf 4765294601) (lf 8855401025763917086774) (lf 4765294601) (lf 4765294601)) (node (lf 108203214782563847118569510) (lf 8191048000041778364428) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3309935) (lf 8781623065464292442182) (lf 3309935) (lf 3309935)))) (node (node (node (lf 92919001391241) (lf 963872580610506763) (lf 92919001391241) (lf 92919001391241)) (node (lf 1400875) (lf 8043699242826365239336) (lf 1400875) (lf 1400875)) (node (lf 123709085556881) (lf 9150548947436481200212) (lf 123709085556881) (lf 123709085556881)) (node (lf 1080995317913796814) (lf 7674728322658879438870) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 12147957909) (lf 9150359763266782461976) (lf 12147957909) (lf 12147957909)) (node (lf 132503030833321) (lf 8855392013067104190508) (lf 132503030833321) (lf 132503030833321)) (node (lf 8120967257) (lf 9150666049822886068324) (lf 8120967257) (lf 8120967257)) (node (lf 210014640521278) (lf 8781587015776552484896) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 119859250970779) (lf 8855464059666025971736) (lf 119859250970779) (lf 119859250970779)) (node (lf 105015911211163) (lf 8486484157588052852788) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510338081) (lf 8560145008904202862600) (lf 6510338081) (lf 6510338081)) (node (lf 3473723) (lf 7674728336952530599984) (lf 3473723) (lf 3473723))) (node (node (lf 10773132750418941878306) (lf 8043735265026314502172) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 7047159817) (lf 9150611981338590085174) (lf 7047159817) (lf 7047159817)) (node (lf 62129454243941) (lf 8191120057635816423436) (lf 62129454243941) (lf 62129454243941)) (lf 3424633))) (node (node (node (lf 13758734477) (lf 1008926169741606923) (lf 13758734477) (lf 13758734477)) (node (lf 26941055131661) (lf 8265123222106065813544) (lf 26941055131661) (lf 26941055131661)) (node (lf 5704933397) (lf 8855473099850629562452) (lf 5704933397) (lf 5704933397)) (node (lf 132507192074449) (lf 7674611231267590848538) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 118209782161559) (lf 7896026202248525037592) (lf 118209782161559) (lf 118209782161559)) (node (lf 102266796671155) (lf 9150611975841031946284) (lf 102266796671155) (lf 102266796671155)) (node (lf 1117015867454570648) (lf 7969660047360073564168) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3260681) (lf 7674728330355460833316) (lf 3260681) (lf 3260681))) (node (node (lf 1302559) (lf 8633832917002489233436) (lf 1302559) (lf 1302559)) (node (lf 105015844126878) (lf 8855491096656953032756) (lf 105015844126878) (lf 105015844126878)) (node (lf 15101206689) (lf 8191327221019652587528) (lf 15101206689) (lf 15101206689)) (node (lf 3342673) (lf 8781695110963702595632) (lf 3342673) (lf 3342673))) (node (node (lf 88858040197222780681601030) (lf 9150566931048665137180) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535388921925) (lf 9150548933142830039098) (lf 44535388921925) (lf 44535388921925)) (node (lf 8121098345) (lf 8191246158425383026700) (lf 8121098345) (lf 8121098345)) (lf 819738698689216523))) (node (node (node (lf 1695919) (lf 6198808653873847435288) (lf 1695919) (lf 1695919)) (node (lf 3288719403) (lf 6715425585324827770924) (lf 3288719403) (lf 3288719403)) (node (lf 103367511432038939215151174) (lf 8486529212276024311894) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023651) (lf 8781650062872800903194) (lf 2023651) (lf 2023651))) (node (node (lf 1677893641) (lf 8412634115505134338072) (lf 1677893641) (lf 1677893641)) (node (lf 105015642841255) (lf 8043618184630142189620) (lf 105015642841255) (lf 105015642841255)) (node (lf 745549) (lf 7305631303900850290696) (lf 745549) (lf 745549)) (node (lf 3326231) (lf 8191210143922015158310) (lf 3326231) (lf 3326231))) (node (node (lf 12819095707) (lf 7896017197248293535772) (lf 12819095707) (lf 12819095707)) (node (lf 14295867589) (lf 8412634131997808754742) (lf 14295867589) (lf 14295867589)) (node (lf 1603338648727093284) (lf 7969660049559096819724) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3424613) (lf 7674737355146901635140) (lf 3424613) (lf 3424613))) (node (node (lf 22542605918217) (lf 6715389554328785485864) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436465227) (lf 8634031101774372962380) (lf 5436465227) (lf 5436465227)) (node (lf 1117020816129425576) (lf 6125012668180596998164) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 837761893560287243)))) (node (node (node (node (lf 1351829) (lf 1053941275965161483) (lf 1351829) (lf 1351829)) (node (lf 128104984289447) (lf 7822239234749645635624) (lf 128104984289447) (lf 128104984289447)) (node (lf 8781650092566125297862) (lf 9150611993433217990732) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584211047) (lf 7969714098252183502870) (lf 7584211047) (lf 7584211047))) (node (node (lf 14027202705) (lf 8412471985918548705304) (lf 14027202705) (lf 14027202705)) (node (lf 1450033) (lf 8264979109117012951084) (lf 1450033) (lf 1450033)) (node (lf 66526426882133) (lf 8634103170363527299168) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577781975) (lf 7969849211738563002400) (lf 16577781975) (lf 16577781975))) (node (node (lf 972865490711117960) (lf 8412697165899917639704) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 8120606745) (lf 8634031088580233429044) (lf 8120606745) (lf 8120606745)) (node (lf 123710025162911) (lf 8560036922513145774088) (lf 123710025162911) (lf 123710025162911)) (node (lf 3457325) (lf 7969849217236121141290) (lf 3457325) (lf 3457325))) (node (node (lf 1008894837821505688) (lf 8043618171436002656284) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 7047159879) (lf 8486484158687564480566) (lf 7047159879) (lf 7047159879)) (node (lf 131407277777063) (lf 7010483400919983849484) (lf 131407277777063) (lf 131407277777063)) (node (lf 3441009) (lf 8560262138778398425162) (lf 3441009) (lf 3441009)))) (node (node (node (lf 352267) (lf 1080966172666970123) (lf 352267) (lf 352267)) (node (lf 90068884532267569981440010) (lf 7896161319033439420456) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1008921229322190992) (lf 8634058127770183745620) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1076488969238724782) (lf 8560181045397803286550) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14295474325) (lf 7822230218754297856024) (lf 14295474325) (lf 14295474325)) (node (lf 1080961229026328744) (lf 9150548925446248644652) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 123709622509781) (lf 5460866824533992112136) (lf 123709622509781) (lf 123709622509781)) (node (lf 1974497) (lf 8781695102167609573408) (lf 1974497) (lf 1974497))) (node (node (lf 15944730714125) (lf 9150620972045170425880) (lf 15944730714125) (lf 15944730714125)) (node (lf 104466155389082) (lf 8412724202890844700724) (lf 104466155389082) (lf 104466155389082)) (node (lf 6510223393) (lf 8191237149027105013768) (lf 6510223393) (lf 6510223393)) (node (lf 3408193) (lf 7674737344151785357360) (lf 3408193) (lf 3408193))) (node (node (lf 11611218085) (lf 8634031075386093895708) (lf 11611218085) (lf 11611218085)) (node (lf 99739700883462732043010058) (lf 8855491097756464660534) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66528037642343) (lf 8560081960708442816524) (lf 66528037642343) (lf 66528037642343)) (lf 3187075))) (node (node (node (lf 647185) (lf 1026943867054456843) (lf 647185) (lf 647185)) (node (lf 1351106279510458380) (lf 8412724196293774934056) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 119311307415701) (lf 9150666041026793046100) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507191877809) (lf 8781415875692177211418) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 117659959279767) (lf 8486322012608304431128) (lf 117659959279767) (lf 117659959279767)) (node (lf 3557072917) (lf 6863008549512073887796) (lf 3557072917) (lf 3557072917)) (node (lf 52232909840411) (lf 7305586267904576503816) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244301) (lf 7969885242734605287460) (lf 3244301) (lf 3244301))) (node (node (lf 6375612447) (lf 6715389547731715719196) (lf 6375612447) (lf 6375612447)) (node (lf 516129) (lf 7822257256844736544822) (lf 516129) (lf 516129)) (node (lf 7181475939) (lf 5534689831825006821388) (lf 7181475939) (lf 7181475939)) (node (lf 3424599) (lf 7674737351848366751806) (lf 3424599) (lf 3424599))) (node (node (lf 88859811120685952352403462) (lf 8855446047466539712540) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5167947789) (lf 8855446063959214129210) (lf 5167947789) (lf 5167947789)) (node (lf 132506789404901) (lf 8781559983183671934988) (lf 132506789404901) (lf 132506789404901)) (lf 756690501989793803))) (node (node (node (lf 2214731789) (lf 7822122132363240767512) (lf 2214731789) (lf 2214731789)) (node (lf 3154468903) (lf 8043591158634331406380) (lf 3154468903) (lf 3154468903)) (node (lf 119311441748167) (lf 9150666042126304673878) (lf 119311441748167) (lf 119311441748167)) (node (lf 1859763) (lf 8560027928508030550048) (lf 1859763) (lf 1859763))) (node (node (lf 48930482233353) (lf 7896161310237346398232) (lf 48930482233353) (lf 48930482233353)) (node (lf 855784546461073558) (lf 8633913994989921583156) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 794653) (lf 8560009900915381501960) (lf 794653) (lf 794653)) (node (lf 3178785) (lf 7674728331454972461094) (lf 3178785) (lf 3178785))) (node (node (lf 14966841503) (lf 8486313007608072929308) (lf 14966841503) (lf 14966841503)) (node (lf 1630279) (lf 8043735279319965663286) (lf 1630279) (lf 1630279)) (node (lf 127558718603428) (lf 5903633720499123699724) (lf 127558718603428) (lf 127558718603428)) (node (lf 3359079) (lf 7969903274725300846660) (lf 3359079) (lf 3359079))) (node (node (lf 57727649128487) (lf 8412490009113151242280) (lf 57727649128487) (lf 57727649128487)) (node (lf 5302214727) (lf 8265105227498765598796) (lf 5302214727) (lf 5302214727)) (node (lf 61030076604459) (lf 7969714097152671875092) (lf 61030076604459) (lf 61030076604459)) (lf 810742494416699403))))) (node (node (node (node (node (lf 548875) (lf 981879282806915083) (lf 548875) (lf 548875)) (node (lf 26940786647049) (lf 7822230227550390878248) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449862223) (lf 8486484170782192386124) (lf 7449862223) (lf 7449862223)) (node (lf 131407411962059) (lf 7674728321559367811092) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 3288604689) (lf 8633778871607937433624) (lf 3288604689) (lf 3288604689)) (node (lf 7449600047) (lf 9150395803058917769260) (lf 7449600047) (lf 7449600047)) (node (lf 118211661586583) (lf 9150593986731289870426) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147479) (lf 7231916398394055458848) (lf 8121147479) (lf 8121147479))) (node (node (lf 88520954929289) (lf 8634031073187070640152) (lf 88520954929289) (lf 88520954929289)) (node (lf 9076653868811560468630) (lf 8265060178308352278580) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690034775) (lf 7305649318299359805448) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162407) (lf 8560226090190170095654) (lf 3162407) (lf 3162407))) (node (node (lf 2214797329) (lf 7527091322972686172188) (lf 2214797329) (lf 2214797329)) (node (lf 15436726471) (lf 8855392018564662329398) (lf 15436726471) (lf 15436726471)) (node (lf 61029942616135) (lf 6051225687487578062860) (lf 61029942616135) (lf 61029942616135)) (node (lf 3359083) (lf 8560262135479863541828) (lf 3359083) (lf 3359083)))) (node (node (node (lf 188423) (lf 963870381587218443) (lf 188423) (lf 188423)) (node (lf 128104984289417) (lf 8633895973994342301736) (lf 128104984289417) (lf 128104984289417)) (node (lf 62128917192781) (lf 9150666036628746534988) (lf 62128917192781) (lf 62128917192781)) (node (lf 110620845065368920025317422) (lf 7969741119849947774998) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 29139004497941) (lf 6641602569237720039448) (lf 29139004497941) (lf 29139004497941)) (node (lf 7583703081) (lf 9150503889449974857772) (lf 7583703081) (lf 7583703081)) (node (lf 5973401625) (lf 9150621011627589025888) (lf 5973401625) (lf 5973401625)) (node (lf 16712130777) (lf 8560172043696106668064) (lf 16712130777) (lf 16712130777))) (node (node (lf 85232590957989897410068490) (lf 8412724187497681911832) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1531963) (lf 8412679166894570913844) (lf 1531963) (lf 1531963)) (node (lf 1008928926708973726) (lf 7969786148149640167432) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3391797) (lf 7231979457584931782704) (lf 3391797) (lf 3391797))) (node (node (lf 2885984291) (lf 8265060165114212745244) (lf 2885984291) (lf 2885984291)) (node (lf 5436383241) (lf 8486511180285328752694) (lf 5436383241) (lf 5436383241)) (node (lf 9076870068535266394310) (lf 7969732107153134878732) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3359091) (lf 8781695128555888640080) (lf 3359091) (lf 3359091)))) (node (node (node (lf 11611021453) (lf 1117004865827602443) (lf 11611021453) (lf 11611021453)) (node (lf 102266259734699) (lf 8634031081983163662376) (lf 102266259734699) (lf 102266259734699)) (node (lf 1728595) (lf 8634085149367948017748) (lf 1728595) (lf 1728595)) (node (lf 62129454063665) (lf 6051252716781923729434) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 47830836387863) (lf 8486313005409049673752) (lf 47830836387863) (lf 47830836387863)) (node (lf 1466419) (lf 8855419034664868462636) (lf 1466419) (lf 1466419)) (node (lf 136904298930389) (lf 6493884492663606050824) (lf 136904298930389) (lf 136904298930389)) (node (lf 3318163) (lf 8560054952304818077732) (lf 3318163) (lf 3318163))) (node (node (lf 86322065875085) (lf 6641584557038233780252) (lf 86322065875085) (lf 86322065875085)) (node (lf 516151) (lf 8486529193584326639668) (lf 516151) (lf 516151)) (node (lf 123710025179297) (lf 8191246156226359771144) (lf 123710025179297) (lf 123710025179297)) (node (lf 3260743) (lf 7969930285327948841008) (lf 3260743) (lf 3260743))) (node (node (lf 12148121765) (lf 8855401011470265925660) (lf 12148121765) (lf 12148121765)) (node (lf 129207314800843) (lf 7896161328929044070458) (lf 129207314800843) (lf 129207314800843)) (node (lf 7047274537) (lf 8191210129628363997196) (lf 7047274537) (lf 7047274537)) (lf 3408255))) (node (node (node (lf 647215) (lf 1035953265466703883) (lf 647215) (lf 647215)) (node (lf 97318390243469) (lf 8486529186987256873000) (lf 97318390243469) (lf 97318390243469)) (node (lf 118761551593620) (lf 8855419057754612645974) (lf 118761551593620) (lf 118761551593620)) (node (lf 1085498367650955440) (lf 7969849208440028119066) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 2214797335) (lf 7896044216647034552344) (lf 2214797335) (lf 2214797335)) (node (lf 99517749035156) (lf 8264961099116549947444) (lf 99517749035156) (lf 99517749035156)) (node (lf 120410684874907) (lf 5903651732698609958920) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293455) (lf 8560262117887677497380) (lf 3293455) (lf 3293455))) (node (node (lf 6375596055) (lf 8486276978811053899804) (lf 6375596055) (lf 6375596055)) (node (lf 5033730115) (lf 8633913996089433210934) (lf 5033730115) (lf 5033730115)) (node (lf 15772475619) (lf 6272559594774731063308) (lf 15772475619) (lf 15772475619)) (node (lf 3318163) (lf 7969930293024530235454) (lf 3318163) (lf 3318163))) (node (node (lf 126455515512999) (lf 9150611967044938924060) (lf 126455515512999) (lf 126455515512999)) (node (lf 114362968260804) (lf 9150639005135377612858) (lf 114362968260804) (lf 114362968260804)) (node (lf 136904835915945) (lf 8191327223218675843084) (lf 136904835915945) (lf 136904835915945)) (lf 1008892084880637963)))) (node (node (node (node (lf 1155209) (lf 1080958476085461003) (lf 1155209) (lf 1155209)) (node (lf 57727112224777) (lf 8412526037910170271784) (lf 57727112224777) (lf 57727112224777)) (node (lf 16040730831) (lf 8412724216084984234060) (lf 16040730831) (lf 16040730831)) (node (lf 130857656139946) (lf 7969930269934786052116) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 11879456909) (lf 6641584554839210524696) (lf 11879456909) (lf 11879456909)) (node (lf 16040468655) (lf 8043600165833586163756) (lf 16040468655) (lf 16040468655)) (node (lf 9076798002144061571222) (lf 9150612001129799385178) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 974903) (lf 8191147090228696973344) (lf 974903) (lf 974903))) (node (node (lf 119307280490633) (lf 8265105198911463276568) (lf 119307280490633) (lf 119307280490633)) (node (lf 450601) (lf 8855355988668131672116) (lf 450601) (lf 450601)) (node (lf 6376087639) (lf 8560027915313891016712) (lf 6376087639) (lf 6376087639)) (node (lf 3309863) (lf 8560289140584953397286) (lf 3309863) (lf 3309863))) (node (node (lf 123705863954589) (lf 8264961085922410414108) (lf 123705863954589) (lf 123705863954589)) (node (lf 5436399685) (lf 8412679167994082541622) (lf 5436399685) (lf 5436399685)) (node (lf 108203214782563847118798918) (lf 7010456379322219577356) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3506539) (lf 8781587036667273412678) (lf 3506539) (lf 3506539)))) (node (node (node (lf 2751602697) (lf 1080963973643681803) (lf 2751602697) (lf 2751602697)) (node (lf 1044928033423917192) (lf 8264979106917989695528) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 123709085573325) (lf 8486466160781729382484) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507192058031) (lf 7969849206241004863510) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10537345173) (lf 8043555118842196099096) (lf 10537345173) (lf 10537345173)) (node (lf 132503030849709) (lf 8412670155297269645356) (lf 132503030849709) (lf 132503030849709)) (node (lf 8120901717) (lf 8855473108646722584676) (lf 8120901717) (lf 8120901717)) (node (lf 7449862207) (lf 8781541979780278698016) (lf 7449862207) (lf 7449862207))) (node (node (lf 120409073901723) (lf 9150593950447406153752) (lf 120409073901723) (lf 120409073901723)) (node (lf 1414164371814563866) (lf 9150548929844295155764) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1843297) (lf 7674701293364533772296) (lf 1843297) (lf 1843297)) (node (lf 3359035) (lf 8191210149419573297200) (lf 3359035) (lf 3359035))) (node (node (lf 55528357437477) (lf 8855355975473992138780) (lf 55528357437477) (lf 55528357437477)) (node (lf 7047159889) (lf 8486529194683838267446) (lf 7047159889) (lf 7047159889)) (node (lf 9076870068535266164902) (lf 7305676342096147333132) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3252619))) (node (node (node (lf 112711552868493) (lf 1035945568885194763) (lf 112711552868493) (lf 112711552868493)) (node (lf 128655344124075) (lf 8265105207707556298792) (lf 128655344124075) (lf 128655344124075)) (node (lf 14698586323) (lf 8855464092651374805076) (lf 14698586323) (lf 14698586323)) (node (lf 13577312605488242360368) (lf 7969741122048971030554) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 84023517546408279848181766) (lf 6863008534118911098904) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12282405043) (lf 8634085127377715462188) (lf 12282405043) (lf 12282405043)) (node (lf 1117015867454570708) (lf 5682263782215928414216) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3178761) (lf 8560081973902582349860) (lf 3178761) (lf 3178761))) (node (node (lf 87971467575436) (lf 8043537106642709839900) (lf 87971467575436) (lf 87971467575436)) (node (lf 860289795624386718) (lf 8634112153373526245428) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15101272273) (lf 8191291192222633558024) (lf 15101272273) (lf 15101272273)) (node (lf 3195211) (lf 8560262124484747264048) (lf 3195211) (lf 3195211))) (node (node (lf 1026919682631073957) (lf 8486484144393913319452) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 128657491853515) (lf 8855392020763685584954) (lf 128657491853515) (lf 128657491853515)) (node (lf 8121032805) (lf 8560172032700990390284) (lf 8121032805) (lf 8121032805)) (lf 3539327))) (node (node (node (lf 1695889) (lf 1117019159478976523) (lf 1695889) (lf 1695889)) (node (lf 95119165653132) (lf 9150620980841263448104) (lf 95119165653132) (lf 95119165653132)) (node (lf 52232775720983) (lf 8634085150467459645526) (lf 52232775720983) (lf 52232775720983)) (node (lf 811059) (lf 8560226083593100328986) (lf 811059) (lf 811059))) (node (node (lf 5972893719) (lf 7822338305145354944536) (lf 5972893719) (lf 5972893719)) (node (lf 4228309015) (lf 8855256909476329340980) (lf 4228309015) (lf 4228309015)) (node (lf 120410617757850) (lf 6493974564656153624584) (lf 120410617757850) (lf 120410617757850)) (node (lf 3227927) (lf 8560081975002093977638) (lf 3227927) (lf 3227927))) (node (node (lf 12819112095) (lf 6715425576528734748700) (lf 12819112095) (lf 12819112095)) (node (lf 6778626117) (lf 7896125297933001785398) (lf 6778626117) (lf 6778626117)) (node (lf 1603338648727339076) (lf 7305577262904345001996) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3514795) (lf 8560262132181328658494) (lf 3514795) (lf 3514795))) (node (node (lf 1384489) (lf 9150638988642703196188) (lf 1384489) (lf 1384489)) (node (lf 112713499443340) (lf 8265096220299510841420) (lf 112713499443340) (lf 112713499443340)) (node (lf 136905372803241) (lf 7010438369321756573716) (lf 136905372803241) (lf 136905372803241)) (lf 774711497837576203)))) (node (node (node (node (lf 1220749) (lf 981883680853491723) (lf 1220749) (lf 1220749)) (node (lf 97318121824421) (lf 9150395800859894513704) (lf 97318121824421) (lf 97318121824421)) (node (lf 14966972615) (lf 9150593979034708475980) (lf 14966972615) (lf 14966972615)) (node (lf 1957999) (lf 8781650059574266019860) (lf 1957999) (lf 1957999))) (node (node (lf 14026940553) (lf 7895963151853741735960) (lf 14026940553) (lf 14026940553)) (node (lf 12819226791) (lf 8855256905078282829868) (lf 12819226791) (lf 12819226791)) (node (lf 1777753) (lf 9150639022727563657306) (lf 1777753) (lf 1777753)) (node (lf 16712130791) (lf 7305766425083811184672) (lf 16712130791) (lf 16712130791))) (node (node (lf 972865490711134356) (lf 8855401009271242670104) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 434201) (lf 8265096207105371308084) (lf 434201) (lf 434201)) (node (lf 123710025195727) (lf 7674593206973476683784) (lf 123710025195727) (lf 123710025195727)) (node (lf 3375405) (lf 8781442906086034505770) (lf 3375405) (lf 3375405))) (node (node (lf 123705863938193) (lf 8855256896282189807644) (lf 123705863938193) (lf 123705863938193)) (node (lf 5973352519) (lf 9150548930943806783542) (lf 5973352519) (lf 5973352519)) (node (lf 128108608643271) (lf 8781343810401557757964) (lf 128108608643271) (lf 128108608643271)) (node (lf 3342703) (lf 8560289158177139441734) (lf 3342703) (lf 3342703)))) (node (node (node (lf 92369178460297) (lf 981886979388424203) (lf 92369178460297) (lf 92369178460297)) (node (lf 58827831877675) (lf 8265060171711282511912) (lf 58827831877675) (lf 58827831877675)) (node (lf 132505178579089) (lf 8265123246295321624660) (lf 132505178579089) (lf 132505178579089)) (node (lf 1080995317913796782) (lf 8560172038198548529174) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14295441557) (lf 6715425574329711493144) (lf 14295441557) (lf 14295441557)) (node (lf 132503030833297) (lf 9150539918246993887276) (lf 132503030833297) (lf 132503030833297)) (node (lf 6510288921) (lf 9150639029324633423974) (lf 6510288921) (lf 6510288921)) (node (lf 210014103650366) (lf 8191327234213792120864) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1286173) (lf 9150611964845915668504) (lf 1286173) (lf 1286173)) (node (lf 102816351084699) (lf 8634058110177997701172) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332690018385) (lf 7305793433487435923464) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522875) (lf 7969876242132420296752) (lf 3522875) (lf 3522875))) (node (node (lf 10773348923201055662114) (lf 8265096193911231774748) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 12101532535097922191368) (lf 8634112154473037873206) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 66527500755045) (lf 8560054939110678544396) (lf 66527500755045) (lf 66527500755045)) (lf 3449251))) (node (node (node (lf 112711552966797) (lf 1035947767908483083) (lf 112711552966797) (lf 112711552966797)) (node (lf 24741897609229) (lf 8412697174696010661928) (lf 24741897609229) (lf 24741897609229)) (node (lf 5704818709) (lf 9150621005030519259220) (lf 5704818709) (lf 5704818709)) (node (lf 132507192074417) (lf 7969759136447480545306) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 100066162573463) (lf 8043600154838469885976) (lf 100066162573463) (lf 100066162573463)) (node (lf 1482805) (lf 9150620983040286703660) (lf 1482805) (lf 1482805)) (node (lf 1117015867454554264) (lf 5903633718300100444168) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3293449) (lf 7969876235535350530084) (lf 3293449) (lf 3293449))) (node (node (lf 2214846491) (lf 8855193845887406506012) (lf 2214846491) (lf 2214846491)) (node (lf 105015575691422) (lf 9150639001836842729524) (lf 105015575691422) (lf 105015575691422)) (node (lf 1013431976446263456) (lf 8560262102494514708488) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3391829) (lf 7305793463174249873470) (lf 3391829) (lf 3391829))) (node (node (lf 88859811084653856798556166) (lf 8412724189696705167388) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388921869) (lf 9150566947541339553850) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584161833) (lf 8781541968785162420236) (lf 7584161833) (lf 7584161833)) (lf 1035911484024225803))) (node (node (node (lf 113261375897744) (lf 6346382606463792283672) (lf 113261375897744) (lf 113261375897744)) (node (lf 3288719399) (lf 7527082324569524437036) (lf 3288719399) (lf 3288719399)) (node (lf 103367511432038939215151126) (lf 9150611998930776129622) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023635) (lf 6125057710773940551712) (lf 2023635) (lf 2023635))) (node (node (lf 48929945329673) (lf 8486421091800106762264) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015642841239) (lf 8264979113515059462196) (lf 105015642841239) (lf 105015642841239)) (node (lf 745501) (lf 7674566185375712411656) (lf 745501) (lf 745501)) (node (lf 3195163) (lf 8560145025396877279270) (lf 3195163) (lf 3195163))) (node (node (lf 14966579355) (lf 8043591149838238384156) (lf 14966579355) (lf 14966579355)) (node (lf 15369609413) (lf 8633995060882726027318) (lf 15369609413) (lf 15369609413)) (node (lf 128108474425541) (lf 8191020978444014092300) (lf 128108474425541) (lf 128108474425541)) (node (lf 3457381) (lf 7969885260326791331908) (lf 3457381) (lf 3457381))) (node (node (lf 57727112241189) (lf 7822194198753371848744) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436465223) (lf 8855392030659290234956) (lf 5436465223) (lf 5436465223)) (node (lf 1117024664621465768) (lf 6051252713483388846100) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 1008898681950502923)))) (node (node (node (node (lf 1613973) (lf 1080962874132037643) (lf 1613973) (lf 1613973)) (node (lf 128104447402121) (lf 7896026211044618059816) (lf 128104447402121) (lf 128104447402121)) (node (lf 1712209) (lf 8634112166567665778764) (lf 1712209) (lf 1712209)) (node (lf 7584211023) (lf 8191075027137100775446) (lf 7584211023) (lf 7584211023))) (node (node (lf 7674638256168252833928) (lf 8486258962213521129496) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7583703087) (lf 9150422824656682041388) (lf 7583703087) (lf 7583703087)) (node (lf 6510288983) (lf 8855464099248444571744) (lf 6510288983) (lf 6510288983)) (node (lf 16577781943) (lf 8191210140623480274976) (lf 16577781943) (lf 16577781943))) (node (node (lf 1269787) (lf 8486484142194890063896) (lf 1269787) (lf 1269787)) (node (lf 335897) (lf 8855392017465150701620) (lf 335897) (lf 335897)) (node (lf 122610245099727) (lf 6494019600652427411464) (lf 122610245099727) (lf 122610245099727)) (node (lf 3506477) (lf 8191210146121038413866) (lf 3506477) (lf 3506477))) (node (node (lf 1008894837821505680) (lf 8264979100320919928860) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 5973270537) (lf 8634058111277509328950) (lf 5973270537) (lf 5973270537)) (node (lf 135805324288199) (lf 7305631306099873546252) (lf 135805324288199) (lf 135805324288199)) (node (lf 3457393) (lf 8191327260602071187536) (lf 3457393) (lf 3457393)))) (node (node (node (lf 614411) (lf 1116994970222805003) (lf 614411) (lf 614411)) (node (lf 102816082665643) (lf 8043735271623384268840) (lf 102816082665643) (lf 102816082665643)) (node (lf 1080978823360118928) (lf 8855419056655101018196) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1974385) (lf 8781541974282720559126) (lf 1974385) (lf 1974385))) (node (node (lf 117110136348821) (lf 7896017195049270280216) (lf 117110136348821) (lf 117110136348821)) (node (lf 8855234388183685070992) (lf 8265123224305089069100) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 136903762043093) (lf 5682227753418909384712) (lf 136903762043093) (lf 136903762043093)) (node (lf 16644964576) (lf 6494001601647080685604) (lf 16644964576) (lf 16644964576))) (node (node (lf 18143888187405) (lf 8855491081263790243864) (lf 18143888187405) (lf 18143888187405)) (node (lf 102816283967642) (lf 8486511179185817124916) (lf 102816283967642) (lf 102816283967642)) (node (lf 53332287299617) (lf 8560172030501967134728) (lf 53332287299617) (lf 53332287299617)) (node (lf 3440961) (lf 7969885249331675054128) (lf 3440961) (lf 3440961))) (node (node (lf 125905692598437) (lf 8855392004271011168284) (lf 125905692598437) (lf 125905692598437)) (node (lf 99740291233317385855918090) (lf 9150639002936354357302) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7584161895) (lf 8781442889593360089100) (lf 7584161895) (lf 7584161895)) (lf 3219847))) (node (node (node (lf 253963) (lf 1035951066443415563) (lf 253963) (lf 253963)) (node (lf 1351104630041640972) (lf 8486511172588747358248) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 118761551708356) (lf 8265123247394833252438) (lf 118761551708356) (lf 118761551708356)) (node (lf 16175145169) (lf 7674638252865355120666) (lf 16175145169) (lf 16175145169))) (node (node (lf 1253401) (lf 8633895965198249279512) (lf 1253401) (lf 1253401)) (node (lf 1387137825643986964) (lf 7527091336166825705524) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12765570287405265141786) (lf 7674521149379438624776) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3162383) (lf 8781541981979301953572) (lf 3162383) (lf 3162383))) (node (node (lf 2080595991) (lf 7527046286976412385308) (lf 2080595991) (lf 2080595991)) (node (lf 4228259873) (lf 7896044233139708969014) (lf 4228259873) (lf 4228259873)) (node (lf 6778806307) (lf 5682263784414951669772) (lf 6778806307) (lf 6778806307)) (node (lf 3490135) (lf 7969885257028256448574) (lf 3490135) (lf 3490135))) (node (node (lf 100617059377319) (lf 9150593952646429409308) (lf 100617059377319) (lf 100617059377319)) (node (lf 12248998395249496195084) (lf 9150593969139103825978) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 136904835916005) (lf 7969930265536739541004) (lf 136904835916005) (lf 136904835916005)) (lf 810733698323546123))) (node (node (node (lf 5435957261) (lf 7895909108658213191704) (lf 5435957261) (lf 5435957261)) (node (lf 4228243499) (lf 8264952087519248678956) (lf 4228243499) (lf 4228243499)) (node (lf 122610110881991) (lf 8412724223781565628506) (lf 122610110881991) (lf 122610110881991)) (node (lf 1728691) (lf 7674593220167616217120) (lf 1728691) (lf 1728691))) (node (node (lf 5972959257) (lf 8043735262827291246616) (lf 5972959257) (lf 5972959257)) (node (lf 1107989974220161190) (lf 9150422829054728552500) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 696397) (lf 6125057697579801018376) (lf 696397) (lf 696397)) (node (lf 3211553) (lf 7674737338654227218470) (lf 3211553) (lf 3211553))) (node (node (lf 8191210140627843104918) (lf 8633886960198017777692) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 6912925767) (lf 8265096208204882935862) (lf 6912925767) (lf 6912925767)) (node (lf 1044961022799544484) (lf 6272568601973985820684) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3408231) (lf 7969930296323065118788) (lf 3408231) (lf 3408231))) (node (node (lf 2751782921) (lf 9150359772062875484200) (lf 2751782921) (lf 2751782921)) (node (lf 6375989323) (lf 8486466156383682871372) (lf 6375989323) (lf 6375989323)) (node (lf 1630363545429098570) (lf 8191093040436098662420) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 819749693805658123))))) (node (node (node (node (node (lf 286739) (lf 1008900880973791243) (lf 286739) (lf 286739)) (node (lf 57727649128485) (lf 7896017203845363302440) (lf 57727649128485) (lf 57727649128485)) (node (lf 14027448523) (lf 8634058123372137234508) (lf 14027448523) (lf 14027448523)) (node (lf 131407411765419) (lf 8560172037099036901396) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 5436088337) (lf 8855139800492854706200) (lf 5436088337) (lf 5436088337)) (node (lf 11879702699) (lf 6863008545114027376684) (lf 11879702699) (lf 11879702699)) (node (lf 122609976533143) (lf 8486529214475047567450) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121147447) (lf 7305703374689027883040) (lf 8121147447) (lf 8121147447))) (node (node (lf 119307817394327) (lf 8855392002071987912728) (lf 119307817394327) (lf 119307817394327)) (node (lf 450613) (lf 8412634130898297126964) (lf 450613) (lf 450613)) (node (lf 6510338139) (lf 7674584199774221926408) (lf 6510338139) (lf 6510338139)) (node (lf 3211559) (lf 8781587019075087368230) (lf 3211559) (lf 3211559))) (node (node (lf 6509830169) (lf 7822239228152575868956) (lf 6509830169) (lf 6509830169)) (node (lf 15436792007) (lf 9150539923744552026166) (lf 15436792007) (lf 15436792007)) (node (lf 61029942616103) (lf 6125012663782550487052) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391851) (lf 7969930297422576746566) (lf 3391851) (lf 3391851)))) (node (node (node (lf 319495) (lf 981884780365135883) (lf 319495) (lf 319495)) (node (lf 792726454291169416) (lf 8855256902879259574312) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 7584096337) (lf 8043744303011894837332) (lf 7584096337) (lf 7584096337)) (node (lf 132507192090855) (lf 7010555464011580047382) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 46731190542357) (lf 6715389545532692463640) (lf 46731190542357) (lf 46731190542357)) (node (lf 7583703057) (lf 7896161321232462676012) (lf 7583703057) (lf 7583703057)) (node (lf 66526426882073) (lf 8855491120846208843872) (lf 66526426882073) (lf 66526426882073)) (node (lf 136905775456473) (lf 7674737335355692335136) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 102815008792731) (lf 8486511163792654336024) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638576050203) (lf 8486466143189543338036) (lf 34638576050203) (lf 34638576050203)) (node (lf 1008928926708908190) (lf 8560081958509419560968) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3424565) (lf 7305766433879904206896) (lf 3424565) (lf 3424565))) (node (node (lf 2886000675) (lf 8412634117704157593628) (lf 2886000675) (lf 2886000675)) (node (lf 7047159877) (lf 8634085132875273601078) (lf 7047159877) (lf 7047159877)) (node (lf 9076870068535266394278) (lf 8560027917512914272268) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391859) (lf 8781695136252470034526) (lf 3391859) (lf 3391859)))) (node (node (node (lf 13758505101) (lf 1035944469373550603) (lf 13758505101) (lf 13758505101)) (node (lf 128654538801323) (lf 8855392010868080934952) (lf 128654538801323) (lf 128654538801323)) (node (lf 5839167571) (lf 8855446078252865290324) (lf 5839167571) (lf 5839167571)) (node (lf 1657386792662138960) (lf 6125039693076896153626) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 47832447000599) (lf 8633886957998994522136) (lf 47832447000599) (lf 47832447000599)) (node (lf 3691421747) (lf 9150566939844758159404) (lf 3691421747) (lf 3691421747)) (node (lf 123709622493337) (lf 7969624018563054534664) (lf 123709622493337) (lf 123709622493337)) (node (lf 3350935) (lf 7674638258362913259556) (lf 3350935) (lf 3350935))) (node (node (lf 88521223348365) (lf 6715371533333206204444) (lf 88521223348365) (lf 88521223348365)) (node (lf 4228341815) (lf 8634103146174271488052) (lf 4228341815) (lf 4228341815)) (node (lf 15101321425) (lf 8560181037701221892104) (lf 15101321425) (lf 15101321425)) (node (lf 3293511) (lf 8191291214212866113584) (lf 3293511) (lf 3293511))) (node (node (lf 125906229502117) (lf 9150548916650155622428) (lf 125906229502117) (lf 125906229502117)) (node (lf 119860593524939) (lf 8043735281518988918842) (lf 119860593524939) (lf 119860593524939)) (node (lf 66528037642341) (lf 8781505939988143390732) (lf 66528037642341) (lf 66528037642341)) (lf 3441023))) (node (node (node (lf 81605370723245044590002182) (lf 1117018059967332363) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 792728653582860428) (lf 8855464068462118993960) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1761367) (lf 9150566962934502342742) (lf 1761367) (lf 1761367)) (node (lf 974947) (lf 7969876230037792391194) (lf 974947) (lf 974947))) (node (node (lf 48930482233367) (lf 8264979098121896673304) (lf 48930482233367) (lf 48930482233367)) (node (lf 12148048020) (lf 8412535051706494795828) (lf 12148048020) (lf 12148048020)) (node (lf 122060489244874) (lf 7969687068957837836296) (lf 122060489244874) (lf 122060489244874)) (node (lf 3326223) (lf 8781623046772594769956) (lf 3326223) (lf 3326223))) (node (node (lf 6375858207) (lf 8633850931400998748188) (lf 6375858207) (lf 6375858207)) (node (lf 5033746499) (lf 8855274924974350483510) (lf 5033746499) (lf 5033746499)) (node (lf 1876069) (lf 6493920523659648335884) (lf 1876069) (lf 1876069)) (node (lf 3342687) (lf 8191291221909447508030) (lf 3342687) (lf 3342687))) (node (node (lf 126456052383911) (lf 8634112140179386712092) (lf 126456052383911) (lf 126456052383911)) (node (lf 936861435992506508) (lf 9150666026733141884986) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 136905372803301) (lf 8781623033578455236620) (lf 136905372803301) (lf 136905372803301)) (lf 1035913683047514123)))) (node (node (node (node (lf 1220745) (lf 1116987273641295883) (lf 1220745) (lf 1220745)) (node (lf 3288670217) (lf 8486313014205142695976) (lf 3288670217) (lf 3288670217)) (node (lf 13893198023) (lf 8486511192379956658252) (lf 13893198023) (lf 13893198023)) (node (lf 130857655943338) (lf 8191327227616722354196) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 14026940557) (lf 6715371531134182948888) (lf 14026940557) (lf 14026940557)) (node (lf 11745452199) (lf 8264961094718503436332) (lf 11745452199) (lf 11745452199)) (node (lf 9076770979996205891734) (lf 8855473103149164445786) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986798679) (lf 8560081971703559094304) (lf 7986798679) (lf 7986798679))) (node (node (lf 119307817394313) (lf 8412679151501408124952) (lf 119307817394313) (lf 119307817394313)) (node (lf 450585) (lf 9150503893848021368884) (lf 450585) (lf 450585)) (node (lf 6376054815) (lf 6494001586253917896712) (lf 6376054815) (lf 6376054815)) (node (lf 3326247) (lf 8781650069469870669862) (lf 3326247) (lf 3326247))) (node (node (lf 123705863954585) (lf 8412535038512355262492) (lf 123705863954585) (lf 123705863954585)) (node (lf 5973270597) (lf 8486466144289054965814) (lf 5973270597) (lf 5973270597)) (node (lf 108203214782563847118798886) (lf 7453178237092054122508) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3539307) (lf 8191327255104513048646) (lf 3539307) (lf 3539307)))) (node (node (node (lf 9740061028098951421958) (lf 1116992771199516683) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 1044931881915957384) (lf 9150422822457658785832) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 132505178595533) (lf 8634040113371674230868) (lf 132505178595533) (lf 132505178595533)) (node (lf 131407411994831) (lf 8191210135125922136086) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 99516339658901) (lf 8264916047727113371672) (lf 99516339658901) (lf 99516339658901)) (node (lf 132503030849705) (lf 8486457131592242069548) (lf 132503030849705) (lf 132503030849705)) (node (lf 5973385241) (lf 9150621013826612281444) (lf 5973385241) (lf 5973385241)) (node (lf 210014640652382) (lf 7969930276531855818784) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 102265185861787) (lf 8486529178191163850776) (lf 102265185861787) (lf 102265185861787)) (node (lf 1414162721943142426) (lf 8265123228703135580212) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6510338137) (lf 7969849198544423469064) (lf 6510338137) (lf 6510338137)) (node (lf 3391803) (lf 8560145030894435418160) (lf 3391803) (lf 3391803))) (node (node (lf 55528894308389) (lf 9150503880653881835548) (lf 55528894308389) (lf 55528894308389)) (node (lf 5973352457) (lf 8634103147273783115830) (lf 5973352457) (lf 5973352457)) (node (lf 9076870067985174806694) (lf 7453250294686092181516) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375481))) (node (node (node (lf 11611119757) (lf 1080981565829988363) (lf 11611119757) (lf 11611119757)) (node (lf 1417261) (lf 8486466136592473571368) (lf 1417261) (lf 1417261)) (node (lf 14698602707) (lf 9150611997831264501844) (lf 14698602707) (lf 14698602707)) (node (lf 1657386792259289136) (lf 6494019610548032061466) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 84023517546408279781031942) (lf 7527091320773662916632) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12550840499) (lf 8855446056262632734764) (lf 12550840499) (lf 12550840499)) (node (lf 1008925627905638552) (lf 5903624711100845686792) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3211529) (lf 7969849213937586257956) (lf 3211529) (lf 3211529))) (node (node (lf 86321998758028) (lf 8264898035527627112476) (lf 86321998758028) (lf 86321998758028)) (node (lf 105015844192430) (lf 8855473082258443518004) (lf 105015844192430) (lf 105015844192430)) (node (lf 123709622460577) (lf 8560226073697495678984) (lf 123709622460577) (lf 123709622460577)) (node (lf 3391821) (lf 8781623053369664536624) (lf 3391821) (lf 3391821))) (node (node (lf 1368103) (lf 8634058096983858167836) (lf 1368103) (lf 1368103)) (node (lf 128657491869899) (lf 9150539925943575281722) (lf 128657491869899) (lf 128657491869899)) (node (lf 66527500738601) (lf 7453376395475658784780) (lf 66527500738601) (lf 66527500738601)) (lf 756688302966505483))) (node (node (node (lf 1433759) (lf 1117021358502264843) (lf 1433759) (lf 1433759)) (node (lf 96768634421388) (lf 9150638995239772962856) (lf 96768634421388) (lf 96768634421388)) (node (lf 48934106488855) (lf 8855446079352376918102) (lf 48934106488855) (lf 48934106488855)) (node (lf 679987) (lf 8781587012478017601562) (lf 679987) (lf 679987))) (node (node (lf 18143619751945) (lf 7896125281440327368728) (lf 18143619751945) (lf 18143619751945)) (node (lf 3691307031) (lf 9150404814656219037748) (lf 3691307031) (lf 3691307031)) (node (lf 794715) (lf 7010483398720960593928) (lf 794715) (lf 794715)) (node (lf 3277079) (lf 7305766428382346068006) (lf 3277079) (lf 3277079))) (node (node (lf 14966595743) (lf 7527082315773431414812) (lf 14966595743) (lf 14966595743)) (node (lf 6778691653) (lf 8043699250522946633782) (lf 6778691653) (lf 6778691653)) (node (lf 1603338648727339044) (lf 7453151215494289850380) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3375461) (lf 8781623061066245931070) (lf 3375461) (lf 3375461))) (node (node (lf 26940786663461) (lf 9150666010240467468316) (lf 26940786663461) (lf 26940786663461)) (node (lf 114362968211596) (lf 8412670172889455689804) (lf 114362968211596) (lf 114362968211596)) (node (lf 1117024664621465828) (lf 7969669061156398088212) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 810740295393411083)))) (node (node (node (node (lf 1351821) (lf 1035926877187244043) (lf 1351821) (lf 1351821)) (node (lf 128104447402149) (lf 6863008542915004121128) (lf 128104447402149) (lf 128104447402149)) (node (lf 16040714439) (lf 8486529206778466173004) (lf 16040714439) (lf 16040714439)) (node (lf 62129856929895) (lf 7010483406417541988374) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 11879587985) (lf 8043537104443686584344) (lf 11879587985) (lf 11879587985)) (node (lf 16040452263) (lf 9150404810258172526636) (lf 16040452263) (lf 16040452263)) (node (lf 53332287348821) (lf 9150666044325327929434) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712130775) (lf 7453340377673756033056) (lf 16712130775) (lf 16712130775))) (node (node (lf 972861642219094152) (lf 9150548914451132366872) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 991285) (lf 8412670159695316156468) (lf 991285) (lf 991285)) (node (lf 123710025195679) (lf 7969741112153366380552) (lf 123710025195679) (lf 123710025195679)) (node (lf 3391789) (lf 7453340383171314171946) (lf 3391789) (lf 3391789))) (node (node (lf 123705863905425) (lf 9150404801462079504412) (lf 123705863905425) (lf 123705863905425)) (node (lf 7047094343) (lf 8265123229802647207990) (lf 7047094343) (lf 7047094343)) (node (lf 128108608643239) (lf 6051252709085342334988) (lf 128108608643239) (lf 128108608643239)) (node (lf 3375473) (lf 8781650087062056714310) (lf 3375473) (lf 3375473)))) (node (node (node (lf 106507) (lf 1035930175722176523) (lf 106507) (lf 106507)) (node (lf 90067113590792198824411146) (lf 8412634124301227360296) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 132506252353681) (lf 8412697198885266473044) (lf 132506252353681) (lf 132506252353681)) (node (lf 1080995317913600174) (lf 7674737329858134196246) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 117110136316053) (lf 6862999526919656341528) (lf 117110136316053) (lf 117110136316053)) (node (lf 132503030800529) (lf 8043744281021662281772) (lf 132503030800529) (lf 132503030800529)) (node (lf 66526963769369) (lf 9150666050922397696102) (lf 66526963769369) (lf 66526963769369)) (node (lf 2040049) (lf 8560262115688654241824) (lf 2040049) (lf 2040049))) (node (node (lf 18143888236565) (lf 8634112137980363456536) (lf 18143888236565) (lf 18143888236565)) (node (lf 104466155454634) (lf 8855419039062914973748) (lf 104466155454634) (lf 104466155454634)) (node (lf 53332690018337) (lf 7674728314962298044424) (lf 53332690018337) (lf 53332690018337)) (node (lf 3350935) (lf 8191237171017337569328) (lf 3350935) (lf 3350935))) (node (node (lf 10773348927599102173218) (lf 8412670146501176623132) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1663051) (lf 8855473083357955145782) (lf 1663051) (lf 1663051)) (node (lf 7047274597) (lf 8781415867995595816972) (lf 7047274597) (lf 7047274597)) (lf 3473785))) (node (node (node (lf 253969) (lf 1080983764853276683) (lf 253969) (lf 253969)) (node (lf 26941055082509) (lf 8855419032465845207080) (lf 26941055082509) (lf 26941055082509)) (node (lf 12544182333624451366932) (lf 8855491114249139077204) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16175194321) (lf 8191120065332397817882) (lf 16175194321) (lf 16175194321))) (node (node (lf 117658348617879) (lf 8264961083723387158552) (lf 117658348617879) (lf 117658348617879)) (node (lf 3557187621) (lf 9150638997438796218412) (lf 3557187621) (lf 3557187621)) (node (lf 1794139) (lf 7010438362724686807048) (lf 1794139) (lf 1794139)) (node (lf 3178765) (lf 8560172045895129923620) (lf 3178765) (lf 3178765))) (node (node (lf 2214846487) (lf 9150341751067296202780) (lf 2214846487) (lf 2214846487)) (node (lf 860289795624386718) (lf 9150666023434607001652) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1859683) (lf 8781623031379431981064) (lf 1859683) (lf 1859683)) (node (lf 3490133) (lf 7674728344649111994430) (lf 3490133) (lf 3490133))) (node (node (lf 88859811120682653817520134) (lf 8486511165991677591580) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 42336231399437) (lf 8412724206189379584058) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121032745) (lf 7674755338759085572108) (lf 8121032745) (lf 8121032745)) (lf 1080947480969019403))) (node (node (node (lf 1187857) (lf 6641530511643681980440) (lf 1187857) (lf 1187857)) (node (lf 4228259887) (lf 7822230229749414133804) (lf 4228259887) (lf 4228259887)) (node (lf 103367511405016791359471638) (lf 9150621006130030886998) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2023603) (lf 6493992592248802672672) (lf 2023603) (lf 2023603))) (node (node (lf 5972893717) (lf 8855355973274968883224) (lf 5972893717) (lf 5972893717)) (node (lf 105015642742935) (lf 8412553066105004310580) (lf 105015642742935) (lf 105015642742935)) (node (lf 794709) (lf 7969714090555602108424) (lf 794709) (lf 794709)) (node (lf 3391773) (lf 8781505954281794551846) (lf 3391773) (lf 3391773))) (node (node (lf 12819095703) (lf 8264952078723155656732) (lf 12819095703) (lf 12819095703)) (node (lf 15369674949) (lf 9150503894947532996662) (lf 15369674949) (lf 15369674949)) (node (lf 128108474179749) (lf 8559955859918876213260) (lf 128108474179749) (lf 128108474179749)) (node (lf 3506533) (lf 8191246189211708604484) (lf 3506533) (lf 3506533))) (node (node (lf 3288670247) (lf 8043555127638289121320) (lf 3288670247) (lf 3288670247)) (node (lf 6376005711) (lf 9150539935839179931724) (lf 6376005711) (lf 6376005711)) (node (lf 1117024664621449384) (lf 6125039689778361270292) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 1035920280117379083)))) (node (node (node (node (lf 1613989) (lf 1116991671687872523) (lf 1613989) (lf 1613989)) (node (lf 97318121808009) (lf 8043600163634562908200) (lf 97318121808009) (lf 97318121808009)) (node (lf 7583965263) (lf 9150621000632472748108) (lf 7583965263) (lf 7583965263)) (node (lf 7584210991) (lf 8560009908611962896406) (lf 7584210991) (lf 7584210991))) (node (node (lf 1543675923) (lf 8633832914803465977880) (lf 1543675923) (lf 1543675923)) (node (lf 3288703017) (lf 7822338316140471222316) (lf 3288703017) (lf 3288703017)) (node (lf 66526963769431) (lf 9150612004428334268512) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577650871) (lf 8781505950983259668512) (lf 16577650871) (lf 16577650871))) (node (node (lf 50031738724379) (lf 8634058094784834912280) (lf 50031738724379) (lf 50031738724379)) (node (lf 991273) (lf 9150539922645040398388) (lf 991273) (lf 991273)) (node (lf 122610245099679) (lf 7231916385199915925512) (lf 122610245099679) (lf 122610245099679)) (node (lf 3522861) (lf 8781505956480817807402) (lf 3522861) (lf 3522861))) (node (node (lf 1008894837821472912) (lf 8855274910680699322396) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 7047012361) (lf 8855419040162426601526) (lf 7047012361) (lf 7047012361)) (node (lf 128108608413863) (lf 7453205258689818394636) (lf 128108608413863) (lf 128108608413863)) (node (lf 3482023) (lf 8560262142076933308496) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1155085) (lf 981896874993221643) (lf 1155085) (lf 1155085)) (node (lf 129204361732267) (lf 8265096200508301541416) (lf 129204361732267) (lf 129204361732267)) (node (lf 8855446076609906966672) (lf 9150566961834990714964) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129856913489) (lf 7969930271034297679894) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14295670933) (lf 8043591147639215128600) (lf 14295670933) (lf 14295670933)) (node (lf 1080961229026328720) (lf 8412697176895033917484) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 119311441764505) (lf 5903588682303826657288) (lf 119311441764505) (lf 119311441764505)) (node (lf 3187075) (lf 8191102056431446442020) (lf 3187075) (lf 3187075))) (node (node (lf 10477894764999764770828) (lf 9150638986443679940632) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1564735) (lf 8634085131775761973300) (lf 1564735) (lf 1564735)) (node (lf 12986944728738332016672) (lf 8781532959386884407304) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3522881) (lf 8191246178216592326704) (lf 3522881) (lf 3522881))) (node (node (lf 12148088997) (lf 9150539909450900865052) (lf 12148088997) (lf 12148088997)) (node (lf 120410416455883) (lf 9150666024534118629430) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129454243881) (lf 7453340366678639755276) (lf 62129454243881) (lf 62129454243881)) (lf 3416479))) (node (node (node (lf 385035) (lf 1053965465221333003) (lf 385035) (lf 385035)) (node (lf 1351106279510409228) (lf 8634085125178692206632) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 118761551708308) (lf 8412697199984778100822) (lf 118761551708308) (lf 118761551708308)) (node (lf 16175145137) (lf 7969786158045244817434) (lf 16175145137) (lf 16175145137))) (node (node (lf 18143619768341) (lf 8855256894083166552088) (lf 18143619768341) (lf 18143619768341)) (node (lf 99517816152213) (lf 7822239241346715402292) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610245066955) (lf 7969669054559328321544) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211535) (lf 7969930278730879074340) (lf 3211535) (lf 3211535))) (node (node (lf 4228112411) (lf 8043555121041219354652) (lf 4228112411) (lf 4228112411)) (node (lf 401441) (lf 8264979114614571089974) (lf 401441) (lf 401441)) (node (lf 7181492323) (lf 5903624713299868942348) (lf 7181492323) (lf 7181492323)) (node (lf 3359067) (lf 8191246185913173721150) (lf 3359067) (lf 3359067))) (node (node (lf 127005338443943) (lf 8486529180390187106332) (lf 127005338443943) (lf 127005338443943)) (node (lf 114912724082885) (lf 9150611983537613340730) (lf 114912724082885) (lf 114912724082885)) (node (lf 128108608659625) (lf 8191291194421656813580) (lf 128108608659625) (lf 128108608659625)) (lf 819740897712504843))) (node (node (node (lf 2214731785) (lf 8043483061248158040088) (lf 2214731785) (lf 2214731785)) (node (lf 7449468971) (lf 8412526040109193527340) (lf 7449468971) (lf 7449468971)) (node (lf 122610110881943) (lf 8486511200076538052698) (lf 122610110881943) (lf 122610110881943)) (node (lf 135255098540210) (lf 7969741125347505913888) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 5972893705) (lf 8265096191712208519192) (lf 5972893705) (lf 5972893705)) (node (lf 1107989974220161174) (lf 7822338320538517733428) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 696349) (lf 6272631650169745866760) (lf 696349) (lf 696349)) (node (lf 3244321) (lf 7969885243834116915238) (lf 3244321) (lf 3244321))) (node (node (lf 1318945) (lf 8855247889082935050268) (lf 1318945) (lf 1318945)) (node (lf 98531217821735768159698950) (lf 8412670160794827784246) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 125909249589412) (lf 7453160222693544607756) (lf 125909249589412) (lf 125909249589412)) (node (lf 3424615) (lf 8191291225207982391364) (lf 3424615) (lf 3424615))) (node (node (lf 7046766631) (lf 6715425583125804515368) (lf 7046766631) (lf 7046766631)) (node (lf 7449731147) (lf 8634040108973627719756) (lf 7449731147) (lf 7449731147)) (node (lf 1630363545429098538) (lf 8560027921910960783380) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 837764092583575563))))))
set_option maxRecDepth 524288 in
private def p37836 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x105c1c24ff5882e01d27f7c29906a53f5e81a86ef208d277e174832506991f0e017903f208d1efe14c83548d83038c823430381ae1a7c17e42fb85f619dc181416182c21b023dec027206d1eee01389de8f6b055c81e448b8916123211bc03b046d1eae1fe90588f5316c47fa47a5812e3f5a3cfc157213d1e560ab90868e1b055c3864793875e3fba017c023005d074e01381d2847300ec11c41238072048a092c0390249010601b804086ff00a41bf41d7804e075a0edc02703b5075601381d483b3009c0ec40cf804a033a065c0250195033601280cc8193009406443bb807a0eea1dec03d0779010e01b8042847700ec11d477f8f6a1ea23b9c7b50efd1d6e3da875a8edb1ed43b9474f8f7e1d3a38bc7bf0e2d1bde3df86f68e831eec842473f8e821cfa39ac7410e691c7e3a0871e8ed71db43b547578eda1d5a3a8c76d0ea11be63b686f88f171e7c3c547818f3e1e023a5c79f0e951dd63cf87748f231f0c3d247858f861e123bdc7c30ef51cde39b87948f071cdc3c147678e6e1d9a3a9c7370ea51d963b287928ec71e443b1472b8f221caa381c7bd0e0519c63d586708f4b1e943385035804e40d2823c0a1004a411a7e5c0951f953f6e04c8fdaa15f05ac08080d4a15b064c35e471b8f3e1c6a855c5630c2142a60b5810501a90c9e0af802705e20c9a853c54f0881420e0fc9082a14b149c29490a3889e13b2841c081210542860ae906585de1b5236ec50b156d1afe042803d20ca14f435f86dca13f027c06f80c8a13b05d44c1509b94f60c5c563509982d601d2371c5bd1ff9019e3718066a0cb0fcc83250978136425620480749307026c3d6c40b00e91bb61a289828dc3008c03380230dba1b843dd87ad0d9a1bb401780c903da0ba40f149df93be019a81ac27b2069424e04d90908e9b1ef43a65091850e01d2847c2b500e94136033904d019542361448074a1170bc436a508980da0b02843c02301c6032a842c6dd00cd40de81b81d4a10703a436a47a78f7e1e9c3384a178686285a840c6610581410601181f3005d1c36071807f03f209d436ac0230daa1d9438681d3000e410236ac0230daa00ba4efc9df03b10af633082bc8e271d94389507f82f241f623f80d68e931cdc3a446df8dbe019a36dc6d10db50c9e05080c8846f0c9c11b507b82e641e61458352a0ef05a40a850758f8a1cbe3df872ea0e705cc14a83528d8f1b1c3a950718c2a16ba837c28903c51d863df87608f671ed43d946e58dca019a3aec75d0eda1f2a3aac7bf0ea940760f082fc8e5b4074396506d8d16142c359435782e60d5a835c2cb068e0caa3e0c7c30f824092834cac70a1a2aea821c40d00e91c4611c806720861c42384c7ad0e111bfe37f86d18f5a1b42833c02500ce413406750658112019a831c7c30e591c8604c854f033d1b663de86d885531c8415446cb8ede1b2c3e086b2a0c33ee43b7505b8ade40ee338903b0edd412e3de871093bf412c3844965804e416a373c96512f606c44ef46c780ce1b1c373505f8dc2019a3a1c7ad0e85417638687650e8d416e0d381d4a0b30d9c238837ea0af0094040820f20ab03a48195053880e01d2828d04d00cd41268248066a09f1eb4376504d8dda412e3d686e0a0931b8c7f580c88dd31eec37446c1804a1b0281ec02500fe038c819c02f00ce40cc3664705a07a1c12823c15d019141163dd87048deb1ef437a50438f7a1b7a35fc6bf0d871bec0c446c18142019c36e86df0dc21afc36086c30df61bd437681890246141406546ef8dde1e443855041819200bc81fc6e9207b1eec366503b8f861e92362c6c50e1940e63e287878f7e1e1a81bc70d00ce1b143725035834e074a390c0670e4240ce3dd86dca0630a540f1502f852a0792816c7c90f3b1924364c6c90f3940ae34086b11f773eec3514351883a0f921a7c35100de0d3a814c0d30601409e34185c10d45409634086b28e4b1efc3925023815e407a810c68f06fa11ca80fc2cd05c529fe18b8a7ea03b1b2c39c501b889612f480a50198d1a1aca80bc0af2025405605e845ea0270b3c1715011889612fc807c0b108bd403616780b705c5402e30d837d1f191ea63d486708ebf1f0c3af5009812e0ae23acc7c30eb1401e123833a8e4f1ed4393500585220912801c28f048d40061b883e49fff0f0c1f24ffd8d5e191c221c7c10f861e5a21cc43900da110a6e5cdcb04ae3cd27fdc339067a3fe614882469fef103c1e74ff59fea352c1cb8d429feb3fbc6a7839b1a813fce15487050f761c827f8c06900da149a7f7c3ad072a351a7f6c7451fd71e44377459d870a16542ce867e9fd30b3c170448b8d36122c7f3c40f07093f9620783829fc710441e74fe1883201d27efc6730cf21232291c16f0a453f7634a86aa83430fcc215419b834201a40cd4fdb8a923f6620584409faf0b047eac06f03393f4e04b82be9fa30a3431c4fcf881e0f1a248c4910cea122a7e6c40b088201a4293452583821602290c52500e214827e5c40908813f2620483849f8f10241c14fc58f621dc63df87709f8719f433a81e106013f0633e867502e205cc17f4fbf81720b8a7dec5a31f653eee3d78fb98f861f027dbc2a30c9d3ed6165834106513ece14781ea9f63128c2598b8a9f5f0c4418f8a21093e28727d6c311063e289a7d5c2a304b13ea621184271829) (ReplayFast.packedGroup 6 0x21a602a815090cb0bb4712485d8ab215ba42ac58f108f1dec3b748438ab2416a36cc6d90c91205e05782e28fef173c35147e7889e13a21f1c6190d6104061f187e7020221b427f84fb10850f8e1f187f68fab19e42bc43e387c62154080886d09de217426284f1108d0f8e080886d0d7221748a083e3016202f43ea8315102d213614883549087217442384c50fed1da6226845c87c7040443683e310ba13e427b8843108e2024226913d0d6e125426484bd08c6219443587d5109a0da421385c9030e1a2c2858ffd0a7e185430c876910d21dc41e1856d0aae182a8a4c4c510111fde080886d0d7221743fb9140a28f158c2bf91438786005c1f647f7820221b435c885d0fee117422684ef10a944b62b6876d0f11448602a826ea23f06a417047f7803a1fda885c3e108711fde3fb884707c613dc42e4de18f1e1c7c7d548378cf615fa3fbc80910aa0f8c277885c87c7040435c886c820304043fb884707c6125422f844b09462132404c44d08bd1fde25683e38fee21941f187b10d0244b23a7c3c321a90f8e3fb88650f0e0f8c879886887c70f8c3a786bb10b91d3e3b0872f0ee21fdc4328101007200ec27784f909f613dc42a88430fce211c1e1910b09da118c0958369106e0cbc2e6866d0ad90f8e3fb886510d6171c3b0877102021a0435080370e9e217427b88472216118c22f8369092a13e42b686a31086155c3db86c90bde109c32386150c160f8c1ef8de08e9f21ac080880910861d3c27e88468e9f1d843a7803d006e442c231836908460f72404c7f710ca21ac2e387610ee2040401c803d1012211c885846308be0da425d856d109a155c33584dd10aa0f0c308860b09ce0a4c28a8638a21700e401e8445089a112c42a884d09bb143426e48098fee2194278885507860dbc3fb88650b8e1a0401c84f110aa4354426849b0d461ebc7dc872f0ee200ec2b684ff0aae19b43f3860b065e185441b91210d611fde3fb87b10e2e1cbc3c3914310ba447c4048842a1fb11342314809807200f401d86bb10d644944349147101243f488e8836a1fb442c12087e7215613d487e5147806e00ec881511f8fee1ec48a1885d0e5e0404279850109fa21543f38847089a447c22f8837025615440a55145859e0b928a1c101227a450627b8846a27f0154095814ea27b13bc27c885510864456226882b86e2118a3fbc681222a217425986a30bae1fdc080882aa277034c34f8492a2731a7c17f446188961182897c1c105cd44563409115225d44de2bd9123803e15e288ac101092a12b42518847109a444e225845e90570c5c1888817105607047cdc2cd05c9040608088472226445422286792246219489b87b1003a3e6a89bc0a30eaa115c1b49135803615fa891d115088a444c08088470146448c3d8875506de115a891d1130202211c27b885d0d021a8c2e39122a26704ac898c3c309d94456080884709fe1f9c88a885522621ec43d7872f1f72447c41b812b224213a42819024a2630404423911309ee2174340912f8d46174c8915113820212b44234f9b8d021a8c2d8801b0b01040688a88550d02113488987e71f3613ec280885d10860404432837108ba125426386a30faa16c42eb831b0b021fdc0e088168203444c7cd911510aa1134340810108ba1254896c5cd0d45040688987e70a02210c27d885d1f36445442a844d0d02116c2e686a30972128c3ea884d0a26435424583df020215527cdc7e71f361ec2895c3710afd3e6e01b80a300721bdc09f87870a02210c27d885d222a215422686a1007a00ec35d886b030244942e987d510d2131c1e1845d21aa0dc42f7884d09463e6a88ac4f509e24452894c69f01a60bfa88ad115108d449e120833ca24b186430051238d7621aa890c33f02560ce416883451055447e01c803b223b0d0c196511b8786139a88cc69f01a612fc2465117825613a288ac7e7222702f4058881706361f52888c3430d65443e1488352a21b06e4864510b80aa09040e4826ca21302ec2315107889a139a847c2ad211d06560ca818d00e9441605e82e4a2070a8c12d51018e361cca87fc2410c1943f61e18854a1f7158c2bd50f984820cda87bc2cf066d43d6164832ea1e700f401d90eca1e302f417350ef8f661e2221bc40b086e01d2876c55b0c050d5e148833306ad43ae01387470e861b1482f800303a943a601e83ff0e81439e0458074a1cb1e0433850bb813242ea3cfc16f01321eb236bc02500f643943cf86e90dad439609e8040a1c7159430550e1a1c23cf41d48f30a1c30e4c1ce8f34a1bf147486ec44f09cd436e0b8812e857b088415e50d985da032286bc2cf025d4356227851309cd434e0b48141025d434614582bea19f112c22e50cd82da0d4a865c1a320821c140e950c9859a0b82840c09b2101431e0bb8074a18b05e406a50c385de0322860c63d0c4942fe2b1857893bf09ec0d3803b004e417c37287090e26277a85ec5590ae142ee2a4819ca1730d54168833ca16f0a2c0bd89829fc305ec7f046fd8c5201d236cc6c90ce1010e0c480430db21bf285ac41920790be617c82f50cfd3f8614c8fe0a1671bbc0ec50b1881614a237fc6ff0311427e20a8382a10f0bbc823508585920ca282cc47d07053fce13a85870c823fcc0ea46c38e821b0a81ec2990c710d36174834c93bf074c4ef823aa06f)) (q (ReplayFast.packedGroup 6 0x4a7e3108b4ea53b0c5c4f6529b852618da91ac31f14211bfe03f86fea14307f485048558b662152021c07b008548be3449234a0cb07f48325173804e45ca8c0c4bf23013fce0fd8ff2a10709d48415223883a488a90fc39f243d48b6916922ea3e70c848f9516b851645aa8bcc16f22f10af604d82bca1b3058c86c44dd8892137211bc27d046d1eae01487aa86cb0fcc1b25253821e494a4b1c17512c54a662d9885ca2b30a5c8ac529782f61efa85dc16f217513860ba84e08b2f165c6f75295851e0912949c5e307094a4609584eaa51f04ac946c4e90cfa0cf2945c419052601d2944c41520b14a1e0d8825ca50b04ac92b528385a20bf2940c68b0d5d16e62dc81ad10b949fe14481e8a4fb0bbc938527b8cf616aa93cc0e30b591c160ec8705005d49de33e8300a4eb0b3c19c5273842a41ba938c1a303e2074a937c41902f6149a8fbc1a723ed49b61908317116d380e7018e64a4d721ec2568888999723f427a887a81ef03dc66552698136025c2aa52678b9216f42e98caea4c7498c34f869d2279498e20a867f07060e142d0926284cb023413282bea4470e6492347a9a4461ea2932c21f2457024c1604793a446353c3c98d54a44748ac91152638d3e121c18052618baa174c534525f8ae649768dc8648a4b71bbc066525983460a040e95257889a13a27ddc175025d0eee3408fbb0d5d0d961b283d3077549562cc9036808301e4020802e89cb13940995253812200d2928c0f900fe00ba4b1c41109c6149a4a8c95124a225640d78962a4a306ac0d6897892a3250c4a881b1128918d60bb83548c6718cc039863490ab156442e861b10a937be10d828903c906de0d181d3036e1c0c3834cd399a603a46f7520d81264832901c58b2405493e1c68d4ca44f068c913504d82ae0214826524d85d20d5a7f6cfed06fd492e0b2924988e2032a923d247074a0eac7c552479ee60ec47bc4043827a010a922c579248719e4231524189aa134c91fc44b08c533ce6788cf5071a33ca66ec38d19b9487e1cb921ea47b4574323523b85e21c3237fc0e30dfe00ba91cc5610af11b1e363842aa46f08d47da52358c361632919c61b068a45b2918c08103f209d4819522fa45e3dd41d98f78a45f0ea41d58f90a45b0e4c1cf839d1f0948ae1ce8399073e3e7a914c1a70f79259613d8964a19707cc86551818d3e4602913c1ef2411489609592069d433a841cc8ea2a447488c1d783b11f21488e7c383b31f1548863c887ae8e8b1d143a18feb20be0004065521f872234da90ec5610af5486e33c8673091d48662fb85f50ac215fa90bc5590ad916b6140908a8b5316b433985a88cdf19bc3348472a42b1ba4064482b889620aa8bac6810d5d33961e1860a999f01541f74ccd8686409265fc15d22e932f665e8ccf197604e46664cbd997a32fc09d8ce4997b04f409b8cbc9f4f06c42b94305867e0c12787c0ed19a9033e0ed86ef019d3c3635b84409e033e9c7868f010b0a3c3a7d3cfa71f2a161c7cb4fa78b12162c7d34ef3868a3bca909c73f0f994846095814aa41f071c41bc83705c148361128034a417181c30485a4a41309d43de506581d24192903c2d1067148160d1920385060752900c59f22f547fe444831710ed47f631785650b4947ee036806b0c7513862708132a3f3057405080cea3ef09ec0ed51f5877e437a8cfd19f0c4947ce18e8315142947c61bb9134a3df0c8446f51ed882618141e451eb889e47a6334866709d2139c08e83b7065646442fe51e7823a0edc27551e5862e2caa8f1c0d7060947863b8856ca3bf1a0c35151dd88961a7c33f51db86de47662ad856ca3af034c34f91d5889e139c7f38492a3a705b48ab51d18f32193a8e7c14d002a052a8e6c3c307d9472e1e083eaa3930fbc2a6845ca38f18642ad912d0bf9471630c91610ab61dbc3c285fca387185c2af85fca383015413551bf835a0a7c12f51bd898e20228ddc29b0c9146e63b6879aa36f071c13651b58eb211d28d9c1ad0ae546c621186469de738bc1778ef2a35f17940f551ad9f721ac28d5c17f029946a630a86b0a34f1a0435151a58cf60b828d1c7750e51468625d9112a33f1d94372519d9bea04e46b0519b8ab615ba8ccc5b10af5465e1dc8602a32b113427651938d92191a8c8c78b0e65380e701813b1b85463e7328e9b0272370a8c6c77f0f8d462e14781e4a31340fc0645187851208540f2518594820db451851838cce19ac239518181a6112c246848f22ff10541c2517d807609cc372517b842e07928bcc5450a5145de1ff83670b160dfa8bac0a1209945ce140816720bd45c605982e681d703ac066516f82e60ccc097516d8d121ac28b5c09722d305b403a5167812e05bc03a5165882e0e22693c28704c2091268dcd1b1a4e07f47764d1b842207dc1078d1a8f831f043d75163889e445a80ac4bb089640528b0c55b0ae10f561ea83d31ad5457e324915d8d921eda8adcd7301d6356a71ec099011635c271dce3b1c7a161c71151598b4607aa36dc06b033d010636d8040a2af0a4403a51558c1a3fda8a9c09f01423572826c02520994546036806b0c6d453e13981a504a208e28a6c07303c9452e0b880daa28311f489ec415071141460ab90510199416e19990049e3f17fc436c33f04660cda161c6670d5d0aee161806b057521ae11a86191e3d) (q (ReplayFast.packedGroup 6 0xc5ca13cc3f09de3122a12c30716f9508e159826ea8431aeca1052bfa55216d495f5421a81e2c544d2941f89de2c4aa0ed2a9207250524e4c4ff1391506e27884fd16054c361858b6ea46b4c3491a541989e213dc640540f8d6e503a4e4c4f109ee2722a07c6bb281d505e19088bea82b188434486aea7eb4fd43d8528d83c24a32a07c9a5281e0c5ca09c4f709e23212a08c31314b1503e4d2940d89e213dc597540b89e213f427b8c02a17304c485c833aa81308cc87654078a161abaa02c69905f9500e87785fca7ab13dc4c652f7862e265a968c7b70f0216324d2c9a527aa4b447fc92f6a8030e4433753ff8abe188497a53fd89f631229fdc3750b014b4635d92d0a7f30c5448052d18d6e4f549fb84fb25a14fde27d8b14a7eb1e1c95453f389ee25da9f8c67d1ff54fbe1ba857ea7db19ec7fd53eb85a24fa634e8300a7cf1adc5a153e586ea15e29f1c1c327694f5635d93d4a7c301bc0cc53d5a7aa13fc4d293e11ff304ac94784e90cfa3fe29f0c6b727bb13dc4ee53d5862e13fc4d293d50d7613dc99f53d58d760b4427b897702564a3c7fccff906714f3e34f80d309194f168019282a77317348ed53a98306060446053a38c422cf297bc971062e1adc4df52d983524ed2965c49b095631a2954c55f0c4217f2953c6b1207217f2946c69d2505269635b89a5251a04ac35d92a9259613ec95352cba5a22c52954c4f709fe1adc9e749a5a7460efc35b823d25ee4b2c4d292d909f626fc03a92a927520d2c1888986a5b3269496c86b727a94b664d293a325961aec11e8233077e0edc58a8c450d0201d495493a909d20d2c222867916fa4b7c1638c410ab64b6487649a5a7460efc27b84ff134a4bdc35b86bb13b9269627f84f727460efc97b86bb278926864d293b9134213e44da53b989f614045f649a589fa13dc27f89a4a7474e8c35b93b927ba4f7e4df850117ed4f769ee831712e14f7628093db862e2bfa9dcc6b709fa13fc9dc896ea7b34d7c9ebd39f163d4d7e18b935ea54f4a9c4b853d58d7631229cdc31727354f4e1838baaa7a316d48ef53cf8d764f144ee5313a6264e7618b939ca79b4e4c4c053cb862e4c2a9e4c2b3037a09a29e3cca9062e2cfa9e2c31712ed4f0e2b693c19f8a469a9dfc30716ed4ef60de85e9056608c4006826ea7770c4c51c53b9862e26ba9dbc11d0fcd4ed62b085db0af54ece18f8a02a76315842ed9136a75f101c1e453ad881e0f229d5cf651eba0e347ac53a989d24e9e33e8338a74b18848b653a382560f2435d806d00e2013c0a7814d015a067a9d0c307062e2e1a9cfc307170d4e761898a62a7370c1c4cb5399860e2e829cbc67b25bd4e5650a830d15dd42e609890b8a7270c4c4ab508fa11e4e46029826a9bd736346ca86ad1b2536f66f18dbd0c8a37aa9c7c3df080e117422683cea71b101c22053898306060449252afa55e4e2294fd29f20553e5e3108f96a717470c877934aa7130dcc0299387879e101c1f75385862a24d29c1c37300a60f3c21783eea70301c41aa537f8642247a9bec50b18bd4abe22692af25f70dcc88452af889a13a497d92aea5d30c5c97452fb877e1134954804d06e60fbc231809b25f54dee148937982e60d4a9bbc31314e14dd635c8b54a6e71a8435e5371863e28129b7c07102654db61888bb0a6cf109c9b3536b862a24fa9b4c6bb193d4d9e152864aa6cb15e42bf81bd0be94d8e3c28796a6c31a341a286b0a6bf0c4456f535d86222b8a9adc18b00e94d6620383cea6af1aec59d53558642230a9a9c321118d4d4634b8488a69f07c42c7534d852609329a5c5bb23bd4d262e986a2a68f186c2dd902aa68b0d145755343813211029a0c31115d14cfe1888ae4a67b0c44576533b8b8e192299cc4130c6d4cde2ee856126414cd62de8b40a66717ac0de8580a473177491c53318f0e4cbe3cc8646a65b109c3234f978a1a3e5a995c6890c361aba994d2990c9207bc2c752cf83524b3a98fd31f18ad4c9e04d82c0a64b0d2c17f5323845e098411653218d2a16927cbc37d1f2d4c7e30d8c50a63b0c4c1838a26a63718643108ca2a63318643108c52a62f141c2858c26a53f186494f47a98952126459147938f521e4a98ac50d18d54c4e505831f16854c461838ba2a61f0c1c5ca530d86260c5c537530b863e2512984c55b0c061e243b691daa60f15e4982c65d07dd4c0e1898a66a6034bfc1375235a46a2d5297fc28704994bf606d8118a5f7006c13752f980de067a97bc05502560534274867d2596474c19c52f586fa1632979c6190b8e0eea5efc34317bd4bc61c185aea5df030c23a52ed8c3240aa975c01f07dd4ba61838bb2a5cf0c1c5de52e5a24a1864971c78b0f921ac2970c31115cd4b7e1ba92dd839215fa96dc31719654b2e02692caa5b31dfc3c452d7863e284a96ac61b22d94b4e0b48074a5a30c5c62452cf853609ba966c37507dd4b2e21a82b525930fbc963c01f04dd4b1618b8ca8a5870c2c5d15051804a4142960c1c904dd4afe87791de94830c4c52051d1884e474295ec5c923b54aee2e4856ca573127461752b7862225b295ac18710ed4ace147824ca56302ac0c18dfaa55f0934037812ea55b0c4457552ab95da0c445ab52a9847a04b403a52a7862e26fa952c34720d64a8e83a86b09c1b37ec70685391c1d4a8646583111169) (ReplayFast.packedGroup 6 0x48e455c942915951ce61838ba88cd34a147fb83b726a21af4a3e86690e7250ac1838315174a235c2ee84c91fb91ce61a28b97171613cc2868b71283a1ce2334c669250a3fdca3e83b7183a0cfc1a4933905b60c5499b8619285631fc63589270a1a02c470a52a785a24f12415c6190d161ac2334d2850cd220ac05891c3860e0c5446b482b876e0c1c5cb84f316e20dc44159239171650a45d24739974a0dc491c466985a21a6439c93c505a23fdc1db833f06924ce499b91c30e4e0b7433686690c324a9aa41c37128f31324a3c51c38f121c648e180b10e7b0c5449347398d320b449e282a31fee0edc19f834926724cdc39e83610e761ce43c38fb90ebf18642fe86670d611cf605182a302fe052c0a8811d007e097c38a875f0f0a470c63f80f109ba249c8088c6a8e330a8c38c873d1f56097c119803f066e054419f948182fe0d829a8d285190613cc60983710d7a48e4651941d0a1a51f463749d9a6a213dc4ec5351a6a23112a3fc4c3278f17947ee500b8cf24bc279bc5eb0d55221680588851e6e13dc9a8c4fb1375402e79b8885188a276627f89d89e6f3fe444289c312cd3076168869927892786213864a938713dc2778c3a92cf506462248859e6e4a1411589c3183a22141b484fb12ce27ac4f085c9084e3d1e7d38c218ee21e647db4885983a13ec79b844d08ba270c18b928512ce27b44f081b1110930764e183171e6e4a145668ca919364f1c0d88373089a0efc94289d90456118c22e84c9286600544948ca707de110404d809917ff0a8c0c08e7693870c5c1158f37250a11347a389c306e24eb41e484391842104c27c8c2326a24cdc2138bff201630724e1cf3704564a1418b8f47089a270c22e547b86fa48ba4e1c4fb13da27ac91c84bd13ce270c8c9c4270d12186c2de850b1ff93d1e2268ca7159a32a49e3837108ba48e425e9433194218cc7f38c6d0b02186c1be85eb1dba06ac52f4c21984214044f54f3f884e464a79bc3cd06e63cdc79f92fb28f53cfe115844b079e01cc036840709de318c2858ac319260afc15184271e8d3cde6408f3709ea276279bd2fb045632047fb844b079e31b4039806d080e14345668ca7057e0a8c79b8f47071a3cfaa3ec44b26a14d6633d8ffb079e01c497d8130a53b08ac35e4f898b6215e2115c6bb253a08ac1e64f7f81624d4a6a6cf7f1f120e4c6a6422ba53a08ac9ac8b3509de2cfa9acc9a5253a1adc9ac831713b951ee27d84ef139d51e60588464a53b1aec35b929c910b276425e84c91386066c442850b030e50cc73c53c7982214044ec529d934a08ac94293c7253a13ec4be529d89f64a72115c6b704554df6283937ca8ef0d148365475836206bc4fc5351897a4d42a39c50b283951c618a8922a8df51bc27984ef182951be64284f9181551b633682dca8d702c42695469868a2e829e2d3c5066d519e64684ef193d519600a83eea8c70d5480354618a1a141c63849dda8be321427a89dca8bf13bc27d89d2848f2c142798b2e845708ac12383cca8bb0c8445a538386422312896c55b255216d48964247934a08ac9c18246a8b70c7c5034247934a08ac1239359a6b25166028945786e60fbaa2ac14508c5514e59884ef167551461888fb0848f08ac123544fa89e25dc27a8b2ea89f13bc27d8974a89b2e8c2778b98a8973f143515443836227daa1cc3ad074e0e6c7b953f58a1a31a285cc67b066d091e1e7807300e2091c85c53698e4e1db416e943f0ae14afe22694428457269494293f526d24fd44d29285257e26949fa822b089a0dc42319285287213ec18a80b523fd51262f48580a8730dc422684630d76512a9fac22b134a50e418b844d06e2117424a908f250a0edc35d944909f625ec9fa9026a8932cf49fa9448a88b0c5ca225449a04e2cf2847c5610bb615e2115c9a5250a08ac95f908f26d24a14226943b288f0c548ff543b86e602d423153698d7650f2847c9a5211e08ac94292bf26d213eca1d86bb15a206c427d855b089a0edca2687890bfa511ca24544d8eda45841b4846328970c5405a892ca88f13ec30a8621194a0c4c18a830714c624b45d585e3097e07847f285a8a8771aeca1d5369a50a279427d9368a6af0c1c54b52bf8d764aba115d08f062e2694942944526ae512c942844d09d225e42e6812d092a25e42ad83b7234e4afc18887b112f625b43b887870ade15b42fe81a912a20da430a85e303c2118c2d4800f002a08ac1f782af212d4d5e4d29285288a13ec9ab944728972694226944986e61172a23c3bf0d761134274812d023a29f42e684950ab60edc95f91a7167a1ec43b886f70f0e15bc2b690ed035206b412a83691416118c2f180a3027e0604460810d046208b415b908ca88b1aeca1b544388ba0074404544186e6118aa1fc3690146118a957cb4309f62602847d43f134a1134274812d255e0efc847543f934a1aec9429439287b50ec4d784f913b950ee28084fb182950e618b9438934f50ec27c84fb134d50ee606850113a950e64d286bb250a50dea1b8b050a0225daa1bc4f909f625baa1acb070a0225e2a19c44d2863007ca17c01b08c550b618b8b1aa8571884954903922d9269635b89a4a8531434a0e542185a21a6433f540f96f613bc5be49b5955213bc55549b3936613bc27a89b4936730d427d89b2934b1aeca079421134a)))) (q (q (ReplayFast.packedGroup 6 0x22b455b8ac3030e128434586190d5e1f2c3b584270a7d14ee36d86b709de14eca8c8921293e0c5459b453b89de0a8ca9b853b18c6242c30c89e1030e1a345c48c1d067e1ad490983608a7754dc15184ef0d1614eca8189e18c321abc3e486c913c114ee167853b253a270a29dc2cf0546186478f86af0c961f143e6853b2a771c5c39f94d2aa6f0a8c277850b0a62318c30c864b0f321e8c38b873f2a6d54e6283850b18c954dea93818729a60c54a4254d385460d84a7c94d31f5554d61898a54aa671864a8d553189ee26d236ec5070db954be345868d15c154b6058952b8992117aa94c227235e08c2a93c5070a16242a971d2e32a35549618a83070626223aa8dc55b0bfd4fc618a891a8db704ac36d93f122c6113c28e83c909d94fc609593f12a451b6e095951b22c6147c7fd82d100a2518ca8e86db0299546e09593f12a35548e095911709da0f2ca5655218c961cfc29d8360aa3f1c7c3bc551d815a01440a7551b825613b488b83bf079614a2a8cc4f709de30f2a8bc4f709de30daa8ac7710362466c4e1541f89ee507aa89c1ad11195136183944caa230c54499550fa372193a1f3c41d07cd543618388d4aa1732245618c930ae61db438c550982563feaa83c55f0d22185c0e8858eaa0b16dc42e519582564652a81cb35062a247aa69c1a91fd13fe6246848f082a149a334c06d0a510c6e18d812b2a0619a435b8ff929a60c6aa81c31b29e304aca78550180e210eaa7fc3111751286618f8a18a9fb205c49f54fb83823fa2a7cc33f046643da1a8c3b706a153de40b8928a9eb295c18e8920a85719243cc942b0f2d53ce1db836907c950ae3c38fb9285553c61678ffaa9df1264257890ca9db127425a88faa9d702e40e582e4a9d3142c99554e7854a27daa72cc3d05462aa2a71c019029d53861838b9e863752fc18d4ff99ff201449668fdb0299213619e884d0671537e1518648a9bb04aca6c431b86362faaa6dc77b0f2d304e27e8c12a9b30b447fd54d7893231b2a6ac287066d3c7e3cc87970f0e3ee435786b50cce3c7a436c7990f2e1e1c7dc912510da1d7a647c4f909ee2bfa334c669191e534e0958ff91ff619f4a68c4ed299f10441e454cd889e22128aecf5122ba4d2aa05c5610af92faea058beaa99740041234c8f991e19a4a0d831b29932c4c2778b14991f19a46474beba99213e42778beaa9932fb42798c34a98f17a40e18580a98b12bc99b54c386220c7c4ff52218d06157c910934aa9831a1c3418b80a59b014496654bf80a20dd49c354bd85420962a5dc4a9175519a635e83750cd152e6a5c8b4309522c7aa5cc4b3095a2c52a5bc4ad16f952d618b948b860e522a99bc92d09522422982c31311454a86a4992a08cd319a499b8051260919a618d812b024e19a4293896308160f92a57c3991e791f063e091a6a7472cfc5a193a3077552b62088528a95752b425484b3295552b6a5784ad295952ce2778c3ea963052c8a58114a95f30a42518c48a95b126463854ab893a30caa54c0d705f519a64d2866886370ddc18d54a79672127c59054a58abe185c2ff54a391960c3c577546b88ba51ac231431b863652862269108a93f0b3c94ec0bd05c50c6e94e831aa90b142c2838b20a47b108c91e431ba90a0c6aa4ec321118112de25b88c1094e2c8a25bc4b7093e22f27cbd48f067238560b6814a8ca3174c5a9431b8d7a0c6c26980bb08c90c6e2908e15211e0c6c05884630cf215e43288f97201a400627c84ef16053e5e1c3900d0a422cbc5918b3d1f2e2cfa70ad0011c2a08ac0e5912aa93712e4251890ca93352647b3853d1d39526629b85351d31525e29c8f44a92b3a6c7b285391ed5524e18b8307062a2382a48c4271f6d523e0a5814f0116067aa46c4f909de2dbaa45c31314514e1e9c383eca9130fb4047844086370c6c226812b09da4a14208910906e20f22a43c377200d5216225910886370ddc18d547392464044633545592424044632542b8abe188478f916c86370c5c18d946f253b02ec94e431b863619a2a14c5dd0d55507634e81e10ac2177c2d35001a0020fb432e85790cf219eca2a8ffaa03b1a7480e53ed860e2e5a9e2cabd054631743458c1d067e1ac43e486c90846192a940c50d25014e3e34c84c90d554cde9f68578a61b1034220529d88ca118c35487d4982313cc6085007889612f422e4f518c3616ec3234f3f862e4f4a647c31728dd2b061bb908e910b16ac2d38729882e0e0a334c05107d90c6e18d841112c6149c1e5c06f02f6401a18dc2d5110a0edc9428ff70cd20c6c94e947d0e520f2c209933709de2adca398ac0863719a49428ff7110a0edc18d947d0e520f2c209933709de13e45fc947318091ca61b88e150af21aa49c7845d08ca0fbc0a293f0863708ac4428669191e4a1427c84ef1ea20c6c986946e863718641b88e150afe15e40d485b1278a404491f80a306360b1c16e8f3f0e510c6e5d0831b11a94f1670a83710af216c430c93c50d1a0c2c633850b084e3ff29e2cba11712142c24f83ba9ea32e7c1858c96991f4a1435e8c1d067e0d2499c84ef09f23fdc99b947d076e50ac6308c05191e142c1b88e150c320a8c2bc8f510bd60aea334c885045619a29acc50d0d5d0c26184892ca6a32e5c2798b709c2b19e49ac4669a50a3fdc1db8669157a0f341b886bd28fa) (q (ReplayFast.packedGroup 6 0x13b428e851f28c601aca2a9442a9eb1a7c81454f189ba5094a789412a9b313dca1254b3956e2962a12c4dd189252cc26e8c49284a2c7c095830729b22e1aa12d4f12965506618b8b3aa7db0c5c58b53c5a7a62d0a9dfc31726b94b9e9ab8a84a38b4b9c5aa51ada77e2c3a8d5d3991671326e18794fc99030c44190881711a11b6e40b86da8b9f173c4b34c6d862e29da60ec01d07dd259e3518fc523351b6e188830f121114ee19088d089bb14ec18d84dd12ce303436d84f318f9300e1898a5a97f713c463e49678a760c6c26e86b7193a2fec63e8967174613c4620901b180530468d687969807137429d831b05a24a7459d8c9b0c321a6456482a318d2143478f86490b620c5435584c91249259e26e853b0636259c80b830f12492fee29d831b09ba2b2435b8c9d0546326c09594f518d22fec1688c1d067a0cfc30c868b04661ac43e287cd0e2e1cfc12d8361007e46aa5fdc4dd0a760c6c5d194f112cf0c1c59d44dd8a76137436d8c8118221b6c29d84dd2832311480d896693c3186c92f49678a7613745668967167e1b6c35b8ca7283231141518c81036231b4345850d060e2e9c60e833f0d661f143e687170e7e097c1b0803f062a05fc49480b102a1259e167929d09ba14eca78896689bb2fec26e86db13c22faa5fdcbfb09ba1b6c29d8c0314fa2af42788aab20220c544574c0397f614ec35b84dd0db6300c5a091c5188e404494051c58d6e13c46414c0397f6137436d853b1806406e22592fa98bb10741f54c0398ba1a5c80d82a309e2186458a81b110560f9c51f92a7067e45b435a8c430a06300caa2501b89e2509262ec697165e06c4151861927da0f9c4158a53254e0cfc8b686b518fe140caa08c038986034c7e193ce97f7137436d853b20361adc5fd8c0309e2311a601cbfb20360b3c17081a909e2186441581bf147d2fee16786b71906186417081a9105606fc529482b8b960a9492e919a8e47156c22387910ede1c8c8b0845505b9137636d853b2a7e13744158c1d067e091c5f58c0309e62a8c5fd81b10d16143435987c50ee245841b49479062a23c2601c4dd0db614ec4158c0318ba1adc6414c5d8a7618649e2482b8a761b6ca9f84dd2a76091a26ec53b2a7e1b6c2ad86b709ba20ac1688c1d067e3174a8591c515722b3c34584490a1a1acc3e287710f4e0b5c2e4919aa38b06c48e28c6f0d16143435987c50ee245841b4947925030c5449551c583620a8c30c83e70d6a136428692812389542e53e8b231682143415186191e3e1724324528186d251e4aa34c5d965e2af46418c5d03620a8c30c83e690571adc2ad882b14fa2af455c8acf151e1864224936119261f1a415d52105464fb430c882b03620f9c9b0928117150f9e2ad87c50f921dc438b87870d92458412f85fd07ce192a415cae526c21f24364830f0c9223042d885b309923f7459e44ddaa7e1b6c29d882b09ba0b44a85482b8a761d86a8a8aaa89bb14ec36d953f0d6e542c60e8ffb067e0474aa484f118522c54623882b0a1a06c415186190f8a3c7c3b887170ec2192c8b0825f07ce1372aa4cc35190631743e28771257920ae614882b188d317662e882b1905542ea859424a7db4fb45975547862a2432aa2c8ff2a870c5458a5541965e0c5448c553f859e54f64e182e0aa770c1c9a8552197520c1c5a0551d946a13cc529551589e22af2a85d40d09e24fb2a12d4251629540e0288150a9eb458c0958ffb05a2147428f90a528c601aca2191630a3a51561e4944d82565472a21c19f239d4fe62269522a65b186497152bb888a4da2909c1af2885324e16386930efd322e25e9112991341848cd42c3858617fa632c4c30d552afe0d482e49387006c171453b93860c6c29d86db157e4044a8b4abf8db6270c55f831b09de1f2a631d3f9162d1f2e3e5891a957f270c18d853b0db6406ca8b49c38d6e14ec36d89c309de2afa561c36907d92afe2338abf166e0c54a2a9518957f0b3c80b94f5156f06fc17049c389de270a4f0c4bd0176444a4e1c9c30a761b6c4f08a7b062a22b48088ab693c3270c29d86970db60a8c4f084c3202213dc5898c3b0c321aac2d886492a2a1e624f0c9c30a761b6c27b95030d2e2afc25e900706d21aac2d889e129212afe47e83151625270e29d86db202e406c27789c2936b0a944da49c393862ade27b8aa8938713dc47e8c3b030e18644e187992a761e8a4f0d1b923b1270e2e4932c936b172c324453b8d6e1b6c18d853b136a13bc64549b58a760c6c36d89b5202e13bc18d937d157e322462f8b3105461864345944d0d5e0b4460e87cd1e3e0cfca9049b589de4df455f891b1912317c0c386190d161abc3e287cd0e2e1cfca6987cb862a2cc229dc6b70db614ec3e584ef202e2b1459b8c9318ca06c42ad8307173e307419f906d2a321f14a3c877106d215c23e5c7cb09de1b7455b8ac30d16156c30c86af0f8a1dc427b89b528f20da495d47cb89de0a8c80b831b09ee318c4e189e10d161a345908c270f96484a4e1d0170d6e2cd44e181b1016251e4a9683690cfa1724a854c638a16521498b8c63036251e430c83692a6f172492f5213a426318c5c48619183a0cfc35a52138d1641b4357833f0c3230745ce43e7807e0da41db83e68f9751e43e281b106d21dc48b0453b8d6e1b6c29d87cb09de2b123e5c6dd09de) (ReplayFast.packedGroup 6 0x457a26cc4d92859400618b8b1c8db720aca8486da987b30f42798bf489b3171c8d387b70d921ec43c3855b25e6186432485fd09b2539236dc6db09e2400440b94a2a00313c48008311173a408c9bf50018c32171c81591a7067e1ec48008336a9470c84490540386222e7a36dc6db29462e0c554d0230642241236dc55b0db62aa455985c725e618648d384d928051b6e36d90232952171c965c2a322bf18648af91a68db71a8496586db17094b2e2e382a329464b2c5bd54a98642241aa51c6a10db546361888b849057091c35d882b09ba463418d9493848e19f4095911709da14541e4518d848e46348b182d1059e4f5e9eb949309e22ce29cfc12b239d463616882cf058a46349cf944d292713c49cc544d85a25134a49518d963e2d545ab8b2d15de156c30c84470d164632a39c619257a41849b05469883a51762e4864ea31b46349b052f58c2e4bd28b1c51322c520ae26e882aa8ab2b640d88b56a65f1dc4997482baa123c7c415944389e23252415c2470d763c7ca8493d32a123c7c415942589e23c7ca848b39192e06c41518619283f0dbca9b45198aaa14641e783ea905720ac9e9c4f1158d20ae2788c970c3220aca5947f7a8d22e8464b868d0fed3c7ea848c59187e2ad412392e11e3d4d7618a8b1ea5c3172415192cb8c3211d43244dcb9b963b52961c29f1d91400e23a8646905706b44154f1f8d76316a6f0c7c70d65246e34593d10d5d21b6a8f825e87cf2b1c6338c9705461a2c30c886d167206c41f386b1067e0cdc1198de12a3521b6633868b158e1fdc19f946906720cdc8118127200652a23fbc61905461ac488f83e68b9f1a2c3468b9489bb1ae412344758c323c7c26c886c86370c6c27884f317ed0c6e61f84fd18150c26219842d00e9091e123831b0612137464f84750636091c26e8309193e506494e824706360c2426e8c9f08ea091c184831b188213c4a848c7c88eb0b3c16892c316750c2618482470636173c1848247063611d427787f72a124044190891a8fef091c18d95092a2d11d6184824706361fdc23a9509253a4b1618b945288eb13dc123831b258a545c615812b2a461a042858339067a111433a833f20061acc3e3875b08ea030c18047f78612091c18d830b253a0c6c123830906221fda962d2cb093e30aa3fbc4f716fd173e16882cf06170c5c9704309848e137418d83092886519a184c24709ba0c6ca849466848f0c242e7824705a2137479f4309a58a1374123867d06121fdc97d946e86130c242e7824705a24d743fb830b16fa4e8e2788b96a6bb0c24962c5cf048e0b44167933e8fef510c12345cf8fee173c12382d109ba4b14808949320220b44167831128b94b16962824728860b3ca0f47f7a58a1fdc2e7824705a20b3c277935ca58b0c5c2e7c3090b9e404412382d109ba524c12383090b9e404416882cf09ba528a2e7c4dd0b9e091c16884ef27321fde123867d2a45173e12382cf0cfa1374277952316710c162e48caa848f091c3fb84dd258a0c142e74c858cf222122e7c2470fee13742e78c8520224aee18a892c990b1fdc26e85cf2a1232141238ad1036231c49e994610d164aec24a84a5125a02c422f84650cea0da48b0876f1f72509435952bb89ba1fdca848c85048e31c42248ad127a6518434581b125761acca0a833f28aa329295dc7c50f8e1dc43ad919b2a7645828f1c3370672400c09391e28b9f0c24182c317048f1fdca398247253a2cfa123c7f729ee51cc95d824727f24044a4e4247a9ee1fdca399509165e29f495d868109ba173c505933f064223048088b23048e14342e691a727461ebc0f0869d060a406c59143058eb23ee4224850d08ea1acc0618304a9ef4a74a39c7f728e62cfc95d832129ed542e19f94a782560ce2a39d4730fee2c54a84940ca8e751cc95d87f705c2205c18f81bf147e12c444c5473a5761a0417081a90b9a259a9fcc4a316454aee3fb84dd25762d0a9e8c75d08e94aee94e8308914f0c44453500184661e1ca8d45cf835a173a640cb292022231a3fbc4ef0fed269606182fa8fef4aec64087f7134a0c5c7fd812b2022505a4d2d2bb1902542418b941e8fef4aec18b89a52576320426e947327f2529ca428b2120024bec34086750fee1f1ca12906ca36b46d43d747f7888a1ecc3ad87f727a211d45048b3301863f0aa39cc812a12507a4d2d2bb1902542c95d8c8128e62692a85d3bf0256542c8b149a5a57632049df84dd025621341e584eb134a1af2a39d3f9277d5006a4994a2a57713bc18484dd19024aec2338ffb02562ce418a9472a577545418484dd190254840958b39158e325463381b10ab6142c3458315124602c4aa087c50f8e4aec3b8875b22c2466c1b48465092a5002aa0cc950d66505419f945519214aee3e287c725761e9aa9dc39108e5548618484dd19020ce419e93f9067e08cc59c8ac7192a319c83681b10ab61f143b887170f0e51bc8b092870c060da401f83b707d9545664084dd2a2a0c2426e884d07964a148d55515825646aaa85c51f109951c6a388b3899034a7427b8c80a9fb0c4450f4c81aa120c24640902309de53c619088fca9b30c8445454638622286aa12c33f254d0c2626e942529e253645a1946328260b445d584fd182a5134184546389ba5094a849412a8ab1a749535443825619f41689523222e))) (q (ReplayFast.packedGroup 6 0x53b6224850d204152e618b94b8a9b30c7c18b85c1141d530e0a8814f031604ca9ced4b9062e52e494e84a9273952ee0698385092152a602a83eaa947128c469549f86862bd2a49c0d305f5522e05782e6a8e719f417e5443862e0c8425188bca277135489d84cca85b0d0c951832c96bb0d0c1a28b5ca84b52ec5c353d7832615529e9c689177147869b091e10d614e6645f850d11794e56027826ea6bf0d641ad8e8aa6b70d0c1944f2daa4e2464286890c9d3b12a4a764e8d9d1a0d641af8e9c9d1b3cb41ad8e8ca67b311c24c8c6ea60b4a9c97051f3aa6e47cc98252e7a3e60c7c44652e1a5c20c3418788a2a5c3238418e8a28a54f0c84188831f111d4a86528831316594a765248313163d478e1a291e186862da2801c12909d93dfe1a1832920ea1ad268dcd1b042608440ff8d0e9edb54944ff830f1119173e34085ce9e3f01b4038819e990305bc2944c6d83224d6a554c16f02ea053253ccf6d06b23d3249fc34325a91c662108718915b0d0c500451987ce1462453c2410c1a184420983c690570c34576471986d612a47be4519a9164e5226ecb57054a285223ac56325bd0f9e18b94c2879718647fe4141848e1aec26c83cb0a3205041f388ad062e32021f3c4d9092a0f2c0a0851910560b4494e84dd18f232e42e48b55094a24fc058846506d22b5c0d895530e31050626c83cb0a3220aca6e8141115a11d425188a68283156c26c83cb0a3220aca6e82d10282137455d83e715b21a2c2e4850d0c32400c35783a123c21f12415c82b048d11d61688475062e128c5954475862e11d42518b208283091c26c84950a320f2ca6e82d114f2468434f814094f3136424a851914f2137463d84a52aa2250253cc3cb29ba0b4426e92e107cd22b6168929c8a3313641e58519115a12b4554942c915b0f2ca6e8519115a1374a2148ad848e1ae462c451987961364a6e851914f231b425888ad0d425374278909a915b408c27888ac98db31b481194d894f312b4a6e8a7929464004168847494f3408ca54902329ba0b4423a94f08a330f2ca6e82470a3229e435c93d294f31ae455a451994f213641e5851905a2091c35c942494f30f2c16882470d723c7a453c31714f111d6151861908ea4cea28cc49529ba091c35c902305a2326c34f82e302834a9c7fd834b069205040a285188797091c35d84d90796229ca4f8f7e9903128c25c8c809eff091c24a91e3158d229e45383cb09b212b49af48a7859e205c4534e31895a12e445448a79c620f2c26c8f7f0962229a7bfca89061e22a2718c247059e0f2c26c8e3122c6205c7bf91c5895a12e44824f7f895a0b3c25c890725c223f2718c2cf102e336625184ad097223ea3fbc4ad094630ba1e5c4d90fee137497391c50796524ca84953b27320c1c9708bbe8797125412393d70796154c66c4c958cfa445a1e5c24702560f2c426867d222e152c9cf43cb848e0f2c0c685548fef0b3ca4f84dd1e3e1fdc56b8ad928e62a5a3fbc2cf09ba325416784d9293e38c426e8f1f048e458c27887f69c671a6c2d34e31859e137440b8c9a99b3091c095814d0a8e0f849484c9b99b212bc64d4cd9986612944844c9b8932245a64acc9b1779150e7198cd9073238c226cc4d90a863dfc33e82d12542117c0588c94a55b123c8628488a54313647bf8543267a091c16895209eff091c35d95451efd478e80880b10326551c8a5814a9eff4a842a1933d09b24ab47bf950923c62cd42798b0a9eff478c7bf9548a3c717342ad91e32a9a11928f1c55b0b9a478c225845d2a9b0da49e151e3816217348d387b10ee247641b491e308b94ab62a1933d255a4a842a1933d09b217348d387b10ee247641b4846501622b1a950c543062e553c26c8247098e12ec2a1933d25424d4c2e691a70f621dc48ec836908c6478e33a91e3067e0c8497688c8aa8b0c5c2a15521898e2b1e3508ac6a543136412384c70a863256350933d158f0c849504543848e1aec2a14923825613b2415c0bb2341146618485188a87548416884dd2a9a542464a84d92a420b44aa6950909ba4cf42a19545158e248c232836922c21db441584f3154a1c646124923a67a1374aa6952105a21364a8495450162248aaa9c76d1f4d55460589548aa9f02ec26c554d89b2150caa5c0bb2a930dcc2325545967213cc587552189b24cf42a184dd2a424044a005521aa8a54848a594012a8f02c408a5521aa42052aaa2c247032650022a1c2470d76150aaa0c68918ed54de8f988caaa2b01ac03483548a874cf42a184d9048e131416895368a87136412384c5267a15342a1928528b232541239459250a1314a8a4c95992a13cc6115515898e54ec491c315124613cc47c4ac7aa2a06c42798ac6aa772d5c54292e1167154de2639400aa4706c40d789fcaa4302c4a005515954a06c458754f78ab617f2a49c67d25f55136117801104514cf6a4f84d8a5e716dc65b482b958e1c6464b44d99056136416782d10db6091c35d94f709b20b44167882b25e613c49df52f389b220aca49867d05a2445c28182cf0d425134979933ca9ef20ac26c82cf05a24d7aa72c4f109fa301aa59c28b06a91b6e188831715d5136636d84d8a9470c5c58946db8d76091a26cc82b0db6542426c9001062e13c459b44d9aa1220ac36d84d929460c5c2788b34a947171c976937f86b2) (q (ReplayFast.packedGroup 6 0x5926b248ae703562a42b24c1af035a29cab23d64714d2172453856478baa17446595645853218dab21c0e501f203f466f4e11873a0e7c70856418b360792b1fc205005d58f60348071087958ee1db84e6ac7300ec01c8d88abd30bbcaf456379182142c45e5635812a110400684392933101c1f65495a9325252b19c5610bba15eab18c28f03c558be049962d85120b02a47d48f02d6052ab15c2db01e204f443b56298122067ab13c40f0715270e16689c28017001400587bcac4b061c0c1887ca1130a348448fd08b2f165c8c3857eac0f1584b035623801a089a0f4c29703d15886188831715b9587e0698118ac3b19ec2bd561b83be01d2292c1c10a4a00741725619817a407ab0bc67929a213a2b0ac67d0cee1232b09c619265e466ab08c42306da583e32391b90ad93f162e3836f095a15cc7e29348a1cb43942c6560d8aca169ab05c33f039e0bf2b04c7810f910d461a8938aac0f177c2bd560583824322b01d2d520c24a62aeecfb304511dd62ad87750f1657742b75331a66217f2b00cbb9060e2d42affc243047a091aafec1690132414aafdc169025d3c3635c8f0cabf3167c1c255f7812a05ec3d655f5851e01d2af9c0950a82551294dc607253557c62b1860c83a307442c955ef8aca43faaf6c2d106014e9e09593a686570b2419555eb888e11caaf4c2ed1ddd579e1c98f80abcb1cbc19455e38c2a40aaaf0c67b0ce60c02aefc2c90f215776a8d81a9046609a2994c5590f8a1f1c3e487710ee61b2499455dba48615faaecd0ff048242e2a9dc5a32a7521563448854a1070bbc84149c980aa0fb24d9c9c91365575e303934ca09300948244161807205823a2c0250e8957561759258a0bb162c8bb905d03b132fe01c8cbeaba710c431383c8aba30acc0dc8230ab9f06e417055cd835215caae5c32111b957262f4857aab8f131c22f55c585460d82ae1c1b91fd157061469166ab7f1fdc28984ad096631120a4c019003a0522adec06f00e218daad8c60d252a16baab1c1c1234948b69168d392ac6355289cc0d3279e19f489c540186e215e2500c375298d0ade50085e9056e06f4159858127c7006413742b7940256ec15b535f8d3a078444242b794024f8c15b533fa6be3cac1af8e9a9e7f3cfc99f5077958e500215bc6bb140217a40e194c7002608c4116828903d60adc2bd85630cf6007400c824720ee56c433183870cf6091c3c984d52b621332addc377298d56e633d867305fd56de0b4819eab6b03441a955418d025502466c343119956ce0bd8352ab63034c89c90cd022141de83b8f1f02a141de03a9077029d52de34e85aaa84b52dca1255af889a04caad6d10f02da05cc0a655ab8c4e18b412655a98cc60faa97cc06b25f1569e0b48132ab3b006c0a851cb885e472a983c2d129e94b9e136826f055a0932500d59d2b12567450095a706e24c1c23180b123e74b9c8f9530786e219e498355a78d76569c98984f92775569ead286bb26254b9e18b92e6ab4b0c7c18b84f914055676ad3959d2b52569497055a9ab465672ad3d59d2b464a9cad2c2cd29d5568e0e5948aab4349d4acfc16d1099567635d959ca7774eec587559da626565cacc559ba8222ce2accc4f72539565e989959589ee4dc2ac0c11d2b01564e11a911cab2308d412c558f8a261f9aac6cb1309e62bfa89ac01d2269562e05891bcab1302f41bb84630cf2072c2bf55878c4e1832abdd2952af5305660a8c4909f22fda60ac4f709fa3052ac2c0ad0041560e00e857ea3f747ec3324f11803a0b9a761c17b067136c66d28f111b7209547644da59b4a094412b8db09b4b36941298ec2ab0308cc88e557f9dc6379412b8f4a950f0d141a18a86aafb0d0c19554cd8cea5332abdc5a91c663f92abcc287051a1832abbc287048954060349500aaeb05c406b55738ac644daa4bd4971d15334e66980f301c2337aab8c17101a9554e148824ca73b554c54242398bf608e2500c019273a2804ab7c0bd08c6559e33e82e294030064ab386bb140155b618082fd02ee035a847c6790afd28069ce8019211e4c4c00b857f0cf2158c23180b123e612cc50054b7896652da9ced39d0032559e0279566a7a71acc80c93d2aacf1aecab38246a73b1aec9ce556b94da0c4c5a8554793fa0c4c54255418d1655029cec0192a8e55ac9ce55478032551cab5c017106d55a640b9304aa8f0064aa395678ac6005c2bf55478a32006484780170afe19e433d8a012aca551c0288beaaacb034ca7a902f2271551e00684cd2a8e280650091f2aa8f53142749547214352b4276463b853218ea79dc471197d3cce07490a086070c0c17d4d239a463ccc1c98f3aaac70e446a155619f9240dc332555f8a3e284609484e894030c5c500831f14221884507417d824e0d2c0c580d102f92806a6c8a01068640aaaaec7850bfd285e1a28a16a93712cca4d555b862629429b8c31726e155667958ecf04a23c6aaabc343179d5556035806906a5554e57e823516a9554618b89f0a34b46942bd554f8c2218ac122554d95a212a455a5547831605e408c5545881610ea797cf2f1a6607e477a553b852e0792a62c143028a046a918c0272461516e18b945aa66f531499b84b51891280618b831f140154de1a186b320ea0cb2a93d3130a0e142ca42831718cd5486094818b029553c6254849d1621) (ReplayFast.packedGroup 6 0x39e01280e70d7e04d48b756eba4a635acb74c3a11ae549f623382832dce004493e8d60adcf1c2c7f582ef01995ae600896b8ad77167cae0d14d070941fe04980748f3f0e641ce8d710a8235ca13ec03b04fa417a3a3c74719765aec6b9879f073a35b23cfc0d307e20e2406987472d76046c1f98d711ae632ec3cf8d7907fe41fc6b7479f8b320ecc6bb43f387ea0fcc1fb83f91ada35bc6ba8d792c4e57043cf8d66ad770fc406996bb1ae20fd4b72c3831ad95b461d28d6aad770fc406980d1070635b420096bb1ae941fe06996e51aea5b4401583f101a6034483f96bb023541fe83f839d1ae55b9620096d0a12709d413d8d67212635923a3c0d3020a5b946b896e31ad23f1c6b684030e8e0a646bc56e581a60fd41f98d6d1fca35bab71c35b1abd41fe083907e8a8b043c2a2816f2c5141f60a981571ab6042483e56e182f2035ab20c27104ea09e46b18d79043a5902b6fcd5b021235cab6ed5ab1c795b6e06d8d5a93f735946b08d6704ce094410389faad8b5af46af474788025b146ba41ef8e8e359c0f7810f2db335ccb69c013071e35aa3a3c013044a35ac929838f1ae507be04880131ad65b4c0088d6103de358c10e803483df07bcb59858b0e8e1b1490256d5a41a359ab69c4672da65b546ad56d388e25b4c6ba840b2daf56ac6b856d582d6041406b56d388ce11bc2388d731aea043c00985450a4643f4267442b802610aaad5d6c1073232ea215c3911ad50ae6b18828705ee10ac15c8d5a88571bcc3b387530de21d94b1882f71ab6462c2c1828f00d201c40a9834b02da05ec16092b31abe35d431e95ab0bf235e4202862500b210ac3318d710a72144423384712da33f946b6442b8c7a135c28383c707a210ac3318d7085730ba415c8241221e05cc0b68d5d1abe03948235229807648a2b67c03b007a35946b7840722ad5b360f796cb83f235840088cbaad930f7c9d74249810a056c12456c7812a3f82b62c3f52bee35c2802c3df1ad51ef63de8d6512ca1c3c39b86250bf217ec6b78ff389c63fda3dec41502f60a448ab83330122357c0ab8d5b21b64cdc12242498c82161c0fd82750f7a00ec01c80031aca35747f981d506660a44127870f04921cdc2fc86248f7b09d401387bd0dca0aa40d38765049e3594312905b200a17e41988ffa8f3f05bc20a85991aee5b143cf80751ae202441d88cbaa107420c6ad56c585325b0e1ac8d68a117356c8ad908aad830e34b5fc0131ad55af61af8d66ad77150429456b983e23582b5bc35f1abd5ad6b5883828b3b1ab46b444858c7e19046b88d670516425a17ac091020a00d485484831ae6121c6ba84852d6a1ab46b482f50b395ad66b58409074235c22ced16b0b3a5132b59c58b06c6100c1bf56b1890e5a4e3568d74a66f01240a85165a2ca34e41cc8f7ca2cb0e341c98d4a9cf34cdc25684b9096623fa29ec53d0a6a39e21ecc3d9062a0c845874f0f85665a4a70dc34314552f2e1a18bca96c70d141a18b6089030d141a18b6288f7120423d867e9c33386467b80e91c35386607f8f0e9c17168c8b248f981f203a470c43d991f20c5c45c43d387a6382c1eb8d7087a70f641e98d6ead5f038c06656ad801e045204fc09f20915aae06984ccad530c5c506560d8c4e5832b51c33d02e60cdab50d6a32d415a9e1a1834516bd5a9627b84fb12955a8e0c38181129d5a8644c818310e55a7e1cc838d1a7955761d18f86a4f744dc1bc52478382581a8cec6a123e5391635b82be9beb564411a955d0e2937c60f0822e9b3316c41cf92469b2f1a643554cc5a33a37c209dcd971c8a04ec6fa4cc382763662660ccc324f633041288cc4a4f7094c12a8d009a3b1adc31b4cff8cee49ea2b5cd610ad635aa2d5c1e10b5619ec17e4cc3998633fc12b8d1ca4870dc4921912a933b1734342969a93335a7c4ce84f713315a7e27d84ff17915a76026826f0136515ab4dd44b23b15a662e696628b8f18642e386810d46457c3ba87b6a7bb4f744df4bc789f613dc4db499b933613d427889989337266c27f8bc6a38f0fbc1f58369076e471ab4bc3bf0a2a139ab4ac37725b95a4e0dc8268ac231724b0856918b5e3f94305568f801a0442b46c2990c195a2e281911aad1316bc2f7555b884e2caaa3ac3172ab5296e5058b3b035a29f20d5d475159206ac52d503ba07615b2b43c1eb044d5a1604b826ead070c5c591568182a259fe006811a815326fc0548980acfb02340a84c8999120f8ab3dc5650c1959e6158826e8eeb0a6c3ba551f846a466ca8f8faaacef06b48cd567588fa3f928eec2fd060205dc8ee80d6ace711347ddc4ed1f76139a76ccd07073a3b62b38c1c7243959be0de857aacdb0dc422e55c188325702a87d50f0ae559ae1e192909d8705d476152f58b7a4bd2b34c9f5054a2acab33c69f01a6123a9e8c68b27a21aca24bc4470d1641b4285849727a159962638464a233112c88c5663a77212b4a255661a34212ecb2fc01d08b959760698116acb718642ff55878aca561ab2cc5b32caf186c3448ffcacab10c41f256538c4e438ab28c889062221e26c3c13d026e361ab27c28103b151ce33a94729cb300ec01c8e589ddb10241c44ec19d82084410581ff1d793b0676081f104063bb2760cecd03ee3b02b26c1e1045137de1b6856c9be7358c6f981391bed592e6b5838f1ad9))))) (q (q (q (ReplayFast.packedGroup 6 0x1b8413c90670ec5467e174916b80de078a8aac2ed1ad1382e65d8e0b0f0542ce3a29051007600146b2837f0b06462a705c20d1aee32ec03792011ada0e4c859420d9976084c6b482ed041a35e465d807f02a61f0c0178d5d0d9a05d43748d752d5e119c2388e0b1ad9453e1cf8d6c8d831b046ae514d86ba35a2106ccbb00fe08346ae817521775a4c6b4420d9ad232ec85d8d61041a0bb43e150bb99760eac859c01f1ad542a61ae8d66a0cf01c40348cbb00b209fc14282791aca35a46b391d302ee05cc0bd8d5f1ab6454c6ba80e320ce3584106802f0d9a1ba43ca924b08ce5b9284cc3ab1ad5419e939834b1a4d1b8601c86e0805309fc6bc82731ace00a4b7845a1873e32ea179c219051207946bb80110026502c0098d6b002215ac6b08d5b020a357c10c80e50416226c08a83a3072235c46b685a31f8e16846bc847d08f635d4179859ca09b04146af82f71fdb0d6c6b44783841235823b2c09721311d8e6bb821b1acd1d4e08296b68dd70864b5e46c7852a04146af8157002657dc6b58d7506c6079423885831fda03322ecc2ed034607c414081d30a8b1c2c3848feb20be142600080c885eb0414b7141db843a0a2484041b785da356a082c0131ad604142a28d6c820b04142848d69012206dc6ba816f082a42340ed428f8a9214a20dbc1050a1235a40db81ef8d5a35e20dbc1052a7604142848d6902bb08640ed4105820a35dc6b181ef03da0a3c0ae8d73002617646b682f5002235946b0856b034e40dc3948583090625946ad87070e0606d41288d6705de06da2ecc0131ad6151608283911aed0576082815d1aed0a3e00981051aee35ac14783a71ae50a3e6bc828f1ad604146bb8d630b0e07bc0f6810f002235842b5920507461c3c6b887830a9e17643509240851f35ac0828d770c7a18fc6b883a71ae6153c7e5854483df04146bb92531ae605761d396be820b04146b6815d03de35a2082c1051ac6068610e96ba820b06846b4828f034235a40489253002600d46b98d6b01ba04146ad925502c635e41d08d7124fa3f1a0f7d6d9051e494a0aec1ef1af214246b1815d081a5b5a35fd2711ac1142600986bf043a14246bb46bf852a079435f8d770b3e166c6b681ef1af11afe00985099ad614242a2c3911ad91426048816d052a01d4271c4091ae2004c1d18d6a87a742cc06641a1834205720dbc10f00260044906940b036e35a40b685512c5106de009810f002248346bb856b1ad6024c061833f09c635b40db803508ce08647f28fc705f60fa41e98b7289c7043c90683d5885635da0dbd20d1aee00446b0820b012606dc01a86f104321b1492c8d6286cb3f9c6b741b782c647e40668d5d01ca03a46af8cbb0a8a004c6ba80e9197603946af809101ba00d40f680111ac205a41b28d67043208946b18d77050215ac18a81b686cb0a6c3568d79082e40dc92a807503be08a217ac4170122474c1498d6900ea426414081691ab6357417882f50de21b149388d6103b6087c130900885eb47e42338728851f08940edc3591acd0576048816d02ba35b40f78d79053201d20aec09123a635940088d6103b608946b3827b034607b40e7816d02ba074c383904b229e17e4385876324aa35e42fd8d6f1fce3f9403a85e50552004c7f28ff7089e135c2338fe70b0635e40e782f5247e356c35f8d5d1fe635d42458165021e1354296851083b702448e98d6504f600446b081a3006a494c00981051ae635ac6ad916b05de07c46b3826703a60944383964b0e060e0c0da846106de27d20d0c1a11ac608742cf914c8343103c2048d71082a0fc492a8d790342359c00982252dd5068614180111ac2068c0e780271ade00f46ba8d7103ee022432180131ad60f540ae81d30e0e1c3c384874d0ea6417c1b28509034105761748d6305de42a46ad40cf86ba357a065cd790c860fe4044858304e201cc23396b51ab600940b180031ac60a3c2d08d6522fa1d9431285fb0d5a35bc6ba915508fa032a001c163004a0bc4001905f20ce1c2400381da8007000400180ce824700ec0d392272d964822065c233055235e42338583007609c403584870a26138c6ad8d5d004a0574adf8d6701965514a678d710bf2190c044919e8197160c2718d5d2b7e359c0ae91531012135c6b9803b04e201ac1e886c71ae23f6435b8e7901ba41340658d5f0dd61bd40918135217556fe13882890516358c6b481a705e21afa363c15d004a190c04486c7096a32fa35fc1db0dde47e2154cd7900d60fe4201840507fe35c46b68d751ade11f46b9967b08fa3fdc88985131fb21adc31195bf195212a462c42079ab60bdc6b440298076168c6b680290b3635dc03b806d00d201ac35f8cbb012a024483f8d711abe359c1fa864504e6094410382a902b635d483e83951ae51afe2d186be83e7069413d81f303a95bc603b80931976025c6af96f11ac6038c0ab806d00d65bd46b681e503d607b4174802f0d9a1ba4066846707155bd60498cbb01365bce1cc8d70ade3055c13d9064addf037407180d51ab55b6e23384712db55bb637496ed05d20bdc6ad80e901995bb67de8fb30d7f35b42cd839f1aed039e19984e102f610548ab807701ce359c0498cbb0d7e41668328d628d7f4a54158963123161a7417985a10cfd039e199817b01ce35bc271813281cf105407390591ae5) (ReplayFast.packedGroup 6 0x68c6ae80671ae204146af853907ee03ac6b6815300e20bbc84381f10de21bcc362876703ae160c1c48fe708ce35bc26d8510864f019c6b882bd01d635b40028d6300e20ebc1d88d731aee0e141c192890b06166423384831aea35e46ad85ad24120a0c0018cbf1ad205cc6ae42f5a4aa35da016c0051ac6019c6b882bd050203ac6b6800308ce00b202fc0671ae20af40758d6d000a358c038803900be35740b881731ab635a4001846707050af604180870b410986b608d7081d75b5c033c0051ac6019c6bb81ff01d505760088d6081d709840338d7701d632ec0028d6300223584aea81a31ad205dc6ad82ef02ba075a130c0eb197604146af80051ac61c2c7f582611ab603948438d5d02e63fb2130c1771ad203ac17a8cba82bb160c2c4916a80cf03ac65d81051abe00146b1815d1ace09d4042806682bb01bc112908080cf03ac65d80111ac204146af80051ac6019c0728d5b02ee05c40bc82bd1ad235746ba8709007216b48b94067800a358c1938d750b5a019c01c80011aba05c40b98d5b1ad205741788260864f0c9c0bc8d5a864f05d46ae817b1ad200146b182f1064e098637782608b5b100432d8d6c84c300146b180eb1976004435f406781d632ec0088d61000a358c013815300ce1b947f586c5057a09846ad42bd800a358c0bb8d6905d649c2130c0eb197600446b080051ac6009c0a9815d22a605cc2ec8d6882bb00146b18153218503ae0028d630b5a35a40bb817302ba356c6ae80eb1fd6421a075c0eb1aee16b46b4817b1aea05740b9816d1abe01fc1308d6d0cb6357401c80051ac6009c0a986d32082358415e80668cb7101492a8d78857b00146b1806f04f609d415e42618b5a35a40b98d5d007205b46af807f02f635d40bb8d5b22a605740758d77000a358c0a9806f0802492c9188f3b1fd6359c13d86d31aca41041308d608b5b16b46ad816b2dc516b690480051ac60bc414081530b5a41346af807f20c916b60028d630de21b140fe80051ac60bc40758d7702a601bc2d69259206a02046b082bd9aca359c130c261057903ae0028d63040203ac03f8d5f02d605b46ad8d6905e2482482686f11fd61b1436991890b06593a0dbc65b088103ae8a7920901d505760b681771abe038c6ad40eb836e35bc0028d63040203ac6ba815d005e00f40028d630d9a1b4437491731ad205dc0b98d5b210e35720dbc5b1036e4262106c5650c0e169a0dbcfe51fce0f7ca8093ad2342159493d415d800a358c100807100d2016c0ae8d7901d635d420083fd1ada35bc1d58fe71ad60f7ca8095d3087903ae0028d6302a605e40bd816f1ab603ac6b4415d80b601940028d6302a610143708d7502f205ec8458d6881d749e46af4005800a03ac6af810502d647e465d40eb81d6083407c8005800a1ba40ae8d69036e5b8a705c07100d211020dbc16b036e4132360c085010216866af81051975057600286e90d8203ac0bb85a11ab635b40ae91591af116860a9817702e605ec6ad9153249235d2002c0eb0d9a00142d08cba800b03ac0028d770436085c6b38d610d8f0204b1f400581d600148c492511abe0e7c0b58d6d1ab6168c0ae8d788d831b1c65d80eb03c20ba40028e0b1ace086c6bb91890d9a1ba436090baa31300bc041839f1ae245ae7e48d6ca17735a417486e92dc641360b581691ab6411c6ae4e0b8d8e32ec1748005010200bc36686e92d861b060b6817702e6357c3608d5a8dd70414b6246c781d6168608286eb1abd03ae075816b1abe07be0bb8fec81d707bc8cf80ea83df01a42d08e0b03dd1686906916a83df45ac2d08d791ab607bc3638d6c83df01bc07dc59f03c903ae6ad800502a632ec90481ef00fe41346b980fb01d63fac369802e8b43356c00285a1217603a465d50bb9ab604140728d5e83df357c0b68d6902de35d400285a103dd413665d800501c641342d08d78a09b32ec37080e3000a467c03f8153209a00bc0009188a09b4824011800502a601fc8cf87c32066357414281731ad103ee65d80051ae603ec2368d7502ea05bc6ae8d5f00fe467c3e14783822a00d2016c0710705001603781ed03c607b43c18005005a41346ad478381ba1e0c65d80111ac2082c10190a9adaa35da3c1d0a9005b07b43c1802d197603a4002478383da45aa016c02d03da01a43c1859b0b3e35e46b686c71c17037401a46c78806004c6b582e9071a35c436382f51ad11e0e0618d7705e60ae61088d66805b07b4004c06f03c900160378cbb247e35dc002917b0f05001691f8d770b3635e40028d5b02ee05e485d4005a47e35dc2cd8d790b3e35b42018cbb22d600146ba817b02de382c6af40059ada11c46bc858302a601c403482e9019a1bcc3a483990f560dfc6b88d6f005a0e4c0028009209235ac142827904fe0f7c6b48d671aca0ae41e4523f842632ea2d0c06f03ca166c6bb953b1ada48fc2d08d7700260044a05856b113548fe6bb85a100de078c068920d820a0bccb6240fb9ae6456c07d816b1abd482607c8d5f02d647e60748d5aa153356c0b5906781f2357a370c403080a0ffc6b68d752cea35ba0aec15d02da357c37080e3041b1bac65d415d9ad2057410647638d9a1ba486c420d997603a46b4820d1abe05bcb49420d9ad208346bb821b21511b86375817b1aea10140b98d5d22a6054c0378cbb00fe)) (q (ReplayFast.packedGroup 6 0x358c00280251aee009c15e8d7102ba35e42c392050e1e1d24203840b1ade35d48bb87ab08ce356c0eb80d6804f1d4c6b382191ac600946bb80270a120a0c6b88d7903de00d2013c0251aee00143a98d67004e35e40ae81ef1ae200d61cb8d6c804f00946bb80050ea6359c01a907f07e208646b18027043e35840f681051abe161c902870904c2417c0ad8d75081641f420a8d7103b635ca130cd771ac6161c30a803d020235bc20785a8806b1d4c6b382191ac607b40128d77020a357c138828d05160a1c6bc8d691aca161c0ac922907f210143708d7121d635d2016c48301ad00960828d5f004a0894b5e40258dd604146af802d1ae20af485b8d5b02ae009401a8d7907f200440728d6104c235b4b5d8d6305de0a0c2a2927084c300b41304035805a35c40f790c2805b00d42d886531af242dc6ad81051abe025407280851aea10140088d6102ae009400286c12c820d8c016821d1ac60bbc93885d90e1235a4b67905e805b16c43298d79216e356c0828d5f01ca3f1cb5d802c86c7590436085b10ca635e485b8d5b020a357c07280851aea10140ab8d6d08e2004c3a28d6b2d660d8c6b1837f043a160c85982e903cd42de0828d5f216e42ea875c08501fb03f46b950b7802635ac85b90c309065ba2861c0131ad60e346b650b7800a035c0848d73020a357c85b90bb9ae20d7c01ac0351acd42de00983a11ad542a60ad8d5e840f05940b38206a13315ac10d80faa12745040fa508b800a420c8465087842608246bb8d610b36461a841c06b210635dc10d81e4a107026c32d50659ab6058c8455051873a45aa016c02d1ac541367f3860a8d8b158c2bf46538d8a35dc329841d1fa338f4b6246539ace194c7e84feb8b3618e27e8cd7306be357c0828cbb073a49546b646538ca610342208d670a9e5ada708d08319751b166bb8653081a026c36280350b3232ec6b68441073a15346b946c5881a35dc3298fd084030bdc2ce40cd800a119c23580d7020e35ca02bccbb229e32ec3608d67051a35e41458d6900fe357c02b80cd020e1b12066c0052d62035a02bcd5b0d82359c1448d6304020a346bc8587051635a415e8d7100ae03a406684671f8d0bce17983931ad90bce14481e305ee001407d8d7705e632ec3cad0970cb510de0998d5c82bb026c0ae405b800a016c146898280b7357c6b3914d1abe32ec8268d6307e2001482180c3086e14a4937805b12c635bc1fd8d6d0b4611f481e8d730226202435b8e7880b700141f8852908ce038c02d91530f2a3fac369820f005d10de65d80050a8210dc85a85a30b3638446b6504d80b6018c0329064a0870a5c14c8d63247635a279dc58b2d9a002a65fc16520c9002e875800b06fd27ee2048d708ecf07f46b1470b9ad2455c6b246f385de358a378cd7508fa07d2377d5f91aed1b9620a840f1aea136c6b746c5876635ca302c6050d891b460fe8cba83f700140fd82011ace41fc65d46c589d20f3a35fce3d01365b1232dc3b11ae116b66b885a1ab5635b2284c2831af200142069092864f357c0ab90d9019235a4174951484fb058c3688025057a09f46b286cd018600043a0828104ee358c6b38327197614248c5821b0ad70ec46bb451186b6025c6af45098b460f4e1cc8d6c864f08648c596310b360bca11cc3f9050a417a0fac3af1ae507be20b8005051a41fa0ebcd63034635b4901870f0e92075c0f78d7508d611c4b6f41ef9ac635b40d192030e163fac38484030506037401381051abe02146b882bd03b635cc084907d1ab6417c177850883b70e546b641d7ad665afa01ac09b044a00d406e80851aea00140ae8d79002635ac0088d6103b6358c0d181d71ada425c145859c83af03740428d752d720e3c9018d730e1e04243a48d5b08e25aca0aec28d2085039e13f8238810b102c04a80e71ae6150422080850cc21baa042c1051abe02140ae8d66810b35dc02f8d6d03ae35e42c2840308160254002807504e2039c6b985412be604146af907d010a0e446b5852907be119c23f8d6f1ab60d9c3a2837e83af102c04a800500ea039c6b98541020a357c83e805f1ada0a5c1498d631aca14a4033858912ca119c23f96e71ab5057685b8fec81cf017cb698d6c80bf1054002917f070611f46b9805f1ac6167c6bb83ad1ae20254b0d80e681d70014138827902b9039e6bb8005012a004c00895f5211a502c2b589fa80bf45fc0828d5f00be35c407581d71aee16646bc82832d72039a0ebc0eb00be35c420a81051abe001403380e704e209d40aed07f1acd039e8bf8583082a0e0c23384871ab6055c0668d69057a48a465f8d6501ce3572075c05f1ae204146af84150706121c6ad815708ce45fc2c1806507f235e492a8d7700ce0bbc1e940cd85e2496cb27406783ea057202fc1051abe10541c184871ab6055c233917f0b06001404a802d1af25b1c6b482f100ea033414986f11aca1b148fb402d820a357c6ad815724f900161938cbb020a357c0028d7502f63fb2002c3271976019c6b882bd01d635b40028d6302a601c41fb802d01ba00446b08013070a35ac2c183a300be489c854402d864e32ec0828d5f005a07bc6ad402d80ce35c41fb8327197604146af82bd01d635b40028d6300e2075c0b98d6905020bc4016858307123f9c2338d6f007a41420ebc0051ac60c9c65d80111ac2) (q (ReplayFast.packedGroup 6 0x160c6bc807f1ad2002c6b68fe5018a009c360802d1ac609d423380032d62356a03fc00b1ada102406280251976009c0168d630d8200148ab8d651f8e3f9c2c1807f024635ac1d48d73090659d46ad81651ae903160058d6d018a35c40ea81d91af20ffc1b240c5830a35d4013802d1ac609d43608025197607e406280fb20ca35a41fc8fe11af10766002800b1ada07546bc83ff1ade414c1f88027005a358c13a86c1004a32ec0fc80c501f641946b4915705523f920eac1851aea009c0168d6304ea1b040128cbb03f2031407d90651fc235a20c2c027005a358c13a86c1004a32ec0fc80c501f641946b4800507ee10141fe8d711af235bc14c905281f703146ad83f1001635b40138025197600143708d7901f635d41fb83fd1ae235bc8298fe7208618b48538d5e81f7002c9448d6c81cf00941d28cba818b002c6b680251976001407380c501ad039e0058d6d004a32ec002874701b6031624184871ae635d41fb84051ae235e41d9865280170014062806301f6002c23380d70e8e036a062c025197600141ce8d7303aa031417480e71ab6036c06a847f020e42a46ba40e7818a00b437940c583aa56ac6b880251976009c0168d6304ea07e40aa839f0ca635e41c98d6b03b21c3c39b81db018a41746b784072d9206142fc90c0818b03740028467018a039a0edc02d1ac656ac6b88155004a32ec01381f904ea076482286cd0d8200ba0ebc10701ad07560168d632b5635c40aa802704ea009465d81f90d82001407d800b08ce036c06b82e901ba1c120aac58b03a9002e00583fb080235bc0aa8d74801756ac6b88027005a358c13a8025197607e4360800b1e7607562c486531af10556ad58d710816009465d83930f3e401421d40fb804e00b46b180251c21039e06b8d5a805b00b414a8d69010b0d64013407f830a561cb64402d800a00b46b890531ade021403f8d6c810b00b46b88005212901fe0168d71000a01fc3d68d7480ff00b46b88027004a32ec002839f073a35dc3298d731af201fc103815b02ca357c6ad810701a901fe13c836707f600f436080251976008c002905f0e8601fc3d5837f1ab60804b6d407f84f21b040128cbb004643a436680050b0645ec6b0963f01ba1c84833402d804a32ec016856a80cf0bdcb61402d8b42009c36080251976008c002859f2402424c6b08d75040a0fdc0168d7904f207ac1d782071ae63f9c6b7803d20ae0214819402d800a3fd2013c0251976359c03380271ae200b46b18289213100b60128cbb03fa00b46b0802700af35c40128cbb003e5b42016c0271ae2359c0338057004a32ec002802d0d9a41140f992051aca35e420b9090805b009465d82bd000a41041d780dd01d200b46b940279ace019c02b80271aee009465d80050ca619842048d79212211046b2827f00fe358c0d380e703da075482286cd24a2154c6af40e7800a009c6bb8067081201fc6b190911aca069c33086531af2015c16082bb0516093c6b480fb0e0e412c07382371ade35747f38d792cf63fccb4940fb804a055465d407f84360a2407d4067804e35dc2d6866100ce358c10d962c80cf009c6bb85ad0cc2019c6b68025197601fc6b78185072635aa0c2c3df087901fe6b680270b5a35dc3308067004a32ec0c2807f1abe009465d839d0882153c6b94185807a009c2d686531af20a0c6b684031aee19840338057004a32ec00280cd073a11046b9879f0a9e35d46af815b0f76002c17496da82ab07f44b24105ac6249cc13640cd804a1b42033cd6d00ae009c066807300ce35da066c0731aee009465d800503da088410d8d611ac604146bc92050e1e41143a486cd24a2357c1cc8d711306101c6ba8d6f0f5645dc0668d5a820b00940aa8cba80af009c0128cbb00ae358c0828d6d0b1635e40aac6532de504162c181051f9235c2082c0251976015c6b18583057a03f420a84171aea35e41418387075e35cc2418cbf1ab503f62c18384810b0374016c02d1ab5019e32f82c080bf5bbc6af40358caa00d202bc583004e37bc6bb4027804a32ec00280270b06015c6b1908b00be35b42c28d7902ba196a02fc289004a32ec84c89fa80af009c00285870b1235e46b6828d1fe9009e0128cbb0426009c6bc85b1004a001403380851ac616a402f909100ea359402b828b007625946b48709004a32ec1d98d7325121b848b98d74810b009465d8085229d03ae06e80d4810b009465d8289000a1e52033c0251976017c1c2914e80bf009465d800500e60e7c3ca8d6c804f009465d800502ba0a346b88075082e0f4a012c0271ada00941ea4035851a0b02013c0271af207bc3754027804a35dc01380350b0616146b685872b82358a01ac0251aee00d42158d6c806b00946bb84e3004a35dc01a82b9006a00946bb8005012642340338d62806b001401a8d630ea6359c049908c806b00d46ba859d080a00946bb81051abe00141248d67051641fa01ac0251aee03ac0828d5f000a00d4031815902aa35a46ae84850f7900d637580eb000a024c848907f1aca0a2c6b489650e0e412c0d381051abe0d0c11d86232452061402f4027820a357c00287531ace024c01382bd1ae205746bc80350812425c14582af088235a43568d75010a150407e40358ea6359c00281051abe00d483f828b1fd900d66b681ed0ea6359c10f8d610432) (ReplayFast.packedGroup 6 0x148aa800505d2015c6b1802d000e356c0128cbb0016357c0718001000601dc01392731ac200a40178d650d9a1ba402d9153064d009e01680251976002c00080270005001601680251976002c0008003000a009e6b3809d04f2009c6bc8d6d073e194a002c0571ac600040038d5b0006009465d805d1ad2017c6b280291ac20854002405f80ba35a401680071ab6009465d800b1abe038c001807700b61f0c6ae405d8006026c6b8802d000e356c0128cbb0016357c071800100ca018403b82851af200bc366827d2429016e8b7933720b5015e0058001050209ec6b48d6500ae35740a8916e80af001c6ad82ef000600b40128cbb0016357c07180770f8500b60128cbb0ece00040128cbb005a35a413b82851ace421c6bc402d804a00b465d400b8002000c0128cbb012e359c13a82771ac635a402b82050016358202bc0031c7a009465d80971ace0f4c013c00104ee35a41398d6504f235e413a8d6300c2001c6ad800300ee01b40128cbb0b460e2c0748467005e5bb43664001800e356c0018077004a32ec0008063004e015c71e40279abe016c6b3802700060d74a8a8d6880b7000403180071ab6000c03b80251976026c6b8805780ae4162013c001004e35b403180071ab6000c03b806d00d6009465d82e900b6358c02e83f91af2017c04b8d5f01c61b540fd82f480bf0004174805b1ac601741fb8d75083a009c6b68063000e356c0018077004a32ec6b3809d03f20fcc36a847d22b501760038d5b0006009465d8d711c7a026c6af870d1acd016e00180570d7e35c202bc0271ada009465d83f707f235d46bc85a32125009e0038d5b000600941fa8403080235c471e8d7900b635d2005c1ed004a32ec00f820f1ad60bcc6b34001804a32ec00580271ac60004016c1ed041e08246b38d61000b007c1798d6a8003001c6ad8025197603a402f800b005a001c6ad800300ee01ac0128cbb000a00ec01c805d000235946ae802f06661b34374834d0191009e0128cbb000e356c07480cd0016009c02b805f8006001c6ad81571abe38f40b28d75004a32ecad583af1ada4a246b94057819a00b60018077004a32ec0119032804f001c6ad800300ee009465d803b007201746b28d5d249a1b52005c0071ab6000c03b8025197635a40138d67012e357c071800b1ac60bc4865802d1ac1002e0038d5b004a32ec00180271ace025c6af80e3001635a403b80570f6a00bc000876280af07b483740278016017c0038d5b1ad2058c0128cbb0046000c03b9055001635a40038d5b004a32ec00080271ac2007c6b5805f00ae1b3437480e921b1017e001806b004a32ec0f681f903c6358a02bc00300ee009465d8005074a00bc71e805e804f35a40128cbb000e356c0748025197600040038d5b02c6000c03b82ed0109002e0038d5b1ad2058c0018077004a32ec17480271ac6002c00080671ad6007c6b080571ae238f404d8d5f1ace038c04240578006007c6b08025083a01fc04e80251976000c03696dd00ad0216064903f2c7d01fe0038d5b0006009465d80972106357c0f080e3022208243e740678006009465d80671ace026c1d28d7080cf000c0738e3d019d002e0038d5b02c6009465d800b20ae359a02bcd6d07621bba016c0030136015a013c007039e0bea003c003004e026c6b88007004a32ec1d78d7309060f4a013c007004e35b42418d73004a32ec1d78d711ace000c04c96b6804f009465d800307323f42003c00501b6009c6b3800700ce358a003c0071ada009465d802d02aa5bca016c0271ace09d40128cbb03f2001406d80d701ba0ba400180770e09009e0038d6d2dea000a005c5110005001e001806d0705000e0128cbb000a002c6b680031ae2001c01684151aea056c0b28d5f1ab6009c0eb81f4805b009c00596e4804f001c0018d71001635b40128cbb004e356c0b286f0804f000c6b8800b1ada009465d848303e9001e03f8d65000635c4062800b1ada009c0168d6304ea009465d86c100460014003905f007a35bc207915700ea35a4149808501963f92042c00b1ada00f41b2400780fe35940018d71001635b40138005000e0e148ab8075070635a414980ca800f1c240128cbb0046009c36080c5005a358c13a800b1ada103c6b7803d0dbe1bd40fc807300fe359400280851ad20d5488782e9064a0ccc0e98d5d000e1b94092407f818a002c6b68027005a358c13a8025197607e43608023000a069c914917d0b061c4c7f39037070a35bc6bc80730bf608ec1a189df1ad1000e062800b1ada009c0168d6304ea009465d81f90d820014204800300ea0a4c6b2807f2452160c7e4407f8006002c6b68409000a01d414c807e8007002c6b6840901fa000c6b78d79001635b4204800501d601fc8ab8d650bf600b46b181a7018a009c13a8025197607e44b287070e1e412c3a6873704761894192863d087a0f441de84d7024210da075c0031ade00f40058d6d08120314013802d1ac609d40128cbb03f21b0400280fb245203ac38540fb804e00b46b182750d82000c6b7803d004a32ec01180c5001635b40fc80050b063bb48288d73090640cc6ad80dd01c61c846af40eb818a009c0168d6304ea009465d81f90d82008c00287bb05d20bc481980eb1ab501fe6b48409000a058c0b381591ab635d46af8487051d000e0058d6d1fce)))) (q (q (ReplayFast.packedGroup 6 0xe5cb4f46e589865972370c679299906de04d81b684330864b1746df88264a6a36ac0372c7105c60b881328da317acab146cda04a4f4a360c69525e11afe66c8c9a8d2714b4a9846619fca3f1c1f5465fa77e46aa32dc17322ad195633a927681fb03f48b2839d072a0e3c69b40fd81fa19541d483a11a8119567b983af1a6903f607e8f748ca702dc06646518536193620e864e81ef03dc59f84ef166a13e43268b0a8b8b158496f41d18b8a0742326c0f7167e13dc27d8b1b12fa18ae22692fa8c4b0cd49c846238c3610022fdc44525de04922c8cfd9081601a4294454f8d2e1aaa2a2c4272cb10746349837d03a1062630d9329265503de9ba93530d021a840c485030d762d4c2fd8b1b01ee12542c884c10f5e2ca43288fb9088e1f0491a854f26560cfc9a280c30c4903de2fd8b1b0d762d4c35081890a06188c594923506222bac1398b4d01ee186c2a246238c5617ec58d849b088e1a840c485030d7648d42a7831101862bac32886228c5717ec58d819309fe25f22a7c31115d61a8491a86bb16a60624281891b27a2186c2a745fb898e17ec0c9897d016a202427a8b348c4b0bec0f08b4c8bf702d42fd46238f820cfc1ad933f05f6086c75b45fb898e11942ecc013023516e6058811a8b5b46d435145ab898e403a2d0cfe507c916762b0912a854f00640a841898d7248d435c8b550642062435c8b55118e0a9c59484c106221684575827316990a9e35d8b530d722d54251915d169a07b418882a703c22baa153c6b916aa0c4434086bb16a6206c32884a326921edc364864f0c8e0a74153835f06b218743e0850f0f7616742a9854d1cfd167673e85511e05062635c8b550d021aec5a986510b3a2d1c19083110b42231c5758b4d0ad62ca425193490f6e062481586c90b470d6499d41898d762d4c214841f083a187c32181890686168c57d456b898209ca0c4c8c70d722d5434086bb16a614b440c881b09464d243e087b90a1e1cfc3a086fb06c205fc0c4855509fe15aa2d1cb4d067e4a349a2459d8b3a00b45a685a18d762d4c30d86b916aa194434085a11652128c9a493470f6e0d643ce45a18d722d541888aeb0642231c35d8b532232130489c8b1b067e12b49a3459d8d761ae45aa86510d022d4c54082a306420c444638aeb0b362d3430d86490f361e5c3d98fb92692164496a84a3067e44e4594459b8386581a221c6b10886192a2c8c6bb16a612549a4454f867e0d0c2a7457d870e3e422b5c4c71635153e57d928d1699152634e85aa8a8b12b41dd45258ab216dc2c640fd81fa3e1a288c2a30b76186c816932a8a130de400c83ea89c715bc8d182dc890f4aac1838317177d12162428cb70c4232e2242c6190c3632d20dbc40d036d119e2a48e8a843f0a8410f4437803a00548e6442b8ab24cacb04922e880b186499791d88807184430582930c711006608864681f7186c07d43ff9d3a53bc47f84a518510ff601d871087f71134b3043f7889659821fac097033d0fce34b8c6487ab16fca8343d3898a1da216ec2c905b90f4617f902f06010ef6281925687170cfc281913886ff034c0eb4367889e446a1b1c5b10c7a14b425484b50966109c24e954d11522a9c1b1966928fe17ac5578aad0ab2186c32380fb0f360e3c3b9922e86c712a429684b32a9a127455384b51152109c24a85b106c62abca3f89f5061a2a241898a7706cb02cc80f43638d12186c32687971f721ac43579361067e140c89c8a8886bb06c43b8872528da15ba1a6c5570cce46a4306432780c619e489842f780b6169a17ac23521e90bce1b4899c85e30d0c83642ed86b633c215ec36f06da2fd215cc44d07863eea0f4c59b03d10aa634791830b210a3e14782a9146d0abe03593e082af055c37f42a986d64612147c36f23090a1683091d8812302448e942838036005c0a7427f846a529213ec4a306fa4b44813427b816e117c13cc67d037e0b9213bc5ff23220ca2139c69b03c240a4a4980d3260e19f4246848f2aaa10540bd8075051600c40eb822684e33cfc9e24261aab62c8a12ac3411f6a1cb41b042518b7a1724532423ba4ce08ec2e685c1195908ee933823b1965092628b8a108477159c93392f2846f01dc2e6944a8443121c86e421f8b96186c92e85b8840f21b42b74205848209b20c2c0b9030908060dd942283f7112c9af41f9aca6561c7e7920a83eb0344168932483e718ac37e41ef8afa19ec17241db938643220ecc2cd01660b920ebc01b03ab004408b4185838a4512005c00b1b76369c1288db482cb141c637416398c2142c63f415baa72320a0acc1b110a905560aa8e1d01d233e20aac0f901ca3382092c6750cfa0bfa091c37d0b2504866a98d570d5a34ba07ed165074a350a07dc5b30ab2583a07bcb4d0b762d4a075c09b1fb1039eb218e1881c717a429240cf889659b2066c4bf2225032e30b85bd0c8d01fe168807e81930da41db89c8818b0da4ae64085acf609a430a91ba80ff445c4918ec3295901de2e6857280cf05ec294406584821842031c3c30c2101869ee84ff27f9017ea09942680bb01441b983ec80b719ec33982fc80af185c2af8df4805b06f4b03402999a603b407f80f6804f0a648b44025868a2332005c00b1e260954766400b84ae094c762400787c24eba002c6330c72104c30840038782438a000c0071ab6) (q (ReplayFast.packedGroup 6 0x1a742d890b688e724cc35d8472894f12c445d84a7162112c624d84b11179427e84f85a888e7078434e85b108e642dc85d4473862e11cc2d89083218207ec86185cd1675430e27d90c30b9a25e2861c5cd09f24bec58350c18b9a2c5a85dc5cd0e0942e61db910688e70c5c0f0869d0b6211cc85bc2cd20ba0bf4180817720f25132239c5b10b9a11ca85ac4ff27e511ce59d8473164916e60c985b89267173449950b38a1a3332854c317168111ce223850b093e1a74239867b00b60c0419f80c3092d11ce340869d296e169c1bd861508e61d748ba50a785e22f3284cc50d08920bf4180833f01864f4284bc0c308ed425627f84f113950bde34e828b051a0bda5f7c4f909ee2fba849c3171649422e18b89789267174c3508a67062e0c845a490831265421e18b8b48a10706fc0ec507f837e432283ecbc709fe2752833c317168910c62189065a242007c667505f8f5e3ee43d887872a6653e41f1505d859e2ada82dc3c32ca909ee263827aa0b312ec86750578a2628da82ac3b721a9414602a814ca097186411a92e2a0871cbc8354de18a063782820c0b723791dd630c8774a07f18bc31880748c07064c0a8814b001a05c4089440f8c5e47f420790e287af156c39887330eda1c6c3c58571250e0f5c30150378466018a819c76f0f0a546a80fc0b7203d3f560358fd4833301b40388198a0532024715ce2b029d409640484651abe00647155005878646527fac0bd1aba007c23246518ca2333a7f9c05529853fb604682c09fc3004c1164fdfaaea523a0fdc67903f538560b98e149fa355d417f4f73825e13aa7b8c05510d2333c4e495fd029d3cfe2ab8ce49e7702bc4344f378aca56c221ac43523353c4e02a826c8eeb1b243ba864899a701540a7443599a61de2023d13122360f0c199860f1fc210d402383ea9df7090485c80649def11342b18ec586ee47c42314923a74e248a75fd5791d4f023415f45098a123ffa74ece9d066644c2752c41921493a761e180630c1e159485a4e43a23659ac33c83c300c645bc2754e3d862e03da71ac31501ed38be33685fe9c57569c0a84e2796160904032860f0cf65a8c0ae42b580aa448415682b510d2053c969842f29520f0420892e7228a08aa70fc097050e0b0270cd3490ba648f2708c09b211937de1c98efa9beb157c97a4ce399c603e470f4defa3724a6267dc0e901ca33ea6f6c1c7234936d60e3826e9b5b15649e14d5d817a35748824d8f841207f475f4d8587263a9a6bcc0a309c535de05e84629aeb185ca6f4d73888e115a6b8cf711dee16247b14d6f8c2a537a630cc611c5d34060fb8d0099e303946784d6dabd238ac1758e229ad7185c3234d6999ca19e488d4d678c1a091a6b2c4711c85358e6308e2c9ac315642d9856c9abf0074a7147bf8482449c19d867b05a205ec3df90fe866b19fc19a82448dd31ba46a795e71f15357633e845e9ab7085cb4442938c16184414982449a8f0db411b46e9a4461ba46a34cf9885e10d403a4cd986e24912662c37d1f310f561ea94db0c912cbe26186971e6d296e087801308c906ae0d58a5a826f04dc662413d8e864eea09dc5c917cd04de09d813d026e3612540d48515022cba669c71f2b21299eb2385cd24c2175c5334cd18d5a3d9265fcdcd1d4a1b5c71a43918722557265dcf851f220e347cf4cad806e00f46c744df89be10441e34c9b862227ca56cc29f054a2b62632c2a50546250a630cc6108e211b47ae4c619ebe11bc7b54a5198c20c441868a5098c3287418f8b94982f0c7c50d4a6986b60d7c7134a2394d22ecc18f8a2294d30c441868a6896ab2d54186831f132d2d564a3831112ad2d4e0b6819c969b29c415189fc968f4c9c0398998967f158c3768402832f06f4b03856326c90276019819701392cd64a0870d862e1c324a0c941062a2d5a594d51116912c6e18b8b3c81c303a40708cd081e737b40798cd6961709041354afb83720b9a575d31b194d2ab65f8836f182d2a062868b2294cb4d2c87794a48f571eac7ef4a37889e12324fdc1b12c05277e9ef84ff09fa26ba4e1c51509d5266604d8440930700ec01b8dac92fb0904af849658cfa06fc882491b88d611b471548eb8cee19ec2d348cd87d600641f248c7a1c23492444c5b70ab237da436c3c321c5206eb3686792255206630a8ce48f9f125408a47c3897a033a3dec0b501991eee00996348f6b1c0c0d947b383ca462c14482668f5b08fc307479fa4da1e7a3d5d17f24351bb631890e2852b049414a865481574bdc4b640a986861bb203cc079005d029e2e489ee814b02ac05480a7014a2c7a055c909111202ac465479f95fa0c54475479da5762d0a3cad0752af91d9e1a189988ec71d8c74486411d651d8e322863f1d211d4e9bb8b568e9b0c5c5834749a3fe511c19089808e8f29a41898b4a8e8b1d14450831514251d16189831d11911d0e18b93b28e83158c2f5966e8e23113c38884e68e6f086c95982668e5b58848d6472585561c8615880748e2724ac0c188868e23113c3f390db09151c3e0de94488e1b0c84464470ba5b62d22384c709141a0c5444d4709863a0c4c46146fd8dfa1c1618b93548dff0d0c19546fd926a0c545a546fb8cf619dc959934d0b4d1bd6224850d08e51bce1a390188de30c5c59846ef8d025a6a215c5b308551bae34594068dd3) (ReplayFast.packedGroup 6 0x49b633e9250a4cf263c27a8b98a4c32dfc27b8ba2a4bb02fc92dc1bf05cd49665b984f91745494605f9440a49b0d0c976524ba81e13dc9d15249aa2e3102922c61929bd49064c984ff170548fe0ef82bea47b19f455b4c0789ea1404603523b86220c8443c84fb11ad1bae30c86eaa343249427d8882946328d451f84f9146145d659e84f7163127ae2789174933f02dc8d04969932a27ac4b49237133d48c697e8177023148a61888b92a44f06fc8b85223930e126c4c449b9937213dc27f89d69373310c27d89b8a43f487c4b884fd12dd487e27f850115fd12ae255849b164527164e289db09ea320a4e2c49f09f6271290dd21b137a13ec623521b89ee13fc4ed521596fe126c5c651998d0a1a1c5c950f5881a18da761d37d21e908060278200825b04b472384eb0cfa3b0a723c12d09d937ce0e280b32289361e0599012998737cc6c38cc31c8d43ae8cc8b7e95831a0c560416382c6141c98a4bef97de43ac606520d970213fc4c85203991e2c5427e8b0496e3480c5b884fd16f948260df91faa40b2e9c27b8b82a40713e427b8b6aa4034f648ffc4f704e147f633e92aca3f702e417351f7862246968d284fb0a022dc28f8c32123df0c4446884ff10f146ee18891b5a36a2df427d8986a353140495b51a5930a13e44c6507d862e29ca7c4cf8916d614044c34f8989fe13f44c249499f1213fc4a44bc7978e41f46205195a3e25a9451f51698af619eca754f0f9e1e06e415995dc95831a143438b8e83df07bc56085b1039646920f7c5c10b9a07bc10a8311175929ae1b88a6a9b3313cc27c8c7e9a831c3c0de93e298130acc0de95dd27912b062e081ef042a26b618b93408df70c448f745d78bae26b427989d08baf140427a8c088ba71584a0041ef958245a437d85d30bae35046cc837703dd36662e986fb0d4208542434d41842a47ea69ac1c129152b062e686fb0ba608549b646fb958208542d891f70df62b025b7cd99243e34d41d18d4096c3140427a8b6e95832d84560916896c31aec8dd85cd042a46a48b491950b9a40441888247042a2d8c5488baf17462e345b0881720da08d416291f9abca1f128ddc6bb042a1734188919f931e13ec5d15169a3f246ec8cf82150bae174c8b481c123f70c4451351f9a376085435085d3090d45a68b4919ea3ef00b4b3883e6a3e313fc8f3c4f7129d46ee9d8919ea3730c5c57051b589fe4f5237dd1950b9a085435085b1144606e4ae18f0f0df60b828d6c4ad16fd46ae0ef944ca3530c448d1c32111b1467e10a85d30b9a4db418882150b9a46765bf84f70d762e8a480c4b9095a24028ccc4f1173146562e6821506151d8603682be8d271a4c3b05173a31645ca8c4c0172b39461e6368150a2fb1584442515da16a4fdc4b843d18cf60f420f7c1c103dd29ae2d8915d0b0111ce2d5946a842b174c239821514d60c5c8be42f5846a0bd48f38600a30b15849af5183a82a45dc954517d8b361704b028b4e982724ac27b890697e32fc460784fd18852fd66098c4709f22fd2609c4f7182545ee0e190faa2ef140cb1d517589fa30227c4ca310a02252a4a4c4fd129129ae10a8f8914d507be2d880bf03dd45562bc86730cf60f4406b806f02ee45528b9c1e5051209a252eca5d09ee290a523ca6109ee291a21fc06b00e610fa535c5d70ba61704535516b86ee15e27c4d16b003e11cc2b08f88a2d711cc8b4c561233145468a8930c9ce30c5c73842158d7608528b2c4f50a0230128aec5b10af219e4a174e71864222ea6f2cde51ce204e475a515583ca016a89dc0d106960bea89cd0cd05f5085623991392b7611cc10a86a1056e268289cd1392276455480f915c82e705cc7f7515da27253628add4cf0455455689c913b08e644e435082b722b6455406980d1070e16c48ae8581003645928aec01d002645728b2c01122bb457408d515588e644e42d89154a2bb067404c8792a2b716c426680d322ab44dc85fc67b217d454e0098116a29f16c48a6c3770b0144ee190913aa283004c2c0513b8bae170444e47d586e21f54b3650bf8ce60f4210ac21508e62804239900903964672804c5b127f508562398375042919967a583591ed5085623994c72272085423985b1217e16043508665099a0adc0e48011003616c40eb811b01a23f540ce900919f247ea332c5b10c7702d466c421588e6085425f80ce842b11cc89c80d30b6208543d593e4842b11cc1ba80d30d3e44e423986a10b6216042bc90bf0cf219ec8a094f505fe077410a9561227605ec67c8665083218ea8a0c4730b6215e433d956522734ec4239511980da01c40ce4933862e2c62239c9330d7611ca61cc4ef09ee30e25f8c4f709f22fc2239c5c10b9a11cc190892f2232407c83351198b9a11cc64c84f71895445e18b9382a20b0c5c59350ffaaea0bea87ad3f518f943be92b84112ce543ae27e8c40a1d3113caaf50e1848a183a86cc115001e0462865d5b90b4928d627b84fd1469430e9098a088cd301a433450c1889a19fa85dc107060142de05a95489fa314a40ba84ec941b0b447e88338913709a400b826a88e72834239836511352836239831f062e1734506489b863e0c842e6889a831f063c08c44b1acbe117a239c93308e642dc25890baa16f07842d880d30c5b53d4a4993eb11d600c4316822d219a006c08844b183c2))) (q (ReplayFast.packedGroup 6 0x12fc86751458d420ada089c4c1032602bc0a8814b001a044c9248171002e4512924c4c121aa144c00393d6a48f0adc35e4f3b83263cea83fc67b27dd2fee924951717f531f605b819320fd275663e84f513a948f69368816a47712b42518b10a44359b41b8844d24421192551c4fd154548a653b84f714f9488600a938692df25bc2798974895712ac588849f16292bc657884f715e948661b490fca3ef18648d8427d8abe09f288fc55b0ee21e9c8cd82c5223d47c62ad903a81c7038c0e0867b2b9146ee0e591c4a347064c0278150a33b06a4328512d832602c483fc4c72961240622694d124ad14ee480853b06220c8483f84ad11a141fe18883210a76125483f91a3019e233c8ce850110f141fe18883210a76125435088d9234641fc43c8ac7260a05dc46d923b20b20da489684f5076e435446a51a386220c84a51853aa33b125483fcff5158d405627d84ff11fd3f8e93682e2818b03148784f0f8d7646d229dc53b254d35de90c8580981b13549564b9fa242387c7894b67a60209b2115cfe304552a360b580d492cb02ec92146fba1e2007cab746efa1fa282229dc3110a76572a328c651224114ee1888965158e05dc37d86ef0a760fdc90691f109fe2e14606898692cb1aec377d23b0a770c4437d81ef158e05dc37790151e1e25948d387b70f5e1b247dc853b151a2d9a5bdca8725d92a3680a9163151a13c45cf8d7729bd2a3654484f115192d9e5bd8b67176e0d0c9d25055970a2e0449f8b5a9e1f1aec377c3110dde14ec19084f711ad25963778311158e570c29d832113c613f446746ef83de0c44563896506d2562437791a29aef2e7c30b8b9a9877109c5514c0da0aa4e2a5f9c4271ad52eb62138c0c8df71bec4804a8b97e613cc61d46fba0fe07bc35084d106222b1c0bb8ac10d461edc3c086c9175a3c3c6bb8a8b0df60c846fa88da9aef07bc35085e9070e3e4415b8d7716f20df45c04f0f975a2b1c0bb831120fe3c3c8dd853a9e1f17a47874bad83de2b1c0bb8ac10d461edc3c087b10ee20c4483f8bad0a764ee48ce4bad95822eb4b4c853a9aeb0acc9144a8b97262e3c6ba8a8aa3771bec19095cf11a6236c1628447244135de27f84f70d7626324b2c9651aed417e9d4905ea0ff2b1c18891f720fe2b040f786a30f6e1e043d887710d42259405e958908c6117c1b484d32376476435d8baca3771edc3c08baf0d7646ea914c26904de3eccb1151f7a0fe2b040f786a30f6e1e04188832111a6237446d8df50df61aec91d51f18d420c84b2851c5817e490a4c8c995131237d44c84bad97622eb45d78df5171946ee5da8bbb172246ae2ac947aa33315843d542f785120bda2dcc4c70b71065e99981968deb1a2c37a41898d120622302c6790c0946361458fd2995b00e465645c18662554a13ec5c104f906262e58188933b128c4ce510d935a58026fac68f1be943be0e591fa96db2db427c8b8aa107177c2e9507f82ee2b1a441d3891106061c4ea505fa56a25da825c4231f6d2c0e27a8b02a08706a43408966a01b177ca05500b83c255b2718cb6307c509ee33a900a82ef09ec0bb80b315f5077e0ef82ab044d301e2518b7897c70134b3c4b6b8a9a0fba063c36f06da2dac47680c717d11cde00a800f0e6e089a4f1c1b900a62716137826d0556093213dc17704f6443490491f093574ce42d74969980e26aa1e4d673079201c409790ee8f730dbc1b688ec84f705dc13cc0bf15f505de923827904f60b3434e81e105fa0c040bb905d0bc60d4c83c91aa84f309ec35d82790f7246ec0df948a84f31ee405b896904f249424b4d20923ed23961b78b6a8f731ee435d827a9157014401047b9a41248ea343c44b096109ee13d908313c50bce25182f284f7278c34381ef2086466413d88ab138a1a8c3d887710e5e25a41678fe9102e06a43dc88e492d307bc9b6918d09fe25a4057948b032606a40a5919b023a2eec8358be2938b38c48c6427b84f640348cc81ef138a4db435187b10ee21cbc825896929160316062956ea09713eca7f49c5816e1254404845f138a19f440b504393c61a1c0f7905d0ca6412c340918d09e212b4a01936d0d46563cb3187b1023a2eec8218be2a097194c4554e31893648a2548c4ad1709278e83f89e28f7307bc3dc49e38d0e1bea490cba909ee2e12489c92109de24aa472cc4d09fe278a455d4ff09ee46323dcc23723360dbc62b46878d0e4174166869d03c20bf4180817720f206fc7cd800f044d1a1e34387b920ba1a040f788ab16f6239413d83111c6123960f786810d461ebc7dc831116ca2e9c1788b909157128c256926f28a11ee634388ab11ca07bc34086a306221ee439f87b10e2e244c46e8baf15261364a6981811325244e3db86c90c32417ca6f8a9091cb1a8424a86bf247a12c2455d04b094612e447288d31156243c48982cb068e08d430c91ad8ab609da825c1ef16f6240618895ca8d0f07bc9b9868720ba267c480868106222dec718d24117062ebca4581a91f892dee976915f05462a1a480c99f20ba12b43408311235a2d6c5448b830686412a343d37307ee417434381ef234e1ec43b883112346572c9dc853a8d0f12b425c8e311202471446888e3046a1a1c1a3932c939713bc27d89ca930f261c27f84f11315261e5bd84f5130d49c605b95672b8d49be188827b16f1) (q (ReplayFast.packedGroup 6 0xe8c61b83a90742353a61bcd3d075e3e0260bc07101a92a46548956e981f3494a578f44975f012c22043a3975e303c1d183a51aa9303e6a583ab1f3d301e3138f36980b0e0c3744bf99a560e346964bbb848a18425b0c3af07323742210c4211256108c4784a8999e62d840728cdd19b51086210842711ed1ca6a4d8a888c273f943948612976b382c0db905321c52ec60f88d18800b00143064b739a76493c6a248e591ca2dca5d7cf851efa0ec469c4ba79a123b7c1cc8eda973b2e7468a83951a252e761ce83af1df9219643281f703fa3492432cd17041e3baa177c86505de0bac716486590ca3bc25c8cd171dfe0e647814b6d99f6338a3fbc7f718f2126462c4b6596ca2db25c1c6811f892dfe7c28d55245a0e947768f9e906f070441b912e96f710e4a4c934296f310244cc4837803a20da5bac20f041207f475e4b6f9a0a341c1c68d0296db3454688838d1a252d965b283a507323be25b2cdf71df92c0e68f838d1a411ba65b786e88a8703a4581854296c333c42a14b03874a0e4c71b4ac187323e92550c0bf05cd2a4e30c84009523116c7f14a89951212d424e8916951324b42528c7094a3003c00882e6944b10e407e415baa72056a21ac1ad086927ae2de892e93af08d455a49c389fe13c44e949b7884230920adcc6f0a1a056a4d4c9a90952535a4d4d2b91889268e90781c71e2109462e58250933b1a7c26080d320ad26564f58c3c93270ddca50499197f213d44d1495d92ba490a4c7cd99180a13bc607496fa2ca26a24aec371002e4e1a4adc8b909e622fa388c12b13861b6e0ca91ce8d3725bc2808b028ca7194c28084f312bd194e4ae84f51541171e2e3897509e225c22e3c4ff09ea2c4a29dc94d09e2252a179c7710f0e4764a7994f684ff02c48d1427da12a30dc27a89b682ef275c27a8c7e8297253c27a8a528227448497f8f1281c71a1413e40b382260c4405980e3132614ec0a5924109ea41045ce4113862202cc071899309f62e9a071c311016614ec179827f01660c44071853b032607bc5d7814b158202bc79d8b83022605445498141172200fc35d8b6509362eec1a191a7268e1ec45da871702ee46fc512427f81660c445ba80e30a76144413f42f38db60c7c69a8a2484ff13f45c1414b81661b6a071c31101662e9c90284f909de2dd43158b9c81670c4429d81ef0d42194c17985c701661304071827f130e144c86a844f0e220edc0a585610d36166c33f82cf0a31052e340814b12b61e643d887c5234e1ac4548898986b219224adc7872552483213fc6530a7602cc260819304fe02bcb4047cf801a531213fc0e30b8e07bc35093d9090e1864256937f2055052e30c8621176d038e35d86528167171c18881ef0d421f3c071814b14a202cc27f922316aa1a8c0bb87b70f022642059c7cf14a214ec0a582f30b8e0c4407180b3170a2a246038c17269205dca7d87b117022d6c3c3827e816702cc7c440e38f9e171c17983110d42038c15b8b5509fe305a0a5c7cf0ca614ec0c980af029605448a5968e8f9f171c18886a10f9e4f6427f80aa8f9f171c1798653062214ec0f786a1032614648dc93d90d0a126c22384f10d464efc3d887b70d761d543c086c9090e37d44d68561005a177c2bc836908ae028c908924516f5171e1798653062214ec28887cf237641042e347cf8a76194c1798511098e0c4435092210156140439645c796c22614279898a8a23404489642f38a760c4432982f31312144408989870a2613046c387108a2314ec188865305e626243e7851116fe13fc4c745118b8e07bc29d83110ca60bcc4c487cf0d76144427f922312b64b2c4ca4511862214ec32982f313121aec2e381ef14a20c7c5bc8b851512286c30c82a302ee537c8af8b810f321444234911e8b8f14ec188865305e626243e7831f1e1e267427f92230b8d2676179853b0622194c4c481ef143626740bb95c30f9241524cfc6c91f6d171e2e38994933b1dd45c247cf8a760c4432982f3131207bc0c980af0f9e2e3487592150d0a484435186bb0f5e2ec47dc8e308f9f0bcc329853b03de29443e74989898e41044cf80b708ca0da45609267133a2e2427a89889583267c63e42f38616194c188853b03de1a842ad82f309822b049ec84f109fe4efc055851321aa1aec9eb83b7090e107430c933095831a8480880ab09ea0fec9df42f38ca60c4429d86a123721a1492486a1098e2b0405584f5277e0bcc3b447cf832602bca45814b0352452c3e789669583131c80880b123720bcc2324653862214ec3508b6d0ca62b048da95a324012b068dd8abf03861462547ca8909ee2a3a4c6c98d09ea2e5a55fc0b52485194e188853b0d4249643298fb12849194e92c83110a7607bc32991b524c2522c0d489670d062afc27b8ba5063e05dc5104abf863e2b02329d25916da0c4429d81ef0ca602dc528923d233e259c9368abe9f63194c7d85259862214ec350920104e20c2c27d84ef01564efc80880b123720bcc87e4b6d86222db45b891a52b121a8413884f92c412b061888a1b02ee5302528c6850d4229440bb8ac096db0c4429d81ef16e2469480880b116da1a1493c880921fa12541b4969b24b149e6a4693509517539454552778a064f5a532c4ad14c902ce059926f838e4e5c172519d86d24672928c191266d4926b4c93d8a19f) (ReplayFast.packedGroup 6 0x13dc575931b1a0d10de62c89d7179d0ffe98c931e87d3582496a43ab8b0e161477743a78bca4c821d1c06b00da18e21c8c00d021e05421b5c28d057d0b7e07e822303710abe303824a818f489c06341df83be0e541d78d4883bf35441ce8f8c83830c444c341bf8d6e382a0dcc1bf287206e47c083951ef106fe65d83911efa0e5c7ba41b987420e3c7c541999a663da41cc8f6081ff34c47af83991ecd03ae07580ff189d02a605484ff0241055e4e18c3f09ea26fa090c343068a2d6a07fc36b06de306a075c36d06de2fda074c4f710f5031e528905d069e031c92e80ff01d6573c0dc8afb1a6e268c33e86771e221ae400a812102ae03a40cc86bf2c2a146c956841522fe077c3908cdc83330e9c7ac8d2f0726305c7ae87b907463f1a074c0e701d2066415786bf16c209ba0abc02501ce0fa42a983ee82431ae400a8f11069e55c454680d901aa4314ac7806900e2155421e826d07da4e1c303812119961d8425c8c7d095e13d461f4121869e009405491e30972379409086ad01f23ae2075d25b01fe49741a780eb0da207041708f11289219f433b900d0d8a10dc47280b30c664ab48f184850d7e3dba075c0c7003a1ae406380eb0aa6031c35d834f01fe497421b80e7004a03ac063852d05be10cc00a81bf156e19f41d581ed1eb23a6c7168d2f02ae0e4c8c78f5d08fa04ba1d5c6bf0747151c24583ec85bf03fc92e843701d6031cb1e812f156e151c33e84e905bd03ae07f83a301fa0eac0cc8a8d252600541578fd301d50eae07f925d069e031c2aa86bb086e039c01283a70d7e144c66540ffa4ba031c07f8551018e1ae457d81b91e22031c00a834f0a9a0fbc1d583e901ca47bc4ef43e9868a3e221d5c4d1069e120c1d58bf881ff031c2a8925b01fe1ae406340ff906e007407f80c70a9a519207fd25d01fe134406386bb05be563c09780150a3e58f4075c1bf01d50b7e1a782df01ca332a16fc987068e266a07fc4d1069e031cab8953d09060354ac7867b05be01c41e380ff0166478c5fc83e92c7903fe0348c0d1a2903b607680e99c5a03a469740ed81da03fc66b42799eca34bc1cc8f5c81d70d3c11882270bde4a542cf8bf9004a2a1c2a18cc0818f03ac13c95cf059e031c4f189a084f309e4075d05d24ba031c075925b14a202cc1ff86b700c11d8669780f91d350ffe1a780b3033610dc073802500c24f1c0df82e11e2219f433b88e5255a03f41ff8d131c1604bc6814437aa7a036406a867705be47f4034847c81d7496c528925d037e347c26a8437099e1a5c1708f110cfa00544d083ef01d6124c7e48b7919b903ae0758fd90462089c03591ae88fb01bc28f8cdd1a6910dea9e80d505be01bc034851f0462179469a43e98cba198c118415580e61d82063c0c72b9e06e457d867d0cee19ec1678a511a6e348478889a3002a09b4137823f056205541f4819b01ce00941a786770cfa11f447292ad15120ffc6898437087123961c3917f2c2911f69e38bb51cf20e9a1f4c34f01b2035495680711c160e149e38e79074e0eae1d58024874f0e9c69743ab8642478a0aac19b099e23940aa83ab07d23f647e4849287d30fa47f38a8887572ed41f7415589aa133c21c8a8908fa05542f292552099055621c8a89045a3ef421c834f02aa00942108f571ed20eac6964155869e05545b688f901cb2d9407c80e519ad2d9670b80e919dd23e65b185c9057a23e43568d3e91cb035470583ef01aa382c26784830336336c7d9834f17f22d945b182eb06b633cc750836d11c9336e06a8e0b099e120c26a85e519b534de0dc8d750bc65742690c279018d347e35b84d495130d3c5fc8a89004934662f195870aca594c313957a818f06fc0634c17926a0c4446c4c0daa9e182a550c49d11ad147e0378069057d031e0cd82e705c23fa433e86770cf60d3c5508f11001e031c14986b709aa39e428f80d91fca039c0128f59110734bc1c98f5c8a3f1adc0078c0d182e3374abb9586818f2a8478886c505ce003c7f4834f0336147c06c84cf07fe039c0128f591d3638b44418d13086e031a689c5211e5a3daa28fcaa11e220b9c0078fe9069e0b8433d86770cfa066c28f806b00d201b412280d51a3210dc21c8d1f070a344c21c8a889a3f10e47f4834f0336347c0128d3b0bca08b4306915917f1347e07384d50bca08b43069159151134667fc85270c1a1354249863922b21794116451f869e066c68f84370872348428f8d37004a34ec68c8d3500e60e145fc4d3b8872135473c84211ec934de21c80e709aa346469a8073070a2a2269ac2bf2d0d346681f85e51c6648fc118451f80de01c428f82bf1a32124a690d571218a1f9a68fcd1501aa3fe426a8d1f00e60afca944d1f8a4e01d424995791a3333741c24d1580de01c412282bf0c1a08c47f582269a2700945fc4d119d063a7c3218e989a0f186c6504ccb999613fc278887e8c471a243114d03a14213a267dc1c523f533c6b09890499c70db41b78a9e97db0db41b78bec9513150c5444cdd8462167c1134ac19f322b046ac4c1789aa45fc1c28c170919336e00e86e8986f32f40fe8cc296c3459cb0a43b396c237721d3cf65074a3d621d1cc3707460ecc1d383ad1a6d2fe666d8bf907260e947ad4cdb9eae34a41cc8f5498fb49ac25784b9137d31161e38402987b0e941cc8f30986f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13dc138874f1e4e126c05489be88ab1dc427f896d1f4e11541ae49bfa05626fc3e04ef59ec2162c77a47ad93c6339439a86151e61196622694408c4b014c10241f38482576487c833b0cb218920bac3c3089e47d4851911b02ea3dac1f5804d00ea07cc3d64f6b8cae1eb467c4efb94ee13c453d4abd92da13d45714a3386e63ffa4edc3b728112746029826e80cb0f0c0328efb0cf2011a4c6c98d09f63daa0a5c14b09f628ca4b0c96109de13d44ed4961990613ec4e8495f92be13bc27a896092bf2af427d895e9ed713bc4c54f69966e13c458e4a199ed63da4063831114313dae3508f69018e14045aa4f69ac420c5c8d44f678d020db425982369eb30c5ca1a4f318f9a4d82777c01516cd1a6e7988de50d361a847ac83d91dde3a527accf591d2a13e428080c7063e253a4a4c31f12913d667ac8f31a1923cc27acc6a11bca1a6c2808eef0e913cc679883e722e24a9a79dc23326b53cde19f95d89e630c5c35080c723521cb2793c31706222b82788cf51071a48ba787c67909d13be62ac876d0ee64d3c42e4b6d80de0a445b64eef898e4afa74ec61519953a6681f860c8b5f0dec2d74d5ba7324cac4624473a02211ca387c1c722d1065e38781968c0b104c3024ced86e2455263ecd5b0bed1cde00d873688e754b423943d783620f5a023c047167f3a747214a5b80e62cfa4e6c00f14b526b630d91b081c7038c4c885612d2a038c4c88cf3005a37424c8ccf3135a038c4e680930e864ed43508ced18fa48d44c884b309464c4ca2d8d4f86ee41624c8c6a123e6469c3db84f309f21b2498984c70ed20c5c4c8476986ee1da24e7c0b10326131c1538464939b26b4071809319e63742049d3b50bbe353c0f0941d045a024c1b540e381c627341bb89ce9bbb0c5ca4e4d59862e532a4e6c9cd19e62ff44e68ef9135a33cc6918ddd1c2d273667986a11dde3be407189ad0d42273415b86bd0d8a3a640c98d58939b33cc77e8f0f1df226b46ee89cc94eb0c5ca0d49cd99e63be43628ced1c561a8c3db86c914ea13f418b89cd01ed29d618b8a749e1f45140714dd19ba24dc277ec31724053be677c86a101c60adc9b94ef981c633cc3508edb1ddf39c4775c4fd07b13b6e0c982a6829331b40a44ebdaaaa4342750c04f2b090a9e05682a69d3335dc02789c49ab3013c8e7826d04de0ccc6ac40e399e6038c742c6a11bef1d2428083d881c71a8474c86bd19e637dc1fb8ea11d3233cc7428df707ee38ac26392bf01c53a8618b84a3160214044b94e9999e6511274ac317286d34c618b8d309d0b31f46fb469b862e1a6a741d08f08b938c63b490fd016a134a53aca75161a2a345844bfd895a39c25e0cbfd127e2f02253c317094d38ae34286832209385e35094b89bef33cc6f2c317243d377669d857e9ba313f43a14d99a6e2126ca2d4d858cf244226bac57f22e6016a6b5c387079a106a2ebc0bb1c55038e07185d69ab315fc2c0859700b5354608d96ab0221353e2ef964c872304341c84d45a28208c269fc0d322a515ee85f857a9a7b4accaa982fc9a77034c26091989a6f034c08a4d3582f2495a699cd31202212cc46049cf8176576a4e6d1f7163926468fb8b3692df128c51d4969a5da4d1c4f340e3939a25a44b789910c2e038a4e6c50109e638644e68617139d34c625993f89a530f0c6728065080610640388f729a470c5c91d49ad816643ec67986a1135a177c28c49ad816643ec4d685e919e60f9a66ec11b1106045a4d6ccf30d4226b466e84ad27b1348615189f69a3f0f0c6728403081a233268acc5306fa30c24d6ccf319da1a848d387af1f721edc36489ad090e344e30d8d07931245b2679c2e10cf6560c1734cefa15a0542676c5b121f607ba603cfe5180d337663e80b299b70c7ca314b4d802e38aa4fac9f909ee27d256ccad9169916b634285ac99af12fc2304ccb8aca5a42660c3c100e9302e819919a953f13e427b8a9e93ab2754a8e4a91861a2ee24e9ca911fe926be60589d309e626ba605c50109ea302a65dc6790c1532160e382e092bb44544ae4c7d86ee1b12519c4ef1299275627784f9146514ee29d84f509fe28f24e5c9cb13a9235618688d4987b16c484f49c396060d7c4e14b039a4630f458149ed98b213fc4f64c7393de13ec6554c3fa6f243340a64c1785322d925d6c4231759303627481791a052fe6345868918e52f6e2db8ca497770f1c3074bb5820603f25bcd0ff06712db60f9860c96cb4de4ad984e896c3580cb05885496b3007c87e40c783b6031a57dc32119950d461a88d6a8b1f073c2ac858e95d710642014ab786de485a546c61b29bd2a2632382f3883a0bca4f1d06b13c63ed2543cbdb09ee2f3243ac8af09f621d24f1c233023a0c9a4ebc44f2d15270e6798ea1074a36124dfc5030c2a35a24d1c3372d460d524cdcc0109fa30ca4c3c55b2c2123e604d90d129aa0afa472c45f222619d464243b38766331a3dac7b50d9d220e0b580da906f55e415f43a9906e0ea44414847a3b2485c49b48379eaa34a41ce8f5887530ea41c78d2a8ec33a541af8f268e4315943768bba8da30d141a18b588c0f0fbc2aad38d07d9150e018822681e70d641ad8ced1d0e0e4c74240e181c203ca28dcc5b09e2325a25cc38901f912be0399380818f4824063448b8ab21634423856e88fb3c7c8bc443d87fe) (ReplayFast.packedGroup 6 0x4dc4b4c836f088e48d422b84ff046e06a416d8c1d2615351e25186850d4204f427e8d4726e206a413f869aa1f713e409e50959a62469c3d88771212943ae21881e1009a12aa660c1e1095706ec53c4431886212ac2608cc1009a08541fb9371095a0dbc7c2801d1a7d330621884ab0982330483ec19320ab00c4b0f4cc1886212ac4ce83f70b8d12ae21886bb086212ac0c98cc1086212ac13f8d23042a2a2c8d38ff98f621dc490b904109fa24ca255c431009a0854255945b094630fc1be93cb1ff213fc9b84ff9898e15f261fc317063e283a57dc1a9219d12ae82a8e2b042a413469191a70f621edc3b887810d9212ac57d85698ad20dbc4998f1120012beeb4d856d0aae171c6948e3c895712ac1b780768957400494c893288631a8421884ab2022565c87584aa94f300c411644ab886212ac8c08318895701349b982b3037600c41184431895610c435084ab2626516c24f82151c561a8c3d787591f721944836850b15f512ae715804d042a41f425590fb1ff20acc8829121035229e44b38e3c94f30acc8e0805509561a84585823f187e133453c5105a0fa12ac02682150d42159c266837915163e127fcd0fb20fa08547fc8efca1f73fac83ed0eb20f9433e35187b10ee221746a39040a17f0c5ca27507d9d2a41360dd80312099410618b8b089ecf0c7c5224d5189fa04f2026c04d1aa2159c35d86a10bed35460ed804d0d4247cc0268d510862034c25f90cf016a454a6a8c04d0862013410a86a10ca2516c9898d310d0a1a8c28587af0f821d6457dc33f016a17eca2046518d4204f427c931288631a84acb4319a32a0c648ae404d88621aec2b386a10bde10c402680c7042a15ac3868b8303761a041fb8e71095a5a648d38e3d0f6e1d3c3648afb0ca202147de818d047e10b40ca4b83818e1a842b583d909fa27461fb8e70932b4f042b9443188624dcc159864d83762742218c431018e3bf2218c431009a031c35090111bba168e27c83d88863013406386a10d36085c1118431260e524c3de801b20823542218c69b03521a846ee8f6707b1013683e90bf009a10c44ca85a3018e510c83e90bf009a08543868b830536469c8af87b71c7a1b24326818c9707031c738912103522e0a2d1d07d0d76031c4ca86a128860854026907d217e469c3db86c90f62159c2f7870d0d3a07842d18e3d199618c431781951d4943ae35090c584021af285fc995018e1a841ec80c7132a0db4a218215217e178c6d69116a17f031c350899506da510c10a85670bde1c3434e81e108461a042028e191d3a38f2218c2b3086126563508995009a423c856c193198142568cd8e3ca11f1af4159865d20c93856112822322412a26037913b01a230fc17d4995809a031c10a8a890d3a178c0f0907d04fe348c8d387b10ee2265454591d91c2a0ac41558e3c9c2b08540f0869d0ee2031c70a81a9044e00cc1558a8b23b238f270ac57315170dbc1b693da932b0854063827f1a46469c3db86c900de44ec068963d05f6195419f8e1502f630fc5b293d7021a2a2c113829b132a193c2118a7527b52a2e69191a70f5e3ee43d887710352098c8cd856f069a2a2a83ec6a11512178c35e50338162034470a82fa9d0b02c49284a89809a159c35082010bdd0aae81f8cca809b031c10a804d28860aac2f181e10e1a3a148d387b10f6e1ebc3648fb90b46150e2a18e3c8b47186454445438d021a7466586150b461ac2155c6a10ace17bc35d80c7009a0276350874909f63772026d033211e078483e9095009a0aac2a1404d818e171c04e804d06120efc46650a1999618c4317804c813b01bc89d80d105f619545b285c6809b0c2403a8725009a027284ac0c71bc9150e0dd81e10a85423e35085670bde1aec83ec0c71fd640ce81985e320aa41ae9b9905d898e42da82bc07305324bc282ac1bb0d3540ce81985670d4217bc82a8217043a413282ac2b30376150a826c053016a0dcc01050419faa4332819c5670d4217bc0639444824b0d4c092502b968213dc58e4ff99c5612ac35187b10f6e1dc4364831722ea3fe442e921709ee06a41b4865116813fe658e8b1910ba467490b4ff5ad2e01d22e3c3170b8d3fae18b915c89570c5c2554fe3ab0e594c66095ff078231b27e2c01d2a053ec602892ea831b333ca5483c11f7a06347d84fbd803a21a27d8c1950e4a3e2611f91c08c170fbc00e815080970fac305861100964a2a7bcca190a2e40fa284c3c30a112bae575860a983b01545cf8f13224221a411f932718393dd6086810f10d12af6899867915793dbea0694c885e718641f18a9305e61f127a8d1a70f6e1b243c087b10ee21a042ac92171ea2186c1c6858c9ed701cc1e090e1078210341f24f61880e4d0a752c0bb2a0533060569502992b00341f64ac78c1a182caff8cc0957b0f0c672966b025604b47524a198786339450c903f080528661e1812909d5126e09580bb1abe43f20e0cc95294d02a62e683110152263424d80c7254e49c405481c089370c440548317157911562e383190a7502a650c80a90936031c22a8ac71b0f02d432c449b87ce361c95344558d42031c9ec91ff018e1a849ec80b3015228643a78f2700ca126c8d387b10622115483e4f3183ee215215cc97f09fe2c72054ca1901660ae435080a9018e2d5427f8cda815302cc50c86a127b2)) (q (ReplayFast.packedGroup 6 0x1ef404681a7133a171a0d3c08d00ee1ef47f5408d80ee02340aec4c120f9023603b808d0f7a385c0268215062e3dbc8d387af1f721ec439786810b5e2bc41a18ccd137e140c07b87e72d320474ac98a76811b01dc3de808d133a0572046c31700ee1ef4901407780ee031c0d3808d063e12b44b7408d834e01dc81180c7063e14ec3408215011a07640d4801f12ce450c7b384ff12a5069e80f807783f202340d3945b1b3208549b886850d461ec43b88077156e30fa03bc04d042a1a1418b831f0d461edc36487b10ee21a149b886a10ace5a641b784f1246a01dc861856507863394b2985090c2a284c20e86468ad30c5c4998a77151a40020d3c1f9011a013410a81a70ca2348c18b8e2b0d461ebc3ac87b70d921e043d887710ace15a41b791db09e213fc2b9921701ee2ccc37383c3137e0cfc1a1892315f115a67158933162253b490b950527fe2c4c1b4856920b603da328c1a703f202340f086bb042a013434e8d23234e1edc3648651062e1ec43aa877123b613fc07b8ccb0c2a19ac15c94df12b119ae0c98317009a1a7469182150ca20dbc8ed856d01ee155c33584571996028c30a86ef1df6537c7b446ef878648441494651862e400453b94df0367185430c8ccb01ed069e0fc808d034e08540268d231c561a8c3d78fb90f623fac18b81b30b5e3dba0d9c3170ee245d490b836f162206cc58a45af957a05020d9c31705e22bc20d3c6a1099a348c0f682150d3a07849b985e31e12583410a8d23234e1ec43b886a1099a01341748feb0282092c79181a7206a1c1c381831701ee2bc411a81b3233511ce35187b10ee25a6c7d380f683f307e4046905d1b0e42fa0fcc08d009a08540fc85af08e5184e34e8fe3180e594a239c6bb1a62516c34286a30f621dc4350931301620c5c18f84730c2615cc27783690ddd184e34286bb0d424c4c058861306d243f427790c28c271a8c3d887710d425a6c2b692350aae13bc3138ce5218516be04681f9042a14ac239c3170d7634c471586a30f5e1d642d783170d7634c4058836908e643f4222865109de2c8c3098b3c8ca32c845998613950240822d7c6a30f621cbc3b8969b242e15b407b8b3d0aae13bc599844d200a44c4031958115f114ae2f181fb25f50ed629095271dd107e6835808d83f2023481180c712910be62f1960c811b07e46f281f9042a348c54582f9011a06a44ca42f99516348c7158ff90d45057653a83172b1902360fc8a8b1a46159c1bc82151ba2013417c91a70f621edc3b8874b23b215b42ab831701ee07841da822d0bc60784113819302ba147c94693eb21a201b40468151029a040c095852b24d10ed60f0869d0056003401983b5151240fc2d7415d83c21a740c9822d044e147c83c82fb0a3e332c75f81510b3205745da42f99dfa408c4d041f983f2273c34d84c7003e02d423241f9a03e0be410a8d3103f238ac57d81f91c5634c402682150d3602c4351861306d243f46ac41f9809a08542b3869d0ca206a40e694330bc607e484a46518d361944472c0b10bc60784116839111c9184e3d88771242e15cc82084f9159606c459e42f9809a1a844d28e9505f22dac34e81e10062089c3098b4d054e041c8c682fa969b02c4807811b231a51ca309c0b108e6119433e9473217659f486842f9842a013474a80b11a621a743508567039a50cc0f08283169a091c94693eb0aca0cfc19982f903f6184caf18c7c934b1a840268567042a38ac2f78d311d2a433c0d489a516d7569498949a5816200c4341c22d0462077415f8fd32cf901360ed804c893f5ab4b0f447988f20dee0e789a4813b034ca7a86552c2a45fcb33404d809a0854350837b23e6127c04e868303c20fdc0dd8e711fc208b4256836f001a3e145b58b828d07027424f837b042a445c35d870d0d0639c4256836f1b591a0e341905906d2186c7a8921701f61dbc1ca877b0a490276350837b23e601346ee809d03c206ec116800f09ee39c40fd9441013a1a841bd91f3009a377410a81e10966127c34f90430e1a109c1ec843906da3adc7c0409d86f61a8488b8ddd0966409c3d8877111120f643db86c923e6085404e80551e221c3415990cb83764482788c42725324b3c327409d86f602722a1c4fb0e91127e350837b23e6013410a849f03c2510c2a18e7109a20dbc7c28eb783763f822a1c37b009a1a848f9849f03c207ec2a18fe1045a003c2314543842a0dec02694430d4247cc24f81e10d3a410c38681a9234e1a043db87af12ce1b247dc8542893f127c35d837b2886445c2ac82150e1a4d2c3d887b70ee21e043648f111ac1127e350837b23e6013410a849f1d6e1a740f086bd20871a848f982b32c1a08a48218e3c9d6f0dec02682150bf61a846ee9117093e477c3d8877109a61edc36491f3070e3e441be90cb0e1a08040cd96251d6d432e2ac8427253215b432781a906d20a6c1188d47801e11922fdcddd096f13dc738449f862e12da1bdc04d042a43ac1bd80d3093e13041fb9371095a0dbc7c285ad803a454a24fd0eb0d424c4c1bd84318f7a56521bdcd470d7643ac3508431009a516c34282152626127c28586a307761f043d78615067e1d642fd837b26e250ec328437b842a1a1435187af0eb21a7422395eb0b5a0dec06190ca9a8f43aca2d8685042a1a849b984a30d461ec43aa8d4720ba) (q (ReplayFast.packedGroup 6 0xdb45f68be904e7109c2859658844f089c6cb8c14844f10e42b38379018e0e1c16f80fd001a08945fa8bf10722150407d8dcb072a3b420bbc43906f209cc9e380eb295605dc7be4159829205641134541a40606c41c8ca9f15462aaa0acc04702b2130c60a415983c2073c063854102b20e442db8bf08723159c1bc82e90722043400682190022043c0848e071b9a3ce476b8257197d15060f081cf018e087410b854102b30af42eb8ce306de0db40ac8afe8a8310e42b38379070e15047688ed307322dba2a0cbf524062fc430d80fb03621564b088c3a872310e42b38379070e1ba2113c14913420e440a48227045e08b428f80170a82133434c83a305a20c0485d810302a10e8e83c82fb0206041c0a84227808e05242d883a3044e06a460a86a70986179432982bd0bae21743b88799151a338a329c65305a20c0485d8beb02064842329c5730ee21e643b7877b1f722fd45f891ab135a2f021d1c1490a3e150435484cc86d70e8c1b545d78ace0db45564541a9264c1c83c418f81a2063a0a4c047029202d426390b7237a1ae44e789ae8a7b109cb0941779f5226dc6554149816a052482681768293052435b85408293052432886bc829305dc0a480470872175c29e86530c6650f426488090a4211940dd8d6b0062006408b811b04de3f543b246538d7a1324404952b0cf2311488c84678062046a0bbc04702ee1adc0a489dd016a1134a2084668a5706c48b0876f20c60ef6164823526b505de05a8047029214ac1de80c712c22774a27895f0546132434c938f0362119422f85b106d219f42b98b610ee247440bb452b816a202426486bc877b175c2f181fb016a0ef429545d78d7a168e26493c688cf05242a080b509924f1c8c0938f0b621adc34c80c7101254ac23284450cfa0da400f84670ca515060238149287914f625f8d3f19ad14ae0f08a78896f14f4770447396862cb41788afc860b1134681414982920c1432890c4860b05240dd81491d0a02c48088305099254b49e386b70d32202481283870cf210e429088a703ea0f34027863304de09b420d9090860b43140a4417d806643420a4c17d008e052425b8305286613bc23943058b624e3c182852b17b512de32c814888e716c49c785c90b6e325c2958c90829305f42d8938f008e15040a443bd803e118a0a4c17d0b624e3c023946f02fa02c4808804721fa113423983bd02922402239c0b11012132418285b711ca32921dec0b110121324808844d00fe031c02383bd08e60b2427c8bc2829313b468183c500de05221dec0b110121324808844d00fe04741de44a7894e08b21dec4f9096e1e545e1417d81620ef480885a30a42175c0a0817d0cd619e41b994790d7a01440a883ef0322195c56345d7877a168c2eb86588dcf19f433c867503c23f0c80e90572b69175e00b85d68cd702c4a204659816200c41b988aa8ca3132485b45a3816219641de454381621962253c10905f50ef60589011018e011c25383bd0a8651bc26494792a5a4f1c35b869906d2111433e85212996263c2ac868920760b5c16c8b6102b637f22a1c0b11012132456884f91549129e2538541a8de02c45ac44a7803e51e21dec0b1008e0ef424a8809094e1adca3744a7a02202c4404846506d2117c33e8675088a031c023946f278e119e29094cb131e06c47d3855916c21a243b7879102b60b646fe43bd808e119c35b946f0d6e031c058901121fa11341b4807f094e11340ec8fa70f8a1dbc83184b717ba31c437f83430d1604741de86b2896f13e460082f11785119e0589011018e119c29084b7099251e4a9693c70cf20e1c21c94e3054e00c400c81912b4e091c41b957f150206c45d344b7818e51bc233c0b11012113426484670f320764253cb4308e713e4587446788ce32ac7d48fb688cf13e4a488c2486bb06c4a89432191760c0e27b88c0852707849f4408d90da03da03bc3c3052501361e090e0808f076c03b808d009a011c0fcc6a10e9213fc4e8404780ee510c18b8077064222f434282150d461edc3c086a1009a1d2427f8e7109ea22fc28083d9011a47cc0fc88b705a2011c71e93ff222e1a74805404785a21134b4b8215137e0f0c88d804714660d6c1ac8e4706061504708846683b31dc41ae943f1f4d01360468077009a085418b8321114a0764738847306420c5c35084fd09e20f6445f874f22c6435471e879f076e08d498444739ce20c5c19086a1094e13f427883d9117e0c8418b804d042a07e445b84d9244a0cfc4df41f9868626fc2398e3c83b302341fb807728860c5c1908077117a1a1404682150d461ebc7dc81d903f20c5c19088bf117a1a848f98215273242cc3e088b7067e1aec9468d5b0e1907e603b804d042a1a840fc8e3d02821e7c239d24d04931aec38641f98d4240144df83430f3d076618b832100ee023435083d912b611341248317064222f434282150d461edc36487b10ee2013445286a123e622241b6911708e6078406b93eb1a32412c386408d80ee377404686a10a85023603b8ddd062e0c8404681a789de22fa046c0771bba12dc03b8ddd0d42168c02683170642085469983170642229435085af234e1e7c3d883430e5e1f044df85031c7a495c08e959280ef0d9404681a700ee26743de9371062e0c7c2788a08834f0234350931300ee1ef4aca808d80ee) (ReplayFast.packedGroup 6 0x129c1d1836f0986159c3298369018e122c2be83ff0c661b8462184ab083a0e341d083e51fce3e4a370c4c3106e1e52245c6e1162a310c55581b10d12186c255838d09151b863708837884e12ae30d86892cb20e2c20043a3810a0dbc16f84a709860994042836902b205240638b1d09560e8c55944ab98a6311c0d895050ede54647dc8785089e15c48c18c56894f099404281590292129c255836f0f5717243d58c4318521f068d587b18f021dcc3e4879b1a251eae1b487950ab213bc27d85c9084e09cc4d88c2700aa27248e683b7185e0ffc99847958b9226e461c842700aa27248e683b718a20ffc2ad9330895702141b78159094e0b7c132808506d205241d1cc530b6e486c1d189c9199e1dbc203885d088206a45f144a7810a0dbc0a48159010a099425580c70b92129c58a8c43155630a41be81b10d1e186c24544a78956031c2e486e104e62c442538aa68f2319ac5f9477ba39a3dac5d78ffe8dc317245578b19187206c42138fb70f321dc438b856f23363eac2ab903718a112ae1b780c71862314c58e8ab3036254143b78fb9188e546490d85af214d0b7e13280850292011c0db82df06de011c6248c55084e596428191d700bd129e21381b11bde3eda16fc1b70ace08ec2f7836906de52ac2668c49186631541be842716fe3e447e58f9e84cb056434e81e10d7a51fc9e385e50956099416f88852bc2016c00880d120f237c216ccc31163a311c5598bcd18ae0bc416482350f8a1cbc9ad41b786de316a042c1490d7a05642b38085094e1b840db84c30ca615f416c84f70e0e26e4650876580aa1d2e202841d238d0b662618d970ace194c063921b09ee015410b8e1519462d044e28a870dca15640d48d78836f05240ac86bd010a129c37080c705b213dc2e4870709e245d44dc8c6b18fe01542238499036e1dbc3bb90630eae115c051814f227e047437f8bd8836f15cc2b691d90352155c650912119ca0f0c0db94a885b3031c0a486bd010a056425384f718de328c5a0933d088e1a3c2ac85b7242e0b6481d46e1818e159c37084c30ca61d9427b84f10e961dbc3b88fb90f32344c5658c7f29be113c2b8843c8ecb13dc2788acf19462d046418fa723ae113c344876f0a0615c47dc843d0d5d1b8606386e10b9213dc3a5876f0ef21dc438f87990ec91d9e16d8d728ecb3ee46898fb909e213dc8ba89b918d62b2c63f81b10b5e537c223868b1f562f6421e823306860d34aef474b9ac215cc8ba81b115951b8606384f7159e31bc6518b41267a16dc2ebc4470d1e485c0d8884305b31ddc16c875708ad129e0f085e5095617949e3947f03c21a64063826505be06a425384f70dc217240d485730ee21e64253874b083a175c00b91c68baf2b342eb80f68e973edc2028acc8dc313dc5438c6f194e2d04292c2c90d161c8a253c56511090b7e1148ebd094d021635e81590292021416f85250b921b8462187079ac21bbe3b787711f721e6468946e185be193426184270b9203ec2028c3918a2113c2b846a7a9d219668308d608c9b172421380fb080a30b44dc8c3918a21a2c285805507863ff41f586151c1642c46b4457d81a6130c6cb85710caa086c326457181a61eac9e796671fce2baa292cc530b6e15642b6876f07473ee46238c53243654643448525042e0e8c8eb452598a61a243bd8fb91a2a30c429282f120da18541ff8f3717990b7e06382df0b9215c458a8c43155606c415189e08ae317242b88b1914ee35842138c208ae3172421380fb1e8e2aba16fcc53163a311c55985b71f4e1dbc7dc82df0d12486ca8c91d70b5e0e8e281911117990b7e16f8c30810b1af434c81590292031c0f0947f278e179424a85710afa2c54614868b0b92175c55586590ede1dc48318799010a0b4494693eb2176426419f8103186a0bcc434806513b102162e4947f18521a2c0638b1507462f243b382c926b60bcc11989d9037602122ebc5d71f4d15f60a481590d7a15c42be81e10bca4f1c27d86a727d604240dd822c8d4f17940f0947f074626c43b389b30d16172437082f31f760f0c4dd43a38bca4f1c0f080551eea2a241d18df08cb315cc0d48a788afb15c42f2947f03c20994063857d15e22c4491482f10b92109c4cf87c88afb15f432c86a7154d09962f293c703c20b4494693eb069204246f8822d04ca23e497546598afa1dbc7dc86590d4f17242eb465985e22a622ebc7710f321de438f81b10546537c12f8615007e19842d4457d8bae15f434945d78b923e9c8ec856d1562155c03b457d8b923e9a2b8d47f018e30c458e8c4705be17949e3947f03c2486ca8c80551eea1b845448df100fe0e8a16fcc4709f626f4a8c8ab30362311c2d78bcd05920bc43e287710e5e15c48b0935b0aae40dc62b4227994a1334a55822718e10af62d48fef0a91089e1be857c82b3052421c822702b20af432c85d717da109c16f96590a06475c5f5466ba9b637d232cc1e128fe17941b7836d17da17245f484270a161a2c7d18ffd0c2a427a10bc4c3260e365c10d821d042e09bcb2e81472c3d0566113814902b215045fa8bf10caf186c2e48d610ede1dc47dc87991a0d15062f28cc0844f05240bbc04718290566023814902b2159c0bb8227018e073c2a046538b62365c11d454197ea2fc42a08854844f159c0bb809d044e0af416fc5d706de)))) (q (q (ReplayFast.packedGroup 6 0x1d2427c83d909a6552a0dbc93b062a2d4204ec941013a16cc18a893a83670f6497d874882934dac07b413b91660c5454240eba6ba2422042c085062a029e5a1808789ee2c7a042c92d09ee242202fc67d2ad9010e02f86bb0086017c0a480470526011c35c808509fa13fc04390ad0ace08ec4f489ef0f82271a043c567047603aa042c5670476315462d87c11865010e02f86bb00860b44042928d06920cfc34e81e103ea017c2b586b90292011c04384ff0276428485689ef13da029c4e3868b05e504ee18d89df02561c4489396171fca26aa043cc5b0b9230cc345808721420bcc62c408797ee0c6c4ef842302562a4c8938c58810b017c35d8047018e052402f86b90d3a15ac0f08043251a0cfc04293eb069207d416884ff036604ec04390ad014d021e0d9830909fe06dc1b78265010d04ee35c80c716ae04ec5424265888a111c59f9509138d06de8568156810f0cfc06181b309fe14b404390ad12d606c44e384ff067e06dc24c868b27a232242818e4313d906de4f7849924ee4f42043c0c301ba1254083810302a6484439d879912d627bc4e387eb0fd25714a6f8fb727a2021c30f861d0a1e1b0a0d9c31b13be064c9cf408598b62c7c55a8c330d1617240d881771912021204ecb570b662d42021c05f0d76010c04e804700be1ae42b3823b0292031c1b781b3133a13c428d8c91036e2f520d9c4fd06de099427881b301d5099663d8bd318ee06de32c893e83670dbc223868b093206cc1138153036e1df48d58be0844f1f045a841b78592054c8f8903b0f8a155c2ac8c91196a0d0c40c86b083672d5c5f381b3196d03ae60f899b0f82309204ec05f0d72159c11d8149008e315462d8bcf0d12186c3e0893f18661f1c26087730b1e0272021c05f0d76017c0218149008e03ac0db86b90b9213f427f8c25215a27ba0dbc0470292017c02180eb0d7207842b5869d018e06dc5ab8afd165a0d0c34584fd161e13fc1798981044e03da0dbc0470292017c02180eb06de1ae40f0856b0d3a06dc27f826518f6266c63c8765138d099627e836f088e12640a987990f8a1a2c132829d17ce2f9430c898907c50a7616491f1207627b42ab834300aa1ac4330907084cb308c5e182c923e106de023814900be010c07581e100be15ac34e86b90292011c27f81b71336271c113d0a100aa2a220dbc4fd00be15ac34e81e1199618541b786b9008e111c24c81530f8a1a2c358833f05f603441a190a11785054e3b887550ae60b6c22b40eb8d7207842b5869d0ace316c5e7955702a60da407586b90ad630cc34585c92aae078434e82f318b2428403780d127d23f0c17d826516ca055a0a9cc330d1617240a98c59050a0f8a0a9cc330d16031c58f82c90b92212412785f91996185420086b1084610a420f87c50f922fdc3b8872f0d9242842b6935b0c92054c2ae829d07f9010e02f86bb008506ce2ac82c92075010e02f86b9018e011c0218b57150a2bf41a185c902762d4430d868902ed04ee06386b90b921a742b581e1165a1a2c0d981768087011c02f86b90ace052406e80c7027608ec11381b700860a4e4ce86b902ba055a021c52d00862f843e08bd2808755040218abb18ee0d0c30d81768087111c164836f093240ec27e855900862b520dbc567047606dc65b945517ce156434482c909c6114c81d422798aa316c55a8bcf068627ea09dc04700be1ae40a4869d0ad6078411382df02762f4c55d85c9054606c4a8f941f1d3a31e209dc0470292017c2b582df0d721a740f082270a5a037409d829306de172424c84fd09fe010c4b5413b82762a741b782a30362497c27e84f10c2a18645e18bd510da2f92149c2c9008e052402f86b90ad6111c345852d01ba031c2b3836f0b9212648f884fd09e2010c84d8ad705262a92021c68b088e06c47d3876f0eee1de47dc87570e7e1c7c22b834305461acc1b0825f0a1e010a16fc6b90d3a07841138567018e31eca2a8be70d160b2427e84ff0a361c8c61289ef19720a4e1e185090dce1bb480184331fe9089e62d8c33156a2f3caab868b0b9206c4a8f8c591d3a05de60894de810b3a7462c405f810a011c0a48293010a1adc0bb82df044e05240638047182a018402f84f723ae16bc5a18bdb194a2b445ee850306de1a247d383430d950b7e06981e10bc618b2113c047029202140bb80d3044e0a4e35b820100c1089e35b80c7163e1a7c55a81b1044e31542db868910ba1dbc60a806100be3ee48ea85af0a06555c35942278d6e07842f182f927d60a4caf08e3318b22f3caab8437058a18548d6417782ee0dbc0a4808502ee159c35b804701d60e8c02386b71866011c06386b7163e2ad40d88c4900c2017c2d78bcf05920bc43e287710e5e54149ad8c5505f210da0bbc0470292021435b817709160acc16f8c1500c213dc8478bdb044d122e35b83a398660acc16f8c550b6e0df41d143e585a243e21d1d4ab099a30540308055211e19847c842df8bc600c46f84177829202140bb86b72956031c02382df05f213dc5a18bdb194a31c42eb8ad085f31a740f082f885bf018427b8247168631c45688ca917ba06c429241778292021435b80c7008e2ad458f81b1008e05dc6248c3300c2017c2d78bcf05e21f143b891612a0a31643098c5484cb0b4402a91cd02b302b47f94085810a05640a4826505be) (q (ReplayFast.packedGroup 6 0x13c1024273828609aa0a9c0bb1abe118a04eccab09de325a042c7990f8a344a021c085013a054c15e86b90d6e010c0638273094e10f41d1844f05e617241d1842905f238d418d84272a850c6e2ac965922ee4cc2179c45309ee0d9a139c2bd0d721adc18d80431826031c25585b3008607ec0638321202a0e043dc836f11fe21ec139868909de0b44179950b11f90c6e35c86b70086031c2b384bd0896401c3298369108e1dbc7dc878506360e0642386ef036624dc21384048637244c49e918312710af635c86b70086031c0f093c70bca12f41c0831b0746099421b90e909060af218dc31b18250e060f0928d27d60d2424185a922a2591499c90df119a2faa18dc1fb018e0c8413984f109ee0dbc48c83fd11ce0a1422784370c3211fc8f442738b9207ec2ad901511fe238c43d861909f2109c164834311da33c413b8233070107ee48284f7125106563b98df482a7021435c809d010a054c0ca831b0bca07ec1398315018e532c97d944e84e71adc0218f2d12261724139890d123224a41fe868b09e60bcc478427389de109c48f84571215054e04281530329017e0f084372aea303434c805e84cb0c548ae41958d6e010c26793c7091609ca0a9c085032a0274021826509c61adc06392bf02a6107c0d944e38bca10da0a9c0c700861adc0a982650d5210dc2e48633062a061c07b86191d7611ec78f934304c23e92132d5751a6a0c120a9c44d08a613e427d826525f6054a21bc1e1082f4fac9f482fb0caa305c47543fd867e0d0c94688e6870306a40d88f131151065604286b70086031c2b38195099e4f1c329843704e5065604286b7013a0e0435b8043018e172420b819509c618ac28484fb07f914262e487c110f9138e49b81b3122211ee285842708af1a2c1e544178d6e1a640f085e52ada33fc47584171fca56f429491068703113402180c711922454495893d09f213ec2ad88f7110e01fc47482c905e21f1c9b481a90362044c4584265862a2c320a9c31512fd027604286b7013a1ae402180c704ca054c253838108ae10a61b785c90e0e10a21c0c2f906ce156430d9611062a2c5457f84272cb2275c1d1415384ca021404e86b90d32031c0f093c70bca159425e94b70b4e0e0423d84830c620b4417d815307450d9e18a8b1c84cb021435b809d0d72010c0638265094e12ac1b38c1306de195a1b3c8ff120e109c07d965909de1ee4281836711f912ae0d984f71205129e25e868684cb1ae434c86b70086031c0f093c70bca159425e94b70b4e11ec241863105a20bec7f7955526f24334705944d239e0afc06081bb1fc208b400683ef08421ee47518e051b9258ac769409d810a1ae413280850d6e0274245c4510086031c2b384cf0ca610dc21484f7083d115e27b8453862a2d0221bc429086e0dbc383443788a2304a214c4f70365099604286b904c90e8e18a8f6e84cb021404e86b704e6099418dc0c700861adc1d1831a87fb1f0448643a387460ff420fc5b7062a2c8c3e08b4087fb13bc18a8a810a8a2cda1d1c9131e5a10acb2c837d084e243218dc1b309de247418a8b3284e7010c0638567099e194c13942f992060c5458c427385f209cc18a8b1d0f822c42139c8ff11f609cc48342f9a2ea0c5448142658086021404e86b7018e089c0cac1950b6e099427c88890dde0b7e9408b4084cb16dc1328315161a1f0458042658b6e23dc3e088ee832b06cc27c8194844f113488d86691fb228ca0d9c73d16790656584831511e902762f2856526bd021602380c7008602140d980eb013a1aec02180c7008e25040ca81490c32011c063804302922504113855b21aa0edc2fe87890eda4af20cac047018e010c0ca822789e251c20cac74f1dd5027604286bb0139054eaaa90c70caa2d9204ec047018e010c0ca809d128206cc0db80eb053a111c35f836f2356089c0a9877c832b011c0638043128206cc0f081950292011c063804301d60a7495e876f09e23ee4a38868b04ca0f8a0cac31b0329099619f947304c906562b28047018e010c0d980eb010a13f427883d909fe51c41e18ce50e921bb4390862f032a3ef44e441b383660fdc04241b3810a1aec0d98043018e0c6c023829d05be011c063804312820be40db431b8086078494693eb0696035a142c6190d62172414241b3808e031c021829d010a06cc0db831b0d760b7e02380c7008605240db829d128218cc16f8047018e010c04e8941036e188414e80850ace11341d183d92d2e17bc1c48cc4874718842ac96108637010c063804705f21aec4a042f98086031c02382f905bf51c428682de85f3010c063861b0ab20be4b0883d885f3113488d850305bf0df421541b38d76011c0638043036605242ad869d03c20a7434589410c3258441ec82df28e2143427a84490d5e1d243e2954b0f4e1254162909885bf010c06380470292250430c855b03c20a74345879f089a5a5c132833f2c8a554c5b283e325c601bc14587c5046a1e1c09d85fd23820edc1798c3d1ee5099617d95752dc213a20d9c69d03c2031c2b291dd0cfa0994a3884f509e606ca132c1e10d3a15948ee867d04ca01bc28b8b6521fe13a2132c56503c21a7406b82fb20ae0d4a042c047008609940638084853b2cb418a891684cb031c02180470f3a13e41ec826509f6406c3a442658086031c023879d09f6) (ReplayFast.packedGroup 6 0x1ae4005441f821a28fc2788a52821b13bc27b8a3c8017076c35b810d0016010c20f850908f610a429785550626480a2aac0550916172c21482ff062603dc8e3836f083a1012297c313216914260219195148e28fc51884f114a6015451f82ff0b920dbc3a58a5e883f107c00580430a120b3420f800b00860e8c287c313289d142616683a30295107e08680430905043635b810c85f3143c284410d89ee002c34c804305f214bc35585b10aba04341fe841f08f6109c2aa83fd05fe14f42ad861901931014064933085ff015460e801f2399044e1898b18821b1a6435585b109ee13bc0058043232a28c451e810d05fe034c227848f0b2a1664672942103ae044a086ca31148e465452e810d0dde06a46b08f1322420da41439327199d1576021800b05f215741d18313059a513a2aec4fb09de15741d1c0b107451576166894c8aab0c4c647452f80860be426484c305fe13dc1fe8427096e172c34c850b0d160f2c7fe86150a5e14f4b3d90e30d523f94905453d862603da297c04300160be426484c305fe13dc1fe836517e21eac326447b86263dba20fc4f709f60c4c4b842ff89ee13bc5238a31147628f42e484270a161a2c3e083cb1ffa297420f8a4485f313dc27d84f9008611ec22b82ff0a7a552c17c450f862614ba17fc50f2a960bfa2a2c50f0a7b0c4c29e447b89ee010c23d852585fe0be618982f888f7010c3a284ef09f212f429285d1062606ac297847b0a7b0c7445c447b844e11ec07b452f863a22fa292c04309f6115c27784f90a12113497d850f91220c545014509912e0c5450442ff85fe281222bc45710e60c544a24429885228fa271c313165512de1898b1089170c4c5a0442986262c521fec31316390e8e26486b708ca007c00c801304de09b470f811a86cb172c344861b1df21e6c32482031e610bfe18a889285f30c7445d4251863a231210fca07062a22520fdc6890d16293a0d5c31d1179043e44e8315141d0436523810d14b9002e0fd836503f606ac10f86b70086159c0e6869905d2002c06984c30d5617c4128810f06263dbc9018b41162a0234227941f2cce185430c859519ca03da087c2bb0ace073427784f706262c4c58e810f14ed094615d8a3113ea291c1288a3f054613c4a0f8a530c2a18644368a5e84a313bc27b8a3d021f0a8c51b84271d8e3f6c86c408d854a0a7c541400b8576159c0e6800b011a043c1899229162a0a7c3d48ec8821f0c4ca7892c32451023612882f880170aec2b381cd021e0be400585d106263dbc901922922ba2d0458a85af053e2bd4a0f951f0c2a023217cc567039a282c51f89f9149a298417f9195146217241b782a3088e1a2c2d7857324be28b43b786150c32577c79f8a5e821f043c12885d109ee0c4c7b79203163a2c4417c84270d16142c18dc0f7083e3ff2128c2bb0ace07344fa84f7148e28ec15184270a163b1c2c88eca821f0aec2b381cd001613dc5238a4304a20436377885c8017159c2f88ec123161744766820f1a1a0034084810d021e369c0058e211bfe1b5c73d421f83f61ef40fd856700861adc16682bb03560734290821f05fe0c4c5408b4114fa0a8c76542ff8a420aec4fc8a4d14a62984151850d1d95087e0fd85670992010c35b82cd0a420aec0d581cd09de0bfc2978ecb043e348452b42ff8a420aec7648ee302b60a8c36e421f87461eec4e684b68357010c10f8567035613dc17f81ad08510bfe4fa81af2451087e0fd8043043e0b3626480b51011087e2b381ab09de430c90981ad14f507ee35b81fa81d313ec07441fb85fe0b3418d81fb063a24ac47f88af0ba20a941b7941f0ae61de438f8fab0466185410f8619124e59ec49441fb863a304c2e582a5084e543c32787b906de1e6445487710e2e59dc2b78fab03f6155c11984ef00c623f218dc2cd07fa0bfc021831b14c228fc4fc85c906de0a8c278925f232a28d45298619219216bc52f801f0ef50c6e2458a47030e17244fa94910f321e8c27b87170e7e534c70d95c4859b010c17f83fd06365864166831d110213d448c9433017e3e6a166c043063658641668699063a174443a829f09c61cec3cc94910e260d841a1953f11d1138e3b8856f09de13ec2ab90c110fd0c6eb0c819b05760c6c5308899129e27e45ff943302950c6eb0c831a895713ec4aa431b89f6052c4aa943306350ff635b83fc86f70cfc1bd43fd80860ff4190c4ab063a0c4c19044ab8906122c18a84f71409122e27b889287fb0bfc25380430e8a0aec2418567039a0ff4152831d062658dc76584270cd23f6476343fd80861d1424184f909de0ff418a8a0314120be411380f687fb0ff44488227112d120e241831d06262302241c899062a282a22bc31d062621da18dc19b05765a8473b84fb18c909462b3825085ff1adc0d484572192010c2b3831b03561d1418a8187063a27c42e484271f6e13bc3d190c30e7e571419f922511590026004902f2ad9002617f82fd0012035a22bc0430352159c22b90c90355115e02181a92192115a23fc5550871115e2b384fb12a1114e344868b185910a60d88a04883f185443640778aca01da1fec8a111320be444f43a39d96083c68543679b1e342a1aec35d06cd0e0673a81fd19d10d9e5ba8d0119f90d7610181f10412343a18dc35d111606bc45242f98b9214f2179c1bb057b))) (q (ReplayFast.packedGroup 6 0xe16069844f23aa123c28e838488a7460495f8b210626292a20bc22d084e06cc31e82bb00121a6425b810d0a4a0a8c08984c301a63d1486c8fdb146d044e27b84fb045a06cc13285a90226114c20b45a989ee13ec52e8689082d1496914831313e9043623d810c896f13bc21381b30c7a0aec004869909921aac2ee92bf230212dc1518f4508723bb43dd8371118d12de4fb831314f510f62d6857e87ff12a424e84b7147508b60d98009001613bc27b822d059a0b665208b16845b54d4a2941b380121adc1168b2f0bd606cc9c782d9070e0ffc6378ca3159e0df490d917b0c6610f4653824704962a1c22bc2351e410ffe1ff89b915960a8c8bd8633087a091c650824b17b208d41a1886b1d7a3c521ffc5bd0d12186c1ff84ff08ae2ae44e0817722f60d0c1238bd088af186c2de837d1f3245ec31943ff8b7a30a4555837d05463e641b58f4085b3002411685eb271e06cc59786b707fe13dc90d917b048e0b621ffc42709ee13ec229841713722abc8bd82a307fe091c5e58442882f109c2de861b0c46191c7fe833f0f2e142c98b8fb9136224fc9128bc4845b1adc004800b045a51fc26186532302105c64e8ac919321a2430d8177178e14945fd4417801208b4261947f23021adc329800b2a2e13dc8eb8c4d1896140c2139656845b002c35b800908ae105c64e8ac918d21a2c5e38bfb045a326430d85bd02ee149619f8343244a2f5a20bc6b70016545c27b8c2b189a1a2c285822d084e0bde62582bf8c361b8a116c6b70bca4f1c0f08417021237c411682f7003e0afc036809b1809115e35b80090d32002c2d1938f0b62115c64e8c99159231a45fc82a30c3619240bb879b067e0d0c3b98bd70246073c94144578012168c00582cd09de13242908c5f190e3b0c24e837d070e3e3a004c00b08ae1c2400494870641002622b8483001203a627b85248013002c22b870900120ddc91c40098d6e115c074800b0e12165434c80090cfa3b122ccc5751b09115e35b80e908ae17ac2cc45a7887218cc21e8bf117ea16f456045998386160400e80130d0516561bb8d8488af002c22b93c70b2a12f42aa45958bca002c02f82de88af002c2aa84a70016115c2aa4573964a0c54487455585fe142627b8c6288af002c35b8b2900160bfc35b80e9044e091c04383b5876a0c544f543b5862a243c49787911261089e00582ff09f20b7c113836791e60c5458342df85fe13bc9f8945281d3056407482658bba487400f9238836717740e1921c81d3056407484830bd6365c0d984bd04c906ce074848302b217ac6cb81b3099d09961329015110106ce16f81b30c36120c2f5819b06ce158c1c386330b7a3aec7cc837d121a06044e040e981d20e0627d845681d305642f5838101d2365a1c0c1590bd6365c26781590bd6070c8a640e9897a099407443678bd645aa0acc00b02b20bfe59d83151249056627d8979062a4682043cb49168a2bdc21383430b7a188a02ec38103e20824675404786ce363c5d8400b83b6002a021c633090a3d4a005c00b008e0564021805d0a12021c17f819304fe1aec58f836f142a17445ab84dd1aa201541da87990ee215cc8ec81a9183a03da1dac64f083a182a17fc00b008e142402e815913021404587905d09fe2c7a043c0470016010c0ac8a15150a06b42b381cd00ba0a7c35d82bb010d05661da805d0d76017428485550086002c023815904fe4a746a880470086002c284855500ba056413f929d26ee01542789411133a0bfca3a92350d16111c2ad8775238e19c420e82d72c250ed6021856700160ed45334555808e010c00593930aaa163e27f929c8aab0174284800b00864174239c50102790ed635d805c82b3548c2b381cd05762b64043ca670aa901760058043008e017404385d11429021e189804300164c4c02385a709de13e4a08855d0c5604f202ec00b02b2017402193130a12011c1da8473010e02c42cc4473808e002c0ac8043076a0174989850909f22c3c2398086876b002c0238159255d06be3e6906c82b3010c00593130a12011c2d38159246a0ed416881af0f0a1654a3a858f02560cf44ed90a2835f1dbc8cd91d9035e0da4277855d14b202c487e45958016010c0238fb920da0cfc912858e876b010c00580470b2a51d480883b48b2b011c0058043246a4c4c18985d70f8a13bc3b8855d14b24764058921882b3169c005804300ba4c4c023815905a2449c095858f89de50420acc5a7001601742ca8509008e163c8088c1502ea05622c7c5a70086002c98985950a12011ca3a868b062628bc2eb82c906861f14397832b26b60474119958714da15643d384470892292452c80b12a420c12239c0550162053c2c792fa80bb010c0058509008e017450a8a8526264abc23984f909de2c3c2d78b3888e7021c80880b108e61f142778771167248648d9405d8086002c98985a7008e16a4123805d2b3116a6021800b0a124c4c2d380472a4616a491a84f70bc651d4808929c8bc7466c3b78fb90626175e1788a2e8b53010c005804700ba0ed6189855c80bb1654021800b0a124c4c2d380472a46159c0e6901109f204f430985f3076a0f0c02e45a7808e010c005931309f64e4a2ccc4f909de2c3c89f8b388b2b002c35e458f9f8256ba2b7ca6309f6255a2aeca6309ee29222aac5f71d99142602191f30017) (q (ReplayFast.packedGroup 6 0x2348d387af1f721edc3648d1281e70274021800b0e0a1a8415b80430e1a1a8410a800b0e0a510c8d387af1f721edc36491f30366344c88b409d80861a846fb804300120924046804300161c1400486a10e921a048f9821503f213d427f82651ce20dc422691472d2e38f41c192ed02960cfc88b85df0a910236021800b0e0a1a848f98495021a2ff2021c17d013a002402186b923e613040698193093d010e0be809d001206ac35c8043139e04f427e929c8087027400481ab0d7204ec0be82b70326010c2b0808d22464872046c09d001206ac35c813b02fa0adc0c9804304a210b42198753043e4a74950841d09e2566c04692350d160aec2d88a9306ea35dc0088fc701e502362b08f790119094609d92cd02f9087e05883712cc9010e3a992a10d162b6415d85f5070e010c20e95730c661214748835b0885010e2fa8ad9057655cc319848500863d0c1cb8f48835702741288008831f087c18981aa82fb04ec04e800904a21ae49e684bb02fa13041bf8473276a0dd46bb417d897604ec9d8809d00121ae49e68473013a002409d82510d72551c3a98ad9057612ec2b093cd0a1e35dc2bc81a9002216c428d841d085a10cc32787990e2e13fc12f8259253a00fc11984c70ed20fb40c7817c8a371684581450f86e2163a25dc09d001204ec12886b9279a1aec23993cd0bea18ec2c742518d7247ca087c10f062609420bece99079d04ee004809d00161ae43a3409d813a024c2878009013a05f409d84379a76130401891352cb904ee004809d0d7205f409d83d907d3353c27e80ea827725040db861b0d1204ec14980eb09fe1d24278947122c61d3cac7879f0292047411a942c852712ec067417d8a1e027404984370526002404e86b902fa0fa40c98c7b18b632dc1be851b0a3a13f4612451d870e12dc31984851d5a0d7c1ad8f431ec6147ca6e907887d3316c27f89ee82fb1ae41f48ad518ee315434582a309fe13f427889e9183e324425b83870c661214259817708860ec41cb8d491e8605f47b144b3867e0d0c9128be087d31ae41f48abb1866550430d85bd09fe13c40bb89c718ce0cfc1a1922517a50fa635c83e9096614744ef44b387d21ae4259851d83260e1c345837d0b7a0a8c30d817706b63ab41b58e86896716f40ab8479090a537c33589ec87d31ae455a849906fa14741f484fd15490fa635c84b303260e1c25b83e88a3b426c83486f50eba4caa1f4c61b06fa18cc56b8ead1bea0d6c1f444b78ac60f0c0318aeb14b64a4412244b3956a13fc4b5443780121ae4149829d027625040db861b09a21afc1be83871f260dac1518f3c8527002435d809d0366002435c809d0526131c08689cf257e26ba149c0090d720a744a0813b036e1a2c30d85bd29be05dc3cd833f06861dcc3cf812305a2073c5bc409d8012002c04e86b91696002c35c93850f7a0a4a04ec0090966147425b800b189e1aec0058c7515a632cc292800b05461264223868b09fa13c460d8c8d0a5e027422181770d6216c41cb87c7086e1d6c84b409d80160272297c6150c3221b46584525801632cc657823b0d1e002c30d84f102ee323419f922517bd147600484b300161ae45a59385006216e2287c6bb001112ce00584b3096e138e4f284ff189d12de35c80088967002400586b916964e1426389e5216e140460d435189a2029435f80c106a111e62b18d1e88af47e43584351890a18cc70942a986fa115a0a5c6a30f6e1b241a8409d867e4a345ef4009855202740049312813b002c154809d2832052c85484791bba1ef400482b71fd511e6004814b013a0aa4854800b283217a410a8d3127620e1cb418479099a3e441be8b1a88f3027400582a92832052cadd90a888630c5c96b42a9896e0aa404e8009086247ca229c31f2aa10e162b18004855302742598215070a12dc22993b10d021a8c3db87af0f023ee43ac945b187e41b41be850b067e11e415444d5863e5aa225bc385013a002422982b71fd60e14add8453813a002c22984f727d9114e04e800b08a613e43a64453801602742298d870e09114e04e800b2589027604e8009029632ac98980090016327cadd845288f71a2c23d448b99f20faa23dd4152c124ffa229ca011829027600580090296027427b84fb08f6122c2298b4b056e4aba245c009001608b415b80610f7a1d22229c00909160adca1e845300c1122e27c84f709f600240058c4f13ca306c2a1938488f732cc639899318b5027604e945f056e519a1fece7909aa0ff2229c3711c61105e1c48f8e87fb03ac0cd874901824ac21c2c0090d79099618b9416845b2d2c4f28c4f062a404449a41fb8b7a1e420d9c5df2309024e0e180928297002431e86bc821b070c40d408d8ac63392004c1b3021a002435b848b14c1002608681b300121adc52384f707f9002608681b30012002c26486b7057607ec13292bf2302056c290814b09c60c4c24e808d1e9507ee9818b48821b06cc0048699001604340898265045a149420b81fb09860e120fdc417085207ec29785d506262c8c8ba868f0c3605dc19f9225293d07ee52e919503f616f430d8177067e0d0c9128a2c882f11ec20f422d801606cc089800909924afc0a5850f062651e41b894ca82972754a41814a8227300c59d410d8366002434c822d09de105c24a849d0d561774229810d0226) (ReplayFast.packedGroup 6 0x1fc06984c328fe00cc10b90550316064404985712cce4f3c7f3841500ea1c9493190a503ba050ca4985c104d5024e14a8124806751fc26190551faa4464a5d916702de0674873803304de006c372407f801601fc1b3408582d20fd203fc00b09f20bfa02fc6bd0012010c253805f098651fc2be807f00aa085c0dd89c480ff41547ea9119268652ec0b7916721ce4b2202fc00b0aa9010e02186bb0012010c1598d4100be010c35b8009001601fc27d90c52115017e02186bb0012010c1598d4100861adc004800b193e13ec86289e48087024c004804300be029404281bd01c62afc85681aa8127010c00480a500be00b40428e2b042a06f40718abf1a461a8c3d78fb90f6e1b24086813b126613fc856809282770854689410d8012017c0de808508ea038a042c0430012029435c805f005a06f40428b57021a04ec65b8cb90abe31ec62d844706fa1a3c242863309fa0e1c6128edd05ae4024872413b832e1ae40ab40858012029435c805f005a06f409d8159031a266c63c8c3318ee16f427f8085138e1e1c78982332949063635c84850c6606540c68c1f09fa31520cac6b92a82063462a84f109fe32444f484b322421ac414d900920590636aa085bd06fa06342bf8387032a3b743fb84990abe11ec58f846905ae43920c6d5410aae06320cad54106d20e1c2de837d1dba02143aa81950f624ffa0cac0f70ece31620c6c7b10b19056609d8043014a1ae4004805f032e055e23a8edb13bd04ee0218009014a017c086c1bd098e0ddc74140f38ac65a52052c6bd0012017c01681bd008617ac3a0938f070e4fec01885a680bf029435c80f300be002c060810d09fa1d32086c4fd183503ce05280430012017c35c84c704fe002c7ac800b183613cc95f8c8c814b017c00580a517dd03069f68c4e814b002c060870b00be0024021810d08723a14060800b014a01fc5d680f30d3a33040f085b120660aac005868b0a160f2c27c8c18821b002c02f89a681e702942f7823b02ae0df47c59627227a441c7d185050219030602f804300121a642d184c9087203040589479204a20241c382f303ea148400f83cd009e18cc137841b0e49030600589a680bf030402190ad00bd0306005805f0d72030427180f321150306021905d00bf010c005805f193a1c2c32884f71899017e02f80c10275055e8338cae82774314004410d8de23232060c043001619440608c6909ee30aa060c00900be010c328854100aa198406e81ed00160ba40608b3b1882326424c84470b7a186c1be810d17ae0bcc3198f930d523e62086c37d0c3616f4345893f06861f143e3872f0eb61dcc37f908508ee3f5c09140c18012010c32885410a161a2c005842709ee0bda052d09318e901fea0c8c9e80bf002c5e38009209a010e021800900be06f401686b900fe038c0528087166a0f6414e95410c36108c2de8ffd0a1a51c427e899301d5029603f8043013b1ae46fb407f8086017c35c8009005a06f40438b350b7a01fc1c391210536186c4b286bf09a202743198f9306fa0a748af8e3c813b06340cb85531f7901fe021805f0d72002403f8749005a02741a884ff1ce1027601685631a52055c13284f11ce101fe02186b9166a00240168087037a0dc408692432256065c2c084950cf619cc03f833f013901fe506807e813b4b549a387c7053a06540a44087a22e06da03fc2fd04361cda02fc04300161ae437e40438d7a002402f80430d3217acb3786ab0b2a133a02fc00b0dfa002c02f82ff09f20d9a02fc00b0012010c17f80550cc2017c03f850880bf002c17f8573093a1a640f085e500be33fc84c87ca80ff010c0058b2905fe089c16f83b5089a01fc0434043808605640048df70d3217ac99986ab011b0ddc26740438012056402184d30e5204342fd80c103361e7405283fd20be37ea021c6990bd64ccc3558371099d002600580090086023404e84c101a604ec26a817d86fe34ec21e413b8012027404687bd133a002c21b815d04f9027600486bb00860274229843128b61a1410a84a326921edc364813b20961d0a09dc08d001242b4021809d0862516c34286a109464d24229800b09aa023410a800920ba4dc422a821f0ac204ec30a861919ca48d209dc7b70d92537a04ec0090d760274021813b0386264209dc0430012023404e813b139e348c10a91a7036605f412484b704a203dc3db87811c56085494f937f23ca4ffc5a74251862e010a124c4f11a4608548d387af1f721edc3648317166e344c599413b813a010c09d81c30d3504ee04e808d0086085400481b3027605f410fcd23234e1edc36484ff0b8e11e404981ab862e0ae2049c96906b2024a0becd23042a469c3db86c90ad104ee263810c813b023402180090016421c09d809d0e9a273c27e93ec813b010c04e800b21264fb422384a3042a13c40a590670d3a0784378817d05a24a3419f89bf2a1105f6849868509464d243db86c914fe05f418b80f7249a2bda0becd6f1995052e34284a326921ebc3ac87b70f0208541be93470c3611dc1bd85928277002c021908b027614043a6413b8016010c845809d01e713fc9f6409d811a417400440938c92457c30d89e6811b010c350800b0e0a027415b80430e1a010c35091f300161c140798093222e02341ec861b0d02002470c84ad1a9e39c2046c043042a))))) (q (q (q (ReplayFast.packedGroup 6 0x30627884f5170e02744cb40a5818e41da04ec09d0a22238204ec0dd0df641da049c26f0cc62662042c4c92a5a19d4355405f80de017a03fc91b18c1017e03482c080bb34ac1ca8d2c80b70ec41cb8d2a80b3268c14590f6808f0544042814e808b0fd403780328087567c19c4033812e0b02017cf1f268500a6014816b01ad00860a8814f02d258a2004c1db0011002e3b18eb11d76190c74740098042010c35c8033005e0024023805d215a3542004c03300421ae40058045001200bc15b85f500fe021c6a8805c805f008435c8033005e011c02e8d510016008435c8033008a030401740478016008435c8033008a1584b4a8008805f002c01080430d7200cc022802f0982034c0be402f805e1aec010402f8066008435c804700ba016402d802f088e052c27f93cc808f002c01086b90066011400486bb00fd011626a8746808700cc8f986b90043010c010924700660114023869f0d56130c0498482808b011c0218009004200cc2ee805f015a0112049c043290e03a2030c4110a4d017e0218047290e00cc19040478086011c00480c300be010c02385db0d79017e0218047014a0022023c009008600840238093248e017c01986b70042018404e80ea80c301840048043008e1a6417e81c92c3901860048033003e45ca023c043004200cc030804700be0024021802100661adc35480d101d60a2c1609327245601b425c40eb8012010c01081c9272903462bb9395013b0a2c1608191054d02361368e1f04dd011e02180210066011c030c2b70be9011e00480430066011c0e48d74808f010c35b805f0012008401985750aee0e1c8b9801328e60bec1ba80470d5202b408d404788720344a9691730322041c030808d06ba42241608e1f00e655e413685291352050c274804702b6058c30b81de811b0ffc2148499149901860c8952d22e628c443282c11c3e01cc1368529028613a402383131501017e021803323e61a6402f9239011a50a202fc033090647cc34c804300be1aac27c854519da133a02fc0330012010c01083210b325a52021c0210066002400584d502261c243a383a309ee0b62010c03300421adc021806080b7516c95040438086008435b803300124c4c87d91f303922afa010c04300421a7404e80330012016c06980eb28524c4c2e284390f7a04f42d6805e81d700cc02d809d098612fc03040c383924872060c56125be002202fc71900bb4dc494e405b8066010c010869d00ba50a402d806080bb016c021802100120294266405b8012010c02f809c80b330fcab54021813a0024021803300421a7c06983d1226a01142fa81c90af50116ab282d101a61b94261800d1a7e075402e402180421af2017c4310ea5008634c80090066010c01780210d56011402c92830692016c006922b2581016e060802f00420e1c51240598012010c04e80c1004200bc02d843900b20034008805d8d8a2d9a02cc0590235016e89a801b0ac63bba02cd119097101168c585971135008634c803300b60b4402e830100b61a6401982d100120174941834900860e1c04e8059005e030421c81090206072401080450582270a02ed18b205e0cda02dc0330d3200bc004804300b60f4496e405b80ba005c00480330086027401780c301a21a642bf86c50cf6016c69e90791135030e8c581e50512226a02ec09d0206042401780090086072401040599faa041c07581e52bd900be34c80090066010c04e801d005e1aac2bb801302361e949f1402f801200cc021809d00be1a6402c82d1003e45cc00c801306024a0c85d826d018645bc01740598066027400e80eb00b2004c08840598066027407580090086017c084801921b6030c004804300660434017c01d01ba093c00582e9039200bc02c805d06260d6c4b88977092e25ca02cd1e7129500be61b8cbd198604dc0d181b50e021c0c82286cf03a60164017410d803e1eca075cfd5020e079489c40c1801200cc02183750392014c6ba826f07de0a2c993407580ea353202fc05f0d7a02d4a9540a5839258ca04ec0330702120a049c1c90b01018618c8060810f07249fd407f83920ddc6bb407596e60e641d28f7680bf19e4b4a40438066002c26a80430066002c3a34043801600cc3848043059a2f1a021c00b139500ce01986bb00be010c004803300ea06f450080e280eb002c021941909f6422a021c04300bf00cc10080088087002401982b31a8200cc35b800b193e13ec4f2403380860024019805f00fe01d40de802d02ba038c3869117052611d47898e711c7a08cc532407580ea01fe019805f00861ae40ae8b350066010c35c808707b20fa403f408780661ae4004807f005a017c043861b037a11d48908f1302920a6c11985bd0c924d8ca52407f8066017c09a80430d72002c37e822d133a13c4646405f8066010c02f807f086e07e203fc05f00eb085402180330d72002c3829087098215ac83387bd0182186c256934707160eea02fc0430066017c21b8075013a00ca03ac05f008600cc35c8293086e1d2427f80ea80bf010c01986b900161bf44f2899d09ea3232019d373008600cc02f8b2f0d79017e00480430066017c35e81bd0d3e17ac99987412c3a1aac25e801d1a8a006415889c513420544adb8f9680bf1af40048033037a17ac9fd403380be00cc0058c9f09f2306a019c0090086) (ReplayFast.packedGroup 6 0x357c0b4909083bf06d487491f50e4a432a0eec009018e0772031c009018e06d43a081df0d2a17942b2840f03c20794031860d0c224a5c4b184df06760b4c33f41e5818e08fc12081bb009e0b4c137867f22ce13840a641e183be159406381b503764e541588a1903b9077e06381b503be07840dd939483c3031c0da829b05620784222867903ca0f0c6b48a19081a52a20f2cbef17ea2dc49018bf10d1a0b1c30d85590b661b620f0c4e714220f1439241df836a077402a83c3239a52a420593431f8907765b88307240507560ea8009060e492a0eacf6f018e107c004830d2495074e1838a8e838f002454741c1953213dc54d41b78d1a0d1c35887c50e5e278a0dac009236a06d4183915c836b00248da80c7061a4652043c08703923c4a043c1c908ea52fc8908287010e414423a812b049906cea54909d09cd021e0d98087015e49ba043c087001206cc0c981c912ca48020d9c0d10366031c0e38b9e836706cc35c80c08367034435e808781a2021c0e485eb173d06ae2f382b6834755e444d41978f7e4a3a024c0492d0a4cda0c7c009221a063c0638a6c832b00242574191847a09aa03ac68d00e9063e0048a90831b0024511418b8d1618649ac417d8012234c1868894800b18cc14b8fb30009052e13c805d829601720bac0c701ad0166167805882c700249ec407f80fe358a0aec0090615056618388c882af0024793930f1659052e1d7839d1eb505265ce8b90827b135c290413b816e559ca9541378d2a50a209ac4c31a6d04b6004834e80eb48dc1a392a2805f11ac2388e408043008400484c90896273466e4029974e3b641d783951a09008601086b903350086010812d0bca1784225844d0052119426292531e3e00bcab7852300ea0be40c78505090504b622583830d723c7a014c44b0042179422c8013003e357400495250052049645a830d1119047e562829f14ad00867ee86750d723c7c225867908b222141c185a5052e347478f83830b4a066c313934300421ba2089c6b70211044600483e6821b071c084c0090a3103ae5038307143903a677f846d1c45035e004930481a7123c248844f1fe1034635b82b68183002483b40a581a62e1a04ec09d0182265a04ec0d1157a2da409a83c3013a2efcb298bb9056e1a245d9855923c6029454b80d701d22bbc16480eb170e113488393691bc103ae06880d389ee2eaa068c109013b03044cb809d0187012c55e40c189fe13ec0608b8717562e841e1844d0e9e5a5c88d8b950a06030c5dc837d02122ee431e842b0806158c5d940c389f62eac27f80c1170e2e841e1844d22361bb428b8309146502e63368f3b069902964cb8055014a02e4ad483c301822e8205cca2900aa2ecc8908b0b23824194b18865d069e478c00880c2814b265c02a80c705662bbc58591c116d208cc8f190850d76029439a8bab172a1f3417840a580aa2eac0ba8ba10a0e02e406382b315de448458591c103522da48f18233047e03ac16487310e6a02947bf87270f9a185416e86cd0006028c8c340b9976628a4068906501723ec478940b98482349c15a80b906262bba068ca2900aa198c32e842f01262c2c8e0801123c60d3cb1880c38ba23cba04ec63d23c62da40868aef01a6027428180d10d790276061810d15de0b247bf86b504661f143e6872f0e7e1bfc08e8327013a2a5c02a91c1029a0a6ca4040d396ee044c27c80d31755043667d80d7152d034eac580a5814a4b82025c3c3226659ac09686790a8e012a065c3c3021902765de82350c32047c5d980cb013a2ef430c8235023e2ecc06580d316ee044400d895c813b02745c3411f81d2172460540d38c32034c4c38bb2813b1864192824f09fa13fc2788b77132e2e8406b8aef013a0342065c0d316ee08d430c8bab084e047c0659367177228a484184f7170d047e30c87990f2e1cbc3c38fb92cb60b0c375866d0a06141c5ca832f276e2e82088c111023e2ddc28089970a2241da08fc63d064a093c2ce837105262ee43628387172a186c5de863304960aa2088d1c52b122ddc2808996821b42ac52d824481a704345d58619046a034c892878f0e3e047c0d48110823f08d47d540d3846a0edc1dc8ba101a6044e27e8b8681a7113488384ed01a604743e2872f0f0e38bc19741118c3244943c687870ea21e648fb84230b7a17543258bb91452095c806836907b9043631e852d0d79042635d8bbe81af031c98286fb102e2e1c33d80d7046608d45de806309fa2dda06bc0c7260a522c0d4834314520424a5e80d7177e0adc5d941098e2a418c842832915de0b14063956881af03a4192824f04b209747d5829f007e2efc51480c715de421439887350eda1f340848bbd1a322ee4366916d01ae140c30a83db1ad22dda084c7330f161cc43b680e907ae43b48b08b77076e2b0a083cc1d16cd03ae1959085023e08cc8e0899681d306c40d68aef018e28a206bc1b1217902762fc8a9701a61f1404e8b8709fa2ddc06b8b6902822ecc2a392cc81af1cbc1de40d38a06144c2e786ae818313bc0608baa81a32da406180d30f8a03448f08bbd0e9e173a069c2c90e5e1e1c37f935b023a08cc27484eb064e19e41db8bbd29ee0bd45d992df152d03460688b6923c6478435a85cf0a0647aa068d1630b9e1abc3588503067e0702061c6150c32186c5de886d1771)) (q (ReplayFast.packedGroup 6 0x285c03d82d501fa00546e180790da61cac02282ef0645011686d86b7019500d60408275215e434c7168f331cc9009605780d70d6e1ae4022402381aa1adc02f401781fa0244007831d2a7e01ec07e810506b6009408790af015e0d6c08795fb002e00d468b821300463c2201ac1ff03fa3554011d0810aa63f5200bc35b021e025c01181f103fe07f46848ce71aaa005c01a807d198d008e1ad810f012e0c3418e8f031a2e393471280830046084c01c815f208e3c24827803504723c2a03ec15f00720c3418e828103fa355c66f8d4b07f2028403e9048821f39fc0fe8cf6820b3bc40fe8d2e819701ec5aa91e3231d0246007886480f70d3ca9f81090d6e02440828109095e046c09b903d00f63db4b56800f0c6a06c414895f080f712bc084811b026e40f40488105069e545407e81b5034a186c30e861f0c32043c29e80dd12fa57c486880cb001a090c8ab8357054236e431a817b1cbe3d2c7458e2900f604e40b0411b820a003c04881050362046c0828091038203f40db81a48383545414c86350f0506de18981b50c361854082834f2a2a0c341528ae92bde004486896491d9106c608284af01fa59140d881a50a7a18640dad31d1055069678581f1034906c6048810502373db408a86350522046a0d2cee7034a0a2c9324091820a12bc048816d06aa046e145811a834b3c2c0fb8f4e8237003400882671b62032e0e0831301950416084834f01fa04141488299051621947b6811b0d723f540d081c1048e57c430681cd0cf636c4a62833c8343013c135411b820a03f414588651eda0a4408d801b002a0712082c3550c6a05b408c81b081fb40c40da8105034258c407e81b705aa43dc50b8ecf2ab209a44f9830f11160694a458d2f1286003400781e305ca380c03790d6836f03f40da8105034258c40db955904d207020dbc0fd036a04140d09631036e00340e2c2691b6207064f8830713e506de0da810503c6079c03580730d6e3f742cf86b908820d6460740fd836a078c0f3801100d601cc35b8fdd0b3e1ae4220801f01f906d628c81b7038a0684b188519206243dc50b81b724e63cac78d81b504a6005c6e141a59e36069479595590f6a1b1a0dbc519034258c481890f7142e41bcaac8269036b326c4fe41a1a0de079cb1881a10a3240c487b81b70382080c0da80d70a32071c6798a22836b58c40d08519206243dc0f18011052e06d469741c7a9163b3c05491e2838358c428c903121ee035c6928f2b0022478ca458cf30152288a0dbd6310342146481890f7041e084c7a68f2b03d206d68f1967b0165068608281a10056083c1098f4d03c6079c03580730d6e167c35c8441181d041614486b71fda041415d41a1836e070410582031e9a068479e81e70bc21ae43dd8f45071a004c0da41c1802258c476482111dca07a477381e71d92084477285e1001a1ae41378da50f763b7c321830d152906de692903106b234ba0dac1b51a72083c1048f3524e63b520dac0111daa082c1018f851e6a49fc2f082188363039c092d525024906b60048b7d060e0c3458a80c7147d041e30b82a507a9032e004830d14e503267828fa50b163e2a053cf070b123e32052c3332aa5018e7e8852080af156c02a91c7083a032201fc057007e0c3418386b70149015e0da8063049e015c123803f01960c1c578902b014e03da065c0c7036a018c1278057048e00fc18681c703be291c053c2cb068207d2052c03f05d2015c05980a7018e157202bc1db00c6093c0da8057020e075202bc1d5007e076c02b807787860d1c0db86151ad2183c2818233203241d47da4057807e015c063830715e1015e01f830d038d00fe0ed8063049e06d4004924b020e070405289210546015c0fc80c703c2032c93085cb035a10d401f920500ee0772065c1b50012015c87781f880af00240528921036a076c031824f2496041c0e082c900ae49840659205068607d202bc009036a076c031824f2496041c0e082c9014a24840d8803f03ba0d0c03b81f5240900fe0318009014a248415181b503b6093c925810703824a642d9855900ae1dc410392050f3200fc1e18c5d0c9d0296004821503c21adc18f80a4842b002406381f9062e1adc05241dd80122e0427b8ba483b7077451882152406076c1868b70842b00241838b7083eb08d40fa41f995ca13dc56f41f58c320ca413b87350cce1f341f141df94be13dc52241c7945a13dc51541c196b613dc5af41b380aa47341e18ce50c1e19e411f913103664b1a0cbc12b0482065a031c063038213dc00493d903be070427b80630012071c5c341df838213dc03181d380124f640638cda8383018c0e081b5001233ec13841c7818e0c342ae41c180c6074c0da86930722041c0e081df0a06071c17480b3223619e43d641df80c6074c34081b50d260e4408381c106861acc3e2872f00122a3c4f180b283a72ad427b8ad080c700240ef8063018e074c91441df80c627d4004830d151d041e55e824680c7075435b81b500c6077c0fa86b703aa06d40ef805500c6041c7d89189003e2dea083c055020d07d6095905105062e7a0f2c3071409078650d84f71441077e0ef800916e1077e031830d1461018e03181b503ba01540ef81e11c1642c40f2847f03762f8a0f2c05507be4a4400f89c483c3333ca5483bf03763f14789912117c6) (q (ReplayFast.packedGroup 6 0x3360f6800901ba041205ac0cd016a016a066c0cd00b507060ae81c11695081e02a847f199d07fe05d81fe8407026c23f41ff9916404402d41fd92ae060c53141fb894a2a82098c44f026107e61c3879280bb0bac02e402985b600a20fbccdf1aa611c46a141f1834a0c7418688de83df33d40fe8e7c801f004c00784608347158c0d1838483d30c1c00841e19e8a16447a541df8182077606381b4820f16fc08341db8b92064496a41ab83561c3a0dac1cf012302440da81db13a600fa0edc891012213e444c41b5836a228c43986b903b50246065809083b713ec44c41b78d6e0692046c08d02a106960d281b7142506960ed8a610956002451381a514e2077405e82e3061e19f4a9688a083bb291c0edc009144e1ae41888a708157002405541d580123eba092c3130249074635c96a6819f033c8ad41cf80123db20e6c00916a9071e0049620838b00248e141c180124ba20dbc009263906d600492a683630024a5a402b80562d5a001c62f0005069e004865e834b00247d640b9868602e2091c3451749028609180a11679048e00481a5034e048c5a186b72669048e09185bb03de170c2da8b41048206d450541a7834a057c0d381b0836b4f2459d41b195ca4d841868a0b0f8a1cbc7da8233024606c49e49334836316dc59d41a78c362d0435b8270834b062401f86b71682002457292330f921b243e387730c36048c0c889ad16762c143e1837116464ccc0e88a0a8323156430d87c50f8e1f243b887730d923584917838d0c8d05de348861b034d048e0d28b4101422cf40c88b4314fa16f40d886890c3605dc0d394df067e527c572879b05a250143b99129039e048c59141b1818200241878ae4814300fc0c38191168617942d180a0834f0d140bb41a5a7ce06463508189801209c20c3c17d001228841838a0a82fb0024186831315c905ee156819082eb009416a80c7024a29c20afc00902bd058622e803e82bf05840af8a2c82c3031c57a830716bd057e1868b5e81af064c02d40cf802a08aa060c0c123e6008e0af80d70d2e069425e844b0046232406788b9084a05d44618137118a1a2415f85030a0e51f424688bf1fce0882067c1a501ae12f401188c9019e230c213817481af035c01188c9084e057a06bc8bd0d16008c46480d711861ae40bd9637057e231206bc0c1111a069401188c902c203dc06b88c5031203ec9cc963706d20f4a0b0c0231192030444685cb117a1a2c0d286190ab60f2c998850321724e6206bc0d700462324060888d0b9622f434586b9118258dc7fe861510da069a06bc6b902f9030601188c9030e058446084270182231434a85e5036222f4b1b817b0d16230c2e480d71ffa03dc30a8565081e0e0c1d341b1830e03044628023119205844608427034a05d42cd88c28183008c46481611182109c0c381a5036205d446185eb018106c634480231192058446084272c6e0afa0d2c18703331ae401f41878196232a0bdc6b902f605f645c84f9118105ee2b085dd280222ec35c830282eb05d445f86b91182141cb2c88c5097a4f1c03d4175897a4afa0b0c0cb0d72232a0afc6b91181056630c80f6827336846ce84711af504be004872c824b0c3407e40158236049435b90fd025e049487e86b7002a003ca1983ef0cba198c1188108825f02dc02d412586e6046e35d803e821f179c0844105863a3db202bc61900ad03f60048aef01fa00244708009020a043c4cb8119a916064c8c4410f801213fc9388b86820b00245d5803f09f61bec4cb40fd81ba016a050c0790012470c03c80a100220c3c46040a1802201e406380a1061a2262050c30f002301e400480a10022470c572831d018e288207cca27018e2bb204ec09d174102be81f95ee81071adc5764011814201e400484f909f600fc27780110106261466c8315017e25b2041c315015d004600884fb0142002407c831d0105004603c803f014213e402d80c1001203e405e90f1202600441718fdf069e49b436880e081f301e401f80a109f213bc02d80c1001203e407e8ae315ba2b840c3952f0942142c082838715d216dc1be8eab1f2211f47ca410580121adc57684270b92035c18d40fd862a028207cc009062a2b9a065c6a100b502be00490ef13262b8a050c05b0142002403c88d70182234c285868b0196236405788dd0d6e237c21385c92cb23ff446d86150aca4c847f290e2815f002406588d901420304469868b00f2235c28580af01af109c2e483ca81970024050807911ae030446980cb119e33642e9940111b6158c05f88dd0d6e07ec02040cb801201e427c88d6818312f42a740af8d6e237a050c079007d024635c88a28107031c4a3408195c21434571407d82fa031c45e407b8012049203cc6b900b705d406040458332016c7ad839f1a5901060ac88de806b0d0c4df402b8d420096004848680471adc0604017aa7e01ec07e8017142e3bc40078d2f004642bc01a80ed1e5600940154023aa7e005c50b807b001e34bc07e8e9b01f200ac05780d7111e4cfc01182ee805701eca9f8017142e00ac0078d2e805701ec07e953f002e285c778802b1e5600d499f402b802e01ec07e802b215e0bbc4a3888f016e13fc50d402b805601eca9f8017142e005402080450d424a9c5aa811921b6463a020cdc300be0aec097824f231e0102022c0172a7e) (ReplayFast.packedGroup 6 0x377c213822680170004003800b0d6e382c30482af08723394099400b8d6e002c0238001000e55dc000801f26f600dc006805d0a72009c321863f0d5236ea013c01f006e009c11384c31b364be4122405d806e003429a8db91b86190c113400d806e1ab46e0400b808e182400082af000e05140a180490d6e007c75f808f001a1f3c26186a9001500360a18145252a003404986a900ba002e0058026801b14d46fc8e89011a03d40068cf481273abca4b8643042e089c094910f1d35023e30482af0d6e3afc94a85390a6e023c01380932aea0294a4b8e0d1c7e037c04640a58d521a94106861b0201024e04986a90d4a08347f281010b7a0322049c1150012452a047c5370a72023c2618135069e3342047c5370a720174a4b8e0d011a03bc0068d4a811b1f4415187d680bb1aa40068e331a3608bc080861b0349011e3048001055e001c01480470286012435b8ebf00ba14e41af8f4880bb017410b82270252443c74f4047800e011c34b800100521824157803700d2378c29a85391bce368c261816925f2139419a40698002101c35b844100d60912023c037000200a41578069008e14cc6d14047800200a4034808d080e18241579295006e57f4ad686b7087e371c67286c102e2589c023408d855e00dc6f185351bce1adc35480272aee36f2034c0010052182415792950286012435b8ebf004e017429c85371f421aa43528fa5041a0404b1380a680bb3acc00585350d523ae2013c50b109d001e0008007055e0004003824b000e000401c8037007618240138d931ce601840248e6b0d6e3afc7308643042e20ec3f395370d16213a013c0070002009c02e82870136391202ec039006e01740248d8b06be360a024c4070091017635b8f60804f001c3048001007200dc02e8d911cde018435b80271d7e39743208e6d06be392c0a380190d52119473482a306c50186000802880bb000435b8531003d009e10b850b0fce213a00fc039006e00ec0304007800200e401b803b0daa395c00f8e5b000e017472986b7004e395429a806182be201c430911d2202440a02ec3e1080e2eec787860c800f00ec01c8e5b000e217c30c86b710c1001e01c803b0daa001c72985351caa009e01c803b0d6e1aa472c863f0012089c1a78e50803f00e401d8e570daa000430a84130c0a1adc8858e53004e007cb2286370a6a39441468e55044e393c35486451cb1009e35b86d5007200ec0148ebf0a7214d47278e491caa022c35480271cb23944322822680930f84047843a805300e401b803b02be201c88e87330e361adc8818860803f00e401e803b02be217c88e91910c010006030804f00ba32b401b803d007636bc000801f1b7e555432d401f807a017401b804f003e01a46ed401f803e0124000804f00ba32b4014803d006e376404681ff0266569ca808d9f1bae14e4110408d809e00dc01e805d000232b40b98dbf00c201240b88d7f005237640cf816e803f018402e804f07d6272400f809280d300a4115406180920004027805d26de32b202ec00100920174039807108260d4c030405d80520004024804f00ba01a436a8037007605cc6d580a51e2647040468132814b00ec01b86d502e235f46d98fcf042a260c238816e811b1adc0dd805e80d3013c36a800100d241ec1354069809e00a411b405d80020124aeb805d221e01860998029009e00e401b8dea80bb00a400095d7009e00e401b805d2b5a37ac35b8069009e05a40a8801d040d017602483c6808f05bc01b86ad1baa11c46c04029809e2aa40248001009e01840998cac8003012402782190d6e02940148061000100a635b80a5007200dc01d8071024e362412083ce8003013c02482190d6e029401c8037007600046c48d93047a1b7c6ca800906aa1ab46c640018432000419991c100370024a59400184321adc000806b2bfe3c4c00f82068003013c02482190d6e0294043801b199e3ec40c2801d002602347899121040a011c7fb8009006e00040ad84c328fe3ecc01b80290766052402e881082b700dc0008cdd0d52056c6f48dd3073e33220adca8102b63b0c2e482db1b4d006e35b80a507be3dc4101801b2241029601e803700760fac6d78cad1c4e08f405290f51b7e376c7e6822a84330024116803d006e013c01d8daf048232b40528dbf009208641a28828845b0124004822d095e0f1a116c22d079908de01b803b1b6e36cc3568daa845b57648f688a684571ab46ec4227868620ea0cfc4710706373a0b7c3431065012601f804f03fe1134a96816f0252067c22680bb08c6007c024419f833e02ec0a8416f829a495c0b783048443214c27881ac843f20a410dc3070141086627c84ef107d085e2778856835f1cd40d7421582e23f3c34b8493078e01c4272421380f20302108c7fd041f1a34a9b420b90420c343f9420989f613e43f041db801220ba0eac0090fbd06a658c80c71485064601f80090d021a84054805b2022064406390f12ade07540d48369046d064600480a90d4206240c884f925f6071a0c8c6a1089a13bc0d34105abfe33e2026c073009901e6187807881031ae40504079862a0024040896d00f2033627d80a080f3037403c4081819a00244ff80dd002216c402d85ed0bca17ac07c8ae915ce156400486ef03b60644995856d0686140c1b4836f15b62b7c94290070101)))) (q (q (ReplayFast.packedGroup 6 0xce419b9459024e0412052c0191bda01f2023c1c3008d027604e8bbc8147072c679409f801e073a049c46b1ac9019603f806700ca35c2047c16d296502363b0835906b63a1a03ed3bd021101ee0048019022600b460440198bce17a4086801900f601f2041cfd522324b4c0ce804306960ce203ec5e9021d006607180190bd2179c35d800f021206c407e81ab1b6a46dc7f481fd053608cc12a8a2e803300642f385e9241e042203dd07f190901a63e486c91369019e03480c700ce2c9a034c00f149d019e0048307171d01961d58ef4808f4fbc0714023818e058a000c001013d00462578066801f0c3400786b90021003e0088023003e00440f6800f00121adc0f8402380220c4c00780090105003e007801183da06c418f80fc801f008c0048313007e003c264813b026e05f4574919315c2112c1bb845c801f0c740348427004600442ee803f062618f40f6800900f6236c877819b10f2464c0c1807d097a1f0c007843903ce07ba011c1ed004606c40c6819101f9008e01f804700460c4c2ea863d03da00242648065027602845708ae72a5e109c1b2850b054a13ec57481e1079625b415d805f01ee02c48128e85015d011e034831d084e17540f6800900f6236415284f728ba23443cc877109f6031443c40238626002402381fb00d212d4011807d011a12a4468408d817e322a034c009063a235a023c313007e011c09d80a0808f1254189800909de13ec023844d1012403c05b896c80cb002409d9011014213ec4b640618d72061a02ec1af2109014e77182db1c1d0126283850d1715011e004830d06262b8c18f8125063a011c35c801e808f002446a403d8012287a01dc00915c500e600494e0806f0024a8640298546539a013c0972121003634692a4801716fca1540018012002c0008317063e204406387f080170c4400040078482068a000c00d0002001c00487fc800f000400680070ff6031c18687ec800f00340008009060e1ff2000c001000e00dc01d8039004e002c01491030e2a1c7c7dc87a309f613fc0d685a30202186c91994df105216c49c740298072031c00380290d6e2072014c009060e00a4003400b804e00e4063800109f6002a01cc001007a00e40c180270fe900e6003803d00720a8c0db4039801200f43f88001007200dc01d83070fde0d1412a83610fe61cec80986f7014604fa01ec009006e00ec14f803d008e096a01ec0090002001c0c1803c808f000438e86f909f6001c01c8037027e13d427f80a3061a20a44139149104500f618686b910510006000803d0002011a006c049001a014c01384f510a5014e0008049004e1f92024c00d000213ec27787e2808f0c1c0ea403d8fba031c3ed8009061a1f7a013c6b9000d007e09d803e801b00040068209000e000400f85010d721f9200fc0070d722102006c0070d721adc0068199000d0036029943306e65a743034007800200f401b803b0fd6001c438800d09f613fc28088631096211422683fb2d2e2144345801f101e009c437912525ca18643c5833f06860d143e4883d105e1abc95f92070a06131c2a883830fb255d402981810271009e00f880f001a00043f584fb10c6140442284ff10960fec428868b089a00e401d8065223620f42819536803f003400087eb09fe212c2808845000e21c401e803700760a8c88187150e3e1e143d1912510de3bdc43394691465003600087eb09ea2162003c0010fd61aec27d8862800300040ed8001060e207c06381250ff1000635c80090002001c0068009000213bc10f400d904e0c1c40a400b838a0282000c001059e3efa003c001093600fa000c009000e000401e803700760d3c00587ff10420d1478b8dbf0d6e20ec1518f29050e3a9a005c001000e0d3c01c803d006e00ec88e83430e661cd47318dbf0e361f340a18e97003e1bcc006800a803f00e401d911d0e6a1f34281801f105213bc178882721ba209200fc503007200ec88e87350f9a1ccc38d801f100e13bca3b880521ba200a00fc03700760d7c12d40078012001c2818001007200dc01d800b004e031c105911d2a6e1ccc346801e80531adc41640278012001c28180390076009c409820f1021009e00080070a0600240058039006e00ec183802710420cb4399801f8e36003635b91031059002e01c803b04221ffa003c03b0016001c0068009069e20841a28f1c801b001c01d800b068604b478e4007800200e401d8007100e1ffc283911d100a1ccc3c5800d0d6e2032006c03d007613e489288010786202a003c029007a00dc01d800702be141c41a86b71076440c38a8fb90f0a1d7c27c8839078620c2003c029001a04040058001007200dc01d832d0e661c6c3c58007003e561c42f90f304ba4b6442d4007801600a400380370076002435b834f1b56050c8858e810a723c62006c029000e011c00681450016050c000803b00120d3c7408e01069e00ec078804909863c6c35b8537003d01263e98307061a07740114047801600dc01d8029025a36aa014c3450012009e1a18820801b00040068029007200ec2858689285a20ca006c5832c4e002c003800d028604b4356803b1d02012478c853900c1003601b803b1306162c6d486ad20e636aa005c0010496001c000800b001a182435b8ebf02864dec746400d8002002c03486b7003e001c9bd80371b8a) (q (ReplayFast.packedGroup 6 0x2a402a83c3239a52a41b4841d0b92191c3cc87970ee21cbc7dc80b90ad9015e02b807a80fb01ec03e80578c7a03d4025800701521724074805702a101f603d800b036600b60a884f909fa0284064813e8017003400580a100f613c4279813f02a203bcaa5854d199d006e0558056801713bc0064007814a00ac003802d0035001e0c7807d020a18f4003804b01e6043c30d863d02ee041c00582d1028103ce0c7804b0abe186c0a8811f02ba13cc00681350f924cac28180f3037a441c8a783b708464cc209ac7811be9047e0a8811f09f202848b1807a80fb04140a8807d01e713f409f407d80fa04d422680f3026f16ac02d40f3826a041407983c8826b04140a8811f89e60032082c08700f501f603e86bc80eb012c0a18075020904460848112820313e409b40e98b92108c8d887971f720db4202804b020203a2082c0090281040619f834326c2050c1f2814081d3172421196110cce1002055ca6b0b9202a203dc0e90156140409780e90156140403d40ab820a02aa074c10101d2417402d4105818e073203dc0c700f502ae0888307015504060048101020a13fc9cd4105a74204060078101018e044427f813e8203051427f810081d303a4007818c81d3031c0c08009060e062427d81048127003c08f402f812600bc0748e3a805f16140174093812638ec2368f9281d303a423685871f210436056811280b30b2416381348037003c087401580121aec086801500b2226a00ac6bb002a057c199801b009e0532045c4d702e101ee0078114802b1aec00a8df300b5006e0b6801b0115006600c870f00f5022e09686bb02da05bc0ce808b04d60ccc198810d001256820b7c16f052206820b7c05b032a31b209cc00f02010436084815f002b042400a816e8213080408440f7860e04d2025c0090272003c183810d018e03da01ac035009502b601a80ac813b00d404e4175806a05d20c7c035031d064601a939c831b00d42b74181806a4aba0bec03523c505de01a84dc82e700d4a304171806a51ba0b7c03513b9057e01a943c82bb00d4596415b806a2fda0acc03516ed054601a8b0e829300d46004147806a30920a2c03512ad050e01a8afc828300d4577413f806a2c7a09cc035177904de01a8a62826b00d45b44129806a2a5a092c035177d047e01a8a2e822b00d451c4113806a2a12088c0351301043e01a8a14821b00d45374105806a265a080c035149103f601a8c5a81eb056401540f186664dea077d54b08b6154443440cb889a0032062c56500d601bc1218e98806b002401a40c3870e3f94b2940bf878218a4217841a8167139c006404b80960b5402d80b304fe058a05dc4c7017502ce00482d5009602a418384f109fa04bc04e82d509fa04bc35d80f1004901de27884fd001a01dc09740ad80124d5a025c0ad05aa016c05480b3092a131c26c816309fa13c4097804b001902ce16a81b10166064c23340b38162058c059800d22c6055c24c84fd09b2030c09740b3816213c40b140ad85aa016c05486bb004a02cc05681932cfe33ba05dd58b01f902ce00491e305aa131c26081630b9e13f41b7812f050a13c4183809c8153063406381c0807701540c280bd007640a2051c30711b1011e792835f1d2500f61a7806516ba5a9c24085051e0100d6059803d006a158c023403d8222028c01ac03d006a06440548119019500d605d803d0b9a02a405986a103a60c5c18884ad017e13c400680c3006a2b6a05fc4fd038d02ee01e819101521a84048c9cf00b500f6350815d018e063201dc1ff09a500de0078a16805307a4060402186de03ea006c021018e0034048800f21de2952010c03701ea1adc59b80291642008459986b923260282010c021006e03d4006813716610086010803701ea132c26480a109ee2c4a014c03701ea00345988021165e03ba010c03704250036006803d001a00dc01d400d81ea00dc010810f001e0ba405d834f020200340638029057600841a2856701221bec06240bb806e024480b80388043024407a80210d721bec01f402181ea1ae401b8101166e03d40068a7b017e2ccc048803f00a24bec05d80211d49003608080f5006e024408280c7166e043457981130d72003430d8b33007e168c01c400d80aa003408e803f029e02c401c4113820a031c01b810f01e9043601b8105018e03d4086810f8d72532a086c0370072024401b8101020a031c59b83450d1a031c0dd80311d4218941b4828501ed041607a8037021a04140cc410d806e03ba082c13b007101a6034936082031adc07a4039801e0c3c0ef4037860e03d435c803f0012003c50f80f5020200dc048901128f21ae42d186b717120da45cb8b9b0d4e00e2080c03701ea024408084c92a5a19d4004800f060e1aac50f85eb173104060cc80f4806f0b5403c803681eb003c00480f5034e031ca7e40fd8162180a07ac00917420c1c1868b39018e296206fc5c901bd03c62e48056812303c404886b9034d03c604880f5043613ec07840f580122632078c009012225d4183898a812303d406380f10122031c007853a812304ec00480c7001e287c1878090805300a408f403d818e003c01e40f58012031c00794fc81e3003c52c40ef801e2822071c81700b5037e02b81408193562c02d40c586f20a3c79240bf8b6605da05bc2ad1f1102be0589186814f) (ReplayFast.packedGroup 6 0x2c022805b00ba179418388db0042008c03188d28043002401088d080c70df402f805901b23e1c71b846d2cb1017e00186a900bb0034014404580060034022809e80b70024051402b80e201b4039840b00550166011838680af0df424e8f8680ab000c35c80cc809f079450d404d97020c1c0d4404b800e00fa022c5eb0051010603c8420806b1a2434580668057414c074401fa91210e200bc079001b0024003800d004600fa006c0350006001c02a81bf00060034528802b00aa01c41c48045002e1aa41d44017803e036c00186b7002d00ce35b8002802f000c00f816b00e201bc006838714a2013c09d800f0056001c06381a51c16017c31c80451a2217c42bb948b05ce040c020804b002d0036001804d009e04ec00f914b001e00ac00380c70d6e294402a807102f205ac705805f00ae016402d838306f2003401980fe801b01c4006405b8056011a02cc0030d2a17748be40578006007c02a816b02f2013c35b804d0276452c00383692472031c02f8071001e0a3c7468033001b032400695bd04f5015606d801e809f036400f404d818e007c0f1806f01b5012e52684990359010606384f70306252a00fc003000e031c0078041003e06d2020ca510056001c06e80ed01c203940cd80bd099d00ee033850b174900de1c783931a5d00d6a9f834e8067031c2868507149900aea9f8009018e00da012c13110990056046838f267d001e35c800380f6000c06880070d79000e0128015000613e40c44003800604ba012c06300f5005600a809100f5006e06584b0800701ec001800781220052001c003002a006c00380250df6015c00a802302ba050c050819105e2142c24e87c50f8e1cbc3ad866f26b5009600d8007000600540158024800f0054003923d007500ae00a802302e604f435e80030066015c061812d1ebd006e0018035003600aa012c02500821064026402b85aa0054011800902ae00ac086818902fa013a00dc01b006a005402b802300aa198435e80b723960104057813d02e6134c3948f8e803700d416a80150152012c02c8109003605d202cc0a900060b5401582d5020a005401180cb28d60da429580ac809f02a4164868b002a41b402e84ef0f8a013c06580ef03b1015e03d8003002a008c004805b0b9e05f402c806302ae00ac0a08069139e0b2c0c4805720da1f141be872f031e013c7da4063802a016c0078003018e038c05d926d00c501a6003810c80b3005403d805b0162000c004817d0046173c16a8059006a055c015818920da01743e2872f09f20cac097811d06fa063c0278cd30219013e11a84ef009e012a02bc05702a1018e080811480af13e405040418046032c03e8063004b01f4074401580f60024001801505aa058c08d801505aa009400a8059008205f402b8307025207d427884fd013a056202bc11b002a0c1c27e8159010e00d435e404181ee00560208003002a050a027c07d0aca438c30886150466115a020c041007e046402d4041864a046c09f8141000e044c03b8074806700240be402b8286002407b4023894e02d200cc35b1eb9005606380928007008c0198023007e406c01186bd00320054123813d00060e1c05f80150046091c35e954b25f6134c33c867d00a2029c01580ae8007008c00a824700060314aa584d318da3a92019c03f011600ca011c019012213c401140338082032c0a94023804604e200cc041003200cc027867d06720cf414886da809f04440064033802a015c00680ab0cfa01ac7fd4019802a091c019801900d602ac0528419197500ceaff833d067619ecb464019a39e31b402d4015802a1aec06b812701be03c400c804b057a01a41a4804f05e62c2c019918880d352cc0d0401981ae005406f80f1067e010409386bb003202a400494b3238203f408783f70b9e01a41dc861907c640e4a7b40698ab604ac0ac8149020e1f1c03484491926047a087c4f3021d047e08a80c7000d03f600a80090d7604941838185000d037e00a80df01fa111409b40fd802a037c1fb80d700821aec00c80a901fa0cdc33e82c505a2173c08f8133009650c415e41338ab61dfc3e384f30255047e02a8373239103f600a83f701ae010409386bb003202a411982410096156c07e81330f161f2427981490316051a07ec23d00aa0c24a2b40df823e43e406b804109e613c402580150d76006405480fd01be056a08fc0150032047a095c10726c2056206bc01501ae04aa099c5ff232e041a095c14d002a0064095811f859e047a095c019002a0cf413182e1023f00d400340cf9ef63e0c26d8e66802b033c02086bd002a49d408440cf8d7a033c045410f89e2056a00cc019010e13cc278815b0b2a5a5200cc0190082043c35e81118a96473a087c041001a19e40e48d5f0afd02ae02080aa819f061435b801503e6033c02a817b09162724093801d029d00e601c80b2820f18640a3410589de062207ad515095e1102079c0cb08bd03be0c785b7015101d607a807481d3032c05940c980fa02aa05cc4d702650036274800c815713ac00640a589da003203ec3c3001901ae1e2800c80af145400640418256003201cc44f0019005e0638016805301e4014400b8012002a016c307007100ae0358b6c801701e40204007800e00ac127811100f5001e005807b005a01ec0058057032e050c03e8615000e))) (q (ReplayFast.packedGroup 6 0x4e03380fb121d00460028017006601dc002801701360044031840700263252008c005002e0004019800d0022001c70592fd005100460058005002e00040348033001a16c40038e0b25fa036c07380c1038a00b4008850b11a50046016965711b5002e003800d0066002c00280170002382c01f802300624bf2002c04f0012000402a80690066003400c8007006a006c00880a10e7216f430d8083000a009c96a87c70ee616342ac9310800b0e84002402786b63aa402c803e8023006c20e842700820df424e850b005600441ad8026802312bc008841680573aa489e8eb4804f019489e94948033002402a8069006600340038019072e020c00dc05d060e2e942138bb68033003401980550002001c034800906d200141c38ea9003200cc0048001000e00340408013246100161d6806b00850006003803f000e0024042801b095e009c0008023000a16c402a80690066003478f911900560184079811706d204f410e804305de11ac779402b9e3e02c488c4027804e00f401540278012021400d84af000200140348059004616c402a8033001a0e641c9801700863f6c1be807f004e2eda015c009010a000401180050b6201540348033001a00ac66f8395071e005c0218fdb08d63382015c009010a006c2578001000a01a402c80230b620154019800d0056005c7ed802f008601040138036805f11bc0fb402b8012006c257800d000200140348059004616c402a8033083a020c0a58bb7084e001c0914001800a01a401185b100aa00cc006800100560e84004807d008500ae0348059003601cc01582e9095e02140f58d6c8057006c00b840d00663f6c03480590046003400484af010a00ac03f8f6300ce186c020402b801200cc000802303da009c5c980f9093a001c39c402786b2002400d80170056008c00285b102fe01a432780070f421dac3cb8fb900924cac01d400180d2016400d8033001212bc7ae8001002e3f6c2068f8f0d5a3e4a000c00500d20164004801b010a12bc7ae800d00f2008c1f88027000e3c7c058811701e6089410e813d0001009e00391188037001c0028069009601640118027001200bc02a8033001a4d0c640801700a63e3c00d850d02ca0984213807a80a7021402c80230b620e641c68083008601740fb810b044603cc2868052810b008c4414083871a0df4021405d8142109c5a74027801200142d8805500d200cc0068027002e0e8402e807d800e01ae24e80a10e720c1c5d18707174901761d085b10086013e011804a8087019c0208707171a0c1c5924041810a2e4a017c02f009500f60098d46805f009c019802f000e005c006954b008100be003819a804f00cc0039342800b00cc00380051e3e4d0c00380051e3e01bc03481f90712004c0dc4005800a013c33a806b00de001c0348033005e07e47768e0b216202649a1802700e610340f5803c805f013c003867500f9009e70590b10882101c0594005800e01ac0278677000a009c0348339066e05a47d99323006258a2013c34f2a2a12bc8e9808f008609cc0414005809e19cc0358007000a009c1a79515095e474c6b38b52804f001402e804f0cee01ac0378069006600bc19b83391f66452c0b481d704520554013400580ba013c339806b00d200cc1b58005006208ba017c06b00de001c0348033010e147c0aa8097211a320406d8389005d021e035806f010e220c0eb805c810f01740278675000e08c403ec10b08be00fa000c2ef1f1e3bfc71c8f3d1c12059c14080890001015602a804f0ce644da017c34f005d003e007807c810b0c1c5954065a75601947ad838f1ead01961d083951ea900be032848116ba00bc780403d81b600f2040c0790016030421381c48007000c254812080fb0694213818680f70c1c5c54077800e10e203ac015008d01c6090836f16c5000e0e8800280df153c001406b9b2e000a034d3c70005018e786800280c351e4001405b8996000a02bc697000501562f58002809f1aac001404d8992000a022c00f001203aa00bc003009e005c0068045009a132402a86b9016201a40c34055801e003402b830700aa251202bc003001e0024006894709f60182022c003002e1adc004805b068a018c2d885e50bd60114003803f0046132402c80572cae0124065900f02c2467c1b480fa80af2e4c02b8ba8808b000c1ad8359009e00240228bb70046193c3d0876b0d7200ee0338ba50076127429f40638006016c1a2835b002e1adc00483f30d7200fc26485a3010a1aac0fc8059234a19d40dc87d508be0da48cf810b00e23ac42e48bb680b7000c00b86b7001a01ac1f986b9007e168c042805b00de0c1c031405b8006005c35c803f09921aac33a845d06d20214004800d00e20c1c02d80550b7a25fa038c03f234a1f548cf85b701f63e7c5c9849d175101ae00180170d6e013c00485b10bca01ac18380710c462e1401184c900b22e4c1be8f87093a1ae45d44071800601ac18386b900df000c02780450046019c00b84c900122e9401d849d1f3a00447b2406b8006013c00b800d00b6011426480630d7202c4050806989de03ca031c05512f5016e001804f002e00343118b1d0046132402c8b2b06fa3e1c24e8080809f000c2288198809b003c004804e808b003c004804c8043000c0068060802f000c35b8003001a005c060809f0012) (q (ReplayFast.packedGroup 3 0x400e85d88007002c0198005002e001c21c8e0b00de015c011800100aa01a4009801500da101c205847f0072122400c80b900060ea411280748007000c03880ce803319f40288024802b001400b800100662664220933f002a023404a8047073a0bb2009c4091fce007a008c05701a63f64248400b800a005c0058095006600440038fd88023001400b8033000201a47768011011a4cfc1cd801500aa004c00c846f08d629a470e4019801a010a009c033000a005c0038e0b01b5002e0028017000200cc00592fd000e382a005c01100160364000933f000a005c0348eed011a0e7400a805501ce004c2378a6919a9) (ReplayFast.packedGroup 2 0x4002805b0005001602f80008007013401f4001801200040068033000e000c0038033009e000400680450042003c285849d002e382c07a90b10cc9000e5a3800f002d000600480330002001400b800701e90006002801700d200cc00580071c16000c7e4801101aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37836 : (runProg 6 (evenMask 217) (s37836,get4 s37836 0) p37836).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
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
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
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
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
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
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h46 h54 h63 h64 h66 h94 h100 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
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
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s37836 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4211,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z980,Z5074,Z980,Z980⟩,⟨(R u7 Z1995 7),Z5723,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7109,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z340 7),Z4744,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1146 7),Z5204,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2223,Z5819,Z2223,Z2223⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7425,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z573,Z4862,Z573,Z573⟩,⟨(R Z1391 u92 92),Z5364,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6795,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3488,Z7615,Z3488,Z3488⟩⟩,⟨⟨(R u32 Z770 32),Z4950,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1808,Z5468,Z1808,Z1808⟩,⟨(R (R Z2612 u118 118) u122 122),Z6916,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,⟨Z3789,Z7810,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u66 Z87 66),Z4315,(R u66 Z87 66),(R u66 Z87 66)⟩,⟨Z1009,Z5095,Z1009,Z1009⟩,⟨(R u36 Z2041 36),Z5747,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u63 Z2836 63),Z7213,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u1 Z398 1),Z4765,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1195,Z5260,Z1195,Z1195⟩,⟨Z2249,Z5843,Z2249,Z2249⟩,⟨Z3071,Z7461,Z3071,Z3071⟩⟩,⟨⟨Z615,Z4880,Z615,Z615⟩,⟨(R u32 (R u28 Z1413 28) 32),Z5382,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨(R Z2448 u127 127),Z6832,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3545,Z7672,Z3545,Z3545⟩⟩,⟨⟨(R Z810 u96 96),Z5002,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u36 Z1829 36),Z5486,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2655,Z6943,Z2655,Z2655⟩,⟨Z3831,Z7845,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z4527,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨Z1058,Z5151,Z1058,Z1058⟩,⟨(R Z2081 u100 100),Z5768,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2885,Z7288,Z2885,Z2885⟩⟩,⟨⟨(R Z489 u73 73),Z4792,(R Z489 u73 73),(R Z489 u73 73)⟩,⟨(R Z1233 u96 96),Z5287,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2275,Z6717,Z2275,Z2275⟩,⟨Z3320,Z7499,Z3320,Z3320⟩⟩,⟨⟨Z679,Z4901,Z679,Z679⟩,⟨(R u32 Z1554 32),Z5400,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2485,Z6864,Z2485,Z2485⟩,⟨Z3620,Z7716,Z3620,Z3620⟩⟩,⟨⟨Z905,Z5022,Z905,Z905⟩,⟨Z1900,Z5533,Z1900,Z1900⟩,⟨(R u36 Z2674 36),Z7004,(R u36 Z2674 36),(R u36 Z2674 36)⟩,Z3880⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4663,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1103,Z5175,Z1103,Z1103⟩,⟨(R Z2186 u122 122),Z5791,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z2923,Z7350,Z2923,Z2923⟩⟩,⟨⟨(R u28 Z549 28),Z4811,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z5318,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2334,Z6761,Z2334,Z2334⟩,⟨Z3385,Z7558,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z720 7),Z4930,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5425,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u121 Z2535 121),Z6887,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3735,Z7780,Z3735,Z3735⟩⟩,⟨⟨Z952,Z5043,Z952,Z952⟩,⟨Z1954,Z5579,Z1954,Z1954⟩,⟨Z2697,Z7029,Z2697,Z2697⟩,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4235,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u28 Z984 28),Z5080,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u71 Z2010 71),Z5729,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2764,Z7154,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z344 7),Z4749,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1161 71),Z5212,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2236,Z5824,Z2236,Z2236⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7439,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z581,Z4866,Z581,Z581⟩,⟨(R u28 Z1397 28),Z5368,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2405,Z6802,Z2405,Z2405⟩,⟨Z3501,Z7628,Z3501,Z3501⟩⟩,⟨⟨Z780,Z4957,Z780,Z780⟩,⟨(R (R Z1816 u67 67) u100 100),Z5473,(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,⟨Z2623,Z6920,Z2623,Z2623⟩,⟨Z3805,Z7824,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4343,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1018 u92 92),Z5100,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u36 Z2049 36),Z5754,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2854,Z7244,Z2854,Z2854⟩⟩,⟨⟨Z456,Z4774,Z456,Z456⟩,⟨Z1205,Z5269,Z1205,Z1205⟩,⟨(R u36 Z2253 36),Z5848,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u128 Z3114 128),Z7470,(R u128 Z3114 128),(R u128 Z3114 128)⟩⟩,⟨⟨Z629,Z4885,Z629,Z629⟩,⟨(R (R Z1469 u30 30) u61 61),Z5386,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2452 u127 127),Z6848,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3568,Z7699,Z3568,Z3568⟩⟩,⟨⟨Z864,Z5007,Z864,Z864⟩,⟨(R u36 Z1833 36),Z5491,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2662,Z6959,Z2662,Z2662⟩,Z3837⟩⟩,⟨⟨⟨Z287,Z4581,Z287,Z287⟩,⟨(R Z1073 u69 69),Z5155,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u57 Z2095 57),Z5772,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7295,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z514,Z4796,Z514,Z514⟩,⟨(R u57 Z1242 57),Z5292,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2284,Z6728,Z2284,Z2284⟩,⟨Z3335,Z7518,Z3335,Z3335⟩⟩,⟨⟨(R Z699 u94 94),Z4910,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1590,Z5405,Z1590,Z1590⟩,⟨Z2489,Z6868,Z2489,Z2489⟩,⟨Z3651,Z7726,Z3651,Z3651⟩⟩,⟨⟨(R u66 Z909 66),Z5029,(R u66 Z909 66),(R u66 Z909 66)⟩,⟨(R (R Z1920 u69 69) u97 97),Z5544,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u36 Z2678 36),Z7011,(R u36 Z2678 36),(R u36 Z2678 36)⟩,Z3884⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4695,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5181,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2190,Z5796,Z2190,Z2190⟩,⟨(R u57 Z2941 57),Z7388,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u28 Z554 28),Z4823,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1341,Z5322,Z1341,Z1341⟩,⟨(R (R Z2344 u110 110) u125 125),Z6779,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3422,Z7564,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z733 71),Z4934,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1712,Z5429,Z1712,Z1712⟩,⟨Z2570,Z6892,Z2570,Z2570⟩,⟨Z3759,Z7789,Z3759,Z3759⟩⟩,⟨⟨(R Z968 u67 67),Z5049,(R Z968 u67 67),(R Z968 u67 67)⟩,⟨(R Z1973 u118 118),Z5708,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2705,Z7034,Z2705,Z2705⟩,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z4255,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,⟨(R u28 Z988 28),Z5084,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u71 Z2018 71),Z5734,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7168,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z365 71),Z4757,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1169 71),Z5216,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2240,Z5830,Z2240,Z2240⟩,⟨(R u57 Z3033 57),Z7443,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z593 u92 92),Z4871,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u32 (R u28 Z1401 28) 32),Z5373,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨Z2423,Z6810,Z2423,Z2423⟩,⟨Z3519,Z7639,Z3519,Z3519⟩⟩,⟨⟨Z795,Z4961,Z795,Z795⟩,⟨(R u36 Z1821 36),Z5477,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2637,Z6927,Z2637,Z2637⟩,⟨Z3823,Z7828,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u66 Z181 66),Z4379,(R u66 Z181 66),(R u66 Z181 66)⟩,⟨(R Z1022 u92 92),Z5138,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z2070,Z5758,Z2070,Z2070⟩,⟨Z2864,Z7265,Z2864,Z2864⟩⟩,⟨⟨Z479,Z4781,Z479,Z479⟩,⟨Z1220,Z5273,Z1220,Z1220⟩,⟨Z2258,Z5858,Z2258,Z2258⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7481,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4890,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,⟨Z1484,Z5391,Z1484,Z1484⟩,⟨(R u46 Z2456 46),Z6853,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3593,Z7705,Z3593,Z3593⟩⟩,⟨⟨Z882,Z5012,Z882,Z882⟩,⟨(R u36 Z1837 36),Z5496,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2666,Z6978,Z2666,Z2666⟩,Z3859⟩⟩,⟨⟨⟨(R u66 Z291 66),Z4615,(R u66 Z291 66),(R u66 Z291 66)⟩,⟨Z1077,Z5163,Z1077,Z1077⟩,⟨Z2136,Z5779,Z2136,Z2136⟩,⟨(R u128 Z2909 128),Z7334,(R u128 Z2909 128),(R u128 Z2909 128)⟩⟩,⟨⟨Z525,Z4803,Z525,Z525⟩,⟨(R u121 Z1274 121),Z5296,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2292 u100 100),Z6739,(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨Z3353,Z7539,Z3353,Z3353⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4915,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R Z1602 u96 96) u127 127),Z5410,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u128 Z2499 128),Z6877,(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3677,Z7731,Z3677,Z3677⟩⟩,⟨⟨Z926,Z5033,Z926,Z926⟩,⟨Z1924,Z5552,Z1924,Z1924⟩,⟨(R u36 Z2682 36),Z7018,(R u36 Z2682 36),(R u36 Z2682 36)⟩,Z3983⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4723,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1129,Z5190,Z1129,Z1129⟩,⟨Z2207,Z5800,Z2207,Z2207⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7392,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u28 Z558 28),Z4852,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1358,Z5330,Z1358,Z1358⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6785,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3428,Z7601,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z742 71),Z4942,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1755,Z5457,Z1755,Z1755⟩,⟨(R (R Z2585 u54 54) u58 58),Z6896,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3776,Z7796,Z3776,Z3776⟩⟩,⟨⟨(R u28 Z972 28),Z5057,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1977,Z5712,Z1977,Z1977⟩,⟨(R Z2715 u100 100),Z7054,(R Z2715 u100 100),(R Z2715 u100 100)⟩,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z4297,(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,⟨Z1002,Z5091,Z1002,Z1002⟩,⟨(R u71 Z2023 71),Z5739,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u63 Z2827 63),Z7194,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u71 Z369 71),Z4761,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1175 71),Z5225,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u36 Z2244 36),Z5838,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u121 Z3048 121),Z7456,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z597 u92 92),Z4876,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u28 Z1409 28),Z5377,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2432,Z6815,Z2432,Z2432⟩,⟨Z3530,Z7655,Z3530,Z3530⟩⟩,⟨⟨(R Z805 u96 96),Z4969,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u36 Z1825 36),Z5482,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2645,Z6933,Z2645,Z2645⟩,⟨Z3827,Z7832,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4407,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1046,Z5146,Z1046,Z1046⟩,⟨(R Z2077 u100 100),Z5763,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R Z2876 u127 127),Z7274,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u66 Z483 66),Z4788,(R u66 Z483 66),(R u66 Z483 66)⟩,⟨(R Z1229 u96 96),Z5278,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u36 Z2262 36),Z5869,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨(R u128 (R u126 Z3302 126) 128),Z7485,(R u128 (R u126 Z3302 126) 128),(R u128 (R u126 Z3302 126) 128)⟩⟩,⟨⟨Z654,Z4895,Z654,Z654⟩,⟨(R (R Z1496 u94 94) u125 125),Z5395,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2463,Z6859,Z2463,Z2463⟩,⟨Z3614,Z7710,Z3614,Z3614⟩⟩,⟨⟨Z901,Z5016,Z901,Z901⟩,⟨Z1879,Z5501,Z1879,Z1879⟩,⟨Z2670,Z6988,Z2670,Z2670⟩,Z3864⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4643,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5170,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2164,Z5784,Z2164,Z2164⟩,⟨(R u128 Z2913 128),Z7341,(R u128 Z2913 128),(R u128 Z2913 128)⟩⟩,⟨⟨(R (R Z543 u67 67) u73 73),Z4807,(R (R Z543 u67 67) u73 73),(R (R Z543 u67 67) u73 73)⟩,⟨(R u28 Z1291 28),Z5310,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u46 Z2297 46),Z6756,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3373,Z7547,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z713 7),Z4921,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5420,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R u57 Z2509 57),Z6883,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3716,Z7772,Z3716,Z3716⟩⟩,⟨⟨Z942,Z5038,Z942,Z942⟩,⟨Z1937,Z5567,Z1937,Z1937⟩,⟨Z2688,Z7024,Z2688,Z2688⟩,Z4043⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4736,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1139 7),Z5199,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2214,Z5812,Z2214,Z2214⟩,⟨(R u121 Z2961 121),Z7408,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u28 Z563 28),Z4857,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1386,Z5335,Z1386,Z1386⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6790,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3456,Z7605,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z749 71),Z4946,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1759 u97 97) u100 100),Z5464,(R (R Z1759 u97 97) u100 100),(R (R Z1759 u97 97) u100 100)⟩,⟨(R (R Z2607 u118 118) u122 122),Z6900,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3783,Z7801,Z3783,Z3783⟩⟩,⟨⟨Z976,Z5066,Z976,Z976⟩,⟨(R u7 Z1987 7),Z5717,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2719,Z7077,Z2719,Z2719⟩,Z4183⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4219,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u28 Z981 28),Z5077,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u7 Z1996 7),Z5725,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7141,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z341 7),Z4745,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1148 7),Z5205,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2224,Z5820,Z2224,Z2224⟩,⟨(R u57 Z3020 57),Z7435,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z576,Z4863,Z576,Z576⟩,⟨(R Z1392 u92 92),Z5365,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2401,Z6798,Z2401,Z2401⟩,⟨Z3489,Z7623,Z3489,Z3489⟩⟩,⟨⟨(R u32 Z774 32),Z4952,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R (R (R Z1813 u67 67) u97 97) u100 100),Z5469,(R (R (R Z1813 u67 67) u97 97) u100 100),(R (R (R Z1813 u67 67) u97 97) u100 100)⟩,⟨Z2613,Z6917,Z2613,Z2613⟩,⟨Z3800,Z7812,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4331,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1012,Z5096,Z1012,Z1012⟩,⟨(R u36 Z2042 36),Z5748,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u63 Z2839 63),Z7220,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z440,Z4766,Z440,Z440⟩,⟨(R u32 Z1197 32),Z5261,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u36 Z2250 36),Z5844,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7463,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z621,Z4881,Z621,Z621⟩,⟨(R u28 Z1418 28),Z5383,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨Z2449,Z6834,Z2449,Z2449⟩,⟨Z3563,Z7683,Z3563,Z3563⟩⟩,⟨⟨(R u1 Z814 1),Z5003,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1830 36),Z5488,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2658,Z6945,Z2658,Z2658⟩,⟨Z3832,Z7846,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z4535,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨Z1064,Z5152,Z1064,Z1064⟩,⟨(R Z2082 u100 100),Z5769,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z2888,Z7289,Z2888,Z2888⟩⟩,⟨⟨Z493,Z4793,Z493,Z493⟩,⟨(R Z1234 u96 96),Z5288,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2278,Z6719,Z2278,Z2278⟩,⟨Z3322,Z7508,Z3322,Z3322⟩⟩,⟨⟨Z680,Z4904,Z680,Z680⟩,⟨(R u63 (R u32 Z1557 32) 63),Z5401,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,⟨(R u128 Z2486 128),Z6865,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3645,Z7717,Z3645,Z3645⟩⟩,⟨⟨(R u66 Z906 66),Z5025,(R u66 Z906 66),(R u66 Z906 66)⟩,⟨Z1905,Z5540,Z1905,Z1905⟩,⟨Z2675,Z7005,Z2675,Z2675⟩,Z3881⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4667,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1108,Z5176,Z1108,Z1108⟩,⟨(R (R Z2187 u110 110) u122 122),Z5792,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u128 Z2924 128),Z7364,(R u128 Z2924 128),(R u128 Z2924 128)⟩⟩,⟨⟨Z551,Z4816,Z551,Z551⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5319,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2336,Z6762,Z2336,Z2336⟩,⟨Z3386,Z7561,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z722 7),Z4931,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1663 1),Z5426,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2538 121),Z6888,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3754,Z7781,Z3754,Z3754⟩⟩,⟨⟨(R (R Z964 u67 67) u81 81),Z5044,(R (R Z964 u67 67) u81 81),(R (R Z964 u67 67) u81 81)⟩,⟨Z1957,Z5581,Z1957,Z1957⟩,⟨Z2699,Z7030,Z2699,Z2699⟩,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4239,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u28 Z985 28),Z5081,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u71 Z2012 71),Z5730,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7158,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z362 71),Z4751,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1163 71),Z5213,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2237,Z5825,Z2237,Z2237⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7440,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z583,Z4868,Z583,Z583⟩,⟨(R u28 Z1398 28),Z5369,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u63 Z2407 63),Z6803,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3503,Z7629,Z3503,Z3503⟩⟩,⟨⟨Z785,Z4958,Z785,Z785⟩,⟨(R (R Z1817 u67 67) u97 97),Z5474,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨Z2632,Z6921,Z2632,Z2632⟩,⟨Z3806,Z7825,Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z141,Z4351,Z141,Z141⟩,⟨Z1019,Z5105,Z1019,Z1019⟩,⟨Z2054,Z5755,Z2054,Z2054⟩,⟨Z2855,Z7258,Z2855,Z2855⟩⟩,⟨⟨Z459,Z4775,Z459,Z459⟩,⟨Z1209,Z5270,Z1209,Z1209⟩,⟨Z2254,Z5850,Z2254,Z2254⟩,⟨(R (R Z3121 u92 92) u122 122),Z7472,(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨Z635,Z4886,Z635,Z635⟩,⟨(R (R Z1470 u30 30) u61 61),Z5387,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2453 u127 127),Z6849,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3585,Z7701,Z3585,Z3585⟩⟩,⟨⟨Z875,Z5008,Z875,Z875⟩,⟨(R u36 Z1834 36),Z5492,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2663,Z6973,Z2663,Z2663⟩,Z3839⟩⟩,⟨⟨⟨Z288,Z4583,Z288,Z288⟩,⟨(R (R Z1074 u69 69) u81 81),Z5157,(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨(R u121 Z2112 121),Z5774,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7302,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z515,Z4797,Z515,Z515⟩,⟨(R u57 Z1248 57),Z5293,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2287,Z6731,Z2287,Z2287⟩,⟨Z3341,Z7519,Z3341,Z3341⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4911,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1591,Z5406,Z1591,Z1591⟩,⟨(R u128 Z2490 128),Z6874,(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3656,Z7727,Z3656,Z3656⟩⟩,⟨⟨(R u66 Z910 66),Z5030,(R u66 Z910 66),(R u66 Z910 66)⟩,⟨(R Z1921 u69 69),Z5546,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2679,Z7012,Z2679,Z2679⟩,Z3885⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4699,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5184,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2194,Z5797,Z2194,Z2194⟩,⟨(R u57 Z2945 57),Z7389,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z555,Z4824,Z555,Z555⟩,⟨(R u28 Z1346 28),Z5323,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6780,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3424,Z7584,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z736 71),Z4935,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u36 Z1723 36),Z5454,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2576,Z6893,Z2576,Z2576⟩,⟨Z3762,Z7791,Z3762,Z3762⟩⟩,⟨⟨(R (R Z969 u67 67) u81 81),Z5051,(R (R Z969 u67 67) u81 81),(R (R Z969 u67 67) u81 81)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5709,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2707,Z7036,Z2707,Z2707⟩,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z4259,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,⟨(R u28 Z990 28),Z5085,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u71 Z2019 71),Z5735,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2771 u125 125),Z7169,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z366 71),Z4758,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1171 71),Z5218,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2241,Z5832,Z2241,Z2241⟩,⟨(R u57 Z3034 57),Z7453,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z594,Z4872,Z594,Z594⟩,⟨(R u32 (R u28 Z1405 28) 32),Z5374,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2428,Z6811,Z2428,Z2428⟩,⟨Z3524,Z7641,Z3524,Z3524⟩⟩,⟨⟨Z797,Z4962,Z797,Z797⟩,⟨(R u36 Z1822 36),Z5478,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2638,Z6929,Z2638,Z2638⟩,⟨Z3824,Z7829,Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z184,Z4387,Z184,Z184⟩,⟨Z1023,Z5140,Z1023,Z1023⟩,⟨Z2071,Z5759,Z2071,Z2071⟩,⟨(R Z2872 u127 127),Z7267,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u66 Z480 66),Z4782,(R u66 Z480 66),(R u66 Z480 66)⟩,⟨Z1221,Z5274,Z1221,Z1221⟩,⟨(R u36 Z2259 36),Z5860,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7482,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z4891,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,⟨Z1487,Z5392,Z1487,Z1487⟩,⟨(R u46 Z2458 46),Z6854,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3594,Z7707,Z3594,Z3594⟩⟩,⟨⟨(R Z885 u2 2),Z5013,(R Z885 u2 2),(R Z885 u2 2)⟩,⟨(R u36 Z1838 36),Z5497,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2667,Z6979,Z2667,Z2667⟩,Z3860⟩⟩,⟨⟨⟨(R u66 Z292 66),Z4623,(R u66 Z292 66),(R u66 Z292 66)⟩,⟨Z1079,Z5165,Z1079,Z1079⟩,⟨(R u46 Z2143 46),Z5780,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z2910,Z7338,Z2910,Z2910⟩⟩,⟨⟨Z529,Z4804,Z529,Z529⟩,⟨(R (R Z1282 u73 73) u81 81),Z5301,(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,⟨(R Z2293 u100 100),Z6744,(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨Z3355,Z7541,Z3355,Z3355⟩⟩,⟨⟨Z705,Z4917,Z705,Z705⟩,⟨(R (R Z1603 u96 96) u127 127),Z5412,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u128 Z2500 128),Z6878,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3696,Z7732,Z3696,Z3696⟩⟩,⟨⟨Z938,Z5034,Z938,Z938⟩,⟨Z1925,Z5557,Z1925,Z1925⟩,⟨(R u36 Z2683 36),Z7019,(R u36 Z2683 36),(R u36 Z2683 36)⟩,Z3991⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4733,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1132 7),Z5193,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2210,Z5802,Z2210,Z2210⟩,⟨(R u121 Z2955 121),Z7396,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u28 Z560 28),Z4853,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1378,Z5332,Z1378,Z1378⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6786,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3430,Z7602,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z745 71),Z4943,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u66 Z1756 66),Z5458,(R u66 Z1756 66),(R u66 Z1756 66)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6897,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3778,Z7798,Z3778,Z3778⟩⟩,⟨⟨Z973,Z5058,Z973,Z973⟩,⟨(R u7 Z1981 7),Z5713,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2716 u100 100),Z7055,(R Z2716 u100 100),(R Z2716 u100 100)⟩,Z4135⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z4299,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,⟨Z1003,Z5092,Z1003,Z1003⟩,⟨Z2024,Z5741,Z2024,Z2024⟩,⟨(R u63 Z2830 63),Z7198,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u71 Z370 71),Z4762,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1182,Z5228,Z1182,Z1182⟩,⟨Z2245,Z5839,Z2245,Z2245⟩,⟨(R u121 Z3058 121),Z7457,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z598 u92 92),Z4877,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u28 Z1410 28),Z5378,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2434,Z6816,Z2434,Z2434⟩,⟨Z3531,Z7656,Z3531,Z3531⟩⟩,⟨⟨(R Z807 u96 96),Z4971,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u36 Z1826 36),Z5483,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2646,Z6937,Z2646,Z2646⟩,⟨Z3828,Z7838,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4411,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1049,Z5148,Z1049,Z1049⟩,⟨(R Z2078 u100 100),Z5764,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R Z2877 u127 127),Z7276,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u66 Z484 66),Z4789,(R u66 Z484 66),(R u66 Z484 66)⟩,⟨(R Z1230 u96 96),Z5283,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2269,Z6713,Z2269,Z2269⟩,⟨(R u128 (R u126 Z3304 126) 128),Z7488,(R u128 (R u126 Z3304 126) 128),(R u128 (R u126 Z3304 126) 128)⟩⟩,⟨⟨Z657,Z4896,Z657,Z657⟩,⟨(R (R Z1497 u94 94) u125 125),Z5397,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u46 Z2469 46),Z6860,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3615,Z7713,Z3615,Z3615⟩⟩,⟨⟨(R u66 Z902 66),Z5017,(R u66 Z902 66),(R u66 Z902 66)⟩,⟨Z1893,Z5503,Z1893,Z1893⟩,⟨Z2671,Z6990,Z2671,Z2671⟩,Z3866⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4651,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5172,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2177,Z5786,Z2177,Z2177⟩,⟨Z2914,Z7342,Z2914,Z2914⟩⟩,⟨⟨(R (R Z545 u67 67) u73 73),Z4808,(R (R Z545 u67 67) u73 73),(R (R Z545 u67 67) u73 73)⟩,⟨(R u28 Z1302 28),Z5313,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2310,Z6757,Z2310,Z2310⟩,⟨Z3375,Z7548,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z714 7),Z4922,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5421,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨(R u57 Z2512 57),Z6884,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3719,Z7777,Z3719,Z3719⟩⟩,⟨⟨Z943,Z5039,Z943,Z943⟩,⟨(R u46 Z1942 46),Z5569,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z2693,Z7026,Z2693,Z2693⟩,Z4051⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4741,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1141 7),Z5200,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2217,Z5814,Z2217,Z2217⟩,⟨(R u121 Z2962 121),Z7409,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z564,Z4859,Z564,Z564⟩,⟨(R Z1388 u92 92),Z5336,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6791,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3469,Z7607,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z751 71),Z4947,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1765,Z5465,Z1765,Z1765⟩,⟨(R (R Z2608 u118 118) u122 122),Z6902,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3784,Z7804,Z3784,Z3784⟩⟩,⟨⟨Z977,Z5067,Z977,Z977⟩,⟨(R u7 Z1990 7),Z5718,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2735,Z7078,Z2735,Z2735⟩,Z4191⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4223,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z982,Z5078,Z982,Z982⟩,⟨(R u7 Z1997 7),Z5727,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2757,Z7147,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z342 7),Z4747,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1149 7),Z5206,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2230,Z5821,Z2230,Z2230⟩,⟨(R u57 Z3021 57),Z7436,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z577,Z4864,Z577,Z577⟩,⟨Z1393,Z5366,Z1393,Z1393⟩,⟨Z2402,Z6799,Z2402,Z2402⟩,⟨Z3498,Z7625,Z3498,Z3498⟩⟩,⟨⟨(R u32 Z775 32),Z4955,(R u32 Z775 32),(R u32 Z775 32)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u100 100),Z5470,(R (R (R Z1814 u67 67) u97 97) u100 100),(R (R (R Z1814 u67 67) u97 97) u100 100)⟩,⟨Z2619,Z6918,Z2619,Z2619⟩,⟨Z3801,Z7813,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4335,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1015,Z5098,Z1015,Z1015⟩,⟨Z2044,Z5750,Z2044,Z2044⟩,⟨Z2848,Z7223,Z2848,Z2848⟩⟩,⟨⟨Z452,Z4768,Z452,Z452⟩,⟨(R u32 Z1200 32),Z5266,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u36 Z2251 36),Z5845,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R u128 Z3103 128),Z7466,(R u128 Z3103 128),(R u128 Z3103 128)⟩⟩,⟨⟨Z625,Z4883,Z625,Z625⟩,⟨Z1447,Z5384,Z1447,Z1447⟩,⟨(R Z2450 u127 127),Z6835,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3564,Z7697,Z3564,Z3564⟩⟩,⟨⟨(R u1 Z817 1),Z5005,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1831 36),Z5489,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2660,Z6955,Z2660,Z2660⟩,⟨Z3833,Z7848,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u66 Z285 66),Z4547,(R u66 Z285 66),(R u66 Z285 66)⟩,⟨(R (R Z1070 u69 69) u81 81),Z5153,(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨Z2083,Z5770,Z2083,Z2083⟩,⟨Z2897,Z7293,Z2897,Z2897⟩⟩,⟨⟨Z500,Z4794,Z500,Z500⟩,⟨Z1235,Z5289,Z1235,Z1235⟩,⟨Z2280,Z6720,Z2280,Z2280⟩,⟨Z3326,Z7510,Z3326,Z3326⟩⟩,⟨⟨Z683,Z4905,Z683,Z683⟩,⟨(R u63 (R u32 Z1560 32) 63),Z5403,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,⟨Z2487,Z6866,Z2487,Z2487⟩,⟨Z3647,Z7723,Z3647,Z3647⟩⟩,⟨⟨(R u66 Z907 66),Z5026,(R u66 Z907 66),(R u66 Z907 66)⟩,⟨Z1911,Z5542,Z1911,Z1911⟩,⟨(R u36 Z2676 36),Z7006,(R u36 Z2676 36),(R u36 Z2676 36)⟩,Z3882⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4675,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1114,Z5178,Z1114,Z1114⟩,⟨(R (R Z2188 u110 110) u122 122),Z5793,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R Z2927 u118 118),Z7366,(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨(R u28 Z552 28),Z4817,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R (R Z1339 u94 94) u122 122),Z5320,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2339,Z6764,Z2339,Z2339⟩,⟨Z3388,Z7562,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z723 7),Z4932,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1666 1),Z5427,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2544 121),Z6889,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3756,Z7787,Z3756,Z3756⟩⟩,⟨⟨(R (R Z966 u67 67) u81 81),Z5045,(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,⟨(R (R Z1971 u110 110) u118 118),Z5582,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2701,Z7031,Z2701,Z2701⟩,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z4243,(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,⟨Z986,Z5082,Z986,Z986⟩,⟨(R u71 Z2013 71),Z5732,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7163,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z363 71),Z4752,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1165 71),Z5214,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2238,Z5826,Z2238,Z2238⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7441,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z587,Z4869,Z587,Z587⟩,⟨(R u32 (R u28 Z1399 28) 32),Z5370,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R u63 Z2413 63),Z6804,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3505,Z7630,Z3505,Z3505⟩⟩,⟨⟨Z788,Z4959,Z788,Z788⟩,⟨(R u36 Z1819 36),Z5475,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2634,Z6923,Z2634,Z2634⟩,⟨Z3808,Z7826,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4359,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R Z1020 u92 92),Z5108,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2058,Z5756,Z2058,Z2058⟩,⟨Z2858,Z7261,Z2858,Z2858⟩⟩,⟨⟨(R u66 Z477 66),Z4776,(R u66 Z477 66),(R u66 Z477 66)⟩,⟨Z1212,Z5271,Z1212,Z1212⟩,⟨(R u36 Z2256 36),Z5854,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u63 Z3231 63),Z7473,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z641,Z4887,Z641,Z641⟩,⟨(R (R Z1471 u30 30) u61 61),Z5388,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2454,Z6851,Z2454,Z2454⟩,⟨Z3589,Z7702,Z3589,Z3589⟩⟩,⟨⟨Z877,Z5009,Z877,Z877⟩,⟨(R u36 Z1835 36),Z5494,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2664,Z6975,Z2664,Z2664⟩,Z3854⟩⟩,⟨⟨⟨Z289,Z4603,Z289,Z289⟩,⟨(R (R Z1075 u69 69) u81 81),Z5158,(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,⟨(R u121 Z2115 121),Z5776,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z2903 u64 64),Z7328,(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨Z518,Z4799,Z518,Z518⟩,⟨(R u121 Z1265 121),Z5294,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2289 u100 100),Z6732,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3351,Z7520,Z3351,Z3351⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4913,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R Z1600 u96 96),Z5408,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u128 Z2497 128),Z6875,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3663,Z7728,Z3663,Z3663⟩⟩,⟨⟨(R Z912 u81 81),Z5031,(R Z912 u81 81),(R Z912 u81 81)⟩,⟨(R (R Z1922 u69 69) u97 97),Z5548,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u36 Z2680 36),Z7014,(R u36 Z2680 36),(R u36 Z2680 36)⟩,Z3886⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4703,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5185,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2196,Z5798,Z2196,Z2196⟩,⟨(R u57 Z2946 57),Z7390,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u28 Z556 28),Z4849,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u28 Z1347 28),Z5324,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6782,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3425,Z7586,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z739 71),Z4937,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u36 Z1724 36),Z5455,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6894,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3763,Z7792,Z3763,Z3763⟩⟩,⟨⟨Z970,Z5052,Z970,Z970⟩,⟨(R (R Z1975 u110 110) u118 118),Z5710,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2710,Z7044,Z2710,Z2710⟩,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z4283,(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,⟨Z997,Z5086,Z997,Z997⟩,⟨(R u71 Z2021 71),Z5736,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2825,Z7171,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z367 71),Z4759,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1172 71),Z5219,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2242,Z5833,Z2242,Z2242⟩,⟨(R u121 Z3046 121),Z7454,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z595 u92 92),Z4873,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u32 (R u28 Z1406 28) 32),Z5375,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨Z2429,Z6813,Z2429,Z2429⟩,⟨Z3527,Z7642,Z3527,Z3527⟩⟩,⟨⟨Z799,Z4963,Z799,Z799⟩,⟨(R u36 Z1823 36),Z5479,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2642,Z6931,Z2642,Z2642⟩,⟨Z3825,Z7830,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u100 100),Z4391,(R (R Z192 u67 67) u100 100),(R (R Z192 u67 67) u100 100)⟩,⟨Z1032,Z5141,Z1032,Z1032⟩,⟨Z2072,Z5761,Z2072,Z2072⟩,⟨(R Z2873 u127 127),Z7270,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u66 Z481 66),Z4784,(R u66 Z481 66),(R u66 Z481 66)⟩,⟨Z1224,Z5275,Z1224,Z1224⟩,⟨(R u36 Z2260 36),Z5864,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7483,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z652,Z4892,Z652,Z652⟩,⟨Z1490,Z5393,Z1490,Z1490⟩,⟨Z2459,Z6856,Z2459,Z2459⟩,⟨Z3596,Z7708,Z3596,Z3596⟩⟩,⟨⟨(R Z887 u2 2),Z5014,(R Z887 u2 2),(R Z887 u2 2)⟩,⟨(R u36 Z1842 36),Z5499,(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨Z2668,Z6980,Z2668,Z2668⟩,Z3861⟩⟩,⟨⟨⟨Z293,Z4631,Z293,Z293⟩,⟨Z1082,Z5166,Z1082,Z1082⟩,⟨(R u46 Z2154 46),Z5781,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z2911,Z7339,Z2911,Z2911⟩⟩,⟨⟨(R (R Z540 u67 67) u73 73),Z4805,(R (R Z540 u67 67) u73 73),(R (R Z540 u67 67) u73 73)⟩,⟨Z1288,Z5305,Z1288,Z1288⟩,⟨(R Z2294 u100 100),Z6749,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3357,Z7542,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z707 7),Z4918,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1604 u96 96) u127 127),Z5413,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R Z2502 u110 110),Z6879,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3708,Z7769,Z3708,Z3708⟩⟩,⟨⟨Z940,Z5036,Z940,Z940⟩,⟨Z1928,Z5564,Z1928,Z1928⟩,⟨(R u36 Z2685 36),Z7021,(R u36 Z2685 36),(R u36 Z2685 36)⟩,Z4031⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z4734,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u7 Z1135 7),Z5197,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2212,Z5805,Z2212,Z2212⟩,⟨(R u121 Z2956 121),Z7398,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z561,Z4854,Z561,Z561⟩,⟨Z1379,Z5333,Z1379,Z1379⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6788,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3443,Z7603,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z746 71),Z4944,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u66 Z1757 66),Z5460,(R u66 Z1757 66),(R u66 Z1757 66)⟩,⟨Z2589,Z6898,Z2589,Z2589⟩,⟨Z3780,Z7799,Z3780,Z3780⟩⟩,⟨⟨Z974,Z5063,Z974,Z974⟩,⟨(R u7 Z1984 7),Z5714,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2717 u100 100),Z7068,(R Z2717 u100 100),(R Z2717 u100 100)⟩,Z4163⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z4303,(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,⟨Z1006,Z5093,Z1006,Z1006⟩,⟨Z2030,Z5743,Z2030,Z2030⟩,⟨(R u63 Z2833 63),Z7199,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨Z386,Z4763,Z386,Z386⟩,⟨(R u32 Z1191 32),Z5233,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u36 Z2247 36),Z5840,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u121 Z3059 121),Z7458,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z599,Z4878,Z599,Z599⟩,⟨(R u32 (R u28 Z1411 28) 32),Z5379,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨Z2438,Z6818,Z2438,Z2438⟩,⟨Z3533,Z7657,Z3533,Z3533⟩⟩,⟨⟨(R Z808 u96 96),Z4972,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u36 Z1827 36),Z5484,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2647,Z6939,Z2647,Z2647⟩,⟨Z3829,Z7843,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4415,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1051,Z5149,Z1051,Z1051⟩,⟨(R Z2079 u100 100),Z5765,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z2878,Z7277,Z2878,Z2878⟩⟩,⟨⟨Z485,Z4790,Z485,Z485⟩,⟨Z1231,Z5285,Z1231,Z1231⟩,⟨Z2271,Z6715,Z2271,Z2271⟩,⟨(R u128 (R (R Z3315 u96 96) u127 127) 128),Z7490,(R u128 (R (R Z3315 u96 96) u127 127) 128),(R u128 (R (R Z3315 u96 96) u127 127) 128)⟩⟩,⟨⟨Z663,Z4898,Z663,Z663⟩,⟨(R (R Z1498 u94 94) u125 125),Z5398,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2472,Z6861,Z2472,Z2472⟩,⟨Z3616,Z7714,Z3616,Z3616⟩⟩,⟨⟨Z903,Z5018,Z903,Z903⟩,⟨Z1895,Z5504,Z1895,Z1895⟩,⟨(R u36 Z2672 36),Z6991,(R u36 Z2672 36),(R u36 Z2672 36)⟩,Z3868⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4655,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5173,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z2183 u110 110) u122 122),Z5789,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u128 Z2921 128),Z7348,(R u128 Z2921 128),(R u128 Z2921 128)⟩⟩,⟨⟨Z546,Z4809,Z546,Z546⟩,⟨(R (R Z1313 u30 30) u58 58),Z5316,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2321 u61 61),Z6759,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3382,Z7551,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z716 7),Z4926,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u32 Z1614 32),Z5422,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u57 Z2516 57),Z6885,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3722,Z7778,Z3722,Z3722⟩⟩,⟨⟨Z948,Z5040,Z948,Z948⟩,⟨(R Z1947 u54 54),Z5570,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨Z2694,Z7027,Z2694,Z2694⟩,Z4059⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4742,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1143 7),Z5201,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2220,Z5817,Z2220,Z2220⟩,⟨(R u121 Z2963 121),Z7418,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u28 Z565 28),Z4860,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R Z1389 u92 92),Z5338,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6793,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3470,Z7613,Z3470,Z3470⟩⟩,⟨⟨Z754,Z4948,Z754,Z754⟩,⟨(R u36 Z1773 36),Z5466,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R Z2610 u122 122),Z6905,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3786,Z7808,Z3786,Z3786⟩⟩,⟨⟨(R u28 Z978 28),Z5071,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u7 Z1992 7),Z5720,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7092,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4195⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4227,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z983,Z5079,Z983,Z983⟩,⟨(R u71 Z2007 71),Z5728,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2761,Z7150,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z343 7),Z4748,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1158 71),Z5208,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2233,Z5823,Z2233,Z2233⟩,⟨(R u57 Z3022 57),Z7437,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z579,Z4865,Z579,Z579⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5367,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R u63 Z2404 63),Z6801,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3500,Z7626,Z3500,Z3500⟩⟩,⟨⟨(R u32 Z777 32),Z4956,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u100 100),Z5471,(R (R (R Z1815 u67 67) u97 97) u100 100),(R (R (R Z1815 u67 67) u97 97) u100 100)⟩,⟨Z2620,Z6919,Z2620,Z2620⟩,⟨Z3803,Z7823,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4339,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1017 u92 92),Z5099,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u36 Z2047 36),Z5753,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2852,Z7239,Z2852,Z2852⟩⟩,⟨⟨Z453,Z4769,Z453,Z453⟩,⟨(R u32 Z1202 32),Z5268,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2252,Z5847,Z2252,Z2252⟩,⟨Z3105,Z7469,Z3105,Z3105⟩⟩,⟨⟨Z628,Z4884,Z628,Z628⟩,⟨Z1461,Z5385,Z1461,Z1461⟩,⟨(R Z2451 u127 127),Z6837,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3566,Z7698,Z3566,Z3566⟩⟩,⟨⟨(R u1 Z823 1),Z5006,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1832 36),Z5490,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2661,Z6957,Z2661,Z2661⟩,⟨Z3835,Z7852,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u66 Z286 66),Z4571,(R u66 Z286 66),(R u66 Z286 66)⟩,⟨(R (R Z1072 u69 69) u81 81),Z5154,(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨(R u57 Z2086 57),Z5771,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z2899 u54 54) u64 64),Z7294,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z503,Z4795,Z503,Z503⟩,⟨(R u57 Z1239 57),Z5290,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2281,Z6727,Z2281,Z2281⟩,⟨Z3328,Z7517,Z3328,Z3328⟩⟩,⟨⟨Z689,Z4906,Z689,Z689⟩,⟨(R u63 Z1566 63),Z5404,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u128 Z2488 128),Z6867,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3649,Z7724,Z3649,Z3649⟩⟩,⟨⟨Z908,Z5027,Z908,Z908⟩,⟨(R (R Z1919 u69 69) u97 97),Z5543,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2677,Z7008,Z2677,Z2677⟩,Z3883⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4687,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1123 u94 94),Z5180,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2189,Z5794,Z2189,Z2189⟩,⟨(R u57 Z2939 57),Z7373,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z553,Z4819,Z553,Z553⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5321,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6775,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3390,Z7563,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z725 7),Z4933,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1672 1),Z5428,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2560,Z6890,Z2560,Z2560⟩,⟨Z3757,Z7788,Z3757,Z3757⟩⟩,⟨⟨(R (R Z967 u67 67) u81 81),Z5047,(R (R Z967 u67 67) u81 81),(R (R Z967 u67 67) u81 81)⟩,⟨(R Z1972 u110 110),Z5584,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2703,Z7033,Z2703,Z2703⟩,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z4247,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,⟨(R u28 Z987 28),Z5083,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u71 Z2016 71),Z5733,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7167,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z364 71),Z4753,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1167 71),Z5215,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2239,Z5829,Z2239,Z2239⟩,⟨(R u57 Z3032 57),Z7442,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z590,Z4870,Z590,Z590⟩,⟨(R u32 (R u28 Z1400 28) 32),Z5371,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨(R u63 Z2420 63),Z6807,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3506,Z7631,Z3506,Z3506⟩⟩,⟨⟨Z791,Z4960,Z791,Z791⟩,⟨(R u36 Z1820 36),Z5476,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2635,Z6926,Z2635,Z2635⟩,⟨Z3809,Z7827,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R Z162 u2 2),Z4363,(R Z162 u2 2),(R Z162 u2 2)⟩,⟨(R Z1021 u92 92),Z5113,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z2059,Z5757,Z2059,Z2059⟩,⟨Z2863,Z7262,Z2863,Z2863⟩⟩,⟨⟨Z478,Z4777,Z478,Z478⟩,⟨Z1215,Z5272,Z1215,Z1215⟩,⟨(R u36 Z2257 36),Z5855,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7479,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z646 u69 69) u73 73),Z4889,(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5390,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u46 Z2455 46),Z6852,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3591,Z7703,Z3591,Z3591⟩⟩,⟨⟨Z879,Z5010,Z879,Z879⟩,⟨(R u36 Z1836 36),Z5495,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2665,Z6976,Z2665,Z2665⟩,Z3858⟩⟩,⟨⟨⟨(R u66 Z290 66),Z4611,(R u66 Z290 66),(R u66 Z290 66)⟩,⟨Z1076,Z5160,Z1076,Z1076⟩,⟨(R u121 Z2121 121),Z5777,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7332,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z519,Z4802,Z519,Z519⟩,⟨(R u121 Z1268 121),Z5295,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2290 u100 100),Z6733,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3352,Z7535,Z3352,Z3352⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4914,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R Z1601 u96 96) u127 127),Z5409,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2498,Z6876,Z2498,Z2498⟩,⟨Z3672,Z7729,Z3672,Z3672⟩⟩,⟨⟨Z917,Z5032,Z917,Z917⟩,⟨(R (R Z1923 u69 69) u97 97),Z5549,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2681,Z7016,Z2681,Z2681⟩,Z3979⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4715,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5188,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2198,Z5799,Z2198,Z2198⟩,⟨(R u57 Z2947 57),Z7391,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z557,Z4850,Z557,Z557⟩,⟨(R u28 Z1349 28),Z5325,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6784,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3427,Z7598,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z740 71),Z4941,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u36 Z1726 36),Z5456,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6895,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3775,Z7793,Z3775,Z3775⟩⟩,⟨⟨Z971,Z5054,Z971,Z971⟩,⟨(R (R Z1976 u110 110) u118 118),Z5711,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R Z2713 u100 100),Z7049,(R Z2713 u100 100),(R Z2713 u100 100)⟩,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z4295,(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,⟨Z1000,Z5088,Z1000,Z1000⟩,⟨(R u71 Z2022 71),Z5738,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2826,Z7193,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z368 71),Z4760,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1174 71),Z5220,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2243,Z5835,Z2243,Z2243⟩,⟨(R u121 Z3047 121),Z7455,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z596 u92 92),Z4874,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u32 (R u28 Z1407 28) 32),Z5376,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨Z2431,Z6814,Z2431,Z2431⟩,⟨Z3528,Z7654,Z3528,Z3528⟩⟩,⟨⟨Z802,Z4964,Z802,Z802⟩,⟨(R u36 Z1824 36),Z5481,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2643,Z6932,Z2643,Z2643⟩,⟨Z3826,Z7831,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4403,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1044,Z5142,Z1044,Z1044⟩,⟨Z2076,Z5762,Z2076,Z2076⟩,⟨(R Z2875 u127 127),Z7273,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z482,Z4785,Z482,Z482⟩,⟨Z1227,Z5277,Z1227,Z1227⟩,⟨Z2261,Z5866,Z2261,Z2261⟩,⟨(R u128 (R u126 Z3301 126) 128),Z7484,(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨Z653,Z4894,Z653,Z653⟩,⟨(R (R Z1495 u94 94) u125 125),Z5394,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2461,Z6858,Z2461,Z2461⟩,⟨Z3613,Z7709,Z3613,Z3613⟩⟩,⟨⟨(R Z888 u2 2),Z5015,(R Z888 u2 2),(R Z888 u2 2)⟩,⟨Z1871,Z5500,Z1871,Z1871⟩,⟨(R u36 Z2669 36),Z6981,(R u36 Z2669 36),(R u36 Z2669 36)⟩,Z3862⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4639,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1088,Z5169,Z1088,Z1088⟩,⟨(R Z2160 u58 58),Z5783,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u128 Z2912 128),Z7340,(R u128 Z2912 128),(R u128 Z2912 128)⟩⟩,⟨⟨(R (R Z541 u67 67) u73 73),Z4806,(R (R Z541 u67 67) u73 73),(R (R Z541 u67 67) u73 73)⟩,⟨(R u28 Z1290 28),Z5308,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2295,Z6755,Z2295,Z2295⟩,⟨Z3372,Z7544,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z710 7),Z4919,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1605 u127 127),Z5415,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2507,Z6880,Z2507,Z2507⟩,⟨Z3713,Z7771,Z3713,Z3713⟩⟩,⟨⟨Z941,Z5037,Z941,Z941⟩,⟨Z1931,Z5566,Z1931,Z1931⟩,⟨(R u36 Z2686 36),Z7022,(R u36 Z2686 36),(R u36 Z2686 36)⟩,Z4039⟩⟩,⟨⟨⟨Z334,Z4735,Z334,Z334⟩,⟨(R u7 Z1137 7),Z5198,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2213,Z5809,Z2213,Z2213⟩,⟨(R u121 Z2957 121),Z7400,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u28 Z562 28),Z4856,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1384,Z5334,Z1384,Z1384⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6789,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3452,Z7604,Z3452,Z3452⟩⟩,⟨⟨(R u71 Z748 71),Z4945,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u66 Z1758 66),Z5462,(R u66 Z1758 66),(R u66 Z1758 66)⟩,⟨Z2602,Z6899,Z2602,Z2602⟩,⟨Z3782,Z7800,Z3782,Z3782⟩⟩,⟨⟨(R u28 Z975 28),Z5065,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u7 Z1986 7),Z5715,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2718 u100 100),Z7069,(R Z2718 u100 100),(R Z2718 u100 100)⟩,Z4171⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z4307,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,⟨Z1008,Z5094,Z1008,Z1008⟩,⟨(R u36 Z2036 36),Z5745,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u63 Z2834 63),Z7200,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u1 Z389 1),Z4764,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1193 32),Z5258,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2248,Z5841,Z2248,Z2248⟩,⟨(R u121 Z3060 121),Z7460,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z609,Z4879,Z609,Z609⟩,⟨(R u32 (R u28 Z1412 28) 32),Z5380,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨Z2440,Z6831,Z2440,Z2440⟩,⟨Z3534,Z7659,Z3534,Z3534⟩⟩,⟨⟨(R Z809 u96 96),Z4976,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u36 Z1828 36),Z5485,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2649,Z6940,Z2649,Z2649⟩,⟨Z3830,Z7844,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z247,Z4523,Z247,Z247⟩,⟨Z1053,Z5150,Z1053,Z1053⟩,⟨Z2080,Z5766,Z2080,Z2080⟩,⟨Z2884,Z7283,Z2884,Z2884⟩⟩,⟨⟨(R u66 Z486 66),Z4791,(R u66 Z486 66),(R u66 Z486 66)⟩,⟨(R Z1232 u96 96),Z5286,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2272,Z6716,Z2272,Z2272⟩,⟨Z3318,Z7498,Z3318,Z3318⟩⟩,⟨⟨(R Z673 u30 30),Z4899,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1553,Z5399,Z1553,Z1553⟩,⟨(R Z2479 u64 64),Z6862,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3619,Z7715,Z3619,Z3619⟩⟩,⟨⟨(R u66 Z904 66),Z5019,(R u66 Z904 66),(R u66 Z904 66)⟩,⟨Z1899,Z5506,Z1899,Z1899⟩,⟨Z2673,Z7003,Z2673,Z2673⟩,Z3875⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4659,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5174,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z2185 u110 110) u122 122),Z5790,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R u128 Z2922 128),Z7349,(R u128 Z2922 128),(R u128 Z2922 128)⟩⟩,⟨⟨Z547,Z4810,Z547,Z547⟩,⟨Z1322,Z5317,Z1322,Z1322⟩,⟨Z2332,Z6760,Z2332,Z2332⟩,⟨Z3384,Z7557,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z719 7),Z4929,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5424,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R u57 Z2518 57),Z6886,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3733,Z7779,Z3733,Z3733⟩⟩,⟨⟨Z950,Z5042,Z950,Z950⟩,⟨Z1951,Z5575,Z1951,Z1951⟩,⟨Z2696,Z7028,Z2696,Z2696⟩,Z4063⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4743,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1145 7),Z5202,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2222,Z5818,Z2222,Z2222⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7419,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u28 Z566 28),Z4861,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R Z1390 u92 92),Z5363,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6794,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3471,Z7614,Z3471,Z3471⟩⟩,⟨⟨Z758,Z4949,Z758,Z758⟩,⟨Z1791,Z5467,Z1791,Z1791⟩,⟨(R (R Z2611 u118 118) u122 122),Z6911,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3787,Z7809,Z3787,Z3787⟩⟩,⟨⟨(R u28 Z979 28),Z5073,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u7 Z1993 7),Z5721,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7093,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4199⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37836 ok37836)
