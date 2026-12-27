import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s34471 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3277119) (lf 155653) (lf 155653)) (node (lf 11879637157) (lf 9150638986443679940632) (lf 11879637157) (lf 11879637157)) (node (lf 14430101705) (lf 119855223881792) (lf 14430101705) (lf 14430101705)) (node (lf 1612353545167495266) (lf 1103512763743715396) (lf 1612353545167495266) (lf 1612353545167495266))) (node (node (lf 112711552966797) (lf 3359091) (lf 112711552966797) (lf 112711552966797)) (node (lf 8707709976289488486540) (lf 1008900882987483180) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130305886822541) (lf 9150593983432754987092) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826438324327) (lf 7674755338759085572108) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14295670941) (lf 1080966172666970123) (lf 14295670941) (lf 14295670941)) (node (lf 12148170917) (lf 9150666023434607001652) (lf 12148170917) (lf 12148170917)) (node (lf 14698602707) (lf 1130507969201946632) (lf 14698602707) (lf 14698602707)) (node (lf 7986798647) (lf 7453250308979743342630) (lf 7986798647) (lf 7986798647))) (node (node (lf 1548445) (lf 136347898544139) (lf 1548445) (lf 1548445)) (node (lf 12685107357) (lf 1116994970222854202) (lf 12685107357) (lf 12685107357)) (node (lf 14832853205) (lf 1130517866685792292) (lf 14832853205) (lf 14832853205)) (node (lf 3326221) (lf 8781587038866296668234) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597587) (lf 3178833) (lf 1597587) (lf 1597587)) (node (lf 1450121) (lf 1116978477548437532) (lf 1450121) (lf 1450121)) (node (lf 14027399365) (lf 1117021358502264896) (lf 14027399365) (lf 14027399365)) (node (lf 1974503) (lf 7010438362724686807048) (lf 1974503) (lf 1974503))) (node (node (lf 81605370723245044590002182) (lf 900803497686532120) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819243183) (lf 9150404814656219037748) (lf 12819243183) (lf 12819243183)) (node (lf 14966989007) (lf 9150666042126304673878) (lf 14966989007) (lf 14966989007)) (node (lf 1080995317645164718) (lf 7010591492808599076886) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 118209782161559) (lf 136347495432203) (lf 118209782161559) (lf 118209782161559)) (node (lf 135802505339063) (lf 954863182198341686) (lf 135802505339063) (lf 135802505339063)) (node (lf 1761367) (lf 1130496974353940492) (lf 1761367) (lf 1761367)) (node (lf 2056429) (lf 999890383050309670) (lf 2056429) (lf 2056429))) (node (node (lf 10470228112) (lf 7379508360984463310872) (lf 10470228112) (lf 10470228112)) (node (lf 96114251522628260181950494) (lf 981886981804605498) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 69825364451407) (lf 1130534359494672422) (lf 69825364451407) (lf 69825364451407)) (lf 3277083))) (node (node (node (lf 13221601413) (lf 3359067) (lf 13221601413) (lf 13221601413)) (node (lf 129204361715875) (lf 7379535393577343860780) (lf 129204361715875) (lf 129204361715875)) (node (lf 99740291233317385788735498) (lf 9150548940839411433544) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1630363545429098570) (lf 855758701897170952) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1187981) (lf 963864887586111532) (lf 1187981) (lf 1187981)) (node (lf 11216124826914795126800) (lf 98964502741044) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 101553310987325458780586000) (lf 1053965466563592288) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 811091) (lf 7453250302382673575962) (lf 811091) (lf 811091))) (node (node (lf 1253513) (lf 1117010364661170262) (lf 1253513) (lf 1253513)) (node (lf 66524816023607) (lf 8855355989767643299894) (lf 66524816023607) (lf 66524816023607)) (node (lf 66526963769431) (lf 1103483073842315286) (lf 66526963769431) (lf 66526963769431)) (node (lf 1040481) (lf 7453313364872084783152) (lf 1040481) (lf 1040481))) (node (node (lf 12013887651) (lf 963853888912883736) (lf 12013887651) (lf 12013887651)) (node (lf 14161584323) (lf 1080973869248479296) (lf 14161584323) (lf 14161584323)) (node (lf 1843297) (lf 1103492971191943216) (lf 1843297) (lf 1843297)) (lf 3195179))) (node (node (node (lf 221195) (lf 3539301) (lf 221195) (lf 221195)) (node (lf 97318390292645) (lf 7822320301741961707564) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921869) (lf 1080973870188331080) (lf 44535388921869) (lf 44535388921869)) (node (lf 9224444022773874507946) (lf 747674509863337996) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 1728659) (lf 1080962874132037643) (lf 1728659) (lf 1728659)) (node (lf 12550840499) (lf 8855401024664405458996) (lf 12550840499) (lf 12550840499)) (node (lf 8855446076609906966728) (lf 1117024657439916144) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1859795) (lf 7453277329477995986980) (lf 1859795) (lf 1859795))) (node (node (lf 837755303000948874) (lf 1053967664244621323) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1116994424628740248) (lf 1026920779055136822) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1794139) (lf 1103492969715548186) (lf 1794139) (lf 1794139)) (node (lf 3293443) (lf 7674755362948341383224) (lf 3293443) (lf 3293443))) (node (node (lf 12148056197) (lf 8855392002071987912728) (lf 12148056197) (lf 12148056197)) (node (lf 117111747289283) (lf 1117009263874179136) (lf 117111747289283) (lf 117111747289283)) (node (lf 15772475619) (lf 1130525564609478712) (lf 15772475619) (lf 15772475619)) (lf 3424565)))) (node (node (node (node (lf 286739) (lf 3547567) (lf 286739) (lf 286739)) (node (lf 11879637129) (lf 774704906270769180) (lf 11879637129) (lf 11879637129)) (node (lf 117661570236610) (lf 1080987063388209216) (lf 117661570236610) (lf 117661570236610)) (node (lf 16040911015) (lf 138002265997386) (lf 16040911015) (lf 16040911015))) (node (node (lf 7527046286980976582794) (lf 3252619) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3288719403) (lf 9150666019036560490540) (lf 3288719403) (lf 3288719403)) (node (lf 8707854109071898132620) (lf 8855473099850629562452) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 110620845065368920025317422) (lf 999876089399148556) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 954862087519273106) (lf 112155286831115) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 9002857885867424759972) (lf 7379535399074901999670) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14698569875) (lf 1103496267042521096) (lf 14698569875) (lf 14698569875)) (node (lf 16712130743) (lf 7231952430489609371686) (lf 16712130743) (lf 16712130743))) (node (node (lf 12684861581) (lf 9150287705672744402968) (lf 12684861581) (lf 12684861581)) (node (lf 851282596235411612) (lf 8043699252721969889338) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 15101305037) (lf 1130496976098770982) (lf 15101305037) (lf 15101305037)) (node (lf 3260687) (lf 1071978764487606360) (lf 3260687) (lf 3260687)))) (node (node (node (lf 872488965) (lf 3375445) (lf 872488965) (lf 872488965)) (node (lf 32438747504683) (lf 1080949680932519964) (lf 32438747504683) (lf 32438747504683)) (node (lf 14027399305) (lf 136347898544192) (lf 14027399305) (lf 14027399305)) (node (lf 16712081637) (lf 693629115311538184) (lf 16712081637) (lf 16712081637))) (node (node (lf 1433739) (lf 1080947482781679640) (lf 1433739) (lf 1433739)) (node (lf 16040452267) (lf 9150422829054728552500) (lf 16040452267) (lf 16040452267)) (node (lf 16040714443) (lf 8634112174264247173210) (lf 16040714443) (lf 16040714443)) (node (lf 62129856716849) (lf 855766398478565398) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 963870386017198226) (lf 1026932871938015243) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 135802505322647) (lf 1026920777310011446) (lf 135802505322647) (lf 135802505322647)) (node (lf 12618104422856315822102) (lf 1103489670241091596) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 2007261) (lf 7231979454286396899370) (lf 2007261) (lf 2007261))) (node (node (lf 15033630864) (lf 810731504266543128) (lf 15033630864) (lf 15033630864)) (node (lf 12819316910) (lf 1026922978078392378) (lf 12819316910) (lf 12819316910)) (node (lf 105785658228184424664121374) (lf 1103489672254357546) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3440925))) (node (node (node (lf 73735) (lf 3539291) (lf 73735) (lf 73735)) (node (lf 8633859947400709554314) (lf 9150422824656682041388) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 120410282221763) (lf 9150566955237920948296) (lf 120410282221763) (lf 120410282221763)) (node (lf 13355938164155175485482) (lf 909801897425715208) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 11879456905) (lf 1053936880133685292) (lf 11879456905) (lf 11879456905)) (node (lf 132503030849709) (lf 8265042163909842763828) (lf 132503030849709) (lf 132503030849709)) (node (lf 123709085573325) (lf 1035953267077333092) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023669) (lf 828746999737548826) (lf 2023669) (lf 2023669))) (node (node (lf 1269787) (lf 1053962166686400523) (lf 1269787) (lf 1269787)) (node (lf 66524279119897) (lf 9150539923744552026166) (lf 66524279119897) (lf 66524279119897)) (node (lf 66526426882073) (lf 1130514567211335702) (lf 66526426882073) (lf 66526426882073)) (node (lf 991297) (lf 7674755358550294872112) (lf 991297) (lf 991297))) (node (node (lf 55528894275619) (lf 1053925882802470936) (lf 55528894275619) (lf 55528894275619)) (node (lf 1859779) (lf 963882476215304256) (lf 1859779) (lf 1859779)) (node (lf 15101321425) (lf 134701986283568) (lf 15101321425) (lf 15101321425)) (lf 3375405))) (node (node (node (lf 1269899) (lf 3359083) (lf 1269899) (lf 1269899)) (node (lf 103915460059301) (lf 900814491930394668) (lf 103915460059301) (lf 103915460059301)) (node (lf 1495239061920104460) (lf 981896877409255500) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 15906726061) (lf 7453277316283856453644) (lf 15906726061) (lf 15906726061))) (node (node (lf 12147957907) (lf 837769595577647158) (lf 12147957907) (lf 12147957907)) (node (lf 12282388643) (lf 9150566944242804670516) (lf 12282388643) (lf 12282388643)) (node (lf 8855446076609906933904) (lf 1130485978969063432) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2040053) (lf 7231979450987862016036) (lf 2040053) (lf 2040053))) (node (node (lf 1286173) (lf 1053968763756265479) (lf 1286173) (lf 1286173)) (node (lf 1414164371814629402) (lf 9150666024534118629430) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1558297154224209946) (lf 137999044771866) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3547567) (lf 999900278654959672) (lf 3547567) (lf 3547567))) (node (node (lf 8412526040113556504708) (lf 8265105198911463276568) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840344261) (lf 1026938369496236096) (lf 125907840344261) (lf 125907840344261)) (node (lf 15772442787) (lf 1130514569895690302) (lf 15772442787) (lf 15772442787)) (lf 3359031)))) (node (node (node (node (lf 1138821) (lf 3162443) (lf 1138821) (lf 1138821)) (node (lf 12416589989) (lf 810733703289798684) (lf 12416589989) (lf 12416589989)) (node (lf 126458200178882) (lf 1080989262411497536) (lf 126458200178882) (lf 126458200178882)) (node (lf 15504007335) (lf 1130525566220091472) (lf 15504007335) (lf 15504007335))) (node (node (lf 385041) (lf 3449251) (lf 385041) (lf 385041)) (node (lf 3154468903) (lf 819754092523339828) (lf 3154468903) (lf 3154468903)) (node (lf 5436465227) (lf 1053958869493825620) (lf 5436465227) (lf 5436465227)) (node (lf 132507192090855) (lf 738672808166719510) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1237015) (lf 123151745286155) (lf 1237015) (lf 1237015)) (node (lf 31339772698647) (lf 8412553067204515938358) (lf 31339772698647) (lf 31339772698647)) (node (lf 186922882998354) (lf 1103503963624030216) (lf 186922882998354) (lf 186922882998354)) (node (lf 1117028512710705334) (lf 8191183122324250886182) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 6375596059) (lf 8043555118842196099096) (lf 6375596059) (lf 6375596059)) (node (lf 69823350956091) (lf 954865384040333370) (lf 69823350956091) (lf 69823350956091)) (node (lf 14832738461) (lf 1130507971215212582) (lf 14832738461) (lf 14832738461)) (lf 3211543))) (node (node (node (lf 4630618117) (lf 3490133) (lf 4630618117) (lf 4630618117)) (node (lf 90068884532267570048622602) (lf 810742499382820908) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1663051) (lf 7896161336625625464904) (lf 1663051) (lf 1663051)) (node (lf 16712081609) (lf 7453250292487068925960) (lf 16712081609) (lf 16712081609))) (node (node (lf 1187857) (lf 1053928084040663068) (lf 1187857) (lf 1187857)) (node (lf 8781505959783715651750) (lf 963869282075672628) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1712209) (lf 1053962168028708954) (lf 1712209) (lf 1712209)) (node (lf 132507191877809) (lf 909809594007109654) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 48929945346057) (lf 112158642372619) (lf 48929945346057) (lf 48929945346057)) (node (lf 9076626847213796245654) (lf 1116992771199598646) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14967038103) (lf 1130517865075179532) (lf 14967038103) (lf 14967038103)) (node (lf 1810621) (lf 7453367404769078444074) (lf 1810621) (lf 1810621))) (node (node (lf 2886000675) (lf 8855256894083166552088) (lf 2886000675) (lf 2886000675)) (node (lf 4362592313) (lf 9150639005135377612858) (lf 4362592313) (lf 4362592313)) (node (lf 123710025195727) (lf 1130517867088445482) (lf 123710025195727) (lf 123710025195727)) (lf 3195173))) (node (node (node (lf 79791760533807327459983364) (lf 3318163) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1417261) (lf 963864884029161516) (lf 1417261) (lf 1417261)) (node (lf 129207314768067) (lf 9150611991234194735176) (lf 129207314768067) (lf 129207314768067)) (node (lf 130307900137643) (lf 7453160222693544607756) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 14027202705) (lf 94567329153068) (lf 14027202705) (lf 14027202705)) (node (lf 132503030833297) (lf 8265060178308352278580) (lf 132503030833297) (lf 132503030833297)) (node (lf 123709085556937) (lf 1117018060370149476) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007219) (lf 7674755346455666966554) (lf 2007219) (lf 2007219))) (node (node (lf 85231410240267290920763402) (lf 1117012563684425818) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 101717107974297) (lf 963870384271835190) (lf 101717107974297) (lf 101717107974297)) (node (lf 66526426865737) (lf 1130534358420930582) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162371) (lf 999895880608448560) (lf 3162371) (lf 3162371))) (node (node (lf 10773348923200854310916) (lf 7822320290746845429784) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 42336097181763) (lf 1080976068271767616) (lf 42336097181763) (lf 42336097181763)) (node (lf 6913040483) (lf 1103486374658949176) (lf 6913040483) (lf 6913040483)) (lf 3522861))) (node (node (node (lf 24740152582149) (lf 3506539) (lf 24740152582149) (lf 24740152582149)) (node (lf 130304007577765) (lf 8265096202707324796972) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323595) (lf 9150639015030982262860) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906676941) (lf 7674674273965792755724) (lf 15906676941) (lf 15906676941))) (node (node (lf 14295670931) (lf 102258876825607) (lf 14295670931) (lf 14295670931)) (node (lf 6863008549520194945170) (lf 8855446060660679245876) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6107603027) (lf 1103473177297993736) (lf 6107603027) (lf 6107603027)) (node (lf 8523817079) (lf 8191237164420267802660) (lf 8523817079) (lf 8523817079))) (node (node (lf 156132597514252) (lf 1080992560946429963) (lf 156132597514252) (lf 156132597514252)) (node (lf 7010609527555859234970) (lf 954865381221597242) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 122610245066907) (lf 1130496975964553252) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260681) (lf 8781532989073698357310) (lf 3260681) (lf 3260681))) (node (node (lf 10847144912193109417990) (lf 8265123213309972791320) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 125907840311429) (lf 1117010363385823296) (lf 125907840311429) (lf 125907840311429)) (node (lf 195719848542244) (lf 1130525565012131902) (lf 195719848542244) (lf 195719848542244)) (lf 3277113)))) (node (node (node (node (lf 1204363) (lf 3342667) (lf 1204363) (lf 1204363)) (node (lf 1515685) (lf 900805692213428252) (lf 1515685) (lf 1515685)) (node (lf 48933166948361) (lf 1080990361923141696) (lf 48933166948361) (lf 48933166948361)) (node (lf 16711999717) (lf 134706147213400) (lf 16711999717) (lf 16711999717))) (node (node (lf 253959) (lf 3187075) (lf 253959) (lf 253959)) (node (lf 7449468967) (lf 8043600170231632674868) (lf 7449468967) (lf 7449468967)) (node (lf 7449731147) (lf 8855419057754612645974) (lf 7449731147) (lf 7449731147)) (node (lf 131407411994799) (lf 7453250300183650320406) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 84023517546408279848181766) (lf 128652189450304) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 93696104730989123407855638) (lf 9150422830154240180278) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14832804051) (lf 1130485979237498892) (lf 14832804051) (lf 14832804051)) (node (lf 136905708437688) (lf 7674755353052736733222) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10537345169) (lf 774702707247513624) (lf 10537345169) (lf 10537345169)) (node (lf 69823216705591) (lf 963872583295090746) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825498701915) (lf 1130517866820010022) (lf 69825498701915) (lf 69825498701915)) (lf 3326231))) (node (node (node (lf 11074084997) (lf 3490135) (lf 11074084997) (lf 11074084997)) (node (lf 102815948431523) (lf 8855256905078282829868) (lf 102815948431523) (lf 102815948431523)) (node (lf 58829979607107) (lf 9150539933640156676168) (lf 58829979607107) (lf 58829979607107)) (node (lf 1117024664420122824) (lf 7674674271766769500168) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 3288473609) (lf 837764092583575559) (lf 3288473609) (lf 3288473609)) (node (lf 62125695672337) (lf 1035926877187342388) (lf 62125695672337) (lf 62125695672337)) (node (lf 53331750395977) (lf 9150612004428334268512) (lf 53331750395977) (lf 53331750395977)) (node (lf 16174948529) (lf 7453223280784909303834) (lf 16174948529) (lf 16174948529))) (node (node (lf 10268893321) (lf 1080980466318344203) (lf 10268893321) (lf 10268893321)) (node (lf 35737953558581) (lf 9150485880549023481910) (lf 35737953558581) (lf 35737953558581)) (node (lf 48934106603593) (lf 1130493676490096662) (lf 48934106603593) (lf 48934106603593)) (node (lf 8523604031) (lf 909820589123387434) (lf 8523604031) (lf 8523604031))) (node (node (lf 15235063971) (lf 9150422813661565763608) (lf 15235063971) (lf 15235063971)) (node (lf 1597507) (lf 954873077803057216) (lf 1597507) (lf 1597507)) (node (lf 123160269373654) (lf 1103483075587145776) (lf 123160269373654) (lf 123160269373654)) (lf 3227943))) (node (node (node (lf 10268778629) (lf 3391845) (lf 10268778629) (lf 10268778629)) (node (lf 26941055082509) (lf 1053936877918748716) (lf 26941055082509) (lf 26941055082509)) (node (lf 8634058123378647646346) (lf 8855491107652069310536) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 9224444023324234498250) (lf 7453223273088327909388) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 5570256915) (lf 954862082686615563) (lf 5570256915) (lf 5570256915)) (node (lf 3691421747) (lf 8265096207105371308084) (lf 3691421747) (lf 3691421747)) (node (lf 132505178579089) (lf 1117019159881777254) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023603) (lf 7231889378995314442276) (lf 2023603) (lf 2023603))) (node (node (lf 102814874558611) (lf 1026943867054456843) (lf 102814874558611) (lf 102814874558611)) (node (lf 136901614297241) (lf 981884782781349942) (lf 136901614297241) (lf 136901614297241)) (node (lf 53332287234073) (lf 1130500273828397082) (lf 53332287234073) (lf 53332287234073)) (node (lf 3227907) (lf 8781505964177399201848) (lf 3227907) (lf 3227907))) (node (node (lf 125905692565667) (lf 900803496814116888) (lf 125905692565667) (lf 125905692565667)) (node (lf 55531042054213) (lf 981901273039798336) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504023779) (lf 1130514569493037112) (lf 15504023779) (lf 15504023779)) (lf 3309873))) (node (node (node (lf 81000834017446539126980612) (lf 3285391) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739076749) (lf 8634058105779951190060) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323589) (lf 8855401042256591503444) (lf 130306155323589) (lf 130306155323589)) (node (lf 1957999) (lf 8781505939988143390732) (lf 1957999) (lf 1957999))) (node (node (lf 14295441541) (lf 1053944574500093959) (lf 14295441541) (lf 14295441541)) (node (lf 169328549208114) (lf 9150620987438333214772) (lf 169328549208114) (lf 169328549208114)) (node (lf 14430150867) (lf 1103478674856214536) (lf 14430150867) (lf 14430150867)) (node (lf 8523800679) (lf 8781559996377811468324) (lf 8523800679) (lf 8523800679))) (node (node (lf 12684861595) (lf 1117024658312331376) (lf 12684861595) (lf 12684861595)) (node (lf 9224218816401005428890) (lf 1026922976333267002) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224371956933029609626) (lf 1130507971080994852) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195149) (lf 1071961172301512766) (lf 3195149) (lf 3195149))) (node (node (lf 15503646887) (lf 1008889887871205400) (lf 15503646887) (lf 15503646887)) (node (lf 8412634141899923931268) (lf 1035947767908483136) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676901) (lf 1103496271069052996) (lf 15906676901) (lf 15906676901)) (lf 3506491))))) (node (node (node (node (node (lf 286725) (lf 3326271) (lf 286725) (lf 286725)) (node (lf 12416508069) (lf 9150666008041444212760) (lf 12416508069) (lf 12416508069)) (node (lf 15503909065) (lf 1026943867054456896) (lf 15503909065) (lf 15503909065)) (node (lf 1612353544697692198) (lf 1130534361507938372) (lf 1612353544697692198) (lf 1612353544697692198))) (node (node (lf 6346382602072256233604) (lf 3391859) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707709974640019669132) (lf 9150611975841031946284) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898132676) (lf 1008922873220038740) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 61030076833871) (lf 909804096448970764) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 14295670917) (lf 1116994971498381370) (lf 14295670917) (lf 14295670917)) (node (lf 12685090997) (lf 1080962875072053300) (lf 12685090997) (lf 12685090997)) (node (lf 14430134467) (lf 1103489669972656136) (lf 14430134467) (lf 14430134467)) (node (lf 7986667575) (lf 6789194543922755797030) (lf 7986667575) (lf 7986667575))) (node (node (lf 1810589) (lf 136348771008632) (lf 1810589) (lf 1810589)) (node (lf 12685058221) (lf 102263037624378) (lf 12685058221) (lf 12685058221)) (node (lf 14832853197) (lf 134701180977188) (lf 14832853197) (lf 14832853197)) (node (lf 3162383) (lf 999910174259609674) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597603) (lf 3211601) (lf 1597603) (lf 1597603)) (node (lf 1515657) (lf 85770363207708) (lf 1515657) (lf 1515657)) (node (lf 1646789) (lf 128651317035072) (lf 1646789) (lf 1646789)) (node (lf 16711999689) (lf 7453160220494521352200) (lf 16711999689) (lf 16711999689))) (node (node (lf 1187979) (lf 981868290979348504) (lf 1187979) (lf 1187979)) (node (lf 16040468655) (lf 819754096684089396) (lf 16040468655) (lf 16040468655)) (node (lf 16040730831) (lf 1080981566769725526) (lf 16040730831) (lf 16040730831)) (node (lf 1076488969238724782) (lf 7453313350578433622038) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 118209782145171) (lf 136348770959424) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802102669463) (lf 963870381587300406) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232775720983) (lf 1130500272888872972) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056413) (lf 7453277332776530870314) (lf 2056413) (lf 2056413))) (node (node (lf 123155772539024) (lf 7527082313574408159256) (lf 123155772539024) (lf 123155772539024)) (node (lf 105015911309487) (lf 9150593969139103825978) (lf 105015911309487) (lf 105015911309487)) (node (lf 69825364451359) (lf 1130500274902138922) (lf 69825364451359) (lf 69825364451359)) (lf 3293467))) (node (node (node (lf 1351813) (lf 3440987) (lf 1351813) (lf 1351813)) (node (lf 129205167055019) (lf 7527109346167288709164) (lf 129205167055019) (lf 129205167055019)) (node (lf 113813212455107) (lf 963880279876485192) (lf 113813212455107) (lf 113813212455107)) (node (lf 1630363545429098538) (lf 8781505937789120135176) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 11879456909) (lf 1008900880973791243) (lf 11879456909) (lf 11879456909)) (node (lf 91882494649641645491191824) (lf 7822320306140008218676) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 101553901283135817486237712) (lf 9150666047623862812768) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 811059) (lf 7453277323980437848090) (lf 811059) (lf 811059))) (node (node (lf 1515673) (lf 117656200593419) (lf 1515673) (lf 1515673)) (node (lf 66524279136281) (lf 9150503894947532996662) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332287348761) (lf 1130507970141470742) (lf 53332287348761) (lf 53332287348761)) (node (lf 1040449) (lf 7231979457584931782704) (lf 1040449) (lf 1040449))) (node (node (lf 15235113123) (lf 981868287690801176) (lf 15235113123) (lf 15235113123)) (node (lf 15235326147) (lf 1117002666804314176) (lf 15235326147) (lf 15235326147)) (node (lf 53332690018385) (lf 1130514568956166192) (lf 53332690018385) (lf 53332690018385)) (lf 3244331))) (node (node (node (lf 352267) (lf 3359079) (lf 352267) (lf 352267)) (node (lf 103915728511147) (lf 8265042159511796252716) (lf 103915728511147) (lf 103915728511147)) (node (lf 42336231399437) (lf 1117002667207360584) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175177963) (lf 7453250294686092181516) (lf 16175177963) (lf 16175177963))) (node (node (lf 10403111059) (lf 1116991672963498036) (lf 10403111059) (lf 10403111059)) (node (lf 12148170915) (lf 9150548929844295155764) (lf 12148170915) (lf 12148170915)) (node (lf 8265082710607389065360) (lf 1103458883646619656) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1859763) (lf 792723700276658212) (lf 1859763) (lf 1859763))) (node (node (lf 981870491076804746) (lf 1080989262411497483) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1531963) (lf 1035927978309894198) (lf 1531963) (lf 1531963)) (node (lf 52232909840411) (lf 1130514567479771162) (lf 52232909840411) (lf 52232909840411)) (node (lf 3318163) (lf 909828285704781880) (lf 3318163) (lf 3318163))) (node (node (lf 15369412773) (lf 9150539907251877609496) (lf 15369412773) (lf 15369412773)) (node (lf 125907840311491) (lf 116556688949312) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504007363) (lf 1103512762938409016) (lf 15504007363) (lf 15504007363)) (lf 3473717)))) (node (node (node (node (lf 548883) (lf 3195205) (lf 548883) (lf 548883)) (node (lf 1450151) (lf 6715425576528734748700) (lf 1450151) (lf 1450151)) (node (lf 126457663258818) (lf 1117015860944044096) (lf 126457663258818) (lf 126457663258818)) (node (lf 2023655) (lf 1130525565817438282) (lf 2023655) (lf 2023655))) (node (node (lf 7527046286980775231620) (lf 3375481) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288719399) (lf 1080958477025542188) (lf 3288719399) (lf 3288719399)) (node (lf 8707854107422429315212) (lf 1035944470984310868) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110621361578709332567638062) (lf 1071933684510818316) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 954862087250788484) (lf 116553870213131) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 1499191) (lf 7822257256844736544822) (lf 1499191) (lf 1499191)) (node (lf 8043744303020015894674) (lf 1130517864806744072) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577781975) (lf 7453313359374526644262) (lf 16577781975) (lf 16577781975))) (node (node (lf 14832345229) (lf 774702703086764056) (lf 14832345229) (lf 14832345229)) (node (lf 1564735) (lf 9150503897146556252218) (lf 1564735) (lf 1564735)) (node (lf 15101304989) (lf 1130500274633703462) (lf 15101304989) (lf 15101304989)) (lf 3293455))) (node (node (node (lf 2483101701) (lf 3391829) (lf 2483101701) (lf 2483101701)) (node (lf 58827831877675) (lf 1116978477951549468) (lf 58827831877675) (lf 58827831877675)) (node (lf 1646729) (lf 8855355999663247949896) (lf 1646729) (lf 1646729)) (node (lf 1974501) (lf 7453223270889304653832) (lf 1974501) (lf 1974501))) (node (node (lf 1695883) (lf 1116976279800709144) (lf 1695883) (lf 1695883)) (node (lf 12819226791) (lf 900818886352961588) (lf 12819226791) (lf 12819226791)) (node (lf 1827023) (lf 8855473103149164445786) (lf 1827023) (lf 1827023)) (node (lf 16175194349) (lf 8781505945485701529622) (lf 16175194349) (lf 16175194349))) (node (node (lf 117659959222418) (lf 1053954470104891403) (lf 117659959222418) (lf 117659959222418)) (node (lf 7010591510958326464662) (lf 1035927976698970166) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14967038163) (lf 1103492968776024076) (lf 14967038163) (lf 14967038163)) (node (lf 2007229) (lf 7453340383171314171946) (lf 2007229) (lf 2007229))) (node (node (lf 1335331) (lf 6863008534118911098904) (lf 1335331) (lf 1335331)) (node (lf 12819284142) (lf 9150620990736868098106) (lf 12819284142) (lf 12819284142)) (node (lf 105785658228184424395685918) (lf 1130511270018580522) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3490077))) (node (node (node (lf 188423) (lf 3244383) (lf 188423) (lf 188423)) (node (lf 8633913991695816810634) (lf 837764097147093036) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 129206375243971) (lf 981894678385999944) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407546245347) (lf 8191264170624869285896) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 14026940553) (lf 1080958476085461003) (lf 14026940553) (lf 14026940553)) (node (lf 16174686383) (lf 8855337974269622157364) (lf 16174686383) (lf 16174686383)) (node (lf 132505178595533) (lf 9150639028225121796196) (lf 132505178595533) (lf 132505178595533)) (node (lf 2056437) (lf 7453340374375221149722) (lf 2056437) (lf 2056437))) (node (node (lf 50029725442067) (lf 1053962168901124186) (lf 50029725442067) (lf 50029725442067)) (node (lf 66524816023577) (lf 954863185017077814) (lf 66524816023577) (lf 66524816023577)) (node (lf 53332287332425) (lf 1130517865746268182) (lf 53332287332425) (lf 53332287332425)) (node (lf 925793) (lf 909823887658270768) (lf 925793) (lf 925793))) (node (node (lf 55528894341157) (lf 1080947480969347096) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161633475) (lf 981896874993221696) (lf 14161633475) (lf 14161633475)) (node (lf 15101305041) (lf 138000521166896) (lf 15101305041) (lf 15101305041)) (lf 3440941))) (node (node (node (lf 1400971) (lf 3391851) (lf 1400971) (lf 1400971)) (node (lf 95119232770189) (lf 8043699245025388494892) (lf 95119232770189) (lf 95119232770189)) (node (lf 1495237412451287052) (lf 9150593979034708475980) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16175177957) (lf 792710506137124876) (lf 16175177957) (lf 16175177957))) (node (node (lf 14295441555) (lf 100064886784054) (lf 14295441555) (lf 14295441555)) (node (lf 12282388627) (lf 981883683269722164) (lf 12282388627) (lf 12282388627)) (node (lf 8855446076609772716176) (lf 1130488177992351752) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2007269) (lf 7453340379872779288612) (lf 2007269) (lf 2007269))) (node (node (lf 156132597514252) (lf 1117019160754192486) (lf 156132597514252) (lf 156132597514252)) (node (lf 1414164371814563866) (lf 1080963974583681078) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1558295504352788506) (lf 1130525562596212762) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178761) (lf 7453367415764194721854) (lf 3178761) (lf 3178761))) (node (node (lf 56628540137507) (lf 8855401009271242670104) (lf 56628540137507) (lf 56628540137507)) (node (lf 125908377215173) (lf 1035945568885194816) (lf 125908377215173) (lf 125908377215173)) (node (lf 8634112179769926238370) (lf 1130517868430622782) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3408183)))) (node (node (node (node (lf 1204357) (lf 3195211) (lf 1204357) (lf 1204357)) (node (lf 11879620745) (lf 819740898383806492) (lf 11879620745) (lf 11879620745)) (node (lf 1646665) (lf 1117018059967332416) (lf 1646665) (lf 1646665)) (node (lf 16577847527) (lf 1130534362313244752) (lf 16577847527) (lf 16577847527))) (node (node (lf 253963) (lf 3473785) (lf 253963) (lf 253963)) (node (lf 4228243499) (lf 7527091336166825705524) (lf 4228243499) (lf 4228243499)) (node (lf 6376005711) (lf 9150666041026793046100) (lf 6376005711) (lf 6376005711)) (node (lf 132507192090831) (lf 6789149499130388987926) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 47832447000599) (lf 125351036977163) (lf 47832447000599) (lf 47832447000599)) (node (lf 30239992635415) (lf 8486340043499488362550) (lf 30239992635415) (lf 30239992635415)) (node (lf 1531272257522516036) (lf 1130525561388253192) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2039929) (lf 8781478932684030279718) (lf 2039929) (lf 2039929))) (node (node (lf 4228112407) (lf 8264916047727113371672) (lf 4228112407) (lf 4228112407)) (node (lf 69823350956087) (lf 8043744288718243676218) (lf 69823350956087) (lf 69823350956087)) (node (lf 8265136760400524181660) (lf 1103489671985922086) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3227927))) (node (node (node (lf 4630814725) (lf 3539285) (lf 4630814725) (lf 4630814725)) (node (lf 90068884532267569981440010) (lf 6863008545114027376684) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 50032947060803) (lf 8265096218100487585864) (lf 50032947060803) (lf 50032947060803)) (node (lf 2040049) (lf 7453277314084833198088) (lf 2040049) (lf 2040049))) (node (node (lf 1140957193) (lf 1080949679992307723) (lf 1140957193) (lf 1140957193)) (node (lf 1450033) (lf 981883680853590068) (lf 1450033) (lf 1450033)) (node (lf 44535523156041) (lf 9150666044325327929434) (lf 44535523156041) (lf 44535523156041)) (node (lf 16175177937) (lf 936831191771381782) (lf 16175177937) (lf 16175177937))) (node (node (lf 48932092846103) (lf 112159515197516) (lf 48932092846103) (lf 48932092846103)) (node (lf 9076653869361651826838) (lf 100064014368822) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16577650839) (lf 1130525561656688652) (lf 16577650839) (lf 16577650839)) (node (lf 1126034063100707004) (lf 882798991359115306) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 11208532131) (lf 9150404799263056248856) (lf 11208532131) (lf 11208532131)) (node (lf 4362592305) (lf 1053944575842664506) (lf 4362592305) (lf 4362592305)) (node (lf 123710025162959) (lf 138000118513706) (lf 123710025162959) (lf 123710025162959)) (lf 3227941))) (node (node (node (lf 9740205138888510980100) (lf 3342687) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941055131685) (lf 981879282807078956) (lf 26941055131685) (lf 26941055131685)) (node (lf 8043708269824413548682) (lf 8634112164368642523208) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407411962059) (lf 6272586616372495335436) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1204243) (lf 837768490630152203) (lf 1204243) (lf 1204243)) (node (lf 16174686353) (lf 9150503893848021368884) (lf 16174686353) (lf 16174686353)) (node (lf 132505178579145) (lf 9150639029324633423974) (lf 132505178579145) (lf 132505178579145)) (node (lf 2056439) (lf 909811793030365210) (lf 2056439) (lf 2056439))) (node (node (lf 85232590831888008332066826) (lf 119855223881735) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 136901614297269) (lf 8634058111277509328950) (lf 136901614297269) (lf 136901614297269)) (node (lf 48933972287513) (lf 1130493676758532122) (lf 48933972287513) (lf 48933972287513)) (node (lf 3187075) (lf 7231979461982978293816) (lf 3187075) (lf 3187075))) (node (node (lf 11611185315) (lf 8265042148516679974936) (lf 11611185315) (lf 11611185315)) (node (lf 55530236715075) (lf 1117004865827602496) (lf 55530236715075) (lf 55530236715075)) (node (lf 7181475939) (lf 1130507972423172152) (lf 7181475939) (lf 7181475939)) (lf 3178801))) (node (node (node (lf 42334217805837) (lf 3539307) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915728511117) (lf 8412670155297269645356) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724082829) (lf 9150666036628746534988) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906676909) (lf 828739303156154380) (lf 15906676909) (lf 15906676909))) (node (node (lf 12147990681) (lf 102258876825611) (lf 12147990681) (lf 12147990681)) (node (lf 1482805) (lf 9150593965840568942644) (lf 1482805) (lf 1482805)) (node (lf 6107619411) (lf 1130494775062216712) (lf 6107619411) (lf 6107619411)) (node (lf 8121147495) (lf 8781532974780047196196) (lf 8121147495) (lf 8121147495))) (node (node (lf 19059154956) (lf 1117021359777448042) (lf 19059154956) (lf 19059154956)) (node (lf 9224227824150620029098) (lf 963872580610555962) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122610245001371) (lf 1103478676735262756) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293449) (lf 7674755366246876266558) (lf 3293449) (lf 3293449))) (node (node (lf 88859811120685952352403462) (lf 9150566928849641881624) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125908377182341) (lf 117656200593472) (lf 125908377182341) (lf 125908377182341)) (node (lf 1603336999258325028) (lf 1130534361105285182) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3359035)))) (node (node (node (node (lf 1335435) (lf 3375437) (lf 1335435) (lf 1335435)) (node (lf 1351817) (lf 954848888547180572) (lf 1351817) (lf 1351817)) (node (lf 48933703852041) (lf 1117019159478976576) (lf 48933703852041) (lf 48933703852041)) (node (lf 1892581) (lf 138004682096728) (lf 1892581) (lf 1892581))) (node (node (lf 385055) (lf 3219847) (lf 385055) (lf 385055)) (node (lf 7449600047) (lf 8264961099116549947444) (lf 7449600047) (lf 7449600047)) (node (lf 7449862223) (lf 9150566962934502342742) (lf 7449862223) (lf 7449862223)) (node (lf 1080995317913796814) (lf 765694405930991638) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 84023517546408279781031942) (lf 131948912050183) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101717107957911) (lf 837769594705231926) (lf 101717107957911) (lf 101717107957911)) (node (lf 14295916741) (lf 1130488178260787212) (lf 14295916741) (lf 14295916741)) (node (lf 2056427) (lf 909818390100131878) (lf 2056427) (lf 2056427))) (node (node (lf 15100780697) (lf 6715425574329711493144) (lf 15100780697) (lf 15100780697)) (node (lf 69823216705567) (lf 8486484160886587736122) (lf 69823216705567) (lf 69823216705567)) (node (lf 69825498701911) (lf 134701315194918) (lf 69825498701911) (lf 69825498701911)) (lf 3162395))) (node (node (node (lf 13221568645) (lf 3178841) (lf 13221568645) (lf 13221568645)) (node (lf 129204227498147) (lf 9150404810258172526636) (lf 129204227498147) (lf 129204227498147)) (node (lf 99739700883462732043010058) (lf 954873080621727816) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1925227) (lf 828737104132898824) (lf 1925227) (lf 1925227))) (node (node (lf 5435957257) (lf 94562295316491) (lf 5435957257) (lf 5435957257)) (node (lf 62126769446929) (lf 1053941275965259828) (lf 62126769446929) (lf 62126769446929)) (node (lf 62127843418185) (lf 1026943868799320160) (lf 62127843418185) (lf 62127843418185)) (node (lf 1085498367919390896) (lf 738675007189975066) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 12416393367) (lf 116556688949259) (lf 12416393367) (lf 12416393367)) (node (lf 31339772813337) (lf 900819989488533558) (lf 31339772813337) (lf 31339772813337)) (node (lf 66526426882133) (lf 1130494776001740822) (lf 66526426882133) (lf 66526426882133)) (node (lf 69826438225983) (lf 8191264189316566958122) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 11476983971) (lf 837753102030815256) (lf 11476983971) (lf 11476983971)) (node (lf 5033730115) (lf 963880277192015936) (lf 5033730115) (lf 5033730115)) (node (lf 123160269373646) (lf 1130504673351368752) (lf 123160269373646) (lf 123160269373646)) (lf 3260711))) (node (node (node (lf 13490135177) (lf 3424613) (lf 13490135177) (lf 13490135177)) (node (lf 1351106279510458404) (lf 1080958476085624876) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 8634058124478159274122) (lf 9150639012831959007304) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9224444023324234498218) (lf 738667310608580620) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1237139) (lf 981883680853491723) (lf 1237139) (lf 1237139)) (node (lf 3959857203) (lf 9150539922645040398388) (lf 3959857203) (lf 3959857203)) (node (lf 132506252353737) (lf 9150666053121420951658) (lf 132506252353737) (lf 132506252353737)) (node (lf 2056419) (lf 7453250307880231714852) (lf 2056419) (lf 2056419))) (node (node (lf 120407060603027) (lf 1053965465221333003) (lf 120407060603027) (lf 120407060603027)) (node (lf 12416622745) (lf 9150593966940080570422) (lf 12416622745) (lf 12416622745)) (node (lf 66526963769369) (lf 1130504671874973722) (lf 66526963769369) (lf 66526963769369)) (node (lf 3252619) (lf 7453367412465659838520) (lf 3252619) (lf 3252619))) (node (node (lf 12148121765) (lf 9150503878454858579992) (lf 12148121765) (lf 12148121765)) (node (lf 55531042086981) (lf 1008922871206674496) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772459235) (lf 1103496270263746616) (lf 15772459235) (lf 15772459235)) (lf 3326257))) (node (node (node (lf 95117487743109) (lf 3309935) (lf 95117487743109) (lf 95117487743109)) (node (lf 6936768500368374268044) (lf 9150566939844758159404) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724033677) (lf 9150548947436481200212) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856929895) (lf 7453367388276404027404) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14295670937) (lf 1053944574500093963) (lf 14295670937) (lf 14295670937)) (node (lf 169328347856932) (lf 1035926878798266420) (lf 169328347856932) (lf 169328347856932)) (node (lf 14698586323) (lf 1130500272620437512) (lf 14698586323) (lf 14698586323)) (node (lf 8523800663) (lf 936838888352776228) (lf 8523800663) (lf 8523800663))) (node (node (lf 10537361549) (lf 131949851967495) (lf 10537361549) (lf 10537361549)) (node (lf 9224227823600260169882) (lf 1035930175722225722) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224362949183415074970) (lf 1103489671851704356) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244301) (lf 999906875724726340) (lf 3244301) (lf 3244301))) (node (node (lf 100617059360931) (lf 9150611964845915668504) (lf 100617059360931) (lf 100617059360931)) (node (lf 8412670170696942895236) (lf 1053962166686400576) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369543845) (lf 134703328460868) (lf 15369543845) (lf 15369543845)) (lf 3522875))))) (node (node (node (node (node (lf 548869) (lf 3350935) (lf 548869) (lf 548869)) (node (lf 11208532105) (lf 1080947481909264408) (lf 11208532105) (lf 11208532105)) (node (lf 15503909059) (lf 1035951066443415616) (lf 15503909059) (lf 15503909059)) (node (lf 1892579) (lf 1130517869235929162) (lf 1892579) (lf 1892579))) (node (node (lf 7526974222789667537028) (lf 3424627) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8707709976289488437388) (lf 9150638997438796218412) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8117504253868195217548) (lf 9150611997831264501844) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826438324303) (lf 8191264172823892541452) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 810733705035399300) (lf 102263037575179) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 12416622757) (lf 1116991672091082804) (lf 12416622757) (lf 12416622757)) (node (lf 14430134419) (lf 1103492968507588616) (lf 14430134419) (lf 14430134419)) (node (lf 16712130791) (lf 7453277330577507614758) (lf 16712130791) (lf 16712130791))) (node (node (lf 12684861581) (lf 6641530511643681980440) (lf 12684861581) (lf 12684861581)) (node (lf 12685058205) (lf 900822188511789114) (lf 12685058205) (lf 12685058205)) (node (lf 14832853149) (lf 1130525563267301412) (lf 14832853149) (lf 14832853149)) (node (lf 3211535) (lf 1071967769371279434) (lf 3211535) (lf 3211535)))) (node (node (node (lf 873787397950750852) (lf 3244369) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 828759099600830600) (lf 8265042150715703230492) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 13490495625) (lf 1117024657037197376) (lf 13490495625) (lf 13490495625)) (node (lf 2040039) (lf 675614716802023432) (lf 2040039) (lf 2040039))) (node (node (lf 1433745) (lf 1053925885017407512) (lf 1433745) (lf 1433745)) (node (lf 11745452199) (lf 837768491032854580) (lf 11745452199) (lf 11745452199)) (node (lf 1695947) (lf 1117010363788755030) (lf 1695947) (lf 1695947)) (node (lf 1974385) (lf 828744800714293270) (lf 1974385) (lf 1974385))) (node (node (lf 100065759912082) (lf 8456241163) (lf 100065759912082) (lf 100065759912082)) (node (lf 105015642841239) (lf 981884780365217846) (lf 105015642841239) (lf 105015642841239)) (node (lf 12618104422856315822162) (lf 1103483073171226636) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 2056381) (lf 792726998811541546) (lf 2056381) (lf 2056381))) (node (node (lf 15033663640) (lf 8855247886883911794712) (lf 15033663640) (lf 15033663640)) (node (lf 105015844192430) (lf 1008908579568877626) (lf 105015844192430) (lf 105015844192430)) (node (lf 69825364418639) (lf 1103483075184492586) (lf 69825364418639) (lf 69825364418639)) (lf 3326235))) (node (node (node (lf 1613957) (lf 3473755) (lf 1613957) (lf 1613957)) (node (lf 129205167022243) (lf 8043618180232095678508) (lf 129205167022243) (lf 129205167022243)) (node (lf 120410416455883) (lf 8265123239698251857992) (lf 120410416455883) (lf 120410416455883)) (node (lf 1630363545428901930) (lf 7453367386077380771848) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 14026940557) (lf 1026915282369413164) (lf 14026940557) (lf 14026940557)) (node (lf 11216124835161333678096) (lf 7896107282434980642868) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 101553901350691461298487312) (lf 1080987064327864416) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 679987) (lf 792718202718519322) (lf 679987) (lf 679987))) (node (node (lf 12416393353) (lf 1008926169741606923) (lf 12416393353) (lf 12416393353)) (node (lf 35737953542169) (lf 8265096208204882935862) (lf 35737953542169) (lf 35737953542169)) (node (lf 66526426882121) (lf 1103489670912180246) (lf 66526426882121) (lf 66526426882121)) (node (lf 991345) (lf 7453340386469849055280) (lf 991345) (lf 991345))) (node (node (lf 8338730055520019054755) (lf 1008889885857677336) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663171) (lf 109959619084352) (lf 1663171) (lf 1663171)) (node (lf 6510338129) (lf 1103496269726875696) (lf 6510338129) (lf 6510338129)) (lf 3260715))) (node (node (node (lf 614411) (lf 3408231) (lf 614411) (lf 614411)) (node (lf 97318390292621) (lf 8855337969871575646252) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388872717) (lf 8855392030659290234956) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726117) (lf 765688908372852748) (lf 15906726117) (lf 15906726117))) (node (node (lf 14161207443) (lf 98964502642699) (lf 14161207443) (lf 14161207443)) (node (lf 12148170899) (lf 8486484157588052852788) (lf 12148170899) (lf 12148170899)) (node (lf 8855378520966094717072) (lf 1130480481410842632) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1728691) (lf 7453313358275015016484) (lf 1728691) (lf 1728691))) (node (node (lf 981886983818403978) (lf 1117018061242564708) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 34638576050203) (lf 9150639002936354357302) (lf 34638576050203) (lf 34638576050203)) (node (lf 1558297154224275530) (lf 1130517866014703642) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326211) (lf 8191264197013148352568) (lf 3326211) (lf 3326211))) (node (node (lf 15369281669) (lf 954846692342661144) (lf 15369281669) (lf 15369281669)) (node (lf 125908377182403) (lf 981902372551442496) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007331) (lf 1130534360702631992) (lf 15504007331) (lf 15504007331)) (lf 3506485)))) (node (node (node (node (lf 548899) (lf 3342661) (lf 548899) (lf 548899)) (node (lf 1515687) (lf 810733699129049116) (lf 1515687) (lf 1515687)) (node (lf 126458200129730) (lf 123153758814272) (lf 126458200129730) (lf 126458200129730)) (node (lf 1892519) (lf 1130534361910591562) (lf 1892519) (lf 1892519))) (node (node (lf 139275) (lf 3408249) (lf 139275) (lf 139275)) (node (lf 4228259887) (lf 1116987274044571692) (lf 4228259887) (lf 4228259887)) (node (lf 8707854109071898083468) (lf 8855491114249139077204) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 110621361578709332299202606) (lf 7453178242589612261398) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 954862087519223940) (lf 117653516058635) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 34638441930791) (lf 7896044233139708969014) (lf 34638441930791) (lf 34638441930791)) (node (lf 1744981) (lf 134699301928968) (lf 1744981) (lf 1744981)) (node (lf 16577781943) (lf 7674674288259443916838) (lf 16577781943) (lf 16577781943))) (node (node (lf 2080595991) (lf 7379472332187444281368) (lf 2080595991) (lf 2080595991)) (node (lf 35738356244535) (lf 8412670162993851039802) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832804045) (lf 1103483074916057126) (lf 14832804045) (lf 14832804045)) (lf 3326223))) (node (node (node (lf 4630585349) (lf 3424597) (lf 4630585349) (lf 4630585349)) (node (lf 90067113590792198824411146) (lf 8264952087519248678956) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13490495625) (lf 9150503904843137646664) (lf 13490495625) (lf 13490495625)) (node (lf 2040037) (lf 6789149491433807593480) (lf 2040037) (lf 2040037))) (node (node (lf 1695919) (lf 83572212875288) (lf 1695919) (lf 1695919)) (node (lf 16040452263) (lf 918833285130879028) (lf 16040452263) (lf 16040452263)) (node (lf 1958095) (lf 8855491117547673960538) (lf 1958095) (lf 1958095)) (node (lf 16175194321) (lf 882787996242837526) (lf 16175194321) (lf 16175194321))) (node (node (lf 1253401) (lf 1080976068271767563) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651925158) (lf 1053942375476887606) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14430134423) (lf 1130514566540247052) (lf 14430134423) (lf 14430134423)) (node (lf 1941725) (lf 855777393594843178) (lf 1941725) (lf 1941725))) (node (node (lf 2617548835) (lf 819738699360550936) (lf 2617548835) (lf 2617548835)) (node (lf 105015844192430) (lf 1035930177333149754) (lf 105015844192430) (lf 105015844192430)) (node (lf 105785658223678075989245982) (lf 1103492970789290026) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3522845))) (node (node (node (lf 319495) (lf 3277151) (lf 319495) (lf 319495)) (node (lf 8633913990596238000266) (lf 900814488306450476) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 129207314784459) (lf 8412724213885960978504) (lf 129207314784459) (lf 129207314784459)) (node (lf 131407546245323) (lf 8781559980984648679432) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1450129) (lf 1116987274916986924) (lf 1450129) (lf 1450129)) (node (lf 11879686289) (lf 9150485879449511854132) (lf 11879686289) (lf 11879686289)) (node (lf 123709085573321) (lf 9150666049822886068324) (lf 123709085573321) (lf 123709085573321)) (node (lf 2007267) (lf 855768597501820954) (lf 2007267) (lf 2007267))) (node (node (lf 50031738724379) (lf 1080983764853276683) (lf 50031738724379) (lf 50031738724379)) (node (lf 11511308769138242387992) (lf 8486466144289054965814) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 66526963769429) (lf 134700241453078) (lf 66526963769429) (lf 66526963769429)) (node (lf 925761) (lf 8191264192615101841456) (lf 925761) (lf 925761))) (node (node (lf 55528894275589) (lf 1116976278525181976) (lf 55528894275589) (lf 55528894275589)) (node (lf 15235375299) (lf 1008918473160097856) (lf 15235375299) (lf 15235375299)) (node (lf 123709958095056) (lf 1130525564072607792) (lf 123709958095056) (lf 123709958095056)) (lf 3457325))) (node (node (node (lf 1663115) (lf 3441003) (lf 1663115) (lf 1663115)) (node (lf 103915460059277) (lf 9150503889449974857772) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912724082885) (lf 1008918475173527628) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175177933) (lf 7231952416195958210572) (lf 16175177933) (lf 16175177933))) (node (node (lf 12147990675) (lf 1080963973643681803) (lf 12147990675) (lf 12147990675)) (node (lf 12550824099) (lf 8412724202890844700724) (lf 12550824099) (lf 12550824099)) (node (lf 1728595) (lf 1103472077786349576) (lf 1728595) (lf 1728595)) (node (lf 2007253) (lf 7453367401470543560740) (lf 2007253) (lf 2007253))) (node (node (lf 19059154970) (lf 126452293746699) (lf 19059154970) (lf 19059154970)) (node (lf 1414162721943142426) (lf 1116992771602710582) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12765570287405265141786) (lf 1130534358689366042) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3211529) (lf 7674728344649111994430) (lf 3211529) (lf 3211529))) (node (node (lf 10846928735012479320070) (lf 9150548914451132366872) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 125908377247941) (lf 1053959967663112256) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876069) (lf 134702925807678) (lf 1876069) (lf 1876069)) (lf 3424567)))) (node (node (node (node (lf 1335429) (lf 3244363) (lf 1335429) (lf 1335429)) (node (lf 1450149) (lf 9150404801462079504412) (lf 1450149) (lf 1450149)) (node (lf 48933703852101) (lf 125352782102592) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577781927) (lf 134705073340504) (lf 16577781927) (lf 16577781927))) (node (node (lf 385035) (lf 3506553) (lf 385035) (lf 385035)) (node (lf 7449468971) (lf 7822239241346715402292) (lf 7449468971) (lf 7449468971)) (node (lf 7449747535) (lf 1080980467258097748) (lf 7449747535) (lf 7449747535)) (node (lf 132507192090799) (lf 7453232285785140805654) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 84022336846697872777953286) (lf 126450682822667) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638307581975) (lf 8633913996089433210934) (lf 34638307581975) (lf 34638307581975)) (node (lf 186922681647172) (lf 1103512759717183496) (lf 186922681647172) (lf 186922681647172)) (node (lf 8120901689) (lf 7231979452087373643814) (lf 8120901689) (lf 8120901689))) (node (node (lf 6375596055) (lf 8855211858086892765208) (lf 6375596055) (lf 6375596055)) (node (lf 34638576148527) (lf 8855401027962940342330) (lf 34638576148527) (lf 34638576148527)) (node (lf 1826911) (lf 1103492970520854566) (lf 1826911) (lf 1826911)) (lf 3277079))) (node (node (node (lf 9463472261) (lf 3359063) (lf 9463472261) (lf 9463472261)) (node (lf 102816082665643) (lf 819749694476828716) (lf 102816082665643) (lf 102816082665643)) (node (lf 58829979623499) (lf 8412670170690432434248) (lf 58829979623499) (lf 58829979623499)) (node (lf 1974473) (lf 7010591485112017682440) (lf 1974473) (lf 1974473))) (node (node (lf 3288473613) (lf 1116978478823964700) (lf 3288473613) (lf 3288473613)) (node (lf 35737416605713) (lf 1008905279020466228) (lf 35737416605713) (lf 35737416605713)) (node (lf 62127843434573) (lf 1080983765792981082) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175177905) (lf 999881586957287446) (lf 16175177905) (lf 16175177905))) (node (node (lf 48932092846089) (lf 1008922871206674443) (lf 48932092846089) (lf 48932092846089)) (node (lf 9076653868811560468630) (lf 7822320307239519846454) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568553951382) (lf 1130534357749841932) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8523735135) (lf 8781532978078582079530) (lf 8523735135) (lf 8523735135))) (node (node (lf 11476967587) (lf 819738703521300504) (lf 11476967587) (lf 11476967587)) (node (lf 4362543153) (lf 1080966173606936634) (lf 4362543153) (lf 4362543153)) (node (lf 122610245099727) (lf 1130525563669954602) (lf 122610245099727) (lf 122610245099727)) (lf 3162407))) (node (node (node (lf 9740205143286557491204) (lf 3514795) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 26941055131661) (lf 1008900880973955116) (lf 26941055131661) (lf 26941055131661)) (node (lf 8634004080183119200394) (lf 8855473093253559795784) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407411962027) (lf 7453178237092054122508) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1812127763) (lf 98960341893131) (lf 1812127763) (lf 1812127763)) (node (lf 1080961229026328720) (lf 918833288486420532) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 132506252353741) (lf 9150666050922397696102) (lf 132506252353741) (lf 132506252353741)) (node (lf 2023651) (lf 6789149506826970382372) (lf 2023651) (lf 2023651))) (node (node (lf 85232590957989897477251082) (lf 119855223881739) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12416639129) (lf 8855419040162426601526) (lf 12416639129) (lf 12416639129)) (node (lf 66526426865689) (lf 1130494776270176282) (lf 66526426865689) (lf 66526426865689)) (node (lf 3195139) (lf 7453340390867895566392) (lf 3195139) (lf 3195139))) (node (node (lf 12148056227) (lf 8855337958876459368472) (lf 12148056227) (lf 12148056227)) (node (lf 46734412161093) (lf 112158642372672) (lf 46734412161093) (lf 46734412161093)) (node (lf 6778806339) (lf 1103489673193881656) (lf 6778806339) (lf 6778806339)) (lf 3211569))) (node (node (node (lf 80999653353768227677749252) (lf 3162479) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304007577741) (lf 9150539918246993887276) (lf 130304007577741) (lf 130304007577741)) (node (lf 112713566560397) (lf 1117004866230616140) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906480301) (lf 7231979437793722482700) (lf 15906480301) (lf 15906480301))) (node (node (lf 14295474329) (lf 102263910039610) (lf 14295474329) (lf 14295474329)) (node (lf 31339638579237) (lf 1008905281033994292) (lf 31339638579237) (lf 31339638579237)) (node (lf 5839151171) (lf 1103475376321282056) (lf 5839151171) (lf 5839151171)) (node (lf 8121147479) (lf 909817290588504100) (lf 8121147479) (lf 8121147479))) (node (node (lf 1286299) (lf 128651317035019) (lf 1286299) (lf 1286299)) (node (lf 9224227824150620029082) (lf 981886979388473402) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029675210) (lf 1130500274499485732) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326217) (lf 909831584239665214) (lf 3326217) (lf 3326217))) (node (node (lf 12282290339) (lf 981868290106933272) (lf 12282290339) (lf 12282290339)) (node (lf 8412670172896167502018) (lf 1008926169741606976) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 195719848296484) (lf 1103492972534120516) (lf 195719848296484) (lf 195719848296484)) (lf 3440955)))) (node (node (node (node (lf 1597579) (lf 3457357) (lf 1597579) (lf 1597579)) (node (lf 12416589961) (lf 1008892084880932892) (lf 12416589961) (lf 12416589961)) (node (lf 1477229061658452036) (lf 126452293746752) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 16712081639) (lf 1130534363252768862) (lf 16712081639) (lf 16712081639))) (node (node (lf 647199) (lf 3416479) (lf 647199) (lf 647199)) (node (lf 11879702699) (lf 8633895980591412068404) (lf 11879702699) (lf 11879702699)) (node (lf 14027448523) (lf 9150593984532266614870) (lf 14027448523) (lf 14027448523)) (node (lf 1080995317913796782) (lf 7453277321781414592534) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 100615582834835) (lf 131948912050187) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015777091751) (lf 900819985864589366) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832804037) (lf 1130493675819008012) (lf 14832804037) (lf 14832804037)) (node (lf 2056411) (lf 8191264187117543702566) (lf 2056411) (lf 2056411))) (node (node (lf 15100780689) (lf 6862999526919656341528) (lf 15100780689) (lf 15100780689)) (node (lf 96111964126363120197550110) (lf 8634058113476532584506) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 52232909938767) (lf 137999850078246) (lf 52232909938767) (lf 52232909938767)) (lf 3195163))) (node (node (node (lf 1155205) (lf 3277145) (lf 1155205) (lf 1155205)) (node (lf 129205167038635) (lf 819749698637578284) (lf 129205167038635) (lf 129205167038635)) (node (lf 99740291179273090748661770) (lf 8265105225299742343240) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030076604459) (lf 7231979435594699227144) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5436219409) (lf 918828887084204043) (lf 5436219409) (lf 5436219409)) (node (lf 11215908654132681342992) (lf 1080962874132135988) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 62128917192781) (lf 8855491120846208843872) (lf 62128917192781) (lf 62128917192781)) (node (lf 974931) (lf 6789149501329412243482) (lf 974931) (lf 974931))) (node (node (lf 10268893321) (lf 116557561708628) (lf 10268893321) (lf 10268893321)) (node (lf 66524279136309) (lf 7822338321638029361206) (lf 66524279136309) (lf 66524279136309)) (node (lf 48934106603545) (lf 1130496975025029142) (lf 48934106603545) (lf 48934106603545)) (node (lf 1040505) (lf 8781559999676346351658) (lf 1040505) (lf 1040505))) (node (node (lf 12013854883) (lf 900803493190172696) (lf 12013854883) (lf 12013854883)) (node (lf 1614019) (lf 981894675969933376) (lf 1614019) (lf 1614019)) (node (lf 123160269340878) (lf 1130507971886301232) (lf 123160269340878) (lf 123160269340878)) (lf 3309863))) (node (node (node (lf 900803498022609028) (lf 3457381) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1351104630041640972) (lf 1116987273641459756) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1679437) (lf 1053952272424058952) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234301610) (lf 6789149493632830849036) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1269907) (lf 1026919677798285323) (lf 1269907) (lf 1269907)) (node (lf 3959873587) (lf 954862085505450036) (lf 3959873587) (lf 3959873587)) (node (lf 123709085524113) (lf 1080992561886003306) (lf 123709085524113) (lf 123709085524113)) (node (lf 2056403) (lf 765702102512386084) (lf 2056403) (lf 2056403))) (node (node (lf 120409073885339) (lf 1080987063388209163) (lf 120409073885339) (lf 120409073885339)) (node (lf 16711622837) (lf 8855464076158700388406) (lf 16711622837) (lf 16711622837)) (node (lf 66526426767385) (lf 1130507970409906202) (lf 66526426767385) (lf 66526426767385)) (node (lf 3260675) (lf 7674728341350577111096) (lf 3260675) (lf 3260675))) (node (node (lf 11611185285) (lf 7896161310237346398232) (lf 11611185285) (lf 11611185285)) (node (lf 97926090784102505085681668) (lf 1026937269984591936) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15369789635) (lf 1130517868027969592) (lf 15369789635) (lf 15369789635)) (lf 3375413))) (node (node (node (lf 112711552868493) (lf 3342703) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707709976289488486564) (lf 981879285223211052) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121510062301325) (lf 963886876946251860) (lf 121510062301325) (lf 121510062301325)) (node (lf 69826572574827) (lf 882782498684698636) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 12147990661) (lf 1053944576715079738) (lf 12147990661) (lf 12147990661)) (node (lf 169328549208100) (lf 9150639001836842729524) (lf 169328549208100) (lf 169328549208100)) (node (lf 14295916739) (lf 1103483072902791176) (lf 14295916739) (lf 14295916739)) (node (lf 8523800631) (lf 999889283538681892) (lf 8523800631) (lf 8523800631))) (node (node (lf 103914386186381) (lf 131949851967499) (lf 103914386186381) (lf 103914386186381)) (node (lf 12685107381) (lf 1053944574500143162) (lf 12685107381) (lf 12685107381)) (node (lf 9224371956382669815962) (lf 1130514568150859812) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260685) (lf 1071964470836396100) (lf 3260685) (lf 3260685))) (node (node (lf 127005875298467) (lf 9150620972045170425880) (lf 127005875298467) (lf 127005875298467)) (node (lf 8412670172896167501956) (lf 1080983764853276736) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 9003074083391570215076) (lf 1103503967650562116) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3211583))))) (node (node (node (node (node (lf 548871) (lf 3522881) (lf 548871) (lf 548871)) (node (lf 1368229) (lf 1116976278928293912) (lf 1368229) (lf 1368229)) (node (lf 15503909071) (lf 1053965465221333056) (lf 15503909071) (lf 15503909071)) (node (lf 1958119) (lf 134703731114058) (lf 1958119) (lf 1958119))) (node (node (lf 7527046280383705464964) (lf 3506547) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1433647) (lf 1053936879261270060) (lf 1433647) (lf 1433647)) (node (lf 8707800064226900869260) (lf 8634112170965712289876) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 69826438291535) (lf 8781559983183671934988) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 954848893111255172) (lf 102263910547514) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 12685058213) (lf 837769590544482358) (lf 12685058213) (lf 12685058213)) (node (lf 14698569923) (lf 1130514566271811592) (lf 14698569923) (lf 14698569923)) (node (lf 16712130775) (lf 7010591501604692099110) (lf 16712130775) (lf 16712130775))) (node (node (lf 14832345229) (lf 702645109048705048) (lf 14832345229) (lf 14832345229)) (node (lf 12684992669) (lf 7822338323837052616762) (lf 12684992669) (lf 12684992669)) (node (lf 15101305045) (lf 1130534359360454692) (lf 15101305045) (lf 15101305045)) (node (lf 3244303) (lf 8781650089261079969866) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1089541) (lf 3342673) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 9150593952646429409308) (lf 1400875) (lf 1400875)) (node (lf 1712329) (lf 131949851967552) (lf 1712329) (lf 1712329)) (node (lf 1892553) (lf 7453178234893030866952) (lf 1892553) (lf 1892553))) (node (node (lf 1695889) (lf 1080947480969019403) (lf 1695889) (lf 1695889)) (node (lf 12819226795) (lf 8633913994989921583156) (lf 12819226795) (lf 12819226795)) (node (lf 14966972619) (lf 9150593986731289870426) (lf 14966972619) (lf 14966972619)) (node (lf 7584210993) (lf 7453340372176197894166) (lf 7584210993) (lf 7584210993))) (node (node (lf 117657945956498) (lf 9329164352) (lf 117657945956498) (lf 117657945956498)) (node (lf 105015642742935) (lf 1008906378532094006) (lf 105015642742935) (lf 105015642742935)) (node (lf 12618104419557713788950) (lf 1130507969470382092) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2007277) (lf 7453313361573549899818) (lf 2007277) (lf 2007277))) (node (node (lf 15033663632) (lf 9150395792063801491480) (lf 15033663632) (lf 15033663632)) (node (lf 12819316918) (lf 9150611983537613340730) (lf 12819316918) (lf 12819316918)) (node (lf 105784551419033653416149022) (lf 1130507971483648042) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3375389))) (node (node (node (lf 13221798021) (lf 3490139) (lf 13221798021) (lf 13221798021)) (node (lf 6862972516324592599178) (lf 8633913990591875072044) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 129206509478091) (lf 8634058121173113978952) (lf 129206509478091) (lf 129206509478091)) (node (lf 1630361895557480490) (lf 7674755336560062316552) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1187977) (lf 1053936877918584843) (lf 1187977) (lf 1187977)) (node (lf 11879702701) (lf 8043681235024925491252) (lf 11879702701) (lf 11879702701)) (node (lf 101553901350691461298454544) (lf 1117015861346893920) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1666396739890462770) (lf 7453313352777456877594) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12416393353) (lf 1053962166686400519) (lf 12416393353) (lf 12416393353)) (node (lf 66524816023605) (lf 8855392018564662329398) (lf 66524816023605) (lf 66524816023605)) (node (lf 48934106505241) (lf 1103492969447112726) (lf 48934106505241) (lf 48934106505241)) (node (lf 991329) (lf 8781505959779352690736) (lf 991329) (lf 991329))) (node (node (lf 1351717) (lf 1035911484024553496) (lf 1351717) (lf 1351717)) (node (lf 1728707) (lf 954875276826345536) (lf 1728707) (lf 1728707)) (node (lf 15101321437) (lf 1130517867491098672) (lf 15101321437) (lf 15101321437)) (lf 3309867))) (node (node (node (lf 1155211) (lf 3457383) (lf 1155211) (lf 1155211)) (node (lf 130304007577771) (lf 9150485875051465343020) (lf 130304007577771) (lf 130304007577771)) (node (lf 1495239061920104516) (lf 9150539935839179931724) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 15906726093) (lf 8191120057635816423436) (lf 15906726093) (lf 15906726093))) (node (node (lf 14161240211) (lf 837769590141796359) (lf 14161240211) (lf 14161240211)) (node (lf 12550856883) (lf 8634058110177997701172) (lf 12550856883) (lf 12550856883)) (node (lf 8855446076609906966672) (lf 1103464381204840456) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 9224480056518695862450) (lf 828752497295687716) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 981886983751221386) (lf 125352782102539) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1414164371814629418) (lf 1053942376819408950) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1558297154224275482) (lf 134700509888538) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3350935) (lf 936849883469054008) (lf 3350935) (lf 3350935))) (node (node (lf 125905692565637) (lf 8043744270026546003992) (lf 125905692565637) (lf 125905692565637)) (node (lf 117111747322053) (lf 1008923970718318656) (lf 117111747322053) (lf 117111747322053)) (node (lf 15772442819) (lf 1130511271360757822) (lf 15772442819) (lf 15772442819)) (lf 3522869)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490121) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368201) (lf 9150395794262824747036) (lf 1368201) (lf 1368201)) (node (lf 126458200178888) (lf 1035953265466703936) (lf 126458200178888) (lf 126458200178888)) (node (lf 16040911075) (lf 134704133767248) (lf 16040911075) (lf 16040911075))) (node (node (lf 253969) (lf 3424633) (lf 253969) (lf 253969)) (node (lf 7449485359) (lf 6863008549512073887796) (lf 7449485359) (lf 7449485359)) (node (lf 1695823) (lf 9150639019429028773972) (lf 1695823) (lf 1695823)) (node (lf 110621361574202983892762670) (lf 7453223278585886048278) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 954862087519273092) (lf 119852807749643) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 34638441930775) (lf 8043618185729653817398) (lf 34638441930775) (lf 34638441930775)) (node (lf 1531272257522516036) (lf 137997836812296) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 16577650871) (lf 828753596807315494) (lf 16577650871) (lf 16577650871))) (node (node (lf 4228112411) (lf 7822194189957278826520) (lf 4228112411) (lf 4228112411)) (node (lf 35738356244511) (lf 9150539925943575281722) (lf 35738356244511) (lf 35738356244511)) (node (lf 14832803997) (lf 1130504672680280102) (lf 14832803997) (lf 14832803997)) (lf 3162391))) (node (node (node (lf 2483134469) (lf 3473749) (lf 2483134469) (lf 2483134469)) (node (lf 90068884478223274941366282) (lf 9150395803058917769260) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027399305) (lf 918844283602698312) (lf 14027399305) (lf 14027399305)) (node (lf 1876169) (lf 7453232278088559411208) (lf 1876169) (lf 1876169))) (node (node (lf 113261375783050) (lf 85766202163211) (lf 113261375783050) (lf 113261375783050)) (node (lf 16040583343) (lf 954862082686713908) (lf 16040583343) (lf 16040583343)) (node (lf 16040845519) (lf 9150639022727563657306) (lf 16040845519) (lf 16040845519)) (node (lf 16175194289) (lf 7674755344256643710998) (lf 16175194289) (lf 16175194289))) (node (node (lf 31337759301641) (lf 1117004867103031372) (lf 31337759301641) (lf 31337759301641)) (node (lf 9076653869361651925142) (lf 1080963973643763766) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16577716439) (lf 1103496267310956556) (lf 16577716439) (lf 16577716439)) (node (lf 1941693) (lf 8781505956480817807402) (lf 1941693) (lf 1941693))) (node (node (lf 2885984291) (lf 7379517368183718068248) (lf 2885984291) (lf 2885984291)) (node (lf 35738356228145) (lf 8855491099955487916090) (lf 35738356228145) (lf 35738356228145)) (node (lf 123710025195735) (lf 1130514568553513002) (lf 123710025195735) (lf 123710025195735)) (lf 3178789))) (node (node (node (lf 9739988966106397196292) (lf 3293535) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8633913991695749628042) (lf 918828887084367916) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 129207314800843) (lf 9150593976835685220424) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407546245291) (lf 999873890375893000) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1712273) (lf 94566456066059) (lf 1712273) (lf 1712273)) (node (lf 16174686381) (lf 900818889976905780) (lf 16174686381) (lf 16174686381)) (node (lf 132506252353743) (lf 1080989263351119972) (lf 132506252353743) (lf 132506252353743)) (node (lf 2007251) (lf 7453367395972985421850) (lf 2007251) (lf 2007251))) (node (node (lf 50031738740763) (lf 1117012562409111563) (lf 50031738740763) (lf 50031738740763)) (node (lf 12416639157) (lf 9150548930943806783542) (lf 12416639157) (lf 12416639157)) (node (lf 53332287332377) (lf 1130525562327777302) (lf 53332287332377) (lf 53332287332377)) (node (lf 794689) (lf 8781560002974881234992) (lf 794689) (lf 794689))) (node (node (lf 10773132750418740527108) (lf 83571339952152) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1613893) (lf 1035940071326974016) (lf 1613893) (lf 1613893)) (node (lf 1859683) (lf 1130534360165761072) (lf 1859683) (lf 1859683)) (lf 3506477))) (node (node (node (lf 1155085) (lf 3457387) (lf 1155085) (lf 1155085)) (node (lf 97318390243469) (lf 918828890439909420) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510062301387) (lf 9150611993433217990732) (lf 121510062301387) (lf 121510062301387)) (node (lf 16175177901) (lf 7453313345080875483148) (lf 16175177901) (lf 16175177901))) (node (node (lf 14295474323) (lf 1116992772475125814) (lf 14295474323) (lf 14295474323)) (node (lf 12550824083) (lf 8486511179185817124916) (lf 12550824083) (lf 12550824083)) (node (lf 5839167571) (lf 1130493675550572552) (lf 5839167571) (lf 5839167571)) (node (lf 2007221) (lf 7674728330355460833316) (lf 2007221) (lf 2007221))) (node (node (lf 156132597514252) (lf 1080992560946429959) (lf 156132597514252) (lf 156132597514252)) (node (lf 105015911211163) (lf 900822184887844922) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245066955) (lf 1130494776941264932) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227913) (lf 882809986475393086) (lf 3227913) (lf 3227913))) (node (node (lf 10847144907794593103878) (lf 963853891597418520) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 117111747289221) (lf 1080981565829988416) (lf 117111747289221) (lf 117111747289221)) (node (lf 195719848542276) (lf 138001460691006) (lf 195719848542276) (lf 195719848542276)) (lf 3522871)))) (node (node (node (node (lf 1597573) (lf 3293515) (lf 1597573) (lf 1597573)) (node (lf 12416491657) (lf 819740902544556060) (lf 12416491657) (lf 12416491657)) (node (lf 44535120437257) (lf 1053968763756265536) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175128805) (lf 138003608223832) (lf 16175128805) (lf 16175128805))) (node (node (lf 647179) (lf 3539321) (lf 647179) (lf 647179)) (node (lf 4228243495) (lf 7896026217641687826484) (lf 4228243495) (lf 4228243495)) (node (lf 6375989323) (lf 1117009264277127252) (lf 6375989323) (lf 6375989323)) (node (lf 132507192058031) (lf 747680007421476886) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 84023517438318590189256710) (lf 128649974513675) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 65424633159703) (lf 8855274924974350483510) (lf 65424633159703) (lf 65424633159703)) (node (lf 186922882998340) (lf 1130534357481406472) (lf 186922882998340) (lf 186922882998340)) (node (lf 1693419988264353848) (lf 7453340380972290916390) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 6375858207) (lf 9150359763266782461976) (lf 6375858207) (lf 6375858207)) (node (lf 34638576148511) (lf 9150548933142830039098) (lf 34638576148511) (lf 34638576148511)) (node (lf 53332690034775) (lf 1130514568285077542) (lf 53332690034775) (lf 53332690034775)) (lf 3293463))) (node (node (node (lf 1122437) (lf 3408215) (lf 1122437) (lf 1122437)) (node (lf 129204361732267) (lf 8043600165833586163756) (lf 129204361732267) (lf 129204361732267)) (node (lf 58829979639883) (lf 8855392028460266979400) (lf 58829979639883) (lf 58829979639883)) (node (lf 2040009) (lf 7453313342881852227592) (lf 2040009) (lf 2040009))) (node (node (lf 5435957261) (lf 85770362912779) (lf 5435957261) (lf 5435957261)) (node (lf 62126769446957) (lf 1026919677798383668) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843434569) (lf 1117012562812010586) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057660081) (lf 6272631660065350516762) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1253527) (lf 1053958868151468043) (lf 1253527) (lf 1253527)) (node (lf 1515577) (lf 8265042165009354391606) (lf 1515577) (lf 1515577)) (node (lf 53332287348821) (lf 1130488178931875862) (lf 53332287348821) (lf 53332287348821)) (node (lf 8523735103) (lf 7674755355251759988778) (lf 8523735103) (lf 8523735103))) (node (node (lf 12013838499) (lf 837753097870065688) (lf 12013838499) (lf 12013838499)) (node (lf 1441187619047669808) (lf 1116994970625966138) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1008928926708973774) (lf 1130534359763107882) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3211559))) (node (node (node (lf 9740205143287027277830) (lf 3375461) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 24741897609229) (lf 1035922479140831276) (lf 24741897609229) (lf 24741897609229)) (node (lf 8634058124478226456714) (lf 1035937873914544200) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 131407411765419) (lf 693631314334793740) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 3422773267) (lf 918833285130780683) (lf 3422773267) (lf 3422773267)) (node (lf 1466419) (lf 7896161325630509187124) (lf 1466419) (lf 1466419)) (node (lf 123709085556881) (lf 1080990362862747750) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023635) (lf 7453232293481722200100) (lf 2023635) (lf 2023635))) (node (node (lf 85232590957989897410068490) (lf 119856096591962) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16711622839) (lf 9150566945342316298294) (lf 16711622839) (lf 16711622839)) (node (lf 66526963769417) (lf 1130496975293464602) (lf 66526963769417) (lf 66526963769417)) (node (lf 3219847) (lf 855785090176237624) (lf 3219847) (lf 3219847))) (node (node (lf 15369281699) (lf 9150485864056349065240) (lf 15369281699) (lf 15369281699)) (node (lf 55530505183301) (lf 963886874261880896) (lf 55530505183301) (lf 55530505183301)) (node (lf 7181492323) (lf 1103492971728814136) (lf 7181492323) (lf 7181492323)) (lf 3244337))) (node (node (node (lf 81000833945388945089052676) (lf 3244399) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103915460010125) (lf 963864886713696300) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793849485) (lf 8265105231896812109908) (lf 121509793849485) (lf 121509793849485)) (node (lf 8855504637150434525356) (lf 7453340366678639755276) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12147957893) (lf 981886982677020730) (lf 12147957893) (lf 12147957893)) (node (lf 1387139475112869924) (lf 1026919679543509044) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 5839151123) (lf 1130496974085505032) (lf 5839151123) (lf 5839151123)) (node (lf 8121147447) (lf 8191264186018032074788) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537361549) (lf 128652189614186) (lf 10537361549) (lf 10537361549)) (node (lf 9224227824150619963546) (lf 1008908577555349562) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956933029675162) (lf 1103483074781839396) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178765) (lf 999903577189843006) (lf 3178765) (lf 3178765))) (node (node (lf 12282355879) (lf 9150593950447406153752) (lf 12282355879) (lf 12282355879)) (node (lf 7822338331541218279556) (lf 1026940568519524416) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369789637) (lf 1130514570298343492) (lf 15369789637) (lf 15369789637)) (lf 3473723)))) (node (node (node (node (lf 1335443) (lf 3490125) (lf 1335443) (lf 1335443)) (node (lf 1515697) (lf 1080949679992602652) (lf 1515697) (lf 1515697)) (node (lf 1477229061188648968) (lf 1080992560946430016) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 16175128777) (lf 7453115184498247565320) (lf 16175128777) (lf 16175128777))) (node (node (lf 647215) (lf 3383707) (lf 647215) (lf 647215)) (node (lf 11879702695) (lf 8855256909476329340980) (lf 11879702695) (lf 11879702695)) (node (lf 1712335) (lf 1035945570495938646) (lf 1712335) (lf 1712335)) (node (lf 1080995317913600174) (lf 792716003695263766) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 118207768879251) (lf 131950724382784) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015777091735) (lf 918834384642506806) (lf 105015777091735) (lf 105015777091735)) (node (lf 1098999269653364932) (lf 1130494775330652172) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2056379) (lf 8781559997477323096102) (lf 2056379) (lf 2056379))) (node (node (lf 15100747921) (lf 810731500105793560) (lf 15100747921) (lf 15100747921)) (node (lf 96114251527134608856825886) (lf 8855419042361449857082) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 69825364451415) (lf 1130525563401519142) (lf 69825364451415) (lf 69825364451415)) (lf 3244315))) (node (node (node (lf 11074117765) (lf 3342681) (lf 11074117765) (lf 11074117765)) (node (lf 102816082649251) (lf 837764092986343468) (lf 102816082649251) (lf 102816082649251)) (node (lf 99740291233317385855918090) (lf 8855401035659521736776) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 58830516477995) (lf 7453340364479616499720) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 9731940489) (lf 954857688331354156) (lf 9731940489) (lf 9731940489)) (node (lf 11216124835161333678124) (lf 1116991671687970868) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 62128917192777) (lf 9150639026026098540640) (lf 62128917192777) (lf 62128917192777)) (node (lf 974899) (lf 7453232287984164061210) (lf 974899) (lf 974899))) (node (node (lf 12416393367) (lf 1053959967663112203) (lf 12416393367) (lf 12416393367)) (node (lf 35737953558553) (lf 8043699250522946633782) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332287348809) (lf 1130500273559961622) (lf 53332287348809) (lf 53332287348809)) (node (lf 1040497) (lf 999892582073565226) (lf 1040497) (lf 1040497))) (node (node (lf 15235080355) (lf 918817891968090136) (lf 15235080355) (lf 15235080355)) (node (lf 13624713411) (lf 1008916274136809536) (lf 13624713411) (lf 13624713411)) (node (lf 122610177982670) (lf 1130511270421233712) (lf 122610177982670) (lf 122610177982670)) (lf 3162411))) (node (node (node (lf 106507) (lf 3506533) (lf 106507) (lf 106507)) (node (lf 1351106279510409228) (lf 94566456229932) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 44535388921925) (lf 9150666034429723279432) (lf 44535388921925) (lf 44535388921925)) (node (lf 9224435015574619766954) (lf 7453232280287582666764) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 1466515) (lf 1053941275965161483) (lf 1466515) (lf 1466515)) (node (lf 12282405043) (lf 8043744285419708792884) (lf 12282405043) (lf 12282405043)) (node (lf 132506252353681) (lf 1117021358905032810) (lf 132506252353681) (lf 132506252353681)) (node (lf 2056371) (lf 7231916400593078714404) (lf 2056371) (lf 2056371))) (node (node (lf 120409073868947) (lf 123153758814219) (lf 120409073868947) (lf 120409073868947)) (node (lf 16711622809) (lf 9150611981338590085174) (lf 16711622809) (lf 16711622809)) (node (lf 103971162662587912732344344) (lf 1130511268944838682) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3285391) (lf 882806687940509752) (lf 3285391) (lf 3285391))) (node (node (lf 15369347237) (lf 8265096191712208519192) (lf 15369347237) (lf 15369347237)) (node (lf 117111478853827) (lf 1080980466318344256) (lf 117111478853827) (lf 117111478853827)) (node (lf 15369789603) (lf 134702523154488) (lf 15369789603) (lf 15369789603)) (lf 3391797))) (node (node (node (lf 112711552835717) (lf 3482023) (lf 112711552835717) (lf 112711552835717)) (node (lf 8707655931444491223180) (lf 9150593961442522431532) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306155323533) (lf 8412724220483030745172) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826572574823) (lf 8781532961585907662860) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14295474309) (lf 1080966172666970119) (lf 14295474309) (lf 14295474309)) (node (lf 12685058227) (lf 1053941277307781172) (lf 12685058227) (lf 12685058227)) (node (lf 14295916691) (lf 1130504670667014152) (lf 14295916691) (lf 14295916691)) (node (lf 7986798679) (lf 6789167522324991524902) (lf 7986798679) (lf 7986798679))) (node (node (lf 1286285) (lf 136347898544135) (lf 1286285) (lf 1286285)) (node (lf 12685107373) (lf 1080966172667019322) (lf 12685107373) (lf 12685107373)) (node (lf 15101305051) (lf 1103496268921569316) (lf 15101305051) (lf 15101305051)) (node (lf 3293453) (lf 936859779073704010) (lf 3293453) (lf 3293453))) (node (node (lf 1035927981531652258) (lf 1035911485635477528) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14430052547) (lf 1117012562409111616) (lf 14430052547) (lf 14430052547)) (node (lf 1892455) (lf 1130525565414785092) (lf 1892455) (lf 1892455)) (lf 3244351))))))
set_option maxRecDepth 524288 in
private def p34471 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e143ab8813215637342b18cb1088219fc1dc8cad218318d420550bfa072356485b8299009a1ee43ad8787014206448558dcca17b1c7c38d806100c635646d19023054e42ee00f824ea17342dc14c804d01421e1c3ad87b92166013438f871b03da02640d58da3054e093a859c71f20ed423e838908ea14f1c7c85383a6a15f1c7481c8d59032242a46e650a7a122024c8578dc71b16418481f8da303620a64026830b03da1ee43ad8787214e42ca85bc71d0e36126485acff11b8542ce691805f0e3a3eac6e6849b014202cc67d90b1806e10a47f250a78e3a429c81c8d5903223eac6e650af9b16418481f8da303620a64026830b03da1ee43ad87871a46017c05b84950142429c81c8d59032242b46e6503980d240e2856c4ab21571c74854c5310b7d429e84790a581ba408a851cff11ac54286027800102290b0e05e84950585427e03a82bd0ef2427644d87d4a13701b424e80aea13322243c950978f261f66444878685870284354878b05861d8e3b187d8a12b01840318d56a12702f405c8d0aa1230aac828508f9ab2063469f508d9aae063469e502d80ce05fc816508b902610f2844c8990f1d421e0279031814240c43b5508590f21e82841c71f0e3606ec127508188420fe283fc2a7075141f61539050a0f70a2c026871f01421e1c3ad83a70f720c2c0f65079813241de18583a6933326643da502f8e3a40bc81b8e13205640ea83ac18d0229024e049906f0e3e1b7c36981370752050c833c2ab0661024e049906720e705fc0d0507182ee414a837c71f074d41b644c87b48127024c835d05720c141a644d879ca0c31c94390871f0e360a04142806b054e4182833c71f20cb02941d45063850a41860da824ea0bf1244827505d8e3a416e38d8ff0a0b3226c3c250578e3e415615083a8a0930284824878aa0a71c7c38e816580d20592049c09320a31c7c1d4504d81b60492049c0a5015240fc6db80930542373c1298d8704aa34d401f817f010529f63ca88790f7529de08a804f14131e3c4ccc8990ed5024e38e809314fa1d0c52948d188ba10ea049c0930e3e1b4c36583a70752297c056904d063e37944688a77024226641a587191519234638f8a4b11a240e46b6814d14121c7438d85210b7e38742cb8563150238340cd845b0042049a826c71f01260ea41558a5f074e1b7c369833106ae1d245465041913e220281fc71f0e364096035903e857f11cc22b409381261c7c1d383a906160c9c14382a1054e36846e78db7009a06c40f687b50ea61f4c3a1873f057d024e049871f0e3a35448208e1d075202b415385bf1b6e148482680d301aa4092827cfab1c253f460368fd0a0833544049871f0e3a167c81485631ada01a40b3904101a636dc826c04b0e3e0e9c1d4830b050e0aac08d8da120971e5c0d8904983da411e3b187bca0531c7438d9028a08b02b41d4486b913a21aa821c7bd01421d8c3c550398e3e1c7481c50418e3e1c6c81fc2a7049540ee7d58e1c81271c7c04983a893231c7c18f83a6813306c40f6409381360264049808f0e3e1c7405480ad05560a84153903b1b42373c6db8e1d036216fc1d3830b03da1ed43db87530eae1f4c3e082bd045a26446b6903d81ba059a4c8c71d0da61b2c0c6814f1aa20c7c0908de50e3226441a58a7aa0771c7c38e8195032235446b6903981c6059a81bc2bd206b0284819c7d3206322643c1502f8e3a1c6c05e82bd0fa61d4c3c180a1092240a2816c03d010540ae38e871b092e40a67f88e0ca04f1cfc54650259ada408e38f871d00d2059a810c6dd0da6102c20684ab0a69407e25585cca03b1c7c80dc2af07511fbe37683e70b1a147a3b4c7690fdd40663768718837b06f40df86e6a02f04841985015829a05b23efc89d0fbd404e37f8524a02306e401247e9913e1fa2807c4f10a210c660898318910b2214363500d8f5220b6448882ca017210444f87a6a013211c42a87f8a00f20a4802c89f108120d644f8834a0071ea43f0c8910fc1400600f80210bd53ffe15382469ffb0a9412444eb8cce160c226848289c3138405384ea9ff714e47fcc4ef0a1d3fde009802107ed06de0db81b51fd53fd61ba8feb00d606d415382489fe70c0406f81049f6f0f147db4ff180da12941e2845a9fdf04dc06d81049fdb22643e943798e3e0dfc1bc4feb8e3e0de27f4c4ab0a6216da7f3c40b0e1610227f2c0c7028201727f1c8790f293f862528fdf88163f76302860b0dcd3f6e1be82e106113f660558024837306dc0dc86e69faf1c2c252840a9fab12942044fd380da1c6c6898fd1894e116a7e7c0c7027a06827e6c4af015d3f2e2c484889f931b543708534898b12442624fc78ac23eac7d94fc5826e3f0e06d81069f8316242464fbf94be0dfc5c14fbd94ba0dfc5c04fbb8e361c7c5d94fb9819a0b527dbc06d094a114a7dac5cb0e653ece68385631a253ec629a870b1f5d3ea603683bf1f513ebe24f84211f5b0ef42054fab8b9212842dd4fa988da12742294fa7893e10a42044fa58cea1b743678fa38b220e1c3994fa18b221cca7cfc1bb048d3e764468859913a21627cdc6dd0d9e19d47ccc5890e653e5e37286d706aa07e41984f95886a15aa26ec4cd09ba02ba073c0e702c53e4e27e84ff00493e4616e838d06cd3e3e0dd82a503fd3e362cb84f30ac93e2e25d84bf18d5) (ReplayFast.packedGroup 6 0x9ac848871f0dbe1b4c15c88188eaf02f405042b984320ae23a9c89f0fe50ae602682b9056a09ac049875f051e1c7438d82231fe235246be8d07035a02e401587570fb20b0433d81ef0f6a1d4c3b5804f1f8f04c470447d9809a1c7c3e987530f6a41da3abc25104a640fc6d742b9856a09ac38e871b05723fc46a442b9a1221d7c13582b505721b4c36f871f074e0cc418580930e3a1c6c0258ff100c60a3c6cb81b101321edc3ab87c1045e094c10c8d7c8573417483e8dae856b0ae43ec90790362024c31e8fc7009a01943af828f0e3e1c6c1d3830b06ae02643db87570f8208bc15a8d1d98421cf461142b9812641e431e90351f8e1f6424c80650ebe0a3c15c818d20f6094c12a82191aa641c468e507b8362013485742b9809a0a3c38f82b8a0f3024c3af826b00ca12643ec8fc720f241ec81f80b1017a02e405a8db119ee34840a3803500ba019c04384d1035141ee81f907b214a423283dd07b035a08646b850799f8e1c94390907d043209f281acfc70fb2024c135875f206a41f469e503580ca0a3c39287210e36089c31e81b1044608646748d3904fa02e41298ae7045e2a1c33f8fe58f8242741604fc784d6424438f86df0da6206265ec2531a3921de01b8fe48fb309ac848871f0dbe1b4c3ec881986620e9a3ecc09321221d7c83e8d890c7a1c94390871b043209f46b78253150e1d0c52c426b8e3e41fc13547799fe2365a3b3c89b0ef11d6e81a82c08b470afc35d426b8126424413585a30fb21d7a15cc0a10f0e1d6c3dc907884d7168c81c909504d617fc3af909101261c8c390871d0e36126431e82b91aaa01348568d6b10ee094412982551aa6346c10d803f19d602e47e387670d7632b466e85990b9a32f23b3c067084e031424f8faf0816021c6af83b908ba00b46b4843d0832206402987670ee93f1e38d867f056e308a43bc1b1009a42f215cc0930b46424415c88769bff1c7405e8fab1b3121de31e871d0e3621dc8568d9e8573024c2d1863d093210c481c909504d61d7c147871b009a06c46ff90c705723f1c86687530fa61a9c16287430e9233743198cdea19b1e0c3df80a1029e08ca7e3c71d0e3632c433f90cc85731c7438d80b1017a02e415c90cb1f8e32c4866ccad0c661cf465750cba15a38427e3cfc7085e42fa864d0ad1a65431e0d8804d0c7a42f614790af8e3e08bc3e087570f6e41e2820c6c72082215a6ffc0930b4618f438e871b10ef158c39ac7351961168e81c909504d6024c3af828f21221c7c38e871b1b12355c0268ff1215a21dc6d78db5093206442b180a10f0a1e1c3ab875b0f3a204c3dc85a31bfe41de83b81eca11719fc33d8cb09bff094438d871d1fe236bc24c8721001200340d68153088210ec6b881690cf61a040398cb512ae348435d8ca9818a2fee01f80828b47013424c828f01421e143ab88130f061d4c3e9907b0582003433d844084d740e4049875f051e424438e871b1fe242b42d1826b1b1236d46ab8daf0936019443b804d215a36d438f819101421e1c3ad83a70f720c2c0f84877816202f405c80b51b6233dc8578d2084d71c7c38d806b054e092c135842b20c200d485e45a3a15a40e4049875f051e42442d187d90c7a2b9c6aa88771b3d2b9e031804d0362264453cc22f12d31edc4a3c89b0f8121de04990910ebe168c3ec863d0932089c031828f0e4a1c8438e871b0322158c4a38ca914f21894310827d03b608646578cad15ce21dc05090370f0e0d1c3ad8d8f0f72264243bc71d0e360aec5fd47d980c642b438d871d1fe240e46b18d971c1606440d8849b20f602c405e80b9016a381468390af1a591a2601a8c468b47018c856871b0e3a3fc481c828f04a2094c12a86890d520adc15c85a31ac6365c7058191009a264424d90428d1f1f643dc45a38e3a1c6c24c863d12d2168c02690c9128d168e24c863d12d2018c38e871b0b461d6c3dc89911aaa158c5fd45a38e3a1c6c3c3887701421a3c2d18bfa92d3018c6998d851b3e3844033803f009a0314043899108ba11ec3db8dff0eae0eec8454689a15a40e414790c7093218f434488770eb61ee44b48d9f12df01344c849698e3a1c6c4b7862112d2432c654496f8e3a1c6c4b78cad21972644864c5631aa9431e12a825100c642b438d871d1fe240e41478d2d1ac6365c705804d1322126c0c887b90eb61e1c05080bd1c0a031481650c58f0622643bb426b8e3e1c6c03582a7049609ac83050bd817e42f2861c067006a020a85fc037217b04f402e42bf893a0afa85cc787014109ae033871f0e360a9c12583ad04d60c7c11250a7894e16fa847c1ab049d26460d881ee8ebf424404990a7211e02c43af8991006a04f485bc42b00b942be01a813d188f10bc02e49919b1641f46d181b120723564058808d0532013438e871b19f602ec6e389911f5608946e6803f215e1d5c3db81ef0bfe3fc42138faf1b8636fc31e8563188e42ce20c8dcaa15f019c85b87c11026127c15f8dc30c7a158c117843f04a2117404342bf80ce1c7438d82be8ebf423c058808f214e024c8488d8b0532013469f907d1b4606c483890b31ab207b406a87bb0ebe1e5408a90ab825a41ca847d0a700ce42446c58093217a41f46d19051015a42ac84790b8a15706c485b8299009a1c7438d90391ab242fc0f785ff1fe242bc6e180a10c7a)) (q (ReplayFast.packedGroup 6 0x1f12875c827100a1e02874c7c710a21dfa873c73f1845420e03380c304de2fea7f6c1bb054a093a660c6b10d3d2a9e3a78cc094b342643e1488f9122223a47dc78b014120ae44e882a902f0b6c17c42c385b60da2100c817040223ec16149758446340247dc8fb21d51efe38d871f12e90b0e86d871b0e3e357416187bf12eb2a9c87e8fba8f7f436c6ae82c3071d0e6e3df8fed05790e3e38d871f12e90b0e1c782011ab2436c6ae828d102e0c2c0fb8d55009a29641548d6d1ab20a3438e871b21060ecc611839b0e7635ac7d58d65122e0b0a841cd6d1ab21c74390871b0e3e3eec39d8d6b1f56359435d8a798d522eba52cc04d1aae42544bbc1b114f202621c7d0db0402205c1c78d5d11f61c6c38f908312ee296452349778e4a1c84103827c92eb2a9c5be48fb8e4a1c8438d806b00ce0a04464438f9aaa08046ac90db1aba0a3440b87250e421c6c38f838f1f76291c47e88fb16fa0e4c1d78b15211e356c3dc835511121f0c1188d57049e06d414284dd818241ca1c7d0db21ce35541008d591aba205c36f86d3154e0cb41aa838f016202e405e80b5035233ac6b28d1b217e019c26e438f954e0c2c026828d0e3643a41c8838f12ee423c3de87b510a222643c587d305821a948778975014143be38d848f015e1a7c0678d6d092a3592847c04d0e361c7c84750e9809a1c6c38f8919057a1f5c44487b9211f02640f6908f1aad439e6aa8d5d0dbe1b4c38d871f1a6e0cd418a8aa7162933763dc81ec8403415c10048f9843e0cc2100c2010dbe1b4c47c8d5d154e087c8774a87843e0cb252cca8707222962553c71b21d21c6c5b38391165923e610f88f8953b1d3466e48f9a0721b7c369832f04021c6c54e8b2d18460e6447c8d42953b1b7c369832f04021c6c54e8391071a2d9a54ec6df0da60cbc6a188f9042a1c6c6e987250d961b7c3698309153a0d1c38c8b6491f3374c188820b1b21080639286cb0dbe1b4c38d871f1f762df482b88f92072087c1978b150726350c6e98311067236445538201061123e610f90e71ab9205e40b905711f143b644490e58f72026240bc8f9102e439410f90eca1fb0e4c58a50ed9aba1c6c38f8b7d21cf3eec36f86d30e361c7c1c990ef162943967dd87250d961b7c369871b0e3e40e410f832f162a2df41c98d431ba60ce41888aa71b22081c18448f9902e3eec36f86d30e361c7c86d88f9207243948768dbd21ce2df2876c71b0e3e2df487290391f761b7c369871b0e3e43b4873c393162a083419a50e584a2438c81c8fbb0dbe1b4c38d871f065e2df458a839321ca36f247cc81721b61c6c38f8d5d1ab223e46ad83af16f923e66ac881721b6357438d871f11fa3eec128871d21ce029405688f91aa6094c12c8d571a36093415480151ada021c39d8d6b0b7643f45d782b716f943f639090f789aa1aea47cc81721b63564873871b0e3e23f41288203042e33ac05c90f71aaa02b46ae8d59051a1c7c38d88fb11f23eec6ab82b1036243e611987c30f82222444d87b90faa02644c883930bfe43d616286a50d35439e38f871b102e23f4128824b1aae094c10c8d52a1c3081c1984817a1b6205a837c2db05ed205e40b90f51b7a087c40b906f1aba40e4870874321cd43d640b8d5d21db094487190e59b4e0954876506f902e439487a830b20de09448718da72072350c18890f904ae43b287dcde9093237ca871c0690e361c7c87150f99ba601a4128871b0e3e35e41088dbd20e2349c12a8da721ef06d412650f5861641bc6c890f5040e35e287ad023061641bc03482510e361c7c00f824d1b4e094c1058dbca1db41c469350e58616205c38f8d5d21b20eb240bc71b21d2205a871c24d003e408a40bd0e307161b7c369871b21ea0e4487688172072439240bc2510e361c7c6ab881700d643c287ad0e30716094438d871f12ee438481c8d57102e43c60d5824ca1db1c6c87683571a3943b638d8b2ca1d71c7438f903c902f094438e87210e361c7c6ab806b049a092c00a8023036a06ec05280ad050e0a74154845b1aa635546ac8d6d1ac6096402681ed00ca126468d87bd010e214422e878b102e10f41dd8d5f08f6359435d80bd0d5202841cd8cdca1c70e2c87190eb21da0e44878821921e21b7c369871b165a43ce103832ca1e309446a98257205a346a876c38b0e362d9c8768d5304a6356410f86df0da643be105832ca1db0e2c36f86d30e3608641968d5b040235641d78c22a1d71c6c87450e38e36438c874c399071a308a871d039071643841c890e2a1cf40e436f86d30e364392871d0390dbe1b4c38d90e321cb0cbc59650e3a072438438d8b2d0e360d5c39e8c20a1c31b7c369871b16ce0cbc1ab8c2321bf1d2466f50dd80d240f286dc71f0752436615782a104d5435e16e839906d140b6060902ca1ab1c6c15784a321a71ab434f50d19aae18f46b14fb39f6633aa867c71b2139433625180aea18f12bc2dd4779892e1de285ec31f075942be05f90c2a11b4074846509d8d46188434f508d856609aa83ec31f024941ee0a380c7034141e605090590f8141de44c87be997b1d2452f47f38fe632f4690503f8e3a1c6c7f88daea06b22243dc4819817202d467247f384b209546b847d991121dba3afc63d1b2d0ae638e871b09321de215ac04b0142425c08d426ba1221c7438d82b50ef2) (ReplayFast.packedGroup 6 0x376409f904c99bb01241d08cdd0ffd0c7615b902b00c206441d682870092158c14e8dc3017202843c188990ed638341538de90e760c7448385ff1f5e37dc016805308323822483c0a10f16214443d86a70d190eb618e82b70ac63834815819100c201246be8daf052a433c4838de9230a02843c38789111221e43dc880121220eb28c2c0b92309241e6d7871f06ca1cec4839143819e02ba867c49f063935f615b85631c1a40ac0c880611afa433c1934d7d817202cc6e191131a590c7615b85632056064403080491c0a02ec18e828701421e2443c8801228636bc6be917fa1b237a26bec0a50ac6381470687210e3e0d9439d917f053e35f28bfc56322fe38328a1d02b00c2064470280bb00920a1c050878311321f4c70682a7053a37a46e186a923190c762b18e0501760adc706902b03220184024831d064e36bc14a80a10f0e1e2444488790f7220041d69143212237a28a1ce051c1a1c8438f83650e76241c05780cd1afb1aec6e186a917690eb614a871f1b2e35f46f483ad0616465a6bec29503221c7c1b2873b120e0e7c05780cd0766370a193c0490e361c7c0358fed049e365c01181ab036a0a646be80a100561e0c82188990bfe450a18ec5631c0a02ec15b8e0d2056064403080490e3e029c8678daf052a02843c38789111221e43c987b9100246448b783ad0616465c6cb8327063a45c46ec80d5025e04528cbc049013146462b18e0d1c0a1c841b2873b22fe46448cac20b0d75464638f8bb50d52082c6e1517f86ca064414a873b0742158c3918d97062a0c348b88dd9027e43e62e681a8a19f02ac15b85631c1a40ac0c8806100921c6c38f8fed049e365c00f81ab036a0a646be80a100561e0c3c3889911121dac3dc804f03da04b41858125075a45c418a8de8856f1c7438d8ff1056d3eee3ec87c2856f0adc8bf806100921c6c70590cf0946464414382a3055a0abc1548dcd1b3e37c46da80b90362063c8ca843721f23eea8cac4a300921c6c8ca9042a323434c867c2b71c160184024871b1c2202ec24890cf015a0a1c15182ad055e0aa46e68d9f1be236d40d8818f2321463e8c78782a2cf1f4c8c64d8580921c6c38f8fed049e367c0da829722ce361215bd0cf055e0adc8b751958bfe462e356869a856f462c8678563032245fc030871d0e363fc415b5193817202cc69142b785520ab41518287015a01246d78dc31b2e02e435681b10e361c7c34d85ff03de410c3dc85a111122ed43e187ff045a0adc1cf518ba19e0abc8b790cf055a0a8c14380ad0ac60644030871d0e36462c7f880490e3638146e18d970176124c0d891918142410c3c185ff231f226434d87d30d4a46361d982c4a317433c1548563207d433e25690cea30b415c6e151838e4a1c8438d871f00d6092c12780af036a460a8bfc14f22fe462c15791851be1462e38f9185075237c28c4c6a50589434e251871b21a545fe8bf9189055e45ba8c4d1890952433a8c4d17f0ac640746f4518580c21c94390871b0e3e0d946da806b1fda0aa41259181049e367c70581ab036a0a5c8c491851c214626024871b0176124482185ff095a1a8a8c3c0c1015d45fe2b1814f00c21c94390871b0e3e0d948b6806b1fda0aa4125824f035606d48c0917f230b127c34f80af0d62460e0628284a3031c7c035871b0552093c011871d0952116a8bfc0490e3638146cb84ad0176124c14b86a322fb17fc821517b89461c6c15490d2a2cf02840159166a2f31cd46f451779aa237cc06a836502ad45d66a18d4922e7457422051338e7644ca8b0c3650e361c7c8b051719a9e158c6a4515f9aa212646a45131a2620a4c14a915f1be544c68838da722be44c28b5d13122d545be38e871b1be23fc42b18de8a2db40fc2b18db4a2d7369c14a8df2a2d31cec1d051678f0622643b58052a2cb08048688d6c888318f42205131852644c28b1c7d91049458631e87371765457e38d912ca2bb0a4c1b2800b001a055c21c8232a2b7094c6d351598f0602828abd135051a369a8aac71d0e36125c8515033a0660b128a9c71d0e36125c8a8cff11bd1453e8a78299053636428a7cda1052e37ca8a6cff11c15450e3b59142a2971ae427451498c7a2e72821d04303dd1cd631e8734a25344a405051478c7a369a8a2c67904d5450e205841300a5450644e888391061b1a66ec88919b944ae38e871f22560e341c98ba0a27f1c7438f8b2518020e645ba5139809244e2818c36507391f5e3ec87d680af40c402b513d883237ba89dc04900ad44e6015804ea26f36dc1308d86a26b0a4c1448dbca26718f470547798e3a1c6c3bc5131853636da897cde9061e3762896c6090d4529de02490a110a21ef40f68009000629da850c0490ee61e5c850502b893640aa347c68f03e144ae38e871f16b20e4458751298f12449e43c8800a24b36f418a8d3ea24703540c6806306ca0c540a89103224342643cf5059801e028482c8754a23f1e2c116911d90a21f1a88dc6af0d39446688c8d6c84c306d4130511986ca36da88bc29d1b11445606d907ca227019c38d871f04ca092a888c2a30d5e1a7a887c8510f45443686280a0a2171e1405051099b460d946de510780d63fb2130c71b0e3e01ac130824ca20b1f643bd510381aa0452880c365045943fe031822ca1fb0a741274fed8e361c7c7f650ef90f2))) (q (q (ReplayFast.packedGroup 6 0x36146f881911fe212b46f4914f012602843c187851132226c3bb88131c12001470b87358e6a369a70bc71b0e3e1a9c1258d2704a2118403c4e09888210ec6d384610d4e349a6c2c48f00ae0184024871d0e361c7c0c784ad229e02843c28789113621e4409884d1fe236147048e17228a0d942208ba1232f1cec705514589621c8c38e872122621cec2d484b9087631a481f86a7091144c67058db508761a9c2308d329c2f012402b84ad091e01840c7914f014238243c48879109a44c46c2841b08261e1c44487b90772003470b8521081a17fc0f74e17831e123c4008e169c131e1444d87c10f3a063c0309029226e45747045131831e123c6cf90911b41361638d871d1fe21e2443c884d0f0a226c409818f091e015c1d68e091b0a424639d85c50b5136160c7848f015a02ac02b80611b0938263c2889b10261e740c7848f014e02ac02b8061205244dc21d836508ba117c23081551c0634d40b48041010936166c28e0b088236d2400c73b0b590eb63c188990ed634ea0a5cd270d4e369a02bc14b075a015c05c80bb22e2415c7e3405780ae42447044057a262465c8a2805702960eb44005197a26219e41d6871d0e36465c8c6cff121f544c61d68093203a382286ad0d5012538260a583ad22e2015e70483ad00ae46140498495226242446de828f231944c602b829f20ae0eb47048057230a024c24a91312319015e1d68057012612542199197a29e46360a5871d1c1216fc29083ad00c201246f7d0ad1a8637bc06a818d0262425e0509097022d015e704871b00ae0a1c84e4057875a1c7438d901d00ae3fc42488de880af052c1d68061009242b46a18def031a04c420d8056a2e31c747d58dea90031c747d58800a2271c7438d845b80da116a704c4ab02950eb60a5871d075a02c405c80b301763f1c70483652226019c255917120ba3eac8c65191862a18f458a518d89560e2c2ca86df0da61c6c38f8e052196352c6cc8335062a0c7458a863d1c2545c614f80aea2271c747d58d309f8f1c747d58dc69c131c747d58d399a621a9c6d84b7d8e3612548899028875b1c7482d83ac8f7f105c26043ad875a063c0a5871d1f8e123c3df90ad1a9238240988b7d230a383424a8d3896fb35241498df31b2d1efe0a583ad1f8e1c7424783650932124421b87bf230a413a3dfc38b0dbe1b4c38d871f215a0cd43df8b7c9f8f0eb4149818f02960184024871d01421e1c444879322e2458485684ab1a9216fc06a85211f8e045a8b8c3ad052601840c7804901421e1c444879302961c7425585bf0a4236748c2890722e20adc8568d48a30b1c6c8894d9d8e3a12ac2df85210092367406a81170262386a8b8c71d029612ac2dd85c10b7e14841d6829300c2063c02480a10f0e22243c9878511361f043c1889910420d942ca871b120e06c41198435056e367482f869b0d4a1314892cfab1a97432c6a5505f809245f26ced0ad1aa10ade0c78061056d34ee024800500a50eb638e871b1fe2052c38e905f075a125424c8d399f5638121d6d05f0536063c0a5806100921c74050878711121e4c1d69107215a12ac69e85bf01aa148408b81311b650eb682f814b056a45c40a5818f0536018402480a10f0e22243c983ad120f012438e90ad095634ec2df80d50a42045c0988d9c875b01ac14d804901421e1c44487930f0622643e9838b0e3a1b7c369871b0e3e461405685bf0a4242b419a8119075a093412882bd05821efc33d867d120d0eb63c388890f721e0c44c876b0092008c0d581b503de07b42ff8315204234e420983ac823301248928dcb1a7e04c408c518580d61c94390871b0e3e092c12781b5050a12ac8c3517f87660af28b8c06b02960a742559167819a02ba15ac29b00c2063c38e8d89215a12ac15a8d3ca0bf052c888871d1c1a417c6db806b1fda36841c5914f031e018438e90ad0956354415ac5bf01aa0c5429082b4a26f1e1c44487b90f0622643b58db700d63fb46d0838b229e012438d871f226e0a740d69139049e07b4096801f06160c540928d50a2231c6c257911122270ab48965111895e063c3aa8d7d215a2ebc6c48db31a7a433e0988df3862a29da6bec28d052e362a66ec71d095e16fc290818f00c242b45d78d89056e34f25d7c71b055242723aac4af063b1c6c88842b781aa0c5415a414b8e361c747f882b7063a38740308e0b029602e40598dcd1a66415c6f886a71b6a18f41b2820b0e361c7c5d980b91b9a02cc69986a71b6a02ec70880911c3a367c0d882330f8622243dc87550cfe1ae45d74755812201244c846a7853a444a0a5c31d1c16052c6f882b70867415c135414b856e0c7470e814b220e45846da414b856e0c7470e849900c2063c024829b01421e1444d87c11b3e052c6da863d06ca06c4119414b863a0adc70e849900c2063c024829b0142052c6e686a7053602843c1889922cd052e035878511361d543c188990eee0c7403080490e361c7c14e91130496093c6998251035600a41cf80750866052c0074801a0ae37aa1d6c02b00a5024e0498df2863b1c6c38e8ff106390e7e0148078863b158c1d6917f0ac60c746d783ad050e0adc706902b0322018402483650e76337414f8dc3017202843c4887910020ecc1cf4cdd856e158c706873b063a36bc1b283ad050e06446cb81b119ba0c2c18a830d22e2) (ReplayFast.packedGroup 6 0x35c8a78061009202843c388890f261e1444d88130f821e7438d871d00ae12fc7f88cad1b0a16fc4838d9d056a14c429082b722e932b625f84b105721c8406b86bb00ae32b4883916b2122063c7f650918e3a1c6c0498da70d523fc48a44fed80c20124050878910f221343c2889b10261f043ce878311321dac88384b105721c8406b86bb00ae052438e871f095634ec8488b9a995b12ac660871b0e3a015c06b84b105721c8435d84bf1fe2453c05680ab00c2012438f8fed012637a43548cad0eb618f4128824b1b4d3fb602b80d709620ae439086bb095602b4055871b0e3e3614127824b035609446d58da11106367a6d5c061009202843c388890f72015c81b81ed061644aa6c2c061009202843c2889b10261f043ce878311321dac25882b90e42035c35d805702921c7438f8d3b11062e6e8148db7223245748a38b9f097610ea441c71d0d521cec65a44bf89620ae439080d70d76015c03080490e3a1c6c6de8dcf226e063c7f8829b00d63fb46e180a11b161e1c4448793173604646e6873b110612fa08cc71d0b7e14c42908118897f063c0308049053602843c5885110f61e2443c884d0f0a226c409878311321dac02b873b0b521a3425f84bd1b092e6e15c806b1fda362c14d818f00ae0184024871d0e361c7c05684ab049e37340d5873b2086220e658867b1969035e80e80d7095a461206bc71d095a035c06cc18f031a33048548d4281af18fc256805700c2012438e871b01ae36447f88baf051637a46d380a103621e1482f889b0d461a6c3ce881301520294352875b04a209541298d271af200fc043808308ba05a421f822b02a9035e31f867900ae0184024871d0e361c7c14680a10f0a226c3ce888306ca2e745d0815701b2035c3038b9b0bae1be444ec60122822192441c63f051a12b45d7914b0c0e104c20b840b077a36aa31fc6790572015c03080490e3a1c6c38f8dbd031e3fc42568baf1b8646146d191091b1635f40d88b9d1742417c050863f17361e1437c889b0c021e744328157113a036406b8882a2bf1aa4655514b80c20124050878711121ee43c2889b0f3a1e0c44c87d30ed6015c38d8d891b4e466c02985ff0002000c34d815703da1a941c682c4a29337a431e8caca28f015c0308049233944de38e871b0e3e44246e78b9d174244ce33e8b9e99571c7438d8cb5195a1a0465551179b7a44946e7504f895612b48279117064e34ec892c71d0e3e0d9439d8ba0a22f12b424f8e12a09f127c6d84e098a4201242988d3d1b66035409881169a771c7438d871f1b6a38747f883652292382a15cc20b057133060c781911be10ae682b82b88d1f000c02744e78d1e02821d6c29101310ae61d682b909ce1cd68b88df089cf0eb415c8deb01a2015c38e871b09ce1ebc0498ff11bd2252c057829d0e69252e38e871b00d6451c4a547af8e360a8c66044e7875a0ae4193c49f1bd50ae61d680570e3a1b7c369871b064e123c273831d1fe242b419a915f0f5e0ae418a8b590d0a2d4a3d7c71d209d139e38e871b09ce40ac70e84992299139e247831c864f063c0308049064e12ac18e914f01421e1c4448793120e0c9c1d684ab063a453c38e85bf0a42165415b9124864f0eb402b871d0e3e1ebc18e83271b3e36646d0873b01a22e844ab80af06ca445a193c18f00c201241d687af063a453c050878910f221343c2889b10261e0c44c876b00ae1c7438d871f1fe238241938365173a44cc5d043278e361c747f8818f00c234ec273903f053a0c9a69dce111b6a034489844e7831e015c38e873b1002255c2d485c1019a02bc14e8db109ce104c8a544e78b82015c030871d189634ec21d845d09ce36cc3188541196d38260c78061009202843c2889b10261f043ce80570e3a1c7c7099137205203441b281b122ba10ec47b8155045a1174039816904a2022469a47af831e0eb402b806100921c7438d871f015602b4256914f01421e0c44c87770ed61ebc24f8e111c261cec5d083651b6234e4130824f049600a46c08015003e06ac1289139039e01d409682f302d204126f7c3650e722e821d6d17d1c120eb403080490e3a12ac2df831d0a42453c6f751979136204a704ce0922fb123c24a8491063a40a2704c18f075a015c03080490e3a1c6c70485bf0a420c748a780a10f0a1e1c44d88890f3a1f0440987931b3a241c7f890ad056e45d415a80cd226301ac14e80ae88af01b422b4e0989560eb26c2cd3b08750eb602b806100921c7438d8d85228a0eb46f88d9103223fc46f4831d229e024c05087830f0a226444d876b102638241dc800d1a76104c89851458e3a1c6c249849122990eb66c280570e3a1c7c18e914f075a367c6d0873b1742255c1b28d89053a459a1d6c71b0e3a3fc4030818f009202843c2889b1026015c38f83ad083645f48a283651742465c70d51458f1221e442687851136204c0c7805700c2451489b517d882601840c7804907720034898d17d08150eb63c2889b0f3a1e0c44c876b031e015c0308049075a44c41b2919d82ae000402951978882465a898c71b0e3a3fc43c48879109a1e1444d8813031e015c030913722621cec2d485c31b660a741939199087612f465a519b809202843c188990ed6014c0019042a3331c6c38f806b0496385e16880ae9b0b015c03080490e3a1c6c05580ad091e)) (q (ReplayFast.packedGroup 6 0x1b4c38f8d99043e0cb46ee830d161d001615c809d04d6001404e871b091e0abc84e409d800a015c38e871b0e3e036404e902b056a035c1b28b9d17421a1481d40d7800a027438e871b23190276346809d055a434a04ec00501ae02748a98734813b1a3438e8fab0b4a015c06c868d000a11041b280571b3e027404f806100921b7c369830b065a02641aa87bd10a21e8c0aa80cf0ef305a40d045a58d1a03641b2871f00ae1c745d080050b4a2e4c3bc80cf0882015c04e809f00c2012436f86d306160cd404c81210ebf1ef442881a10f4605a40aa475b84aa2912346c0d9000a123c06b80570e3a1b7c369871b0e3e37ac8c283651b323fc470284971a96432c18a8335161d1106895913e81b3001438e80d920560ad422084991f561c7438d914c88831c7481d438b86aa0cb215ac00501ae1c7438d8e13093204667f88e0481b3001406c8da7207e125c8888db481b3123c5d7400b9b8e368c1549182800b0ae4002826b203a001606c80d70572015c03080490e3a1c6c4418005220e455c050878511361e743e0881302320ad41c58deb01263fc46f4894b0c7a110421f800b001a11740a9822f02d2094412a8d27018a02221c5d1571106018438e871f06ca23dc0ab81550716002406a8169045a094412a825320ba1a348ba9125215a34ea346cd351952361a1c5c71f0e3a2e8438d8b9d0e421aec8998e12856b046406b888300c2012406c82b9000a441c8ab80a10f1221e4426878711121e4c02b8da71b62413c15a8327884e183420742b59b6e015c2908e09100234ea08cc0d71106018402480d905720014883915701421e1444d87c10f3a1c6c15682b5064e04646f54327855a035c02b80610e3a1c7c1b288f702ae05540048169045a094412a825321a634c46c091850086029c04142b5855a441c38d8db10233128c896400581ae220c06c805700c2012438e871b0716453c05087830f0a1e1c44c889b11121dac3e9879d10261ee400281191bd636440498ff11bd2264422085ff07763ebc6f3411980ae453c38e871b0e3e0d945ce905d02321d7c6d0411981ae220c030805706ca055c00080d30e3e1c745d0804901322644027830b12ae04b40929176800b035c441806100920e2c8a780a10f0622643b580d90572015c38e871b000a37ac1938d911b4e3fc48c18de9014a04647d78de7005a44f4029411980d602843c2889b10261c6c38f85ff2086109c0d5800d049a10ec128845d0eb61a94272400581ae220c03080490716453c050878b10a221ec3c48879109a1e1c44487930572015c0028da11b12241c6cc849f1b3e460c400873b0b52029429085c10d19001606b888300c201241c5914f01421e0c44c87d301b20ae402b871d0e361c7c5be82b500d6046446880ad0bfe00144ab8cb10cf632d43ad863504a2102c011824c92af1c7438d871f0d0219fc6ce8b9c800b0364030804901421e0c44c876b205200147d780531c06106470d42b58716035c15c80570e3a0ac46db904f056a34ec39d895722852df638e87210e3636c435d8e1311a217fc8458caa91a301ac050878311321f4c38d871f09ce410c18581ab2256093412882bc823301ac06c871b0e3e046231fc24d04a21d6a08cc24f0232092a1c5c0d711060ae4030871b095a0e2c89a88d10c7e36440d8905f231518fe030804901421e1444d87c10f3a12b406c80570e3a1c7c1b28ba111ee055c0aa800902d208b4128825504a618fc02480a10f0e22243dc878311321f4c38d809920be0e4c87a48d181ae220c030804905720e2c89a80a10f0e22243dc878311321f4c25680d900ae1c6c6cc8deb0362026482f830b0d3644ac8c4438b895a0e2c5d78da687170e2c06b8883095a03641468baf207e36248a584130d5a018402480a10f0a226c40984ad00ae1c6c34f869b014a417c272800d11a1220e0c79171198118fe68f8ca91add0e2e06c80d70e361c7c6cc8db11bd60a5c03582a9049e092c0c78119835609446d540d98572036413580d90716035c15c8dc70cf2435206cc0d70572371c02b8061009236f40c7863f1b9e0a6c05087850f0e1e243c5889b111221e4428879d0f82204c3c9884d10f6036408c910722e6368a08cc49f1b7a373c14d818f00ae362c08c8dcd222e200439d8da30a4216a48c185c1014a1a3644186a50d1a109c2ff840e9107127c21384e881af015c38e86df0da61c6c38f80d7091e1254248914520522df480e8ff1215a37a46cb9111066a352425fc365062a2c3a06cc71d0e3642d206bc2b901ae09ac25882b90e42035c35d805700c2012438e871f097e32b406c910722d642440c780a10f0e22243c98b9b0d52220c5cf8d3b06ca38242df4b9b81ae0364883916b00c2012402b84b105721c8435d84bf2122063c05087851136204c3e0879d0f0622643b581490e3a1c7c5cd40d9995a1c7406c80d7229e12fc25882b90e421aec02b806100921c6c38f8d850126364484886a922be01ac2ff875b20863fb612890f09b0b035c8a78061009202843c188990fa612fc25882b90e421aec02b871d0e3e36143548cb5173e36761c882c49b0b361403580d7229e018402480a10f0622643b584bf2052368400280530836386a002c061009202843c2889b10261e7402b8027000a000400180290876054c6d58d3508ba05a4128808a9b0b) (q (ReplayFast.packedGroup 6 0x1d5a409c03500ce031c39187212186021c0cd8483100310b402e47bb83620d940268d7d00c21c94390825104fa08b410b87c31b76222418690e48ebf35f46d18db1017a1d7a3cfc4af0e3a16fc29085bb0b8216546be87250e461c8438d871f050212243cf83650f76371c6988255148e291421a8a428f7712443dd8d23017a0adc8648d188f7712441b280c7009a063c030871f016e118405082b714861e0c12a8257113234fc6ba8821027a00e4260841300b91e7e6be8da31a4236c405a875f892233723aac04d1afa063c273875506ca06c43ca8e1109221d7a3cac4e7006a019c06387250e461c842b1869f028e085c02e827d010e1094241475f80c2373405e80a10f0a226c3e0822d0ebb094481647559b6a16962b182230d3d139e39287230e3a1c8438f82810912139c1b286a70b4a371c70882550ac62912353c7250e420a0438e871f1a4634cc2b18a450fe6085c34fc6df0da60cb422045a58e3a1c7c2308a43171209542b18dcc89cf1c9439082810e3a1b7c369871f1b4634846da8db10ac611845358b8918d21fcc1cc8217065a2cfa130cd7d031e01840028cf31a1633dc67d804d017a12441b281b101421e1444d87c1045a094412a902d19c9035e026912280e3001438e8cf319d2345c7d98d13062a2002013c005004e08846754027800a139c03080d70e3e009c38d806b053a092c12886a704c2063c21c8221000a01c4683443981a2127c0574071800a345c24c8cf3009a01c206cc0d1094202ba06bc027095a1c6c14e91990d3d01c60028cf31a1633bc6728297005e118405b910d00f1009e013807122ca063c0c68cc1013b42b46a1407180e235743aa800a80e31d54660402781ae425400286df0da6169419a809d22ca1eec0138d011bd236440498d430c7a1d7c06a804d0e3a1c6c5a9916f095616fc290904b0235009e36f86d3066a035c38e871b0e3e0d940138d971a92383402681b101aa0c5458d8b150e761a0470581f3095616fc3de852110a21e5c08d40278dbe1b4c19a80d706ca204c064802710f60c548b08d50804f0d9438e871b0e3e239c4748b0f162a10dc2b180d90c7a10e406a8da11c3a12ac0d885bf0a420adc08d87950f2621e4444875d0f8a1e7c007822d02a2009c038825102d2020c69a487ba2c23682409c0050e361c7c6798ce92322345a3ddc09d22ca1b7c36985a5066a035c002871d19ee369c6c48d3d1b6e013406a8315102612ac2df852102361e5443c87bb042635c40d681ec90271c746da916d10031cec5ac475f862208746e944bf8dbe1b4c19a80050e3a1c7c6798ce91a023ecc25f45a58b4a02743af91648fff0b2c05747af9b420c346f2475f84421cd6002871d0e361c7c6808d071a2e0d9431e8b9d215a3eca346d0ed0ffd1a1609e90f88c7f158c002871d0e3e37bc68045ad8f1221e442685ad215a36d22d6c00519ee04f46d78db70932355c6d3871d0e76158c2d485ad13ea150c6d945a5800a088467b40d781ae0a4c1488d9081af035c6d344e78442340218ecd97061a3762100c22d001206c40ab8d970ac6367a02bc2ab0751001600290d920a200160028057214a35720a5c4af2309015e38e871b1fe2015a08cc6a90985015e08c8057220e42940a540578232015c38e871f229e43740028d6d029635646b18d5500ca1264100819300160ad68568d36840302e403580050402012438d871f01421e0c3c387891132222443c876b0f72213415a8d37062a139c0f6867b035618fa15ac0b9000a42b46b5873b01b601ac0028049056a44e40278d53004e00b40da8025077a357a15ac005215a35ac024812d024a049c185852103da16ac6b480030ab2014a06cc0d91aa104662569185095a015c38e871f21ba35f4002871d1ab2358c6aa80b9023216fc2988d371ad2064c8674119800a2ebc6ab81b100ca356405c80490e36002c6b591550142417c8c74057800a080438e871b013a046404980570c7a454202bc11900ae0a746d341198e3a1c6c7f8809d02321c7438f90dd05690afe211840a857341c469042b58e361c7c0a5806b053a092c0b3c2cd015d052e00291648233001408c80ab0e3a1c7c81e849f1ac9046610580050956002c04e914f01561c7438f903d0176123c05680ab000a0804024871d0e361c7c6b68ff121a2358c13086a7049601946a98d1b04a202840158461218a01e206cc63d1a79035e14b8d88813b12b418e4057800a1c7438d871f1aba369c03490bb02cd002e0c981971a9e40e46b54005800a002c80e826a8017415c002c005017602e402b800b01b202747e391171b99027610580d900ae001405c80b30176002c04e871d0e36035c8b88d27012637c415f917881b3015c00280b9016602ec005809d0e3a03647e38dbd1b9e373439d81191f5e36fc21390b31895046638e8005017203646de800b1b9e02ec7e38dcd0e76015c059809d2326127c05884270c421394625847b1b9610646df40d9800a02cc0a5820b01af015c36f86d3150e110204ec71d0e361c7c6e38deb1c2634e41b28b9d0c7a0462005c0050172015c04e84a30f5e36f4220809d09461ebc00280bb0172002c6de836500ae02c48c98067015e0ab46c5808f0122018402486df0da60c2c19a832d013204fc3af409d800a02ec05980b900ae371c6f58d3906ca082c6f5871d0dbe) (ReplayFast.packedGroup 6 0x2c6b6873b01260cb46ad83af0761002e6b5800519d6031c6ac8d551aba1b7c36986dd0016024c1968d5b0d3e0ebc1868b330b3e2c8c21790bf0a69002e6b58d5d001635540268d7d1ab23594344878711121ee404981159aaa01346ae86df0da60cb46ad83af061a23ac84780990552355a04ec4af0e361a94303869a812700141118cea80e3009c002806100e234046f48d911b7a013414582b1012643ec08a9171017a1aa404e8757045a1e0c3c38dd311322224410879304c204b409e8d430622440a08ac0051a0236f46c88df10ac608b46e990b102290ac66c88dbd000a34041589171063a086c6bc431d895e018418e809d831a027218ec1ad017a1244145804d0e361d5c82187830bfe226434d86a30fa61a94154915b05810ac66de8d91198237c42b1822d1ba60454158917b1b4d0ac66e986df0da60cb42b184971b220184365871d03620ac438c86ad16aa2ff41a08cb28563128c6c8828b009a0014680871d0e361a9434d85ff208602d415d8d27164a00d4188875b027a350a08acdf11982001468080c7051601340308deb0d121e143c3889b11121e743c982b11a8603541888153022a05a409681a08563031c3918684845b00144ba420185521a8a038c061004e001438e818f1afa08040388fab045a341c6cb8dc31c1a38140268495017a1aa405087830f0e226444488210f260984096813d028e352418e910284c3031c0d480370b82139a116c201004e1c8438e80711f561aec36f86d3045a0984158832d07660e3e25f86a9071e366225fc71f16fe309c1cc8b2e871f0e3c354867d1bba0ec61868b328563009c10080710e3a3eac116826109321c8435d8d7d031e0184002871f097e0ac46798dff1b32031c0a386a9035200dc2e0805d0826131c41388050f1a1d5c47f839112f50ac6030818f004e35f4100871d00e23eac39086bb045a126413084bf04461c747d580050dbe1b4c38f8d0b0d5242b419a8ce9062a2c5c1c88b6a84c31b7c3698d8b04c20cb46dd830d07621692116cd7d031e018438d871f1b9e3684709804d092202f405087850f0e226c44487c10f7208b403582b10f5e37941d7902f1fda07b2273c05d0826131a116c0611b6e44640d8822d04a209548168d34897f088c0028cf32126342c02680a10d5240ca220c0050e361c7c67b8d0b06ca18f453c40718402009c00286df0da601c46838dc31c1a382c39d8223065a376418e83af166501c61008027000a1b7c36985ad097e01c42208d131b3e088c1968de1075e0c342d24441893235f40c786df0da6158c39d869f08820cd409f822300c2137438e895309ce206405280a103521e242e08879109a16a2038c027040216b431f80710d4e367a038c027040216b42b191250d3e01c46c4463f800a33dc7d991251a2516b66be818f00c2001436f86d31a2e368470e80c7009a40ac2b1869f0882051c10b830b066a361c7e781ad035205a40f685c10f7a21443d1884f02a6169c0698521024d0ac600282231a2d0986002822319f501c601382010c7e1e7c36f86d304c20cd4111807084c3126413080c100ce080401382b1015e16b439a86a7a1621d522d6c00519ee127c3aa4261809a009c31f82011afa063c03082610d4e348405a85ad01411e7e00287250e3a1c8438f8d171b6e446470e82170ac609f46c3879584a6291231fc00519f6362c6d187950ea9169639b8b3283df01340f744e780d61c94390871b0e3e418c12542018e421c94013871b040201ac154871f0496093c0da8285018212b405744bf800a169467d4261804e098435384bf0f2a139a130c7250e420a0436f86d3066a001438e8cf71b4636246da8d3d0ac60c5434f8a37042e1fca100c0271afa063c03080050e4a1c7436f86d30e421c7c1308d071b2e370c6d7804d03620d9431f8201095e16ec7d5881304fa085c1968dd9063a0ebc5834201800a341c01a83651b2e01346e18d7d031e0184705820111361e143c886891c0a1d6c096813d028e352489791028eb7031c6234689817a124c050463f9b5e370c0028d070e4a1c8c38e87210e3e0a046968255016a29141168a4b0f82226c3c280a10b42382c7d58e050912290c2598465148210946fb4261804e098434490b10c7d0806030879d0f821d74100463f8e3a3eac002863f1a251a9e1b280271afa063c03087250e3a1c8438d871f05021d6c3538255016a291445c8a470ac610dc6cf80a10362447a3adc0050e3a1c7c7d9875b19c91e561b2871d1f56001439287210e3e33ec6e685630d3e085c13e8d75148a095c8168d228d13033c38e8fab1afa063c0028cf71b4636246da804d092e158c34f81470d12001467b81470e3a3eac6da80cf00c2348405a80a10f061e143c48899113621e43bb879d109a1e540d185c10b4e36cc29085231a7a049c0108fa68f2b02d4030816902a6085c00087f300e91d7e3c480a08b4b16946e64261804e35f40c780610e4a1c74390871f04c21d7c6cc8d891b16124405e83650f2a12bc2dd879f1026094413e82171b1e0ebc47890368f3f362c6c48d990e4a1c8c390871f0502122468f846104aa290a3cac7951b3d1d7e01382611afa063c03087250e3a1c840268755095e16ec3cf875f06ca06c4409825104fa1eec11682170f821f1c44d88510f161ff43ab8ddd075e0c3481847578922))))) (q (q (q (ReplayFast.packedGroup 6 0x201441f4827900a209a406c805101920f643c884c904321e441e47f190f21fc2405c89b10151ec644d87b08d8f221c363476591021b1a007c765001d1d863b0800e8eb31d6400747518ea2003a1cec365031e0a4c1ce43ad809a0eb240cc0d5009641d2409c30500861ff60a18104864f127c19347f38e0e40623e6c06b1ff91f1e0358ffe8f83010c7f9445380da114a045c0670115021e033808688ab01b422a445980da116232dc71b0cb5093e035824e848f01ac123424980d60922125c06b04951ef60358f9e849b01ac12643758e3e0dd22bbc71d0aed197e38d865e8af31c742bc457b8e3a15ea2bac71d0ae9021603380848107019c041408980ce02222fec6eb0bf9147e376851e8cbb1c6c32e46618e36198232cc71b0cb10c2637783088e331ba438c43778e3e0dda1b9c71f06e5039e03480e682c701a40b1416180d2058204ec06b01391eee09d91148f731bbc7ed47b5878a3f523d7c0051a1d1e8e0028d0a8f43001467f479f800a33ea3cec00519e51e6e0028ce48f2b00146754793800a34023c7c17f02821d5a23fc47f0e651e3613b87328f170abc866478984363b5a1cdc39b045d1e1e2f380248f0b199c39947838fc621fc3e6476f88fe3ed23abc0c10341026604c8755826e413239ac6710e651b2e33a82771f311a9e09e81248d3f124c2148f368d1f018c1b282330f8e21443bf84b5000201d2346c22f0f8e21443bf877900e91a260b48fce897f09541298e58896b018c0c78365097e054204cc099023710ac43b40a1816a01340d68259005e07b43de87b510a222643c587610efe1e5c3e980a1001e01e408d82c1077212d42908fa71e6d16b61468f011d7e3a5472f8063031e0d9406a825504621f1c42887a302a205a40638141034112de0998f38863b086c76d430f831e013418a910281330c7404c8ecb08820c3a04cc31d01323c147808e2f1d7e3a540318365031e03542d68157096e0542342c2191dad12de0b4804900c60a3403780c10c7e1f0c4448793096e182408b84f30aca210444f87a702e512de3e0889b0f0a1f0c4448793096d18fe0318067046608c40d7825117f63b5a2d6c36500c60a343d088790f8a1d74118459d8c12063c05c804906ca0a34881878f11321dac0248063214221443e3868f0465128e2cf859d22520e8204cc31d01320824220c0c107a305fc1c7c1430341026614b804d071e3b0403181b101321ee444487c3205a0944117438f852e013403085ad031e0a5c2518f22863b0f4418e844104120e3c7828f011c5e3afc74a8e5f051a018c1b280490172063c06a802904aa08c43e187c10f8e222444d88510ede1e4c3c2877f00ea05a40a184b71e3a06942e48f1b1e3204c420d8050896f02e4024828d014216743048116871f0c541c78e8c88830f4422083d100c2063c25b8f051e0238bc74a8e5f051a0d94024825504621f0c4448793220618260988f1a896f063c030804d052e12dc7198f231d3a39a41b281b101aa02cc01482330f861f04444889b0eb21e4c3dc8785001e046c0f980a1077214842ff848f082112de14b804d00c212dc2d6c365036208cc87687c2896f0a5c0c784a38b5a3a621e8cf171e8a3b2c7958e3f1d4e39dc026828b00c206c405c818d01aa00a412a822f15ce1f0c3e087c70bfe222444d88510eb21dbc3c287d50efe003c02980a1058201e41e884b71ed63ebc7b9431d89460c74220cebf1d863954760804d052e017c12a8976863b128c030818f0882063c0308297063a3c8c74e8365036203540ab84bf876208ca18ec297031e12fc06a831d0b5b38c405c85a594ee15f60988f3889cf16ec2de85010af50c7614b804d031e01841b2831c897f0a5c02680611d3239441b2809904aa25a411844a389463afc18a8e8c894701840c7838f08833c147808e951cbe0a341b280d504aa055c11883b1a1de1e821c7c18f00c2013414b83151d3a388c74c8e5101720d940d8802904aa08cc3e187c10f8e222444d88510ede1e143ea877f00a6028416080790826123c35284b708ba3abc06784e486f702e40978a7686e30a5c026818f0d1a40c218ec09902ae443c3de430f9e2e3d1471f8ea71eaa0a2c05c812f056b06341888a7685633c8c1d78f2684c3082413082b10af22c945ac8391161e0ddc1bd872f0dc6197a158c72d0e62197c1bb86e10afa2c3c592839116b108261048e95061e3c2a130cb5316ce2cb42be857907221b9439883711629082618a830d1d45052e44c879a822b415c005d0a50015027638d871f21f9024e06e8024801700140058093041e33aa049c00b000a024c005820f022a0d9404e800b220e001438e871f19f608240a58261040633fc1d78b7484c3001467d87250e3a1c8438f8cef04fa1e520a5c00502963eca104c00519f6341c38e87211a2e18fc7d586bb088104560059107000a083c67b409d8016045404e8209000a341c8b08d16822b002c14f871b0c12446a04ec00b220e00141048cf68127083c6804071a0f208ca005c71d0dbe1b4c390802700e235746b18d5900163eac04e8d6d0d76024c1968d5b075e0e3a04ecd590e3a3eac6b28d55009a01946ae8d7d013a1d5c0c982b4813b1c747d58d65017a12440028ceb0f061e1c44c888910421ee404e8115028e0982005c0711aaa358c03280271aba356436f86d31ad6) (ReplayFast.packedGroup 6 0x262e3dd88f19ca21d860988e82865306c43468d2b017200143b08e59043223dc3aa80db06520c941858127075a411c3b9804f227600b473d839d1d06104c695800508363a0424f852d1fbd0ee63b58855211241b43a8848f022e25bc1dc88f08d1b02e4144806304aa00a4346497b8ed625de836907712eb07b4119830b10fd0ec60a883b1046525a62c68732920f060c18080c12156241a4abc1b903d1254e3ec8052923312b47d64907818202e400281b10512137448c803f11ce050c816817f026e094411787c30fb244ec4a5889f1a8e3ac43b7841b120d252e06080051bae3d8c3b7841b1ec10c8e05c841b064524663b081431dca227c09b8e8e91e314842ff84108ec302e414482530d95120637786e906c10e6e3b287dc83070c040c1839b017a02d470f90b11d010e6e0d88063090209fc70f42bb83620a240318e811ec20954117839b067e22620c1c183057512fe2e081a885770c043b080b511e2387c10d80b5017a3a040d8828904f612fc11787c3206a07b418582bb0eaa23da15dc0b1028e06a44c582bb10ee136c4ca476f810a1dbc0d349079ec2227c7574761860223c43b0427f84aa09fa3b0c1b1009a0a2403184811c3e0954437822f0bfe1f0c88e9099206a07b418587551c46063406a811711f61484247841107720ef43b080311c89120610d848091ff0d1c4d248f79cde227c7284481836212fc47581b10e9a018c240839b04aa396213fc39b0e9a23aa13dc27f0e5e09ea478c301018205fc0d08141028604dc71b889f1c4523ae1448fe5045d23a61de842307f5239e01f80c104ee23460c2808291730abc1d5447f9a92351c23f8eae913f0c4444dc3ad14fa2062443c2af015d20e641c86c690ff0d8c1d248138fb244ea3eac3bd07f11f0620d8f1a8f1b0ef41fd46cb835e00ac342c22f1f76013a2d6c6690501169601781af00ea43a4117448180c6094c0d7839a860302641808e5f016a095414485a51e1616b47178029090204b402787730ec60b043a682bc890300a42408ed7016a09546cb8d950d96028c052878d1d2a036c3aa812706521a1406d80430f8206947e284f90b0e06e4373851f078600923c6c029025e1e26182830b07551b2e01481a10d0b05a403a877b0fb2013c2fcc1351e3516b624087888b4b397c3428481816a09541448063035e08bc1cd89470faa1d3416043b3830a061c399439d87860f043734279807e09e42408086866709e43c64305809e282440c43018f1e38bc1808ed702fe0c12191c6a9092a130a182c03f0182365c6ca8083010a1b2c0d3430181720a240158253035e08bc3e187d9009e060e09684dc81330264185839d0b5a002c04c839d06663b044438e630b4a02d4795830b0d1238c401483051e4e060c8238773009e0ac609a8f388307002c7958e630b4a38c418282b1005202d46d6828b061607b40d581ad1db60c8c43f8251026e036c02181270e1e0cb418087c103d206040c185f90e650c8e0b4813701b61f0418dc889024d0c1601480b5031e0184145804d060a1edc82387670ee623ec029848f08260c6c76d881300ee11742598f37019e138c27285c91e76126c3568f3c863702d483687d3051609648bf4305827e0a2c18581ed035606b476d881307660c6c1918029016a36b4145887f04a2036c1828043024e07a408584f90dce17742ed89190049204e0b488128d130c7405a828b005e06b412c81ed0f6e1d9c34480748b4b3cac1958e99061601840c780d5113638c405a828b0b49226e145821701423b6a409c0db10250cce1ce81b10516221c04c830b0666395412a822f11331f0c448d03507590cce0d8828b066608cc117836504aa39da443c39d01320c2c2d6878f073a02644438ec11c6202e414588811e56063c18585a51d31221e1ce888701312226387832c910f0c2c0d8828b110b0eb43db8883928e1d7411745ad9e8a3b0c791829306ca06c42cec23306671f0c81a81ec86570cac36c8332873b02641858ebf1e2e3c0478283650526167472f8255016a08c43e187c5128e44743ec91270faa1dfc1ce83af1e16050c2d68e2f00520e7c03a81690342033c78c82c10976014a2d6ce5f016a3c0412a8ebf0b5a085c7e78ed702d206bc347459d9e2e3c04782809906161e3c7178ebf0b3a3a54440c13709b9128e0cb84a287370a241cd468f85261a3a43fc05f213d21f67eb853490f70f147f044b5852612d243cc06322011efe05d87be856f0a5c15b48758e3e3fd21cfc05f073d21be1488ae690d300147d948678e3a3f4a029c04900a5013e024804e80ab012402a4051809201420a8c06102a107b602681ec80f3017c03c422f80c608ba0a9c06102a5055e030815680eb017c03a443d80ca10f20aac06102a907ce02681f283e301340f841178096045a21dc065087510fe032843e80ef017c03b423380c608ca118c0630461218e44888848fdb22443f6485b9122216a3acc8890eb11ece44487b290ab22648ac475191321d42408c89910e9202644c8810900f202440347fb90121fea3f3c8090fcd1f4640487d08f5b20243d6484790aa211a41cc855107120c642a8830903f215440f480f90aa203a3d5c8550f55217643f886e90a721fc433481d90fe2072428c87f10b91d9644f8764909f227c434484d913e218a402c80510f921064028852907f)) (q (ReplayFast.packedGroup 6 0x33404c802701af088471340278136026401382910362128c0c38e3f06ca035c1198e230f860dc43aa418785221694130829103620d9425a823301a61f0c81a818706021a9a251c291036205a42518e3f06ca08cc3e19099061e388c25fc1370341128e251821d1eaa227c7e78ea689470a440d8836504661f0c81a8fcf030f08740c34027804e026c0508e3f1c3e035c7118439826e41ca1b8d035060109861098eea804f009c0b4809b052206c4031804d04c238fc70f8365031e019c119894722160ade24780ae84c3026c14881b10132098473b836504661f0c84c830f1f9e3942130c291036242bc128822f0f86426481a8fcf043a060c0c3c2090759060e75381f11ea9027e0c7818d1d4d009e0b4809b01320a8c14881b100c601340d3809f0b92009c71f8e4d1c960d940c7849b00e1009e04c82a3034e17240d080270522018c0268fcf028e0cac1b88e771d0e3a1472883650412098424d84a3056d027e0d080990546018c04f818706e238fc0c18e4c86e30b1c857409f81323dcc7238e81013e0d947e7814704e609d4195820906ee2692114c30d06e1061e0318e771d0e060e1b2818f092a01c204fce47215e3a0204dc0991d7e3c040508e2f0306397c0c38439054202cc01480cd0c7e026c04f82951e3e013c3b5876d0eea052c3b3882700ea094411482d502a21a9435880d51e323a543e08137097e131a31fc0991e0202840c18e5f030e3afc31f8e2e8d6f1adc3994a478ba217ca473c0b30f1300a4027463f887202cc2d28a7c88730a84059802902d203343c481a084f3033427184e50d6e3ed20c3cebf1e02028471781831cbe02cc0148099009e3c5c1b282930ed641dc5438232801317240d3400384f20eca000c0090ed6013c0008003096900261b28293029641dc53580090465060e04c80c300ce02847178d971e023afc6ca863f1e2e0a840c18ed70872291a0c1c2a10186420c473803f04de061c043818305a9291e0bf8a468c7f05fc31f4a87835e29f610a8ed694f3084476b4a6b86ca063c0a84439817610e478c4a47834200ac3c4c1370f123a52441c21f013118fe71790831dae00ac0618d971b2a0a4c1b2863f0f861f6402780bb1e3240b401e818b04e6220a522c3ab14870b9c7f54a37870e19bc14149a58cba2c5206cc2a101b1220e13a87328ebb25a4192c107021e037c18442bb89f21fba10bc693015d060e33687328143088404cc21701423d0404c81831c6604d47a54183806e04b406390b6813302847618f05042e3d0404c81831c663c8c44f8e9d146e0aec05d80b31e9239a479183250bfe1d72437c121074d0c9624f8dc11b86102c20783c9078e14cc37383250ea90aee15d8e690f1f00a43c7804e857706c4148804d0eba17fc15d89a51e990aee060806700c20644437848f09360aea437c88322151d763ae886e946f28dc05d84271e9128de209889f1d3a44ec3c7c76b20da137651b83ac86030c2c1d6418381423c8c10b8f411e0a3b0c44f8e9d0f1e39a40d882910eaa0c2c1d687b7128e08bc12b821b1dc1028610b830103063c9c05084dd056238c2344c39d07f513763c78e631e4e12dc26e41f186222062050c183014202d405c8e630f1e38c2050c0990602085c0c18f271d820a2c0508e31056a3a643448e6303e2064479d81371e4e38c414582b51d32290606d88a18a62049a0f8cf271c620a2c15a8e99026e013414580611e4e38c4014804f0ed62154247906d056a3a6451b81f10bfe22840938021082122862ff848f1c6214c479d849309363cdc79e8faf055e3cc479c84192286109c4504a3786161d52344c18306023b0410b8f2701421a247184a09855e3f324d2c4ab0a62103a4c5c5db0cbd1a2614582b511023a62050c30103063b043c78e630142063426ec4dd1d3102860c1878f1cc60c0410b8ec1014213763aa830b0d110286793806105163a6406a80a0863b198c32f40a18622028418e4183860206c414584dd04aa08bc3e19035042e060c76383ad06160c443aa8e8c912344ec8b184c089bb0c0410b81831d8e39540d8828b205a13741288137045e3a343e1831111211106255840884473e1424d8f82842f0264220821704463c122d2c2570b49088e7918ec31cd2088c71980b300521eec74e818d131604c47a548b985b60d9a346c46500ed085e180828b088222e47608e550362095405a822f0f8644743ec877f042e389c014804f00a60e7c475812d09761a340678ed0842f085c83d8eb902d2169245cc301088202640c18e63044638c445c857d134922e61118e31016a0a2c45c89a58f763a6245cc029009e1dac8448061009a063406a8305022e215418588b91e6e033c0a181a90b923ce42918f3a9173125445c8f3c86033afc1808f00932b127c204498b80c2035414881b1009a0ee40274907893e138a23ec6b30e65062e062818b08fa0212478c02307f10ca63748732857702bc1578f4e84ff045c89081528307241c0c1830101320ca405280cf017206c4144898b04fe0aec4c88255005208bc47587c3223a1f643bf805309760e7a13fc0b90362018c3dd827f11e1262e05c82890d0a1dac4bbc04f227600a4740841b1d051a160d889768653241c0c180b9060206c41448099065204b409b814311ee09540148684865306c434683291316264673781351d05) (q (ReplayFast.packedGroup 6 0x82410f80cd036204b40d081a902d205fc2e483ad08721d5418583b1000601c473782a30d621a3c12882d480e30a440d8804d06ca063c03882330f861f1481a9085224e07cc0aa83a10b421a1c7c343ad81aa04c41d64209813200040c180a1019a04b406c8208890317ac37344399d4604d47584209819a04b4104812d034205a41d881b1009a063c03884b501a603540018f611d46124c09385311ec908260668291034205a40bf8209052206c41b284b5046603543e1903509ba39442d282111d1d0ec67aa81351ee90eb625a8f7481b30a8406c42098422082218bc58f0e65000e14881b100050c3e15082d48143026406681830522000409680a1034205a40bf88a483e30a440f842b7843a389a104ce770b4a3baa0c4c3c9078e1b9a0c1c0a11c5e365c6ca8001025a02640c180bb01663c6472f8187a05a05fc13a82731f6a06920c1c0a11c5e00040c185f91e15060e04c8001014238bc09681831cbe06240b482091e2e1eec0c342098526169453c4189819a027c0c3c6091d29060e066907281af0e14184407180c60a4c1b280708137032401b805d043a084c0c4902d02fe09d419281a5010a3ed41f380918b12120a000c099000202c40488dad1b5e035c71880bb01663cdc04d8e6281af024400080d71cc602dc8588f3681af02446d78dad000202c404c8035043a0624816817f028209d4137875d0109024600080b10132035c00280bb016602446b08ed11caa026e01e902d02fe09cc3b740918002035c05980910162026c04c8183041239dc1508187062e23da0c3c7bb028639440d08169030d08260d8836504661f0c84c9035061e137472841838002035c05d80910162026c04c8183054200f4816817f08720f4434281a704e609bc04284a30ed616240158055056e252a0c1c00101ae02ec002809b012202640d8902d02fe094413a8273045e1f0c84c9035075a0c2c3aa83b108fe08240c1447f828606942408fb487633dcc1878eae872f0e741fb4271893e102a06bc09901ae000404d809904e20e5c05883b11c6e0a8444f83171c450ec63dd863f1c450e5e15080b1028203621c7c4f90a3d06261398189215d0ade44f847e84e3026404d800101220adc0d88091043a38fc13883650eaa08cc189c30b11310ade11081f084e306c471f8e2306ca0c3c52c823283e306c471f8e3700070d94186859c8003026c04c80011d82000c13882b71e4e0c4c7318029009e1dac84481f11d320a840668317826e0362189c17f056e3c9c7608daf1b5a030c01e90830106021476d825104ea09cc0d6802b22721dac3b690890f6207c40e78e9905e6036c4b4810c860b13c42b242b785423b043dd8e99031a035415b8e630052013c182876b0616052c1cb8169019a0e3a15bc7bb1d3203540c683370542018402680c3042200f476d81ad005644e4182876b0eda0c2c18b83132112052c3a887b1022e13d415b839790fe054215bc169010609440e781d105f217541cd42718006000404d80991e560a5c4418f27061a09c410a8eda827705a409d80cd034109c60d69139133207b206cc3010341009e16f83088007000404c82211c61000604d8099004e000406c80031caa00a41508291036225ec0274003818603646b0800504e21dac89c804f1d7200b484180031d9d09c615082910d090986255841081b30adc10f826103220a840028291019a1a143b5804f076200a447b8d2b1d0a09c406c8976856f09840c882b70186019c15080af042a12ac77b42b785420a440d8897b2271098615b83970542001414880cd0d0a09843b5848f009e0ec401488f71a5609c4057439783620a4425f823306c60e5a1d8d139009e00a472c439787620a841488685074a08443b5830b2272226c74742b781860ada000c027013602640008ecb0f82221447d83970ed523ee3c48e54910b009c000809901361f047658e5500520a440d884bf009e08bc3b5825720da3ae41d6830d04223b1a3e0cecb0f820e5c3b591391d7205fc8414397852206c48369077075a0e5c11947c19d960a440d887c11d8e0c3444247c181863b2c1488df31d1a05fc04f478f8052105c23286cb80a21a9e8828076877304ec082409f827e0682000c0270136026404f8001031e1a9c0c783b88003026404d8027013e0a440d88001097e08cc1b286a78f1e39da25fc29100c601343e189470fb240d4885804f227625bc247802d0052104c2ff8fad1cf5000604c809b004e00041dcc291097e40b215ac6670cbd000614881b100c601341b28001046605a43e1894721061f6481a910b2272013c89d896f091e00b420985ff1f5a3bb204fc2910362027c7538365000208cc0b487c30fb244e40278e8f00521a9a04fc291056a027c53b83151eaa03541dc82111dd50ee614881b100c6013401583b922711a9e8418e50897f094413786cb1dd5009e04d8099004e035c066822105221a9c71184bf0f82229670f85a5042a38aa138c2a1026e06a40d088a50b16060439982710cc60b523e0c2a100ce02bc2478261032212ac72544bf82d212fa353c63f113e38da31fc18702d20e3a15bc2a104c2019c15082b689473a3c44f8ee487630a8485e43719f9e0c061d483ab0702290a130c2910362018c02690b911f640d488e8974830f0a8414881b1031a03541d88363074a0c2c44d40278132) (ReplayFast.packedGroup 6 0x14926b1c44d0cb1358633a80810919252e0c6894a9abf072c2fa4d5d8ba217ba261c74b0985356e33987329ab320c428b4d578e120d6438c4d558ea2226a6a9c7090e3135461c28fa09a9f161439948398dfe20e48094d4b8e1e06226a4c6e10dca07126a3c2e706fe0dd20f7c1ad053207ba6a1c10b020a163c28f49538982254c4124d3f806a02fc02e4d3d9fb2102a69dc4ad081526164c48987068e261269cc0a7014a1a8a69bc4751a6b0efc2294d338106021c698c3811f4134ae0cb829b22d1349e06081770105348e2818d1f879a1b9a148c137024d07ce14881f29a37217442248978fce225c38b4d19a01605ba0b9c07302e5345e27c8d138e1e1b9a687c70906ae1c62685c3d91a0f174c2f74b9b8e1e14d235ec6bd0d7e2e6a680c3d70bdd33fe1ec868699f717442f7846719ef207c42f44bf8ba612fc3204cf38b321592677c3870cea0204140417382e6403428a4ceb9dfe3c2c31e8f1299d3174c2f887518ea22182672c719015602a4036806b0daa1c146564613879e184a5fdc58917f532ae036806b00e2019c00e80110cce32aa66ec3db0d8f1b1c660c8310a1d32ce3358732996316442444cad8cbe198433186a097f719b45fd4cab8916122426883fa995317c4634c8510fc5311e16c82f897f701b403384d509112ebe2e985f0974301b4034858116f90c663818318973f174c1158b9d886a191a5cdc51117270be45c4c7e710652df627d857a9307248c3a1898296eb0d7c5874b6b8cde0a025b3c85d0fed2d5642885ee96a7028c0d347698ed2225a59fc4e909112c5e0148051220a0e7a58ac749124f1cf44934b0f8e0e1c62573c1c103861b9a543c6e703863faa15fc3bd057d252e06a894a94fb019424b8854839f06b40e74a799ebe105c7b34a77895a103a535c6b9093e139252cc1b5048d290e4c589a5934a1cfc3a18c24934b33843a68c289323325c3a18be093171d1439e8749184d12d628084b492f7174c2f9497792ea02bc0348fea84f320b443640038c7a000a119c5630875054620d84171d59053e021810a801b063406a8150800f126431e8295016e118403b877720ee202421e843f000e003413c814f046525d603582a7015d25be333865a92db0a841d5494b8096425a48ac047004923ee0d7825721fd23de2f1870d0dcd23ae14481af04a608ba452c4ab081d1d86252876091430dbc3e343538e120d4c38c489f845619f4797489b8ba217c244cc84d10ad22162c387329107161c28f487f8a0215da087c0dd02c1042608780130211206e27d87ee8f8b0a9c1d547c18b6211523ddc4fb0a3d1e1e33187328ec30f14205475d8fc2205a25fc5ef10b621b21fec4bf08d50fd61fa801707f91d463f382f68d63211440e846a8d3f113404f468f85c23faa343c82b10b217bc360850e8d0b0f6c235456d8b3e15b21b5c39106d5191635686588c7f1c3c1974613905a143a307c84f0f9118261f685fc8bf31c3c090832e8b4b12c42e6459d8cfa19122bec82d0fe915c62ed865889bb161425a44bf909e206a25bc70f024214d225ac15d0aed12ce2ef85dd0049128e27d857485930b2470b447f86fe1cca220c19d015d10e63e8825c87a3078c18443b18ea61e9a1d6c23d0cb50e8616d836c86e306d4124432580ca018c189c5d30c8d0ade48a874312d90ac6278856a84f3019424c885484eb019c8c3426f8e5e1cc4241421d8b0615ea109c0410109084622b845b04130efc7e04009819e00220f8c5e10cb1061e01a80848307038c0b0413b8cea122a06cc57101cd027e280857f0b5e15d204dc0dd02ea058204cc3bd0a621102038c6651315000e12981af11d5000604c800100063c040388e3101360ac4793409b80e238c4096809b1b5e36b405d80b31e6e061c731409b819a01c47188ec11b5e36b404d8e630052036474c87bb013e1d5409d8f2b03020c2c14b82111db606b40f6808f0f6e411c24787670ee601dc029845d082612cc13c8f3681b301c42be8e30813703341e84071825a36bc6d690b11e6e01c405b809b1cc501c61098edb035a3b0479b821d1e4e21dc03884b71d321d54185808f1e560a841b8408f80c2013414b818f209101c6064812d091e1a7c24a8f3b1e7a0a8c0578f39003204cc4508e988007000404c8183000602c404780bb016603640388005025a2644816817f007a09d4139826f034a0c943768fb480e3001403881f11ca901c60028291036207c43b08e510f761d5473b830b00e107c614881b1205a05fc128827504e608bc189847e81b304b48398e80811f000c000812d0132023c6b18d611c4e026c8588e55016e3b42047c08f000602c40c18001025a026406c81f0811f000c04780b103060a440d88001025a026415b82090eaa1eec04f821d03520c2c71f817f06ca387c11980b70f8a391c89385c907421ce472542098412000c0588183000204b404c90b11c46036406a81b11c7e1de425a42098006000404c80b1025a08240d0817f075a0ec40998f7f016e3a0a1d8ceaf016e39421d6cf61016e39ba0f8c22103e10826058821d1c8e02dc1e88e1e82ab17a43c340a18042037c07084110c1e184c373407186ca1672001c0a103060a44000812d0132000c03880cd034205a40bf82111caa169475c40719d8e04d4769400381320334000812d01b2026400081830142)))) (q (q (ReplayFast.packedGroup 6 0x362a3e4c0cd035101e601780788f7b1bb468b41cf8056073a346c0b70d191e3e0688a6a8e730a848b3456d89e615b2327c0b70f1d183e14988788ae3161449b45698b02183a25ac4911b3111a62c88d6088731624655439f8b0a12d21b7c0b3073d099e0028866836f018438d871d00ca428a0c5c6650ae105be01e818a812f0a943de40958cde198c3368095012e029c04480871256005c22c40978cde198c336809508ae11544958017011502564968959010d023646b806100ca017c0318929011a198c33486651196258c0e5825d0f921d4c4a4890102de02547318e550c9e0dbc74381b71ced02560b7808d0cc624a4332896311ae10e402f806500c619a446581cb04ba1f243a989491202401431d845d00c2025c7608edb012a00fc2ca808b0ad205744a6409782de023433189290cca258c46b805f00ca018c33488cb039609743e4875312922404030864f048a025c77c8eb906de3bac0dbc73712f905be0468663125219944b188d70872017c03280630cd2232c0e5825d0f9e207c23487c9200a18ec030865102de394c0db85950ae615a44a641b78962017c031893f1cce171445e416f811a194433189290cca258c46b805f00ca018c33488cb039609743e4875312922404802863b0e5e018404a85950ad225342b98eb7036e025e01f81e8812b019402f843900c6232c12e87cf103e11a425887c90ea6252448087ab200a018449f88bd012a24ac4a685c50ad10256030805f02de22ca046c92911ae10e422e806100ca017c0318873118e237c49c8e851cc63954450808d0cee24d43fb894912020dbc73b873912f9023602f806300ca398c21c808d012e0254128867304ce258c7348325058221c43ed881f104e11ac23483d7098e170c74148a191be018402f8065127239540318e6310e63a1446b866f0cd622840568249049606d41b78e591cee1aac46748a190e6237c49c88bb0cd619bc030805f00ca39540318e631d0a235c0118017049222840f482a91cee3964467ce870e76259c0e588ce9273129446b843908ba24e24acc015002e09240568454929f18d41fc493782ba15e246fc8d7125221cc060843908ba237c01e808692571cbc396815d0aee1b947f548df918e10e4032805f0ce619bc4b1832510e2207c23484b1127e2574032805f0cde19cc4b1832510e2207c23485c51255231e21c872d00ca017c0318971118e19ac4b081cb04ba1f243e79005103e11ac23483cf07b612c449b893f117a147c27c84fb11bd25260308063074124fe39685cc925b0294053824900461152439c92911ae10e4396806100ca017c031859510e625c4463866b12c2072c12e87c90f9e401440f856908d625241e783db0f7624da439c8d7125224fc43984390b2a24ac032806300be398c060806300ca017c73180611d8210e422e8177011121ce46b8929125a10e42ca892b10e602941248023014e22ee31090c090e7235c21c89290b2a24ac49f892d117621ca4a2c4af11b70aa4057487380be019433580630c421aac15b8e870bae1a0432388730fa2236a45dc66b0b2a10e422e872f0e5a02240438015049a0924153817706ea1b942bd806100ca018c3108633056e175c323887310e21f4442388bb0ad21d244a7493f91ae10e422e84a712730f1422a493580ca018c42e86470bae24c630d82b6925b25f43a1891c92571cb4030806500be19cc3378963064a21c440f884708d615a41e783db129a1eec49c48c792e219bc46348bb80be018c45d88c3122524a639f874d1249237e032893f1f1a252246dc05f00c6233c4b388c38396097245ec4390e5a019402f806312b619a433288c312b2072c12e87c90f9e401440f846b079e0f6c49a851f00c2019427684fb0ad62512307c15d1b4510e621c866b0ce224b439f8930887310e4494866d12c61cfc4b3443980be018c46d88df0c1e19b4333897111960c940e5843910e5183e46f805f00c624b445e8663039624ac12e860f0649237e337867512592376173832c91b7236c39f88cf0cea24c246dc05f00c6072c12e87cb0fc2216c2f886c305f523661e7888291af235c6db88e091af19ac46e866311be0c94436885b0ba619b446b85ef10e2211c396806100ca0f3c1ed88d911b6147a6dbc73f11c9236e27684fb0ad6236a468c0c111a136d60c482709b671b941984db185c20df41ba41f3818a02220d8c1b103e536be021810c933b0d2c1a3899c9b5b0f6c4bd4dab8a7613bc2934c578dfe1bd437d8cd898a7268462b867b18b9268633f867d18a5061e0c38aab069226f20c3c3470696268205fc0bf030d369e01b80db0272041a6d1c4fb0aed3686373839d1b3f17940124d9d877a26526ccc3bb08be10ea6cbc6071a7536560cd84410b66049a3e6c1bb0f99364633385e7089619626b8c58b070e35c234ec017077e348c16f8d428d371a6c056869c9b1708f413e48018082020a3d9c06101aa063482c45438a7a150c2a48c80807700ec40041d18ef61ecc0e84d8989e2143a6bac57302c535a61458d748327064c6b44d6b8b06122220fc7171ad6107a03cc25900f1361e2d388410f3136160d681ec9b0308ac7c84d7d83960bf46bccc690be935d60c98df29ae319bc3994d6f86061cca6b6c7170eca222a6a8c6ef1aa135ae40788949ad30a5c6f94d658052421a35fc6c50d7e) (ReplayFast.packedGroup 6 0x17346eb415b9cee056c22b82cf04693a9e124837299e703040414aef85ce058c7f54a4582c62912572ce4515ca33cc5774a45948a0dda751c22706252e4e5c985169d3b1d245ea4e999ab2217a74acad50e7a2b4a747c6b51dbd1c0616c87010ec93a362eb86810c013a1e16c82f69d0b31a417e4e8185ce1c341984e3f8e3e0e040ae8e3e9cef11dc2c18e5e9cd30f6428b4e678ba632a272fc6331a2d1ffe16987fe9c37386c5604e5995ea1a045774e5585b20ce40e582f699ef11ac67b8d069ca312c433c86ba807f00fc0454e4d8e2627723a8c33d0ea236b2725c57f0651347e1e58d1e9c8f1c4c68e4aff95fe1d0c55d4e1183960f6c7084cbd8e7a32f2722c5d70d02190271fc5770d9e1cca71dc1cb00e6097271bc73d192138ce3f382fa9c630f6c6834e2f895202ba518ccd10e8232e2516ca310e8228b2568cad50e822b42576caf70e822bb2715c19b0215389e01f80849c4731a417d4e1f8b4a29e63a48a789c2f217c43087e71062385c17d4e1d893a173270dc6811571385e36285149c271bd45f94e119b5a33dc2354e0d8c662772705c3db0bdd33ee1e685ea997f32fc3a38cfa8b4b28ac3a18a2088cf16942334e0997a61d0c63a4235893a08d26f4c4b910f111de1e284a508a9056e0ad837f08ee0dfc6f4447788ee3822522c1631489382616782809c0b0abc35d4e038e9e1d04492447f8e3e11fa6ffc2cf0d7537de0368f930a3e0efc6f9c0ef004937c62cf85649bd7116c24e848c812701b428f83bf012537361df851e874321b442d8d0682b7056c1d08387010237ac6e58dcd033637be6ee89369bd70e1c2c8871f0e661ba45218591070e37a638f87330dd2345e68b8dd69bcb37943a1873d17fd37966008749196d0e866f286231bca37a41138431125a37ac3a6873f1802288c1d08b829bd737ac3a18b7f17fa0e8450f4deb945232d41d08bb493bb27743a1895893bb2f8c3a48c9691bf277446f4de986fe1c7c6f28a430dd21ccc2c48936981330243a687490e9e330a604cde90e8e1d146044de9984a1d2c6054de59bba37862c48d169a3b34743a190de9bbb18cc6ebcdd71bb31d1c3a4873d1819375e6eb87430e9e331a6ebcc290e82302a65fcc210e9e32fa6e7cdcf1ba71d2445e4dcf960a1d0c55f48d79b9e1d1c46b4dcf95e61d3c55f4dcd829e042c1428015053a093a6e5c01f0042093c056845a9b8f008400b810a983f1d2460f4dc38a0600920ccc199021537062c48328874305341589009074136fe28a8d8b9062217a6b0c4a90552093c011845a9a67038c0b14c8d911a1f7c41582f90d8a1442644cd2308b5321e646867f190d315633e868118a930c633e8681191115062a08557186133ce2788cf2998b00941778cbb8a0a1b9a641c4f10562143e803850e94f31cf451149a594f238ea11ac4a90d75056e38e8583046a0e1c0ad873312c31ba4521493f854e11020adc15b0b0624fa0adc06d089211144b08081070e056c4d2824f004a0a7449a4b95972a1d0c3a78cba972b30543a08c02954f1d0c3a48bb6934b06d4164828492c3160c0ae893f9f4a15da311c62317c61cfc5ef46238e861d3464a43f18cf6322a131c2630e861d3c641426397b61d045f14235846a35842c185770a121b8436784ed10fe1114224871d00da10c4553896104c6188c1f88025036a17f41f484088c93175c34086488c8f0e445ca4623844e0944399893f0e9a1d243a18bb5134a328c66782db0c46174c66b86470dfe34ca49fc93f0e7e2dfc5f78c1105b61bec2e98c2790c621b4323493f984e30547df8bf30e8a174c16d89a50c8e188c4368c1d0dfe218a49bc9370e9a1d3c6624937926e1d0439f8c08926f309c3a58c0c84c7160c22284490e3a01b449b83f1004a06d43998263127d24de38e8583088a1124399826304da24dc269840892c324b42c1844508921c74399826304da362c4b08dbd95ea1d0c55a4dbb972a1d345b94db7905a145262cc3d91ff52bc63a6874f15e1301e55a874b15792a9e11a8d610b062a9c2bb46238c461022553c583088a112438e895b0d9e1ccc13682631b162a765538743153926864d08c58954f439c60f495b954e256a49fc93f08da17f2553c743154d256e4ad8c069b5713442e64d99866e1c626c5c4d5127e24de24686bb126e0aa41fd8015049d35862c185770d9e1c7423f495b8e82308a4a9c7e7188d0fc61f8892b83ce17f211ac92b046a256c4a9475d866e1d72699c86310d9345e26a85cc925b24b439f874d158124b65818743157908e639e8745160508d62c18445089201b41bf815f047208d401284d700fa24b25d2cba50e862dda67dc749180d33166628743181132ae2a5854d18a129ae80182fc93bb1d3c5f189598e7a2f82495c92b12b1259e39e8c1492c31d3c3a08ac092b325640d3495d83760a94127495b802605824acc0a5049e007c0b0495381ba04324a6c54b0a9a14dc620493f8d760aa430b86a2927315044ee49378d76187c100492b9256160c222844900da0dfc0af8239046a009449680d1126b0774142492d891a011c1668284925701f40d348df99021cf464148d78e7a2bd211ac235015d233e2a5854d1599231e55f88bd8e7a2b02459c0bb12a5228638f8d3290f30f5c67d4873894216f2050c4ad01410dee145837a90cf1bd46d547db8cd2)) (q (ReplayFast.packedGroup 6 0x256e0bb895a9c7f19b426a8fcb0126129c108495b870221d46c148238b160e040ae8e3f06ea3fac0ce85b112e9184e2c58dab095616fa287d1971045142e38f83811bde162c7a28a9d1d1e1c7c1c08def0b163d147f284f10a161c243098f9f1fda1d0c5168bc08a173f9427885611bde1c7c1c0858b1e8a1ba4285814912b63e7c7f6874317de2f042cf83d90a1e159a7f6ca2d18c13e7e3a6873f145a2f12309c4f10ac2162c1c084d11b5616543e285bf029205dc2538567090a184c421495b8b1613446d585bf02ee129c7cf895a9fcb1c7c1c08def0b163d143114e8f8e3e0e046f7858b1e8a3f9474783a31faa3f827f2cdef0702162c38f8fcd1e8a3f867eb8fdb8e861d3465a4fd798022ff639f8bfc9fab0e0476d8def033a02bc22285b10ae13f4e1ec8c2c9ee713c42798c7a89af135c26480ae9a37346c7ca419987021c7c0ae85011f9a06644508feb0e1e1bbc5734e239ee60bda6cfc1cb1c4625ea2f1c5e31b3d35b637b8d6c833306647e645b58d8a159a0ccc159070205741cf8375114216d41d18015033225da7e6c38102ba1f127e3cc29068a281a7ddcbff06722d5a7d9c1d503c200927d6c17510e93e9e3878355202d3e96336848c9f4343ac2604f9f879e12126d6c3db1b5a3e766c58d889f2320243bb43a187423d026b6c2d9067a35b27c6c63507f53e1e2aa853b13d12b963368ae49eff10c41894c9b89da326a615c3db07b230aa7b9cc6912f53d9e6c5897a9ecb18cc33b4f5f8ebe20f42d34e5f85ce397c46e41598702007c0ac4f5587021f127a7c06d015d3d361ec86c69e93163c1c749e7838e0c222cdc5990b36279a7a2c66d06513d062e9864284bb072c12e878305f93cf60e5825d1e6e2eba543c71f150e228279dc1cb1abe097479bc7d110c13cd62248ee09e57072c6744ea38a2a362c6834b7d8b1e05745be4e8783963a1a007c841001d320e21a83db1b12320c417814910ba3a8c7f5450b8e3e22847f5801f0046142c5734f2787b63624791cd8b0be93c7e29a84ab0b753c7600a801f02153c6631989369e2f00f40854f058dfe13bc36345bd814e16f22acc55918713c0625384569df3140c3734ef788620f3c2414ef3905a36223e2cfeb0f8a0dd2778c4a708a93bbe27885669da7005401183f6987b0d1c5904b5b96b6267a55ac54d0aa215544e94a9b956a0d0454d4b5b8a9e154c6274b4596b6152c59c4b3f8eaa3ec256ccb3f17b52b3665384f11901233e4678acd15e6152c56d48cf95b2233c2ab8ac295b32b242a88ad8967f155c5dc49a7968a154459b4187830e2b344eb83451785267e4fb89d70a96278a4cdced91336267c1a089a6964f129c2de4a9580ce01b405180ab167d253656d8aaf06822a522a0cb271da514fe61e894d0a8214fa61ecef1187a3bba778cc77190215146194c3d8a76154461e4edb80d2006c4504ed99dae3b6c76c4eef989e14e464e453f98f614fc61c4eed8de21bdc3798b629dd7175c33d86429dcb028c0d4415982b22282770c2ed05de009276fc6f70dea2c8a76dc34706720d144d94ed996620cec4e64ed7867a0d241a389ac9bd737ac2454ed396b60ce46054ed1853a0922659c6eb19653b3e1df84549d971bac38f82ed0bbe1b9a763c6c505f12c9e19e8347164d3b0e375867115c937c62798df09d1f1c24173838106e60dd43e681591d1d368638f802505da3682760c3bf08b13afe0ba81629d7300f40414eb78cde11fa757cc6911353ab6165822483f707ec1d1832a812b1c7c04a40938c66024a3ddc5810f753a3e19a88dd06b2049a742c3ed0a3d39660e58e589cff1c342f286e69cef00f406180829cbf1f341b94aef85ce2bbc06e8fea91433fac1ba82a70491025617387bc8127024c45084571cbe0252450c093012a1bb4336858d1bae11fc4504e5f9bae161c70e493f8dc60dca450c58d0cda24fc70e88a09cb31f8417d4e119f3a1c5a6f4c58109f6147c698c3bf1a2f01141fc4a278e9e289a660cbd500e6297a64dc3cf0a3d31b638586e6972b3a144bd4093812a024c2c08d168127025427d85810aee375c70e84550046005c0494af58e1a368204ac63301292bb6374871f05ce1c243734095812a277256ac3ab06e52b461678284959f13c4516495b92b6341a540c4ef145b0f64685895b9982217a335c4f109de326a2e2c345132d056e3a387491805025673b815b0e5a19b422b849d0b9a02520ffc1ff044902564ad8e7702b619b422c84570952375c30e866f015a008c12480170cd607a41df80950862171451687430e822e546028a55179a1a040e583db1de528b656a88570e822bb45168ad11cb20f6c6d68f3504ae39fa2e2c66d08b2115c30e866f015a008c12480170cd607a41df849d08622b3c5ca866d0cde2a040e585c518da0f6c7088ed904aa3a3a2e2c74f17aa0f6c2e24acf8c622b3a2e2cef10b8a3bba0adc63302b52b9638f8d3095ab40144278ae4959f2bd457b8ad515f637a45674d2798c61d04627415b82b639dc6eb893f1c3e162c2e64a4599a21d0c609493f893a2912450c06d08b6084400b80c111a2228469380830da23fac49f83748d0f0f6c3434a4589aa115a0adc15b148a11bc72f4a458c662912540ca5f0e9e2a02522cdd70b1217320adc15b1cee115c22c80ad00460084124849d015a05a452286330e62) (q (ReplayFast.packedGroup 6 0x27963798c9e93b319a41c3871b11f3162c39942ed87023eb4184423f85da08fc2a9853913dd0bb663e89e50a8e30ea11fcc430a7a27620accdef0b160e0417682e71db6056456f8b890cda135457285cd0d92067454581771fd622841ba87cd047e28246ca88f90d752ee65e2854517e52e261768d0f148528165c4874d0e8628125c4c9cb0e7e273a56fc2e715bd27862a489e095bf0e040ae8feb114208fc7ea4a8595be2a142a9853d1881296e52d8fca9047324c501853d19410bb66f7858b07020bb433684d515ca173436888230f8a05dc545c48914b708442218fd0949b30f4389833d1299263652685510aaa2632526ca610aba263a4eac01914991f065dc854517ad0bb61768a428ad311c439942ed85da0e7e1cf87430e7e296a1cfca8b0e9a297a176cdef0702162c38f8329073e0bb42c5838f08f218942e685b3057d0bb66f783810b161c7c19485690f821b9417682ef01fe147c1f084791fb213122b4cdef0b1615a47e649a9903626a21cfc75113aa2a746f78b0f066e0e7c49681cb1e562ebc3628857200a3f8416b8def0c6e162c38f8f550292159c2ca8c890b992756049863713a92b86503855318c527566f7819b0c462b844ea853913de1d0c4e049d593aa1cfc4ec4ae18aa614f461f873f18852b7e63d89e30a8e30e2542c9d70a7227b23a8c2e10f8113162df85cc833335e417b40938332131404982e701ea2b7c542456981fe05745c44093898a1c4c3a881990dda0e045708ae50ad22a1439e87491a3a379452f8bd50126072c21a8fad1de9024e780809295fb2cb44e4811317d92b7e3898ed70e7a1d2468e8b33150f2b2c52f4a85898a1c4c3a88dce94f7174c68049a987ce13443f784fd0b1617340bf8fd10909266e560834b1351256e3a28c1e8f4b1c4c4cd834b06862a42262c75103321bb46f7858b15c22b9426286e505ae0bb4173851f01ea03fc1e7863303d20d845298ee715be37dc7b187a512b62a140e58afc92b710d45748d9f14f51e960ae857a898b06643768381098a13e43e0870f02ea2a1a262c1990dda37bc5708ae50ad205643a8819b024e2f946e7895b0f8237bc35285c1070205a41b1817f02ea21d41ba88a11d76396c74883a3004600344bb84590f4a3bec77a8827016e11842624be58c662b865708a428ad337bc1c084fb02ba22840118568979705d43e24ae1833237bc2c583810e3e0ca433b8ae10dca0bb4177851f01fe0f847ec8625057d2b8668787c182ea3d522b4c58b0ad21f042bd495b95c2072c4ad4bc18e862c125c4c6e517423cd42bd4ae1957e072c52e4adf94da072c5694acf877a10324bbc4cf09be25da529ced914a519062e98640958f12a47a74a5393362afc19f8aa08ea304040cc4571911a1c5a26ec4f109de32620ccc1990e2634742b882e705c21b4416b81990ba62b7c3a4898b15ca1374563875109e22b3c51a8b1f039636b23a8ca53164a2f2c0e58750958f2acc5488aad09e21bdc66e44dd8da22b9426e457183321c4c68e81990e9206642b8873d14bd15c6563819915be2b842b88def0e260e046e78b8903963a3a570c7490dde2b941c08ae117131c4c39e8de519062f52570c38102ba21d4184834f1ea92b7e7268198959f174c6b64acb85b23caa563c98b033129a67d9830894cb1d243a28a5a8a1713c42778be486431d143a48bde83330664190850b14c926461ed8fd28a171b4457282e705c213744c88dcf0a16379471f81cb159e0f6c704450b950a31c46578b6518420f6c2854a658332290c190cdef0702162c38f832906423d9226ec2e105de1b946f7858b02ba13742bd85b108aa005c7154a4d8022042a190c6d115ca0c8454e8def073e1b4457282e10db20b5c31b8623125a2b1c2788a4c86430c843688ae51539142e72a8b891b110c863688def15ca0b9c17086d905ae0c84532850b09e218dc5348a4d959629347cf874315152b2e27881cb159e0f647cf861398c21d0c5e0450b8a16184c563cac71fb62932563c1cb158e0f646cc8e22958f312c3a18bbc8a17184c2854a658da22b942c582e10db20b5c372815d0af610c438c83370c6e2b1c4968a650fc60be2532c5d310a221746858a650c812b1e795892c94d313c42e98a6915c22b2c54f87031e9929a63a68a2d1555142e2e98adf15322b1c27787032082342a190c6d115ca188a0ccc19906410e7e2d7839e8333142c53481991c7f29744adc743151906660cc8a431bde19b4572871f1aa238fc6e781cb12b53c766318db58e862f0a567cf671b1129a6534835786ae2c3a526ca53159e2932644c58b0b9218946da4a69833237bc383871f0702162c37486370f8a18940bb8db50b663eac64482bf09092996532867d14d136d638386e91b6a1732285c50b06433cdc1c089dd0642379468e8c831c110c8668e838102ba1f142b8832113b915c61c08def02ba22840cd8f1c86430e040ae83751fd60a9c43a8edb0dde0c241908a8709da37bc1138511105e217418984310ae216c42204f379bde0e042c5871f1eca0ca2285c50b1a3a0e046f7871f1e8a290c3368d51104638fc0378de51ee6373c3a18a5d17e2072c2cf8f370292159c421885b175d3cde7f582271e79097e79b825e904719b44118dee9fcb1bec37e8b4e9e8b37bc38f8a8d148619b46a88b050396208c747ce3f15ca) (ReplayFast.packedGroup 6 0x1ac0368070925719cc1f9892aa1570a0c0618084a1530e0c0ed827ca14b44141b750a3830614d2850c73d17e5427e19e83471645371684f8c9c9aff02ec05c8dc49ae735fc35c8d72a13f1d3c5f8509d8d860bda84bca070e86273284ad0410bdd3f560e58d549693106420d8df8842711ec1094a4d81763f524a6ca4d129a2d2419c8be0a1271ca42d984cf0b993b6e36687271db532e63a487c099571bbc37486ed119e1bac53381cb18ff32146558cb8989b154463f4c35989a32ac61a4c7f8aae31fa4fcc6eb0dda1e322cdc7431949165e2cd859713f10db616d822b06d90c5e3768387062d33a616c8ce88adf0f2c2b7845a9d0b1bb419880e50f7a049a478c01511e1305e01e808a96f716347424b25964a0092151c4af0545295e52b8c1704562dea3afc04901720a243af5039a07244e2848c6ed0e3a1604399508f8afe162c0b1508d8e5a1cc41404fff8b1e3ffa845cca1077e002a1dcc4f90a3e01141dc508789f212da842c5872107011428f507b87320b741b34e5b8bc2396a83cc0dd01c215da013c34f004d024626a8090a0eb1a440f84f6580d60aa47b250738e7a273a56cc6d715b1418e60e8b7b07322caa82fc0b300a54176154824ea0b3127c2074ca38d8a149a471c0cf0b99191e5f78647194507464b288cd0396238a017c02f04b2074403c505780560142828c01d07f1413e06a8116a09703540a9504995ce091a821c4a71a6940fe2b08162a07b0f0c1fc41bd837a06e4112503b809e40e63eb82bc8f2b414c3ca5037884236721dcc0db077140d60148050a067004c819436985ba0da2819c02107f140c6011802105e20e72817c3870cd22f92815c4a5078a1042814c3bf1de1406669f8224a027113410e4e1d81b604a2549c5b11c3a15d2537ca6f163e0d1c5494a6f86820cf45564a6d94de29b2806c04703d1402e074802494df1cf453750098dc215dc2bd83cd1de1400e253845293271b9436c8534931f400c4c9854d131d29fe53a8a7f0a9e265a801c55b0aaa29c27ffcf930a3d3ff611a86930cb13fee349865a9fef40242b34f81892e124c24d8f809feb158c75e4119817a04627f9c60d057d0a9603582a5015d1b2e20c84630d953fb6125824703861962239c0c5093a11cc042801708a5368e2c08da28c9b193422a407584a201d27f2c65708a93f8616d87649daf0eb411e893e875b19a41d64dab8b1236aa1bdc31106f5396e3318e5a951702045454d618cae3582304c6710c111f6e1bf87da80f302d403c478f884e1e3a3b7c57f1dad0a4606d82908d3b0f2c34e4487818a1dba242c4870e5a12127eac417005a01424a5c06112953f4e7358dee9f9b01147fb81069f8f00dc02e4fad8706076c1844f9f87061cca7b3c04507ed3d9606790cc9eab4054801881685470a8c8b34b2d8e922cb27a7c06700da122a7a6c06900da15ea7a3c76104e2120a792c123192614d263ec12306612c962718c7c95673c94599833d15812a6654c8b2515653d1608e83309e7b07dc1d44f37824212dc372863e964b0cf45924e799e5e39e412a8f4695330d1c1a08a989e6b266c39e88ab12460d144714ed996da30a419c8b0494a7294c6e74a9b8e7a266a529c73d0e920cf459949ef8a822a6a4d3c8cf13de0ce44d347a594a63b643d24f2586820d1c5514a4d949a2532780cc1d0bae308a542c6e30daa0cba11fca850e7a08fa76ec4f10a2927c676e89dc93570e444d549a7934e27c277dc0f51dc93be6022810a991332246144ee785ce30ea771c70f1df1279662b89e49dbb2f0c29c8bf09db71a5432d425b8456096a0bcc1791dad1f063e0853b0aa22eea76bc5af10fd3a3e39e8749139d1e7e846879e9cd71c7c1c088f89cb71a4432d4cbb8e1632ea715c06900d63faa657c06d195d386e38e8e1a84a7094c7928e6b04ae3b8a129ce2b04a609647324e2b9cb6095476e4a3387260e445194e1b89c6344a6fbc29d0495344e2808d1289cf139c2bc4dad853a0a8c32d4d95853a091a6bcc22b06cd26f658e834313791a36018868c99bb06d412640e381c60492657c3bf004920161df823508a5200e05682468c7b1a2c4028802845f18f41174ca1a226002a59ac1270661269e4d385571669326615786a2992712ac2054c8399062a32644cbb7071a2db261ec0f305be0c6e18d832a966f08d422b4b35966a2cdc2a68b38983f1c7c1c08c3c8e1b1c3427186e696b7307c5ad4b0987222c22072c33101ca1b9a641ccdf04562eda63ec70f1975312e32f8695048d3106076802494c3298c2a68a6085cb0b8c172802489c70ba42714c339a721aea533ca6714fe152c53a44e385d60092250c4a109c52ec680e800a93a32ec44e8855b18652ec62aa854d13a52d6e5c083991661267e83f832c8ab32d6c4cf855919012aee70d8aba97572ec43408baa987f1c3c28282eb0dcd140e25b8503081530f6399858b1bad30ee3879016968b02046584b0d82420caa56cc6e50659266e56c899b1f8e2c1256cc9cf18520d24560499b868e266a4fac39107262c324f8cb45169127be4f78bc317c2152c60549ef95b215442a68bbe93d30e344dd459b8b3627c42cf89e88b2f27d42cb89ee96432dc41cc8b20983f0e4c1c88b188b332ffc2cc8c0a97cb162c1944b8981be03843734ae58cd21c6c3994adf8de23f92545c5910275)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x375a569c391071a285a537c38706fe3c6438385010ede16bc8514a1d9432152c50e487d8a0221f24c2c98514de283c1a58a0c94df26141a48345144128f6398872f0bfa1854804487d90fa15d24aec5af1bc121fe105895d04f50a5e5378ad317a60ce45a14293852e0a4c77f487d8a0221fc0c1887c946b28d451e512181361dba88fc39105852ea636c86d10dbe1b945d4511d82c215ea292c4f30b3e1492381cadf0e062db2885c0eb01f2009285dc58722151e2e067878a83db0a5c0f650b18dda42ea10ec44904391d7e031875e952715fc5494119892a04627fec6631ff905e62c5817882b317b40ac40938bda024a842c45f08792c8e3668b22a0eb15fc85840918cda0242817c71b205d40d60599034a0bf00a482f49e58e262792251c58109453e660bf8f98a0b7198c83a421389f24212062c0c5042539fe38e905b00151a76387869c81cb0bac0724c4b8cc6312a3d9c04b0f650bb617082ec9a271c7468949e58de227926cec2e91cfd236e3da8d9d091112b632c865f095a236a7ddc421120d2a6654c8fbb15d140460219010853f0a7c8b3504f831a413a88dc2a90cae0dc26d9c6d71b6544662c385cc96471b5437186db1645445e07f80ef0bc544562e8853b222942061de90809ad719bc18b417d8b2215ec0be8d6aa22b441c7fc511185ba0c62887d10718b1443633a847ea217421c27c9109967e220a442c6ed11093df61fa8f7ca20f2d5441751058ba21802878c3db09de05ca76cc8e309ca173266dc3f507f601047e54cd58be231a48784c25996a05345144b69996e05345154b0196d22af45808341153d2da66128b2f068e2da2612c339067a309233fc67f19aa1a0466d467f8cfa19fc6694ab395663b62881ccd919c219ec66f4d6580be01240598d64a2030c6c09250ff875e40e287ec28504f60dfc82e50fb8cbe196487cc2a90d4143d62c6851e95eb13ec5d0871d0dda16bc3b7809f210a03741df887d0eaa060c1738af50ec12cfe59f85cc98db176463650f185b60bea877c14d071a40541d88368a1db0c246b7c6d90e31146637486d70dba14646b78718a1d713e428f90e9808a1f5230ac6650c29433e0e5909d90b21f7c632d09d0be130de86786e120250d661ac8b0e863b055418e4c2b985630dc1eb8c64a1cf1c4c60450e58a9e17ac80080150209066616d81988ab7129c2ad50df8312102286ec015003e041a86cc0a5034140f61c683991789127624e84528467125c1194611894a1d8429685310dce17843084eeb84563baa6e1c3db1d452d9e0708dc28c87190c5b383668403080464c8372a02f03740b14f9981823e1e01e80849647062420640598e1607e480b8b0d02423b9c37286df0da21b8c29a906509561014057870d05420164021822495e727d459149ef93de2bca69bc65f050612a469b4af38a822bca6b1c6671ac538be0118247049a0aa46c8425f84be17c21e6c3cd08b1356e3368f9895a319bc0ee8ad08f0f1c6c3c342178d2a085a1a8c2df06a217e264ec2df06a230ea63dc38303b6009a63bc67504f60a14398837f1ac212222adc3bf08b5153e01080170209150e2a1854f0aaa156c63b49df80da0ab4717493980da129c057454f8a8632742a1854f18f514de49c89f713c614dc4f6493992723e1c4ef49398a9a24e23e9c6eb1ab512ee331818b207a1962160c7770ed61f4c1b7905f09760b0286ac4f916f53e7e3778f9e84ff035413f50d38cd208f432f50d1804a17a412290cf889a0ad2866c0c501053afe06e8ebe968b19d45a250cb8dc61b5419649b588ea3b024d5c9ab136a0e4c1cc89b6a1531a6c35084a90cbd418e01684171569322621387b493a3189452146158bb617f218ac3bd13a107b618a81ec8c23116c22a85830aed0a5630886150dcd08be14a822e975b005c02e4ba995ce093a5b0c0b9227110462568410887b12441dd843c96531aa41604b13884e265248ac39d12292ad605d80528adf129c2b749d18846365a2acc55913a22ad42ae855713bd2c461848043020d268e4d18b1106920d145e94b11955a0d2c5694a4b8cde0b3c8544a3182b628c251fd063175a0e345b14a3d96c230541c68ba8946b28d4594839916f128d61c98391162128ce831839307222c4a4f4c9e9146a28fc1cc8a5e93d328cc51e838d149526d64d589e9139d26ae4d589b494ff2d6c644498f931e29fa864c4e30c7d268e4ed89a3068e26fa862c791128e183a861c17f2179266689c899903dd2c5e0598b16a17b00f40864fa3808a04325cccfa30505014605d841b098e458c02849f9808227e24d6c3bf07f526ae4d589ac8197032c7e34b0987262c225a5cb4b17220e345f14b5197322d441c68bf2a17713e46364e6380da01ac18e451189de14ec2884e538ce242ea47ec22b00da019c035806900e6398c7298435029a23f285dc58d07da3d3a1f5c3eb071d28de033806b146d3e8e008801b1f45247e3a48745123d42e6033806b0b593e8e16781e889cf1c74055806d00d2139a101c20304f52dae33a8fa2952b019c0358b6a87d319c454a83e91e9d32b605580a900da01ac65650b580d601a41bf837692f3248c3a689788d1f01ac034837d0d1d42ce3b0827109110ca63378328843b00842838161043942c622285b10ae90de62ed8021047a0bbc1d6807106f212a40af8452a15b) (ReplayFast.packedGroup 6 0x273c5c18ac10aaa05346148567161e1d7442140b5800202d40d7835904462f8c614855120122f12111c1af06b229bc6f281af06b2088c27889dc844706bc1ac89dd044606bc1ac80b50b2a0e1c70f873d1486053426d84d50ace2f0c5e9884307aa36da15eca210aa22862111c1af06b20af20d7ca6f06fe16541c3838304462dd40d743b1829a13c415741af870e0af470f8959035e379215ec2510e7a3ef20d7c4f1029a159c42487fb21ae06ba05ac59514de0e1c1c1837f016a0af4111c223066e2c3c55942bd816a29bc1c382510e7a2dd415542af9fee0da2155cfbd14422ffc59882a5829a05b41d890d6816b29bc1bf8595070e0e0c1288359016a0cdc152873d0447288c5c18ac104463002152cfbd14422afc1118bfe816b0d640cf85b3054a04841ac872f03ee0b1c05a832a84db02a409082130f4e050c1de826c854b02bc14fc927124502d615786bb148500067d88731000217342d9819f016a0dfc0b2812104261e9c0a183bd04ee0ea47f98b0c84ef02a4136c4e320cd05961bf8143070e0e0c0b29055075241fc1558c3b05d642f46d7827a82cb050c090838707061cac3928a85161a30fc152810d217a36bc008829f04f502d67d8800106fe29bc1c3838304a202d45ba8164831f011c2fd88e882cb0e9c39885cd0b2a05940c78aa704073ef439e8b82831f063c101838d0e923b34114c74316d1080e0c7820316b22a8c50b8223829a16d2101c73d072228545ab814d1d99063e0c781b1966606be39e8b30831f050c7648f5715a60e640a68c00816b29bc1c3838306fe094419b8b0f153202d40c7814d035e284c506833d144106be0d787490672283a0d7ca0b068e28520c7c11f031e2a3c1a38b18831f1d2419c8aa8823f2c1c552833d1f7902d61bf83a714de0e1c0b28ecd07060cdc587912a8003000405a8b0f059e290a05ac1431f61000600090bb06fe29bc1c38fb102ca3b1405a8121023e0cdc0d7818f075e3b34004899300ae30ea0d7c287051a0ea4766418f870e0e0c128818f028238a20c7c12d017240e475d80091b5e141425b411f86fe29bc1c38fb102ca000405a83551d9102d67d8837f14de0e1c0b28001016a050c76440b5825a0cdc0a0837f14de0e1c0b28ec91d8a1cc4395872504a238a405c80b5050e047c1998e570f121dcc3b182bd075e0e9c766411f850e3b1471480b91d92089475d82ab20720ebc76640b586fe0e1c0b28ec51c5202e47648251016a0e9413b8ecd1d760a3487f40b582ca0e947628ec91cae38a476680b500520a341d7903a80033ec40c980011f621cc42e488e3217604b42e08a6f0a420e1c1c18fc90406047c163849f079202ba08fcf511e96063c74f40019f621cc42e488e3029242ec09685c114de14841bf811f10de3f240d7849f04063e0c75889750322413c79c87970f32411c42083a706160ea415582af1e3600041118f8503621a042d541af825a148424f8975035e09b475a8191092e08a441e875f02823892136c521025a127c4ba81af05121cbc7e484310cbe0e1c1c18251031a413c3c887991fc6251c420822904da10dc3af81411c9d10de24c84371f1208c43c5814d116109b613684991f121e2c1e4c01100320432136d04f0f22465c7f1818d0512252c3af80b51c9e3a2405f80c508ba3dec1dd843a835f3cfc74d818f8322168208fcfb10b9204b42e08a6f0a420e1c1c18251023e11cc13682770792063c0c985330c1e06bc79f85a11d35183e77e8e910b43158c24b8d87209d06be0968521035e183c3e187d921322d848278e251d6a051c2b18b0f1e6e2a6475245339e723bd475881af218a413a296c0610ac6125c7af43c99eee3dd479681910ac6125c2d3884b107a42643af904f1c823f3c754411f9f621cc42e488e3025a17045378521023e3ddc0c881931d523f2482782030f323dd442082298ac6125c2d3419382421d5208fcfb10e621724471812d14de14841c18251045202d40c98b0f1e6e047c2968755079114b6146904f12961e5c24b87631ed20ebc15e43c99d4a3ad42b18a98823f3ec40c98b0f016a0a340c782b30b9204b453783830d3204f408f85a0837b074c0ee8024823f3ec42e4813d023e0524537872b0e4a14cc29681bd0dc60f247db8dab0c2116867b18f831c922acc54c85a11ac906f61c1837f0e561c9437381bd05e11a667d88b0f0e621724471812d14de14841c18fc904063d8c7588ab31532252c2d08f8284071cbc34c4193816a0a340c78fb10e621724471812d0b8229bc290872f027e051c7e4849f040635a473081930d33426c1e28fb71fe236ac11b865b0d3209c20c9ceb11c92064c78d4d699d6a393c6b48f2084070acc15282029cc301842b184971ebe252c0248e248453050c7448b0f1e6e39cc5598a99075e1cec2b18e8b1d063d944ef8e6504523982569cad32252288a833c70f20ce432285dcfb10b9242ea896c0a9075144ae559873d16b544a61cc8a129f631f841c383830426041406f80db0f4e29bc39887251f6217342d982bf224f18148584fb19f563ec23f0c387070604223d3c4f9110516d60b687a90f4e1f8480285b505f1449683281a0a247181415f4fb189f23ec444150a3933a2aa25a1c8e3034129be398837f16860e1c3b781830b5e027c53785010a6a173438587612013136c5214b4394de)) (q (ReplayFast.packedGroup 6 0x15f41b44041808223424f0c67501020a0a4ebc435097d057e1f083ef02bd24fe11e893f21a5270e61c899118a1057e1fc901302be43424ddc1550dcd26de0748a68935f160c3c2499d8cda3f024c3c175034125e603390bd004a3e4c4b4c3e121e9256607e8c409297252c4eb833f1671252e1a0834b135d251606d8126924f19b42d248f58aaa12da474c3d90ba2443a458c85b0f5119963328732912f15fc3c3486f870e09f2426c387010219d414248418ba22d5241ec4ef0dfe17441ec9094905b19bc7cf480186fa356a073c4fb01cd1ff632c865f055241223f0c6eb0e3e3b2c66247ad80d202ba001c0bd00051e5e48f89788f13304c3a68ccc8ee71a3c1d4475f86fe0dca2a1cee3164914de2a185368ebb13cc5ec474f8e3a1b9c284c5090a0e00923a5c7490e8a2f42263c4950d52131a360cdaf1f4617f21d6d0d309520eb234cc4df0d7519fe33485e90476196a2d6c37f047a16b2318c097204a0cb2308c53b13c1183e2548fe48b6b01ac4a245ab8a46413a2d2c6ed12d116866498fc88a9b15442a68a628b33140429a45678c6e290a2a5c7610e1614d22a0c0d109d114ce33f9102896f0f6c74c8e0a892f1224400848288770d642e890408773410c7d485cc86b3174468042ab870e16920dfc4ff020904ee37f872f10ae217c426880f220a394420e4001870e000421d83590772289c000843b070e29bc1dc8359055612dc1bf87310e4a125c5d18ca7029a14cc1a2854113ee06fc6408acd0a961fd43fc882d0f56211c28a817105620f3c231806f086204ec635454b829a447c66345339eaa329a24bc74f06b106fe1aa81bf086d0ee6000838716ea06921acc4b708760004537838707060dfc398872b0e4a0ee45fa8c0b180a0d645ed84f1092e18b460144978ba218dc5df83d9220e14521dcca6f070e12dc21d838306fe1cc4395872507722ffc5fc835917b2125c5fb85330c6e2ef2299c5d10a96140e1ec91070a2d125e1dc8a6f087618b45ff43b9892e1d2c392872b0e620dfc1c18387096e0ee41ac863317bd0ee621d838706fe09443a583b90a0628843198a1e8a071d2c80788330f5a40547de863316fd0ee63a582ab00020e1c1bf854b07722c3c19b85031eaa2dbc3188b7e8a0728743188a1e877310ec0008a6f070e09447de8a21029a140c77788490f5a05b2155c00107060aac60383830556000457843598ace0d64383838f077240c42994567871e0ee42a785338846324a155c63305550ee638384f90771140e2cc8c28896f189424bc0011bad0ee63f983b90a6910de27c843688e7225c40b44378a3e10dc84341bf96a606fa21dc0011bb110de1de8c92879313e488582f9877a147a161cc770d750af65848b84855700041c188d6837f0e3c07c83df0792442c27181bf187508a63fa83d91de5064e27180250bd21ef20b2c01120a102d625484528003000405a8193071a0b740b28a6f070e0e0c1558bc106720be43ee875304520da2155c7490169064e1bf81650325000605a800102ca1d0c3a48b6c82cb0004537838707060dfc161816516362c3c19b8b59142e3d54551416585862c3c19b80b514de0e1c1c181650c660aac1c688170fba1d4c1b4874d18490aae50890ef15d5059616180b506fe18cc21b4001800218840b2422380ce09ea101c3a9054238120b2c165035e00043d383bd218105960d787e1033e05920d7c731093e407a000ca4314de0e1c392872b0e620e0c0d78595000202d4161874d184a28a45818223196900061bf87250e561cc41c183870002080c1ac82bd055602d421d86310e8626ec5c88553170910ee1bf80b5058610de3a68bb485871d0c05a41af835e1732155c359161e1c3c27c82130f4e0ee429a854f084616cc2718fde835f2c3c00482ab132606ba15ec387055f028c0d042a58042005c086420386fe064e55380b4823f26748518345137102d61c3838306fe1cc4395872504a202d410987a703260af410182a511ea0f2408f42a5857a1c94395873106fe0e0c1c38a6f016a0a94101871500010a960c987a7079e084c27c8a2117fe248c614814d07922cfc5988b5b0b2a435c15787f50d82216c521862b0bde304a101c72506fe02d415282bd086e1cac3988383070e29bc0c987a70426094417c87dd0ea6080c21d8a2117fe248c161443b85f21f943d5873d14464054600443785ae0b6416d87bd160d0b0e614814d05862d6c1e4c7bd077a138a15ec0b504260e1c1c18fef0daa1e9c27c85350b66448a152c3830e4a1cac3988387016a231c0c9c7a7042613e43838b0f0772108c1de8535192618145c487fc816b0e1c398872b0e4a02d42e68193054a1c1c58782ab1326109c0c482710c3a188a155c13f16850a964ee8193816a1cc41c38193168506be3838189084e1894138419396ea0dfc1c38a6f000202d40d787310b9a09441e48193093e0a9425b8f970a050a9615e82ab0aa22dbc58e82a517890f2605a83c885570aac61443c98e6240242e641af8e6217345a18b7517fe15448048bbc816b0004537838707060dfc1288595016a06bc4e18c0117b215542a98bff177a18c45fe41af835e2dc45578a1b029a2774111cb0f066e16d20d7c1af130e154c70f8637143106be0d78223136e15542a98fbd16de18c439f8b7e844713c40a6856710921eb480a41af89e2) (q (ReplayFast.packedGroup 6 0x1bdc389896716de174c68383cf0735259e43087e709db311c6e7439b8b0e147c2768635157a0b641cd8c46923720b45f34867801e214e0cd8dd8905b151454047018e26294a341c7451601182639e87131b9e2a1c5b74603956229445658be8801f3a3c007855d0baf3014531434385b20d0a2d4c635148514a638e857f10590b4633780a505a22ea413e400f8e9231047238713148618ac007898a86870b74552400f96de003c3a486f706861c5c44688591a16149e31a8a6287a71cf45ea400f9c9a1d240078343868641ca007c00f12ce1bdc38b888d10b20f4a288c7a71bad0f4e68383cf0f4e3762172c3ff05c90d2e167866f0e01003e1a58b2d069614446b28b4d06960f4c38b888b106a003c71b874915fa219a288c74917d90f4e1a0834313910d2e3a4873d17e60d2c007871314862774277862b14c628b45b7434b8e8a0f4c31a834a87a71cf45f98edf0e2e2234415800f0e2614444ee41eb8c6a2f7a0cbc6ef1779003e3898d1d001e310c39e87490686273a007c00f009b1c4c019c62b1485003e6218d65169a1c5c4468859180a27142eb8a6316de341c1e78d65169a1c5c44588350fd2224c429888d10d6216439e87450e8e1d245d78d0714f60f4c019800f1832168c52b400f864a174c02689cb17de246c341860303d6003a026c3250ba6168c0268a51179202444008431143e2dca026c6830c0601340f5800f179e26fa007c11317ae149c29484f709e6065c00785a88baf2d3438b888d0fbe1d242eb85d30c122ae466289c68baf303c2eb8ab68c13224c4298609157618024e2c88b106a223442c87470e921c4c505815b138a2f9c6838a7b02260f3c5e6852709da43d2602c6351315175e2eb86088d07175c34186008e0309f41428f8f2031182644687df11163b1c38045df8c12394c2ef4bcf8f6a024252bcbcf1002024452b8f7e8b4719bc0ed82cf07060a143768587110a3adc1d3800b180a168a5b8c40d078e147a365c0b30d9526de17089b6935f17645b847038e3a26ba263c0bd098d1bd637a87028a4b1bec2924bbf8a362efa575cba115d5331619d8c46933b13544ce493f86fe24fa04ec7250e420a1404e828294e334dc32d42c1816e0b02533c71f19891a76010869c8d9700c4365417d8e5e05f22a6c54d14cd17563a487451822433c53243d387a617542f74a618c42290a2abc37f15a91536530854d0aae29c24e0c55d1381285636b8a149b0f19bc4424d6d850a0a0c163824e9ad31ed40054b55967211540878b549acb18844c54d2787be220a5c3c3d907ae2e1a4e0c5451381346e1a18e109983136c66085cd1363286c2df434b86960d041a189ca86972cbc1a589b08ee702a43b94ca3873244425ebc11319460c623aec75d17ad33361ad82e51999346627e8a6887bf0f7c5784bdd97d214445ee4ccda016007c5344cc792e20c944b14cc18f76206c27d8a9316720f7c22a49b786b60df44db4c7981b21b9a4f5c53b09de35b2308c61118f215544f54cb585b22e4a653cea1026238d260fc6ef183d28fe6b88dd6946728cc51f4b4d8de62d32640cb3317e62e0c88889ce98ef31dc0ea895898ef035c07e82e486e70eac170837d0f720dc41b94c6b802e020a628c7492141310e3a48c418e7a2cca5a6c6f50dee2d3261fc5af151d2e165c2827c9873030414045a58cea16923f0c5d90e1613e410987a707ca1f82612c3e5180f0b8c5784c05905a292c8c0800a980713e44b4910a98031d0c6214bfd9ab6375a5fcc57f22392fde3a18c1097eb0cf41a08ab697b7029c16a4b7f8e922dfa5eccb89020d2f0e03e8488978314145d1447783c6009a0f2c477013d075e0f281d700492efe0708ef88bbf17742ef8af0977b0e1447c4a798e92330453c4bb58b0e12bc2e64add95ba0d1c5f14ba38e1e3c925c2ce2705012dc62ee85a08997136426580ae834f029c0d340938e3e024a5b7c74912cd200638f880096230b7c5889001187d2bae57587ba96d30b3c3ed45bd8b7a125a5adc3df1be52d666c585f296af15fc3994b559b46129c59c4b4385220caa59fcfaf071d2cee7f6865c967313ec2c08b25a23a03742bd4b1d8dda1c7427d86e6963700f41424b19874602ba584c00105052bc60818af0960f1634583851f07c2442a583c4fd22152c0e10983f90f4d2b3627d8acc80b30d5402c48ffa1b632821a4c8ff13960d2455e48ff869623fa443c19f110d2bde38d819295e303c40124aeb87be442a569c2eb1e892b36376871d0086255a55fcaf7068e3052072c0e516692abe1bf8ed69547298c78e4a8f89f2161c88445998b5e16623b4c7690e2d29be228865894c71cf43a48bc4941b162450642bd857a2c7415e903d16dd0af615e838d16122cea0f8c7b503e128a6573824c937b053427989bc944f0b646aa456b9a3215aa4decd1b173d252e4a589bd1785287e115831282cf0b1c0b34a1d814a069a50dc0a70341286650c8a1b08c2117c7364a1b9eb611947374a199ce23d842318f5c942f37a425149e1870e278250ac6e521bd284e061808890031bbc4004a11842a1aea049c58b070235c43c3809284f309e428a4a0f85c20d6c7d64a0d8cea3e7a343c6ef070a1e1a2b8c6870ae1282e69387490e8e2efa4fbc49713ee020a468c58909aa19b46f08a5b0182234424b89f7802e3f422bec14d201e) (ReplayFast.packedGroup 6 0xe4419e47198ace27445218b0f21da1c640ea86d51005271661583d907b6272a4dcca7f0aa20e4e5a58b2107220e4c58545ef8bde0af209ac71b061203dc37286d90dc604d24c9c30901d203dc37182e3195a009215acf6f056a3cb244fc5790d67226c4bd8cd2856b283c2bc86051389091e33382b5048e1962302c3d507b231ba2bcc3d707b2319a25ecf8b097904d63778a570cce1ff2099c1350266329a238ca011372280c4cb889f140d0f4626886671f810d2e7c98d2684e309c417cc6370b510abe3708cad1f2509c643b8def04e20b843dc81d503c20abc1a587190dae1a3c2c382f915e10dce39f8b2e855f09c417087b903c20abc1a5c10701ba1f12157c27105c23eb46f786ef0b0e290c3c390d906e509c6157827103b60d2c33e43b1801e425a138c3d113d609c40f183090c364134555427187a227ac1388b0f0c4a1032138c3d113d60e9c6f786ef0c0a286c2e58755013600240678ca10e6609c411f86b309ca1e14238800f0af229fc09a83b084e31bbc4c98fc914d232ec138460587a227ac50d88bb0c09183645d8a428c0b286c1d3902d13ee436437786391f721814305860d03c22f623c2c71b0f092cee38e8b568bdf28d45198b2d071b17442f7835907b22e1c59e838d178d2cb642f88311cd2188a33ed0ed14850f466f7858701e2040c596851f0cfa0f443ea41359d5239040978f56826704cc09a8e2087a330941e84b2d8dca346233ec3e10cf92bf63c38a428c1b0894306863895eb37a459c4ad78cee4242555caab08190d2e0ed862106952b2e2058d3b0ec202b459d4ac58cc6312c32c49bf80421604228911c82c7058c3e249bd85aa07fa401c40f100619824c4ca01131227b44f989b913f6276c4de899689cf08742c184e7004922b631a8c088afb32dc5b6857d192d22a6456873f115126ce6528c7519a2325c8788a2a876326244df89f31366278c1d889b88afb28ac2be8bb6958732b42a146a18bce287c7ec86a08897112c15a46518ca23faa55ec7a7073a2c0a55dc02117812ae637787a701e20e7469e4ab78f4e0ef45814aab9926264a4fbc7230e3a1c8438d800b211627da4b3c96721c12a968268534951f04042ac87ae83171d8469d818a950f34d487d4a758e361784858498d931a29d42a98996950300841fd41519d660544712424b8496071225ecc5f185a12f462746618f6a1982539cffb08a526fe4f689f30b3e281a468c9bf11a1296e2c6848a94af01b42258ccc94ab295478781311d25295609a812f1d2d01c630a8caf00e1198653b866094a342a432d42478552091a50fc65b0cba01b40aa47d7808a2f62145c04507f5013e145804e858b3b5472e82571dfd013e05c82c50fae013a507cc8f07aa31c24fbc48d08ad27ae0108017020d279e24f8540937f314c4df49cb8e7e30ba44ec4f3113919f66038a688cf719f433d8c9e93931cfc5b649c5971a08ac53949bf98aa31824d0c22b14e912e625c8c7292cf0c240218fc292a70f647918c5891a3268462e45998e1e04842cc48938966138c3de48679bc2429c04841e583ca206c38643af89a20eba386c7a70ede05d457a464190b221ac6838ef70c81182626a8a5b1bc1178e47b85e30e190ebe33a86272056120a007c00f1885096e1d7825a85071634376910c801f391c3a4800e83d701ac033828282b719b4449400f92a6003c0f5860902b6219c6ec896713161624377866d09aa25746f088d1074e067c39985b314b631ac65049678c1237640ad88011315254e007815b10a63764168898a82b7056c4c547e585762bd43d3476589f243d20adc62b0eca182433681eb001e1f940ad88938b1213544ae8de1033e27dc52d47e58eca003c0cd815a8ecb18ac0f580010c1219b400787130fca376426a8de1033e16cc16486bb0b6a09f40e3873d16de373c5598ce88c13262c3a481eb1bb2003c30481e501f618ac4a9460993161d243b2862b0e261cf455986088ecb1d243b247e58cde01ac03388928ecb1c4c5218dd90eca18ac38987e5148614a44a9c73d0e26277460a8bd51bca13c46e147e58e261d144b38abd16021f944a9886092cf1c4c39e863514c627745608ab3182a15441ec8cb491272e6414047e597be30447188bd08ecb37640f587130f4e290c5478c3f0cde410c2c386ed000222143aeceb70d070e9c00546038002424229dc71d1a9d056e389874702b6235c52a89ef159507ae3a481ea8a4f40b44ce42d186b60b4436f8fac8a17142c2a8854515ad142e562853b158513b63ff86ba8737028c05482d483d7262c31581eb16dd0b4637783830cde283c0ed82cf1f5a356c07b828505a202120f5c71314861cf40f58bf3105a149a0f5c1eb1c990d0e16b89e6867b142c3ae41eb83d603ec00741eb8e260d0c0f5833d17ea2534558882d155618d434141eb868607ac1cd87e510622f720f5c3430dee1c4c0f587c114c61c5c4468cff13b907ae1a187450e26373c2e981eb13d618d45f7439b988e2ada1a1c71306860cf46e743439bb21bdc1cd8a630686180c2a28717111a1f7c38984ec86871d141a185870dda1bdc4df88930eca2fa455b8c110a8a3adc2398b788ecb174c2f78c9b0ec9224e37b886110a21f9c4498966937f1bdc3ee888b12cf311c38b854515610e6e1cd8dd88687161c37682d906863adc55e439b8e8a)))) (q (q (ReplayFast.packedGroup 6 0x34ea044c12f0c6a04bc3198003070a0224097862b051621dc001872f025e144c044862b1bae0bfc1c1837d0e621c94099802311e240b4859413381e201141e786ef195e04cc388839d07f22fec012413395460b941d3904d157204cc36a8ac507610b965198a7f135628d46ae8eed0aba346c621428b93d60a2a044c12f0c6a04bc319887700060df4097862b154614641c282e521ba27ac28983a70a060df4183862b15460e0c1c287310e5e2b2c007824d0eaa022469d8f470d76284c238408989aa137c099808908b5140e5198393137228d42e8850285cb03c428c87a70252144c00182e506fa1cbc1c2812f0c6a18ac08183a70706159c0078a7f0a2e1e9c29387bb026626222b3c51300060df43978731025e18d41c1851f09fa2b2a28ccddd025d145e065822118660172289c621025d11c6099845b932e27ec4ed83d70cc904be2b3812e815317a40544443801e2a340078cdf176e30a46c08b6c8733184c0d7c73f0e9a2f12097c00313a204bc0f189370c722c3c0d7840e856b1a2415a83f4825f290c4e88003070621dc587812e868728d4519839311d20e62172c72f0a32220a171c3bf1436116a15ecba704562a0a15ac3fb0daa112a0ddc8730b7904be207840d015a029c01189bc81530554054806b143d013e05680a714a20b540dd82248007013c6f7812f0006162c37787871d6e0bb2001c04f1bde1bbc09783a7057a000c3368d5b17f62cec0058c77077e219a001c12f0c6a37bc027858b0dde04bc3c3800303c6076c0cd82bd19ba18cc1d3800f14fe040415a42bd825e18d40278def0b161bbc0978787001e2c3c53f83a703360af43368d5b17f6135459d800b0f2631dc2218d3f04210af66f78b0f0006078c551804f0b161bbc0978787001e29fc08081db19ba071c1d3819b07ea04d4794853d0c42448409a85ef113e217c41885150a2e13c42a989f280070e9c0278def0b161bbc0978787001e066c18481010dca1b7c36c8d711ab632cc3198a2914fe000c31a82b587ea2a8c11f82b48007013c6f7858b025e0c2436f8cb3020218cc3778787001e29fc6ad88f91ae21b941d387191fe217bc4ee863506121b9437786df0db228a43198101001e1a941fa8aa313223ba47948f6b08fa1aac35a8f6d0d42000c7a1412f825e0b845e5804e825f27446f7804f074e0b8c007869b05ca31dc0cd812f0c6e29fc29988ef124622ac19f8f58825f013c6f782e518ee1d540cd810101460b8c00783a713a23f1c097862d161e0af409988a8825f1d5434d83a714fe14cc09788aa85cb159c23842bd85ca0d0c15e44719bde013c0cd8470825f04bc7ac4471809e11c428983a7161e21dc4e8862d0202035c0e382e5004204a40998a048a2735bc23842bd872628d45198399107a0af2097ceab025e390a238c02313a20b8c34d804f001e14cc31c810101e611c40f1867302fe35b2238c00f14fe0e9c7ac894b004609344ee84710aa63de2171c04f14860b8c6728c7685c7290c587863713a2013c17180d703aa3eb42f3880285cb0e4c51a82bd07b2144a171c2e513a21b8c171867d03b61ff65218637100519967948ee904ae39d2172c04f1bde2c3c4e886e3195a31dc00b871b0b161bbc17286650c711c662c58f4d013e0f1463b450782ba161428384510af50eae05683aa8d433dc479783d90a7919565d58bb68c03174430088990be114f664789a1171d0fc61f88c31190d144e1c98399135614f4289464b81e63b9230ac1e30c29191e2f3844b9c5e112a289ca35072628cc1cc84ef0ba22d6428940a98d36055432a864b01521a82302c5e715890e665a88af3073227d45b94579986a313463f43f1992a0fc464844dd8c6e375a027c2f9009e37ba168c39f1cf909c660d874319b1013e02782e10e3e1bbc3478271136e06241e383c50042182c1688b0f081e2a4c0b142d18e22027c0b142378e7a36d20ffcc011775013e02781db21da013c7d686df1bae28346eb804f1f5a0b8c0ed827114860b3c168866f14960a1411b8621017e07fa123d0ab04f904d62bc86051909013e12386330c56091c6f783a704e203dc377804f17f6356c26a81350cda333438e800b001e110c1088a7f215e1e4a027c27101ee03ec123863515460fd404583a7009e003c2f78a7f0af239d43238cdd09b9191e2bc8de70dde0c2437286d914521372027c04f071b2dbc522404f954609c46f780fb07ea091c37787870afe198c32380f701161a941d3812d071a1c644ee83d91cea3d4c10d8207042a38f478a8f4300520ed402747198e361bbc18489930dca1b6437183c50ff90e365518a33072626e41c683d91f3a3792323c621048d17be0078a4489bb3ca421ccc83073f387c3a18a5d00e62f4a123c71904e237bc26e813501f627445218b0f21da18dc0e38cdd042a40b42f7869b074e091c311839f153a2ebc42b885f0ea620c421c88d11cf110e61ec8c591d4636ec3628d78848f27a45198393057a226c42b8b2d153a213c29c8dbb1dd6191a09ac0fb01ee295c21c8135199a07542f3824690fb16bc43e44dd89ba1c663168a4289bb13742f7c5ef199e19ee3a68c148bdf1cfc5fb44dd84e237bc07d83a70dde274438c86770d36290c587863716760fd42f78623153a27147518f7109de19ec26e45ef857a17bc1c983d90a722a747518dbb16a2) (ReplayFast.packedGroup 6 0x1b5c4a7851e86370ea418d435b810a053411a80f1020607cc1ae8155004e262c39887b9055e00946e68ac4846b07cc04282df029a035c3dc898b0cc643744f58097046a004c01b844303ee0ed4356865b07520d6a221c663166a089436a86af0cb50ed63318411232908d60a680850f720b7c06b81f321ba025c4f580271316198c08383b5046a1274356865c846b036c331823504060caa11ac7310cc608d48ca43b5810a053416f80d703e6041c013873120f227ac13041f3810a009c398814d05be035c3dc898b0cc61c4c37780f701f603a40ed82dd03e60ad61da81550756112c0fa81c5056a10b626a8dd6856b0ad46b08f8d04dd0ad639886630e361aec73b8635056a3e921dac01d00da028c7a7849709a60fea1d5c1550896009216ec0f70e360b7c3778351193a1dcc0fa81550a8507ce0a687b90dde262c04282df01ae009c39880f701f603a40ed866303e6008c2f482dd093a191216ec66305ba196411ac2350d2616fa16ed003046907ce0a687b90dde262c04282df01ae009c39880f701f603a43318097143e076c0f942358b9a37620f9c6930d5a13146ec4097812e1f1c6ca82350655076e0ed815505ba1b5c5928451089e00940fa81c504820ea41958da703e5076e0ed8e62873f0094228831c86d3287c035815514de0092181c6bb01960892054c4f901e2040c16f80270f721cbc39287310f7a147c05483c30bd607d41818639085a08921aec773195a0d6e0938a84858f0b7c19687b920aa0b1a10ec21d0bd6344a181cdf720aa432c0e242e5939e15545f142778026048c31f827707510b763a781f5133e0712163c331046b369c112422d8e621c9439782290bd60094373851b1e9d08a639783e11a3e296c866826e84032e8428941db8dc23d320b1c74516fd05361a78085875618ac0a6808500060d7453f8749000602140a6835d14fe28d41d586210e7a0d6c0b18bd50c6a2a8c1eb82e482c702140a683ab09be000c1ae8a7f0452003a0a6c4df010a0e9c1d5800306b60d740a6816303b619bc29485a30c6a08043a1857d15c2325a0edc163029a0eac26f8085074e000c1ad835d066e076c5db8a0719a22db4546822d0b160804343866d1906110c66f8c750fea1fdc3f6885d22220c4c5cf8ca50862027c65b422d80060d745b6835b140e02145db8337145608b4641844319be1fd43fb87ed10ba44441898ca5086243bc04f8de4845b000c1ae8a2b16da02145db83ab0dde198c8778de506062cea114c71b0dde0c0c6ad4201845a065a0edc7430299058e3a4814d89be02141d5800306b60d740b189cd18262cc45c082dd029a292c29485a30c6a089c5ff8be115460d9c2a98228829b137c1d581db0e36198c0cb814c83b7000c1ae816318262974598808517020b7461483ab1842174c11586430d02188460d414d82c6000c1ae8a21182602145c08c2916620d6c4e683ab09be0cdc38d86630c42306c2e8814d1bca076c3fa87f90fda1eac8888bf10ede1a7c0a4839f02e1076e5c08c291662304c4e6907b06d2089c0a4876f186e2fc45e991110fd621641ac86351545053616e8c290dfa05341b487f510c613c44ee83031109058e26f80850756000c1ad835d066e003c38d8663032e1cf460a8b330dee288c5c189cf0c4230740b187f506d205240a68de50ede2fcc64085490ed1058e59986f7139e223c42d87ed0e2e35746408555079e039e3d389dc810b000c1ae80e7010a0eac377871f147d021607381db06fa0eac33782cf050a00f416383b509be200404281339a721a62073c751076a0eac001835b01ce04cc315823482670b841be8201026612a4257801f02c6437222ac4f912d22bc211ac00306ba0eac331837d0e3e08d44428dd6846b0eac31a83ab09be20041fa8003076a039c349835b0d5a305c11a40e7876a000c1ad837d05c20eac1ae86350c56087c28b84df1002115486c87c501ce2b5444188f10491115640082e106fa1c7c37789eb21ba228409985190bd6037422a908f013e11f43888c790b99146680b88a08a2f0df437786631bae1e1c2e586ba8a27055458e4503a02e3faa276c5871106420c3ea44df80060d746eb43b58c420eae001835d14850d3662d8c2d086a31221a1cb8305ba2cca17fc3db1b7e382a163c2e103b608f43ed82c70aad058e251816285c7184441142cb93662a32156c7611232196211ac7610816103c2428ab713d5073e5918660826702b41d58ea6825f0b8c24b80c11f95022e2bf887c800704bc31a812f0c56000a044c4d51f8226b424b400390ee04bc28c851300061cc41c2838305fe1cbc04484d5011604cc0e786bb1a72125c11a83bf0d460fec15681e11d59073e001812f0a321cc41c283830112135439782cb05a6125c49c85cc81170e0c1be872f08b5022628980030e620df41c28383025e022417f85190c660d0c551812d074e1cbc17983f50116137c00781351ea639d471e88e70eda1dc43d887f1069a073c1da8f42839f08541058df71dd23c5433281ce89bf000c1be8383025e1cbc289845a88e313546f0819f0b660e4e10b84ec86872a8c1c98a7f137228d439e800f07b2310c3a486210dee2e0c519834305ba174436384f11bca027c228887c88b71d8456583b18046181217fc0fb011107ce3ff822482671d84048408b942607cc04586bb002e)) (q (ReplayFast.packedGroup 6 0x290c16e866321ba27ac04b84430b9e11f470f89dd1bca382427882ff02e62a0a13cc62d006502a60a6800304a60b7c03882790c6e03c44c180a9071e1cc41ff8a68815318bc001863718f60f7c0ea863501510c4e0aa841084f3094c0a687f30aad09de00182770196145a129c14d00060d4c038825308a605340018c7b006616a4522851313ba0c4c335827884a701c4229814d000631ec1298103098a07542ab834b1bad155e0388453098a078c522814d000631ec0e385130aab1acc42b884f062515264d89118862709c468e8de51c1210d47228c830625144e5228e0907ae3c72262cdd7029a000c0138453148603ec39784c488fb04d44e144399a3a379470484351cf610e4798445388a618dc2d48453829a000c687845288b71c2416f896688a705340018c7b1486198c22d444394e62b12208c71b1d0a1b9c0fa82ae87c31cbc51e85fd00d212ca184c6d70db21b54184872f0e6217f45928ed3195d0e8e359885f11be20c47fc8dc4857b0af4665425392e622d448188cd125e23f44a8419383c618b4038823f0416094c0c9421d8476091a0ddc65b0cba179c2294193a04e2a22038c07118f6021206bc02516ce036c29a4071809a064a027c1e3069e1854022862f05be035c3dc804f01f603a4769809700e1013e16f81e3069e11dc30a862f0bb6011431590ad0e5e035c7e6824107ca2bc454380a700ba013a0c9c98b0c42262c0a686ef010a0b7c0c9821d0e3e1a3c1be87b910ea07540f080dd004a06ec3878d231cbe24541d182ed0a320f842c1866d0996120a1f0c085029a08743dc837d05be064c43a82ed0292071c1f041bb8326021416f821d06fa05343dc81d510ea037434781e1004a262c37784110cda20047e985190b06112428481bb0ae910460a68085043a064c16f837d0f7221d40a481c7082204041f0c7131c3e2dbc39e8d1d14f22ebc4588170863711f443a80dd211e22942e6421d8326021416f898b029a0c6c221821d07c2006c00e80ab0bd623fc3de43e181f6040431a858d0e1e19b416f86ef020603c428980cb219a145c01183e1045a122c0138d230d72081c3cf832c8a2f00947d981f509a5144e07881030b1a0404387866d05be09dc01183e1045a3e940138083040e137e832832c84ef1c3c16f802503ea080c196421d810a110c18d81931316053413b870f0cda0b7c26a821d01ae065c26cca11203a43ca10ec5890cda056c31a821c84ef02144c5831b0cda0b7c0a6871304ee03cc06b86351aa2086c54742778886262c18d866d032602140a684d90c6a087437787230e622c4210ec2df0dde27ac86e828b043a09dc6f5803d020d136622183510109110e4c5831b0886040433681931bb203ec262c1330341092e756824a845b1bbc08180f10459110e4c5831b0cda064c04282df029a131422184d5040604cc0d080ed01ae081c61e4443980a064c22144d38d720892262c98b063619b40c980f301ee3764257c589011318d4254808902670b4c09944a98106030c09944438e261d1c3a488df197e28c448d8a628637064c04282df13161c4c37784430636375c38791210f4e18d47608abd21b6002a18dc193088604044c587130952375c5b7873d0e92347453c858719822f545e283d719ee10c459c831a895303ec22142e58e7a1d24172444b9a2633ec04f4443810a10440c983510e262dbc39e874913ba3c045ea88f5139d0d461a88f3d193910460c98713180a298c5b7873d0e92277468e882d17e50c6e389873d0e92379468e843517a909be1038410846b0c6c08341f386ba0eaa0c9c19303e6262c331871b060e22146ec41f384de30140a68085032608d420881f3088509be389826f1316198c60f444393d61032208c1e103aa1c6c16f86ef0e1e2b0c198832d0bce048c3b98fb284df262c331826e86371bbc16f871b1586179c13b41f383e602140c9898b029a1c4c18d835b9002375a18dc1e103aa081c18380e914ae0eac5628773219507ce04282dd01f607ca16ec351193a0b743b981f7004226dc1d441f3832607840ea898b01d207cc347831b0c6a29da18dc1550cc60da47db865883e7262c0c981d5063603a40c981e103aa071c4c5866306d218d40f9431b882240ac302426f8c6a116a11ac207032507ce65c873d0e262dbc3a48de513ba3c9c5ea41939316198c38d808505be0534377802701ae1cc40f9823506361c3c137810301e208a40c9806b00ce01b450f86ad091109be38782df01ae1ee401386ef21ba0b1c04b835b0d5a437438787310e3609bc03686530a861f5c01e8fa486b707dc331865d232a136484d431b846a07cc04280270e620b7c0a680d70f72262c331831b020603c431a835d04820eac0aa81f5038a0d6c6b086af0d5a0ed611290af09110d6e18182d303410c6e11a81f3010a0b7c0a680d70636262a137c7310cc61c6c244826f007a18d4344431b863618d4145431b8a4e069211ac08505be1c6c11a831b020603c43de8b1502a90c6e04282350e1e07cc16f814d01ae1ee44c590dd13d6025c163831b06b61a4c4f588ba86b7198c32e849d23290b1e16f80d7058d0c6e38981f7075218fc0c1876f1bad0906078810302aa0b7c06b87b909f626fc57881f5038a090418d4235810a053411a80f1020607cc1ae815505be009c398898b0e360d6c01181f51d0a) (q (ReplayFast.packedGroup 6 0x18d453186210006374c16e8749183a0d64176c8610fce205a16ec71305a32a9c5c142cb8006374a163c72f23290b0627d89be857b148437a42b589fa25a208ac71d0e363fc408a428b8006255a13bc03d12f106460c8852c84eb00a4160426f88062cfa130c20710fd05362a8814c84a7072c513424d87b617d2125c7450e920c847fc8bee8483000c0f1423582ea3faa116c5b1089e128a114c587086e05ca102ca1b150d07ce3a2834883c71c4c54d41e18e26373c0a689dc83b70fc42a888d083ab1f041a3850a838b0fcc1f28892832713e438781211e3d05b627c908302d905ce10984f902db153c5d18104829b1af4646871681930324142412f8ce60a12081c54f16a903f685288e681ef067c10b40f38aa23622078c57f0aed03b67db84ac81d31c6c4dd40a9847629c2044c0890dcd025e00d801d0bd5009e13a8026811307147c9408597a6308421a8bfe80e306e4240404f802e098201fc4d10939000e001862514c2000e0428d0f0005009e26b8fca8007290c001835b0dde00fc1c2804f010a0d3c16f80f3004e1c3c07e81d5148601c432589590c6a02a4547818880e3000c3368385004e0b7c1a7819709aa1362027c003007e02145218dd70cda03b41c2802701e60b7c1a78197040e1b4c59a403f807e290c0428c7b000601c402781e303c2375c33684ae809f01c401f8a43010a009c0198dd7010a31ec0018635009e03dc398866d011101c652180030dde1c6c038830717f901c601f8003148619b40428c7b05be0d3c37780270c561cc403880e901ee076c15a4071807e290c315808518f6000c6eb8635009f0a2c293403f9486021401f8071009e009c1038085004e0754387800305be0d3c196877308a9013e08180f1000603ec042870f009e31ec31a866d05be0d3c3778725045a08a400d827680e3040c0788003007e03ec042870f14860b7c1a786ef06262fec6eb403f9486000c377803f03aa0784078830700e21c746ad84e680e303ec01f81e100e2021463d8a4300061634336809709aa12a4097848c812f03ec0d2403f80e2021463d8a43000618d42c682df069e009c078810301f61c9401f86d510ee025c0a681f70b1a19b40b6919509aa06920b6c66d1a721ab45638496829b19b411284d305a639dc24b8caf0919025e0fa824a80e3021463d8a43000618d42c6866d05be0d3c078810301f6025c1ae81f302aa07540fa81c500e20c0c35c8549034901c633686ad0cae1abc1da404f83c6177a01fc2df000603ec49380f1060e2cd42ef81f50459000e0a6803f00e20b843dc80f301da05b4027800282db053403882e11f5a00fc176803f00e21c7c5218663032e375a038c03f070a053400182df01e6009c0768071009f2c3c02740a9840a137c02e40718dde01c4054814d000631ec16f803f070a11dc0798101004e071c0ea8cdd0b5211f40b681730896375a0b9c555148905b61fa823f08fa3ccc29e82bd1d321aca054c03f070a0534054800304de009a054c03f070a0534054800318f603cc01380fd01da07541ae81551bba1ff2054c03f070a0534377858b0f0e000c16f80f3004e03b4521804f8e12081c59a403f829a1bbc027871f0d1e0b843dc81d503c60784001803f0e1e150c05481890bd500fe01f8ddd02d900fe027837d029a1ee41708fad015200fc38f86ef0afe05b431a831a82db0534027837d0f7205b40b9800282db02a40a6804f0f720b847d6803f06fa21d40a481e3038e01c456b86331c3e09c40b687a910b6226c52240a9815218cc377804f06fa00fc44b8dd6815302a40a68003009e1ee41be817382e6290a054c04f007e0df437785810f0e053402787b903c207540548a42807f013c0a6800305c200fc3dc81d51f5a0df41378518807f013c170837d029a00fc00187b903aa3eb428c81e1015205ce6ab845a81531a3c0788f9302aa2bb4042403f8b52013c0a687b903aa0b847d6837d0a32140c121803f03c61a3c03880a90e5a064c2c98173148608d44bb8a110d26221a11acebf1b61064e05485871bad05ce23e83f5047e0b4416540a9829a1bbc02782e10f7207547d6837d15fa1462027c04f0c6e16a40274097800613ec5d080fb137e03c47d98240809f05340018d0f012e013c6eb810f0edd013e0388097029a000c02780f701f602a40748193046a071c0ea902b049a2fe41038172849b11f429f83a3146108d60a68003012e0b7c013824d03ee0ea411a8291065d08d63988234849b053400180270e62025c02780fb058e08d636b902b1649064e02780e900e205340018c7b012e03ec05480f70326071c0ea8a430cc60da433c869514b20e7c4a0896b12ca315c3004193809e03a40a68003012e03ec07b82df0dde009c39881db148505ce284877315b102a607b871d05be1bbc0f1847701d20f841848396809f01c40a6800318f602a411f804f07ea11f41658c1705a1013e0548097029a000c63d82df03c6013c23b872f182e43747e6824d0c5617f451e86d501ba064c59a40a9812e2bd408180f1012e05340018c7b03c6013c23b8b5507ca0f8204bc0970c6e16a404bc253029a2c3c0a6800304a60d44038827901520fd423e8097029a000c63d82530e1e0b7c3188c1713d6116421c409781520534001825305ba437404b81e10469025e0a6800318f6094c054827900e2) (ReplayFast.packedGroup 6 0x1ed446d848a8367072c12f405980b2000c19b81bd0336075458381f503660b3c0e981410449075619b8059037a18d4027819b0b0e1bb42f68ab703aa3adc33782cf15ea07f40f181f703e507f62678bb50d75078e0a086211aae066c31a85ed0b0e1bb475b8af5059e000c11281c703a607741348f9311060f3c70482711b9e379468e85d113ae335432a41d580b206f4027833703c607e40fb81f50bda2adc6ab819b0b0e082c07c910b1f26220c1e783c303aa38241388e1f1bca357442f87ab03e6133c7fe8bb50f9a347416389d715de405432a41f38b7e238c05741e3841217b40a0862101d603e40cd888311e232bc2f68003060e0f3c6ab82251d5a0b4c35780af09762a4c70482711c3e34746f289d7086a1a0467b8073151907560fb8a170b62067c05741bd9aae290a09ecd490a3d01fe25e8cc30972317a02ccd571bad013e58a800303c61c5419b807f009e37642f6813d033601643898a4304a6056e18d815a83270ba40fa8c3a827b04f40ea8c0305d207f461d413d81ea03ec3878313000a2b340c9404f80061c540f9813d00fe37646b281bd14c618d402783cf045106f61578d650e921cf41ec824b03790abe39e81f315b9013e2688589033640ac2e68485009e33ca0fdc6f11c2507ce09e807f0e260cdc6ec819b148606ce336858d0dda135458382b51bc2067c24b84a7127223fc6ad8389026e07ea09ec003036601fc38a813d0c6a0c843a583db045104f60d98a631aca1d2409e873d0e2607cc4ee824ba22a2fca114c23914ca092c6c58d5e8367000c602807f1bb2066c00285ed066e0c1c44184fd221606cc104c1371b65081e0358067050107ce39e81bc83ab0aec2c6843680ff0cdc602807f1bb2075412082cf0c4219bc00080031576067c0cd8229023a001413e834f0b6a378208ec66f0002000c0ee82071876047408641d58bda1c4c602863900fe000c19b81f300b307e45868ee7225a01620decafb068e307203fc0030e2601fc54d413d87b20f5c5e3411d8dbe1b4447c407f90a6000c0f18d6500fd03b6008801d07f63d3a03fcc0501da1c4c2f683370c7219bc16782af05ba37641a7811d040e07dc0fa80f70bda19bc1a782cf000604cc87e89df00fe02441fd83c106a60754389874913ba298c68e833d145904762c484d5059e19bc07b813305fe1b4c3648eb704060cac08e81bd027a08920dec589041206f217fc2ff11ba28246f042ff89aa0b3c33782ff0406089409e832a85ff2b4c2c484d50cde06f4101838b0dbe1b44104c33304123f2a16ec06b00220074033806d211a0fec24542af8006301407681d504a71c4c39e874905fe2f52076cd650dda301400187130bda0cdc31c866f01da16346ec8bfb09aa0d3c75b8bb5110e094c35181f7168503b62f68713180a18e4167866f0dda00140e981dd043637642c38eb701da09a43a487150f5e221439e8a6318462f545f98c1d14f60b7409d42698b0e19bc3768787055e09a428f80eb100a059418e43538b123d3483a80ae844701ac111435196b63ffa0dfc1bf0fdd0b962c382bb07ce0eba0cec98b0e2610b40ce898b03c2003c167884d19de199c5a28657142106764c5819d09aa37620cec98b1bb2003c333871b03c20b944428185833a0612172c00306a21c4c0f0800f1bb20d84172866706a6377c7354353801e262c31a86470c42199c56543519bb2066c0f041858cce0614658806d088e0e4a1a5cdc71df237aa122cd9112de0914012434382ba141c5be80ff1dc219420f0c1e10e7a0cbe389800315650c6e333847084a71bb42c4866717f61e1c07b834f07110786001898b0e26375c129831b001e199c38d87130b1201f4197834b1dda07842d28001069e19e46f2873d0e9230741a18bf30ba222721a7c4d51bfd0d2e26a86670d2237fa197c37f047a3adc76d86d115a901f65fd84d50b12199c226832f091201f413982170d75094e39e862104a5057e27d815f09d50d2626883e72232220c2b7902d09090d0633c8640865f19d42c1844d0e061b346b18695042e132c5e1431b80060c6a079c3d901e50c6e3a487010e7a22f400281c70e26310c52182d91aaa0c263108c1c860f23c480640ed95d62bd2002c04d000a2dba02bc19f00ae166437180ec800b0c1c6ec873d000a0c2438a804d06261c4c521863505ba1c4c521874914c6188460e835910be203c20e84b1114a4462189c7a708462ada184c7490e7a0014389871514c21c4c17fc9dd183a174425b42ed87b6145202bcfa700ae17e2002c30700060014389873d03c21bb46e987491486375c2c38eb714be35f416ec71307ae16a453141e18e7a1d240f040058e920b7417f8dd305da1c4c39e8b8318460b6c7958a5f1486375c33786350626298c3108229000a0f5c4f28bb9083d0bb63a4873d17062f8c61182ed1c610bfe3a4871b05fe19a418483138e7a1c4c5218dd7110a18d416780010c42298c5dc8bf3183a0f5c09d835886131cf40f0c71317c6290c0f086350aa2298a17fc73d07120c24189871315820b6c53082fe86271c6c3a3816316ee198c44243098e7a2b0452f8be307b635f216ec2dd13150c0e84f8ab106822a5a16ec7130006294c18182dc860f1cf474e43038c421cf40078b690006094a17fcc1d1faa297a129c7130e92310c6e78c1d04a6297a16ec73d1d3a))))) (q (q (q (ReplayFast.packedGroup 6 0x4b402890b6824b12542498f1305463c42071c003021102c6001810a814f1dd482f40a588ca3e84346405380a62952051cebf0ac215cc25a8f0a80a704b407182e70135014605880c71c5a014c09281551e12014405180a7014a459c78180c71c5a3c3c16e80cf1e1a40d458b876b0eea094412c82551012209c76a8eff06460dc4789863b0cae4214785415580a2028c05380a522ce3c0c0638e2d05ba055458b825104b2095476a8eff008e097a0dec4911e15055602980c71c5a04960968a4114a9014605180a700a602948b38f03018e38b40148f0f05ba033c786845d08c211947858f09077e40a4821863b037a3c4c24a828f0d52049481a876b10221a2c3a08050824b031c71680a31b1a04b452a8045024a036c0aa41bd88ba014c0678f0d08c23c2c2328f09077e06f475e90290c76028c05380a522ce3c0c0638e2d05fe3bfc1448255060608c483b8274824b028c02280db02490c0e1b1836520363c1a029c0cf1e1a3c4402985c31e1d0bfe22e84650c1e0efc784425f8bf6097a060c7d920bd014e02980b181823972029c0cf1e1a3c4424982dd0162029c05280a3018e459c7168f030052014c459877508ca209c78484c705eb0c5478942dd819e3c34787841b018e38b2130cb1700f2094412a8ed522363bfa108c41b1165023e271888880b3016433986dd0e3e1c6c36986db0dbe1c74392861b0c56077c34d82dd0866002c84589b508da123c1428d6d04c2088410f81ab0f3a1e543cd87a30f261e8405b830d011d01662c883870dd61e143168059033618ac604405980060164010801707c62a2c1e58d4280b3000c6f78081070e19cc375805909923ed48358ca080b3077c108801f01021bac1c3809d00b108460408673196237bc2c88211088a11a41f6834a84230e1c33986eb0a76084216ec6eb0bfa1c8437342c780060b1a169c04f12990b1e88c86350b9a162c1528d968467013c1818ae3169e0ce45f841bd8ae6400a0a8c3bb08c608cc7c880768253104c0de8acf081a4164010812902a10abe337886e8537000c6e742818536126c695873b0c79079e2c790ea83b306041c4412783ce07640124125824e386c0924269809e1e9212fc1b5000607a212dc7b520b22b3c2414237839608da129c4d50b1219b41a086ba8497072c523422b83960b6c115897b1c46215c43087530fa2096c1b3423780062a8211ac001050a1adc2a042298a5e14ac0dc420983ee143c25a41f98c0e29da0fbc49108be1efa0f2c61b1925075623785688387004c54041bd881e10340538bac81cb1b5c07241b3a0fe4154140418798722e120b9c3ff2215047e387811e82b7304c3a18abf19a1013e0b9862b02b6013c5b7418589a2162488c8349020616fa0adc15b0c5605ca0bec8a5205610341e3857482e70cdc6a98a4282bf161c1e4415b809e056c3198a4482b7013c19b8d530f1104ee39e8abe80b3164439a40578dca0ba4175908306a20412027c00300ae013c02c8f34823f0bac63e411d81fe0d42081c667014e111c264849681cb1b8437280e4809f013c02cc7091b31013e02780570206290c3108635000606f44cd8059030e0f643a18d5d139a217c2a98d588207375c02b8003009e17b437681030e1e1e9c09d811d03ca056c521862102be047c38f82e7012a0e742f581c321ca0e0411a415f8c6a015c001899b009e06f434087a7079e05cc4eb83a1097e268c115843109aa2d14104413b9bae040c10985870dda015c001871b148618843c38635000205cc55d838115ee1a741d841038206013c001805703aa375c2c386ed13361bec0be81bd14863adc104813b023a1a046e781cb0c0104ee00185870dda3adc0ea85ed0cc61e1c7358635130a04ec26a815f0a9104ee00181bd041217444cd89a3027601cc6e782b3036505f602b833703f2251474041039bae015c0278a61000607540de85d1023e266c0be8a430206056c2cf84f31b9e1d0c31a82db139a061c2a388388207000c08e8a4313361a0437f811f0b0e1bb438e810304563d046e7822910d905f600181d5037a1bfc08f85870dda05f40ad84f314861e1c31a818703ee268c26a854909aa06120fbc1f7087505f6001899b037a161c37684fb045a290c3c387ff027605f44d1413b800618d40c3835907ae1d0c09d8547139907de16d8dce820708246b8866f02063a3426a81f684530b6c72c417d89aa113403e817d0711082652e85c5145d047e08f8b8083ab2b8c4f6834517e106f64fe8c1b068a2be20adcae913e60d145ff411d95fe28041a28c2080b3278c5f0834515b5015e02b804f1aae260a02bcd570b52015c6f7805900060cdc104815b06fe06f433782cf03aa2aec0cd811d217a0a120fbc64110c9015e02b8d570b51015e0de820902b637bc6ab8059009e17b419b81d503ee11f402b41f7957600040c982cf0cde0d3c18d905d023a09f202bc15b03aa37bc2cc833700b206f40fb8d5700ae379468e84f11d45015e337805683ab013c6ab8f1d009e016410481f71aae000c1ec82711b9e078c0ea85d105ea14e478242098c4206f20adcd570006373c02780591bde06f43108d570bda07dc1388e3f0ba2072c0ea859902b6379423e84f11b7e17ca0eac1e303aa254c11b415b8336056a0fbcd5713b907ce27785391459078e2cd8bf083ab318c4a98ca483a7) (ReplayFast.packedGroup 6 0xfc213802e818338b40038054814705fc72e403f807e3c24211802e811f117423a8f0b09222242023c813104900fe786808f1e22124c78785c3000e014401f8e930a46011c0ca8ebd02ea3afc2b081a30b4e05044258e2d0fb22932023c08f1e223c3c786803f1d2600bc00385ab1fc61dc4526842b1c5900fe01f8051026e02c40d180471c59023e028808f028206a2047c0c11d263c340038e2d149a1dac844880901463af48278521011d030629882908163036c01b813901610266028845d08ca3e1c72e4047800e05a40bf864f1cb900be0178f091e1e011c43b8e2d0832282a023c047161e1894452408f8b7215840038e2d149a1dac40484b5164e3c2a023cf11161e3c3c0178f0910ee0a447168e930832148c0ff402f808a00fc6c68d8f0f1a0ef41fb845d008e3af40178069003e034c06f80db1d26023c2ec8cbb17121c1429f8f0e811f06341de80070ec210342058c931232062c7858521015a123c788904f0ac61e44834919702ae10fc1b1824f19d501a60018fa2805f00fc02283bd07ee1e342c8802f003600641f486171a7900be017803f008a1e342fb80450f1a0ef41fb86711b1a363c5c4860b062a10341568f130e0e3c3c31581db0a6500be01f80450f1a0ef41fb802510ee01a418a8f131daa3c3c0d583bd08ba17b4716802b005e18ac30d81e513ce1d847888f0d1f02170c108402f9c5a3b5422e80071e062d8401787751cba209c23d83231e1901a61de81d6808f00fc022878d00d2037425983bd07ee19c4023859102f6186c8594047808a1e341de83f70ce2000c360403f800e14340238f0d1e1e00fc04c8e9301e2042c71680bb011e0ef406089d301f603d45648a250196157c41d882121121dc4827903520ae29ac0b540cb8a42148c20484ab1e21030604783bd0a36011c786810b1c5a02ec787803f01323a4c078800700a236346c785c31e2212ac64984091fce14840608ebd209e3f8c3b8903520ae397476a806702fe08a488581a281830114034817501ba3684087408f821638b40238f0d1e1e00fc04c8e9301e214340038f090f7629343b59089011e030429080ca811f001c5268775104e1dc4410855f03ee1484047410b807e21da078c41b00e9026601f8f0f008e3c340288099083642fc71640999e1e011c786803f01323c442e1800713a603d409c810b1c5a03c43da409981321eec7f4410b9e163c442518c451a663fd2078cf0f008e3c3420d803f000e14c478885c3026e274a065d04f1d7e3af201fcf0f008e3c3401f84231e121eec003842b1c5a29343ba8827018207dc785902b1f6e181c22e8f13092a1efa060c5c31e2212ac2db403f808e0aec2098f0d0a1a001c028842b084638b478487bb1e9200b45268fb71f0e1db47858a19101600fa047c7b51e15011e0288047120e023c78480c11e160eec023850d000e014420980cb01ea3e1c07840cb811e0304785810b0f76032a085c4131e120eec2868007071e05bc078ce5d0062118c1ee880d0eea40d42148e2c8197001c2dc85971e210306023808f0f763eda047c04700a23eea03ac8771c59011e028849f008e0f9c7d7862109d1014e12c80fc808f0ad487a84f9162500fe1dd83dc806b413c75e400780a204b40d480031b1e001c78680471c5a2954148803f00a204b406d81a1030236347da805302d2261c3b785c91e223af401a8e5d005202cc6e38ef91e12054478581d50939014e2e585c90f4e13e423c849f1db232cc276403f808e38b452a875501b6001c7868051011e1334029803f00d205d458c8160807f01d478180471c5a29540038f0d011e1334028805312ea3bfc14485c91e22170414885210eaa00d472e80b3009204b46c68d8f1d7a1dbc0c88f0b0d3a00fa029c0071e1a023c2e48f1109a2170403a8f03008e38b452a82910a421d5406d80351cba02cc024812d1e0e440456c828d00a5023e028812d035101d60238e2d14aa0a440038f0d025a014403a85cb09a213341379131011e1ce400189d4811f001c78685c91e2217040238e2d14aa0a44290875501b600d472e80b3009204b4783910115b20a4c029c05301e23edc75e81911e1501d609687c8808f001c786812d085e032a01cc2a91dfd00d60bf8039025a34fc01a80bf000606fc0844007800e04b4023842b1a7d011e0038039910229547164007800e00e4784812d00a2295401d8e2c800f0a44096904d008e00e47848e5d025a01446c68d8f00760ef403a806900d601b475e8eff1e161de47168029000e0bd203ac045023e1c3c012808f0542000c0d08987177e2b9c180404780723c240968051007600e478480c10006397405b812d1b1a363c716822500522ad402385fb0eda1d9c52a82910eaa3fbc5df870f02d201d414540c1825a014401d80a79c5a01e620d8f0e8073397405b812d00a2119401c8413082e38b410d805d04423b5400b8f0304b201e46cb877f1e261d8c1478b2880733974232803100720304053811900da3c2c1dd83dd0006143400c8011025a042a08cce2d08ca00c405b812520c622cc3ba88270985029e01c8e2d1cba203405340c1807238b47818e5d018211943bd8815104a0dbc03c811904a2095476a8f131dfe06d488d82a904923c2c31d843c807339740aa801700723b54232842b04423c0c03c8781104e04646cb8f1282ab)) (q (ReplayFast.packedGroup 6 0x1b41e2802481a7000437680d30a3a2b92069c0210cd21b8c32f806b0cb20b9c38787a7021603d484380d3218d042e083802105d619a4001871b062e0412083c6690e361bb40228043007a084c08382bb0b1a296c24684470469041e01e800115a2008402186690dc600f40838b0902163edc32c8403080243e2085c0210dc6041c00b8fb70cd2365c32c40b58cb602d432f41078cd2180a074c6690e360c5a064cd3f0192017206bc2f71b79008638780030e361ef42f485e70032008416783571485008600084f90dda42e488580e901fe19a485c871b0a9e404458d8104803313e40918b9b09560d5c010860c8027108c083800302121474175800302121bb40b6870f0a0a008400c8013003e035c25588ff1fb9041e1aa811f0042004c00f80190e1e035c2558ff282072b7c15e8ca481fb153c0848c9309f22a9207dc72f0e4a0c5c39880011f3e286c2a7840881e3327c3a18bea81cb31442a285d680770b9401d40e3902e2e92070c04f074d03765d78afe81b3008c6c88ed081ab154c13140d381f203ac16084e3040102c636780b08197162408140c5809e2aca047c713011d00be067802e80ef1bcc03b40c186aa064a05bc04f065d02ce1e284a5222621ea054c669015102c636e8a14814f013c4d340a388262632050c66d0c11026e0a682628133013c4f7403b857600ea025c04b1475023e01c819c810b16248864079801e021454c8297086a2bfc19c8b6480ef1be437f8ca480eb171c16386ba80d32924546839114b901463758c6c809708dc5af4049825a00e2023c003153d00ee40d81848073000c1344035809e2c02018c001025d00be2e484a080530e1c572400d8c421d82003c02f001a00a478480071d2600c4786809900ea369c71680471cba00f47e24031893e109c0188029001a001c749802f08121e9c0018137021100c6014800d005e0f1c441803a800f00a47848f0f005e001c01c80dd1d7a00d40248e2d005a00c478680c10ed642242d580f080630124716803901ba3af40148f09000e36346c78031149a12543b58f1321120284290904e809300e4017802901c2220c024403581c2037c01080291e123c3c6c68d8f0826105401a403980523c24787800d005e00e420a84191e1a38b401b8003021a161c3d3851f09fa2c4a01cc0291e12003401780511b1a363c01c8f110b92171c7868099009638b402380311cba125475c8f871e26283419985b5218604f413b404b806e050401fc003020900e601c8ebd1e1e003401785c1000e148c2d587991fc620fc3b8855f0a1a00fc006802f000e01446c790351cba3ae40348f868073012c0148f091e1e003403c8f110a46065475f809b0f7601dc0a08e2d00723c3424980308073003404d80291d7e1eec03b81411c5a00bc1b185610b82001c0288d8d1b1e127c3d68287007204341be84871f6a397402f903501661dac53e8f5f1e16126c1e281d50c9a3c4a01cc287005e1704003803d0086397476a805f206a02cc3b58f5f20ee126c47d80391e2501e6014800d005e35d406c810f202e3c2c441856100ee00a4784802f0b8217240a08f0d041238b203bc109020e010c3dc40758f4e0a42034ca0d217900a601780290b1214741de84231ecd00fe01f8e2c8093003401fc14101c500ee00182a4805300a401f8e2c805300a472e803b077a011400680071b1a363c0248f0d206e3ebc38580690a3601d422e8b7b01fa094414582c51fba01ac0e0802480eb10847d7849f008a0144840861709c901260148e5d00760ef4022800d005e011c22e84611e1601b42528caf1f6e108c15f806911e210243f0887c808f001c787841b206a1dd4413876d0ece02cc01785c1098212542488f131e1601b413081251e0500a6787800d000e0314786803f1c5a02ec20d8047005100fe212887680770ef4787800d005e1704003805101a6036c06e8e931d7a063401d8e5d1f0e0314786803f0196045c3cc882700ea00a600680c51e1a01447c38f0f005e170405d841b005100fe0038413084a38b405d808e80770ef421180db1d26037475e818d01c2037c0698f0f000e36346c780cb022e3f8c3b888771c5a40d420d80359e1a127c7ef4031801a00bc2e08007013229348b187be801b0034051402988ba11d40de84c0801b00d4716802900623c240b4802f000e05d475e800d1d260a44290876f00763c34024803f08ba11847db8f0a8093029c786403b833602cc02485c1000e17247d48f111e1606442b182871146127c220400d800e063400685c91e223c3c2d5879120d2412c2b085631f523c2a006c0d5031a38b4059804900be001c786803b2112003408b84910a423c2c21187b480773c3471680070ed601e481a400d831a001c844814b10aa20640068287072a0c2c1b183a51e0d00d60188f09005e01440cd803a806300bc01880b701663c34716803703361d6a018cf0f079e00bc2c581691b1a363c01a8e9302ea00c471680b102721e9c70e80e50a3d00c6018802f000e106401f86cb08ba3c2c148876f1f6d00d601a85210a463c440ba8ebd01aa0634255803102d203ec03b87770296054c2b085be81f711942318f0d19123c2a01ac03102d2001c01a877d00ee11742318f0b1f6e15840ba8ebd031a09fa01ac007006903c62e48f10806b05d47f18034807f40d405986a6805f) (q (ReplayFast.packedGroup 6 0xfc3a6825d00e1015e001808b00b900c603f805700c2019402f808d12aa22dc018893b09e215aa018ce03011a257c02b88b700fe255402c806100ca017c2c38031128613cc2b5408d9c0602343a18910811b02343158743012b24a448e408d80fe027404b8e03013202a43a1806100ca017c4898095011902a602e86e900c2019402f856d108a20740548ae50b0e1d0c4898685121502a603080650ada21243fd838306fe1d0c46a894911e50266334805d00ae016403080650e8624246e0837f0002026448687f9108e15b204bc06100ca025c438884701520ac42b68743011b015c02c890b011a2432054c07f013b1d0c487409780ba01940318097013a16743248cc70c3a0ada04bc62b012e245c3a68970812f01940318649126102362c3803080ff025c03f8097011a2394294892912f9023604b807f0152025c482837f05e6017402b8059011a392a054c09700ae22dc030805f0152025c4a4800311c9025e70180970cd20174374805700b2018402f8743115e24442bf847f1f3e23cc46a894901531fe43d58170812f025c04ec743122d025e04b8929013a02a40608e0301650306030806312020dac48e40b380c2018c059836b122214a446a40b391a614a45d240a9813a025c4a4874311e50276494806500c61fdc42e83250c920adc02e861b0c3a258a04cc05700b223cc48489111292283446a40978e860dfc02e805700b224a448e83290afe025a02bc05700bb24843a1898080af015c02e40979c06244202ece0300b9025615883db0d6101fe701895e80bb24443a1895e80af01fc1c3902f00ba000c02b405d80ca017c031871f0e3a06dc04a8d2100ba34b204ad071036d01fe02f806300fe06dc87182b880ff000c03f408b8e9a18cc470407f80ae0e040ec40718c6618b44b1405d9b96408a02cd053036d015e0468be480a313fc27d84fd004203fc01240498e26000c3a38098807f04b419b803f06760124587833f009e18cc31b862507322ac42a38113025100fe024803f00a20d140278b3280a318cc1a2804f06e5011e33690f6807f013c0968039152218cc3a68046806f038c6de40198dda000400c803f0f4e084c01b867321aa0f9431580510e36176c02b837901be03ac65d808b0409015e8568673024e087401240518b0e00dc000801321aa1e9c00c870d1d8201643e940378f4e00fc00085870dda015c3f280371bc21e1c2ad8050806f00fc02b87e500ba3fc402e806d00ae0ad401f87e504261e9c009800109f21bb438d80710e16178453a80371712299c60382f080e3006431c405d8026015c00085a500b31c7c34140578032144428e8d311bae290c028c01300021bb43ae8d86809b04ec0ad403f8032004c27c86ed007e1c7c36f83a70166002a01fc58f006100de0dc85e9015100c600085a500321f4c87540198c6e006400084dd1b0e290a010c0230cd217a4010402780d602d2010c23b0169006615d80130e3e1c6c38e8723071e3b0434140138026077400c86ed004e0d5c000810b0e650066010858f003200fa013c04f0026086c10c87a0804300c402b8001210e12ac0108037080a0134390871d022a16ec8898207160609b4013404d89f21bb414a8fa6806f421c25586ed086e102c3918d4a8043421c25580130062015c010870f09f21bb415d840307fe01c408a8ca11f324182009c03100ae008438784f90dda00dc00980510806013406081728027004c01b80f500ae1c3c00084f90dda147c07c872d0e4607ac123818915ce442a028c013006e00c44788165077a442a009c0370242015c38782bb0cea1d941f78013028a083c198404d8036019c04b809d0dcd00de01b804d08463d22026c4f9009a147c8418058809b00dc018805700421c8c3de84030006439201bc04d006200dc33a84f900ae1c8437688f716060d5c3378c08809b00c401b83570cde18e201bc03100ae0084387800109f21bb40f58037009a005400b803d050a35b404e80950bd60a542038335059a2c62026c051009a017402b87bd004200c489385ea80bb00dc02b804d0f7a01442f285a080a3015c026870f0dda0622026c0370002032400984f900a1004e00081eb0062015c27c8b9b077a16542558c9307f2004c38e81151942099c13e82a7004e16ea009c4f90dda1ef42f19117002500de00081eb0062015c010870f009e13e43768123006e0114064804d073a0fe40128ae713c2016600180d2809b1c747f8804c80a31c8c28f404d8f4241f400540378f4e0d5c6eb403180ae000433980590f7a177401b81df03d601340918893007a087c018404d80ae01643de862f135d00de317805900021f4c02883f300ae01643de862b04260d5c010804f0b1a160402684e1079a01fc7b08f5d069a00dc4d284191c710146000867303be07ac02b80590f7a177427c80511576224a02cc72307d61b6c49580590e3a008427c851f07ca3b0430d8723009e10dc08287a1018e0172082c00b063e4082069c0130209015e17582e905be1b7c00085a501a6041c3d3858702be015c0e290ea820f0ba406986df00021694083872d0ce60f240d2811d03cd042e3378a42820f034c36f80010b4a0b9c0108317143a069c5d49167030d034e069801d0dbe00042d286ed0f4e161c39987d30cde345c31b879681a73bec5a9402180420ba4175810701a6) (ReplayFast.packedGroup 6 0x1c9c008802d80961aea008c00900fe003437686e908321bbc05386ed0dd21bac2bc86ef119e15646be854d005a00440a18dd4801b003401185c9001201fc0268d030dd61ba4376857907b2098a016c0070e561c9c01e8934801b002403f8961000e1c9c35d8d09082a0c5468140099a1a1bac3768009008a37ea004c0071b922584006802300fe105c7078961005e1ab470c8e0709320eec1e787290e4e122c05c803f0a623534147802d00ae377c10c820d1b06366c0d687b3001205dc6b3403f92c2008c31088a4805f00bc011c03f00ce2584011862120b1008e4b0803f00ce008c24f80530d921bb437786cf0a6a04fc6e340538c42102a026c6eb0dda0112011c961007e013402a805b000e36e437586ed1bbe01b403f84191baa0fd40c7845d09aa008c6bb80d500a501b606784db026e06a202dc055026e025202ac6c90d9e14d402a40578dd61ba437686ef00ad015602a8e1500aa013401f903700da37f202ac04d007e015402d90371a8a01b620c842700fd016e6a68055809a00fc003819500aa148c6ef8dc906f60c9c6cd4055809a00fc4b086e90dda016c02a806c80b7016c036c6e90dde08cc6ef405b8dd61bb426d84d507ea01fc37486ef083208cc6ea404d807e258436486e90dde1b3c688805b19ce343429a8523009a050c1198cfc80cf18d44b0405b807e04dc686800719f2258439586e90dda1c9c37780db1e2e053c671828519da09644c780a309b601fa026c6e90dda14dc26d823e807f00fc686803f1c1e258400e800712c21c9c35d803f082e0c546fd403f92c21ca436486e90dda1b3c2e6803f022214d402a403f800e013401f8d7f017a33e2026c961009a342202ac6350a7d013600387270d7618d403f804b862a2d2201fc7290b9a1ba437686ef007e344467384930b86036c09b8ef90ab2042478b8d03082605a40528ce2807f258420d801d8c6a01fa00dce8f212d005e067897480231bac37684210f19001e1058011002e001c37586e90d5e18e2008c011043e08843108cfd19e2013c008800700fe1bac37486ed0dde00d402682d307b2340c0e187451392013c008804b062204ac67340178442001c02586cd0e4e005c00d87b50cb1006e008801d043e33f200bc01b000e012c394872704b6005a00dc0110036001c02587290e4e17fc10a821f0416088467e81f11a2a33b467887b5035a07bc68287b7128e08bc67a801d002e074c4fc8265090603644ca40178022001c37586e90dda0fd423e8d028023001c394804b0e4e00fc0e989f90f6a120c24f801102ce005a01fc04b000e1ed439486eb0d9a1ba437687270dde0fd410a821f041607e43c7865900b637d46ea804f007e01542ff817d00f1016e37586ed000e0fd403f878f1692105c70740559bf235ec6c98e0101762662011cdd508f6349200dc21504a2006c00bc04b000e265400b80d10e521ba437687270dde087c10586b90f1e279c0e98083004604b401f823f1bbd008e06886e905aa02340cd90968037094400d80230186001c02587290e4e1ed44fc8483010e005c2068409015a188416a4023800e012c39486eb0dda1c9c697802300aa34a2011c00700fe105c1108ce28037094400d829d000e012c36687270f6a07e432c8ed100461034204862117b5006e394800700961c9c03786eb0dda006c02ac1d307e9006e037800700961ca4393806d03a6001c02586eb0d9a1ba4376872708fa1ed432f801b003b013c007401b8036095c10f8da48037087c6bb4011800e1bac37686ef003601ac008801d00ce0fec02a81e900b6022c0368d288117001c37686eb0e4e1ca4076807f0dd211f439e893d07aa24ca036cd7b04ae36a202dc0550dda001c375872700d61b34036865f00fe012c46288c9118207cc45f40558e4e1cac02d40078e561c9c003805500b708540f540558dde001c008801b0dd607a431a808a80571cf405b4007813a026409684130096087c31a805b0c4e082c10a8cfd000e35dc0d6802b00aa1dac83680a91ba207b404b40a9819a1b34150873912da0ea4187830b075a361434d82991bc5027631a86ef0dd200d439f80c48133025402586e90dda088410f863519fa377c04c82e30e8a425a04cc131012f0a446a040958dde00fc3748241212d012e025862112c1012e0258960811b1b3436486d10e4e0a84046404b84421ba40258039043e33f435c86351bb601fc20d8dde811b36b4196800e80970acc31a807f042a1bac376804b19da35cc20b8d7b008b01143c6404b8dd2023404a82cf0416087c31a86eb0dde074402587ff12da424c6558ded1bbe0c346cd4095811a18d435786cd0e4e003c3b08658811b082c3688fa681171cac39381eb073501fe55181af0c66184a038c0f7069d01963a380d680c738343114061911a175411c405f8e7a2e42009c73d0e921d1c606804f00261d240fd80e50e2d004e4c587490e7a0184009805f17c5004e3158c15009e004c3d38a5f079e35f40018ac080c3262c027873d0e921c5c379830880bf15442eb403180621d6202ec2d91b3d01666f286331fb5015e02683d905a500c6018874900621cf449240318062017431980948063015c018874d119618cc02e405780ba015c02c874d00c201c402f806311861e0c72a406180c218cc47640618c66355c453405980ae000c02e805f00c6)))) (q (q (ReplayFast.packedGroup 6 0x27202acdd70b5201fc1e783d901cd0106000805513ba17d46eb871b0cc6221400c87a7002a000442b8861200a1f443f3805709aa37842ca80411f9610c42b286c505f60a6a02bcdd70032026438d8663110a084c2c387a70b5217b404983b9160640cc0b283b1063a0df402282271b9e38ec70f4055802a00040018dcf1c2e3b7400bc5f310661b0c71940019bae16a403f85ed002e1c6c521866300960264000801900b601544ee8015011e3b74310882f1082027200bca431a3a071c6eb85a900fe012c04c866f0002016c00a82cf04fa0a14113806f002e024c02a804723022ec2025c1cb053500ee21884351672005200bc5d3086a2e741eb83fc800b0b3c01d83a7000a00ec00b83552249001601d8075070e2a543c58057002e051c0b4803b0cde001400a838720fe41140d98fab19de06ec22b817710d2012a02bc03b00ea033c0d490db00ad00ee01d8dd6802f375c00b803b00eb19bc101403b8e3e01d200bc03b099e135400b821b04f60abc05f403b8cde029402b80a709b6133c01d85cb0706000481b8b130162147c15240a78cde029410180758cde0dfc01f803b00e9029638f80e10f4102163ef8816800b001404240a3800a040a034c00500d102760028270813700144f84099800a38fa04bc00503c5024e0028e08811f001409a408d800a29fa03ec0051ee501ae002897e80cf00145cb4065800a2e02030c0051815017e0028bd280b300145544051800a2972024c0051519010e0028c28806f0014670402b800a31d2013c0051949008e0028b8a804300145824013800a2882007c00502b23b0c5224005931618ac002400b89f60052003c053148500165b78093000a013c0248007001d0016049802b006e002c37084fd09f6009c009888d10b2008c00281c70bea0f3c0288669004202d403580431f2501460138013111a21640158023000a071c2f886c30fbe000c17b80dc8047009c009888d10b200dc005802b0126008c028810100bd0146049805900a219bc48f4059838e01940138013111a21ac01b800b09f6005437286e10dba1b5c02c85d3173a089c07f8f9303ea0182032c00b006e024c028866f0056008c4ad40518126002c36e8317006d008e27d84fd0dc2008a013c037001613ec27e86e10056024c00781e1004719a4013805080431eec010400b801601f4049802b00ca00141c38037001e376407f86690046008411d822d02ce09f2005c03700560194002858f01260e1c009888d10b2019c046866f059e35ac8488b3700162ec4135408d806e256c87388d91a0d01f6049802b00ca00143898a370f2d008e2f68351004501960e3807d012600dc07481c7006e0784009888d10b217d41e7888303c2004c44688590be21b0c3ef800300c901f6001800f0026223442c805f8fbe023a01bc093006e003c6ec8007800e078201bc98b0e262774009888d10b200dc0e3824d00b31d2401583d2806f004c446882b0c6a01fc01b808d002900de049802b000a0e1c02c402b81260b2c1798c0500fe00dc38f837f00be262c02a802a80bf024c14180378e7a00dc049805f0b061c7433a82510e923efc017405f833a004c44687df102e0b2a01bc19d002622343ef82cb102e01f40ce805f0026223442c8d07079e00dc87a407d80fa026201bc2cb05e60674009888d0fbe024c3a380371f36025c0b140998e7a2eca02fc19d002622344158c0500fe0054079805e80fb0674009888d059601f40e3909c80fb1c4c03e8a4280e319d45fd807080fb024c33a82cf044601f40388dd880fb024c167884d1bb2135403e87570cea0b0a04bc99d04e6094a04acda30029024e4c58093197a000c04a8097009e433c6e94097812a1c4c0078dd903361c6c3318039032e374c8678cbc812b17b444680130c6a008a049c0930596072c65e409380060784009888d0fbe216402787130be21b0c17b8dce811f319406e408d81e6018a045c58b007e290a044c2f3033609a2043c7430189021615580598cde0162008c0111bad01e60e582fc80db01e4036863317dd020e00a871d009901e68508bf080db1cfc5f94007800e2762014c0070051019e0038ae480c3001c044405b800e2cea02cc0070a75015e0038d7080ab001c6ad4053800e1e1a026c00716d5012e00383b2808b001c735403f800e3ada01ec0071b3900ee0038fb4805f001c399402d8c6e22b401d83e7115a26a40bf83d080571c4c04d88d680471d245b7807f03c2003c3898023005a00ac07a8039005e000c01e873d170611cc560402f97420e041a19090805700ac03f8b6f00c61544016819d0ae20f4a016c6f10dee2cca011c07f16de005401180630aa203cc41888950e7a02dc59986f70e2d008e5b78dd900fe0784389810101ea00e40478023007a2adc76f8717111a21643ef802d06b23404361803f21d200ba01fc0070e2600e476f871711161fa46ec81e10c42024c07889c7165628cc18c403d8aba41ca017c1e101ea1c4c01c81011bb21e9c76f89c100c21c5a011c00716de07840118dd8805b2c7c5568e87149d008e4ec800e803b0f5c00e401f87b201fa00acde500b218cc7eb4011800e0212006c1cb1d5e41ba004c5e9003e005433f82450711001e003842b10ee001e033800900fe00340088961000e17240114007800e1c9c0164011801201fc0068961000e) (ReplayFast.packedGroup 6 0x16a46eb8011005e290c000866f059e07f4310840e80030004004808d009e0c2c010800b000e000c52186a50022161c002838d00d2072c007863b00a60e240cd801b015a188404e8017006e0034867886100aa20dc3f3819905ee0a0435f400f80020024034800b1a3a1d0c00080090042002c002838d00560b4402a822a8013000c6e7800f0012066c01c800b000a0e34049874300aa004c01f81988027290c00780050126004400085870cde00a46b58d1d00de39fc3108435208a326400c400980020022007c0010006002c6e78aa70006002c04380010006290c0088587001600141c680930e86015400783890092014c1158d1c801f002c521874300d60e34002809300aa0044017809705b6003c31d8621013a315c2e881991aba42540e481cd10ae218427b84f50ea6201c01888b90f8623ac1db400f94860004337838d000a024c02a801105b634742e98e23038e003c33c862100760062007c2cf0cde190c113827b016e3e1a004caa7001500060018dcf0016021c1c68001001e001470f809300e6015400482271e75000600080988017290c005866f002200bc02180050b521d0403082cf09da07f427e84088017375c005800f000a017c1c6805b0006231c2d480550089002e001838d000a017c028801300e6231c0e58a43003a002c1138e3b0f961f3c42d881f049625ec00a846a801700141c6805f00a2231c0088a43003a00bc004804f0362002c68e8e5b0c6a073a005c05d071900261c68a43003a072c0048b951a39002600e8e5b01620272002c0051bad001e008802f004e0e4403340059486001c1678011000a067c003807117f619d401781fd008e02bc34b809d00ee008a002c007000a0044016802f1ad203ec6c3400780060044016802f056a001c0558408800f0e3404c8011004a0ad4005802d005e001c0628dcf0012032c2044009809e00442c68d1d0012147c3a183cf00ba06c2004c0110b1a1cfc01a866d09aa37840cf856f092d001e6e78099071a001c0208d1c800f00440128b070016163401e8009000d00f601280f7148500de1c68011005e027403b8600804b02646e78a61071a00e404e85d10169002e14d8dd700160224012803d009600fc83787e310a2005c310874d006d012e3a1800a807b003c553800a804b0044016802f0cea163404081d28017003c008802d005e01b402180651bae0224005819b010a006c41b80ad0a4a020a005cdd70112003c03282db00860044017806d053e00b42c6838d00a2066c0e5801b05ee02b43f187dd10a21fa43a98835194614940d8806f001603fc0778017007a0eac0128d1d014202cc1b64017802e0e32022c06500a2072c0cc403f80920e340e580568043000c01088c70722016200bc89b0139004652180170022000c6e789dd0e8600fc31580c510660e343f38817154e000403c8098802f004400180630086231c00b8065008a025c27786fb0c560e3401f8829200a1d4c7f085d10ba6027468e869120b6187c72d84310136089c6f888b9014e1cdc7be403f808a02e404b401780c60004025806d09de014400188c7002218ac1c681cb1c2e005c28a401193ba18ac1c68635003d000652180011bae01d401f400180020524019838d00f63474521808b0022011403e89dd01260bb48038f948117290c1bf871f011d0006521800506fe0ddc113837505ae351c019838d00f634742e9871f1bae00040088d87014601f40498435184d01ee521800501162abc34990b5042e0b2403d85ac811f361c6eb407b847a1d7c177837f06ee24fc03d903f014a3b8202bc0030041012e52180458002015a017c045005e18ac52180458c5a18dc022804b21d101165ba863700061c1c0228f490c4a03f2025c4f9008a1c1c5ba8aa5056a18dc3128c92808b01143168033008b0d5c017c0010719005604e843120b63472007cdd7005e162c1c08045001e001c00a402f80060114007838d0042022452180bb039600ac1c0858b00a6347400e8b94802b162c045802f0122023c04a867700961b94170801501523bc40cd8dc6809702442c583811c560dd47f582a7088225dc04f85cc805f024c017838d0002025a017cd1d086a0e34045858b01760e0438f8df11086216c0178677009600744bd4095801602540548883013e3b3a007c08b0cce003a05dc08b0131023e38f8381011e00ba045c08b1bad02e62778514816f188409940b5839632a403c40b3829202a2058c07918d2092a03fc55300fd02b62a3807e802b15dc00a40a98af60052053c44d0029029622880148143112400a409f8b620052048c15d0029023e2c2801480eb15fc00a406f8e3a005202dc19b0071015e315838c8047347433a809d0c560d3c1c686790d5e44141298864801b008c74a800d14d901561eb807e8083072c733807880330274315838d00fe21e42588dfe8003290c6eb85a90bda010468e8057002a00640008ab713b9000602a800112f6217c4188edc8033010468e8057002a0154000897b10ae40146eb85a90bda19b42c484d50b9a02842ca801913ba0c142188091077a336a00cc0192059015e0208dd712ba375c04f84310b5e15fc02a80011a3a25ec42f881f08ce024a020c0551bae16a4020869f0126027c218866300b614042d7844f0ede15fc03f88e30b9a152c0bc87ad0962060c43c82431cb6)) (q (ReplayFast.packedGroup 3 0x645a08a39009a042200ec0070042006c00282f904f2002c16c801d00c6004c608401d85b21d0c667801d0027007c00940218e7e006c17c802104f219ea010c00700c6007c74c8d5c8037001417c801d00fe006a00ec00700c5006e0068a0480330064058401380322e4a006c0130019006619b800c802f1cfc60e400d9bde000c00482f9000e003400b8dc70819005e17c80070012066c00b400785f200240034017801a000c152840c800318a400040159a1e0002009c35f0001004630c8000801f1d0c66b400d961e0002003c007005e2b3c5b8400b800a24b2004c6250001001e00085871e31001631980018066) (q (ReplayFast.packedGroup 2 0x40088007001e3062003c005002200643a68016800b0024002801900161d0c003400b802a00143a1800d001600646648b63002627fa003c0071915001600480050032005a002c019000a002460c401380fe0b640094019800e09e400a800d00160be4002811b00361ebc010801d16ba2d1c2e8801f096e) (ReplayFast.packedGroup 0 0xbe40018019000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34471 : (runProg 6 (evenMask 217) (s34471,get4 s34471 0) p34471).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1.H4 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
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
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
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
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h64 h74 h79 h80 h84 h96 h99 h108 h116 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u52 := (R u116 Z2666 116)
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
  have good : Claims4 f s34471 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3610,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z997 84),Z4899,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u99 Z1796 99),(R (R Z5631 u96 96) u127 127),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R (R Z2634 u35 35) u52 52),Z6626,(R (R Z2634 u35 35) u52 52),(R (R Z2634 u35 35) u52 52)⟩⟩,⟨⟨Z293,Z3833,Z293,Z293⟩,⟨Z1126,(R Z5297 u127 127),Z1126,Z1126⟩,⟨Z1969,Z5772,Z1969,Z1969⟩,⟨Z2836,Z7022,Z2836,Z2836⟩⟩,⟨⟨(R u74 Z485 74),Z4411,(R u74 Z485 74),(R u74 Z485 74)⟩,⟨(R u74 Z1322 74),Z5415,(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨(R u121 Z2121 121),Z5996,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3033 57),Z7572,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u80 (R u74 Z690 74) 80),(R Z4731 u127 127),(R u80 (R u74 Z690 74) 80),(R u80 (R u74 Z690 74) 80)⟩,⟨(R u126 Z1536 126),(R Z5519 u96 96),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2380 126),Z6384,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3380,Z7836,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3689,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z4989 u96 96),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u99 Z1845 99),(R Z5648 u96 96),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6755,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u7 Z317 7),Z4004,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1163 71),Z5325,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2012 71),Z5814,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2876 u127 127),Z7248,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z529,(R Z4463 u96 96),Z529,Z529⟩,⟨Z1374,(R Z5433 u96 96),Z1374,Z1374⟩,⟨Z2189,Z6056,Z2189,Z2189⟩,⟨(R u126 Z3197 126),(R Z7627 u108 108),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R u80 (R Z805 u79 79) 80) u96 96),Z4787,(R (R u80 (R Z805 u79 79) 80) u96 96),(R (R u80 (R Z805 u79 79) 80) u96 96)⟩,⟨Z1579,(R Z5565 u127 127),Z1579,Z1579⟩,⟨Z2415,Z6448,Z2415,Z2415⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3733,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1062,Z5223,Z1062,Z1062⟩,⟨Z1897,Z5678,Z1897,Z1897⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6852 u108 108),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4220,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R Z1205 u20 20),(R (R Z5351 u96 96) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2052,(R Z5849 u127 127),Z2052,Z2052⟩,⟨(R u57 Z2945 57),Z7337,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u80 (R u74 Z583 74) 80),Z4616,(R u80 (R u74 Z583 74) 80),(R u80 (R u74 Z583 74) 80)⟩,⟨Z1401,Z5461,Z1401,Z1401⟩,⟨Z2248,Z6194,Z2248,Z2248⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7691,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4829 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1694 65),(R Z5595 u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2454,Z6510,Z2454,Z2454⟩,Z3519⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3783,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1103,Z5248,Z1103,Z1103⟩,⟨Z1928,(R Z5706 u127 127),Z1928,Z1928⟩,⟨Z2771,(R Z6967 u108 108),Z2771,Z2771⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4303,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u121 Z1268 121),Z5387,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2077,(R Z5872 u127 127),Z2077,Z2077⟩,⟨(R u121 Z2961 121),Z7516,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z646 u79 79),Z4679,(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R Z1443 u96 96),(R Z5498 u127 127),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2295,Z6270,Z2295,Z2295⟩,⟨Z3325,Z7754,Z3325,Z3325⟩⟩,⟨⟨(R u84 Z904 84),Z4865,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1743,(R Z5615 u96 96),Z1743,Z1743⟩,⟨(R u121 Z2544 121),Z6560,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3620,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1002 84),(R Z4936 u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u99 (R Z1813 u67 67) 99),(R Z5635 u96 96),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R u116 Z2646 116),(R Z6660 u108 108),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z297,Z3854,Z297,Z297⟩,⟨(R u7 Z1132 7),Z5310,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1974,Z5780,Z1974,Z1974⟩,⟨Z2848,(R Z7031 u108 108),Z2848,Z2848⟩⟩,⟨⟨(R u74 Z489 74),(R Z4427 u96 96),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1336,Z5419,Z1336,Z1336⟩,⟨(R u121 Z2128 121),Z6010,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3048 121),Z7589,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u74 Z695 74),Z4749,(R u74 Z695 74),(R u74 Z695 74)⟩,⟨(R Z1547 u96 96),Z5534,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R u126 Z2388 126),Z6404,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3386,(R Z7850 u108 108),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3707,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1025,(R Z5055 u127 127),Z1025,Z1025⟩,⟨(R u99 Z1851 99),(R (R Z5652 u96 96) u127 127),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u116 Z2703 116),(R Z6775 u108 108),(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u71 Z325 71),Z4040,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1171 71),Z5338,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2019 71),Z5828,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2888,(R Z7261 u108 108),Z2888,Z2888⟩⟩,⟨⟨(R Z543 u67 67),Z4531,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1386,(R Z5437 u96 96),Z1386,Z1386⟩,⟨(R Z2214 u35 35),Z6070,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨(R u126 Z3205 126),Z7652,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R u80 (R Z809 u79 79) 80) u96 96),(R Z4798 u127 127),(R (R u80 (R Z809 u79 79) 80) u96 96),(R (R u80 (R Z809 u79 79) 80) u96 96)⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),(R Z5576 u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,⟨Z2425,Z6462,Z2425,Z2425⟩,Z3454⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3741,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1072,Z5233,Z1072,Z1072⟩,⟨Z1902,Z5685,Z1902,Z1902⟩,⟨(R Z2745 u61 61),(R Z6870 u108 108),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z366 71),Z4240,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1212,Z5356,Z1212,Z1212⟩,⟨Z2058,(R Z5856 u127 127),Z2058,Z2058⟩,⟨(R u121 Z2949 121),(R Z7358 u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z599,Z4635,Z599,Z599⟩,⟨Z1410,Z5471,Z1410,Z1410⟩,⟨Z2252,Z6212,Z2252,Z2252⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7718,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z873,(R Z4834 u96 96),Z873,Z873⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5599 u96 96),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u80 Z2489 80),(R Z6518 u108 108),(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3527⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3801,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1107,(R Z5257 u127 127),Z1107,Z1107⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5731 u127 127),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 Z2807 126),Z6986,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u74 Z469 74),Z4316,(R u74 Z469 74),(R u74 Z469 74)⟩,⟨(R u121 Z1276 121),Z5395,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2081,Z5964,Z2081,Z2081⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7531,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z652,Z4693,Z652,Z652⟩,⟨(R (R Z1470 u30 30) u61 61),Z5506,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6280 u108 108),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3339,(R Z7763 u108 108),Z3339,Z3339⟩⟩,⟨⟨Z915,Z4869,Z915,Z915⟩,⟨Z1750,(R Z5619 u96 96),Z1750,Z1750⟩,⟨(R u121 Z2551 121),Z6580,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3661,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1007 84),(R Z4951 u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u99 (R Z1817 u67 67) 99),(R Z5640 u96 96),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R u99 Z2655 99),Z6680,(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨(R u7 Z305 7),Z3861,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1141 7),(R Z5314 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1981 7),(R Z5785 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2852,(R Z7211 u108 108),Z2852,Z2852⟩⟩,⟨⟨Z493,(R Z4443 u96 96),Z493,Z493⟩,⟨Z1349,Z5425,Z1349,Z1349⟩,⟨(R (R (R Z2159 u10 10) u46 46) u58 58),Z6018,(R (R (R Z2159 u10 10) u46 46) u58 58),(R (R (R Z2159 u10 10) u46 46) u58 58)⟩,⟨(R Z3069 u127 127),Z7594,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u7 Z720 7),Z4776,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1557,(R Z5550 u127 127),Z1557,Z1557⟩,⟨(R u126 Z2394 126),Z6416,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3424⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3713,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1047,(R Z5207 u127 127),Z1047,Z1047⟩,⟨Z1871,Z5663,Z1871,Z1871⟩,⟨(R u116 Z2709 116),Z6823,(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨Z334,Z4108,Z334,Z334⟩,⟨Z1177,(R Z5343 u96 96),Z1177,Z1177⟩,⟨Z2030,(R Z5834 u127 127),Z2030,Z2030⟩,⟨Z2914,(R Z7279 u108 108),Z2914,Z2914⟩⟩,⟨⟨Z555,(R Z4551 u127 127),Z555,Z555⟩,⟨Z1391,(R Z5441 u96 96),Z1391,Z1391⟩,⟨(R u99 Z2233 99),Z6084,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u126 Z3209 126),Z7661,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u1 Z823 1),Z4810,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u64 Z1613 64),Z5582,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨Z2429,Z6476,Z2429,Z2429⟩,Z3489⟩⟩,⟨⟨⟨Z163,Z3756,Z163,Z163⟩,⟨Z1076,(R Z5238 u96 96),Z1076,Z1076⟩,⟨Z1914,Z5696,Z1914,Z1914⟩,⟨Z2755,Z6911,Z2755,Z2755⟩⟩,⟨⟨(R u71 Z370 71),(R Z4252 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1224,Z5366,Z1224,Z1224⟩,⟨Z2067,(R Z5862 u127 127),Z2067,Z2067⟩,⟨(R u121 Z2953 121),Z7383,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z620,Z4644,Z620,Z620⟩,⟨Z1423,(R Z5480 u127 127),Z1423,Z1423⟩,⟨Z2256,Z6232,Z2256,Z2256⟩,⟨Z3317,(R Z7727 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R Z887 u20 20),Z4839,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1713,(R Z5605 u96 96),Z1713,Z1713⟩,⟨(R u57 Z2509 57),Z6534,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3534⟩⟩,⟨⟨⟨Z259,Z3808,Z259,Z259⟩,⟨Z1115,Z5270,Z1115,Z1115⟩,⟨Z1953,Z5748,Z1953,Z1953⟩,⟨(R u126 Z2815 126),Z6996,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u74 Z476 74),(R Z4369 u96 96),(R u74 Z476 74),(R u74 Z476 74)⟩,⟨Z1282,Z5400,Z1282,Z1282⟩,⟨(R u57 Z2089 57),Z5978,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3019 57),Z7543,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),Z4711,(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨Z1494,(R Z5511 u96 96),Z1494,Z1494⟩,⟨Z2334,Z6356,Z2334,Z2334⟩,⟨Z3355,Z7775,Z3355,Z3355⟩⟩,⟨⟨(R Z942 u20 20),Z4876,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1757,(R Z5623 u96 96),Z1757,Z1757⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6592,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3670,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z4979 u96 96),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1833,(R Z5644 u96 96),Z1833,Z1833⟩,⟨(R u116 Z2694 116),(R Z6698 u108 108),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u7 Z311 7),Z3866,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u7 Z1148 7),Z5319,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1993 7),Z5793,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2864,Z7232,Z2864,Z2864⟩⟩,⟨⟨Z518,(R Z4456 u96 96),Z518,Z518⟩,⟨Z1364,Z5429,Z1364,Z1364⟩,⟨(R u74 Z2169 74),Z6036,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R (R Z3120 u108 108) u128 128),Z7618,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R u80 Z795 80),(R Z4783 u127 127),(R u80 Z795 80),(R u80 Z795 80)⟩,⟨Z1566,(R Z5558 u127 127),Z1566,Z1566⟩,⟨Z2404,Z6432,Z2404,Z2404⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3722,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1054,Z5219,Z1054,Z1054⟩,⟨Z1888,Z5670,Z1888,Z1888⟩,⟨(R u116 Z2713 116),Z6843,(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u7 Z340 7),Z4197,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1198,(R Z5347 u96 96),Z1198,Z1198⟩,⟨Z2041,Z5841,Z2041,Z2041⟩,⟨(R u116 Z2923 116),Z7314,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u74 Z574 74),Z4579,(R u74 Z574 74),(R u74 Z574 74)⟩,⟨Z1395,Z5452,Z1395,Z1395⟩,⟨Z2244,Z6180,Z2244,Z2244⟩,⟨(R u64 Z3221 64),(R Z7674 u108 108),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u65 Z847 65),Z4824,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1659,(R Z5588 u96 96),Z1659,Z1659⟩,⟨(R (R Z2450 u79 79) u127 127),Z6494,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3501⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3776,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1088,(R Z5243 u96 96),Z1088,Z1088⟩,⟨Z1922,Z5702,Z1922,Z1922⟩,⟨Z2766,Z6953,Z2766,Z2766⟩⟩,⟨⟨(R u1 Z405 1),Z4275,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u57 Z1239 57),Z5375,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2072,(R Z5868 u127 127),Z2072,Z2072⟩,⟨(R u121 Z2957 121),Z7504,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z631,Z4651,Z631,Z631⟩,⟨Z1430,(R Z5487 u127 127),Z1430,Z1430⟩,⟨Z2260,Z6252,Z2260,Z2260⟩,⟨Z3321,Z7740,Z3321,Z3321⟩⟩,⟨⟨Z897,(R Z4848 u127 127),Z897,Z897⟩,⟨Z1726,(R Z5609 u96 96),Z1726,Z1726⟩,⟨(R u121 Z2535 121),Z6548,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3550⟩⟩,⟨⟨⟨Z270,Z3823,Z270,Z270⟩,⟨Z1121,Z5288,Z1121,Z1121⟩,⟨Z1962,Z5758,Z1962,Z1962⟩,⟨Z2825,Z7008,Z2825,Z2825⟩⟩,⟨⟨(R u74 Z481 74),Z4405,(R u74 Z481 74),(R u74 Z481 74)⟩,⟨(R (R (R Z1311 u10 10) u30 30) u58 58),Z5410,(R (R (R Z1311 u10 10) u30 30) u58 58),(R (R (R Z1311 u10 10) u30 30) u58 58)⟩,⟨(R u121 Z2112 121),Z5986,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3029 57),Z7556,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u80 Z681 80),Z4724,(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z1498,(R Z5515 u96 96),Z1498,Z1498⟩,⟨Z2345,Z6368,Z2345,Z2345⟩,⟨Z3373,(R Z7793 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u84 Z952 84),(R Z4888 u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1761,(R Z5627 u96 96),Z1761,Z1761⟩,⟨(R u116 Z2599 116),Z6610,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3612,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z998 84),Z4901,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u99 Z1799 99),(R Z5632 u96 96),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R (R Z2637 u35 35) u52 52),Z6628,(R (R Z2637 u35 35) u52 52),(R (R Z2637 u35 35) u52 52)⟩⟩,⟨⟨Z294,Z3835,Z294,Z294⟩,⟨Z1127,Z5301,Z1127,Z1127⟩,⟨Z1971,(R Z5773 u127 127),Z1971,Z1971⟩,⟨Z2837,(R Z7023 u108 108),Z2837,Z2837⟩⟩,⟨⟨(R u74 Z486 74),Z4416,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u74 Z1326 74),(R Z5416 u127 127),(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨(R u121 Z2123 121),Z5998,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3034 57),Z7578,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u80 (R u74 Z691 74) 80),(R Z4732 u127 127),(R u80 (R u74 Z691 74) 80),(R u80 (R u74 Z691 74) 80)⟩,⟨(R u126 Z1544 126),(R (R Z5520 u96 96) u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2382 126),(R Z6386 u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3382,(R Z7837 u108 108),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3690,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z4990 u96 96) u127 127),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u116 (R u99 Z1847 99) 116),(R (R Z5649 u96 96) u127 127),(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,⟨(R u116 Z2700 116),Z6758,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u71 Z318 71),Z4020,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1165 71),(R Z5326 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2013 71),(R Z5815 u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2877 u127 127),Z7251,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z535,(R Z4464 u96 96),Z535,Z535⟩,⟨Z1377,(R Z5434 u96 96),Z1377,Z1377⟩,⟨Z2196,Z6060,Z2196,Z2196⟩,⟨(R u126 Z3198 126),Z7637,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u80 (R Z806 u79 79) 80),Z4788,(R u80 (R Z806 u79 79) 80),(R u80 (R Z806 u79 79) 80)⟩,⟨Z1590,Z5570,Z1590,Z1590⟩,⟨Z2417,Z6452,Z2417,Z2417⟩,Z3447⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3737,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1064,Z5224,Z1064,Z1064⟩,⟨Z1898,(R Z5679 u127 127),Z1898,Z1898⟩,⟨(R (R Z2741 u54 54) u61 61),Z6855,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z363 71),Z4227,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1206,Z5353,Z1206,Z1206⟩,⟨Z2053,Z5850,Z2053,Z2053⟩,⟨(R u57 Z2946 57),Z7347,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u80 (R u74 Z584 74) 80),(R Z4619 u127 127),(R u80 (R u74 Z584 74) 80),(R u80 (R u74 Z584 74) 80)⟩,⟨Z1404,Z5462,Z1404,Z1404⟩,⟨Z2249,Z6200,Z2249,Z2249⟩,⟨(R u64 (R u62 Z3268 62) 64),Z7697,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u65 Z856 65),(R Z4830 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1695 65),(R Z5596 u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2459,Z6512,Z2459,Z2459⟩,Z3521⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3784,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1104,Z5251,Z1104,Z1104⟩,⟨Z1931,(R Z5707 u127 127),Z1931,Z1931⟩,⟨(R u126 Z2800 126),Z6976,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4308,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1270 121),Z5388,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2078,Z5954,Z2078,Z2078⟩,⟨(R u121 Z2962 121),(R Z7518 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z647 u79 79),Z4683,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1447,(R Z5502 u127 127),Z1447,Z1447⟩,⟨Z2310,Z6272,Z2310,Z2310⟩,⟨Z3326,(R Z7755 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u84 Z905 84),Z4866,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1744,(R (R Z5616 u96 96) u127 127),Z1744,Z1744⟩,⟨(R u121 Z2547 121),Z6566,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3633,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z4937,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z5636 u96 96),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u116 (R u99 Z2647 99) 116),Z6664,(R u116 (R u99 Z2647 99) 116),(R u116 (R u99 Z2647 99) 116)⟩⟩,⟨⟨Z298,Z3858,Z298,Z298⟩,⟨(R u7 Z1135 7),(R Z5311 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1975,(R Z5782 u127 127),Z1975,Z1975⟩,⟨Z2849,(R Z7033 u108 108),Z2849,Z2849⟩⟩,⟨⟨(R u74 Z490 74),(R Z4431 u96 96),(R u74 Z490 74),(R u74 Z490 74)⟩,⟨Z1341,Z5421,Z1341,Z1341⟩,⟨Z2131,Z6012,Z2131,Z2131⟩,⟨(R u121 Z3058 121),Z7591,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u74 Z696 74),(R Z4771 u96 96),(R u74 Z696 74),(R u74 Z696 74)⟩,⟨Z1553,Z5540,Z1553,Z1553⟩,⟨(R u126 Z2390 126),Z6408,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3708,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1032,(R Z5056 u127 127),Z1032,Z1032⟩,⟨(R u116 (R u99 Z1854 99) 116),Z5660,(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6800,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u71 Z326 71),Z4044,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1172 71),(R Z5340 u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z5829,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u116 Z2905 116),Z7264,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z4539,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1388,(R Z5438 u96 96),Z1388,Z1388⟩,⟨(R u99 Z2226 99),Z6078,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R u126 Z3206 126),Z7654,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z811,Z4799,Z811,Z811⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),Z5579,(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,⟨Z2426,Z6464,Z2426,Z2426⟩,Z3456⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3753,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1073,(R Z5234 u127 127),Z1073,Z1073⟩,⟨Z1903,(R Z5686 u127 127),Z1903,Z1903⟩,⟨Z2746,Z6871,Z2746,Z2746⟩⟩,⟨⟨(R u71 Z367 71),Z4243,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u84 Z1215 84),Z5360,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2059,Z5858,Z2059,Z2059⟩,⟨(R u121 Z2950 121),Z7364,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z606,Z4636,Z606,Z606⟩,⟨Z1413,(R Z5472 u127 127),Z1413,Z1413⟩,⟨Z2253,Z6216,Z2253,Z2253⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z7719 u108 108),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z882,(R Z4835 u96 96),Z882,Z882⟩,⟨(R u65 Z1703 65),(R Z5600 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u80 Z2495 80),(R Z6520 u108 108),(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3530⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3803,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1108,Z5260,Z1108,Z1108⟩,⟨(R (R Z1949 u46 46) u54 54),Z5736,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z2809 126),(R Z6988 u108 108),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u74 Z470 74),(R Z4320 u96 96),(R u74 Z470 74),(R u74 Z470 74)⟩,⟨(R u121 Z1277 121),(R Z5396 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2082,Z5968,Z2082,Z2082⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7533,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R (R Z673 u10 10) u16 16) u30 30),Z4704,(R (R (R Z673 u10 10) u16 16) u30 30),(R (R (R Z673 u10 10) u16 16) u30 30)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5507 u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6284,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3351,Z7770,Z3351,Z3351⟩⟩,⟨⟨Z932,Z4873,Z932,Z932⟩,⟨Z1752,(R Z5620 u96 96),Z1752,Z1752⟩,⟨Z2556,Z6584,Z2556,Z2556⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3663,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1008 84),(R Z4953 u96 96),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1818,(R Z5641 u96 96),Z1818,Z1818⟩,⟨(R u99 Z2656 99),Z6688,(R u99 Z2656 99),(R u99 Z2656 99)⟩⟩,⟨⟨(R u7 Z308 7),Z3862,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1143 7),Z5316,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1986 7),Z5786,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2854,Z7217,Z2854,Z2854⟩⟩,⟨⟨Z503,(R Z4447 u96 96),Z503,Z503⟩,⟨Z1355,Z5426,Z1355,Z1355⟩,⟨(R (R Z2160 u10 10) u58 58),Z6020,(R (R Z2160 u10 10) u58 58),(R (R Z2160 u10 10) u58 58)⟩,⟨Z3071,Z7596,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z722 7),Z4777,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1560,Z5551,Z1560,Z1560⟩,⟨Z2396,Z6418,Z2396,Z2396⟩,Z3425⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3715,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1049,Z5208,Z1049,Z1049⟩,⟨Z1876,Z5665,Z1876,Z1876⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6833,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u7 Z335 7),Z4111,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1182,(R Z5344 u96 96),Z1182,Z1182⟩,⟨Z2031,Z5835,Z2031,Z2031⟩,⟨(R u116 Z2916 116),(R Z7283 u108 108),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z556,(R Z4552 u127 127),Z556,Z556⟩,⟨Z1392,(R (R Z5442 u96 96) u127 127),Z1392,Z1392⟩,⟨(R u99 Z2235 99),Z6092,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z7663 u108 108),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u65 Z840 65),Z4811,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u64 Z1615 64),(R Z5583 u127 127),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2432,(R Z6480 u108 108),Z2432,Z2432⟩,Z3491⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3757,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1077,(R Z5239 u96 96),Z1077,Z1077⟩,⟨Z1919,Z5698,Z1919,Z1919⟩,⟨Z2757,Z6920,Z2757,Z2757⟩⟩,⟨⟨Z387,Z4259,Z387,Z387⟩,⟨(R u84 Z1227 84),Z5371,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2068,Z5864,Z2068,Z2068⟩,⟨(R u121 Z2954 121),(R Z7384 u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z621,(R Z4645 u127 127),Z621,Z621⟩,⟨Z1424,Z5484,Z1424,Z1424⟩,⟨Z2257,Z6240,Z2257,Z2257⟩,⟨Z3318,Z7733,Z3318,Z3318⟩⟩,⟨⟨(R u84 Z891 84),Z4842,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1715,(R Z5606 u96 96),Z1715,Z1715⟩,⟨(R u57 Z2512 57),Z6536,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3545⟩⟩,⟨⟨⟨Z267,Z3809,Z267,Z267⟩,⟨Z1116,Z5271,Z1116,Z1116⟩,⟨Z1954,Z5750,Z1954,Z1954⟩,⟨(R u126 Z2816 126),(R Z6997 u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u74 Z478 74),(R Z4371 u96 96),(R u74 Z478 74),(R u74 Z478 74)⟩,⟨Z1288,Z5401,Z1288,Z1288⟩,⟨(R u57 Z2095 57),Z5980,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3020 57),Z7545,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R (R (R Z678 u10 10) u16 16) u30 30) u46 46),Z4716,(R (R (R (R Z678 u10 10) u16 16) u30 30) u46 46),(R (R (R (R Z678 u10 10) u16 16) u30 30) u46 46)⟩,⟨Z1495,(R Z5512 u96 96),Z1495,Z1495⟩,⟨Z2336,Z6358,Z2336,Z2336⟩,⟨Z3357,Z7782,Z3357,Z3357⟩⟩,⟨⟨Z943,Z4881,Z943,Z943⟩,⟨Z1758,(R (R Z5624 u96 96) u127 127),Z1758,Z1758⟩,⟨(R (R Z2585 u54 54) u58 58),Z6600,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3671,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z4981 u96 96),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1836,(R Z5645 u96 96),Z1836,Z1836⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z6700 u108 108),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u7 Z314 7),Z3868,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1149 7),Z5320,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1997 7),Z5794,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2872 u127 127),(R Z7234 u108 108),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z519,(R Z4457 u96 96),Z519,Z519⟩,⟨Z1370,(R Z5430 u127 127),Z1370,Z1370⟩,⟨(R u74 Z2171 74),Z6040,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7619 u108 108),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u80 Z797 80),Z4784,(R u80 Z797 80),(R u80 Z797 80)⟩,⟨Z1569,Z5561,Z1569,Z1569⟩,⟨Z2407,(R Z6434 u108 108),Z2407,Z2407⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3725,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1056,Z5220,Z1056,Z1056⟩,⟨Z1893,(R Z5671 u127 127),Z1893,Z1893⟩,⟨Z2719,(R Z6844 u108 108),Z2719,Z2719⟩⟩,⟨⟨(R u7 Z341 7),(R Z4203 u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1202,(R Z5348 u96 96),Z1202,Z1202⟩,⟨Z2042,(R Z5842 u127 127),Z2042,Z2042⟩,⟨(R Z2928 u128 128),(R Z7316 u108 108),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u74 Z575 74),(R Z4587 u127 127),(R u74 Z575 74),(R u74 Z575 74)⟩,⟨Z1397,(R Z5453 u127 127),Z1397,Z1397⟩,⟨Z2245,Z6184,Z2245,Z2245⟩,⟨Z3231,Z7675,Z3231,Z3231⟩⟩,⟨⟨(R u65 Z849 65),(R Z4825 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1666 1),(R Z5589 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2451 u79 79) u127 127),Z6496,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,Z3503⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3778,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5244 u96 96),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1923,Z5703,Z1923,Z1923⟩,⟨Z2767,(R Z6955 u108 108),Z2767,Z2767⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4283,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u57 Z1242 57),Z5380,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2073,Z5869,Z2073,Z2073⟩,⟨(R u121 Z2958 121),Z7506,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z632,Z4659,Z632,Z632⟩,⟨(R u84 Z1434 84),Z5492,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2261,Z6256,Z2261,Z2261⟩,⟨Z3322,Z7742,Z3322,Z3322⟩⟩,⟨⟨(R u84 Z901 84),Z4857,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1729,(R Z5610 u96 96),Z1729,Z1729⟩,⟨(R u121 Z2538 121),Z6550,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3551⟩⟩,⟨⟨⟨Z285,Z3824,Z285,Z285⟩,⟨Z1123,Z5290,Z1123,Z1123⟩,⟨Z1963,Z5759,Z1963,Z1963⟩,⟨Z2826,Z7010,Z2826,Z2826⟩⟩,⟨⟨(R u74 Z482 74),Z4407,(R u74 Z482 74),(R u74 Z482 74)⟩,⟨(R (R (R Z1313 u10 10) u30 30) u58 58),(R Z5411 u127 127),(R (R (R Z1313 u10 10) u30 30) u58 58),(R (R (R Z1313 u10 10) u30 30) u58 58)⟩,⟨(R u121 Z2115 121),Z5988,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3030 57),(R Z7557 u108 108),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u74 Z683 74),(R Z4725 u127 127),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1499,(R Z5516 u96 96),Z1499,Z1499⟩,⟨Z2346,Z6370,Z2346,Z2346⟩,⟨Z3375,(R Z7812 u108 108),Z3375,Z3375⟩⟩,⟨⟨Z954,Z4892,Z954,Z954⟩,⟨Z1762,(R Z5628 u96 96),Z1762,Z1762⟩,⟨(R u116 Z2602 116),(R Z6614 u108 108),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3613,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z999 84),(R Z4902 u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u99 Z1805 99),(R Z5633 u96 96),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R u116 (R u99 Z2642 99) 116),Z6656,(R u116 (R u99 Z2642 99) 116),(R u116 (R u99 Z2642 99) 116)⟩⟩,⟨⟨Z295,Z3837,Z295,Z295⟩,⟨Z1128,Z5308,Z1128,Z1128⟩,⟨Z1972,Z5777,Z1972,Z1972⟩,⟨Z2839,Z7024,Z2839,Z2839⟩⟩,⟨⟨(R u74 Z487 74),(R Z4419 u127 127),(R u74 Z487 74),(R u74 Z487 74)⟩,⟨(R u74 Z1328 74),(R Z5417 u127 127),(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨(R u121 Z2125 121),Z6006,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3046 121),Z7582,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u80 Z692 80),Z4735,(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u126 Z1545 126),(R Z5531 u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u126 Z2384 126),Z6392,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3384,(R Z7839 u108 108),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3691,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u84 Z1017 84),Z4995,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u99 Z1848 99),(R Z5650 u96 96),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z6760 u108 108),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u71 Z321 71),Z4036,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1167 71),(R Z5327 u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z5816 u127 127),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨Z2878,(R Z7253 u108 108),Z2878,Z2878⟩⟩,⟨⟨(R (R Z540 u67 67) u79 79),(R (R Z4467 u96 96) u127 127),(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨Z1379,(R Z5435 u96 96),Z1379,Z1379⟩,⟨(R Z2210 u35 35),Z6062,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u126 Z3199 126),(R Z7639 u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R u80 (R Z807 u79 79) 80) u96 96),Z4796,(R (R u80 (R Z807 u79 79) 80) u96 96),(R (R u80 (R Z807 u79 79) 80) u96 96)⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z5571 u127 127),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2418,Z6454,Z2418,Z2418⟩,Z3449⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3738,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1067,Z5227,Z1067,Z1067⟩,⟨Z1899,Z5680,Z1899,Z1899⟩,⟨(R (R Z2743 u54 54) u61 61),Z6857,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z364 71),Z4232,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1207 u20 20),Z5354,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2054,(R Z5851 u127 127),Z2054,Z2054⟩,⟨(R u57 Z2947 57),(R Z7349 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u74 Z586 74),Z4623,(R u74 Z586 74),(R u74 Z586 74)⟩,⟨Z1406,Z5466,Z1406,Z1406⟩,⟨Z2250,Z6202,Z2250,Z2250⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7699,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z859,(R Z4831 u96 96),Z859,Z859⟩,⟨(R u99 (R u65 Z1698 65) 99),(R (R Z5597 u96 96) u127 127),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u64 Z2462 64),Z6514,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3522⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3786,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1105,Z5255,Z1105,Z1105⟩,⟨Z1937,Z5714,Z1937,Z1937⟩,⟨(R u126 Z2803 126),(R Z6978 u108 108),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4311 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1271 121),Z5392,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2079,Z5956,Z2079,Z2079⟩,⟨(R u121 Z2963 121),Z7525,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z649 u79 79),Z4688,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨Z1461,Z5504,Z1461,Z1461⟩,⟨(R (R Z2316 u46 46) u61 61),Z6276,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3327,Z7756,Z3327,Z3327⟩⟩,⟨⟨(R u84 Z906 84),(R Z4867 u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1746,(R Z5617 u96 96),Z1746,Z1746⟩,⟨(R u121 Z2548 121),Z6568,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3641,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z4939 u96 96),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u99 (R Z1815 u67 67) 99),(R (R Z5637 u96 96) u127 127),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R u116 (R u99 Z2649 99) 116),Z6672,(R u116 (R u99 Z2649 99) 116),(R u116 (R u99 Z2649 99) 116)⟩⟩,⟨⟨(R u7 Z302 7),Z3859,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1137 7),(R Z5312 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1976,Z5783,Z1976,Z1976⟩,⟨Z2850,Z7182,Z2850,Z2850⟩⟩,⟨⟨(R u74 Z491 74),(R Z4435 u96 96),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1346,Z5422,Z1346,Z1346⟩,⟨Z2136,(R Z6014 u108 108),Z2136,Z2136⟩,⟨(R u121 Z3059 121),Z7592,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z716 7),Z4772,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1554,Z5545,Z1554,Z1554⟩,⟨(R u126 Z2391 126),Z6410,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3710,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1044,Z5201,Z1044,Z1044⟩,⟨(R u116 Z1860 116),Z5661,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6808,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4048 u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1174 71),(R Z5341 u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z5832,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u116 Z2910 116),(R Z7268 u108 108),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z546,Z4543,Z546,Z546⟩,⟨Z1389,(R Z5439 u96 96),Z1389,Z1389⟩,⟨(R u99 Z2230 99),Z6080,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u126 Z3207 126),(R Z7656 u108 108),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4800 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1605 u79 79) u127 127),(R Z5580 u127 127),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨Z2427,Z6470,Z2427,Z2427⟩,Z3458⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3754,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1074,(R Z5235 u96 96),Z1074,Z1074⟩,⟨Z1905,Z5687,Z1905,Z1905⟩,⟨Z2748,Z6873,Z2748,Z2748⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4248,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u84 Z1220 84),Z5361,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2061,Z5860,Z2061,Z2061⟩,⟨(R u121 Z2951 121),(R Z7366 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z609,Z4639,Z609,Z609⟩,⟨(R Z1420 u20 20),Z5476,(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨Z2254,(R Z6218 u108 108),Z2254,Z2254⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7720,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z884,(R Z4836 u96 96),Z884,Z884⟩,⟨(R u65 Z1704 65),(R Z5601 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2501 u108 108) u128 128),Z6524,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,Z3531⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3805,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1110,Z5266,Z1110,Z1110⟩,⟨Z1951,(R Z5737 u127 127),Z1951,Z1951⟩,⟨(R u126 Z2812 126),Z6993,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u74 Z472 74),Z4359,(R u74 Z472 74),(R u74 Z472 74)⟩,⟨(R u121 Z1279 121),Z5397,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2083,Z5974,Z2083,Z2083⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7540,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R (R (R Z675 u10 10) u16 16) u30 30) u46 46),(R Z4707 u127 127),(R (R (R (R Z675 u10 10) u16 16) u30 30) u46 46),(R (R (R (R Z675 u10 10) u16 16) u30 30) u46 46)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5508 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2321 u61 61),Z6292,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3352,Z7771,Z3352,Z3352⟩⟩,⟨⟨(R Z938 u20 20),Z4874,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1755,(R Z5621 u96 96),Z1755,Z1755⟩,⟨Z2560,(R Z6586 u108 108),Z2560,Z2560⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3665,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z4964,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1829,(R (R Z5642 u96 96) u127 127),Z1829,Z1829⟩,⟨(R u99 Z2659 99),(R Z6690 u108 108),(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨(R u7 Z309 7),Z3863,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1145 7),Z5317,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1987 7),(R Z5787 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2855,Z7221,Z2855,Z2855⟩⟩,⟨⟨Z514,(R Z4451 u96 96),Z514,Z514⟩,⟨Z1358,Z5427,Z1358,Z1358⟩,⟨(R (R (R Z2161 u10 10) u46 46) u58 58),Z6026,(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R (R Z2161 u10 10) u46 46) u58 58)⟩,⟨(R u64 Z3090 64),Z7597,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R u7 Z723 7),Z4781,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1564,Z5556,Z1564,Z1564⟩,⟨Z2401,Z6426,Z2401,Z2401⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3716,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1051,(R Z5209 u96 96),Z1051,Z1051⟩,⟨Z1879,Z5666,Z1879,Z1879⟩,⟨(R u116 (R u84 Z2711 84) 116),Z6839,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R u7 Z337 7),Z4116,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1196,(R Z5345 u96 96),Z1196,Z1196⟩,⟨Z2033,(R Z5836 u127 127),Z2033,Z2033⟩,⟨(R u116 Z2917 116),(R Z7287 u108 108),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨Z566,Z4563,Z566,Z566⟩,⟨Z1393,Z5444,Z1393,Z1393⟩,⟨(R Z2238 u108 108),Z6100,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u64 Z3219 64),Z7666,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4812 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u64 Z1624 64),(R Z5585 u127 127),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2438,Z6484,Z2438,Z2438⟩,Z3498⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3763,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1079,(R Z5240 u96 96),Z1079,Z1079⟩,⟨Z1920,Z5699,Z1920,Z1920⟩,⟨Z2758,Z6926,Z2758,Z2758⟩⟩,⟨⟨(R u1 Z398 1),(R Z4263 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1232 u96 96),(R Z5372 u127 127),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2070,Z5866,Z2070,Z2070⟩,⟨(R u121 Z2955 121),Z7491,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z623,(R Z4647 u127 127),Z623,Z623⟩,⟨(R u84 Z1428 84),Z5485,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2258,Z6244,Z2258,Z2258⟩,⟨Z3319,Z7735,Z3319,Z3319⟩⟩,⟨⟨(R u84 Z892 84),Z4846,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1723,(R (R Z5607 u96 96) u127 127),Z1723,Z1723⟩,⟨(R u57 Z2515 57),Z6538,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3546⟩⟩,⟨⟨⟨Z268,Z3818,Z268,Z268⟩,⟨Z1118,Z5275,Z1118,Z1118⟩,⟨Z1957,(R Z5752 u127 127),Z1957,Z1957⟩,⟨(R u126 Z2818 126),Z7001,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u74 Z479 74),(R Z4372 u96 96),(R u74 Z479 74),(R u74 Z479 74)⟩,⟨Z1290,(R Z5402 u127 127),Z1290,Z1290⟩,⟨(R u57 Z2097 57),Z5982,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3021 57),(R Z7553 u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u80 (R u74 Z679 74) 80),(R Z4719 u127 127),(R u80 (R u74 Z679 74) 80),(R u80 (R u74 Z679 74) 80)⟩,⟨Z1496,(R Z5513 u96 96),Z1496,Z1496⟩,⟨Z2342,Z6360,Z2342,Z2342⟩,⟨Z3359,(R Z7783 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u84 Z945 84),(R Z4882 u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1759,(R Z5625 u96 96),Z1759,Z1759⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6606,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3675,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1013 84),(R Z4984 u96 96),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z1839 u35 35) u52 52),(R (R Z5646 u96 96) u127 127),(R (R Z1839 u35 35) u52 52),(R (R Z1839 u35 35) u52 52)⟩,⟨(R u116 Z2697 116),Z6708,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u7 Z315 7),Z3875,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1158 71),Z5323,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2007 71),Z5800,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2873 u127 127),Z7242,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z522,(R Z4459 u96 96),Z522,Z522⟩,⟨Z1372,(R Z5431 u96 96),Z1372,Z1372⟩,⟨(R u74 Z2180 74),Z6048,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7620,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u80 Z799 80),Z4785,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1574,Z5562,Z1574,Z1574⟩,⟨Z2412,(R Z6436 u108 108),Z2412,Z2412⟩,Z3443⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3729,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1058,(R Z5221 u127 127),Z1058,Z1058⟩,⟨Z1894,Z5673,Z1894,Z1894⟩,⟨Z2735,Z6848,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z344 7),Z4211,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1203 u20 20),(R Z5349 u96 96),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2044,Z5847,Z2044,Z2044⟩,⟨(R u57 Z2940 57),Z7322,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u80 Z577 80),(R Z4588 u127 127),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1398,Z5454,Z1398,Z1398⟩,⟨Z2246,Z6188,Z2246,Z2246⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7677,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4826 u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5590 u96 96),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R (R Z2452 u79 79) u127 127),Z6500,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3505⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3780,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5245 u96 96),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1924,(R Z5704 u127 127),Z1924,Z1924⟩,⟨Z2769,Z6961,Z2769,Z2769⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4291,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u57 Z1248 57),(R Z5381 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2074,(R Z5870 u127 127),Z2074,Z2074⟩,⟨(R u121 Z2959 121),(R Z7508 u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z635,Z4663,Z635,Z635⟩,⟨(R u84 Z1435 84),Z5496,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2262,Z6260,Z2262,Z2262⟩,⟨Z3323,Z7743,Z3323,Z3323⟩⟩,⟨⟨(R u84 Z902 84),Z4859,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1734,(R Z5611 u96 96),Z1734,Z1734⟩,⟨(R u121 Z2541 121),Z6552,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3563⟩⟩,⟨⟨⟨Z289,Z3825,Z289,Z289⟩,⟨Z1124,(R Z5291 u127 127),Z1124,Z1124⟩,⟨Z1965,(R Z5760 u127 127),Z1965,Z1965⟩,⟨Z2827,(R Z7012 u108 108),Z2827,Z2827⟩⟩,⟨⟨(R u74 Z483 74),Z4408,(R u74 Z483 74),(R u74 Z483 74)⟩,⟨(R (R (R Z1314 u10 10) u30 30) u58 58),Z5413,(R (R (R Z1314 u10 10) u30 30) u58 58),(R (R (R Z1314 u10 10) u30 30) u58 58)⟩,⟨(R u121 Z2117 121),Z5990,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3031 57),(R Z7561 u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z686,(R Z4727 u127 127),Z686,Z686⟩,⟨(R u126 Z1533 126),(R Z5517 u96 96),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2347,Z6380,Z2347,Z2347⟩,⟨Z3376,(R Z7814 u108 108),Z3376,Z3376⟩⟩,⟨⟨Z958,Z4896,Z958,Z958⟩,⟨Z1764,(R Z5629 u96 96),Z1764,Z1764⟩,⟨Z2611,Z6618,Z2611,Z2611⟩,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3619,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z4903 u127 127),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u99 Z1808 99),(R Z5634 u96 96),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u116 (R u99 Z2645 99) 116),(R Z6658 u108 108),(R u116 (R u99 Z2645 99) 116),(R u116 (R u99 Z2645 99) 116)⟩⟩,⟨⟨Z296,Z3840,Z296,Z296⟩,⟨Z1129,(R Z5309 u127 127),Z1129,Z1129⟩,⟨Z1973,Z5779,Z1973,Z1973⟩,⟨Z2842,Z7026,Z2842,Z2842⟩⟩,⟨⟨(R u74 Z488 74),(R Z4420 u127 127),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u74 Z1331 74),(R Z5418 u96 96),(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨(R u121 Z2126 121),Z6008,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3047 121),Z7588,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u80 Z693 80),(R Z4738 u96 96),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u126 Z1546 126),Z5532,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2386 126),Z6400,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3385,Z7841,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z35,Z3696,Z35,Z35⟩,⟨Z1023,Z5040,Z1023,Z1023⟩,⟨(R u116 (R u99 Z1850 99) 116),(R (R Z5651 u96 96) u127 127),(R u116 (R u99 Z1850 99) 116),(R u116 (R u99 Z1850 99) 116)⟩,⟨(R u116 (R u84 Z2702 84) 116),Z6773,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R u71 Z322 71),Z4039,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1169 71),Z5336,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2018 71),Z5821,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u64 Z2887 64),Z7259,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R (R Z541 u67 67) u79 79),(R (R Z4468 u96 96) u127 127),(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨Z1384,(R Z5436 u96 96),Z1384,Z1384⟩,⟨(R Z2213 u35 35),Z6068,(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨(R u126 Z3204 126),Z7646,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R u80 (R Z808 u79 79) 80) u96 96),Z4797,(R (R u80 (R Z808 u79 79) 80) u96 96),(R (R u80 (R Z808 u79 79) 80) u96 96)⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),Z5575,(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨Z2423,Z6460,Z2423,Z2423⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3739,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1070,Z5231,Z1070,Z1070⟩,⟨Z1900,Z5683,Z1900,Z1900⟩,⟨(R (R Z2744 u54 54) u61 61),Z6869,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4239,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u84 Z1209 84),Z5355,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2055,(R Z5852 u127 127),Z2055,Z2055⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7356,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u80 Z589 80),Z4633,(R u80 Z589 80),(R u80 Z589 80)⟩,⟨Z1407,Z5470,Z1407,Z1407⟩,⟨Z2251,Z6210,Z2251,Z2251⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7704,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z864,(R Z4833 u96 96),Z864,Z864⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5598 u96 96),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u80 Z2484 80),Z6516,(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3524⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3789,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1106,Z5256,Z1106,Z1106⟩,⟨(R (R Z1945 u46 46) u54 54),Z5715,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 Z2806 126),Z6979,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4313,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1274 121),Z5393,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2080,Z5962,Z2080,Z2080⟩,⟨(R u121 Z2964 121),(R Z7527 u108 108),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4691 u127 127),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5505 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6278 u108 108),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3328,(R Z7759 u108 108),Z3328,Z3328⟩⟩,⟨⟨Z909,Z4868,Z909,Z909⟩,⟨Z1749,(R Z5618 u96 96),Z1749,Z1749⟩,⟨(R u121 Z2550 121),Z6572,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3658,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z4950,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u99 (R Z1816 u67 67) 99),(R Z5638 u96 96),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R u99 Z2651 99),(R Z6674 u108 108),(R u99 Z2651 99),(R u99 Z2651 99)⟩⟩,⟨⟨(R u7 Z304 7),Z3860,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1139 7),Z5313,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1977,Z5784,Z1977,Z1977⟩,⟨Z2851,Z7209,Z2851,Z2851⟩⟩,⟨⟨(R u74 Z492 74),(R Z4439 u96 96),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1347,Z5423,Z1347,Z1347⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6016 u108 108),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z3060 121),(R Z7593 u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z719 7),Z4774,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1556,Z5549,Z1556,Z1556⟩,⟨(R u126 Z2393 126),Z6412,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3712,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1046,Z5206,Z1046,Z1046⟩,⟨(R u116 Z1863 116),(R Z5662 u127 127),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 (R u84 Z2708 84) 116),Z6812,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u79 79),(R Z4071 u96 96),(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R u71 (R Z333 u67 67) 71) u79 79)⟩,⟨(R u71 Z1175 71),(R Z5342 u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2023 71),Z5833,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u116 Z2911 116),Z7278,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z554,Z4548,Z554,Z554⟩,⟨Z1390,(R Z5440 u96 96),Z1390,Z1390⟩,⟨(R u99 Z2232 99),Z6082,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R u126 Z3208 126),Z7659,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u1 Z817 1),Z4801,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1611,Z5581,Z1611,Z1611⟩,⟨Z2428,Z6472,Z2428,Z2428⟩,Z3488⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3755,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1075,(R Z5236 u96 96),Z1075,Z1075⟩,⟨Z1911,Z5691,Z1911,Z1911⟩,⟨Z2749,(R Z6878 u108 108),Z2749,Z2749⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4251 u127 127),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u84 Z1221 84),(R Z5362 u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2064,(R Z5861 u127 127),Z2064,Z2064⟩,⟨(R u121 Z2952 121),Z7371,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z615,Z4643,Z615,Z615⟩,⟨(R u84 Z1422 84),Z5479,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2255,Z6224,Z2255,Z2255⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7722,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R Z885 u20 20),(R (R Z4837 u96 96) u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1712,(R Z5603 u96 96),Z1712,Z1712⟩,⟨Z2507,Z6532,Z2507,Z2507⟩,Z3533⟩⟩,⟨⟨⟨Z247,Z3806,Z247,Z247⟩,⟨Z1114,(R Z5267 u127 127),Z1114,Z1114⟩,⟨Z1952,Z5741,Z1952,Z1952⟩,⟨(R u126 Z2813 126),Z6995,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u74 Z473 74),Z4364,(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R u121 Z1280 121),Z5398,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2086 57),Z5976,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7541,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4709,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1487,(R Z5509 u96 96),Z1487,Z1487⟩,⟨Z2332,Z6352,Z2332,Z2332⟩,⟨Z3353,(R Z7772 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R Z940 u20 20),(R Z4875 u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1756,(R Z5622 u96 96),Z1756,Z1756⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6588 u108 108),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3668,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1010 84),(R Z4965 u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1831,(R Z5643 u96 96),Z1831,Z1831⟩,⟨(R u116 Z2693 116),(R Z6692 u108 108),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u7 Z310 7),Z3864,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1146 7),Z5318,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1992 7),(R Z5788 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2858,(R Z7223 u108 108),Z2858,Z2858⟩⟩,⟨⟨Z515,(R Z4455 u96 96),Z515,Z515⟩,⟨Z1361,Z5428,Z1361,Z1361⟩,⟨(R (R (R Z2162 u10 10) u46 46) u58 58),Z6028,(R (R (R Z2162 u10 10) u46 46) u58 58),(R (R (R Z2162 u10 10) u46 46) u58 58)⟩,⟨(R (R Z3095 u52 52) u58 58),Z7599,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R u7 Z725 7),Z4782,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1565,Z5557,Z1565,Z1565⟩,⟨Z2402,Z6428,Z2402,Z2402⟩,Z3428⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3718,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1053,Z5214,Z1053,Z1053⟩,⟨Z1885,Z5669,Z1885,Z1885⟩,⟨(R u116 (R u84 Z2712 84) 116),Z6842,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4119 u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1197,(R Z5346 u96 96),Z1197,Z1197⟩,⟨Z2036,(R Z5837 u127 127),Z2036,Z2036⟩,⟨Z2920,Z7308,Z2920,Z2920⟩⟩,⟨⟨(R u80 (R u74 Z573 74) 80),Z4575,(R u80 (R u74 Z573 74) 80),(R u80 (R u74 Z573 74) 80)⟩,⟨Z1394,Z5447,Z1394,Z1394⟩,⟨Z2243,Z6172,Z2243,Z2243⟩,⟨(R u64 Z3220 64),Z7673,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4813 u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1627 u16 16) u30 30),(R Z5586 u127 127),(R (R Z1627 u16 16) u30 30),(R (R Z1627 u16 16) u30 30)⟩,⟨(R Z2449 u79 79),Z6492,(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3500⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3775,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1082,(R Z5242 u96 96),Z1082,Z1082⟩,⟨Z1921,(R Z5701 u127 127),Z1921,Z1921⟩,⟨Z2761,(R Z6928 u108 108),Z2761,Z2761⟩⟩,⟨⟨(R u1 Z404 1),Z4271,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1235,Z5373,Z1235,Z1235⟩,⟨Z2071,(R Z5867 u127 127),Z2071,Z2071⟩,⟨(R u121 Z2956 121),Z7495,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z625,(R Z4648 u127 127),Z625,Z625⟩,⟨(R u84 Z1429 84),Z5486,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2259,Z6248,Z2259,Z2259⟩,⟨Z3320,(R Z7737 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u84 Z894 84),Z4847,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1724,(R Z5608 u96 96),Z1724,Z1724⟩,⟨(R u57 Z2518 57),Z6546,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3547⟩⟩,⟨⟨⟨Z269,Z3821,Z269,Z269⟩,⟨Z1119,(R Z5284 u127 127),Z1119,Z1119⟩,⟨Z1959,Z5754,Z1959,Z1959⟩,⟨Z2821,Z7003,Z2821,Z2821⟩⟩,⟨⟨(R u74 Z480 74),Z4392,(R u74 Z480 74),(R u74 Z480 74)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5407 u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u57 Z2099 57),Z5984,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3022 57),Z7554,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u80 Z680 80),(R Z4720 u127 127),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1497,(R Z5514 u96 96),Z1497,Z1497⟩,⟨Z2344,Z6362,Z2344,Z2344⟩,⟨Z3372,(R Z7791 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u84 Z948 84),Z4887,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1760,(R Z5626 u96 96),Z1760,Z1760⟩,⟨(R u116 Z2589 116),Z6608,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3677,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z4988 u96 96),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R (R Z1842 u35 35) u52 52),(R Z5647 u96 96),(R (R Z1842 u35 35) u52 52),(R (R Z1842 u35 35) u52 52)⟩,⟨(R u116 Z2698 116),Z6725,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R u7 Z316 7),Z3881,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1161 71),Z5324,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z5810 u127 127),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R Z2875 u127 127),(R Z7244 u108 108),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z523,(R Z4460 u96 96),Z523,Z523⟩,⟨Z1373,(R Z5432 u96 96),Z1373,Z1373⟩,⟨(R Z2183 u108 108),Z6052,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7622,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u80 Z802 80),(R Z4786 u96 96),(R u80 Z802 80),(R u80 Z802 80)⟩,⟨Z1577,Z5563,Z1577,Z1577⟩,⟨Z2413,Z6440,Z2413,Z2413⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3732,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1060,(R Z5222 u96 96),Z1060,Z1060⟩,⟨Z1895,Z5677,Z1895,Z1895⟩,⟨Z2738,Z6850,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z361 71),Z4216,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1204 u20 20),(R Z5350 u96 96),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2047,Z5848,Z2047,Z2047⟩,⟨(R u57 Z2941 57),Z7326,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u80 Z578 80),Z4607,(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1400,Z5456,Z1400,Z1400⟩,⟨Z2247,Z6192,Z2247,Z2247⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z7682 u108 108),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u65 Z853 65),(R Z4827 u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1692 65),(R Z5591 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2453 u79 79) u127 127),Z6504,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,Z3517⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3782,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5246 u96 96) u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1925,Z5705,Z1925,Z1925⟩,⟨Z2770,Z6965,Z2770,Z2770⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4299,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u121 Z1265 121),Z5382,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2076,(R Z5871 u127 127),Z2076,Z2076⟩,⟨(R u121 Z2960 121),Z7514,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z644,(R Z4671 u127 127),Z644,Z644⟩,⟨(R u84 Z1440 84),Z5497,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2264,Z6264,Z2264,Z2264⟩,⟨Z3324,(R Z7744 u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u84 Z903 84),Z4861,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1740,(R Z5614 u96 96),Z1740,Z1740⟩,⟨(R u121 Z2542 121),(R Z6554 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3564⟩⟩,⟨⟨⟨Z292,Z3830,Z292,Z292⟩,⟨Z1125,Z5296,Z1125,Z1125⟩,⟨Z1966,Z5768,Z1966,Z1966⟩,⟨Z2830,Z7015,Z2830,Z2830⟩⟩,⟨⟨(R u74 Z484 74),Z4409,(R u74 Z484 74),(R u74 Z484 74)⟩,⟨(R u74 Z1320 74),(R Z5414 u127 127),(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨(R u121 Z2119 121),Z5992,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3032 57),Z7568,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u80 (R u74 Z689 74) 80),(R Z4729 u127 127),(R u80 (R u74 Z689 74) 80),(R u80 (R u74 Z689 74) 80)⟩,⟨(R u126 Z1535 126),(R Z5518 u96 96),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2377 126),Z6382,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3378,(R Z7833 u108 108),Z3378,Z3378⟩⟩,⟨⟨(R Z969 u67 67),(R Z4897 u127 127),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u99 Z1793 99),(R Z5630 u96 96),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨Z2613,Z6620,Z2613,Z2613⟩,Z3609⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34471 ok34471)
