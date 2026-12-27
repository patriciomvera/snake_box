import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1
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
private def s38963 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342663) (lf 57349) (lf 57349)) (node (lf 1859747) (lf 8264961099116549947444) (lf 1859747) (lf 1859747)) (node (lf 125908377182403) (lf 1103489670912180246) (lf 125908377182403) (lf 125908377182403)) (node (lf 15772442787) (lf 82468741054486) (lf 15772442787) (lf 15772442787))) (node (node (lf 614411) (lf 3506547) (lf 614411) (lf 614411)) (node (lf 128654538801314) (lf 8486421110491804434490) (lf 128654538801314) (lf 128654538801314)) (node (lf 1495237412451287052) (lf 1130534359360454692) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1957999) (lf 122052099571744) (lf 1957999) (lf 1957999))) (node (node (lf 14161207443) (lf 10469310492) (lf 14161207443) (lf 14161207443)) (node (lf 12550856883) (lf 9150611998930776129622) (lf 12550856883) (lf 12550856883)) (node (lf 9002984002601856041108) (lf 1130525565414785092) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577650871) (lf 1071978764487606352) (lf 16577650871) (lf 16577650871))) (node (node (lf 120407194837147) (lf 1008908577555300392) (lf 120407194837147) (lf 120407194837147)) (node (lf 1414164371814629402) (lf 1103500665089097736) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 9224371956933029675210) (lf 7453160222693544607756) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3244315))) (node (node (node (lf 1597573) (lf 3375445) (lf 1597573) (lf 1597573)) (node (lf 810742502000967812) (lf 8265105214304626065460) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 13893165251) (lf 1130504671874973722) (lf 13893165251) (lf 13893165251)) (node (lf 13208400238163494748198) (lf 7969885235038023893014) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 918828891648401540) (lf 112159246352424) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 103915728511141) (lf 8855392030659290234956) (lf 103915728511141) (lf 103915728511141)) (node (lf 6376005711) (lf 1103503965637296166) (lf 6376005711) (lf 6376005711)) (node (lf 1076488969238724782) (lf 6789194543922755797030) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14295474325) (lf 8486421093999130017820) (lf 14295474325) (lf 14295474325)) (node (lf 9002857885867424759972) (lf 131956025983066) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122609976631447) (lf 1130534361910591562) (lf 122609976631447) (lf 122609976631447)) (lf 1941693)) (node (node (lf 18143888187405) (lf 1008926169741606952) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685058221) (lf 1130494775330652172) (lf 12685058221) (lf 12685058221)) (node (lf 1826911) (lf 76971182915596) (lf 1826911) (lf 1826911)) (lf 3260711))) (node (node (node (lf 4630683653) (lf 3539291) (lf 4630683653) (lf 4630683653)) (node (lf 88859811120685952352403462) (lf 136351522422836) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1613961) (lf 138001057775648) (lf 1613961) (lf 1613961)) (node (lf 16711999717) (lf 6789140494130157486106) (lf 16711999717) (lf 16711999717))) (node (node (lf 1302663) (lf 1035927978913873974) (lf 1302663) (lf 1302663)) (node (lf 16040468655) (lf 9150666036628746534988) (lf 16040468655) (lf 16040468655)) (node (lf 62128917192781) (lf 1130522265537675312) (lf 62128917192781) (lf 62128917192781)) (node (lf 1666396739890462770) (lf 8191327237512327004198) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14429905047) (lf 8486511165991677591580) (lf 14429905047) (lf 14429905047)) (node (lf 101717107859607) (lf 136354743648356) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769429) (lf 6493920521460625080328) (lf 66526963769429) (lf 66526963769429)) (lf 3350935)) (node (node (lf 2214846491) (lf 8412526040109193527340) (lf 2214846491) (lf 2214846491)) (node (lf 12819341489) (lf 1103512759985618956) (lf 12819341489) (lf 12819341489)) (node (lf 1008928926708908190) (lf 891789697402585100) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3375413))) (node (node (node (lf 319495) (lf 3359083) (lf 319495) (lf 319495)) (node (lf 26940786647049) (lf 8486484158687564480566) (lf 26940786647049) (lf 26940786647049)) (node (lf 129207314784459) (lf 1130500274499485732) (lf 129207314784459) (lf 129207314784459)) (node (lf 131407411962059) (lf 882795691481792544) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 5436088337) (lf 15704342539) (lf 5436088337) (lf 5436088337)) (node (lf 16174686383) (lf 125358553464916) (lf 16174686383) (lf 16174686383)) (node (lf 14430134419) (lf 1130534360702631992) (lf 14430134419) (lf 14430134419)) (node (lf 9224480056518695862450) (lf 8781541999571487998020) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 118759605059732) (lf 918833285130780712) (lf 118759605059732) (lf 118759605059732)) (node (lf 1515577) (lf 1130493675550572552) (lf 1515577) (lf 1515577)) (node (lf 16711885013) (lf 666609712812425228) (lf 16711885013) (lf 16711885013)) (lf 3211535)) (node (node (lf 999903581552459926) (lf 117659287601196) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 13624729795) (lf 134700107169812) (lf 13624729795) (lf 13624729795)) (node (lf 123709958095064) (lf 6493992585651732906004) (lf 123709958095064) (lf 123709958095064)) (lf 3162431)))) (node (node (node (node (lf 548869) (lf 3342667) (lf 548869) (lf 548869)) (node (lf 55528357437477) (lf 100067638165556) (lf 55528357437477) (lf 55528357437477)) (node (lf 15369674949) (lf 134700241387542) (lf 15369674949) (lf 15369674949)) (node (lf 1603336999258325028) (lf 8191093041535610290198) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 81000833945388945089052676) (lf 3408249) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1417261) (lf 116560715481146) (lf 1417261) (lf 1417261)) (node (lf 130305886871693) (lf 1130504672680280102) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856897071) (lf 7969741127546529169444) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1220629) (lf 94568469331996) (lf 1220629) (lf 1220629)) (node (lf 12550824083) (lf 9150639020528540401750) (lf 12550824083) (lf 12550824083)) (node (lf 52232775721031) (lf 134703462613062) (lf 52232775721031) (lf 52232775721031)) (lf 16711884985)) (node (node (lf 102815008776339) (lf 1117004865827602472) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819325107) (lf 1130534357481406472) (lf 12819325107) (lf 12819325107)) (node (lf 9224371956382669815962) (lf 6125012663782550487052) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3490077))) (node (node (node (lf 1335443) (lf 3490133) (lf 1335443) (lf 1335443)) (node (lf 8412526040113556504708) (lf 119858847760436) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15503843527) (lf 1130514567479771162) (lf 15503843527) (lf 15503843527)) (node (lf 16040911047) (lf 972859988790345750) (lf 16040911047) (lf 16040911047))) (node (node (lf 385041) (lf 125353386082344) (lf 385041) (lf 385041)) (node (lf 130303739076749) (lf 117661435084876) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449731147) (lf 1103483075587145776) (lf 7449731147) (lf 7449731147)) (node (lf 62129856716849) (lf 7453313359374526644262) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117108525670533) (lf 8265096193911231774748) (lf 117108525670533) (lf 117108525670533)) (node (lf 1499191) (lf 8855473106447699329120) (lf 1499191) (lf 1499191)) (node (lf 135804653068439) (lf 134706147213392) (lf 135804653068439) (lf 135804653068439)) (lf 991329)) (node (node (lf 86322065875085) (lf 1035951066443415592) (lf 86322065875085) (lf 86322065875085)) (node (lf 34638576148527) (lf 1103486371706159116) (lf 34638576148527) (lf 34638576148527)) (node (lf 12913153249393756520526) (lf 6789140486433576091660) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3457321))) (node (node (node (lf 11074084997) (lf 3318163) (lf 11074084997) (lf 11074084997)) (node (lf 819750800901554310) (lf 7896125297933001785398) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 50033081294923) (lf 134703462531104) (lf 50033081294923) (lf 50033081294923)) (node (lf 2040039) (lf 7305703371390492999706) (lf 2040039) (lf 2040039))) (node (node (lf 1695903) (lf 963886874261880843) (lf 1695903) (lf 1695903)) (node (lf 12819226791) (lf 8412679184486756958292) (lf 12819226791) (lf 12819226791)) (node (lf 12396716473473078771728) (lf 1130534360165761072) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2007251) (lf 891809488611885104) (lf 2007251) (lf 2007251))) (node (node (lf 10134659209) (lf 9150611967044938924060) (lf 10134659209) (lf 10134659209)) (node (lf 105015642841239) (lf 131957099724906) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709622509781) (lf 6125057697579801018376) (lf 123709622509781) (lf 123709622509781)) (lf 3211529)) (node (node (lf 2080595991) (lf 8412535047308448284716) (lf 2080595991) (lf 2080595991)) (node (lf 12752224432) (lf 134700106776596) (lf 12752224432) (lf 12752224432)) (node (lf 53332690018385) (lf 999876089399083020) (lf 53332690018385) (lf 53332690018385)) (lf 3506485))) (node (node (node (lf 1368199) (lf 3506539) (lf 1368199) (lf 1368199)) (node (lf 10920724719606218145800) (lf 8486511180285328752694) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 981897982156300482) (lf 1130507971080994852) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 9224444023324234498250) (lf 792724797103849504) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 11879456905) (lf 16644104312) (lf 11879456905) (lf 11879456905)) (node (lf 16174686353) (lf 128657088397396) (lf 16174686353) (lf 16174686353)) (node (lf 1744981) (lf 1130512370872401982) (lf 1744981) (lf 1744981)) (node (lf 2007221) (lf 8781623064364780814404) (lf 2007221) (lf 2007221))) (node (node (lf 1269787) (lf 1026919677798285352) (lf 1269787) (lf 1269787)) (node (lf 66524279119913) (lf 1130500272620437512) (lf 66524279119913) (lf 66524279119913)) (node (lf 1794139) (lf 6789068428839538032652) (lf 1794139) (lf 1794139)) (lf 3326223)) (node (node (lf 1297089471455674384) (lf 8855446056262632734764) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 15235375299) (lf 1130534358286712852) (lf 15235375299) (lf 15235375299)) (node (lf 6913040483) (lf 7453223277486374420500) (lf 6913040483) (lf 6913040483)) (lf 3350935)))) (node (node (node (node (lf 548875) (lf 3490125) (lf 548875) (lf 548875)) (node (lf 88255274378863047984037892) (lf 8486421107193269551156) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 117111747289221) (lf 1103503964563554326) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369543845) (lf 8191147084731138834454) (lf 15369543845) (lf 15369543845))) (node (node (lf 95118293082253) (lf 3187075) (lf 95118293082253) (lf 95118293082253)) (node (lf 1351106279510409228) (lf 123157785346106) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 990904631520952460) (lf 1103490771497566246) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507192090855) (lf 7231952429390097743908) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10182836931262867980292) (lf 9150395794262824747036) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1387139475112869924) (lf 136353804124246) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 52232641372183) (lf 1130525565549002822) (lf 52232641372183) (lf 52232641372183)) (lf 2056379)) (node (node (lf 981871590655615122) (lf 1026937269984591912) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 9224227824150620029082) (lf 1130485979237498892) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832853149) (lf 693631313797922828) (lf 14832853149) (lf 14832853149)) (lf 3244321))) (node (node (node (lf 1089541) (lf 3227993) (lf 1089541) (lf 1089541)) (node (lf 30239724216359) (lf 123157382692916) (lf 30239724216359) (lf 30239724216359)) (node (lf 14564253893) (lf 1130534358689366042) (lf 14564253893) (lf 14564253893)) (node (lf 131407143526599) (lf 8781650060673777647638) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 385055) (lf 327691) (lf 385055) (lf 385055)) (node (lf 4228259887) (lf 9150593979034708475980) (lf 4228259887) (lf 4228259887)) (node (lf 13893198023) (lf 1103489672657010736) (lf 13893198023) (lf 13893198023)) (node (lf 16175177905) (lf 8781478932684030279718) (lf 16175177905) (lf 16175177905))) (node (node (lf 10256632915856606773254) (lf 116558702215196) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 93694038668630720082395158) (lf 128657893703776) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798002144061571222) (lf 1103512765085892696) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3187075)) (node (node (lf 103914386137229) (lf 15301640232) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819325111) (lf 1130512367516958732) (lf 12819325111) (lf 12819325111)) (node (lf 123710025195735) (lf 8191102043237306908684) (lf 123710025195735) (lf 123710025195735)) (lf 3457325))) (node (node (node (lf 13221601413) (lf 3391845) (lf 13221601413) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 8486457137089800208438) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 58829979607107) (lf 16844980256) (lf 58829979607107) (lf 58829979607107)) (node (lf 2040049) (lf 8781532969282489057306) (lf 2040049) (lf 2040049))) (node (node (lf 1140957193) (lf 14630838362) (lf 1140957193) (lf 1140957193)) (node (lf 62125695672361) (lf 9150566961834990714964) (lf 62125695672361) (lf 62125695672361)) (node (lf 6107603027) (lf 1130512370469748792) (lf 6107603027) (lf 6107603027)) (node (lf 2023635) (lf 972874282441506864) (lf 2023635) (lf 2023635))) (node (node (lf 14563860617) (lf 128653330300956) (lf 14563860617) (lf 14563860617)) (node (lf 135802505322647) (lf 1130480481410842632) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101272279) (lf 6494001586253917896712) (lf 15101272279) (lf 15101272279)) (lf 3326217)) (node (node (lf 6375596055) (lf 102266124582956) (lf 6375596055) (lf 6375596055)) (node (lf 4765294659) (lf 1103473178103300116) (lf 4765294659) (lf 4765294659)) (node (lf 53332689952801) (lf 6125012668180596998164) (lf 53332689952801) (lf 53332689952801)) (lf 3424567))) (node (node (node (lf 1188959098322862084) (lf 3285391) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15772016813) (lf 9150611981338590085174) (lf 15772016813) (lf 15772016813)) (node (lf 1053962173398212802) (lf 1103492970386636836) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 15906726061) (lf 891809487940616224) (lf 15906726061) (lf 15906726061))) (node (node (lf 1812111379) (lf 819740897712603164) (lf 1812111379) (lf 1812111379)) (node (lf 3959857203) (lf 8265123247394833252438) (lf 3959857203) (lf 3959857203)) (node (lf 1531272257522516036) (lf 1103500668712976446) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 7986798679) (lf 1071965570347958342) (lf 7986798679) (lf 7986798679))) (node (node (lf 50029859659795) (lf 918834384642424872) (lf 50029859659795) (lf 50029859659795)) (node (lf 16711622839) (lf 1130507969201946632) (lf 16711622839) (lf 16711622839)) (node (lf 1558295504352788506) (lf 7453151215494289850380) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3162391)) (node (node (lf 11208532131) (lf 125355869110316) (lf 11208532131) (lf 11208532131)) (node (lf 55531042021381) (lf 1103472078725873686) (lf 55531042021381) (lf 55531042021381)) (node (lf 15504023779) (lf 6494001592850987663380) (lf 15504023779) (lf 15504023779)) (lf 3227973)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244369) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517413499013) (lf 8265096207105371308084) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027664488512300269574) (lf 137999044313114) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 61029808136231) (lf 882787995705966614) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 112710479093893) (lf 3178881) (lf 112710479093893) (lf 112710479093893)) (node (lf 12684992677) (lf 9150639005135377612858) (lf 12684992677) (lf 12684992677)) (node (lf 1062970472097415308) (lf 134701315129382) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1080995317913796782) (lf 7969903257133114802212) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14295408787) (lf 100066027552796) (lf 14295408787) (lf 14295408787)) (node (lf 1387139475112755220) (lf 9150612001129799385178) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 135804653084887) (lf 138002265931850) (lf 135804653084887) (lf 135804653084887)) (lf 2007277)) (node (node (lf 1286173) (lf 1008923970718318632) (lf 1286173) (lf 1286173)) (node (lf 12685107357) (lf 137998104789004) (lf 12685107357) (lf 12685107357)) (node (lf 14832804045) (lf 747674506507845644) (lf 14832804045) (lf 14832804045)) (lf 3195173))) (node (node (node (lf 4630585349) (lf 3391835) (lf 4630585349) (lf 4630585349)) (node (lf 88858040197222780681601030) (lf 126455917625396) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564253833) (lf 137999849668640) (lf 14564253833) (lf 14564253833)) (node (lf 131407143297191) (lf 828746997589868570) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1187975) (lf 1026919680147488820) (lf 1187975) (lf 1187975)) (node (lf 7449600047) (lf 9150621000632472748108) (lf 7449600047) (lf 7449600047)) (node (lf 16040714439) (lf 1130514568956166192) (lf 16040714439) (lf 16040714439)) (node (lf 974899) (lf 8781541983078813581350) (lf 974899) (lf 974899))) (node (node (lf 12282159251) (lf 8486484144393913319452) (lf 12282159251) (lf 12282159251)) (node (lf 93696104730989123407757334) (lf 126459138850916) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777753) (lf 630578716770140168) (lf 1777753) (lf 1777753)) (lf 3252619)) (node (node (lf 990895282651873420) (lf 16643981352) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12819292319) (lf 137998105182220) (lf 12819292319) (lf 12819292319)) (node (lf 122610245099727) (lf 7231952416195958210572) (lf 122610245099727) (lf 122610245099727)) (lf 3244337))) (node (node (node (lf 7231862348606289805445) (lf 3539301) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 31339370061863) (lf 8412679167994082541622) (lf 31339370061863) (lf 31339370061863)) (node (lf 120410416455883) (lf 138004682096672) (lf 120410416455883) (lf 120410416455883)) (node (lf 199018987479138) (lf 1071941381092147226) (lf 199018987479138) (lf 199018987479138))) (node (node (lf 2214731785) (lf 15301640203) (lf 2214731785) (lf 2214731785)) (node (lf 11216124826914795094032) (lf 8855446078252865290324) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14295916739) (lf 1103500668310323256) (lf 14295916739) (lf 14295916739)) (node (lf 2056371) (lf 8191246182614638837816) (lf 2056371) (lf 2056371))) (node (node (lf 14564139157) (lf 1008900880973791272) (lf 14564139157) (lf 14564139157)) (node (lf 9076653869361651925142) (lf 1130488177992351752) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101272277) (lf 8191237149027105013768) (lf 15101272277) (lf 15101272277)) (lf 3260685)) (node (node (lf 14966579355) (lf 8855392013067104190508) (lf 14966579355) (lf 14966579355)) (node (lf 13356277955) (lf 1103486372243030036) (lf 13356277955) (lf 13356277955)) (node (lf 6510288929) (lf 747678904554356756) (lf 6510288929) (lf 6510288929)) (lf 3440955))) (node (node (node (lf 1122437) (lf 3359091) (lf 1122437) (lf 1122437)) (node (lf 12550791331) (lf 126456051843126) (lf 12550791331) (lf 12550791331)) (node (lf 42336231399437) (lf 1103500666968145956) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676941) (lf 1071964470836232224) (lf 15906676941) (lf 15906676941))) (node (node (lf 12013707411) (lf 1008892084880736284) (lf 12013707411) (lf 12013707411)) (node (lf 12282405043) (lf 8634085150467459645526) (lf 12282405043) (lf 12282405043)) (node (lf 121510599237829) (lf 1103492972534120516) (lf 121510599237829) (lf 121510599237829)) (node (lf 16712130775) (lf 8191327257303536304202) (lf 16712130775) (lf 16712130775))) (node (node (lf 85232590831888008332066826) (lf 1026920777309929512) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711622837) (lf 1103492968507588616) (lf 16711622837) (lf 16711622837)) (node (lf 122610245066955) (lf 8781316788803793485836) (lf 122610245066955) (lf 122610245066955)) (lf 3293463)) (node (node (lf 1368227) (lf 136350985551916) (lf 1368227) (lf 1368227)) (node (lf 13758931139) (lf 1130500273559961622) (lf 13758931139) (lf 13758931139)) (node (lf 15772475619) (lf 8781559987581718446100) (lf 15772475619) (lf 15772475619)) (lf 3211591))))) (node (node (node (node (node (lf 90117) (lf 3162443) (lf 90117) (lf 90117)) (node (lf 1351717) (lf 8412535051706494795828) (lf 1351717) (lf 1351717)) (node (lf 14295867589) (lf 1103490770423824406) (lf 14295867589) (lf 14295867589)) (node (lf 1876069) (lf 972859988789952534) (lf 1876069) (lf 1876069))) (node (node (lf 1155085) (lf 3539315) (lf 1155085) (lf 1155085)) (node (lf 128655344124076) (lf 9150503897146556252218) (lf 128655344124076) (lf 128655344124076)) (node (lf 121509793849541) (lf 1103478676869480486) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129856929895) (lf 130849266335776) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 12013756563) (lf 6641602571436743295004) (lf 12013756563) (lf 12013756563)) (node (lf 12282388643) (lf 125358687682646) (lf 12282388643) (lf 12282388643)) (node (lf 9003002017000365523092) (lf 1103512763743715396) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2039929)) (node (node (lf 102814874558611) (lf 1116994970222805032) (lf 102814874558611) (lf 102814874558611)) (node (lf 172627285393434) (lf 1103503963624030216) (lf 172627285393434) (lf 172627285393434)) (node (lf 9224371956933029675162) (lf 675616915288408076) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3277083))) (node (node (node (lf 1204359) (lf 3391829) (lf 1204359) (lf 1204359)) (node (lf 1026919682631049378) (lf 9150548929844295155764) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 14430036163) (lf 1130507970409906202) (lf 14430036163) (lf 14430036163)) (node (lf 16040911075) (lf 909809593470238742) (lf 16040911075) (lf 16040911075))) (node (node (lf 918828892453732493) (lf 116557292929064) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 97318390243469) (lf 9150539935839179931724) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449747535) (lf 1130525563401519142) (lf 7449747535) (lf 7449747535)) (node (lf 1974385) (lf 7010591501604692099110) (lf 1974385) (lf 1974385))) (node (node (lf 12147925125) (lf 9150503880653881835548) (lf 12147925125) (lf 12147925125)) (node (lf 9002857885867424759956) (lf 136354072559706) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 118211661586583) (lf 134704670638160) (lf 118211661586583) (lf 118211661586583)) (lf 1810621)) (node (node (lf 1279039888305635348) (lf 1080983764853276712) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12685058205) (lf 1103478675124649996) (lf 12685058205) (lf 12685058205)) (node (lf 53332690034775) (lf 972854491231813644) (lf 53332690034775) (lf 53332690034775)) (lf 3309863))) (node (node (node (lf 4630814725) (lf 3162463) (lf 4630814725) (lf 4630814725)) (node (lf 127005338427555) (lf 8412553067204515938358) (lf 127005338427555) (lf 127005338427555)) (node (lf 1777801) (lf 134702925594656) (lf 1777801) (lf 1777801)) (node (lf 1892581) (lf 7231862351899992031258) (lf 1892581) (lf 1892581))) (node (node (lf 1433735) (lf 1008908577555300363) (lf 1433735) (lf 1433735)) (node (lf 1433767) (lf 131955086458956) (lf 1433767) (lf 1433767)) (node (lf 12396644407632502292496) (lf 1103503966308384816) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2023669) (lf 8781623047872106397734) (lf 2023669) (lf 2023669))) (node (node (lf 100615985488019) (lf 8855446047466539712540) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802102669479) (lf 128658296356966) (lf 135802102669479) (lf 135802102669479)) (node (lf 1549291054346977364) (lf 738665108095631368) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 3547567)) (node (node (lf 2214846487) (lf 8855247897879028072492) (lf 2214846487) (lf 2214846487)) (node (lf 12819308721) (lf 1130534357749841932) (lf 12819308721) (lf 12819308721)) (node (lf 1008928926440472734) (lf 8781541968785162420236) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3391797))) (node (node (node (lf 581639) (lf 3391851) (lf 581639) (lf 581639)) (node (lf 31338833158153) (lf 8634058111277509328950) (lf 31338833158153) (lf 31338833158153)) (node (lf 129206509461699) (lf 1103483074781839396) (lf 129206509461699) (lf 129206509461699)) (node (lf 16040943843) (lf 909817289648668704) (lf 16040943843) (lf 16040943843))) (node (node (lf 5436219409) (lf 16107233392) (lf 5436219409) (lf 5436219409)) (node (lf 11879686289) (lf 8855473099850629562452) (lf 11879686289) (lf 11879686289)) (node (lf 14698569923) (lf 1103489673596534846) (lf 14698569923) (lf 14698569923)) (node (lf 2040053) (lf 7969903274725300846660) (lf 2040053) (lf 2040053))) (node (node (lf 972878684649324680) (lf 954862082686615592) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 31339772813353) (lf 1103473177297993736) (lf 31339772813353) (lf 31339772813353)) (node (lf 1843417) (lf 6051198665889813790732) (lf 1843417) (lf 1843417)) (lf 3244303)) (node (node (lf 1297054836638056464) (lf 9150566939844758159404) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 14161600707) (lf 1103500665894404116) (lf 14161600707) (lf 14161600707)) (node (lf 15101313244) (lf 6789140490831622602772) (lf 15101313244) (lf 15101313244)) (lf 3244351)))) (node (node (node (node (lf 155655) (lf 3375437) (lf 155655) (lf 155655)) (node (lf 55528894308389) (lf 8855274923874838855732) (lf 55528894308389) (lf 55528894308389)) (node (lf 14295801989) (lf 137998776270870) (lf 14295801989) (lf 14295801989)) (node (lf 1603336999258325028) (lf 6789149499130388987926) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 81000834017446539126980612) (lf 3449251) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055082509) (lf 8265105217603160948794) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793800333) (lf 1130507971215212582) (lf 121509793800333) (lf 121509793800333)) (node (lf 110620845065368920025317422) (lf 8191102056431446442020) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 46732801122323) (lf 7527082315773431414812) (lf 46732801122323) (lf 46732801122323)) (node (lf 6863008549520194945170) (lf 128657222615126) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 52232775720983) (lf 138001997496390) (lf 52232775720983) (lf 52232775720983)) (lf 1121531563521802424)) (node (node (lf 120409073901723) (lf 13690830888) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015911276699) (lf 1103463281961631756) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101305051) (lf 6789095450437302304780) (lf 15101305051) (lf 15101305051)) (lf 3522845))) (node (node (node (lf 1597587) (lf 3539285) (lf 1597587) (lf 1597587)) (node (lf 1026919682631049348) (lf 8412724202890844700724) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 15503909063) (lf 137999044706330) (lf 15503909063) (lf 15503909063)) (node (lf 16040911015) (lf 999881586957221910) (lf 16040911015) (lf 16040911015))) (node (node (lf 647185) (lf 126452897726504) (lf 647185) (lf 647185)) (node (lf 8707709976289488437388) (lf 8265123241897275113548) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6375989319) (lf 1130504673351368752) (lf 6375989319) (lf 6375989319)) (node (lf 16175194349) (lf 828753596270444582) (lf 16175194349) (lf 16175194349))) (node (node (lf 117110136348821) (lf 8412670146501176623132) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638441930791) (lf 9150621011627589025888) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804116066455) (lf 138004682096720) (lf 135804116066455) (lf 135804116066455)) (lf 925793)) (node (node (lf 121506572230805) (lf 1117015860944044072) (lf 121506572230805) (lf 121506572230805)) (node (lf 11732412989545260630046) (lf 1130507969470382092) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 105784551419033653416149022) (lf 7969732107153134878732) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3375405))) (node (node (node (lf 13221568645) (lf 3342687) (lf 13221568645) (lf 13221568645)) (node (lf 1035923583015338118) (lf 8486421108292781178934) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 50032947060803) (lf 138001997414432) (lf 50032947060803) (lf 50032947060803)) (node (lf 16712081637) (lf 792718202181648410) (lf 16712081637) (lf 16712081637))) (node (node (lf 1695919) (lf 1117009264881107028) (lf 1695919) (lf 1695919)) (node (lf 16040452263) (lf 8855401042256591503444) (lf 16040452263) (lf 16040452263)) (node (lf 12396716473473078755344) (lf 1130507972423172152) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 2007219) (lf 7969885249331675054128) (lf 2007219) (lf 2007219))) (node (node (lf 12416376981) (lf 125354795368476) (lf 12416376981) (lf 12416376981)) (node (lf 100617327796375) (lf 136355146301546) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564384981) (lf 6493992579054663139336) (lf 14564384981) (lf 14564384981)) (lf 3227913)) (node (node (lf 4228112411) (lf 9150404810258172526636) (lf 4228112411) (lf 4228112411)) (node (lf 12752191664) (lf 137998641659924) (lf 12752191664) (lf 12752191664)) (node (lf 6510338137) (lf 1071933684510752780) (lf 6510338137) (lf 6510338137)) (lf 3522869))) (node (node (node (lf 1630343) (lf 3539307) (lf 1630343) (lf 1630343)) (node (lf 10920724719606218129416) (lf 9150593966940080570422) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1053955576194228418) (lf 1103489671851704356) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 16175177963) (lf 828753594659684384) (lf 16175177963) (lf 16175177963))) (node (node (lf 96766755176584) (lf 16643981323) (lf 96766755176584) (lf 96766755176584)) (node (lf 1080961229026328720) (lf 9150666041026793046100) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 48933972369477) (lf 1130514569895690302) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121147495) (lf 909835981749305414) (lf 8121147495) (lf 8121147495))) (node (node (lf 50029859676187) (lf 1080962874132037672) (lf 50029859676187) (lf 50029859676187)) (node (lf 12416639157) (lf 1103483072902791176) (lf 12416639157) (lf 12416639157)) (node (lf 52232909840411) (lf 7010429357724455305228) (lf 52232909840411) (lf 52232909840411)) (lf 3195157)) (node (node (lf 1297089471455658000) (lf 123156845821996) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 8338874188302428700867) (lf 1130488178931875862) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7181475939) (lf 738671708118220820) (lf 7181475939) (lf 7181475939)) (lf 3547567)))) (node (node (node (node (lf 286739) (lf 3539277) (lf 286739) (lf 286739)) (node (lf 99517413499043) (lf 9150503893848021368884) (lf 99517413499043) (lf 99517413499043)) (node (lf 125908377182341) (lf 1130525562327777302) (lf 125908377182341) (lf 125908377182341)) (node (lf 9003074083391570215076) (lf 8191183113528157863958) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 112710479126669) (lf 3219847) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879686309) (lf 9150611983537613340730) (lf 11879686309) (lf 11879686309)) (node (lf 1062962225558880396) (lf 1130512369261789222) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507192090831) (lf 8191183121224739258404) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10182981046450943836164) (lf 98966515908636) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1387139475112869908) (lf 8412724223781565628506) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 65426780905495) (lf 1103512763877933126) (lf 65426780905495) (lf 65426780905495)) (lf 2056429)) (node (node (lf 981886983952629915) (lf 1080980466318344232) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1548475) (lf 1103466580496564236) (lf 1548475) (lf 1548475)) (node (lf 15101305045) (lf 7969687071156861091852) (lf 15101305045) (lf 15101305045)) (lf 3277089))) (node (node (node (lf 872488965) (lf 3277145) (lf 872488965) (lf 872488965)) (node (lf 56628003282983) (lf 8855464075059188760628) (lf 56628003282983) (lf 56628003282983)) (node (lf 1630405) (lf 134701180551200) (lf 1630405) (lf 1630405)) (node (lf 131407143526567) (lf 738675003700281370) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 647199) (lf 11543085067) (lf 647199) (lf 647199)) (node (lf 7449485359) (lf 123158993305676) (lf 7449485359) (lf 7449485359)) (node (lf 14966972619) (lf 1103490772168654896) (lf 14966972619) (lf 14966972619)) (node (lf 132507124990128) (lf 8191237165519779430438) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 10256777031044682629126) (lf 8265105201110486532124) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 93696104730989123407855654) (lf 9150666047623862812768) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076770979996205891734) (lf 1130534362850115672) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3195139)) (node (node (lf 846763051944411276) (lf 15435874344) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12819325103) (lf 1103492968776024076) (lf 12819325103) (lf 12819325103)) (node (lf 123710025195727) (lf 7305703363693911605260) (lf 123710025195727) (lf 123710025195727)) (lf 3522861))) (node (node (node (lf 11074183301) (lf 3424613) (lf 11074183301) (lf 11074183301)) (node (lf 26940786663461) (lf 9150539923744552026166) (lf 26940786663461) (lf 26940786663461)) (node (lf 99739700883462732043010058) (lf 134704670638112) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136355549855972) (lf 7453376403172240179226) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 2214731789) (lf 1026943867054456843) (lf 2214731789) (lf 2214731789)) (node (lf 11215841098488869093392) (lf 119860995244116) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6107619411) (lf 1130514569493037112) (lf 6107619411) (lf 6107619411)) (node (lf 2023603) (lf 1071953475720052784) (lf 2023603) (lf 2023603))) (node (node (lf 14564139159) (lf 131951865233436) (lf 14564139159) (lf 14564139159)) (node (lf 135801968320663) (lf 1103463281693196296) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101272279) (lf 6789149491433807593480) (lf 15101272279) (lf 15101272279)) (lf 3178765)) (node (node (lf 6375858207) (lf 112161729380396) (lf 6375858207) (lf 6375858207)) (node (lf 5033730115) (lf 1130494775867523092) (lf 5033730115) (lf 5033730115)) (node (lf 6510338081) (lf 6789095454835348815892) (lf 6510338081) (lf 6510338081)) (lf 3522871))) (node (node (node (lf 9740061023700435124228) (lf 3309935) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12550774947) (lf 125356540198966) (lf 12550774947) (lf 12550774947)) (node (lf 1679437) (lf 1130514568150859812) (lf 1679437) (lf 1679437)) (node (lf 16175177957) (lf 1071953475719790624) (lf 16175177957) (lf 16175177957))) (node (node (lf 1812127763) (lf 837755296490520604) (lf 1812127763) (lf 1812127763)) (node (lf 3557187619) (lf 9150566962934502342742) (lf 3557187619) (lf 3557187619)) (node (lf 1531272257522515988) (lf 1130525565012131902) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 7986798647) (lf 8191327255104513048646) (lf 7986798647) (lf 7986798647))) (node (node (lf 50031738740763) (lf 954863182198259752) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711622839) (lf 1103489669972656136) (lf 16711622839) (lf 16711622839)) (node (lf 122610379350219) (lf 666609716033650700) (lf 122610379350219) (lf 122610379350219)) (lf 3211543)) (node (node (lf 1351843) (lf 9150638997438796218412) (lf 1351843) (lf 1351843)) (node (lf 11953868503918561476612) (lf 1130493676490096662) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15772459235) (lf 6789149498030877360148) (lf 15772459235) (lf 15772459235)) (lf 3260741)))) (node (node (node (node (lf 1106053) (lf 3260753) (lf 1106053) (lf 1106053)) (node (lf 125906229502117) (lf 8486457135990288580660) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736546106338197510) (lf 1130493676758532122) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 65427854647335) (lf 7969876227838769135638) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 112711552966797) (lf 9060024331) (lf 112711552966797) (lf 112711552966797)) (node (lf 11611185293) (lf 128655343566906) (lf 11611185293) (lf 11611185293)) (node (lf 1695823) (lf 137999850012710) (lf 1695823) (lf 1695823)) (node (lf 8855513644349823500462) (lf 972867685371740196) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 117110136283283) (lf 8855274910680699322396) (lf 117110136283283) (lf 117110136283283)) (node (lf 99517816152213) (lf 125358956118106) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610110881943) (lf 1103500669518282826) (lf 122610110881943) (lf 122610110881943)) (lf 2007261)) (node (node (lf 18143888236565) (lf 1026938369496236072) (lf 18143888236565) (lf 18143888236565)) (node (lf 1548469) (lf 1103472078054785036) (lf 1548469) (lf 1548469)) (node (lf 14832803997) (lf 828739301008474124) (lf 14832803997) (lf 14832803997)) (lf 3309861))) (node (node (node (lf 1409392645) (lf 3440987) (lf 1409392645) (lf 1409392645)) (node (lf 88859811084653856798556166) (lf 128654940913716) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630345) (lf 134701985955872) (lf 1630345) (lf 1630345)) (node (lf 135805189808295) (lf 84667764310042) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1302673) (lf 1053941277911760948) (lf 1302673) (lf 1302673)) (node (lf 1450159) (lf 126457528238156) (lf 1450159) (lf 1450159)) (node (lf 16040845519) (lf 134701986218032) (lf 16040845519) (lf 16040845519)) (node (lf 811091) (lf 8191264187117543702566) (lf 811091) (lf 811091))) (node (node (lf 14429642899) (lf 9150566931048665137180) (lf 14429642899) (lf 14429642899)) (node (lf 101717107957911) (lf 128658162139236) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287348821) (lf 8190984947447971807240) (lf 53332287348821) (lf 53332287348821)) (lf 3260675)) (node (node (lf 8117414155484147122316) (lf 6715425585324827770924) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 105015911309487) (lf 1103500665357533196) (lf 105015911309487) (lf 105015911309487)) (node (lf 1008928926708973774) (lf 7453313345080875483148) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3260721))) (node (node (node (lf 1105927) (lf 3359079) (lf 1105927) (lf 1105927)) (node (lf 26940786663433) (lf 8486466144289054965814) (lf 26940786663433) (lf 26940786663433)) (node (lf 129206509478091) (lf 1103473179177041956) (lf 129206509478091) (lf 129206509478091)) (node (lf 199018786078794) (lf 747687700647411744) (lf 199018786078794) (lf 199018786078794))) (node (node (lf 3288473609) (lf 15435874315) (lf 3288473609) (lf 3288473609)) (node (lf 11216124826914660876304) (lf 9150593983432754987092) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14295916691) (lf 1103503966845255736) (lf 14295916691) (lf 14295916691)) (node (lf 1859795) (lf 8191264197013148352568) (lf 1859795) (lf 1859795))) (node (node (lf 14564139145) (lf 1080958476085461032) (lf 14564139145) (lf 14564139145)) (node (lf 9076626847213796245654) (lf 134699301470216) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136904298930389) (lf 8191327221019652587528) (lf 136904298930389) (lf 136904298930389)) (lf 3293453)) (node (node (lf 12819095703) (lf 9150539918246993887276) (lf 12819095703) (lf 12819095703)) (node (lf 13624713411) (lf 1130507970007253012) (lf 13624713411) (lf 13624713411)) (node (lf 6510223393) (lf 828743699054985236) (lf 6510223393) (lf 6510223393)) (lf 3473723))) (node (node (node (lf 1187977) (lf 3391859) (lf 1187977) (lf 1187977)) (node (lf 15772115119) (lf 128655075131446) (lf 15772115119) (lf 15772115119)) (node (lf 44535388872717) (lf 1103503965503078436) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676909) (lf 108857020432416) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161191059) (lf 1026906483658653724) (lf 14161191059) (lf 14161191059)) (node (lf 12550840499) (lf 8855446079352376918102) (lf 12550840499) (lf 12550840499)) (node (lf 121510330671253) (lf 134703328395332) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130743) (lf 8781623067663315697738) (lf 16712130743) (lf 16712130743))) (node (node (lf 85232590957989897410068490) (lf 1080963973643681832) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 2039993) (lf 1130514566271811592) (lf 2039993) (lf 2039993)) (node (lf 122610245066907) (lf 675616912067182604) (lf 122610245066907) (lf 122610245066907)) (lf 3326231)) (node (node (lf 12013854883) (lf 7527091336166825705524) (lf 12013854883) (lf 12013854883)) (node (lf 14295802051) (lf 1103483073842315286) (lf 14295802051) (lf 14295802051)) (node (lf 15504007363) (lf 693636811356061718) (lf 15504007363) (lf 15504007363)) (lf 3227975))))) (node (node (node (node (node (lf 155653) (lf 3195211) (lf 155653) (lf 155653)) (node (lf 55528894275619) (lf 8855256909476329340980) (lf 55528894275619) (lf 55528894275619)) (node (lf 15369609413) (lf 1130512368188047382) (lf 15369609413) (lf 15369609413)) (node (lf 195719848542276) (lf 999881586956828694) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 42334217805837) (lf 3252619) (lf 42334217805837) (lf 42334217805837)) (node (lf 128655344107682) (lf 112162668904506) (lf 128655344107682) (lf 128655344107682)) (node (lf 112713566560397) (lf 1130500274633703462) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856929871) (lf 6494001601647080685604) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14161240211) (lf 8412490002516081475612) (lf 14161240211) (lf 14161240211)) (node (lf 12282388627) (lf 9150621006130030886998) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834291348) (lf 1130534361507938372) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 8121147481)) (node (node (lf 120407060603027) (lf 12482723880) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819341499) (lf 1130525561388253192) (lf 12819341499) (lf 12819341499)) (node (lf 9224371956933029609626) (lf 8191029985643268849676) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3326235))) (node (node (node (lf 1335431) (lf 3424597) (lf 1335431) (lf 1335431)) (node (lf 1026915284114751620) (lf 117659824472116) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15503777987) (lf 1103489671180615706) (lf 15503777987) (lf 15503777987)) (node (lf 15504007335) (lf 7969903249436533407766) (lf 15504007335) (lf 15504007335))) (node (node (lf 918828892453707908) (lf 117656804573224) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 130304007577765) (lf 116561923440716) (lf 130304007577765) (lf 130304007577765)) (node (lf 5302214727) (lf 1103512761730449446) (lf 5302214727) (lf 5302214727)) (node (lf 7584211025) (lf 7231952430489609371686) (lf 7584211025) (lf 7584211025))) (node (node (lf 14295408773) (lf 112160655638556) (lf 14295408773) (lf 14295408773)) (node (lf 9002857884217955877012) (lf 9150612004428334268512) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804653068487) (lf 134705073340496) (lf 135804653068487) (lf 135804653068487)) (lf 1126034063100707004)) (node (node (lf 1279038238836817932) (lf 14630469672) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12684992669) (lf 1103483073171226636) (lf 12684992669) (lf 12684992669)) (node (lf 53332690001951) (lf 1071933684510359564) (lf 53332690001951) (lf 53332690001951)) (lf 3326247))) (node (node (node (lf 9463472261) (lf 3244383) (lf 9463472261) (lf 9463472261)) (node (lf 127005875298467) (lf 8855274924974350483510) (lf 127005875298467) (lf 127005875298467)) (node (lf 118760544960648) (lf 138001460477984) (lf 118760544960648) (lf 118760544960648)) (node (lf 16712081639) (lf 6789149501329412243482) (lf 16712081639) (lf 16712081639))) (node (node (lf 1695879) (lf 12482723851) (lf 1695879) (lf 1695879)) (node (lf 1564847) (lf 136353133035596) (lf 1564847) (lf 1564847)) (node (lf 12396716465226540220432) (lf 1130525564072607792) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2056437) (lf 8781650069469870669862) (lf 2056437) (lf 2056437))) (node (node (lf 118209782145171) (lf 9150593952646429409308) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802102669463) (lf 131956831289446) (lf 135802102669463) (lf 135802102669463)) (node (lf 1549304248956297302) (lf 747672307484590088) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 3383707)) (node (node (lf 4228128799) (lf 9150395803058917769260) (lf 4228128799) (lf 4228128799)) (node (lf 104466222612656) (lf 1130485979774369812) (lf 104466222612656) (lf 104466222612656)) (node (lf 1004422578034032798) (lf 7969903243938975268876) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3424565))) (node (node (node (lf 1122439) (lf 3441003) (lf 1122439) (lf 1122439)) (node (lf 31339370061833) (lf 8855419040162426601526) (lf 31339370061833) (lf 31339370061833)) (node (lf 129207314800843) (lf 1130504672546062372) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943819) (lf 972867685371379744) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731940489) (lf 16107044875) (lf 9731940489) (lf 9731940489)) (node (lf 16174686381) (lf 9150621005030519259220) (lf 16174686381) (lf 16174686381)) (node (lf 14698569875) (lf 1130511271360757822) (lf 14698569875) (lf 14698569875)) (node (lf 2007269) (lf 972885277557784644) (lf 2007269) (lf 2007269))) (node (node (lf 118759605059720) (lf 963869282075574312) (lf 118759605059720) (lf 118759605059720)) (node (lf 66524279136309) (lf 1130494775062216712) (lf 66524279136309) (lf 66524279136309)) (node (lf 16711950553) (lf 6124985642184786214924) (lf 16711950553) (lf 16711950553)) (lf 3260687)) (node (node (lf 10625756950164884652048) (lf 119858310889516) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15235342531) (lf 1103503964429336596) (lf 15235342531) (lf 15235342531)) (node (lf 15101313240) (lf 7231862348601457147924) (lf 15101313240) (lf 15101313240)) (lf 3277119)))) (node (node (node (node (lf 155659) (lf 3440973) (lf 155659) (lf 155659)) (node (lf 55528894341157) (lf 9150422829054728552500) (lf 55528894341157) (lf 55528894341157)) (node (lf 15369543813) (lf 1103500666028621846) (lf 15369543813) (lf 15369543813)) (node (lf 195719848296484) (lf 7305703369191469744150) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 81000834017453136398098442) (lf 3473785) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 164929965760548) (lf 117660227125306) (lf 164929965760548) (lf 164929965760548)) (node (lf 130305886822541) (lf 1103489671985922086) (lf 130305886822541) (lf 130305886822541)) (node (lf 13503521126143398363182) (lf 6789194542823244169252) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 46732801187861) (lf 8264952078723155656732) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482805) (lf 9150666042126304673878) (lf 1482805) (lf 1482805)) (node (lf 48934106488855) (lf 1103500669249847366) (lf 48934106488855) (lf 48934106488855)) (lf 2056427)) (node (node (lf 120409073868947) (lf 963886874261880872) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819325083) (lf 1130484879725854732) (lf 12819325083) (lf 12819325083)) (node (lf 14832853205) (lf 7305604284502109274124) (lf 14832853205) (lf 14832853205)) (lf 3178785))) (node (node (node (lf 1597603) (lf 3178841) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 8486511179185817124916) (lf 1368103) (lf 1368103)) (node (lf 127008023044291) (lf 1130522264061280282) (lf 127008023044291) (lf 127008023044291)) (node (lf 16577781927) (lf 1071939182068891670) (lf 16577781927) (lf 16577781927))) (node (node (lf 385035) (lf 126450682626059) (lf 385035) (lf 385035)) (node (lf 1433647) (lf 119860458373196) (lf 1433647) (lf 1433647)) (node (lf 7449731143) (lf 1103486374122078256) (lf 7449731143) (lf 7449731143)) (node (lf 132507192107185) (lf 7969822193439333613606) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7822230220957683957892) (lf 8855392004271011168284) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 31339772698647) (lf 126458870415456) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061571270) (lf 1103503968992739416) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 211114286514272)) (node (node (lf 103914386186381) (lf 15033172008) (lf 103914386186381) (lf 103914386186381)) (node (lf 1432179320012849182) (lf 1103489670241091596) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 12913153249393756454942) (lf 6789149493632830849036) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3391789))) (node (node (node (lf 10000375941) (lf 3514795) (lf 10000375941) (lf 10000375941)) (node (lf 1035927981061849222) (lf 112162400469046) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 58829040083011) (lf 138002265882656) (lf 58829040083011) (lf 58829040083011)) (node (lf 1974501) (lf 7969786158045244817434) (lf 1974501) (lf 1974501))) (node (node (lf 927837191354318982) (lf 1035945571099918422) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 16040583343) (lf 9150548947436481200212) (lf 16040583343) (lf 16040583343)) (node (lf 1728595) (lf 1103489673193881656) (lf 1728595) (lf 1728595)) (node (lf 2056439) (lf 8191246178216592326704) (lf 2056439) (lf 2056439))) (node (node (lf 14563860629) (lf 126454307012636) (lf 14563860629) (lf 14563860629)) (node (lf 105015642742935) (lf 136355548954736) (lf 105015642742935) (lf 105015642742935)) (node (lf 136903762043093) (lf 6789140484234552836104) (lf 136903762043093) (lf 136903762043093)) (lf 3260681)) (node (node (lf 6375596059) (lf 100067101294636) (lf 6375596059) (lf 6375596059)) (node (lf 12617973936) (lf 1103472078591655956) (lf 12617973936) (lf 12617973936)) (node (lf 53332690018337) (lf 8781623033578455236620) (lf 53332690018337) (lf 53332690018337)) (lf 3359031))) (node (node (node (lf 1122313) (lf 3162479) (lf 1122313) (lf 1122313)) (node (lf 11745468579) (lf 123157516910646) (lf 11745468579) (lf 11745468579)) (node (lf 1053962173398221003) (lf 1103490771363348516) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 15906726117) (lf 91264834125856) (lf 15906726117) (lf 15906726117))) (node (node (lf 1204243) (lf 774704900767809564) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 131955623329876) (lf 1466419) (lf 1466419)) (node (lf 46734814781461) (lf 134702925742142) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147479) (lf 8781560015069509140550) (lf 8121147479) (lf 8121147479))) (node (node (lf 50029725442067) (lf 1116991671687872552) (lf 50029725442067) (lf 50029725442067)) (node (lf 12416639157) (lf 1130504670667014152) (lf 12416639157) (lf 12416639157)) (node (lf 1558297154224275530) (lf 7231790286609372577804) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3227925)) (node (node (lf 1335331) (lf 8855464070661142249516) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 134700240994326) (lf 1613893) (lf 1613893)) (node (lf 7181492323) (lf 7969732111551181389844) (lf 7181492323) (lf 7181492323)) (lf 3178821)))) (node (node (node (node (lf 548883) (lf 3178833) (lf 548883) (lf 548883)) (node (lf 125905692565667) (lf 112162266251316) (lf 125905692565667) (lf 125905692565667)) (node (lf 8412670172895966150788) (lf 1130534358420930582) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892455) (lf 7305793441184017317910) (lf 1892455) (lf 1892455))) (node (node (lf 112711552868493) (lf 3416479) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879686285) (lf 125356808634426) (lf 11879686285) (lf 11879686285)) (node (lf 1062970472097464460) (lf 1103492970520854566) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507192090799) (lf 7453367401470543560740) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10537312403) (lf 8855256896282189807644) (lf 10537312403) (lf 10537312403)) (node (lf 11363446580124630417428) (lf 8855446081551400173658) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 122610110882003) (lf 1130534361642156102) (lf 122610110882003) (lf 122610110882003)) (lf 2056413)) (node (node (lf 981886983818403986) (lf 1117009263874179112) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12685107381) (lf 1130488178260787212) (lf 12685107381) (lf 12685107381)) (node (lf 15101305037) (lf 8781343810401557757964) (lf 15101305037) (lf 15101305037)) (lf 3293473))) (node (node (node (lf 1409359877) (lf 3342681) (lf 1409359877) (lf 1409359877)) (node (lf 56628540153895) (lf 9150611980239078457396) (lf 56628540153895) (lf 56628540153895)) (node (lf 13356277897) (lf 137999715434528) (lf 13356277897) (lf 13356277897)) (node (lf 127008828350631) (lf 747682203089240090) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 647215) (lf 954862086109429812) (lf 647215) (lf 647215)) (node (lf 4228243495) (lf 9150611993433217990732) (lf 4228243495) (lf 4228243495)) (node (lf 16040714443) (lf 1130512369932877872) (lf 16040714443) (lf 16040714443)) (node (lf 974947) (lf 8781532975879558823974) (lf 974947) (lf 974947))) (node (node (lf 10256777044239291965446) (lf 9150548916650155622428) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 93696104730989123407855638) (lf 131956428636256) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061472918) (lf 1130534363252768862) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3219847)) (node (node (lf 990878240020267148) (lf 15704342568) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12819325087) (lf 1130514566540247052) (lf 12819325087) (lf 12819325087)) (node (lf 123710025162959) (lf 792710505600253964) (lf 123710025162959) (lf 123710025162959)) (lf 3178801))) (node (node (node (lf 13221666949) (lf 3457381) (lf 13221666949) (lf 13221666949)) (node (lf 31338833174565) (lf 116560447045686) (lf 31338833174565) (lf 31338833174565)) (node (lf 99740291179273090748661770) (lf 134705073340448) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1925227) (lf 8781541976481743814682) (lf 1925227) (lf 1925227))) (node (node (lf 3288473613) (lf 1053965465221333003) (lf 3288473613) (lf 3288473613)) (node (lf 91882494582086001678942224) (lf 8412724220483030745172) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14430150867) (lf 134702523088952) (lf 14430150867) (lf 14430150867)) (node (lf 2056419) (lf 8191327243009885143088) (lf 2056419) (lf 2056419))) (node (node (lf 12416360585) (lf 136349911810076) (lf 12416360585) (lf 12416360585)) (node (lf 7010591510958326464662) (lf 1103464381204840456) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777879) (lf 6789194527430081380360) (lf 1777879) (lf 1777879)) (lf 3195149)) (node (node (lf 10671579287) (lf 8412670155297269645356) (lf 10671579287) (lf 10671579287)) (node (lf 5033746499) (lf 1103478675661520916) (lf 5033746499) (lf 5033746499)) (node (lf 6510288977) (lf 7969687075554907602964) (lf 6510288977) (lf 6510288977)) (lf 3359035))) (node (node (node (lf 1188972292462395396) (lf 3342703) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 15772000419) (lf 8634112154473037873206) (lf 15772000419) (lf 15772000419)) (node (lf 44535388921925) (lf 134701180911652) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175177933) (lf 909834881834975264) (lf 16175177933) (lf 16175177933))) (node (node (lf 10134659219) (lf 918820090991149084) (lf 10134659219) (lf 10134659219)) (node (lf 3959873587) (lf 119861129461846) (lf 3959873587) (lf 3959873587)) (node (lf 1531270608053633044) (lf 1130534361105285182) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 7986667575) (lf 8781623065464292442182) (lf 7986667575) (lf 7986667575))) (node (node (lf 50031738707987) (lf 963870381587218472) (lf 50031738707987) (lf 50031738707987)) (node (lf 1515701) (lf 1103490769484300296) (lf 1515701) (lf 1515701)) (node (lf 122610379350171) (lf 7969660049559096819724) (lf 122610379350171) (lf 122610379350171)) (lf 3227927)) (node (node (lf 12013838499) (lf 128654404042796) (lf 12013838499) (lf 12013838499)) (node (lf 11953940561512599404548) (lf 1130494776001740822) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15369789635) (lf 8191237155624174780436) (lf 15369789635) (lf 15369789635)) (lf 3342661)))) (node (node (node (node (lf 1204357) (lf 3293521) (lf 1204357) (lf 1204357)) (node (lf 125905692565637) (lf 9150539922645040398388) (lf 125905692565637) (lf 125905692565637)) (node (lf 12027736550504854511622) (lf 1130494776270176282) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 13208400242012121219142) (lf 7453376400973216923670) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 774704907479523460) (lf 819740903148535836) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 15906218149) (lf 131953878499386) (lf 15906218149) (lf 15906218149)) (node (lf 5436465227) (lf 1103500667102363686) (lf 5436465227) (lf 5436465227)) (node (lf 1080995317913600174) (lf 999889283538616356) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 10537312389) (lf 102265050841116) (lf 10537312389) (lf 10537312389)) (node (lf 101716973625493) (lf 126458467762266) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441649815) (lf 1130525565817438282) (lf 119311441649815) (lf 119311441649815)) (lf 2007229)) (node (node (lf 18143888236557) (lf 1117010363385823272) (lf 18143888236557) (lf 18143888236557)) (node (lf 1548461) (lf 1130493675819008012) (lf 1548461) (lf 1548461)) (node (lf 14832738461) (lf 882782497342226444) (lf 14832738461) (lf 14832738461)) (lf 3162407))) (node (node (node (lf 2483134469) (lf 3473755) (lf 2483134469) (lf 2483134469)) (node (lf 88859811120682653817520134) (lf 9150666023434607001652) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1777861) (lf 138000520839200) (lf 1777861) (lf 1777861)) (node (lf 9076870067985174806694) (lf 972862187813208090) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1433745) (lf 12080021515) (lf 1433745) (lf 1433745)) (node (lf 11879702695) (lf 9150639015030982262860) (lf 11879702695) (lf 11879702695)) (node (lf 1071978770998051014) (lf 138000521101360) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 811059) (lf 8781559997477323096102) (lf 811059) (lf 811059))) (node (node (lf 12282224791) (lf 119857237147676) (lf 12282224791) (lf 12282224791)) (node (lf 105015777091751) (lf 9150666049822886068324) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426882133) (lf 6051198663690790535176) (lf 66526426882133) (lf 66526426882133)) (lf 3285391)) (node (node (lf 990895282651824268) (lf 7527082324569524437036) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 105015911309471) (lf 1103503963892465676) (lf 105015911309471) (lf 105015911309471)) (node (lf 8265145767599913156766) (lf 8191183108030599725068) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3309873))) (node (node (node (lf 73735) (lf 3408231) (lf 73735) (lf 73735)) (node (lf 31338833174537) (lf 9150548930943806783542) (lf 31338833174537) (lf 31338833174537)) (node (lf 120410282221763) (lf 1130494776941264932) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906726115) (lf 792723697592205344) (lf 15906726115) (lf 15906726115))) (node (node (lf 5435957257) (lf 15704342535) (lf 5435957257) (lf 5435957257)) (node (lf 11879702701) (lf 123159530176596) (lf 11879702701) (lf 11879702701)) (node (lf 14698602707) (lf 1130525564609478712) (lf 14698602707) (lf 14698602707)) (node (lf 1859763) (lf 8191327247407931654200) (lf 1859763) (lf 1859763))) (node (node (lf 101165137297544) (lf 1116987273641295912) (lf 101165137297544) (lf 101165137297544)) (node (lf 9076653869361651826838) (lf 137997836353544) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101272277) (lf 5534689831825006821388) (lf 15101272277) (lf 15101272277)) (lf 3326221)) (node (node (lf 14966579351) (lf 116559775957036) (lf 14966579351) (lf 14966579351)) (node (lf 14161584323) (lf 1103489670777962516) (lf 14161584323) (lf 14161584323)) (node (lf 123710025212121) (lf 972858889278324756) (lf 123710025212121) (lf 123710025212121)) (lf 3506491))) (node (node (node (lf 106507) (lf 3424627) (lf 106507) (lf 106507)) (node (lf 15772115107) (lf 131953610063926) (lf 15772115107) (lf 15772115107)) (node (lf 1495239061920104516) (lf 1130525563267301412) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 15906480301) (lf 111056043720736) (lf 15906480301) (lf 15906480301))) (node (node (lf 10403111059) (lf 1080949679992406044) (lf 10403111059) (lf 10403111059)) (node (lf 12148170915) (lf 9150593984532266614870) (lf 12148170915) (lf 12148170915)) (node (lf 9003002018649834406084) (lf 1103500669115629636) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577781975) (lf 999917870841004112) (lf 16577781975) (lf 16577781975))) (node (node (lf 87421711769747) (lf 1116992771199516712) (lf 87421711769747) (lf 87421711769747)) (node (lf 1531963) (lf 134699301863432) (lf 1531963) (lf 1531963)) (node (lf 122610245001371) (lf 7231799293808627335180) (lf 122610245001371) (lf 122610245001371)) (lf 3162395)) (node (node (lf 15235080355) (lf 7822239241346715402292) (lf 15235080355) (lf 15235080355)) (node (lf 15369543875) (lf 1130504671606538262) (lf 15369543875) (lf 15369543875)) (node (lf 15504007331) (lf 8781343815899115896854) (lf 15504007331) (lf 15504007331)) (lf 3260743))))) (node (node (node (node (node (lf 286725) (lf 3244363) (lf 286725) (lf 286725)) (node (lf 29140078370853) (lf 9150404814656219037748) (lf 29140078370853) (lf 29140078370853)) (node (lf 13758931077) (lf 1130514567211335702) (lf 13758931077) (lf 13758931077)) (node (lf 195719848542244) (lf 1071939182068498454) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 80999653353768227677749252) (lf 3375481) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 128655344124066) (lf 8855392020763685584954) (lf 128655344124066) (lf 128655344124066)) (node (lf 121509793849485) (lf 1103483074916057126) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129856897103) (lf 6789149506826970382372) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 7748434236364146507923) (lf 9150359765465805717532) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824099) (lf 126458199326806) (lf 12550824099) (lf 12550824099)) (node (lf 1761367) (lf 1130514570432561222) (lf 1761367) (lf 1761367)) (lf 1693419988264353848)) (node (node (lf 120409073885339) (lf 1008918473160097832) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685107355) (lf 1103512759717183496) (lf 12685107355) (lf 12685107355)) (node (lf 9224362949183415074970) (lf 6051225687487578062860) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3473693))) (node (node (node (lf 1597575) (lf 3473749) (lf 1597575) (lf 1597575)) (node (lf 1026919682161262724) (lf 9150566944242804670516) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14430101703) (lf 1130512368456482842) (lf 14430101703) (lf 14430101703)) (node (lf 16577847527) (lf 8191264178321450680342) (lf 16577847527) (lf 16577847527))) (node (node (lf 253969) (lf 123154362794024) (lf 253969) (lf 253969)) (node (lf 103915728511117) (lf 8043744298613848326220) (lf 103915728511117) (lf 103915728511117)) (node (lf 6375989323) (lf 1130534359494672422) (lf 6375989323) (lf 6375989323)) (node (lf 7584210993) (lf 7305739406784581795878) (lf 7584210993) (lf 7584210993))) (node (node (lf 14295670933) (lf 7896161312436369653788) (lf 14295670933) (lf 14295670933)) (node (lf 9002857885867424645268) (lf 125359358771296) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122609976533143) (lf 138003608223824) (lf 122609976533143) (lf 122609976533143)) (lf 991345)) (node (node (lf 1279039888305586188) (lf 1026943867054456872) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1564735) (lf 1130504670935449612) (lf 1564735) (lf 1564735)) (node (lf 52232909938767) (lf 6125057699778824273932) (lf 52232909938767) (lf 52232909938767)) (lf 3408169))) (node (node (node (lf 10000343173) (lf 3277151) (lf 10000343173) (lf 10000343173)) (node (lf 127005875364007) (lf 9150422830154240180278) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663051) (lf 134703328296992) (lf 1663051) (lf 1663051)) (node (lf 1974503) (lf 8191102050933888303130) (lf 1974503) (lf 1974503))) (node (node (lf 1433759) (lf 963886874261880839) (lf 1433759) (lf 1433759)) (node (lf 1958063) (lf 8265105231896812109908) (lf 1958063) (lf 1958063)) (node (lf 101553901350691461298487312) (lf 1103512762401538096) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2007267) (lf 8191237171017337569328) (lf 2007267) (lf 2007267))) (node (node (lf 7896026205551422750854) (lf 123155772080156) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015642841255) (lf 136354877866086) (lf 105015642841255) (lf 105015642841255)) (node (lf 1549304248956297300) (lf 792708304429383688) (lf 1549304248956297300) (lf 1549304248956297300)) (lf 3178761)) (node (node (lf 6375612447) (lf 98967589650476) (lf 6375612447) (lf 6375612447)) (node (lf 12752224440) (lf 1130488178797658132) (lf 12752224440) (lf 12752224440)) (node (lf 1843297) (lf 972854491232206860) (lf 1843297) (lf 1843297)) (lf 3473717))) (node (node (node (lf 1237127) (lf 3457387) (lf 1237127) (lf 1237127)) (node (lf 10920724719606218145828) (lf 119858981978166) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 129207314768067) (lf 1103486373316771876) (lf 129207314768067) (lf 129207314768067)) (node (lf 15772442827) (lf 999889283538255904) (lf 15772442827) (lf 15772442827))) (node (node (lf 11879456909) (lf 16643981319) (lf 11879456909) (lf 11879456909)) (node (lf 132503030833297) (lf 126458065109076) (lf 132503030833297) (lf 132503030833297)) (node (lf 8043744303020015894674) (lf 1103490773108179006) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007253) (lf 1071964470836330564) (lf 2007253) (lf 2007253))) (node (node (lf 118759605043336) (lf 1008905279020367912) (lf 118759605043336) (lf 118759605043336)) (node (lf 66524279136297) (lf 1103478674856214536) (lf 66524279136297) (lf 66524279136297)) (node (lf 2040025) (lf 6493920523659648335884) (lf 2040025) (lf 2040025)) (lf 3293455)) (node (node (lf 10625756950164884652048) (lf 8412724198492798189612) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14161633475) (lf 1130525562193559572) (lf 14161633475) (lf 14161633475)) (node (lf 15101296856) (lf 7305649324896429572116) (lf 15101296856) (lf 15101296856)) (lf 3309887)))) (node (node (node (node (lf 286731) (lf 3457357) (lf 286731) (lf 286731)) (node (lf 88253503491431971867082756) (lf 102266661453876) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125908377247941) (lf 1130522263792844822) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676901) (lf 792716003158392854) (lf 15906676901) (lf 15906676901))) (node (node (lf 81000834017453136196747268) (lf 3539321) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 164929764360204) (lf 9150566947541339553850) (lf 164929764360204) (lf 164929764360204)) (node (lf 1062970472097464516) (lf 1130511269750145062) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13503516619794991923246) (lf 7453277329477995986980) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 46732801122309) (lf 8412526031313100505116) (lf 46732801122309) (lf 46732801122309)) (node (lf 31339638464533) (lf 131955757547606) (lf 31339638464533) (lf 31339638464533)) (node (lf 47834326425623) (lf 1103503967784779846) (lf 47834326425623) (lf 47834326425623)) (lf 2056411)) (node (node (lf 837756402579759250) (lf 1008922871206674472) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12550824091) (lf 1103464381473275916) (lf 12550824091) (lf 12550824091)) (node (lf 14832853197) (lf 7453178237092054122508) (lf 14832853197) (lf 14832853197)) (lf 3211553))) (node (node (node (lf 873787397950718084) (lf 3211609) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 30239321546787) (lf 9150593965840568942644) (lf 30239321546787) (lf 30239321546787)) (node (lf 8486466157489704943750) (lf 1130525562596212762) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15503777959) (lf 8191327228716233981974) (lf 15503777959) (lf 15503777959))) (node (node (lf 385031) (lf 131950455947304) (lf 385031) (lf 385031)) (node (lf 3288719399) (lf 8855446073854818779212) (lf 3288719399) (lf 3288719399)) (node (lf 7449862223) (lf 1130507971886301232) (lf 7449862223) (lf 7449862223)) (node (lf 16175194289) (lf 8191183122324250886182) (lf 16175194289) (lf 16175194289))) (node (node (lf 1237015) (lf 9150539909450900865052) (lf 1237015) (lf 1237015)) (node (lf 34638307581975) (lf 8855491120846208843872) (lf 34638307581975) (lf 34638307581975)) (node (lf 8191327264458147414166) (lf 1130525566756962392) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3162371)) (node (node (lf 121506572230797) (lf 1117018059967332392) (lf 121506572230797) (lf 121506572230797)) (node (lf 1432179319744348190) (lf 1103490769752735756) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 12913153249393488019486) (lf 7453232280287582666764) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3440941))) (node (node (node (lf 11074117765) (lf 3375461) (lf 11074117765) (lf 11074117765)) (node (lf 1035927981531652230) (lf 8265096208204882935862) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 58829979623499) (lf 16442327072) (lf 58829979623499) (lf 58829979623499)) (node (lf 2040037) (lf 7305793443383040573466) (lf 2040037) (lf 2040037))) (node (node (lf 1187857) (lf 14362402902) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 117661971955796) (lf 1450033) (lf 1450033)) (node (lf 5839167571) (lf 1103490772705525816) (lf 5839167571) (lf 5839167571)) (node (lf 2023651) (lf 8781541988576371720240) (lf 2023651) (lf 2023651))) (node (node (lf 12416376969) (lf 9150638988642703196188) (lf 12416376969) (lf 12416376969)) (node (lf 135802505322663) (lf 1103458883646619656) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564384981) (lf 7453223270889304653832) (lf 14564384981) (lf 14564384981)) (lf 3293449)) (node (node (lf 4228112407) (lf 9150422824656682041388) (lf 4228112407) (lf 4228112407)) (node (lf 1597507) (lf 1130493676355878932) (lf 1597507) (lf 1597507)) (node (lf 6510338129) (lf 6051225691885624573972) (lf 6510338129) (lf 6510338129)) (lf 3408183))) (node (node (node (lf 9740061023700435124228) (lf 3244399) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12550791341) (lf 8486529194683838267446) (lf 12550791341) (lf 12550791341)) (node (lf 1053962173263995074) (lf 1130512369127571492) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 15906726093) (lf 1071947978161569824) (lf 15906726093) (lf 15906726093))) (node (node (lf 1543675923) (lf 810733698323644444) (lf 1543675923) (lf 1543675923)) (node (lf 3691421747) (lf 136353669906516) (lf 3691421747) (lf 3691421747)) (node (lf 48933972254741) (lf 138001460625470) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147447) (lf 999907975236288582) (lf 8121147447) (lf 8121147447))) (node (node (lf 50031738724379) (lf 12080021544) (lf 50031738724379) (lf 50031738724379)) (node (lf 1515703) (lf 1103486371437723656) (lf 1515703) (lf 1515703)) (node (lf 1558297154224275482) (lf 7305577262904345001996) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3277077)) (node (node (lf 2617548835) (lf 9150611975841031946284) (lf 2617548835) (lf 2617548835)) (node (lf 55531042086981) (lf 137998775877654) (lf 55531042086981) (lf 55531042086981)) (node (lf 6913024035) (lf 8781388850795878055956) (lf 6913024035) (lf 6913024035)) (lf 3195205)))) (node (node (node (node (lf 548899) (lf 3211601) (lf 548899) (lf 548899)) (node (lf 125906229436579) (lf 7896161325630509187124) (lf 125906229436579) (lf 125906229436579)) (node (lf 1630279) (lf 134700509429786) (lf 1630279) (lf 1630279)) (node (lf 56631493189671) (lf 7453367393773962166294) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 95118293049477) (lf 3383707) (lf 95118293049477) (lf 95118293049477)) (node (lf 15906250925) (lf 126456320278586) (lf 15906250925) (lf 15906250925)) (node (lf 8707854107422429315212) (lf 1130514568285077542) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1080995317913796814) (lf 882795692287361060) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 12147925139) (lf 9150404801462079504412) (lf 12147925139) (lf 12147925139)) (node (lf 1387137825643986964) (lf 123159932829786) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610110881991) (lf 134703731048522) (lf 122610110881991) (lf 122610110881991)) (lf 2056381)) (node (node (lf 981886983952621714) (lf 14227767336) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12685107373) (lf 134699569905676) (lf 12685107373) (lf 12685107373)) (node (lf 15101304989) (lf 738667307118886924) (lf 15101304989) (lf 15101304989)) (lf 3326241))) (node (node (node (lf 2483101701) (lf 3359067) (lf 2483101701) (lf 2483101701)) (node (lf 56628540203047) (lf 125356405981236) (lf 56628540203047) (lf 56628540203047)) (node (lf 1777863) (lf 134701314785312) (lf 1777863) (lf 1777863)) (node (lf 135805726941383) (lf 792718200034033690) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 81605370723245044590002182) (lf 963869285364187188) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468967) (lf 125358016593996) (lf 7449468967) (lf 7449468967)) (node (lf 14966972615) (lf 1103492971191943216) (lf 14966972615) (lf 14966972615)) (node (lf 974931) (lf 8191246172719034187814) (lf 974931) (lf 974931))) (node (node (lf 84023517546408279781031942) (lf 117658213859356) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 93696104703966975552176150) (lf 136354475212896) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076798001593970114710) (lf 5460866824533992112136) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3227907)) (node (node (lf 990895282651873428) (lf 16107044904) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12819292335) (lf 134699570298892) (lf 12819292335) (lf 12819292335)) (node (lf 123710025162911) (lf 8191147079233580695564) (lf 123710025162911) (lf 123710025162911)) (lf 3211569))) (node (node (node (lf 13221798021) (lf 3506533) (lf 13221798021) (lf 13221798021)) (node (lf 22542605918217) (lf 8265105215404137693238) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291233317385788735498) (lf 138003608223776) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1630363545429098570) (lf 972862187813601306) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 5435957261) (lf 15033491552) (lf 5435957261) (lf 5435957261)) (node (lf 11216124826914795126800) (lf 8486511196778003169364) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14698586323) (lf 138001057972280) (lf 14698586323) (lf 14698586323)) (node (lf 2056403) (lf 8781623053369664536624) (lf 2056403) (lf 2056403))) (node (node (lf 14563844233) (lf 954857684640038952) (lf 14563844233) (lf 14563844233)) (node (lf 9076653869361651925158) (lf 1130485978969063432) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711885015) (lf 7453277314084833198088) (lf 16711885015) (lf 16711885015)) (lf 3244301)) (node (node (lf 12819095707) (lf 8486457131592242069548) (lf 12819095707) (lf 12819095707)) (node (lf 6644359235) (lf 1130500273425743892) (lf 6644359235) (lf 6644359235)) (node (lf 53332287299617) (lf 738671705165398036) (lf 53332287299617) (lf 53332287299617)) (lf 3391803))) (node (node (node (lf 1188972292932182022) (lf 3482023) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 15772115117) (lf 9150620988537844842550) (lf 15772115117) (lf 15772115117)) (node (lf 44535388921869) (lf 137999715794980) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175177901) (lf 107757508788256) (lf 16175177901) (lf 16175177901))) (node (node (lf 10403094675) (lf 981870486713860124) (lf 10403094675) (lf 10403094675)) (node (lf 3691405347) (lf 8412724221582542372950) (lf 3691405347) (lf 3691405347)) (node (lf 1531272257522401300) (lf 1103490773510832196) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16712130791) (lf 1071967769371213898) (lf 16712130791) (lf 16712130791))) (node (node (lf 85231410240267290920763402) (lf 1008906378532012072) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16711622837) (lf 1130512367248523272) (lf 16711622837) (lf 16711622837)) (node (lf 121510733373595) (lf 8191020978444014092300) (lf 121510733373595) (lf 121510733373595)) (lf 3277079)) (node (node (lf 15235063971) (lf 131952938975276) (lf 15235063971) (lf 15235063971)) (node (lf 11953940565911115702276) (lf 1103478675795738646) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 15369789603) (lf 909808493958610964) (lf 15369789603) (lf 15369789603)) (lf 3162439)))) (node (node (node (node (lf 1335429) (lf 3342673) (lf 1335429) (lf 1335429)) (node (lf 125906229436549) (lf 116560312827956) (lf 125906229436549) (lf 125906229436549)) (node (lf 98531217821735768159698950) (lf 1130500273828397082) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13208400242012121219110) (lf 891795194960723990) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 918820095555379332) (lf 100059182333963) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12684992653) (lf 136351925076026) (lf 12684992653) (lf 12684992653)) (node (lf 5436465223) (lf 1130522264866586662) (lf 5436465223) (lf 5436465223)) (node (lf 1080995317645164718) (lf 8191327236412815376420) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 12147990677) (lf 8043699236229295472668) (lf 12147990677) (lf 12147990677)) (node (lf 103915996881045) (lf 128657491050586) (lf 103915996881045) (lf 103915996881045)) (node (lf 122609976631495) (lf 1103512764146368586) (lf 122609976631495) (lf 122609976631495)) (lf 1941725)) (node (node (lf 15944730714125) (lf 14362001448) (lf 15944730714125) (lf 15944730714125)) (node (lf 1548445) (lf 1103473177566429196) (lf 1548445) (lf 1548445)) (node (lf 8265136760400524181660) (lf 909804095509102604) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3227943))) (node (node (node (lf 4630618117) (lf 3490139) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120685952419553286) (lf 131953475846196) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14564237449) (lf 134702522892320) (lf 14564237449) (lf 14564237449)) (node (lf 16175128805) (lf 1071941381091754010) (lf 16175128805) (lf 16175128805))) (node (node (lf 1695889) (lf 963870384875814966) (lf 1695889) (lf 1695889)) (node (lf 12819243183) (lf 128656551526476) (lf 12819243183) (lf 12819243183)) (node (lf 62128917192783) (lf 1103500667773452336) (lf 62128917192783) (lf 62128917192783)) (node (lf 679987) (lf 999890383050244134) (lf 679987) (lf 679987))) (node (node (lf 14429708439) (lf 8412724189696705167388) (lf 14429708439) (lf 14429708439)) (node (lf 105015777091735) (lf 131956697071716) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526963769431) (lf 6124985639985762959368) (lf 66526963769431) (lf 66526963769431)) (lf 3318163)) (node (node (lf 1302559) (lf 8264952087519248678956) (lf 1302559) (lf 1302559)) (node (lf 860289795624386718) (lf 1130525561656688652) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1008928926708973726) (lf 8781478918390379118604) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3326257))) (node (node (node (lf 188423) (lf 3539303) (lf 188423) (lf 188423)) (node (lf 31339370061861) (lf 117659958689846) (lf 31339370061861) (lf 31339370061861)) (node (lf 129206375243971) (lf 1103478676735262756) (lf 129206375243971) (lf 129206375243971)) (node (lf 15906726091) (lf 828752495148040224) (lf 15906726091) (lf 15906726091))) (node (node (lf 3288604689) (lf 15704580202) (lf 3288604689) (lf 3288604689)) (node (lf 132503030849709) (lf 9150611997831264501844) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430134467) (lf 1103512762938409016) (lf 14430134467) (lf 14430134467)) (node (lf 1728691) (lf 891820483728162884) (lf 1728691) (lf 1728691))) (node (node (lf 118757323341960) (lf 11543085096) (lf 118757323341960) (lf 118757323341960)) (node (lf 9076653868811560468630) (lf 1103472077786349576) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777877) (lf 5682263784414951669772) (lf 1777877) (lf 1777877)) (lf 3162383)) (node (node (lf 14966841503) (lf 9150548925446248644652) (lf 14966841503) (lf 14966841503)) (node (lf 15235326147) (lf 1103490770289606676) (lf 15235326147) (lf 15235326147)) (node (lf 123709958095064) (lf 6125057704176870785044) (lf 123709958095064) (lf 123709958095064)) (lf 3522875))) (node (node (node (lf 221195) (lf 3473779) (lf 221195) (lf 221195)) (node (lf 102266259734690) (lf 136351656640566) (lf 102266259734690) (lf 102266259734690)) (node (lf 1495239061920104460) (lf 1103512761596231716) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 8855504637150434525356) (lf 1071967769371164704) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12013723795) (lf 1116978477548240924) (lf 12013723795) (lf 12013723795)) (node (lf 12148170899) (lf 123159664394326) (lf 12148170899) (lf 12148170899)) (node (lf 9003002018649834406036) (lf 1103503967650562116) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577781943) (lf 1071975465952673872) (lf 16577781943) (lf 16577781943))) (node (node (lf 102815008792731) (lf 12214255656) (lf 102815008792731) (lf 102815008792731)) (node (lf 172627486793778) (lf 137997836746760) (lf 172627486793778) (lf 172627486793778)) (node (lf 120410684874907) (lf 7305586270103599759372) (lf 120410684874907) (lf 120410684874907)) (lf 3195163)) (node (node (lf 1466531) (lf 7896026217641687826484) (lf 1466531) (lf 1466531)) (node (lf 117111747289283) (lf 1130507970141470742) (lf 117111747289283) (lf 117111747289283)) (node (lf 15772442819) (lf 891795194289324054) (lf 15772442819) (lf 15772442819)) (lf 3293511))))))
set_option maxRecDepth 524288 in
private def p38963 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x326a836c05f016e405c09b506981da03cc834506b912e1f52834cfd51839419e06483bea0cb1c3c3868f491a15418e0e181c9183141863868a7a8f871f0c188505f992e1864683505d91261d5282dcfb105a94166387870d183a30a430c8f49184d415e68590331a4d41563038fc58d823f1442750538d062c7a828c04f0139405680a879ea06712dc819504f8382067405b8089209b1d7c4488752a097011404e50498e222a5a398c0330e7e01cc11d8747002e1cc43fb841aa01b12a42568d068e83200405b87410ed11cfe3ce87a30e621cfc3a387ff2019411e3b180b6a08b02dc3af87630e621ce43a387fb201b40340395043816e106c3b19041910a1fea81fc29b050540f63d188490ffd40ee0308063192540e60f68286a06f0f5420d503587aa144420f50338e1e409a818cf97205f0b14816c029050d40ae03087110e1a08e40f69029858a0a1a813c5270b8940967a48d108e7b017c39e502380de0014098500fa01e02da810c0f30e79407e02f8130a03b3fbc7de501ba02e02da39ec73d016d40664428774a02f1dd480ac8850ec51cf639e8764a027037465e5011816e1aa4807c76705af0b5c3dec73f0f794036004841aa017038c06d8b7ea013307c0e48bf8a00f22443b8500580de3eb605b8fad0e8d400e1648069067a09227ffc2c91f551e0e43887829f731c5c1e64fab8e221c347d54fb78e221c345f482c91f5707e41434d338332078a670cfe90f192fa67ff8c810e2a1b5c36686c5194e3eac12b825517123384220843b0886053c0aa8c591a0a34542998d3309fa30545f48d2b170a14342eb84ef158d3eae7dc8fb71f7a3eac14a8cc88e7b1cf43bb81309f57329c7de82890e221c34162828700523f54618807f1f56400406f8c589f571c44162870d050e00947d5849b1f4e03340ef8d34a0030abc0308fb29fff3edc14d8fbc9f973f2c3ce4ffd839204c27fdc3291ff30b4c7a382389fef22443ce4ff586de0f327f9c8930efd3ede7de8fef057e1c443868293050e00a47ea8c811f7a0a245e1803d18b2034c7db807d1862067404387358eaa1cd47f8c78f03c53fbe38b87130e221c3415582c51fd93eae7de87170e261c4438680bd05c63eac1558fed83e60a1a7d5cfbd05c633247d080bf05121c5c387870d012a03942368d2b18b20f345c48d211f6e0cf402e8081194e0abc12d8faa9fd712746954f2f88e61c3c3868f49090a34546828d2b00c6127c1e88fe71a6a12cc2e085c50b8e141c7974fe991221fda7f3c49f00c6073405b875f0ec61cc439c88150ff6130c2d184189fcb02dc3bf88930ec13f8e3c681e49fc3078c7efc0b71fbb3eb43c64fdb8e221c3c0c94fd9877e0afc1e64fa38db21b34033806906b63e8a7ebc7310e8e01ba7eac1d71f2d3f4e39c874b00ed3f463bb88710f413f3e098806f1f9b1dc47e5c8910e8d3f263c78fc791261daa7e2c89710f13f0e39f87a290c722544314fc18f4602dc39f87669f7f1c443878fb49f7b1c443868fbb858a0a0a111c223003e08aa7dccc591f6f06fc388870f0382070c6188c151f6b03f40cb4fb385a63ec605b8faf8f6a3eb6448875e9f571c3c38680e305a61ed4398875f016e127424f8fa49f53013404e4fa78e1e1c3425584a71f4b34547a48d209f471c4406080c3077d3e863888f9f817602f41df4f9d80d20b247cdc1f104913e66010802d04413e5e388870f032d3e563268f938e4e27da7c8c70106de050418183588fa71b9c201859909f91d0e3a187d29ef33de43ea4f8f8dce153438541fd83f607f43704f5f873e3d7a7c6c14106b53e2e4448f89912a1f0a7c3c6e905f20c8a7c2c6fb0dc60dc43854f8383ee00ba7c0c04f04493dfe1cc811f1efd1f3644b87cc9eff1b8c17d837906453df609081b69ef71b9c26a854f0b36048427f4f79912e1f027bbc4d109e521f61778235066520de43e86c0904b222c41247458e8a20dc2b647098e12179a7bac5650bcd1f7641f884d0fb93dce4108f71912e20da7b7c16f07053db6360883b111621f27b5c7230bcd3da63888391060e0a023e2c88b0f893d9e1bd83c69ecb0ba417080cc9ec71aac3924f5f8b3a3d7a7b0c201058e0a027afc09303713c7636a86c71e393d761cf87249eb70b1413f4f5985860a027abc5990cf2103c2474f558cde163c230848e9ea7133c2784f5187223d3e0f98f4d858a0a0214cc1f3053209fa7a5c5270a3e041a29ac3e10a693d2625883e108e13d1e3ce88910f693d1605d80bf0b811f8644887e09e870e74392400180120014000849f0a1a10640998f418ffa3cfe43887769e7b0e5417d83209e77031401741f783ea07dc3704f39896611c279bc4bb0199131e24e84c6908722444214f358b2a1262799c711153d3c4e5628f1313f13cc6386871115353cbe20c8f2d89863cae3fb8f2991222052793c117042600ba792c2c10d3d14d625884688a5f14d4368852e970b1c542f345bf96f615ac5c245bb8b7e03242dd4f23843e085c0174f218cfa1b5c364859d074a1c9278fc6d70d923c761cf8f1b8b3a1c9278cc2c705053c5e0fc827e90a322544284f158dae1b24789c67d1e2316543924f0f8dbe1b440ea81d706b13c3622785709e1704140c84acb95962b6429e8afa959714fc2a08aca9e13136426d802e9e0f07e416182509e0b168c781c4d30ad9) (ReplayFast.packedGroup 6 0x2e9a861c70d0e220a4c14250c1a062078a85cc05d18722e8406c81e3006642e43c950bf83e2400a85ac05d01a242d285ec033006a2f3c5c687d117ad42e603888710e9942d6043807121673f843ab50af81e604c2855c4d30b4615ba7cdc0691f351f0e44a87c2a1473e5c07b81bca0c71c5c38a870f0e220074029804f21653eae15d82869a5f1c34388822a999705f42d3806d06de3efc36c86cd02ba41f41ac47d7912a1f5a655c05d01b2070c0f1813115f340643c845a795f2169c5e38717199632ac5ac4ccba14605f457c8c1f04ca0dbc6104cab82aa0f3257cc5a7178e05f438a870f0db21b3436b8af902aa055c0a48c2d18322fac1ac83b9195630bc46e8533084e42aa46ec7150e1e2372655c7150d9a1c3436b8cca95f305f419490a30d9a1c3436b8b5915f20ee41e183b718423e8c60c826304ba306c60e81f1069a092c5f590630c2a18bc3158c27186212b46558c2f0a6e14445854cab80ba32ac28381350eee21c43fe841c9957036402e870f0b7617142e384b303d230a43c883d5110a1fec20d4af982fa1b643668af906de0d6257cc5a7215e2f1a46fc81f0fd21d7246ec5e70b75169e0be836f0e2e0f3438b87150212169c61081b7061e306c38687d1179625423e8c0e7054641422d3c1090db21c5c36283230e1a28ea115c1f905860a1a0bec7170e2a34bc0be81b70e1a1f444a8870f163e2f1c1d383c70d8a1b5c1ba8a3b021a2ba427f855d0a9e2cc42dd90b50b4630ba0bed0a30fa23cc469790b920c23efc2d388df018e05f47d58bf482fb3efc2d388df0176031c38b83a707921c54387870d0e2208d45a1817d032a06f446e8717074e0f241e3804f05460bac1ba822a82fb02ec7df8bc50e1a00740be88dd12a206845c882a30139237e7df85a70e2e0e9c1e483c711be1c347cb802911c22fd411a8b4311ba0dd465548dd8e2e1b1436c870d064a2fcc51d820b0c862cea2d3c717074e0f241e388df065e169c7cb802911ba238615e824891bb1c341ba837b147632ac5a58c5d040e27d417290948b4f0cbc46f87170e2a1c3c3868711018e169c0de8951032a00a41248bd303422e822d3c1d90176031c1978fbf0e2e0e9c1e488df0d8a1c3c36c86d50e261c3438885a712a20654014801d0492027404f8bd305460c9462e8a3b0416043459d8ae9081e184a2d3c32f0e1a23744708717074e0f1c0e28199217a2f4c57c8ca301de056c5b280d903c6169c3c89019026542f638b83a707920f1c1b088df0d8a1b64386824f1f360c9451d832f05ea0b3c38686431676082c188826721771f1c3d4c8770f5142e63e883a70e2e41841e48c191f7e2fbc1978c39057a3eaa85bd089169542ce0de81949a5f1f44387871121663efc07b81951f2e076469750b58e1a2c2a2d3c70f0e1a0ea458f85a30b4e079e7ef81e69a5f1c5c1d383c70e2a1c3c366870d0dae04841bd81590a62178458f8ae916962c2c598853d0b4634ba57cc7150bc21b3436b85310e1a2fd461c8ca3193e142c2e68af8a1671f441d3871707921f441d390b116b2237c85190b304ba098c85a50b39842056485948df8e1a237a85acc1b1f363072859cc2d18321c543868c2b0bce175c59850b18e2e05541e350af8e2e052c1e34f9b857a3e6a3e8cf310e1a1f4453d50ad858a0efa855c5e70b8132ae3878711032e064c38b87150052007407b8cab044142a638b82cf0791332e2e6850b0b4214c42f08af899570a8c0de48398e7232123eac89510711f4617a90a30e1a32ac5a586ef06ce332c51d83810faa1f6444b888b0f821f441888333041608d459d8b430e4e18fc5a44ccb86ea1c5c36286d9199532ae386870f163e0bd485187170d8a1b64366871119560d841b1870b1476155c2b28323161616ec5988117023e168c0ca8c2e9997332c610907d064532ae38690a30e2e1b1436c871107021f5444b87c106f6332c61081d720fa0efc19182c9057e28ec6448cab04a60c42853c767016d42966118fbf17fd428e38689b497fb2ff47df8c209047225441150a185e20c4a84fc2f107014276030909b8e1a1c4484cd0390471425e3518698a12b1c9c5a4509385e20c42848d06519d5423e67584a919e9422e3868711211542360eb83bea1170a141418029018e3e5a844c72916613efe0ea8fbea10b1c3c3889084a10f1c3c3888033006a2eac5ed908581ee06a40ca476b8ed6224c3a445bf8b7e2d62841c4bb0b8142061ea8018a0e312ac2539070a0ff1c440ed833f077d412e072904aa0fb03dc7ea422b8c7e08aa83dc62b0d4141e605d8fa897972f2c83c8b8d03362e5283cc1a1033a2f1a5e5cbcb1832067c5cc500f8e1a1a6435086a30936403a831d06317d607045f75077912e1f541bf5075858a1c44386828305124002839c8850f3d41a6129825b16c140c63c88fe1910a1d2a39ccfb705663ffc837906920621ce40ed8fbf183a30e40e0814f02962d945e9805d03363f8239ccfff206241a45fa8739038630e2818c7110e1a01fc60e81d7206141a606f8c388e7341cc7ff8bf500be3edc83782b3016e1d8c39c877520d2017c388870d058a0a1c0f98c5d04c22d94221843b193e324c2868132a0e73ffc5fa805f1f6e41bc15987110e1a0b141418287051200a461c8fd501be070c60e807f20b61aa464d5071992e3d24649506f8946)) (q (ReplayFast.packedGroup 6 0x3640df805d03d2078c0cc8a650ee21ddc44888710e8e1ed43b287a117ce01bc0188003000e00cc5e381bf019202ec063870d055e0b4c16c80b704760a243518687013a1a745e14be783be096c5e3ccc50ba232f2532c1bf01b2078c0f487170d0a0f340ef83af14ca096c60f8cc5033617345eb8159198129960df80d903c607a438b8685079a077c1d7805d14ca2f9c7e987b894cb30bc2e68a65185a04cc0778159178d2f9e0cc81df037e03cc0cd819d026629946628bbf17ce0abc169828920f1299638785a313491a161d4832d03be03640df83c319ba430c6328a630e9622143c881e90ba2335a1d4c3af037e43841d490230d090ea60df90e101b2017407990af19561dc40cc819d11221d1c531907107860ea2531c05d04ae131e01b806e87530ea48618b9c87531f447f8825d18c9078606c83af037e01740f083a921c2131c6118caf01e642bc6558771033206744488bab0e8e01c43e8803718d1131e063870d0e220a0c1d481bf03c2036415a8fcf04ae438409786d90d9a0d7c1d784c70d0b307c8618c1a898f06fc06c82b51f9e095c06480c700ba1c5c387870d00fe03cc8578cab0eee1dd443888850eca1f8c1e482e5016e0eac34e816f210a298c3428a64875307841d780d9018e307464580f321d632ac8738ba083c304bc1d781e101b2031c2638c1d191643ac5d083a921cf06640cd8bd320f20a2402e90d30536321462e82b104c200dc169806f0f773f843dc43a9a1d62e841d78c1d01b206fc063805d0e1a1c440f190e70f260ea443887bb050e0a0c86981f30512321462e826105a543ae1d78c1d00fe03640df80c70e1a1c440ce81e30f2621c43ac8283051200cc04350e781e601fc8738176898f04bc1d781e101b206fc02e87170e2a1c3c1978c2301e643ac0cc81b70372078c02683c90f221e4c44288710e961dd440d81330a0e16ec2e380710176031c01b803918d2339415180a105d611cc24286a319de131c67550eb875e0cbc611807f21d2036409781bf0176017467790eb006200cc01b8039175631a4672809d013e1f44144848521ba33ac12d82af093a3eca876cfad00ed43ae1d78c2301e601fc09781e101b206fc064805d0e2a1c3c38680710e8e22443978771003204cc1e7850708e216ec67585e707a60f54672843119d143a6063870d0e2240e2873c70f0f021dfc44288930eea1e3c09981e521cb141c871c5c70b75437e0ac85e6a12300cc848502381b20ebc0df80c9018e0174386825703de3f3c81182b7109230c43d190dea1c3036412d82af1f9d437e11e90c58c2a1a82848c19d010d42168618c80a0e3031c6304ff181b206fc063805d1f9e01bc157803721a631821d7cff103b20ebc6978ca29fe30ebc0eb81bf0192031c02e870f0e1a1c4469790c5191630e4838908521160a1c1448029005a07cc0ca847118ba066464b80811fe2224c3aa80871742434c64282b104c23eca842c033006a2e848428bd2a0e31c3c3869070a0173f7405b444d8ba213221d7c1d903ae3efc0df80c700ba11341d78bef17fe304c06c82b52122402c86f80b70ec622143cf909904ae426e8618bf2a017075c3f3c71707910ebe03683af0fce03648058c3c8fcf0ebc06387e704b6095c63047e7889a06fc3f382b51f9d4266063909a9f9f017481188490f4608e400980071f9d0ebe22681bf018e01743868711075e1f9c15a90e1204621243d19098a04701743a787792045438606380d901a2436e8698b98a02b12bc7d34bdba02a08fa3f3c44d1f7e075c36c86cd045a0d7c0ec805d0e1e421c6228cf301b201bc3a6887114ce1e4c3bb81bf00ba1c3c3888131026a03b42d18195033207921d7c2571fba11340ec81bf0192031c02e870d0e222f6c15a90c318fa434c1438b9d03da01f43f383ae8fcb1d9443887e4986b430c61a4fdd81b203746284bdb83ae3f72226c1d7089a0cbc5ed825b04ae32bc7eed0c318d134ce2e88bc5816e3f740f4444d83ae1c5c1e48fbf21b62e4401981d9182642440eb8bff056a2fbc06c81bf00ba031c86f80b70ec2224c399875f11221e343a3875302d2332c387871100de08bc2268d33032911367df8bef01921c3c386802b01da03dc2388019178a301c22681a10111436e7df81d9182642440eb8bff056a2fbc06c81bf00ba031c86f80b70ebe22443c68747210a2f1401a806f04ae2fcc86d87d0a1bf01f48698b90a1231c3c38684a70956301c7a48c0497b7075c063805d0e1e1c34388832f210e311406c806f0e8e1d2444888930ebe1dc43aa8bdb015a0abc657908b21a60a1c1448bab0052021c0cc819497b7075c62280d903b233cc0df805d0e1e1c348488bdb01de04cc2888ce91e9233ac04084a7016d42460eb8c4501b2076467981bf00ba42145d5807d016e129c25084ab21214376657832f17f1436e0cc8fbf037e078c5f750d98e220afc8464fed8d5e1a62630c70d0e223fb463047e78e1a1f8c3f3888510921e7c3b38241016e18542578fa705821a82861c1f32185435e39384c8a1ab11c465c47f1910a1fc2400c7e91001434e3868711052a0a0a868c6af0d393e2e7c59092a19f413405b50cd809e0a6c865c1f3044143263b080b69e5302dc79484c2a18f02dc2648f299e521d7a3b5c03500ba03640cd80710ed60442862c0d918712e9e0cc819d0fa2) (q (ReplayFast.packedGroup 6 0x17481b417580ba106a0b5c70d0d3a1a8c47e8d2701ba05d403f81e100ba1c5c38987111a5e0a0c1438ca3051200940f980cd18fa0b9c12b8cc505560abc82d809102d623ca0b8c8fd1a3a349c25c8d1107aa43ec0b88cf2a1ef070462b50f1a1e21a620b8c7111a4e037403f805d0e1a34bc1438ca303da07cc63e8257006e01cc3a388910e5e00640b8816d21ed43ee47e849d01ba01fc0e58be780ba1c343888d2f050e328c0f982b517ce31f2879c0b70ebe2244840c81509893f9e12d868491fb0b1c47e4cab9eca0f0c7d148fd82ea23f42b581cd00fe1c34655869d21ea1c343888ceb1a3203742508d2f0506325c1728cb904b641d2655c07f02d21c5c38a870d0e22126c25a8ceb1a3203746978287192e07cc639825720ea32e48698bb5189a06e40ce88f291fb15ac0e6807f21ea346425090e682eb05cc0b7817511fa3f9c65582cd210233ca655cc1303c21c448408cf3077e0ca46558c56a1e31a8c16c4fe7a1e201fc387870d21f612d4236847108e60f3c87982ad059a33bc7f3909aa1e71c3487990fba1e215ac47e817502de078438890c719d60b341df83291956313287cc02520ff030c14348fd82ea05bc0b981e10e22019c47e908119e60b3483f83bf069a328c7dcccdd04ba0784166870d1a4e037487b8fb91a3943de693849d088e01fc0b487170e2a1c4c83a8cc521a62efc24a81b908ee23d2840c07f0e1a1c4469782c721ea0a1c6518d1d03da07cc15a8c7d04ae00dc693805d0e1a037424e8685016e18543b086a1112612e439990811a213ee625a80cd0d3a0ba47dc48fda1e215ac0b7817311fa128487a8d18a1e712d41d450018c8e1a8247ed0f500fe05a438b87150e261c343888ceb1a320b14697828320fe037464b828919a609748008cb921a60b940dc849511fa178c47c84c111e943c62b5817300fe1c3438890f11a5e0b1c14381ed03e643cc87ac7110e1a0b1c143802d0e1e12d423850f380ba1c346838d19192e31cc25c80dd09420ad412b86a10c2a1a12878c173095615ac03f870f0e1a1c4487390ef896a11c401690eb858e0a1a7f3c0dd1fcd439e02e870d0e22313406c8d2f058e0a1c64b81f3056a43866398be7816e095c01b8be6a1b734d42888c14a0cb128c83250d580ba002403847698ed202da863cc130ad6301a857cc150952301a854c8850e6d3e96387870d1f49426e387870d19d233cc7a4856b19d5426602e813283c334bc0f050918e1e15ac49e5071895a127c69550458a0e03cc09950258ba2431a3d0c7a118ad408e7f08818a01b01748224ff1806e09840374fd79e9234727e9d00d1a2a12946904fc199e607745ff4faf8e9622143dc82d8845f1d7c05b41e18e2e07840ed83c90e7208ba7d3c0b71f5e0b627a3c629196930b639c8c1e978f06742e888f8845f07840ed822f075f0ebc15b82b919150ebe65382b519e908be7ee822f075e06fc063805d0e1a1c445e38ca7186234d47d3807f016e1d7c4488747050e07cc5318c80978f3f741178bc7185a328a61ed0251a3930b61d78c2f00fe06fc06480c700ba1c3c3868711050e00b40f9847118fa347412b8037095240125e3c1e103b61c5c1e484af1fba0ebc5e38c1d075e06fc063805d21a6430c5ca8c1b00fa00cc12b900497cf3f5c3af4bc7895e3f740df805d00fe02dc3af88910e8e2f1c61c8a6318692f1e2578fdd037e017403f80b7178e1d7c44887470ea60ebc063870d0e222f9c616856b0506434c1449091176930b67ee83af018e1c5c38a870f21a6430c0dc893d033a2fbe5318b9c97cf1c5c38a870f192e15ac86981b91742067449e4bc78192031c387870d0e222996238802d050d1d6e30c8c9a83c307841d78beb045e304c064870f0e1a1c440638287005a11c4603856b17ea07cc5f982570e2a2fbc60585e30ba22682342cfc1047508be0f081dd17ea08bc12d825721362fe2117c1e103ba2fd487483af17d601fc0ef8bff056a2fbc06c81bf0192031c02e870f0e1a1a1411d861521521a845fc8c150c3230147a48c07095202dc3af88910ea608ba342c1df0e2e0f240f087a310921d6c117c3af03ba2fac03f8bef01b2031c38687110506434c14490911721078606381e1045e1a1453280d121b62f1a532c32f14ca0ad40df8fce978f0e9c3f347e58fca02da43dc87b047d299612b825b186a30f2342c1e10d0a311243dcf4705b11a1606381e10f42315c11780c90e1a21ec34282af056e30f462c8fbd05ca1a72342c3af183201fc0df80c9018e017438687110d0a0cb462083c3187a036c5328c590d421a7430a86a305b21ee4442879f207208ea532cc3d095e41d243dc25d04b631041e18c3c8f43077c6224777912a21ec360468580ba06fc84c87a310921de4857422f987207861d780c9018e1c5c38a870f0e1a1c440f081df045e307465186850786322414390d3218600b45d081b918ba11c40ce8263192e15ac47b47398192031c343c70d21a11a160f0822f0192031c3868c851f721ce41d4c6a10c8e1a72117c1df01b20ebc0df80c900ba1c3c38683a90d0a1a1c3c88793110a21c439b874b0eea1d943bb806f04b608c41178c1f198a01fc07980b70032129c1e790d48eef03640df805d00060014099877704b608c466280b70a221284253906519711dde06c877180ba01da343c68503be) (ReplayFast.packedGroup 6 0x446e38a8713010611dc24a9114a233417c82451158e222a123aac16b093601fc0b9816f222a1d546809117898e05ac25d8cf50966126c0b68ba0a22b131c0b584bb19ea12cc24d8c9702db0adc0b6475580660f5423b80890eae1d5444288930ff6205c7f35113896e342a263cfdd098d444603482bd0199443e6808bb8a1cb34045e1507b8e1a128c83d8fa4a0e340c40f450658e1a41ea822d057181523f60e5807f11f93fc625d8d2a9fcf0174387841921ca130a263c1cb02d601fc26384471fce43d483890651f493fae859808a9fcf1c3c0f084b30b8a141c386847107b60f3c0168f49074e01743888d2f21ea0a1c1d782bb016e1d7c3b18891110a1d1c3fd8d051fce3fc46494fe780ba1062263cfeb098e128c2548d18898f34bc7f582b9039605ac0b68fe702d6072c15c807f00ba02dc3b188850eea131c5cec1e100ba1c3c6499033096e2fd482285c4898f0ae402e80b70ec622143ba875f11221ed41d381e10e1e1c343888b9d019617142838ff12066437412d84c7221b0a1414482d2898f1d8c442879f0ebe22443a3805d03da07cc11c832f098e2fca86ec05d21ba04d45fc4ff18ebe22443da87470e1a1c4465a825b1fe20a2414281f314c631ba7f8c2b905aa1aa46854b9d83c21c54387870d0e220a0c1448b9d0ebe22443da82b9196a096c1694fe7857201fc0e5805d016e1d8c442879f0ebe22443a384170896325c82f8cb904b608ec003806e889701fc02e80b70ec622143fd81e10e1e0f542258c851fce032c2e2850708313f9e3af88910e8e01743868711050e07cc7f88c5c88970f5402e80b70ec622143fd81e10e1e1c34388861911e6107c28385c501960a1c65e81ed1fcd05b603f805d016e05ac0f0870d0e220aec8618d0105060a1c14481ed02da442c2258d06a2171c543878b9d896e17147d385c088971d8444987330ebe22443a9807f00ba31bc5d88037089505b603f805d016e1d8444987330ebe22443a98b9d006e40fc64b8ba107aa05b281fc05d0c32095c3424b9d8ec2224c399875f11221d4c03f805d18e62e741ea803302db05b40434feb82d6434c6908feb1a5e329c1d383af039601fc0f0805d0e1e02dc3af8763112222143a387fb2212332412d8c811a2a40cc25b8c150b8a03cc197850720d932061ea81e100ba1c3c3868711083201cc2838033006e17145e18c81019640fa884c75f11221d1c6978ca714c64212869c70d0976434c83dc2cb20f5434e25d909b21fe434c883d0fb220544161978fcea207440c683849d1a15440e252849f1a3143fe15882b51909434e84d84bb039601fc02e870d016e1d8c44287fb0f3e434c87f90e122030b1c86250ff897643ee38682c70c521a82870c05d0e1a1c446498cb5058e0a1c12d81ed0475434e38781e109761714283805d21ce0f5420c509b897640de38682c121a13e9e28b85e691fb03cc197906c8d4f1c4c38886a90d662a720b5c16b11fa34d4386870f0d4e3d2468884ad00fe34bc65182b70c323e9c5e38cf3039640da7d3c8fd1f4d40de6978ca30e1a1c3c7a48d11206e403412d8cc4a06f0aec5f346a791fa1a9c7d3c0dd1a4d340615d90d28d4f05ac47e8d351a3a12a43538cf3178f01fc0f0805d0e1a1c4469782c519460a1c1df82b703da07cc1948c7d04ae08e43d188490ece43dc05b46a79a5e23f4651816b1a6a12a403f81cb00ba0ae405b8bc7198a096c35382b91f4d2f1e3b088930e661d7c448875311fa01fc02e870d0e220aec8698283050e2efc14481ed0066112e87e8087089605b60b6801891fb34bc0b58d0119ea40540e6807f11fa0ab416282bb2136322c657861901b6096c80648fd82d6340467a88fd02d21c5c38a870d0e2243ec14381f3206e0ebc15982b7190a317464d83c321a632245d085e3037230e41318bc6a06f1c3c3868711050e00b4237847303e60a0c14486cd1e921b5431e9015039a01fc02e80b70ebe22443a990fd206e121486990e099eb3edc67a4d019a5e23f4387870d1a02032c238802d055a1c4415d828521fe404e06d9012a1ff05ac366870d0e1e23f47a486d50c7a11c41ed846d202a073403f805d016e1d7c44887471a0a438638a87130e1a1c4424c86b3013643840b78a9b152e1a0c54e50e18e1a4382682c05d194e3324682825b007201ca680d0fb1a5e340287dc0db01a2037465e90d3177134060b583a7075e1b34386870f11fa3d2436a863d202a073403f805d0e261c4405b875f11221d4c6808283050e0a2401681f308de11cc87d816f15362a5c3418a9d0d66434c81b90fd8066022a87dc4730512017405b875f11221d4c36686d50c7a1c4c386808d206e434c04d86b321c3254c4a88683129940de5d08bb1173a3cbe30c82572019340603f81e10e1e1c343888283050e0a2401681f308de32042398f2f006e022c5e148fd82d615ac47e901500fe073468c80dd00ba0ab405b875f11221ed46908d2f0576325c65c86a904b60b6247ec56b1a3203740b58d21202a073403f817180ba1c343888d2f050e325c0f982b721c105ae387870d11fa05ac7a484b508da11c46888473079e0f6c68080391a4e01fc02e80dd093e05c415682c105960b346628ca319e6096c0e5900482e3127c06e870d0d3a1a843518615098a3cac0ba416b858e23f468e8d27093a05c40b548f3893a)))) (q (q (ReplayFast.packedGroup 6 0x12d415f83c302d61c3c5d588d1189a334c47ec5d104ba2682468c3d511e605ac03f87f70ff222444498747100a114c23b90c31a022fba263c5d103d105c65558cef155605ac0f0870f0db21b3438681710936131c81b88d11a163d24819835f215e34ac837832f14cd23462568d2a898f126c387870d098e405469a84ad09523f5c46844c7893640da0b8c1cb155601fc02e817117ea40dc1d780b70ec622143fd87751a56131c5ce817115562fd40e5807f00ba078481b83af016e1d8c44287fb1a56131c38785c50a0e168447e904497eb05ac38786d50d9a12dc25d8ff12226439c64d41719556326c0e5807f00ba2aac5fa9037075e02dc63b8d2b0e1a1c3c7a481cb00fe349c7d382bb02e13e9e03581e118de05a438b871501ce443c62881b9033a424263bc16b03c21c3c36a86cd0c7a234486d910897eb072c555807f00ba2fd41d780b70ebe22443a38c9b2186298c63b4bf58196072c555807f00ba12d425c8d191936342c1ea82b5016e1d8c44287fb08362eae3868fec95572fd45d58c8b155605ac03f81e100ba1c3c7d385c5206e141c1d78cf5202e1c3c36a86cd082e439a7d3c16b00fe12dc25d84b319d233d4675861907aa40fc4794ce58ff231ce449880497572eac5fac49b093e128c24e90371f492eae55581e10e2a1c3c5d585c50b8240dc1d78fa717e931be15d80cc97eb1c3c0f085c50a0e40dc03f81cb00ba02dc3b188850ff62fd43af8891102a17042e3870d098611cc890846d1a0d2fd602e90bc9757072c555807f00ba12dc25d84b3075e02dc3af87631122221440a87fb1756324c64b83d5224a3f9a5d5c07f0396017405b8761112620143af88910e8e12ec25b84b302d62eac683912118de114a5d5c07f0396017405b8763110a1fec884861921864034479825718e52aae0b5807f00ba1c3c3868aab175630f48948cf319d207347a48ceb206e0ebc05b8761112620146728bf4987b1c3c38684a1093a30f2894cbab155605ac0f09037075e234403f81cb00ba02dc894870d0e1e3d24035876510e2211c3b08893100a072c0b5807f03c2442489685ad057605c4893845309822c82468c70f0daa1b343868d150c7a2c7458f88d10d062c8415d9126a257017405b875f11221d1c03980070d09449e386871105060b9e17380cc97572aac0b5807f00ba1c3c38680cb0936449c6798ce9039a3d2425c8ceb075e02dc3af87611122224c3a9880517ea002438687111a020a0c5d5828908ee022a672c70d0e1e3d2467583d308663392893c49b155605ac03f805d0396449c1d7912b016d44b668e84531a0211dc5df512b8eca21c442381cb093605ac89585cf0b5944ae0e5849b019601fc5f351298ebe22443a390d4a24f072c24d80cb00fe1c3438884b50972341c64982b5016e1d7c3b0889111261d4c402912108a60024680828317620a24045512188ee34045d84c6f80ba00240398257218631ba555c16b0e1e1b543668417155640dc31e91211916436c67a5121955640dc1d7849f00fe01740e59121016d449623b91239a022e82890c49f206e1d8c44287fb0ec2224c402875f112220543a3816b0e1e1c34884912108da11c423983cf098a414c0ba5121893e105c0b5807f21aa05d482f861908ae328c61c8683089942f620b8419083a0f3c1ea86a720be3482555c41702d61c3c36a86cd1556322c85e8cf521cf18f486dc619163942f6065849f02d601fc38684b519d60f5481f8fed11e540fe3fc8893100a2fd6229847717e734045d54aab893e0b3c03f805d03962aac1d780b70ebe22443a390e70a0e2fcc062816903c2017438b87150db21b34890814706ae052c03881b7006e42f25f9c07f0396032c386871121b62f9c86182870a222fcc0f6903f17e9439e3b188850ff61d7c4488747093e05ce02e8172955712d40e5849f02d601fc02e87150e1e1c4c2f19123016e0ad48738ca3187234042e88495174211dc5555123896a032c24f870d0ec622143fd911f02ea3fb630a8feca243032c38687112059447e0e5807f07aa439a0b5cfdd02d544762a98532a2371c4c3598c93196a096c35489b6a22f1c3c2e085c50e2a1b643668711057e0efc2f383c30a360d6a80bcce920662ffc07981c91e8f02dc80b813290f7078402e870d0e220b341df869d0d420ca435186150c523d1c649825b10f505ce0388009083105b602e82c702e505ae387816b03c205b42e091170b8944661a683bea22f1c54824c5510bcd1d6e073911082e7127c386869d0d421a8c30a81728eab070462844c7895a105c38781e10b8a141c02e84c7079e0f54353905f08391a9e387870d08e1131e256870f03c21714283805d0eb6107a0b9c41d1e5613220b6c4c702d61c4c25b84bb19ea05cc674911302da32d43598fff0d52324c12d89b682db34bc0b584b702e6131c62581c1097633d4259849b02da324a0b9c4c702d612ec67a84b70daa1b340b98cef0d4e32f47ff8c9b0c7a186412d89b28d4f34bc0b9816b098e31440e084bb19ea12cc24d816d193505ce697816b09761d542638cf5096612dc24d80cb0daa1b3438687110c7a0a0c144844b02e6412430c86a71909112e5cc807f00ba112c65c8c9704b61aa482d4b9985660adc64247559a5e131c0b584bb19ea12cc25b86d50d9a18f43aa91192236340488b81c11731) (ReplayFast.packedGroup 6 0x33aa0b6c4a3093e12747d290f51a0d01ce0b8816b0e1e1c4c16d86b300e63ffc5f4816d0d52268c132825b107232220b6c16d02e20b6c0398fff17d2446c3a5807f02d2078402e8c85075202dc0e69009206633121d4c1e100ba1c343888763110a1e7c1628287077e31840f6832904ae08e2039cd2f0eea0ea40b8871305b61acc0b6816b03c21c3c3aa8073039607245eb89a080e70b6c1d481710e261acc0b5844b05b60ebc03f805d016e1d7c448874702da0ea47d28ca704b601cc03f805d016e1d8444988050efe05ac0188009000a00cc22981790ece2f0c2398199051202923bacd2f075205c438982db0d6605b40b58755096e268416d83a9075e05ac16d81710e261acc065870d0e220a0c14487670896329a3b3c07f00ba096c7d94755889634521d4c1710e260b6c359816d02d601fc02e870f0e1a32bc65a8cc903963d2415c8d2f197202dc6428763110a1dd43aa87f7198a0ea43b347f783c21c3c2e285270a0e43723b3c1cb00fe017415c80b70ece2124439876510e2211c3b08893100a1d7c448874702d616b434684c121aa114a3aac1711a5e321415c81cb02d601fc02e870f0e1a1c44065828718c207b412b868507532c7c3418b2085b705b41d48d2f02e20b6c3aa887b055e43ec649475580fe12ec25c8c931a22096c0e69074875334bc0b683a903c21c3c3aa87f7039607244d08ce917af409c5ff47f782da0ea43aa87f721f633a25e3c61d174f1ddc42e47f782e201fc02e816d07520ac405b8763110a1e7c3aa870d058e43ec350861521c11d560b8807f00ba1c3406584bb097226846498ce9056a096c05b875f0ec6224444287b50f3e438430a90f0875305c416dccb5097243ea0b6c17102d61c3c36a86cd0e26105c0b686b305b63ffc5f4863d0896436c64242db9a5e05c4389816d0d6605ac03f805d075e0b6c05b81cb19ea112c65742db8e261acc3af88910e8e0b6c1d4844b8d522e621d4c05d0eaa329a16dc4170d9a1b5431e870f190a436c664416d85b61c340b682cd075105b616d906503c21c3c22589a10b8a170428385c702d91d5612d8076889705c4225875521fe0abc645475585b601fc02e870d016e43d416390c50ea9112e0b88caf21ea0b1c8698ba719890b6e697817102d61c4c16d86b30e96112c0e58cf517321aa43fb8cae97331c3c59047f7819601746428c6117b6186412b873e889705c416d844b0e970ebc5cc8be888971c4c38b81710e1a032c38882db05060a1c0f982ab051200b420b807f00ba02dc3af8763112222143a388150ff61d2c3fb84bd0896329c690825b19011fde387870d08de11cc24284c50d5234123a5cc8518c23cbc66442db819605c40f0805d0e2212ec16d80b1039a26846518cc5077e096c19480cb0e1a1c44143828303da0a247fc42db897605c403f8bc705b6328c66282af17cd0b6e38880cb178e12d40b8807f00ba1c34143828303da07cc1448be717ae0abc64b8c5d006e098403987470e96224444287f70f7223cc16d8615212d2f5e065817100fe01746428cb918c20f5401b825700e61d1c44887f70e5e106400c85110a1203c45fc8cc1029a2f5a5f3c70d01961c441418289096a017405b8763110a1fec3cf8bdb201e3ecc30a825b11e6325a5edc1e101961c441df8329190a318412b902a978f12ec065807f178e2f9c6794bc7896a032c0b8807f00ba1c34388828703e62e9c6458caf18d20abc12d803720092e9e0b8807f00ba1c3487f80b70ebe1d544488615102a1a6435185cf099105c6697817095f312ec6934aab95f207a24d0c1cb039a33ca3aac763110a1fec4798175223e33aa0b8c1e10db21b343888171057e0efc1e1835b0eaa126c468903711ef3edc80a84ad20ad234624d849f222e30f23aac8f7193623dc3aa817111a223dc5558fb7078601fc4d04aab857e07843868cab0d3926865d38cd691ef23440b881e102d61c5438791170bc623dc5e38c3891ef268415f83a70e1a2aac8688cf491a323dc3aa88f702e223447db83c300fe335c64d8ba783c20afc38883bf0652017415b80b7173b1d7c3b18891110a1d1c3cf805d173923de0f088f7174e07044d0910b18952e9e47b817111a23edc36686d90e220afc0f083c3077e0d6c0b587150e1e2e9c6498c392066178c5e3cca30ba22c5a5d3c711057e07841e183bf065201fc02e82b7016e1d7c3b18891110a1d1c3cf8aab221633445cec25d00de001c11c4aab856e01fc02e80b70ec622143cf8b9d15562f1a5cec1e1057e1c441df832907860174620825d047207bc61a4aab80fe017415b8d3291ef05c44688fb703c20afc38883bf06520f0c02e88f70162070461c8c410c32097439f823e91ef23440b88fb711ee30e46808ba1033a42e247bc1e102e20afc38883bf06520f0c03f805d056e186405b88fd0ebe097412b8891188231943c68ba703c523460b883c302d605a438b87150e1e234466b8c9b18a209748878083033a06e447b48fd97b602da468c1710976268438a85e309720f0c0b5870f11a234446498c4b11fa33424d0c1cd21ed23460b887150976178c36686d90e220afc0f083c3077e0d6c0b5805d0e1e23446518c390ba207a40a0879115e22214284874b193e01c40a6803517a5234625d817107863e8c4688c571f7206746808bbe91a305c438a84bb0bc6)) (q (ReplayFast.packedGroup 6 0x53c1e344518d9a1b5431e80730e1e2d945c48b770b7e436a0f0c7110e1a0aec1438d0100e61c5436c86cd0e261b5c24a8741097612e40f08c2f184e308c6148b59183a30ac5ca845108ee0d7c5f58537065e144452441e18e8212e425d87130e2a340424a87110e1a0aec14380730e1e1b3436b81e116e233ac6778bf319e633a422884770ad62ffc29b8511154d1d06388870d05760a1c01291270d39078603f81e10e1a0aec388828305120a1c68090c32076426c881868708a21d0464b8c071a0e34645da8d1d056a0cbc079851101ae41b23a0d09b0d9a1b641af903b00fe1c4c38a8d01092a1c4438682bb050e07b4141828921861c5c387874101e61d542b5876f2162110419781bb17a6323c8918c9b033e11ec48f476f8e1e299a3aacd271a2231f45df874b87aa00f423b80d70116006485487568e831c4c38a84950e1e431c6058b9108ee2ab2343c07308962dea228c029004a1b6436686d7029e0d5c0a381510a59112e0398b6516fe2d845a882b5007a11dc06b83a9a19e022a0f0c1e11846426c22541e1a1362682053c07316ba03845bf40739a5e0ea40f0870f0e1a1c443aa807280ef21c43b7407388a201dc05380b1075201cc0f0805d0e1a1c4460e8c1f04b63ef4162828705120efc0f68ffa88a301dc05980a701620ea403981e10db21b3438882bf077e0f0c1ad8fbf183a30640e38c2f2066309c84d84511f6d01de7ee8d2f0d0e0784387870d0e2201dc0cb802b08e2032c3a540778d0e01dc386870f1e920ea403986d50d9a30746138c1f04b643d47db863d095a1864456907480ef0ea403981e100ba1b643668711057e0efc1e1832906b604bc7df8bfd183a097403b874711221e7484e82b721ea30c2343cd2f07521b6436686870e823efc809875fa1b20f0c1ad474181b201cc60c468783c21c3c38687110d0e0ab43a083a9015a01cc6148c1d055e307c8618d011f7a306c5ca8289185600dc53184771fd51a1e1d481e10e1e1c3438886870eab40bc0cb474b8e1e1c440f0819700521c3414346878d0e01cc60f8c29183a1d2c24e8c2a8e97096c0398c29010241d41d44687875201cc0f0805d0db21b3438882bf077e0f0c194835b025e3efc5fe8c29183a02045ce80b70936234434388f68e631aa426243a98fce0ea415d8754875334bc398807303c21c3c38687110e960ea47a48471184e00ac0cb43a98e960ea41d7873103c21d7c0398ccb03c201746138c31183a30a403580810952430c68082bb224e442c60d8b95089607bc12b80d10d0a1a0c4db474b8e621c3c38687110e9611c40168faa8e971cc438781e10e96171428385c1082e0ea41d786cd0dae1dd47df911c8eeb105c7e9807300ba30c460e8c290c320f54861841f18361ffc0f7825710921e8c11d474b8d9a0ea436a84170c7a0ebc398807303c20174387870d08961d2c223847100560f3c7cb8c3120b212b420d88db0ff622143b1900a8e971cc40f087750ebe1d2a3bac3a900e6112c1d7873103c21dd43afc2bb0ebd1dd606e84171fa601cc6188c1d1852186416d475f8e2e1c5438787110f691d2e0398c2a8e6301cc39880cb03c21c3c38687110e8230aa398cd2f00e61cc43af844b07520ebc3a5475f81960784885875e8e97032c0f0870f0e1a1c443a080dd0936032c039805d0e1e1c343888c271e9230a48618d010506020460d8b95051202dc01b8477209a022a398c0cb07520784387870d0e221d04697807318620ae406e849b183a114630c807300ba430c6808c1b172a095c39843a980e6078438b87150e1e1c441608fdd0752308c7ed8197004603dc3bf8073214a308c843805d093612d425d84b919d633cc67483d50ee90ea681b83a900e61c3c36686d7097612e43a5845118562be47df8c0b0a6e144457a474b89720b043af44519a5e12d4160874b05820784387870d0e221d0403984bb0896126c7ee82c10e1a307415a8fed05b50ea67ee82c100e6078438b87150e1e1c441d48c231fb6065c01180f70efe01cc8528c23210e332c02e849b096a12ec25c8ceb19e6114467447b59fb6065c01180f70eff1dfc06643a99a5e0ea23bfc0e70379114622887758a2201c420c87679fd21d1a3aac07303c21c3c38687110e82308a1d4d0370ece0b0403984b5097612e43aa875f0e96112c15a83a88ecf034406e910e8753020424d82c100e6017405b8763110a1fec1d48c2b15f22eac7df903518151d7e03981e10e1e1c343888741184d1d5603981e10e1e1c34388874118391d2e03981e10e1e1c343888c290e8340b40cb43a980e6332c22783a88897073c0e98c131f7e30ba1d4c08100ba1c3416d80b70c2a1d7c34c88910d46420216dc05d01021d0447940739fba01ca0b5c5630bbd01ce16d816b00e61c3c3868d2b095a12a46858f491a310b6e0b5849b21ea441a0b6cf490c7905ae0b5816d00e60b140f08711077e0ca402e870d1a5e3ef41438c9b051207b412d82af1ff105c628385c482d734bc0398c9b00e60ea403f805d05b60ebc0b6817102d6096c38787130e1a1acc695844b20a62e62225c0b70ebe22443da870d0e221a140f6910c8753072c67742db82da01cc3868711193633bc15a82c70506072c144876682db01cc0b88cbc80e705c4387870d00e6126c05a849f0946127461e8fa520f621ec0b68f4921a6) (q (ReplayFast.packedGroup 6 0x8ba397c8910e5d200e448886c8fd7224440147df8fd61f7a3e5c7eb0f951ece3f587b28f171fac3c5483f909a20fa414c84d1051204642688108f1321343c4486790ee219a407c877101d215643b88548e77225c39d4861912e218242dc89710b51fa63f4887490971fa442548358fd220d240fc7e9103d1fd63f487f490932124439479b90921e6a423c871108d20ce43888328f2721c43c9473391261cca3f7c8930fdd1e6644987988e5b226439646c191061b0243fc8810d8121e643f86c08e7721e436040198e76006239bc73700311cce39980188e5f1cbc00c47b581b201743da48d181e6017c7fe4177838205da456c06911c121ee37c8f8e864b1ba4192424980d20922128c06904a10936034824c849701a4125424f80d2093a1c8c711072113fe37384fe8b071c3c2c145858e1e16122c3c70f0b0d16063878580828f019c0a346138dca184a282c6e70a091406373850089fb1b9c27e45038dce140a334c70d0cd10c8e3748322864f1ba419343218dd20c82385c6e30e15162638785888897111c22548398dd23cf2404c0691e0d20160398b7a8ff701cc5b647f780e62da23f3c07316c91f8e0398b588f6b4304037417780fe03c40cd81768f6317fc01747a38cde1c923d0c7c7036b21dc3d841b3836a1c8c0d9479d829e0f2a3bec67d091d1dd639581e8885f01ac2174761a0321f8a3afc5c10b8613742c345a7865a3f3a225c0a70db21b342258fbf0ebd112e38b87151a0206e422587a10b4d112e053877d057e1c441df80c90e1a3ef4172869d010206fc0ed81df2186340414487750f3a3edc387876108951dd6039877516ad1d8605382bf0e221df41df80c90e1a3ef4172869d1f6e1c5c38a8d010372430c0ef81db078601cc2df844f0ec21e7488a87f70f4630745f5832d18411e8e0b787a28f3b1b54366843b0c791df638b87150d8a1b64366870d0efa0d6c3ce90c31a0206e40a48761179605440a0870b11ba254436c87170d8a0c843da844f0f46242c49188f506d230823dac70f12791e8e2b5844f1946337463e825511e91e86387870d163e3cc4386816f12a11e7e3f488088897112c5cc479d8efa01cc38b871516b22db45ae8b65218634045b081b916a209540ce89008efb0f0c053477580e62d645ae85bf16c22d44079803d033a034c04381790ea61dbe448877c8ec31c543898494814f1c5c05383c8826303bc09840a79a5e029a0f0c02b0829029e0f080a700e61d845b847658bae07a2053c1e11f7e1b64366835f014e1d8638b87150e1e1c343888d0105761d823b1c64d04451d861438029032a42c40de40b78d5e0baa053c16902fa3efc039870f16ca2dec5ae8b5700c20ad404081c5065e029c5c484a92116430c680828916c22d44069803d0752113c53340a781020184039870d0e220b045bf80a7093a02dc3b188850f3e1d8481c82408ec30b045d5474b83e208923a0c42b0a65078669781e08e730b1c3504687896e18f2225c68316390ebe3b280b683c31f9c386871103c2031c0df83af184630a460e808100c20ad42258c312186340414184a918362e54144803d0d0e0ea40698c188d0f11dc615444b859e30b21d7c44b075e01cc21d8b7088970ebc039844b08762dea225c71103c2031c3868283051234048618687075e01fc0df843b08951a1e39c81e088a3158c2f343af80fe07840df80c9207640dc7e983af08a233ac6458cf519d243a41ea86190d0e2ffc0798bf3218631a401e80190e66224c3b087f9016e40d406987a08d0f322c064903719ea33a430c86cd0daa18f438b87150e1e04bc7e08c450ad62fcc680819d037224e2228c6cd03c2032481b86d50c7a1b642288c971a42417c343835f0f6a301a343cd190e2a077462685e31a3a1744596445183c2032481b83af0d9a1b64228835f1a021b3436a863d1fa640ec38b87150e2612540dc86870e82326c5d08c3908ee067449247418e261c5424a87a30f3a1dba228c1e1019240dc38b81dd0e821142343c07f1a5643948428c5908ee035c01e904e83c301cc3438b5908761a1c0f08c31183a30a46118d010e2a1b6436a86cd0e2618f461386190e960d7c5f5832f092a1dba3a5c6cd03c21b5431e8687186230740398b591852308c68087150db21c4c0a783571842125419587748d0f01cc3438b7108761a1c5f990c318d200f4645806103c2423c675807f075e1c4438682bb050e07b467483d50e962ffc07981c900321ccc4498761016e035c677474b9916078467a8ce90c321b3436a863d00e62dc45f98ceb1a021c5c38a8713092a33bc0a4847703762f2c490468780fe0784388870d05760a0c1448d012186072c343843b0e951fde3b790610d0629f23a5c07316f6112e0398b8909522d94030844a8d0f072c03f81e1075e1b6436a86cd0c7a1a1c1af874b192e301c690905f0f6b0cbc53c474b8e261c54680849521860aec386871105060a24143807f0d9a1b5431e8fd3207607b43a587750f46448c64d8c5d08ee035c01e904f18711e8e3898715092a0cbc6058b91180a11dc30c8aba8eeb34043b7879d22461dd464d476f8e1e1c343b78a608f3b18646858bb10eeb11dc526476f94ea113c525474b80fe305469590e5210a3454079874a8eab1c9c590468783c23f4c81d87110e1a0aec14182891a02430c38b86870e83) (ReplayFast.packedGroup 6 0x740f050b980a2029285ac5eb0c0e34166828858a16300cc1d450af8ac21c2a5e1cbc300dd42a61cd83209b7b08243064d7d9b7a360c23a8d7c9b7b11dc23c8e189b0b36f46c2832d1b611cb6117872ca14b159c385509d8aca1c2a6dcc3ef1b7121fe43f909b905213c284cc6730e49376e2aa85309ba7376c6e9819d1ad1425e2ac84fca123181c847c8550f8d42361778312a10f1bf43a050858b26152466250818d1a2124853507b9bae06746b15075841241be2f58606a0cb0efc1e45061889e195a32cc5eb0cb1417e227856ca0b313cc18990578f9620aa311c6230dc11f6e43387daa0ab0dec822505390aa1812827c2091e7941361ba83c699831ba466045bf806601c485985bea08b1be4385503f8e460f3281ec39b078d368e0cf8da28aaf1be42ab870aa0770b0c81cc1f9049540de7e6901ea06b0af4815503380a20282817c14109aa13f42198532a05b07fc10086e0a05707c4125502799ca115a1eec3dd09aa190c20a501b8c32107280bc0f31e8d34ce23584710b1e34ca80ac081094e08ba69cc0d501be34e2107c25703de083a809c04d201f039c14a80a0a017075c1c6818ea0130aec14981f304fd3ff63938b449fe3019c7f84c9b89ba326a7fdc5eb0c153fe623b84751ad9302e60584189fe301ac2974339893e30ac20e433186621ae419c4fed806611dc0444feb8ad6114a7f3c7830eb20222490c04112413f7616280cc9fb703bc0798d5e9faf040c0cb4f4780be3d1a7e9c057005d3f462fd86ff0dc13f3e05f80bd0d393f0635482d89f7f075407e81469f7b070c80d81349f730be41d183229f570e347ad4fa7857a0baa7d2c0e701413e8e2ce809b03793e5e1e681db1f1f0afc1df4f2589763c927a8c5930bcd3cf62f486069e6f133c29d84f29e63216c4274f2f90a2181a793c5e920a93c1e08f83229ceb049c6dac3750645367e2c987249a6b164c27e4d3389ba160a693c0f7031d348626b87d29a33135c27e4d158cd61c92688c6051a0f2134432480b90161202682c7cb0621340636e861299eb16c42ef4cf3901e1202677c58d09ae13fa675c82310a2181435d84f099d3135c2814cdd86ea0c9a66bc70106b1334e2048cd189aa1402665c82509e13326433865a998b135427f4cc187361c9265ec39b064532e62078612996b1c040a08358995f14e42ef4cab8be619a2653c58f08c21602651c5911935202e430880a993f1c040a0854f0a61326e0c3858285cf17dc2fa802e85bf0b7c1734c97872e1c92649c55d0bbd323e09084fe991704340d24c858f660a3a640c2e5079131f60ac81b698ef0b943594c6985e20e0a630c1f3050131760408c58907f20fc6264c598bd6196a626c4d10ae11e1e162838d211911fe23f880f0f0d312e03087ff20823f0c823800f0475311604084a9045d310600e8220987b163c2c34ba7974e187a61cc051013d30d682e87f8985f037406880db1b6930b620d8c2b8ece01ba614c2b10755308e37486e5044d30862fc8668983f035423c803f0115306e06a8479007e0ea260cc5970379305601c841b18171d9c0384c079b3e11ec73a4c05808a027a5ffc5b909ba16025fec1d501fa063a24bc67d092d2fe62bd8f0a97eb02fc05e891f0bf21a725f9c5630bc9021e0438aad03c92fbe08182fb031d2fa60e7832f203d2f9e26e858b0b6216025edc2230746088c11282fd06452f5e06b803f08f6022a5e9c18f032604142c04bcb806e01ba3d8c6010f6118de01580f901f610bc318c6310c6e1b821f2c59b0e490f8e1f283e30dc12f0e7e5823a854f0a9c0d8904a977f20dc41d856c976b13442b64bb183de298c7e5823897570be41904ba1873e0f1a5cec4b7085d2e66250822e972b019c0ed80cc972300cc23d8071171342cc0444b7f8a4e170a5bdd0071fc502de16080b696ef110c0b04b718bd2182a5b6c56902f52da61da80cc96cb077c53a4b618a9613543e94b5d8bae130a5acc3d108312d5e34980cc96a303d40a34af983ca0224556d05d0f1d2a9e25d891e94eb0b3479b4a67a046130a1bfc2f106fd298623d8088949700b41134a498bae07924d1c629085d26860998fd10481006679f801883ef07dc11249398dc61c9209bc511026d24862778112923f0b3434f490b87b210ba47ec5990e4923de05d83be91eb1cec3e048e187a2106a46ec405091d226640a84c2912f1d143e04895a18201c2449cfe10ee122463a787bd05a50f7e1ef83dd0dc1123602782a9091a0282445c06f1f9a23421aecfe100dd0d561aa86d306b9221681e841a875301f41d4468580c21a12441c06111f92206069904e85b7129416d473f80c61cfa43bc1231e4d21d606e84c2889b1284226487385620b623b5c0f10ed521c603e90b490db1c447a84131838604c2429c1c3213105d624f81748b7f01f487e407380e616fa037c05d00dd01d602e807480e30174038423980c208e2045c07d0115023e03e808e82f301fc0bc417b80fe05ea20dc0630835021e03e808688ab020422a441980c6106220fc063083d1076031841c847b018411e424180c2090211dc061047508fe030823e826f017c09b413380be04ca09ac05f0269114e0408452811301f4044408d80fa023222bc08108ad20de4458836909b222c42947ad912a1eb239bc8850e6d20c644288308edb22143b6422f9122))))) (q (q (q (ReplayFast.packedGroup 6 0xbc2038498913b2f945f085d1179114de5db8bbd0ba22e5a02dc6c3088e006c033806900d604b41af853700d601a4033806500b61b8c239849907da22d445b88b9113a043439488ca913b01a4033806510e222745b78b63065e2d5245ccbe517c22f645e88b530942035c0e982b5216122de5d48b4f17162ebc5db8bbd171e2e7c0e980dd095603bc28882b51e8d22d637286e3116a22e48dd88bb116e17ac32d84cf1996219214fc459052a0a7c04a91c9a38a0f228e3c6b320030b1c80051b9a37217242eb8c54a38b0b1480581d7004603328e1c6bf06254706163869ca37f46e469151bd8dde28228ddc5410a76288a8dccc530ba234b288ac0dd2229021e069808682e703740b945a784ba169a7e0c0e31f8146de06c81e48673037419c502f8a9e40ba31bc4b90c6d0b6e06e82daa28700f48a14e8d84ba3a32881c1cd2205436637390d8841f00dc107501b895a406a530c0d714c12e4606b8b90889b0384226487381be21ca438c03310e146d62c99096a35f16448db51a18b1a46828b9c05722e5448624e912091f7076447d516783b24562783c3a31e0d451e01d91469db3167476c510f86f642ba868c1db221d3e9e0748fa69ceb0e6c73a4c9b8b22326a098c05f026141fe3878711032a00ac3868193019211c40eb80a69ec31c44012870d20fd32ae3368caa8af707642bd4f178c4a459a62ec11f21a12fe61bd855691ab07645fc48d38cc63d82461c2c31e2d1f6e46988c311aa46bc3ed8c5ca35746ac8da511f8c32447a8dbc1870b0946d605091b3803e00848d8c46b01960a028d7c07f18d146b638f8c92a35702f405f8281005a11aa747c4bb1aaf0b1c0664d4f9aae353c12d8e8e9aaf094c12b8d569f5f3ebc03751a9871a0f228d3c5590bcd22ce03e88b311b24696106828ea347157c27e51a1830e45b28cfc1f104913216642886aa33b2134303519b86020d5a8ccc20b0c0d465e2a584fca32b15542975193857a093a8c8c029003a089a8c7c1f10499463645f823ca317036c88f51898dbe0d6a8c3c74700e146167e68070a3070bec1ca839096a32d440b35181896a0b1c332869aa23f22fc88f517f83de095411c517d897645ee0ef85c0a2f3014c0964e3d87de3fea6d1c10d07de2f726c9cd931b4638f28bbc59309fd45d637886ed168d2b96149886c95732b941f78ab88af704142bd4a7580ca039453a4c0581ca30128b9c29322e318448b7c1f3044945b626b8582a2d7076469351698bfa00ba890c3d308ea114a7acc1f91eb1243e082857f032d241619f8786920718ac12748fb896615f42e048ef87424482476c8ed11de240c105890491df081c104890e91db23b447d820d11dd44e62cb83a522711a660338353069607f437083e9005d1a5e34b80cb0d31459e36786c70daa1b6c0fe9165857a092a8b1c0510139445e30c9116a2c316740de515f8b32140a062c0c501861aac34e515d89a213c28adc72711d145662be8190a2af070c06f8f46a2ab08843094d938342066c6c95153852a0baa8a8c06702c5453e0e8914d8a2204ca8a5c58f0929452612b87b4a28f06840698088a28b1b6c28151438516022a8a0c82b0f960c6289fc77b109616ba89ec3192277423c3064bb184ae2ec2817c701205d44e633b8724a26f070c0f448058896201289ac79303d144ce3fe90411e7e411c006813291030acc03f8880a2530ad488250559f120c6280bc67d1e853fc6803901e9dbb11843344ed98cfa026c24c4e1387aa114a6adc1c9202d30b6106860c919b19d4335846a917f005c0038c2c915f00e403883f50fde1d221bcc56706f122ae2f4860491530e74453c2e5079922962c78cc091471d1c7f48418914330d404446f989861cac26244c18cf61c921bcc3790df23fc21bcc6f9117e2334035806900ce019400d80251ab638bc7608ef30982097412b8edd1d3e0de43278226898301ac03288a7114a143c22286510c9e19241f688af115222ac26085e91142181420188572136228a45fc8bf06c2019c0328164917f01ac03480671f0a41541bd91291d5e1c2c76c8e130dee143445f4c1587a23052898c8f50621233646685670df144be6828f3ca25b1eec16a46f98df20314060806b00ce170c89685c0919f0bbc10585e91e7a1bcc7e246f9818a030437c85c2919b159c77e80671c5601ac466850d1ddd2336033856700d614bc46748bf919a22fc11a88a4a25b13742995129818a030482285c29f470e947d15127872a1c92892c3930791448e2c887249d1b096c12b8e8ca24319ec10d8d01064105ce3a687fd02e530a60e28c28a23f1cfc11d511d850e0a04180911b872e0e4288cc1ef222f0adc11d511589860d761ae8818a22718bc815510f85924462886c0bf017a1a82885c48522130f6c234457b8af6065a883c1fd04913c6e1cc8f1aa20715ac0bd50ff89be43f61f486e0a1f702e41ed8055005d43de2be8534a1eb04042918146a1e306a46934bff8b1e11645ff50e9a1ca1b82873c5510bbd439625a866107d211aa870c867107943763e5888f0e0d436e38883930e49436626a87010dc143562f58604a0b31adc35c9058a1a7165c2f150d186da3ee2867c7210e3e431e0dc81b7009a0282862c81110ad430e380852c9a2317ac688865682370bfc08d8324a1831a0c2f68656a17b0ff4206802e83c3) (ReplayFast.packedGroup 6 0x2562396c9d3149a11fe10682ef062d069e2238ab7238e27c40428d770ba6173c23f81a68347436c8d886c917be2f445f28b8b18b2160c03184ab00fa21ac0b4838d0f16068c5ec85d301a6071c15a872ca3630e4c388893921b627bc55a89c1810a2e2a4deca3b088e26f21d6d1ab1eb222dc22389c1021a0eb439489f5157e46c459848b387261f9618083b107210eb60868729238e3164432886b0f8a21343c587b3177a22cc1d6858b13d62acc1068e3c875b0df486d86c917be2f445f28b8b0b06018c2558169071a068c5ec81c701a60eb415a87e4a38f27c45938ab72363162c0428b8b21b5270651d89bd937a2854405ca37010a0fbc4058c58937b270432d89bc990b08340428c8518b1456e014802b236145561f483db22a937d6027809e9903082c4dc464590ae21643e58829062e1afc27a410b80b6042c322839705ca030c23583e71b46162c6404da395ba1f6e3948aee8217042c322c2e50186191439c8c7682171f6c17280c302151f6e02d87db1bea0b94061846b005600841ed812d16961ca45988b3b14762afc4a88da3238d37d61cb8df50b16471c3648c818b060e346404df580b61f6c17280c308d600ac01083db025a456c5208df5021a25526fac46b07b6111c59b8b41158a31641f788651bea20942e584f6a2b709cc13784470e5228c45598947164e0fbc0868c5917ba219460e87c50aee2ef48ad8a6ca38f162c60e4c9784163cf262acb250a762c024c0c3ef1ea5196e1f7865a916f0f84258846a8fb716440c38c548a6f14f4499426d859a1aca02dc26d0b1e1c3c29b805b238e325c136858f0e1e26048f388b71ee61f6a8e3cc9704da163c4c08c1d0dc647ba64bc26d08b20b948e34c31874e309e1ce8c80983b1c4464b4a43817e11c2189d0a106260bbc5214ad98dfa18f24bdc36506d225ea532c01d0042064406484708fbf219442690d480b7016c136c26d0b3a0e9404d87df14ca47940cb81b88fbf0e942ce87110e4a1b8c8ec90d323dd09b67a4826d045643bc532819315b21f7c6578f150b2a24c45698a8902de0e7449c86cd0daa309c60e8c310c7a186457347df95b209b422387df116a47343938a9f164647544aa47df84da2b648eb844723ce47ac32787dea39b254c59091d5153920fe3ee83828fbf20fc5938c5910d61f7c5488b17128e05bc634483f8e56254c5908a9d167e05bc41f8c5895b309b48778c768c831904395872715b5190656c872915d509b638883970c8209b4657859512723c56576872715dd32be576872b15b919061cb871104da3d2422386410b2a3c5449c91cd116a2e3c36186e50b2a47c43938b2312aa2d04268810d18b221944128caf09e547c64a98b4d16422cfc08684d118b2219441284f30a7214f42968b0e8c83479c32091ef9ee62cd43938b369ee71cac3948b4c8c83111c8f58f73162e251c268810d0c8221943e2882509e614e47c28a6d211a47b61b189ac8c832cd462c90c1164e19045964f738e56254c590810d1ee62fe458751eb966247a63958b48a3cf28c43958a3ea3cb00a40158287019611c2532c0c7019229928f1c86718b147860108226a3bf137c01751dd828246528ecd1d918ed476e0b48c4ca3b312d423883db1db1475e2ca85e2a3ab05bc62687dd18d1474e27a91d19052215a8e7c4b518ed20fe41f8868a39b16547a151cb89c200ba8e4c359238b07548d4c0fd032146664448f8910460c4c35f84f29ee73c147b98f36a2b70ec488e51418bd64662858c7c50631425601783091ef31384370465b8bd6196c3024ced81c643ca664cf7118992d463618724907b332441e426d872e09bc17280c308e2009c01091a904da0aac17282730216089a136c2e501861c4404a8487019a3d0c1da86cb2235030e25a86b280b7030c02d418196a20592061cced08b2117487c809b074a163c7d181b9074a06140c0909504da0aec7bc80c2a12b0a1c06681f31f7b0b8c1554f7980a60aaa790cc691a0f3de4849465b9a0e196a676c58f030e3c842c1405b80b6163c2c1858f0e1e1b247a140c3850e030c0174ccb880a184a62ac5830d921c3c64b4c4380ae12625dec36521192ea610e861280b7260402d4b8fa12a2d2a4c0c58f0bc5238e8ad88e291970b1c35948b98e4e28fa45aca3f053f1c9c520405b80b60a7c2c7870f116a14dc2c7844702d228c424c83ed16622c9c2f5865b10ca21ac42687df1ff6082c6348980916f1b8c7a148b584e6063402d829f0b1e117424c88d7080e00ba44ec05f1f7921c61b78354811f450427b405b80b621c4047801f003a0a1c063818e90e302f405d82870052063a047c58f0e1e023c29bc6e51e850ea607b812c82171acc163863f0d41023e22c829f0b1e126402d870f08e60e748e28bfd05121c9445a808f0216471c15d8287004a00a40fc80cd025a06fc29b889d00760ea40d0893082171cac576408fa38a2ff414488cb05760a1c01481f9025a14dc44e803b021a042c438808f0eae406445b88b92371232e15588bb83e6089a45cc431087e2dd45c1914f16a922de64c8ced17d2302245ac725051222d415d91c8916b47145fe8287004a00a40fc80cd025a06fc44e853700760ea40d089128753313c62a8c4317da30dc06b84a100be0ad41d4405b853e15fc2c7845d0e1e0a241cb818d071e0e34139872500b6)) (q (ReplayFast.packedGroup 6 0x476e5298363132925ce1b4836512e5476617786ef0665324e64991d58966170a13cc02504f2033253cc6ef0dd629e28e7d1c70721060e0c18a64a39b278c85589dea38f0c1c184802ea367032c05f82eaa3630aec1404a578dda1bbc52b48d391a61b828d6c1131f92079284cc6e52131408602f9020a347166c090855f0a09468609081bca18b0ec41b7919aa163081c188509b818e077c7b44f4d82d215c2682c3db08dd1e260b488b28ce71ae4682405b80b61e243394c9380b6163464986738ca219cc85b4c1d8cee3072339c6510ce5256610689588bfb1bfc2fe86e09e370134073809c94cb3d341c846738ce6016c6f78a6492f30d941b489789bdf1b9c33a8c778b32436a4dec59b0242140a3c4c593192519ce02d86e7088e135c2c691a121b619dc33986750f1231dc51a8911142627142f58085137a0fb427e85590c9526f64de90c498ef016c8d08c7718b21b9c2c691ad21b531de02d87890b1a1b9c86d86770ce619d463b4af78f8a213418b8af70c1531de2c684d7088e27e45628b41041a02142f590c507da468a3c4c78900b6163437390db235a192a3c4c05b0f12163437390db234246b40d3478980b6163437390db235a135c2c685830dce436c3398169088e204c32385eb0dce436c33a86770e522acc4f58b2d010a08348628f3d07da215c2818789021206925dec6fd0dc12bde1f681090a052bce84883188217163426b805700a6140a02dc65100b6042c8eb8da28217042c532c46d08de032c25a802d13ea0a024c8c20d040e26424fac67718ed270686a909b10ad196e2678af280b7016c33b810b0cea196a409cb4102d71ca4593405b8ca205ac02d881321a62542409c05b216d20361b1831080b7194402d480b8e223c6a02dc16b0216202c372805b138211bc86d91d70b3a3162405c16b0216016c40591d70cb5202e62c83990cb6167438887250c96111c40686810d66088c40989f91682083463d880b18e9204e17087110e4a111c3948b27162e26b44f5820d06d241bc631884f07863dc48ed8f68901b20344fc8af7168120363948b2715ee27aa405c5cf166d192e4348a4089030fbc675416b821605ac02d8481138211bc32591d7216d1206328816b0216016c51d810d03322cec4fa8b4b0e522cc48eb846d08de2afc05f802b00420f6c1f78085014604b46b6416b8c9a042c240805b23ae202c0b58651021a111c59189f916822cdc10685eb0c0e134442788571ee220a42b685cb09e5202e0b5810b00b6196c8eb864d0e5227ac2238b270bd608348ea8b2713d6083408681991e922ef432388b320762cb453283a90446377c6f786191bcd196e236846f019600b4140405b8216016c8e7846c82d705ac27bc65114811206085846d08de032c25a802d18ee0a020b5c10b0e5228c48eb844708da11bc50a84b518ee271c4e0880a8217042c240871f0ca205ac6d14481821619d433b844709ee12044a886750e3e28ec32d880d10262afa406c6731675196e33b89f48903042c33b867509ee120432d880d236208341f790b10ca21c7c2f18c58a363042c33991b10ca22d028d8c10b0e3e19cc39491b2901b120432d810b0cea19cc55b820d101942c608686451ff520362f591cc8cb7042c406865b216146761f790d48cb7111c32d50c38416257a1b8c30107621bec1b88f5906ad42c633a867713a52036339867713e11206223810b0cee19d427b90b12186467448983ef010a1204406884d1c7a08244b7519d8cea2852861c673146d42c60858677138d13de38f84f6990b0fbc3024af78bd608348ce41a385de1bcc39d410b8216068c2c785e30e222bdc6d14abd85de0c42085c1a30b1e042c37290da8aff137486143ad8afe1b82085c1a30b1e042c1d685e3157a31660d389548217068c2c7810b18b22af45a54c598e52178c598410b8216068c8d8858f238e476462c91e5041a163c55e810d0bd6321453f4c59821a111c8f2820d21b60ec43618f5918b2466c43283612161479655e89f8a3b3163c55e8b40a38f163c39491c723654756340919d8cae46744324bbd8bd604348488bbd06320da44bf51c78bd61ca48e3820d239b4674223886518b1471e2c785e313d546ce2f18b26a363163c8d8858f0e220e4c49c8a40a3631ca42f18a30a3571bf4215852ca18b1204862860a90270fbc0428812a2b71a043595155809e0292852c361214943f66828e3c99e70bbc1b2831099170f9c87e4c8585de424418b4959841625625ecc1c31e8d2bde1c98938957b1b8c86d4813821a12044068813104a1e2c27a8c8b099a05a42c149f38a7a150457b49c1805a00848aa49bd841225b2435c085090121a63948a308e5b0b3c35944f7a3560e640c381b888ff1b2439241a3834613dc23f893089ef068c085864d0e5a2ba422384f690230214147472d8346287a27bcaa513ba321457041a38216193422381a308fe254423f894b18b22194426892511da38f223fc591075b061c86d86c90b05069e39489468347042c8ad864d236646ac7ac88b7088e066409683ad137a04340d184f70aee069c4598abf07de27d423f808519e61f1a27bc3930e2224e486d89f313822af223fc9f508fe29ea23ec7cb062d068e08686a3088e068c2c585771166069c62c886510d21f14426882510221cb41f78e3d08fa13dc105820d0baa) (q (ReplayFast.packedGroup 6 0x3a847468d54a21f03e407d86e0a1fb19c43868724892f167424b4b2b935608d459550df8dd62c1a862c5970e492da61d98b689ff719c43868f818b2e3d0a013c01b004e0194035841508893df629c85e69ee744ec1884f5f8e4e29f27acc6ed161d3c163778a7c9d2f061c2c34e95841a082c4ae4e8b8b2e177a730c8890e0d38f62688b209b6b0ef47ee4ca38b2e412264dc5970bcd324e63e85e6989b437c1e64bff83062bde2cb845094af02fc2e249e389a2134c56641838306481c13c8b26906f07cc7c042798e5209e21b8c53f159109e60c18371240e2d020c1c371216e2bdc4f1859b0bd609e40c1830105da1b7c41b89eb14da08341b28bff07da13f42a58ca314ad2ffe7fd831095ef09e462649e3906e2ffc13c818306021b2c17683711b4647bc4f58a6d10ca08341b290fd156520de0c182fb06e2192a13cc83704f120f67b283cc906f1ca45ff8f7b17fe166c2f5818306020bb436f83710732328c57b89cb13be278c37a84d3106e20ec41e91cc95ef0e641b8818305da0bec18085eb17fe1b7c6518c930b36083457b883b16463dcc5888f051bde113c5624c938b36281c51186f5144e134c41b883b215620f60b48f7c8307060c13cc371216d060e13c8f7b0bd6060c13c8db5107a324c4f5483d86e222cc0b491ef15fe2c5c6f784d31566113c41e8f0c9927326c1068c930bd6060c13c8db514af295c57f8b1714da134c7bf4c93830631361b88b368ce719cc30348258dfa1b842fdc5fb22d11c1633a8403091d09e61b890b717fe326c0c183710bd6209413c8da3162e1c144f58e3d09a208347bf8c9314d909e64128bff030609e471e48258bd62ffc64d818306e239846d191ef162e209443284d1189a29b4377910e9cc317ac5ff8c9b0306061c13c88b31946295c266910f14d938f656e8e098a7a2bfa6dac2791b69326e0c192011461060e394818299270ec43808c92909b207c3cb418397fe3dec71e8371030622cc7ac8169218a1bfc58889f9168e42ac41d884d209e26e20c1ce3d06e2326c0c183991c1229040b48b11215620ec5a584d30bd6489c53f4e098ad221b41c885bb162229045a589f914fe0ed47ac85a309a617ac10682ef0dea051c74586c11c121f2c19683109c7b0dc471e8b2304f30e640c3827914c938f61b88bff164636d626b8ca2993736d464d4cc58a9633126dac399025636d264dc72917ff0dc49038b4106e22ffc59b4c4d87623a525ffc37117fe27e213cc399030e00b41c883b50b22326c26e85b90b0e09e47af846a97ff466c905837117fe0bb436583010c9642dc7b9820d14fe21945628e3d10b21f2c188836313712ffe8cd920b06e2192c85b820d17fe2c8c7308a7f116605a474b8ac523aa313274bc3b106e23dcc4328e958d86324a730c37117fe2c8c7b9920b0c96466c90382ef1d2a05a411189b906c60c443e08e611ee2313274ac37117fe2c8c7b990b72336481c1cc886d14ca007c0168e61158a11bc20a8e949cc3219461985db18e92ffe1b88f730732466c903818710da299400f802d17fe2b1420a83ef1d2e176c7304bff8732061c5328391076a3d7c43282790d922ffc65151e3859e0a328ead2131c7946be33a8498977b137c2fd8bbca3370dc46d1513191be130a3efc7df0cb1443e17783650e76221c3834f7f85de0d948984c9386de466a432c67510150dc61b89207164e0dc4903872b0ca22cfa1b8d10f17f20dc23d7d05709e90dc61b891e90f5e3dfc6498651146247ac6578b1709a217ac57f89eb14da2acc37a820d05de3f1471e4825a3c62cc23d7d1e906e20e64388859d23aa47ac65785eb104a2c5c2688f7f23ce0dec1e682cf15fe27ac536922d0dea083417787af0d820a443e58083062e04240de48258e220e642ce91d5195e47ac8f48187244a3d7c26686d10db61b7c1c88a65076a3d6413c8459235e12dc25d863d219e1964432882506f61c2c90481b6a3d3443c8f450c3841a430a8f4cbf906e23dfc328872b23ce47a45878aed13ee29f410682ef0bd61bd4267922aa463474471e4ffba11e3fea917c745109d3a561f7844f1d29324e37192070b22436c33f8bf91925466e7ac919aa3c72c5c55991e315b9060e1cc8029030548b65368aff245a28c2915c73b109e41ba8fdc09922c1433e8fd8b3499270e640c38ca30dbe0e441da86e30b22436c3888c932456433c8d7510f8b36443a916c4d3244f0bbc37a8836a21f443c3689226a187430c4e3522b8b3a4752914d0c918e64482913c1210ac213fa8eac67512710a3e106828f21371e8418c4ca38b22061c1cc8ca30b0e426c8ea5225830e0e6461e8ca308b2426c2e15223841a42d2910c5ed0de61a0c90fc2350c3d487621083eaa437100c8d15219896616f2870c4b5191611c232bd0e10cad485e27a91d121a948561068abca3c7113c1f7915d23c6209a909cf71109d48461f1842ea41f0fbc8ae920da3a218324e0c3ef1381482e17d9200a413042429c84f2a40f193c8fb487f899e21fa469c71111a5481605f85c2a19f170c05f90cea407137c21183eaa4030dd478351ff896611b28fecfc70ff1203617782071019430622790c0a3f71a0c59651f9896611aa8fbc64d23dd46c60f991b0a3eb0dbc65a51f385760f228f8c36f23e131366268ac5089e2d2a8f8c3b107320f1a8f2c083051d) (ReplayFast.packedGroup 6 0x14e499149d5841627527e2c6e50dce1ba456a898f04162862302cfc50c094d0616483c4a67f0adc1578cc6a67b07bc157823aa6731d9c03a4c4f8a7246e499c8c4ea6773fa43f653398b9a175c6925337890a1052495c6e50dc624ac4a448a181ae4a7423b88a0a66b10cc5b9533381ba49ba997c6e30dd24cba998c71b03be1782997ca230dc61b9c566810d12694cb637186e71b454cae4a2810d15b524ae37286e71256150449f53298d861b24033806b0a654c9e4b3810d11f14c9625d852c8eff1c6c38e877ea6471c6c2f3529780824a5a990c6e70dd224cc510810d158d4c7e286850b1a1d3ec60718fb086bf1bfc1af531d84ee09f4112521f8de6487a469c38f11aa234a98dc09105550f9637383a507c94c66105836305de42d298bc63d262e0d1c37053178592441a98ac3e70af211c2887d10f005d4c4e02680a4a6230b2419e9106a61f0bf4190530d8b32103c27e4c21897612cc610524183b24902985c23505ea0cca984c4d5260f1c040a08532a5fb1b9c387858d0e4946b607781c32359496e2c58597032148be022925a993f135464f4e3989a217ac1f78605089e48ba6c5d2fd1b16067c71c53058d5e4602981c0f701f6160a8cbc4d5232d4c063488c20a5ff1c7438d81b6a5fb06846c54d898342066c6c4511f83e20d346eec2c904913766256911e9bab14349384c17838a03843b44b978b3214125c9cb97182e06845c94b97833e066c5cb4d9b9b3635926e8cd751baa06746ee4d9b9ba206746ec48859ada35946b784ad03de0f444424d8b9b36066c6c552fb935e25b4106895c9393081c1048a34937726ec5018207139126ee105820913752ab606981a1228e2ab40f552f987360c741e652f7806e01c21a1c24f04960d0c0fe52f58e4e254a979c0f302654bc61cf81b8a5df40b413f52ed896615f488452eb89664422974c1f925cf18ac12552e58ad206425e2c2b117894b8e31286e08fc741fc3f152e18a1a150a96fc3d5094a106a96ec03300e14a1e94381e887030bd41c052db869a0d041e552d9894612b46e04fb185663ec47e052d783862aac80f52d58b26469a3fac7f50eb929260708a48a5a707e4968c2c304914b3e25883e1085d4b36111874b05f20dac1cd80530645312e625841b0022005c34252cb87b647e2964c4af0d1d4b1e2308c3ca58b0b2c12752c3821a4232960c14102c919ce35a8672a25b036c896806ea57f127426252bda39a00bc08b8322a4930e5419247dd86da0be492487dca577049c2af85009f7304ac7dc52b9896611a27e8c6e91fa14ade1db83c4a56b166424c52b381861a4c33452b18e4613fa957c3b907954ab61cd8baaa557138429952a986de0f2a5d5c36b17554a9e4338658914b1c3c452518b80ae48ea3eec36d19ad15be3ee856e9ed30abc8c5480b87320e44365880b0cde19f47b4473181c61cc23dfc05d20090b5607182d5098a207c3df52a5844244cc7ad5259806a03c40cd80d902f24964038523783a2142c91b52a389562d62950c49f0a1a2d6294fc2c301994a7625283d508314a6e07881c102f10806141827f040219a28dbc5cd038e46da94cc0fd22cd04de0e88136a52f0f4494ac4ef07e5470633291c0a2db16348b65293838a2252948c0db00dd04c606c8131006a4612947c74d00e14a361b7835aa5170e641c84c8f8b36323a944c66508d542ae0b790aa912b036444a5287a06201c2942c59b1eb93d867b080c10046436c392839f031d49e62af9278a5073cc431052818a22302a93fc8630cb149f68a28612a4f70fb4222527988123462457c3d1115d49de31c86b6a4eb089c1129273874248fe17c836d064505ce24f81729f830acc7e044978136125a193c3a3064d3a5e2c88e968e0b166438250ef8cca43ba65cc679197129d60ef8a74a28703548a15133872a48fa68cc58d1a311a9e38886a6a13b1bec1b9909c8927017c899449189261c7c24848858c32221488b5271838648da937c03900e1302e0b98f3f10a600540028c0aa4db01247c1526b85c60b74066526990a21832933c10d214149961d08724a2ef15748bb526385560b74143526187620a4c1e44fbd81223ef292fc14506b5497636886d3020d496e07280a0a4b33fcc3a45257873e306292ac4d109e9494e26b84db032d49462dd84bca49f032423680a6a49b137c1f551758276041a86fd17521bd492e110924983e23e327e8c2f91fa1491e34a82bb0d65491638883992189490e20084d90a053de637e8f78a483077c1c850a38e4a428c0dc4a61807e2982142c1f3050948fe17d8322a47b075c0cb4c418052310291dc3db005d48e623785f507b6184a56bc98f046a2b5a91bc0ef026548d617282aaa4670b341df522d85ca40a41e446a7805a00a438781971faa032435380a6a4570f9c2344a578176295a66bc1411f1a335c913c2c9049548960d48166a4270b343504d5b8a22356a568d1f90b0d196e4f1865b15a14826061846c9d1b1bfc8cd86e09aab00d40384d4d9aaa35347468e86a40f081c84951eb86b6040437051e9a3360d5a8eac69504fd06b60d68724a39b0bf417f802ea3370c0c8cd516983ba05926aad1691aa9466e182802e8d6f0b2c12544f18d6e13c20c2c1850b0d046e08d832505fa00ba8b4c26104a6354a7c6c7011f1944ee5449093143d0c9e08f83269aab)))) (q (q (ReplayFast.packedGroup 6 0x31ba478c02f031a473a463c67b08262ea242fc5f7042a32e23ddc8392266014c98e44bf897e231c1b0891e897f00643dd830f097e0d941b4885f021a267c1b081090e361c74486890511e124ae38e83cc897f0d8438e83cd06c21b8c37384bf159a247e48682dc897f1eec086830f0032042438d871d0dc6247c25f892b06c6241448b492b8e361c7437188ff120b06f4482855518f1247e3dd830f06c20064084871b0dca1c74374890d265e06f456b86e3186631e463a85630bb62bf2486c109028215540b049058dca1ba456b48f98e3641223ddc7bb10bf1c741b083cc8f771eec38d85e311f11eee1b081090f76217c0b3851b02b9217e1b0871d078e24140a0878710bd24161b0810902c2154c47cc6e30dd2192a42fc1090e361c7437481b710be2e4c489485f852a412a3ddc6e914491ed62e881c703d11dfe25a891e866f0cdc50e46218aa233d22dcc45b0cd114b63dd8fc0897f29741b1899c866f0fbc50942dd8dc61b9c37482dd23b6287216ec6e712e61b9c37489fd06ce258a13cc4270a6508f606e80db197508b60f78257047907ae56f820b1329043e4a5820b1201006629c871b0bce043c42f8539021200640af86e30dd207ac0a091bb144107ae29c81090032057c374885f021e07ac29686e709de019c38d86e50e3a0b7499a8279045a06f497f8fa3012e259c51081d504c2109c211926b082a32c216ec85f021e0b742a085b885bb1ba4371810f0032217c0f5852d145e25b419b825704c218842eb8c3b186e0b9416e824f147a185425f4621a5a6326225fc5d701ba12fc62492f70ece1072296c6e50dc61ba42968541146a25b410489c48a5b1b94374833192ce28ac10489be83d7043c42f84ef021214e400c81670dca1b8c374836f03d6088c5af8c3318d600d406c9323086601c46368c750ea2175c24f881f21ae28ba0f5c5390e36179c29c81090032057c0b3810f10be07ac198852d0b731ba4518452d833214e4084815f0dc6059c37484ef00ce1b0c38e86c90a8246ec09f852d0c422e4c8d485b924d624141e446218dd21b8c4b681990dca0cdc3108c6b0fa2013c1138cb103e21dfa310c6e90dc625b40cc86e500a2176461987d1044e30ec0f8825b186d0cde5ad85d716f90cc627786e30dd20cc4486854112210cc637481090e361b9438e86e7037a4bfc7d18097066e00d45b98b5f149610520f5c1090a72006442f84ef02be1c6c38e9335006a09e40cc81eb037909e6374810f0a72042400c815f10be1b8c1168a01145e1bbc3728a2b082e059c033812f06c21c749909327027e109c215926b145a0f2411a85e9074e18843a18330845b1b8c3748c4f0a4e46ea0f5c6e50dce4bfc7d180970f6a3efa087c85f09de14e4084801902be059c38d871d021a043c5d6822d037a4bfc991827903d63e8c04b83368f6b149c3da83d908291ed637286e918d633fc6238b730546089c0e38cb103e21ed43bfc25b19190cde3748337219a31aa19bc6e50dce1ba420a802d044e241456441eb8dca1ba41118b5f186631ac06c8c750866175c63681eb0f2605ca13cc53902be4bfc7df81d501fa1c7438d81bd0dc6019c37286c70d861b243c383c9052a0cd419b852d04f23d943bf875b05822b6432942798d8e1c642dc84b30976065c3348278866f149c3728c4f066b25644f38207134d08b65d68a4f0a72006442f8c25045a4c8c08683350dd224ac1059326866b1b8c2e385411256082c47f422d8dc60434116854112a908b60868539066a08b499188f8866b1b8c9918944845b14e4084815f027e0bbc0b386e9021e0434033812f06c21b9436386c30e3a1b2437787c3066a0cdc1d3822d046a0f249918ac91282088c2158ad9264a49aa612c85f0a721c6c99785410bce4c825d6c1090a72006456dc36f02cd293e527885e95af0a8c1114ac996be30cc9498c66949f1b8c527854114fd2b1e35e8310949f14e438d85e714d9275612d8dd890bf14e4084801902be1b8c0b3934310be293c37387da9323175c619495793221b9437389d512ad264637286e71321293e033812f06c21b1c361871d0dc61b9c37486c915b62b1c50c8fc5027e05042968a4f05de1bbc3e18337066a08b456b83a715b20f2425d8f650c81217e9a186e71592313c56e47c38f861f3a3a1c74310bd2b269a18539021200640af86e30dce149c5668729158d232606c8070803314e400c93232659231e37186e70dd226345668369142d006627788c700321b94371843b088233dc67d849f0bae03840f587910f2e410440f841d0992185435186528033066429c871b00f601e4084801906c20584032871d0e3206840cd8441175a309404e8c05238a0754247845924d60f3200cc01909de231c29c871b0d861ba4364843b0882333467d85e7029e175c600853324e2070c5109019021a1e4452448c78882311a00cc5390d861b2400c88c7159230fc0a788c895934d0c00c8fc50bae2b240a78cd49593231c29c86c30d92232621d8532918f1b9437386e9131a2b241058a1680334d0c9a2801918c6053c5f892710ef620d42a185d718e9006637486e50092089c0f6843b088200640a78ccd19aa333c2eb849f0a862d647f4882c803314e436186e70d9214cc46388c9158e175c67d8d09181201041e880ef003237529a2c6e50dd230cc02488baa687) (q (ReplayFast.packedGroup 6 0x18543158d79095a30546b680570c2249d29b9c29305d54dc62218d36a6df12e4217536d83b6051a9b5c1c31ac14d861d08f868f6b03743da4fa7893a0f4c22a4f178c5e40ea442cd6101c2105c22184411aea35b444285d707a23c5c6e286a30d52359c7d393611aba4a84670cce1226d4d866b085d701c2127c9b5861508361ff43c992d326c207a29b5c39d23260d041a683c69e2f0f4424f881920821fa420d490f9ae63c5c1a78b8d17160d1c37084411ada0f449a38d61100e35c420d87fd1e7e243a9b4c62b0d6d4d9e0e7805f065e2684823906d20e6004c12049a1801a003c4d0536585924d8e9a58d6499db1aa46765361838607146ae834d1ad543d60748d37006e35cc06780bb171a2e2c05a849d093e12842518d711ade35dc6bc8527259e43d431c83291fa6359411c8fcb9f9601ba9afd2931ad14d46283851126a14d7603d80eaa6af149c6bb5025894240929aac1df0cca25664ac85c4a6a7169c993c3c31ad1484632a8286a3d310ec4038d6ea2ff1854357869ea23b019407480cc98334a642be8c1907323ed256dc06d15b50eae03f80ad0006357c1d5889506fa06640c7486f819e02e43b892f700e209746b180311aca07c491d463380da0d840ae833b0282059c6b980cf0c6610c46b788f310021d443b892f700e209746b180311aca184499346339ae6358406780bf017635b47fc926f0e8e1d443f5881f2242130c2b485c70ba216f46bb43ad838a0ac41174353869a0b2c1a58353171a2e2c0fc866510de438488e8633075921be16581f90cca4604870911d050221bc875433b868a0cec1a28d37015602d40a0832902a635a46b9849f093a128c6b78d711af210c49678d6d0c2a18e49378d650e8e09747fb823e868b35cc0a7814100ce127c24e84a31ade35c46bc83e1259e45fc37f863900f247a219dc14109362e345c58167068a0cec6b9849f094635bc6bc8629242145fe25084a31aee35e403d8b649fa7098c12b8d69068235927e7c3df1fa5201e07083d500c61274040806526aa359c974917f100e206482381bf038a071c0e181c11ad635dc6ae8d5f1f9e37149a94fcf893a1a8c3548d7916ca3f3c32a84570ad247147da917d073230629aac0e107aa127403280e908823fe49aa8d7726ae07140e181c11ad635746af81511aea2d945ae8d791032410494e841b0a0e18647df834d1ac94d5e2208ff926ae4d6e2218d74a6af038424e85d716ba44d440d535588823fe4070849d0ba2130c40c904126ad45fe820929d22fe4d546bb517fa5d212741ea90410836185494e850720e64d6c0e281c3038235ac6ae8d5f1f7e053c194834d1ad2359430c917f04b208e46bc8d6303da2a9c02488a925494d6e974849d01c2018c040822f102a110c070849d1aea2d742208ff8a6b302f405f869ea5d30ab415782b31aca4ba46bc5357a53a4d5628885091aba4d4e0a88d74a6a3051c6ae534f81ba01ba993c1f124e921be2bb8c1c8b4b1ee46b280e3100620544379041095a13242d287e98c2a40ea2d2c4ad02ea23cc20e87e91ae216949938d76a62b12cc98a490f86520ee41d88d61121e070c7ed901ea69b23446af534b9ae61ee615b8619095a038c35489d51a6e1ee412c8d6902b635d46b08dc51032207482088490836107434583cf07aa1fa428486551ae235dc259932d08d51ee69a487b91f814d2630c84ad208241cc20d8017222d275607182b713a94d1e24f8d72a68b038c6b95343894635ca99bc65508d54cd66bb932f838e35825e1c003001e2f0a87ac14721ea03fc3185105a20a3572996c1bf038607046ae8d5f01fa15f494c819707324582993c49f264e21bc4019041102a106c39883d108e64cb46b6532785661aa4071849f0d161954993841b2082206426485c711f64c92993c3cf264e3ce2996d2eb264f15f4992cd5f25ff07046b047e980220acc35480e3093e018c3b490f3103e1fa426492ff0d164c8630a8619263b40ec6b252ff88e60f546b883cf0caa47e42e7c5cf1aed4afe3c680e102a21d946ba5293878635aa311c6270c4549de1d280910379476e2eb85c91ccd46a6325810d18b1374e6c58dd29c0b38042e48e04a28b27e44f5854113b943e64fc90d78e5227aa83dc52b0dc1418609f81629bef41846fb84791ae5418623d84751ae10d7606e835d186d366663c8bf118da36645e64fc596e630ec5bc4dd5897237527bfc6e50dd207c41134dd5a4ee18e4016842e9ba3070c28681349b8b127c2eb84c89b33143400c4d9780ae10522dfc0d10b7d364e026812c997332e42624c3b80a21b943738c3a9973205c6398454989301540964c3b87b64cda61bc475257d2ea606e84c9204601c2592c01903d71b8c37386e903d62c9429d853f14392c960f586e30dd22ea47e241eb8dca1b8c0f58fc50a7a2c94612c20b135507ae37286e30dce14ec29f81ea97bf14342848c10975b300c6868bdf263e00625d4c53d145d2e4e46f84c495af3d1c2498ac9802a1062527c1d90aea064a525c103031d120e241857325d528f622780851b8928b62f6906094571bbc7bf4a01899e14f427949fd9b2637424f3c409232d195e22786570ad926fe83d8dce833f365c719819f1bad1e863d0828c92e7067c6cc49598b86162c2c34941833a079248fc4dd0b1124362cc840f228a32e2482c2ab21f2) (ReplayFast.packedGroup 6 0x35ac15b8d7901520ab4076802900262e345c584bb1aee02b41df828706520c146b083c30cc617448f5835125ae3572056c2b71af212d46b884b91ade0f5425d8d77004635cc1578d67056a35ac05a80af015a03b4015801d06fa471c1c683851abe15ac88187810f0a1e7c22b91210caa35b45728d6303de1cdc01b84411a6d198625a86611a6516ae2e484a11f9a207c42584c308e614d42b4932f0b554e0e69b85c909423f342198d6d24de4cbc3a387511086207c2d588750ad211cc29a538180ba12847e69380a64300b421792cf1ae24c840fc8d64a64312dc6bb849b26414df60e39024a64310dc21d84331aea34dc6b68ff90b9200e488a825703e6358a98ec32d065e4d7a8c2c1cf00be3f343a3800d045e0ad49bb8d64a0e7073c02f8fcd1fbe41cc3a38fe11fd2401c09a901f0a0e003400a8fdb1af237546b787e902e941ce7e680709fbf073c02f8fcd000600240028037203e358c3bd9019206a200430a81751ade18e46bc8fdb89460ae48234fd384b64a42792c2631ac52fa62e881c71ade127c221937d1ae9299e00984b314ce01940748c6e94cf299c6bc8d6f1ada34dc990849f1f9a3052533cd6f1ada1abc00984b30582447469b849f1f9a460430a8c1480eb1e947fb88010e8e106c004807492073f346b081c71fbe1ed244ec2bd05d6131c2598d7111e640ec4008751073a3f3414992d303f20a5c6b18c2124c600dc1d8806f1ad63f4c15c8d5d039e0b6a263c615263a185430c8f251af1124e24984188183143456b40139ae63f344818d6f0182359400984a11aee07740ef81d91aba35ac6af832f098e34dc46888359e7e1d3488944c7920635bc5f480c11aca35cc00984a11aee077c6b581dd1aba0cbc6b081d91fb63f342eb92d6802735cc0df8d61002635ac0ed81d703be35747ed8d770ba2131c6ba850b02661dec40f8835089a1c9c2a244c79ae63f346b08a671a6e004c6b581db1aba077c6bb85d103ae3f6c0608d6502b635a419692d6802735cc7e6889d14ce34dc8c28d610182359403081bf056a0ebc3c980131aba07742638d76802703046b280611ae63f348c281bf056a411c839832f0482004c39e51859ae63f344818d6f0182359403f80ad1abe07540eb81d91aba35ac6bb93670a162fa621c8d7494cf35cc7e680c11aca299c03f8003001a357c0ea81d71aba35ac8c28be8a6eb41c43b84a679ac235cc7e689031ade03046b293751af218a42198d6d27060ad41578d6b1ace077c9828d7724de37dc2e88a66a707240c6b784331ada35cc7e680c11aca01840df9381a08e3f8493753759ae63f344818d6f0182359403081bf056e411c7f09113a4de4d327e6c0e11ac122764818d6f113a10ec69b489da22603046b282b5046e08cc6b58fcd1139444e4818d6f22264d362198d6ca22703046b28061037e00e493791130e8e08d4803822f00fe00346af901f03aa357281bc6650d41240e6b980c11aca01840df80c9018e127c4818d5d03b607540ee8d6b1abe35dc6b082b500fe03848239041204a1a8c81b85091aea4d346bc937508360f4421e8d6ca69b35cc9a68d370182359403089031aba3584070849f03aa357c03f81bf03b635ac15a90471fc2410430c937f80e2002420d53758c2a1a7a81bc0c11aca240c6ae81db1ad60ad40df81d51abe01fc6b98d6101c207746bb8061204a1a8c24f9047208203240639036a69b35cc24f89031aba07546af807f037e03046b280611ac203840ed8d6b056a411c82081dd1aee032406390250d46110c6ba8509206f107480d86150d3e35e2481cd73093e03046b281bf1ac2038448185111aee077c0ec8d6b1abe3f6c15a832f26e9240e6b98d61093e03846058d3726b635846b981bf01c2175c55580c11aca374448190369f9b3f343b851138182359403081bf200a01fc6af81d503ae444a8a6d02d050d444e8828d6aa06f0cbc6b54b6d850e11c41be8b6c920706fc0ed81d703be35747ed914d1aed22760ed81d7269a3572060c0c125a504f62508d72818304f406041438c5e092a060cd5d0182050c96940c19ac235740608d7903f24dfa060cd372686030401b91131ac50306060937b01b206fc44e806f001a40da44ec05d018206fc06c937b111640146af82b903ae35aa060c1bf018e22746ae81dd1aee35840609381049e05446ba89030b9a35e425784410c5e35b49be8d6ea703227409e8d5c913b4b4c44e80c0a6f31dec400841c913b4de430a862b0c5e35e46b784411ada0ca46b08d73095a0f44070889d083635ac3fe81d703be3cfc7ed81371aed4de6063824f02870ca46b08443088210ec6ba8d6d1ade35cc6e88f41254103060638d37018240ac1278d631fa6098c6ae8d69067a4de2060cd370c2a18ac317862d1af235bc25693811aba358406c8c151ada4b4c0608b8d171609147e9834b02863f3c6b153818c5e34dc9c193811aee077c9bc5383818e09240f88d631a6e098c6b482611ace0f0c9bcd3791ac14e066b78511037e0ca409a8f3f02e635ca9bfc0c725cd240e063813d12054df628492a30b5e211c3fe5379a6f24dee19492d2a6f334dc06c8d6b26ee35e444e8f171add4dde315903a913b06fc15c84ad113a14446bb81d91abe3f6c9bac07f0e792276249889d083f00443f4841ea22734dc06c80c703e2467c889902b1ade))) (q (ReplayFast.packedGroup 6 0x34dc7e685071aba03b441a8132820302b46ae80a901da126c25b84b11aee35c46b981d101023f347a38d731f9a02b46ae805f093612dc6bb81d1015212c46b88081045e1d1c2858d75086210e46b6926f1a6d03f607e84b71aee02b46ae849b03a235cc7e680ed015212c46b880810e7903f609c8f3f0e9a10ec69b83511aca03f46b39345222503f60148101057a03f21a8c43b1a6e04e479f874d0ef23f0c05483512226359c05581008397072c037435184b63f4c0e5c007047104e60568d5d26d602b46ae80ed203d040615d80ad1aba02a407680230026033488e80cf1a6e35840e1901f0e7a3cfc001928e81fb4d0c6bc8639049502be194824c815b02b405782c71af102be05680af0576359a057c0ad0196040407f802b00522e345c581cb1aca03f46b780af085e051412640fd81fa357c0e58d65027201fc1a88d3700ba12b401480ff02020e147d88d72870b2e345c582651ad20d04126862d25c50d4605681cb1aca0b24167879c8397072c12d8d372696073621d8d6e83974d0c0309345027202b407e8d5f00fe02a485387bd058a35ac6b088730d5235ca09cc0fd264902b66b083511af24d0c07e8d5f038207340e58d7106a235e40118013015a033406781391aca018403f80a901da00ac01483af214e1e0c424868f0caa2db20e6c1cd1ade072c6b880fd1abe01fc07f80a90c2a4b3c7a58433087635dc6b68d73270234da0e6c3511af20e140118013015a033406781391aca03f46af80a90c3212b435041cb86a235e42548023002602b406680cf039635ac09c8d6500c203f46af807f01fe02a407686311ade19840a28f4b077e35dc1be81cd1fca440a330c6311ade0d446bc84a9088e0e140118013015a033406781cb1ad604e46b280fd1abe040405480ed005610bc30a866112b235da318c3511af204e46b286190f010d4608080ff171a2e2c3c28663015a18c434f86a3002603f40e58d6b0f0a19946b88385004603340678d5f015203b41a883bf06fa3d946b382d90f6e3fcc8818d770a521cda318cb8b171a03fc08087850cca35c430a86310f0235ba3c2c0ad039635ac08080ff171a2e2c31192128f030e140118013015a033406781391aca03f46af80a9094a1a8697f8c4a8cc3018403f81cd11060ebc1948783077e0df48814385839635ac09c8d65070a35bc21d832a870b004c05681cb1ad604e46b286611af24d2c6b3911d0709198609c8d65015a040407f8b8d1716188c34f86a10d5e19946b38d731ae2096c69b88071ac102b631a80ac870b34dc12e9326865734dc12e825b1ad209061e18d66815b03f46af92ff093604e46b2806101fa357c03f80a9075e411c3b4878320821e7c0568d79048212c42598d6f1aee35cc30c832b07a235b422089031a6d0cae24d841a848303f46af807f0152126c09c8d6500c20ebc3c187690f3e02b46bc9047208203b40148d7104820a1c1be9103065509066b88d79093601fc05480610ed21e7c82390410caa09042b5832b9aee12dc6b7861907aa106a120c49b08ae0f541e9934d1add02b624d80ed005212e425d84b51ade35dc6b8856b22060f5405641cb8272359403080fd1abe01fc07f80a900520e9c0e582410c6a0e1424d84b9097612d43b48d6f1aee35c43cf856b07aa0cac22b43858482040407f8b8d1716188c12080fd074e03fc01486611ae219941c24661805609043c0863b1ade18d407e8d5f00fe02a40e581391aca018407f81010cc21da43cf83d50d42004c5c68b8b0caa115c2b487850cc7198c37047858a5217123c0c2410c6a03f46af807f0152072c09c8d6500c200ac07f81010cc21da43cf83a700522e345c58d770f0235c42b583850cc61954370845707aa35bc295936e8f031994238846b0b1e160a330cb8d17161e046bb84ab094e35bc6b8936f0cc241ea3c0c63b0d3b4d1c6b7463b8a4e4dba120c2410c6b3f346b942419af218d409d80fd1abe01fc05481cb02723594030863b0ed21e7c8538849048235dc34e86191ade4b3c6b884331ae615ac8908d6c8d3b0e9c07f80fd015200a4964832b8caa0e12120c1391aca018407e8d5f00fe02a40e5863b208e41048538fc300562e746b786190d3a35a41958241002e106a34ec1391aca186403080fd1abe01fc05481cb208e3f84820814f26fe34da31dc0ff01fa12bc25684a91aee35bc6b88f4b259d18d66bc81391aca018407e86352686195430a8d791abe072c03f80a9214e2124347463581fa0e9c07f8029070b0a1c88d8280827304e41c240af8c6a18ec37040ad88ae0df490840a9815202bc6bc40a9815a0ab401482490566359c15c8d6b0d3a35bc05680b5016202a415680ed00520ca41a68d5d049618543c0890f1a6d1e0660a901f1ada3cfc8b9874d25ee358a34ecf1701590e160148248815f02b4156802925cd02b615680230052004c6b282b7055e35e46b380ad015e0a0416f869c815f359415a8d6b015e0e340158023003a471c05682b71af200a40098b8d1716198c1c28d770e6e138484a8529020d1cde9aa84e50b890e166b282b71af219946b88655056a35ac057838d1abe0df41578d6700260ab4056911d1a6e358405a80ed0ad6440c3c087851fc21e7c22b8009119102be6b282af1ace004c15680ad056a35ac01180cd00520b8c7ad40ad9aca35cc1578d67056a) (q (ReplayFast.packedGroup 6 0x1a8c31c8d65098e358c1318d6902724b4a31cc1cd1a6e126c15b825d1ad20f0c6b08d6b038a0b6c6b884b31aee113440e88490d19131e81a8f9b0c7e4b3222acdf706ba0f4c9a786830e8e1fac22a40598fd2359400980590d5e35e46b982b70c3235bc0358c6f096e12c46bb8d71010218e202cc05905760baa02cc6151ae6131c02c8d6e8c7310cc6b681cd1a6e4cbc9c04059886601ac0e6802300260a4c63780590842109c9908f3a898f1fa46b28d731f9a18540e68d370c32131c6bc8d770c72194c98282931ae2358c12b803700de1d1c7f4929d0a12159c6ba46399ae60a240e68d370c06084431ac2931ac5084612b81ef006e4d3c108879b0e9d08b61168631806e3f2a0fec1fd0495169e9ab8d5c868b0acc82341cd839a169c6b392e9068a35746b98d611f9a4d6c2d5c49f038614342d5801115ad169e2208d6d1ae6358421d8d6f17d2201c6bb8a671ae10d166b983451ac2008c0098b8d1716169c0e381c5038235dc6b58d5f0a4e14a46b788071ae212cc996857d08d2065c1c590fe8b4f0d142d38d67088218d43188d770a4e299a31acd6123d235c2318c43b088235b45f48d60868b35840118013028e0d140a88d75087635bc6b988071ae218c42208d6d07a218d46bb850908323fa495f46359ae610ec6b78d61100e35c431885a71ace110453346319ac2004c0e381c11aee357c2598c190afa16f22d3c1cd0b4e11046b645a782a235844038d71093e4ba47e68d750bae053c6b485a703d235943c8879504b24d243de8c4b05b235e430a86a32301169e9748d611aea201c6b883d1093e3f342d58d5d0b4e358c12f888526ee35e22d5c1c30a1a124a2d3c02300ca01240f8802f07ce2e345c5869925a5107e24f88e0839735bc6b282af00c63f3424d802300261ee46bc84b5097635c46bb808107aa4cbc853822f208e3f0c3a3904108324d4428483291aea072c9b8414383f2050a1a8c2631ac618ac81a418d9ad204e61948341067a35748398d6a826f00dc4648d60820f096c9a28892820b35b401c825b02720d746b887510e9e1ef412d82af268a4b3c28385ab1aee149c0808d6b02720b62080cd5d039e441207ec5f30c2503b60e281e8815f01948a840ad857a02b46b7824b0c2a18ac6bc93430c6a3052056c2bd028502a60e39014804703f46b793471ac202bc0808d79020e18d401180ad1aba02a40768bd8820304dc6bb80af0c6a008c07e8d6f015a357405480ed002604046b38d731ac2070c6058d37223a12cc6b880811e8d040607e8d6f020a4d8a057c023020a359407e8d6f015a35740548635058e35e430c93671ad60afc9b28d66804718d40568d5d26d604146b280fd1ade06346b58023057e0b346b3934b1af1008e2838023015a35740828d6502020cb46b4818d1ad603f46b7850d1aea017c05490471fc20d44057824104b6169a057c1051aca02bc6af80ad1aba017c05480290d0a07bc1c68fab1ac640241448fb31acd0d4611a877126e104062838100831b02b46ae8507020a35941978101820202b46ae80a901da1cf4011c1371aee02bc6af8023002602046b884b30afa295c0664101826e35dc0578d5f0026032c08080811ae205ee2be85c4820302b40808d5c820b0b0c0578d5f020a00ac00e802300522e345c5824904961894746413781fa35bc07680ad1aba063409b877b100205ec6b281d10a2202a431a841f20d906360bd8d65065200a4968417b815a35740c6832f02f635aa0c6c0fd1ade06346bc8619015a35740e88511015203b431a89a120d905ee0bd8d67015a35741969326831b05ec6b380ad1aba074407e8d6f0a2202a407682c10c6a3d1c083c0af1abe00ac0148081020e35c20bdc0ad1aba074407e8d6f0a2202a407693451ac206346bc8f47005202046b8817b04a31994875418d81fa4d2c6b7417b815e357c07e8d6f015a3574076837d071a35ac19781370ec230a2083c4b50cca0a1c0c68470815f03f46b780ad1aba02a403f82511ace4d140578d770956356a057c0fd1ade4d1c0578d6b04a2359c330802300264d1434780cd015a35740e4807f02d2017c05480ed005600748648ff306a20ca41df837d238e05ec08385690c710d461288d67268a0d422d3c15b1a6d02be1288d67015e35940568d5d065e198a128c2511af202bc6b280ad1aba072403f80fd1ade02a40768013058218d4347911d1a6e35cc2d3849f1ad218c439e468f84a235e40568d5d039201fc07e8d6f00be02a424d84b509761da46b88d7710020f5428884188cc74d141a880fd0d3919869a282511af202bc6b280ad1aba03f46b782cd1ad60cbc9a3835084a318d407e8d6f015e3594128934b1acd09460568d5d015e359498e82508c630cbc94943af91e635c2128c0fd075e35ba057c0290c6202bc9a291651acd02be0b4863104a200a4057835084a303f46b780ad004600a4009849b095a12ac6bc8d77059609440668305020e139431cc4e114ad18c631a862b26f603f46b78d79075f12b41a8c0ad1aba01fc0e4810181da02a439e40fd815a35749b580ad1aba03f41d78d65065a35a41978d6b048210ec69b835102021854054934504b62f0c89543af8c5e04021c2cd73094235da1a8c1011ae6128c3148d78820335cc0568d5d26d6040209cc6a30d522a9c6bc41018056040421780ad0876) (ReplayFast.packedGroup 6 0x4922080c0591aba4dac00780a91aca040402c8d5d0036033c0e68d3700ba401400280370e7a358c19481368203006c0118013010201fc6b88d5f03f20e348058fab032e15dc93b40a9815201646ae801b019e04046b381050e9a1d3c3c987bd1ac20b640e18774820b02a400d80cf039a34dc03781cb000604120e5c05926d63572082c0a90036033c0e682b71a6d040600780591aba006c06781cd1a6e35840e193528153003c0e6832a801f01646ae801b019e073469b805d1ad6073c0078d67020a35941978bb10152358a007c101039a34dc007826104b607b46b181f11ac9003e00d80cf039a34dc02c8d5d1ad6073c00791291ac9003e08081cd1a6e003c01b8d63026f07c400d80bd0491003e02c8d5d1ad6073c0e68d3700ba006c0679005020235ac02c8d5d003602f4001800f026e358c0f981ed03961d1c7fb822f233e3592117c32f047107b600d80bd039a34dc12d82491ac9072e00d80cf039a01bc69b4137820201646ae8d6b039a34dc13081051aca0cbc44f4105a5a604066b581011aca35cc0e6801b020a03aa083c1f11f9d04160e68d3700b23574194907282030ca402c8d5d1ad6073c00d80cf039a34dc02e91291762096c6b18d67015302a4117873d0e8e001403840a9803601646ae80cf039a34dc006901f22e63cfc6b6874d24dd01ae2e885ae80b301ac0a0806b00b2359481d86fd0209016600d8d6100d601646b785271aee071c6b984a10a3a35d42eb81cd1a6e179408080cf00ba02a421589a914d2236c118822e8153006c6b08d7300d601646b7851d1aea175c29385e51aee040428380cf039a34dc02e93831ae202a4119823712ed01660808fe900b235cc0358507093e406c94e841d1af235c430a9304820b04047f4801b00b201ac28380bd171a2e2c81d8f9b0c2a358c88388ad0a4607b46b790f508390406035801b039a34dc02c81011aca40ec37e8747019e02e40118b8d171604dc9378d631ada3e6c0f8834b1f9d04063a3801b00b2033c0e68d370202095c6b1926f0209040600d80cf039a1dc469b406b80b201ac6b780230026051c19d83290036033c0e68d37020235ac1a6833f1aca35a412e87710e8e3fdc8c6801b017e02f40e54101803601ac6b780230026051c19d8329017e02f40808d65020e072e30c917f1af1041e00d80cf039a34dc15a8bb11ac63054082d1731ad9040600d8d61038a01ac6b781cd1a6e35cc0118013028e0cec19480cf00ba0d0481d8d690c2a30543198d6d1ae221bc1a987471fc235e43f083ab1fb501ae21b806a80b301646b3406b839a34dc011801315b6051a02cc1cd00360b3c075401b839635bc1ae801b096e4cd200dc1cb1ade073469b801b00b2359412d835d020235740e78d6b00d607446bb8b651af235cc2968106820304146b98101039635bc035801b00b2359415781cd1a6e096c0118013028e0ca408387471fee08e411f80070c2a4b3c48580cd1ae235b416384551af1041e0e68d37003601646b2825b268a1dc2082c1cb1ade10ac1c28d6b06ba35cc0e58d6f039a34dc00d80591aca096c9a281071aba07446bb85171aea1dc42198104820f141c6b98101039635bc02c8d6500364d140e68d370a3a149c6ba8d770b924e0c0838d711032130c2198ff8870b0d740e58d6f039e074c2d3435d9ae604040e58d6f00d6006c02c8d65055e073469b825b268a004c1ae8d6d007204f43df874f01021ef46b884b1019a0b1c7e08d7886bb072c2198d6e827b00e49a741019ae604f46bb801b00b235941579345039a34dc12d835d020235ac0e58d6f00d6128c5b28d7886bb072c6b7802300260cec0a385270709072e6b98417003601646b282af039a34dc12d9345002627540e5849f1af20b1c06680671aba4dac44d82b6858715d40c842b780ba43b202cc2c300b1050e448806e80b335cc00d81cd1a6e050c6b7849f207218543158d7905661aa42d2868c8037359c00d80591e2e359202cc1cd1a6e016412e8d6904ae358c6b98fcd1ace006c035805d002631bc01284b7096212e435183c31aee35c46bc8d611ad6020415b81c52049016602c8d631ae6359c00d806b039a34dc0098c6f004a45cc25886a31ada35c40c6c03906b901666b98d67003601ac02c8013031a1d1c7fb91191af212e4637418d839a34dc7e68a62803706346b78059002635cc00d8d7118de44446b280671aba073469b88f310021d447e6936b05b60ad46b583c31ad209743b8401b9ae6006c0c68013222235946b783af238235e21d7c1cd1a6e0adc2e782571ac6009615d93728037063400991111aca35cc6b78059039a34dc3578d79056e173c12b825d1ac635a41728f650786009400d80671ad608941108d5d065e18fc1b588c0831b35bc2638059039a34dc0c68d651ac235cc31a8d7909760ebc6bb87fd0f261ed231ac1cd1a6e0adc2e782570c69173e0e68d371f9a37621d7c1cd1a6e12d41d78d72831b40ec2e78d73098e073469b92d30526358c131818c8b9f18ac6bc84c705ca126c0e68d371ae63f3444e8d770b9e35ac969834d1aba4a046b045cf8572016424d81cd1a6e3f3444e8d7703a622c480644c780b2126c06581cd1a6e02dc1758d790d4635cc7e686390e7e22fc88b8d65098e358c01b934f0e8e1d447f4881f11e613246b884b30b9d18e60e68d371ae6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x72a614c55f1a412fe62aa814102c22fe401484e101f2115466b4c1982be302e015802102592fe60a081612582011c096456f87b228ca1c0c16f09a215bc1c0491d941e24740868a88950f135469a4a0b8dba07f211fc2f1047d246e543891b021a282a5fad057062d2fa636986cb0db21b7c8a64bd981fe4db20c7c18f0b0d2b063958ac097871bbc52f4b998e522bfa5c6c6f514fd2e2e08c8125005d228e0e088a288ab1bf422a4b6d83824962331c0390cc516ae07085aa96af03846e2473189461cc2579c66b25652b6e1cf8fbc958f12947094a6988ea3e9a2adc5930ab5201e2af8806878316541e04a67893e2d620f6c67d03d920de14d883694c7034496e4a338a9e4c224eac563264526a628492a29343066c94d406980d24a7a4c0c36f255d25de2a58cd292b31c0c86f48dd8cee23724a0c66b260124e60ea8fb4921f0194936490b873a4982481c30d21852386335924691bb0e7491a48db8b2a1142461c36523b117f618185fc918319d406148bf8cd212e46ab42338afa08ca453c0531f05228e0698940913f0724979489d80be073c85342c383ae3f720d5c1d901ee06ac161489b8afa3ce2449c2c70cca3182448c6d12311074e0e990809117165433c88dc910b0b2412747bf8bd214f43df48838cee0f92439c1f321d521be33b88bb24691efe3df8f52906b06d41484269846a09a240ec39f25f9201e092840b0a01156e2ad84fe8feb17a490f47e987de1efc4c047e18dce367a3dfd053104d1ee62ca85e6845f0e7411747b78c0e423c3c047b5964205bc4a94683968e2d343418b4a8f3f0db495e81231f0d1e76103820914651e6e334869f858e1a7a3cac59909f91e162a485b10bc91e0e62091788f030bc418b41fd86b20d6c16481fc8ef30e6c1bb83210da61c2a3bac5e919091d86917815c8e870ec41808cb481fb19b407e432b82823e64195919b24951cde17a87768e131f7495644c5893e1312356c03f07e61fd404446ab841a21447c48515958e181a1bcc3730aad0b367b280a8816f1cdc25d86ab059a1b2c05b81df0e6e4bc41cf84bb11f2420c0c387871fea0f0c93588c31f190b3605b8b65059a077c39b92f1073e06f407b907d09760de41df8187071617148be876121b61bf435686e10a2a179a1bcc73709760de4355c451026d170e39389b886f31cdc978839f037a41f47b1873725e20e7c0de80f7076248f42d88bf923dd02e638191ee816f0b340ef873725e20e7c0de907d097602dc05c90830b86061c1df837911c61aac7b0437980d20316365836f1f1902e639b839f037a02e455386af189902e616681df0e6e4bc403480670976189c05c86cb0e8617140c3928d077d02e639b92f1073e06f483e80b70eea238a05bc0b9073e1cdc2d0893906f2031433880b70e120f323bac6ab21891d8625d8aa706a6484a3a1c55326511ab62fd8bf5008e1ab40754741893e302a39fc1c303c91cde2c8859722f91a861788f72831f063c0ca81d90b011a766be8e16811f0434047469986ea42a2347c29300924024865868586ea44ca055c543105a20c47f48791083202cc05581e48cc746dc81888c88cc329247e489208c7f129c7f54639a69e127c4514635837201340db463380a6013c0dd460998564a722e7c3ef242d16be07d91de8b4f16d42f245a587420dd44534577a6161d0c90f4575873a19dc97e452d81ee0642291ce7d08f2368228ec04d013d131e1058af289831ca455941f98e3e1c8c0fc8d01064911562aa8740883b19bc76e43c18d861b3480b433b84160cec18c43af875e0f046a382571cd10f0613082531a890ebe72e8d4304b6396a1d5c03f01a606747f38178870b00a400e822486bb19d478843538e1a34521a8c69516ad0d3679787a686970e6c66e434587364ab4029923e867f0e940db433ba11e182216cc1410aa60adc12292ad05b2137c216853285b30db416c832b80a601240b142d9805e045c93a42b785f20db47c6424186d2269211fc20b216908e61c983c6846f1c8c1e3423383b24862118c6e5098108be17283c483f3100420984fb023507b6387858f039b1ba493241cb88062e5a0cbc67b0c2504e629e8980826f077c2e14107890a3412056c0df068902a61cf83c880b3075c0d9402381c22e6200dc39b247d004e028923a801f003c19480ad25a63592007c1cd003603ac0078d6b015a359405480591aba073469b801b019e008c00981f90202357c4458031006e358c85f82932549003e00d8d73015a359405480591aba073469b800f016a02c406782b91fbe35e40378747230a3fc2080c38d20163eac0cb859124ed02b6007802300260abc15a8d671ad602b46af838d2016065c2c883c1037902b602c8d5d015a35a4196800f00360abc6b380a9039a34dc067888b007200dc6b691731ac502b600782b51ad60abc12040a9801e073469b80a91aca0abc15a825d26be359a054c00f039a34dc0548d6b05620ae46b38d731af24b4c09c83511ad102a60e68d37026e0cf40548f251ad1003e00793471ade01640e6843702bd02a600d80bd03e2092c37f80b9039a34dc0118b8d17160cf41a38d691f9e09946b680ad1acd003e00d80b9039a34dc0118b8d1716003c0548d65020204dc19e8347069e35a413282631ace358c0f88107015a35b209bc01b017a07e4124410585f6) (ReplayFast.packedGroup 6 0x1894113811f063634bc3708069077a4b4a034c06908e6022c0248f7f0882091c34e8beb08761854316862503e2190c113811f0636301406084a3025e0a940e1857901c205542d583291ac516ae02f85ab11aa1da439e8801002a106c72984771b19235603e80811b1d16ae03f90208af31a740f880490c86089c18d86250c5a3dfc6978522854b01941528c071b8a148c6ec8b850b76315a291c6e107ce34da152c47708ea3672060c4730182314473b8e810dc20a9429140c1838603046e092d91b92371c5dc850d1aba1b8407988d51b2103060e1807d01a615e47728edf095a03022bcc07d08e611e46a28eef1a163bac37082a58af212cc915408b80d211cc21d8beb0d3a091c22080491efe07c4152862d0c8618943158227023e0c6c602808b1a563c0477f8ef11d063b9c6e586e10a1a070c1e880d308f2124c77b849b0af248aa045c08b182616ac774847b1b99304e770847b1b85022e73c847b1b4901a621d869d02aa2fac123844103e2012403280690116306c6098d5f03e2190c31582271a563bfc7788e831da63b9c18f8d7f0a1a070c06f83d11dee12942494c1b9ace1a72609c069011610ec34e815517d6091c024806520760ca40978f7f03e2185431686430c4a18ac113811f06360c7c1ac8fff0dc235fc1de8d751ab6304c0718c1b1df63bb42d58e7e9827304c76b4c1b8102017c3b4873d100203cc96f8e54895319a4115408b80f6091c097844100923dfc0f88065206a3e6c15e86490c86191c31582eb044e0a2415082a306b23edc6bf8491183e35ea034c2a5011601a21decf0f1bb214b2045c4a30d3a07c40248643044e0c7c08f81170e960a2431286470c5a185421d807b17d6091c097805f08823dfc0328d2f004a4b4c41b8d3706520d646bf83cf201635ec2e383bd0836022c03f81c901e6339439e80d71b65022e60d8e531c9e3634071808a877b1ff48208f3f103223443988c1a80d31a740f88049054a190c113831f023e045c3a582890c4a191c31686150d0210ec03d8beb048e04bc2208f7f00ca34bc01292d3053a20dc69b832906b235fc33483cf201608ac1de8069093612a420d87fd1e7e234472b8dd11c7512a62548ede9abb4de409942a58d3a07c41524c1b9c92357471b4beb82ae1a72254c05f1d9237047758e7b056612a40e18c1a8d1b128c15986a90d191a760f88beb0d392f0e32791ee91bf1bb45e1408b807e127423b84c311be022a6b2cf090a0535161e88a8a97d701240f8864324ea2fac0f880490c86089c85f8d76982735cc7394c0f8a1a142c7664beb848e04bc5bb4af18a1a3512545c063095a410a1acc6ff06b124ce5c5850086b30be41b683588d3b489c8c791652551091e0f88247231e459496d82470d3a0dbc8c7469d96ee07c412382a5a44e45946b2424780f6110c21d844100923dfc0f880650c2a18b432486430c4a18ac3a58227074236046fe824724ea045c09382a50b4246545f9869d126638a46078e211c3612846bf841f1c4a410423a8819098603847014933966e16841b682f906b231743cf8dd9182624cc57883b1077248f454580cd02de12f45f58d7c982714f456e469d8b421a742e68e048d3b37fc71442a59bfa36040f880490c86089c31682f924ea049c123874b0c5618943248647088610ec2208f7f00ca1a7415282a31b8a37642dd8d6c854b07c402486430e96089c6fe836d0742304c15283cc982737f40f880490c86089c3a583a108820194609849109321c546bfcd7d0f3d304e0f880491efe110421d84430c5a190c312862b0e96089c6c08dfd048e1a7417c83a100ca35fc3cf8dd91afa1c348ff8c129aff37f46c08d7b8c5607c40248643044e0db431682f906b2091c312807b08763dfc03283b91b8a376492880cc8d3b0db417c835918ba01ec5f98b8503be1b8446a82930d39307e78988818e4e2b0a34ec3a105122e142e38c5d0c2a01943cf80cd079e35f424d87b9180a1a7460f8e011c5a383c70f8e191bf6360c031803f1101307e60f80d701c235ea60fcd9f0986206440d90410f26106c6bc8e151afe307c70e4dd98e1e37626ffc5d11c0537f602481f10c86089c7ce8f9b0e960e841ba83c49bef3c2495d4dd98dc236862728da09b8b115426f91ca9adb38bc7158e111ada38c26d0c4e3005d36060f880490c86089c88f814924ea35de7cd8d769afb0f9c7e8469d9afa1a746c0847b1c45367e3ab875d2082207c20d84c31c42175c6ff4d699ad2407a6bccecb1ce239246d985d71145266629e8541133135de1ba83ca9aeb127c251849d1dd935ce2d58ece826b12b49bc81349ae30e741e44d6f897617126b6c6a915d535ae25186a9099135a628693789acf3e746b2c1550795358e7cd8f9d079535868b28d5fa44e0f2a599c39d07992c365ce844486e70dcc37d90ae8917122c61c4aeb95962ccc586853b15d535762d58e4c9ab7356c70381c11bf9356e0e481c31c7d355e8678b2e9a8f12d49444d4594ce30d661a8bd68c03075c1c58a4a8bff17fc3008b8a9a873e2c38348fd8dce23f269bc065008e443a699c90312de3456104820b138d340608a81b299db289429e8a1e99cb128c6764cdd895a305266bc1b3037a164491e4cd39e82227a65ac71f0bcd31be5638ce52539313685d826a989712548b1848e98831c8c2284c2b8abe)) (q (ReplayFast.packedGroup 6 0x2962704c76725bd366e0b380f502c929161778a4490c31c444304d418a963342537c2af2259141620580530a0924a637786eb14dd09be49485411c11062e0c5826f0b0a1b7c920426f8316161a0c4c397005600746a0826f031203326c4c13f248246524f9c2e926b925ce6cd8d8912e638d21b8c9f306e1296e3758a5a9c9f134482f4e4d95ce150459648d590720bec46a46018c02075c69383229c9704fc22a4e4994da150452a4e3f83be076c29744af817a02ec05f83bf0599074e25781d29c77014c0174e3782463572718c6bb0c1538be2af8d189c5b02146d44a5b8dda1bbc52d4e2b96d20f2217ac2f51edd38a66e68cee9c4b19f447e47b58f6a2a72711cb8b198938862ae87b89c3f0214086800e9c3b1c0c6d14e1b818e318270cc2f117e9385e3948a6c9c2b1ca44d64bd3a4ce04345e987c89c27025424a4d719ac235c2707c04f00a606f2703c7cb238538163818f1497cf165c7ae457f97ce22dc2bf4e038e4e26da700c0c7133302ec17543bb93320eea6ffcce9171645da13cc55504f12b76138824a92532b7429f8ace8a6f14dc49441638096058a6fec1171a1537ee2f6865698af1c4462b44a98e2212a26d0c55f19de368468c4df78b161c926f8c02d004208926f0c729165937661cf91a09ba345b42598dcd89ae16346e5c18f01ee161a6e4c94b13e2021455b4dc781764812437c39d10dd371637386e10e2a13fa6e1c6e70e1e135c3704dc1900a407256ac5810e361b821b8c37115a90eee4c6853f131d0d5e1ab835b07762e521ffc599082213fc27e83ff171510462cc84d919d22e2c20885049b6b0c041d891c9116536ce1b58fb88aff16c42bf4da59ac20f2211cc3b1047136861fd8b8a9b3f295c5f94d9d8e4e2cfa6cac3b901992fd6267810d17ea13ca6c8c42b14650db61d082f924e60db443b8320904b137c4124d0786c222a21bfcd0706fd363e26887af21412a1e2a48a86914b19d44524ba191d22e847c781df21a5363629c8c9a9b070e9404d859d037107362ca81cc837716740dd4d81809e089a6bfc2e90d6535f6177912e907f1b9c9424571889e134c0b7883f0ae1218644186e70b36218246acd7710d921861cc88d48cb3213c43086588a070e84281869d09b6136410c8213005d35ee17892229af3166c8d34d77832214b41c281049aeb039c0514d658d02487a013c0271ac935ce0138e8e9adb009c6ec4d69804e3682499c0271265359e0138dc48bff009c2ff48a7804e229a5c5c027171522fe01388be8657009c19542c3804e0b0a3cfc0270f3d0b6601382d88b5f009c2d745fb804e17ea412c027104907e601381f8859b009c1664351804e0d42009c0270025358e013918a91e3009c47842e7804e0b9a6b0c02724d5357e01392bc96d3009c5b44d5d804e473208dc0270235356e013919a907b009c41e4d4b804e471a6a0c027239d34be01390bc9a57009c7ee42df804e0b7a5b2c02716c934460138f6490ef009c43b4d0b804e3c8a066c027019900be013802e99d3009c7844cc190ba487a254c6e90951315e2cb839922720d4c5ff41cd8cfa07325e9c8291401125e5e985848903120473041bb874a026c24b81bb088e3d32123d06f048e2162628c44f1a2130d605290b9009e03f260fc20d225d306e37087b1804e1ec2609c58f0f45301e19e92d297d70ffc3ca4be9871a064a295c52b0dfe10ba5dcc3d107e52e1633c8ad695e319bc56bc595198126fe33a88fc91d30e7c1e648e38212006a34ec69d0649235e1298b6291ab0d4c0c140679be2350412b8de080cb0214148402780ca23a439488d7004e238a032c37b00ce01942b381648f7f162c2f347738b160d4a3b4c58d19d11cf624f84188def15a4234469d8dbe140a013d2d511b6009a312c3a5013619f415540278ac6193401345ab823e44ca2bcc1c703c9096612c8d4a8a471bdc38544e787de1efa25ec53d1ea512a61ca835c877b1b841c792ee869f41dc42740af8abe02ba1a3c39b209902be0938375015e39d436f837507360d1c1a74359858a2fa21a7c807257a0fec6fb434785fa39d219ac5530bc90cc619a8330833f26fc0cf81a10336361a18fc3b9078d0a962c5859309cd0a7638d85de848f1ecc14640b5a5f2006a045c78d226d01a60248069055a40ac321874b0536019402481f11efe1a740aa843b00d20ab4815919f0c5a18943158643044e045c08f831b048e04bc1ac834717d601ec323829d0e960a241948615016a02c4220808b063e0d3c77a8ee91b9a30d4152434f869e03cc4688d690ee63b846e1905d17ad0d3e72a8e5115e2365218fc0b501620acc18f834f077a124e2868134877b0094724434f81e623446b490190f220d3a18fc31f11a21dec80c88010f220a941a7c0251af10d1e7ea83bd262d0c7e0128e4c854b107c96f8ee2853b0ca430a80b501623dfc0f88d2f262e0ef415282b3004a3b24768829d1c950a9672c8eff1de20a760798d68811701a4156902b233e07c40248643044e1a7418f80651a5e35fa034c69d03e2012404592270c861d2c31586251f3a0d1c1a780690b4210ec03d8f7f00ca34bc14e8523095212f46da408b80d216845f9808b0c92030632391ee81171a740aa81f122ca0f2a034c69d02aa07c40348d6080232b5c008849280d31a740aa80491efe07c4032862d0c86) (q (ReplayFast.packedGroup 6 0x11043938539159634bc09d811502bd38f642f864d01fa1c9c37787071112208c1f68b2122ba2bb26d3c67b0e1a1b947c0485f93d21b041d2885e93d327a46cdc64d017127a64f486c11b4e19345718f93101a3ecc3e085391ee23a2c39385a11c7927a63268ae31c9e27a46cd8fb293d3393c326872713d1393e3268ae31f2a3ecc502c5390e4e2bb429e8a049c7b2b0c5768b491c9e2c826d3c6c10c9a33d405c4d9b8e4e3c2267ac66d0e1a1b945f34c358a823eca571c64d1f6d1b06571897f15c61b044c78fa695c71b041b3898f06ca25ba550c10d20b24664383492d81764192360c64d0e4e29f47d886c11c0918862c586208d83263c3938a3f125a1c9c5a487270172254c37792c30f96223c383810d0f9220a450082ef0c862a845a28b210bda13443604aa18a7228162c58cf5161d276626887ae925b263c496897b8e4e3e2c4bd83671409264e220843d02ce366c624492d8e4e29f438191ef0e4e03f41f6866d1f621b947db892d073a37dc7028e3d12a61ebe08687af258524b67db872701fa190c1f692d31f6230d44968953021a4b0c3e4882909ea372c71e492d95c6264c55089d9125a08d410380851b4d3ede4c788b89f6319347d84fb58e523e0a41ac8350f8d3ece37790dd101927ee1b389fa9f634b5405c4fa59f4a0d9c7d3c36914113e964b7836512fd3e2e4bd896a9f0f043448c4f8394620d945364ef188c210742c782770f3612ec0648496970b118420e935918950a1e28e80bd050d263e4c78ef1255a2e14665c2fb0d312e163818e2d0c9a332c36a8b8523dd38b67168f8706ce3e2a716cf830e5238b47bc8ab29c5b3e1c7d2872906960dd47bc931318b227ac1048e2c9f4b3de44094f8b9ef2385a7c3cf791c293e0e8fb8f7986ea0e6c1e68f73868e3d9672b8bf289cf26cc4cb898b09ce267a7b1c72715da12044404f5d95ce2b847ae89969ec31c9c54e4c1b8e1a306a7aed04f13b92a3e541844f151d361e0b78d86999719e4665495d91fe2624042895c955f1c9c5574f5b822e048c01746598cb241ba72ac2fb072a39545324b0d961a2fca72acf2f1aed0bfe1d19201023e0dd41a582ff079a0f1c66b804f1ca9278633b89e093d31ca44f44e838de608d4941904e99833cc48274c559cc2365c1924b0586ea40fa4e0c4cf0a762702126c24d231e4c3a56fc5eb24fe3302560cc5515bd29de20280fc931f0dd41904987930e29743788a76930f1bcc37a8b04804f3a0c01343bb877626ac4ce853b1329251639489a7130e12044c7492f928a24bc29d893495632b045584f57a3a23cda17ad06b05e93d3600f809c9b97158c3df4d279b9611ac8fc80c91a4e160a551c9db154602144974f4b806e4d3a7a3cb0b0a7a2ba279fc5e90c3d3c8e25d879a9d1b3a342474dc38cde3c8a3d8c7b11b853cee33a8f3988064ad2797c0c705013c961f791d3190906068b481808c3b17a430e8f310c0d35b691781bc991700840168c8b1ada1c342364d8988463622210c3e108421e6a3d1c70d0f4537de3878df69e471c3447e4f178cd647543344f1380561634233818e9e132bb42a08b349e032c8c5628b41241e2bba77fc4c115893bee8bd852e9def2cdc59185a316210f8e1f185329deb1ca45624ef186ea0c9a777c5491ea11d2e3a582b69ddb0dd41e64eeb9c2a26e2774c1df077d3b9e7c989f89a7f16dc2da8d109a7b21b470d8d76904b3de4412802e83f334f41298d3e823707e408d434389fa1c7c30942c985920d0a772d2ad10720efa6facd05014e3fbc7d08df48fcf41a43f34ee38b263d0a770ce0313713b7e4568ddd07913b7692d85e69daf0abc06d825b1f5d3a161ba8ed084cb0a4c8d8425d84ca098c12e8e849da70d84768c39b07993b3e06c81e894331cac53649998196419a486c3cd078e3e3c15f89988aff15442bf485f8e1e2862013c90d081e166433c92430932013c013885f013a02fc2388f569d9b043418c4ecb8d7613d2764c53d090106ee7bb915d021206ea3cac54f09aa1e52510c0bb013d068e26881a2943319ec3729122942f1c3c89149e185be4c6c066472193ba14f44f0469d95c214f458144138e461c8493e411ba4861a74209811a911719e42b18643080a222c79a92cf20961112477ca21142e14fc50c440d84e62e2a190c21b074223bc19083fd081a3572208c85f08224c32747cbf30f7e295a746d2cf08893a0e20787689d03080c85a4e7f9a5e065a568c4d715a245b273ec59313cd31461f78c5089d713ac86a4e7b84162af273cc3110d721c1a73bcd5d064139d68c992c50d6529be12d8a6e8e6f134439b4e7381c246b26bfc6751afd304e3878c129ad7038c6b54b8d8dda2e32035c4a100d5249e07089268e8303643a04af18e1a2bc25f4c1d717d10cd62db833486b30e241ac4bd986922f6216cc6fd05b115de37985769ce30da4263410183ae04026e8c4bb26a933961598ce496bb0e7491643ad81be0eb2011c1c7004501ae0e3806a845b095c1164927893e2d7229bc5370a8214fc4934dcd9b9a11ac0648d271ba139a61ef8e6180aa105272ec7031e2a14f458741bb87da06ea72cc1210b360cfa26ec55109b9395e0ef8f8e9cab0a8c7d24e5382ca366c9b64e51961e134c5904e358f96203226ec4dd0b6246aa4b3c9670a82258a510c5410a7a288252cc6ed0dde) (ReplayFast.packedGroup 6 0x192c3ef81390e06068c45a47f7873a3fd435d47df8e061f7c32547e793ea1a0495347df8fbe04e2115c39d0cee0b9446e87e1045630143f387f68fbf259c08a8a370e0622d451d8a15073a0b9446e8c271fea0b143ef8b5d077e007c51047df8cee0e7438887e1143e27d41f786810fbd1526373854892cf1c0c45a86710e1a285408a8a37073a0b9446e87e1184e09dc7fa8271180a287c8de83bf090202ec0ed85390a3a057a496c0bd1259240e84386528d773fec2cb839d11d202a413b82c50f0e0efc63e93308a931c343388ee28347165c33b8c270bc62b6c5b289f4827304540d192ad0a9204e435d872925aa2aca35dc54912ce04540d192ad02721b9c38186bb21ae1ca48f78903073e166c4308353152235ec598490392ce152435d90d70e52251c042890310b21ecc8d249038e521c0c8f789031e7a26ee3238b2c92cf068c95687030c961aee08a81a3255a152496a81388d7328e43938647147d04e609c89030d761ae444087af10b21f2c84991f115091ebe79e864715751ae635d813912061ae470e872907de1a848f88a908d731aec09c890312ce1aac44487af10b21f2c18886b91b1a1c1a4b3c9dd07de1a848f889d08d7704e435d8aa5124a2a8429e8d6d15511aee48186bb128a1f1c42a87af8c1a1ebc1f78996928b424c18c891d12130dbc11c47af9b7a0fbc3d78f5c8d77277448483ef021a44f209cc96f143e271c50a83ef0e5236f45188857105204e45128d6d09e336341f784f10901152608a85490e062bdc4094549822a068c95686bb0e06204c6e489f1255a28dc4d882070a921da61b78da88a9342e498980a30ed2152235dc94b146e2b845508d6d0d3907f637384d50e020504519880703fa108c6ad41a393ae068c70a811503461aec0b590d70e521c0c5188ab314da20348f793190f8e2cc40da870d0cd620fc8d28085128d1e7610589c28d77275c0d18e15034604540b590d71c3a1aec5598a4d186a285235dc3ef0e5236f45188a6d1c6a21620d1c9d70346045496a899712be26c44c5897f12de0fbc3ce908f1859068e96a8af713ae068c08a88ed0d761ebc1f7864711011ebe38186471e291aee08a88ed0d76345430688590f96191c3818727116a485453e46bb921227344e989c713ba04341f78e710d761eba476c7270c8e2cfa25ec3ef0c19068e25e81a3022a02bc0b5884d8e061ca470b864b165a240c6be47a79226021450a463b9bc64c4c6d444bda5aa068e4eb81a3022a12f40d18a79022a18ec4a2479d92be26c490a896e8c77068c38187291c2e192c7d989ea8a83213422644bd9c9e05ac25e89671c9a240c79e44bd9c9a345479e426b92962a8451b42698bce179439181df078d068e57b811503461c9c53e89f7147e26dc59f8b450f3a35f20d1c1151b96068c13484510e3e2fcc29c84bd0d3a1c8467684e704121aac3d385410b8a12ec25b86b304d611122a0c4510e462fcc0ee81df13760f24135c06d059e09aa134cdcb034604542a08d9f0146114438f8bf30ac629e4383888d0f5218ec47684bb096e1acc22282cf00da09a2476c4510e462fcc2b185c503b207740ef83c707920b3c47689bb98322c32476c06d02aa09ac4fe88ec8c77139c4d8426994f21c1c44687a904d626ec1348d15167115060d184bd88a22fcc38f87230b6a16dc68884bd079248cc35944bd97e616dc2da84510e3e154c68884bd0d6601ec07584452626108c31d815e897b0e4c6888e2a8347275c0d1811507da29e42a087030e0e222450d88128347068c08a8dcb07da2bdc52889d909ce1c846768dbd10ae216441487cb101a295425e8a5e94a329e43838889143627620d1c1a313af1c0c1a58699023e0bec71641a387da04544eb85411c7a04540f083ed15ee114419a8c492172496c08a89d914a2240c0cf860d129a24c449e8919109e17a40d14a519226271c4b78209033d286e42888ab0c1a240c51c49d994e62c6c4a58ae113b228da4ebce3d07da04545568a790e0e22244288f8902d622ac6758a51143648544eb4aad8aaa07842e38af708a20cd462490b924b62fcc4fe92eb11da36ac74d8ded1cca3a6423b8aac9c7b045431083ed0a82188453c83ed0e0e222442887291c7915062a08e4f8e0621643e58e49228a192c90a88128a8338f42a08f5c9c7b0cc43068b26941728cc3178f8c86871b9426a854f028210245058342926713542a78932822b04546d3caf71b35282e36d86d514150d56459903b06a904566cd92d5022a369c326898f1ada37663938e5c9b9b3a3c1754da7a5aa263c32689e9959627a26b6c36f17f1355e7148cef1a320f6c6e64b299ed63fd2094c59b025206f2571c59b1bb11d862cd839f06de04840db81bd12721d824f4c70313d12b2e38188b506d2380a1aad1c506a927a639388b51e2a2a844a945498b26178c2f3854914ad221e96a91ee90bf055c6b646c1876240a2320c39f1fe9065e1b792c0822b263c08a864d12f5045608a864d1ebd04563268e030e061b0432681151af247ba08ac727022a193442f81970a721b0457182ef0e06326c32186410dde15045978b151652134411a85ed1aae2e9a0cbc6c1022a27a433d86e515c6217c91c86ef0e0e221c3e6819717ce366a0cbc6d5014e065c1d3844111861fec83483c30fed04564f486c10c9a369c71e80fd04ea)))) (q (q (ReplayFast.packedGroup 6 0x187c0be870309d6368c44c84c1034d13ae30f886889830bbc37785eb25862a843e387c110aa13ac39d441d8e4e24520bec10f0e06130433e841d0b321a544a8817d1bde2e3a0bec6e70e062a6c85b839d1e8637dc0be816f163d1a5620e84c1021e0e746e1441d8982213420e9089021e165457489511efa2a8220ec7af021e1a541ce841d11321c0c3948da30f4e2c5c2688647135a233c7264899923239245508a54883b19f42c7846118261b243638581187a10740ec8e1306a121362608a3b1172043c381864b0d2b27d434a8277184e3ba48eb4673841a19ca260c4c10f5f187c05c44c18982187e46d810e8983191c42642698fd6226210cc8a505f61ebc34c410f8c06043c10c84c0821f043c10c8e1506ce385a087c2190e0647bc10c84e7021e080c3238a791c2a37842f48f3d1c2e213c11a885b0c3e1a044fa410f821e02bc13447af87362782134c10f09ce37c48aa821921ae365c3818c5913f6368a10cc21911020864273820312c227d4323868104d23cc43d74269949a2aec3fa898a8433043c1cd84e713b208641b083671c060d1c2b18eed0b4a09a47c787d18f7627da10cc219015e043a10cc72713b21bbc087839b0e06139c1018961042608642d289531e2a3d8c1ba83470ac63bb41f7853d140a357c3e8860d161e2c84015842310ae134471f882909ea06446c549fb810a0dd46dc496189ce043c4b089f79e9e0d1a4b0c961021d27664ec8f5e93c30bec69e49d9821e139c4b085a5040629ec83788590f6624641cd89cd010a0a441678eec92c30dd43dd8f788d731ca4557410f8d72043c44046b9821e25844ec86b9021e139c1018a4d05de42d455f49d989ce276434889f50445276608789610d72043c2738203149a0bbc8978aba821f3e9427387030d72043c8f782030e52385c17787e1a25e26ea087c4e7021e088c2a487e11289275e1788a44928b1c9c3818e0314fa4c645c747e1844615241ce859305ca15d433b87e10dae37d484b410f89ce080c381822313b2251452a899726322ba413b810e8d731ae427382030e0617a479e884f10b6088c45a82e50cee1acc5048d6512dd17f62d08bf2850f0a1c93144f587de13d226bc6e709ae17f46d049718ad214d2273c13912e20da427389d7255a21a24b8c4e71c2925864b0836906ca25c24ebc13909ce275c7da85a50e06139c8f749d78272139c4eb92ad12f721a41b48e148f4f1c0c3948c591b463e0c55044e7827225ec9568acb0272045496a87a706d226c44bd813925aa1e9c1b492ad1ada191c27347a792f64ab408a8a3712f64ab409c83611ada22a4228856317e6162c52b896f0146271c6768d150f4e36aa4eecc05187211124bdc13906c227744bd839b107225e67b98eec92d325e44b4496193f625824b4c96906ce280a4eec9d71a0e04e24ebc13906c23e9438188391c590bfe90582fe938717a4741492589ae3c4a48ec58d15a123de1b18e7a8757096c1d547f789b22faa3f1c597036d1f7e6bb8192877b422c1de41d38572074a35dc0e126f913c63878ad48757127c7b4426b83820eaa117c67118423582115c1bd01ee48f20d1c6a10456385209cc1a304d61f7c09c81151c2a08bc0b5829784161c0c48e82f1216a42da117c11502d608ae381872923de42dc98c822f14d9068e1158d79045604e414b8727034626da14bc29704561aec3ef8139034622044e18f60852f08ac35d826b052e262c4cb89b5233a215c41484f0852f08ac35d826b0fbe04e414b87030e4e2e3c98c890914f90a5e4548c27071a1fda115c6bb04d61f7c09c88f7052e08ac4c28e0312020e7433b88dd0fc215d460287e302de2692115c7df027209ac35d88f7052e1c0c105822b1ec20bc485a8b8e852f164c3738c1d1c06164c37390db183a1c0c3938b8f263229f41d88297255123de35d826b0fbe04e44ee820b124a275c47b894505e242d457449dd931624044cb89b5021a46742e78e0710b1275e49289d704161c0c4ecc9451e2924964928aa5157e04342f58e7093af082c4a28ae9263208bc52a4945861a0fbc30688590f962af44a28f8706311aee09c87df04d604544d886bb034636723fbc597073a324a35dc11512961aec37385930e4e2cfc60e822a8d772b84550869d0e4e2cfc5f9864713ea16d439c426b8fbe04e4386867104d61aec3fb827707ca1a862608e150d4224723fbc6bb0e0647bc35d826b0fbe04e413b87f70aea247470a820b1e421ca40d3816f162d24763948a908fef130447b8e150d431c0c10586a107de368a35dc26b0fbe04e42a487f7123a1aec7b089d711011aee7fd86c7073a0b9461386bb15e609c41dc89e0923b1fdc09c854904d61f7c48e888111ee275e70189c38e06082c35083ef1e2924763ef87f7027215241358115021e262c4928a85154a082c933908f0f5d043e47b891d0416043c4cb83ef021a2f4c6c7899f0c42269248ec2f10d4244bc1f7864715cd23de1868985123a2a2410583ef22791fde13b813884d704543818813022a367408a81390ce21c343ef830d073a0b9446e87e104ee09c457087f71fea309c602826b11ee0efc29c81db02bd259e5c08cbf04c231e2117c36f076208ba3efc9670e061f7c8f748f78a3a23dc61347df827216943ef49678fbe04e41ce8375068e3bb42b182bf1dca077c2f247df8e06) (q (ReplayFast.packedGroup 6 0x412c0b146ef8df61934377434393620da451b418f8b1e11840c7432b8686153c195470993b6277c4838e19139d1bee37d91ee8ddf1bec08b88128bc71a8c8f745cb896222fa24bc94b146e04345704465822e2c9c3958b3e85b30b643ee4117822e0e6c776890920124ab214bc1f1052d117e1fc849083fb4ab430185fa82530d14094870882c74c4c0b3411782c62bdc24b811703fa24440b1856312da180c1b0890911b6283422f92d50bce22a45f983370b16088c4e28a4f1326289c104816f1c85117e24b81fd11690806322860c83fb058c4848497022e0d84100839d11524b541e683c7153e26e478a82e3074e0ee410581fd08b62bdc4aa445b821a1e043e0906b213e05bc2f18b228403058c24b811706c22bdc10082a5a5aa35b2100c2a5121211445f9871f0e46162c1e683c714ae0b841dc8b65019a12cc10042a59d2a242454f89b913f2255496a8f15021a1e043e388551b7a236c3504163892e192c3ce8497022e180c1b081630c82117c454890905c20ba46888223054a3a541678b3713f2180c12390b70cd60d4410084650966116c78085cb08490a9632082e9121222a41cf859b02422b8c15281b70cea1bfc81989bc82c71e7424b811706c222a40b18b3689af412c74641639d2a31640b187db021a242432386ee82c7242474a86030446058c2af87af09ae33bc08486ee8f5f3bdc2dd84251d3d1bfe787925286ab0d5437f8db48f3b125c8f746fb8ace3e1224bc6fb2149098e2c7849684bf0254075425d8f5e26da12cc2590f3a256a12cc209041a25aa12ac25504ba09646a4425584be09541318d508f5f1cac4d647a782de289a377ca9f0dde2d1a3b0c30524bd1b0615581f30d811cee23183fb2439117e1cf831e834719bc0d1845f07d51cde91884f48bc7162c2d985e28ddf17a43db46b7945e46ec50e46a1958a0fbc57746958b32123a212d1db1d39045e08b8603084a19ce95685fb868a45ba212c4250c06045c4bd822311b6139a212caf712f50a96484881d24361d82094c14108aa359c1228890812f025c09442978d6e40d435941fd873a03346b092b6822f19cc1b081170282154c0fe92ad056e01a40b241fd8ce6045c2a9839d0e06180c1b083cd19360b946b68d910ca5045e33987030c060d840fe85a50ca61bfc1a383b90ac6236c1d083cd26c2045c093812317560be4374836d0bf6179c6b084250e2a2fcc73484bb052e01a431e41fd8ce61c0c3018361073a0f3417283c70ca60ee437f88db15ee158c273919109824b542f38d6113261c5438d82a5121e0a5a0b1c1410a9e28cc0fe8a0b085a0c0c6ad89331716058a0fec1fd0e2a40ba349c35113e919ce68380b88c3f11040b344d78e1e135a2dcc45d240502662ce8099188512be7918668823b04740174327864e0bfa214c10f020e0bfc301810f064e041a210c4370c790c9e1cf811f06ea0c9c2578fa317b5041e7d2810684333f641e341078432043c6bc81068347109421041078432043c37381a30b3a0e7c3d184290432068c087839f017219d44df881d1e3e029c0908ae3020e457a2a0cce9183510a6087839f0346167410c81210f0e06da14bc65308521112147c4c1114d086608781a3051e1c0c10c91ef013616749788787184d0a3e10c810f051e060c3818e15052e192a275c6cd16a112be08e91fa851f1c0c10c828f23dd0b3633785c1210616e2147c1a3021e0a3c3378f1d073e0b341da8331017e024c17480eb107a05548b04331876a19bc5b483510b710b362ce839f06a61b2c054928b05d205fc166428f821e068c10c87030662187c96984af0c06088c2ce839f06a606641e382cd037e07640db81b918fa04240aa80830ce621a414791448663043c0d186030432088c2ce839f06a613ac66d8c3f18c60cc42e88cd489d713ac08781a30cde12bc16283bf03ae0e7c2ce8999172a08641a986c31e3e180c63e853104de1a4a275c1a3021e08642578603044616741cf83530d4606641e382cd037e13ac627833118f630cc63a8541149113ae087859d0c061a4c63e886902d213ac44487d70d5631a44e846938446314c63c8d2d1a46174419842cd8cde3c741a885b9059919ce63c8c9d18a62e0401b91488c3f077c85644eb8e0e1bbc33989cc84332bdc08741a383461c0c8f782190a72326c087421983461c0c10c91ee898300b48f042198c0605f40d182190e4e251478285491ec5086645c81a3821e180c0d186e70b3604e40be919105ca15d460e80a9247a39620d1c219098213ac0d1886889d70864172810f015204e4301839f0b2e383c437809113ea2d9486944c1821e086417281390152130427589f50d262da4350886889d709dc25744c18e1a0e7c2cb91391c1e09d461142198c0605f61118138821f05f408788db04320d9c70a42198432043a1a6c8db23dd05f6087817d0dde086646d8e1682fb043c10c817d07361c0c30f872923de385c0f689ad162e27d43408647165a17a456f87f5216e21746e182771b461cdc54842f58d3238dc1a542198e0605f408786030c3e0d3432a872923de069c70b89eb135a229410c9075162e2a4417a884e869b187c08787030e5242dc8f78e170c8e27ac4d68b2d0cde08242f4904f046a0d34427826710b60b3c8ad87f482fb05f426084eb0e52385c98c89ac89d721a4260c10f1c42) (ReplayFast.packedGroup 6 0x128406780bf0d12222c75286191032211426185ad08e615a488448cb9aa639ac03e8eab00461d1c53146bb80fa018c75582b30d521aec735489381623a9c0318eaf1d56039c7508e6b11263aa404088cb1d620acc35486ba91973aa41ea80e71d4203946a98eab1d5e1a044b588cb1d4925ae2508039109a11d488a8819102e09843f88c7307ea196453448cb80a239ac07380e51d56232c4b2829b22e125966a981b31e963a1a465c1c7019e41c2449c0e71d423aac25080cf11261d1c3a88fe9103e232c2618d6b079e11cc6a38eb09127039c7508eab0942033c05f8c871126130c2648d6b08e61a8c7588627a1ca351c8c086271915232e75580e71d4235ac75884a1019e132435180e51aa605d430a9358912739ac0728d531d56033c40c904112d6039c75080e51aa63aac05f82b31d621994449846b079e44040ba489381ce3a841598eb101ca354c4498eaa81633aac75784a112ca26f475483e1016236b407280e71aa63a8415989691d6220646a38fe11127025424288931d4a06cc09e40b19d5e3aac25080b10eae1d747f0881f12d23a8407488ca81633abc4b289bd1d520f840588d5301d23a8473582b31d62351c33284731e92450c8a3858f1d0e37cc98181f31c7502c64de8ea901623aac25080cf14c61d1c3a88843103e130c239853513b315a42d649c9833a39124deceab094226f440c88171fc21fc4639905d13923a8407380e9119636b24e4ceab05620acc75189c91b5a25ec8908a610ad215ac0cc8be91c8927260728d531d5610cc752803908ea04f41e98a6907ea098432c49bd9d56033c261847512f710cc75249659d563abc25089651b5a03940738ea112d2354c7358eab019e25ae02e8819102a3f84011800300e125a675580cf099235ac3518eb10c524d624b2ce6b00fa3aac75784a112d2259401149699d56033c3a38815098611ec752843525ba354a4b2c05d00f6354a4b0cdf312b72454754495183422dec938415182a2382a4a4c66506b24c54311910c928b451c497c1571be524560cc819d1c8a03dc8ac4907a2ce3912465ca631aa51d963c680db0ec91e863d09092820f045c08389688d831b041e241859ad20614017487390e618923fdc0a71b823e7485f81170ff5184e38a867b0c26184414d84988c271b6436a86cd0dae10143094835a4ce140e3e0906b18d104ae2cd812b0a052036168880d040e20d2453c60b10523b2a3d5c36b1151155e8ff90d286ef0ddc2ab46f381b2079a309c6e50c261c4c37046678de629fa165c62b059640aa30ccfe114c5151648b810d14a50806086820080eb142403a44ad86d227fa20dc36306ce288a1b2c99d06ca259203ac9a90ffa20cc2a240178afa4ae2003c4ad0c3201d488b8017000e4ce420d40b794ea02da29bc5690b75131626292fa8443383c11044079d2a101a262c40713923a544e2435587620dbc1aa4407935e27244f743df83be34aa1d1c21b131d0cd629b892e866311ec142c75d103e1d5c3f8904107a2107c26283f50c2a1a8c301865284ab03d41ef88a6836709546a6416da1c205b204cc09903e606cc19882850c9a3952198c6e903e619ac1a9839504fe402446541b38e3e1934323916f00ae01242b1844501320cc46f881b322aa0e8c9ae86b306a20cd49b743a3866240241ba87ba866307cc72a82848367080c33a864d22de101c029804f1e6a124479d8499088e224c2c786510d66088c167900904ca199c40981b31afe0cc400d8429230627e40b4828d1b4633243d541b396460d142144099836619d404c864d22dd06ce32682230dd20e8c57b89070cd6285c57b89070c9a088c8b7802103e606cc13f80cb08d23c5c36e9200836719348b7804f00a606cc326822315ee241c1d186510c8e45bc02981f304063eac48a859b00360f2416788130852251442c87b3051a27e24a2cf3d1572183248ac66b04461ba486d490783060a12463c4cf1e4d22fe2c7866f1de22e1244cc20912f922461068b7088cb1b94232488b88f63cb420f468f83e60a4c3478f5b0441213624e847510e920f6071905b21e60a24239922e903b401c7f4851109562b248a747dd807201c499980d91cd91ebe3d78ed48faf1ba41ef8c548f5f303c70885091c19094e74f8ed504a63b023b0c4cf1e491bbe797819114c91a1e674850088cb19e4788445b89761a1a1a1d2f512a9045e08b8361255a0e6c1e683470762402211cc6fb0dde46d208bc361047211943b085630bca12dc08b839d079a0b8c46d8af713ba0f1c48483a711524b5484e89930df61ebc1018acb116a255454f845b1e29045e232909d022e0d0a3dbc8a923dd1ebe33d80fd24c5119611c836111522f0c232479d96ee05723b0c39d078e0f341dc8d608df719ec2fb82150c251bbe36d88c719d111962328361115208e21a1c3431681157651984231715100638087608657164c2ae8dff19d2100427e42398dde0a9411c86ef06c22bdc46d84e70446193457b88db0f3908e63778af70472190c11c83610df61c041958d6c8df708e432686ef06c21bec3cec56302c61e743d782eb076e31041e347af8ac62ca23cec563017a37349ae46fb8dde222c11c42a58aa6326c15242398dde088c08b8361213a28d44f789af040e2bdc46d8563047225240b18ab5152602142288bf30b16293c6c38b1882c7))) (q (ReplayFast.packedGroup 6 0x374408190f1020103b603680091d56033c0388965006a07d430880ec816301b473584311d4e1be40738ea11d56127c07f8e0b0386017400183ad0f1a02c476740ff80da0174735800300123aac06780bb17b203fc0a38ea3060609a46f98167006a10c40388ea70e8e127c37c80e700263a847548081075909a60048003017603fc0a382f906060c045ec8ea31cd63aac0a690fb1d5a3aa4040849d04d206646248e2914ad09a60e28eab14921d943c88ea10c32039c6d64255801202f4144828b1d0e07d402b8d4b04fd02ce2b4826880073aac28380031d4a02cc6a993330e8e3fa48038a671d4e145c2938ead04aa382a134d1211d5102ce0018ea50a0e002475580cf017603a407280b31d4236b47358ea700fa11ec28b85271d5a382c2eb805f038625446728df31d62011c13487570eb240644188793113e150c39f8e4509d206645f783a884d300243698eab190e29845eb8199033a0a2472288d322d502ce0018ea501ca36b401f8eab08f6141c53387f918e6417435d40039d56000c24f804b88663a9a001ceab00063ab421f8d53016639aa001c00304d214e400486d30dbe012c135853307b2352c6ad8f9e84d739ac0728dad0096141c0048eab0692149c75381491be6068401d88a11d520f6c6a58f9e84d3000c28380091d56354c73582691c160d242938ea702e61e4c13581c11c8a0e2c7cf426b8bae033c0f442699d5639ac2eb80cf03862aac12ace6b0386141c75580cf10a600140464003800639aa076c227063637ca001cea30006354c07483ca800707140018dad1d56033c01980b3011a3ab2001ceab019e03940738d531d4239ac0e280b31d5a023400187648167145c3448ea6811b175c94340099d56033c046826b1d5a00246a982691b5a39ac2eb80b31d4a03b428f825507ba2324751874d038a44d228fcc871912128c24f849d1d623a9c754851f0a4a121487443dd81da09a46d680b31d4a01441358ead0012354c7358eab0bae039c750808d019e321c644825511922ea43a886a30d52207c75884c3154e11cc1ee862284ab03b428380b31d4a39ac0048d53011a3aac6438c89006a00dc6f98e87102e3a9c3a08e0b0a52148412a40ed9d56205c753849f04d236b41358ead0012354c73580e71d42023407688c900061d944228ea28ecb01740e283ad0ec903b6755826b1d5a39ac2eb808d019e1d343c9884501da3a8a422c0bf14ae1efc09b481792f602ce1358ead0012354c1348dad1cd63aac2eb80e71d42023431387dd0e9a1d443c9881f12d202cc767463f893a3aa2134ce6b0012354c019826b1d5a023475585d711921d243a6875120ba1e4c40f88a31c8a09a4752863f08e611dc422463f9d56033c05d91470112130c6f9849d12b509a60048d5304d63ab401988c90ea2207c3a4905d1d56175c04680bb08f62984426914712c1005e48a8df2801309ac756808d1d56033c05d80e51b5a39ac2eb80091d4a11ec00b8199034206746f98e45122a14b47548569093a09a4890401781ca36b475580091d4a11ec1358ead1cd6175c0678a610eb21d743c9881f098602cc5244009801210d4753400981ca36b4735826b1d5a023475580cf0c7e3a94004847308ee3aa41ed92eb002e15a4722819d0382205c4d081791be603cc46548178bae1dbc7f140099d56127c73580e51b5a09ac756808d124e206440b904118e641748a38df30d76002420c850d1197052470546bb81ca36b473591471be6033c05d80890d7606640ce8569112714b4722463f9cd603946d68eab08f6249c40c90410fe24a8494b8e0b029237ca135c08d086e3a9c31f8dad112625ac7528eab08f639ac0748ea104d63ac4465873084d7018c755849f08f624bc75180cf04d645f452b85c70a0e130c7958a66925f39ac0748ea100fa0eb43a9894484d73aac23d856904d639142be8ea918de141c4a4426b9d5611ec735826b01e224ba4b5c43f112525267358eab093e033c6e385c70986232e40b905d1289224e04684371d4e18fc73586f99b5a354c755849f019e18643c888190d363a9437c84c3114611cc23b888b9c8a21169768ea88df3176c75546bb819e02ec8a38089158e258234dc49f08f61be2344c5070a361d04705463f811a10dc313843d1d49189e0738ea101ca354c7558ea7093e033c05f80bd0072305403886150e8e1d447f087eb103e189c35186a91d621a6c32a8a690cca3aa2313ceab1fd2299c2838e6b01ce3a8424f8063019e321c6448c3709923aa42e382331c8a01fc0e083ad015a3a8c4a48eb08163171c6e3408d9d563abc04685d11cd5023675780b11d4e224c6d68e6b00fa018c75584a1019e071c0468023208e205430c84c31aa611ec128c4411d4902363448eab09421aec6a980e91d420ac475186271032205c8208c7320ba023475483d508ee4a7431f84530a2239142b48e0b071a24e2046ceab019e02f4332884522863a1c0f98c6104a20a241c689c901192116239847b1a8e0f6c75246279d56033c05f8c870986132423984770d46189c75446bb838e3aac25080cf017e186440c8845098611cc23b847b1d523a944ec91088d133aac25080cf1d621aec75080e91aa61a2475484771116130a344ceb10d763a840748d531cd6018c75588cb0d121134445c61910311a2635d8ea11cd6071c0748d531d56) (q (ReplayFast.packedGroup 6 0x42e3849f01fe035c05884c31aa620640a490412542382a004c0f3000204cc2198ea700123aa424185e4801302240018133091636b400080f31d5a171c25283d50012354c0a48e0b0a1a39ac20c80d319c100262528089000604cc2458dad14c61d4440f8eab0002171c06e81010012130a046ca630ea2207c3a6879301a2022400085c70986128424e8eaf1d52459c0468e44826703cc2f380008203022475580030a3a00042e380dd01d903ce2b180008163022400085c701fe4ccc8118874811300042e38199011236b40d48e6b1c8a07040798ea51d5603840f287911fc24ccc0588d5281e700042cb80f31aa6055c2f340f3811236b473581a91c8a070400085c703323aac07081e50f223f840d88003190e322497b8e87091a4312076c473090a18fc2614089800206642e380891d4a02c46a98e6b1d5602de0688a6302021d3475787930af102c600081571935022604480d31cd502364518e6a81130224705819901da00fc04680b68113000401f81990b8e03b404487590f261cfc735408d94c603445c4408b91de1ada035c2ad0199000675580f31d5a02c4000400988ee36b2000c06b1d4a03cc7568eab1cd60384000843502923a9c705850d093e070c0458fe9200e106400a813280033aac73580e100023abc0358ea501e6354c04681731b5a298c08081650ea2077440f89151d521274004417381c2000c7d4851d08e61214754849d098620647f092f705363a1a046cd531d5639ac07080011d5e01ac75280f31d5a06640808dad035239140e08a490f261d3497b808d1d0d0406070803314c61d243a6905d0f2602247f688a308e6222a046c06b1d4a184441b400180d63a940798ead1d5602340cc80011c1605246a98e6b020214240254101a36e1e4c0b9804a80033aac0798ead00d63a9408080011aa5040604681991d5601ac75284351d4e0404735408d811a39aa000c04b01ba0744000881d230d0236079806b1d4a02342208164811b071c75580e1094203cc75685c900d63a9400181491aa6011c2618473187236b4019808c808f071c023881a80d703cc7568eab04aa3abc2e484a11cd601ac70581491aa64ccc33187510332207c07f887480d712842e4850b00d60384423884b10361e5c26181ff0e7d095673583ed01e6095470581dd0292111425b8b7e84ab095475580f31d5a175c070913684ab3aac12a8d5301e63ab43c89041254209a621d8ea684ab04bc079806d02c903ce07984371d4d07fe0cc80fe81e710f40a68e0b1cd63aac0ab8d530e821444757849f01c215540018ea500724ccc1e88c150e8e1d243a88fe1200e207c34d8dad01e639140d481ab04663ea43be851c81e71d04287851303860174070807f01e6234439982f70bde1ddc5d387cf1fb60cca081ccd314cd040607085d1103a1e3439f40ff800611cc23d80f98a3a36b2076c47b1d5502de0a48d528167071c76740b18bae39aa01ec0d71726022200bc47b0d59002623b84c28007005c6d680e51aa6039c0018eaf1cd6071c75585d1019e002414d81b326e9002600b8dad01ca354c02e80e71d42000c7578e6b038e3aac2e884a100121b7436986df019e02f464381ff04fe0ef41c48e451d4601fc5e2401780063abc73581c71d56174425080cf0162130c40d879303ca00f46f98e6b002e02ec0cc819d112502c6755847b01623a9201eceab00063abc73585d10942033c01d81a1007a3a940589131011102c600b8eab017e11cc23b91091d51021e8598bd6802f15a400b80871c8a02c46d6819d1cd502c600180090dbe15a404385830b1e1c8c38f916d0b12391400b81991cd6066c6f980f9009a4c4c6c9831b05f6357417e8467050d021e00b8199001202ec04340478f263b3a00bc0171cd500f623d913114c1005e0018eaf038e3aac2e880cf03ca000c75781c71d561744250878d0027210c2d640038012000c73580b100263a9401e8d53007222540018a57002e36b473580471c8a066c6f9804d001203e40098ea5007a189c6a987dd0e8e1fac05b8eab0ad2448475483e11aba38bc6c9404780263a9401e8d530fba1d1c3f580b700123aac05d81030322459c059401780263a9401e8d530fba1d1c3f580b71cd6002475580bb033a005c7228ea9020606442b49120807b02dc0098e6b001202ec0728dad007a06740d08e451be6040c5f78191008e04b40ab8d18816f004c7528eab033203b407480e51d4236b423d8a610eba207c3988eb1016e0f2a076c19900263a9400480031cd602c46a98039112900f60098ea50012000c73580b11d56033c0728dad0e6a2982009c0131aa600f421f8eac807b004c6a980e51b5a002473580bb007a06640ce8e45010f0e3c525403d8026354c0728dad0012000c73580b11d5629243cb881f010e00f41ec83db1d4e3aa423b8926810f3aac7358009000602c4524878f20ba175c0098d5301ca36b40748ea1019e021c044825508ee0f6c75440b1838a070c7518bd91c1500f60728dad00121b4c36f8c87191200f401d8e871be603e4487401380da03fc0098164802f068400b40ad96da3912009ce6b00da00242188ea70df207fc056808100fe3aa47228103002502b6004806d1cd610c475386f901ce3a8402e80ff1c16070c755849f00a203b47f081ff00061b7c05d80b11d4602b475883590712) (ReplayFast.packedGroup 6 0x32424d84b31d5e02240e385d103ca06640cd8c05013e39146a9801d266606443a38569002502ae7558e6b001a3a9400480011be602ac05685070a2e146c7538e0b093e2d6406bcf4124e102b60558e6b001200046f980ad1d4e14d487b8569087239145b68d52815b02ac0048001190e02b46a98c05245e0e9406b85dd067e43f42be91fe81af02b46a9922f051230140228eab093e018c0558e6b01c200041198e45067e01fc0e085910b7a11b40ef8ea30cca403c7588ea105724042056ceab093e003475283d100c602ac2d08e6b01c200046f98041088e4ccc60a87471fd21dbc53386f1015a171c1198e4500fe03c40e0819b0ed605e40bb872f1e06134c17885ef1ed902b6755800d1d4a4ccc3a68793093e018c0558e6b01c200046f9800301e6033415680ad02f63912056c07f0382066c37940ab9cd63aac0708eaf038e17440f48089801a3a9400487911fc24ccc6a980ff001a3a943c88fe12666354c8208eaf007703d45334023980a44e49174017893e453c288877b10022d62006c43d0013005c01d8009086a3a92004c0ab0076035c6d68017008a008c757800d1c8a3ab40008df30006027c2428b971d563a942e484ef0112150c2a385070e0600240568334811300046f980f1105e3f1c05689208077035c6d68017008a008c7578ead000237cc0018ea70a1200ec04f8473090a3aac7528a6726764a5a01dc0231d5e3ab47538017000237cc0068e4501e2066407c8250802f008c7578447002e3aaa011c0890046035c6d684851d4a3aac2398ead000237cc21d8ea7252e1fc440c803a815b066c7354023800237cc259800d1c8a035c6d68023004201142348d530ad22db4735402380463a9406b8dad0006027c055c1991cd600046f98ead001a391407881c10cc23aaa011c0d71b5a000c643903309064b2c61c83a521f9003606b8dad00060034757857d03b2008c0cc916703260074015809d04ee226a011ceab1d5a035c6d6800d1d5e12cc2be910b1d4a00046f984ef0082008c7058e6b0bae39ca011c00d1d5e035c6d69299244a035c6d6800d1d5e39ac2be89390966442c75281d9000603347558ead004611cc055827b113502ae0008df309de01041e783e107e63a9c035c7f11032249a011c0d71b5a0034757857d127212cc917827708d9003675580d71b5a3ab422380011be6172400b81031cd6071c05580e103ca1e443cb9019103e48dc70581d5001a3a94242844d015a000c066810108d5003607085c9038e07943cb881f0f221db43c68447000237cc0018921089a002c00680ad00d6008a081c0d71b5a111c7558017008a3ab42e484a1000237cc0018199180a11cc2428ea5008213bc08184c31032410480c87f1106226a491b83f307ee151c7538e0b079e043c2588bfd0a56356c1ab41039d56038473540179aa6037400b410184e248ba055c5cd000237cc1e783db07c23a9475384ef0a1202aa06bc0011be6005473540b7800237cc00ac1a1002901f625b853508e600046f985c501e607643c787971c8a39ac7f9881f02ee0df475590ef0986128c75840179d5a3aa40008df31aa600d40018eab0b9212840388ba90e8e1d343a88fe9200e200c419881f246e130c7058473015a01f475284ef1352150c7538507116e14d496786550ad2185431480171d62033415692c8815b3aa425a86a51d6101f67568eab0b92354c25080011be600d40388751103e130c23991090ad2354c7568eab000237cc01a80710e8e210c2e484a108663a9c28485a8802f00046f981d5015a39aa00ac0170882005201dc9271cd5005e6a98e6b1d5600542ed80b6802b3aac7528a610eae1db45c88d53000237cc01d81011d5a00542768017022203fc53087570fe241043a9847b00fa018c1e88a67083e0fd439786f1040a0bcc7934017800237cc0778150802b29843ab876d01ae00ec00b80150225040653087570eda035c2778921002a005a01ec49f007903fe21c8ea6807b11ec01e40df81be078a07dc0ef0a2244fc8a740f9935247f449040f58a1214440a88eac81e700046f981dd03b2382c7358e4503361cfa004c563001103469999023109902c625b817a811b020424e84751e51022600081668013000421d81668003000c000808901e6002475280d11d4e03e470580f51d5603fc7a881491aa602340588dad094212747d48d931d5e3aa429383e106da060207cceab01f6354c07c80f71c8a034475380091d4a321c64480b12666128c3a38eb1200e18dc283889e81f7034413440f981f239140e48e6b00123a9407980890002171c0018eab01fe038407d8dad007e067457c40fb8f72147207cc0f901e6179400040f980be034475380091d4a022400184b703b2459c29680cd1d5215a415680811cd6070c755849d01c248a2069c0391191034600480f31d5a022400085c701a213a42c984fd01f6034c705850d25c220b47f49007103a4a7444f8eaf120e3aa2069c00101a200240798d1909d23a9404485c7000647147358e450292354c01c80d900e21d243a687ef0f262ee4451847301f1034604480010006322406980d11b5a3ea40808e0b01ea07346c9410181a6000c04480d11b5a3ea433e80010b2a03cc75680091d4a1434755848f0206391407b916717e5034e00180890a3a36b4068ceab01e63ab40048ea50112))))) (q (q (q (ReplayFast.packedGroup 6 0x2cd2090c7270e5205cc29c8121166a1f4c36b8d2108061fdc2cc87050cea26fc79d84710c8e3a3415380c282431c0c85b82390e5205ec08b817302120484273820306321f1c42a906f038a1ca411c817b022e05cc084812109ce080c18c87c710aa41bc39385391aae2a440e5864d127e05e458941cb928605e458a41c586aa49e40b541738a72094429c81cb02e61ca45488267038a08e43b184e6838b08e4394817b05e21c9c29c8cef0e062bec4a18b2f162a30ac2b881c484cf1ca43938b3504cb0dbc45442559d02139a0b9c539191e166c1b7839f02e509461d8825103062b8c14a92a884a333bc1aa4239815e09ba119d0a1152107e632384d680cf019c0fc826104b6377a118d0090f760992113c23503c507de02b81f6844310a45354205a0de28ea0ffcc2f1a7107b608b84ad14b9079e2f488f7041642420f1c24d0001075e0928119124a356c3d841cd881208e20e4c4d90e75025e1d28096838b1ae455841bb8dce3b8a005c3750015037e37580de83630dbc3a141ad94b6261a0d0c11705b903b6362907f0e261c5c38a86a704420a8c85181d70e1e418c11380ed0e1a493a0cdc71f0d65064e3878df48323137c1f1403f817635c201ec03f0079062e5958a6a82f7479c4348651145d05e60b78503214105de1688207189a42c20b9c6ff036d05c64428363046a00020abc36302a300048c98885079504ce38489c482270f241e382cf06c2099a040c081139504464848428820b1fd479888aa8207045c7d24101929e24ec227892281ff056c2f040f98ac6060207acd6f0d6503ce2a28a0681e31bb46a140ed8542184c11840e7951e2a6206fc6f11621035e0b7883481a70ed489240d1877e309a05bc04d009e0412058cd33136227c41038a36815b13146314081913229c202dc3930e1e163c33a808108c2016c39280ad08b21b2c92083911a5640046bf40ad8e1e02b42c1405b8e1e0e1c2be87250dd2016a056c05b0d92449a040c6750102163c86d40818cea02048a540ab979a006463c409f96a62d7c5928b8081031b2474b8c3d01020e342c786751896039c044c71d0791020633a858f072e0224040818b05ca027c15580951ae61aca04fc0810cea0a6c8a5408181120e5c33a858f0e1e15f422c809f0e4a0e5c36582e52482446c69580950101027e044845d08b20e5c33a8029003a0c2447892411a560b7c04a82ab0b1e1c3c84c81ed23210226044858f0e1e0e5c33a847f0b01022613b81ed00b502061cb8675055646bc1398d6280fb045c53f4077822e0d844568ddd078901ae3ec838280c729dc08a404b893202745218694808f13440dd4045a6da0582020cda30ca232ba01dc5950b2e139a00ac983098a3c844b64013945e26ac1b18a6a8023179c8f7400d8dd6199a005c02b005235747ad8cbc80130e741184001800239aa001c4bb242500060058eab0ba203840048ea9094e00046f980031d4e0034752804107a611d406884c31aa6206421c87f1252a3ab2006c04b000702dc6d6800b1d56174407081c700123aa400183d5001a3a9421e8ead0a121cf43fe90410f2620640098a48801b002475483d500163aac2e880e1094e11d406884c31aa6206400690410e79003607a800b80123aa4005849d1d55002e0058eb1001a3abc00080031ae607740b0400b801602dc6d6400b80223a8c15c81c500123aa404080011be6002c6a9805d006a03647d688c88017002c75280111d460ae40068ead086a3a9c0318eab038a00247548081000603842eb8c1703ce207c009c19901da30e2005c00d1d5a002475480011be613bc009805f0016382c00a84751d5500560048ea907a600046f9804107e61fb43f987eb00ee114c08985690332066c8e28e448027003475680111d46004c0708eaa802700247548081038a0ae40098d5307a600046f984ef0082411c62287f10f1a0fcc23984791b5a0114602819901be403c750401380ba03647d680d2802300347568eaf00123aa40008df300063aac05b80e10bae36b45b28eb10022354c01a80d111922ea475287510d52014440f8ea101da403a008c00d1d5a3aac75780091d5200046f980111d4e1104752847500d611d494b40118006077c25b8d2a801b3abc21b8ea700123aa40008df3087a158c00685070a364a7406b8e0a801b3a940048ea91d56110c6a993330e8e1fac29b9120801300046f98e6b001200546d6400980263aac73580111d5e1744250800d1d4e03842398009098610e40238d52802300347538e6b1d56038400480011be6145c00884391c8a354c5b6856921c601f2008c51703b202c2006ce6b00263aac23980011be60044722807f0382066c04f800d0076022400182ad019a077c75182b905623ac47508665052a3d34140400d800237cc73580111c8a066c0e0807f007602240098eab090e11cc00680031db206dc1cc809f055a03340ef8ea305723ac43328f18813f127c03180e121e61cac0f34011802612242438c87191206b404480030076076406682ad0afa3aac24f8e6b01c24a6470581c302e2004201dc0131d560034752849f1cd603842398eaf0ba2130c40c8047208200ec6a9408980263aac24f8e6b01c211cc0008df3096611647578089038e17440f284c30332066c40a8e45103a471470540139cd6003475280011be6000c75580e10156) (ReplayFast.packedGroup 6 0x3bec1e441938276152c6a084d501f2064c0a58902832704ec26a92bb098204ec43d8d410232135495d819303221b9c07e827704ea24cc1858bbd0ca504ee13581f103ae0fec26a88071ef6152c2c684fb04ea2fa4017813b02be497412a41f18a9603e40eb854903e109ae1fd84d5100e331408c802f04ea075e2a581d701f209ac2c981f084d70e740eb826b21ce16dc2da8da484d7075c2a580f903e3309c8f741d78a9606442198e3f215a0fec2a584331c7e075c1fd840c83af135440381910f0e0d6416283bf04e645d401741938a962d840c8839d09aa1c4438687130d9a1b5436c870f0e2a37148cb83fb1a0a029c4cc8fa11ef6388c0c9851d0556241496981d683271c343878d05014e1c440c981f11f1e075e40284351c7d064651984330a9e05040eb870109aa1b9c66884fd0e2a06448168b8a84cf075c13590d90bee099a135c71513cd09a61888a3e83af075c18182678aba25da0ebcf7b03ae0c14181830105f21b640a28701073a1354373854f0f2a350427e828f0e3e0a1a0ebc40b06060c142b7802e828b0514181830504d2075c01783e11465075e133839d0dce075c27d90fc83af09a40a28303060a19c436e802f0cd2099c1808701150e493421681411ef6327c0eb917d15ba21c2134c12504cf28cc2198a33086e334212ec31102f5051612e870109aa1b9c6a081450816306a12ec70d0bfe436212ac435087e4aaa128c0370c7105162aa8144849719d48f7414589c205148438251076e00a4125836f0801094618291f481cb17d49264091812203942cf854b088908de02b8049088907165c68b1083570cc45eb41a383e236020c0cdb11a76096c6db41719ab23acc12d8ec682cf173421240f986f603e20abc20b07de0c543e387c910aa229a0a8ce0101a503e632880f902a203e43bc82030c9e05c40b3904502ae26c479e8857105202bc0d54157834603e43bc82030c9e0e6c38586d306463e140ab817102ce1b3c3689045038a2c9c57f8a6d0bd23cf4427885b015e21dc0209221099e2cc479281811565071639581568357267c4d68f37132d068e07c877907361c2c36983230c9e014c8b7418187f2068a07cc0f923ce05c407c864f146e17a48228a2502ce4b5446d8a1f0ec228520abc15702e2059c0e28779015e06ac10185e903022bb47ab8606838b03e451f41ab8c9e2cfa0c0c0f9147e054459a4157a08a2c3a0a8c39b0e161b4c19187791f0a17941e383cd04aa3dd40ef8f8f03562b9207cc1710a463e1407c865102ae03e40a8415782ae26da0a8cf850ca229f207cc15101f21a8c0b8826b04b905460a890451f0a1794220818081f305448228f8508821cac53680f90bc9054638586d11f0a05443278a7312fe082c50c8c9b1a6a246452a820107de236c526419f873a09dc80483cc82a31cac351817102ce1c2c29190451f0a193c0cf815104ba1b4469a81c482a308d40a841c585de267c4cb89b1099e17a47928c1f13160f044af419f8c9e1a8c186870b0da241147c2836323da34d446d85e50b423dd42c5903f046e0afc72b8dcd04ee26d413d898b136238e44d2417182e2148c596872b0ca22d120b8d2d50c9e05c40b38523208a2c1c5738b39099e071455d8251041626ca0b8c52302e22b9c057819e83970b4403241718a464114583819f0a46059c328864f0ef2080c0b881ca84ab19447c29045068e3a140b985e504ee395a128c3ef241a13d20e5c4cf16722cb40e58857105213d446d8aba8397183483783ef16862bc455d419f8a4628e20b3c1670e161b4c0848cbd0a4628e413381670212148c12a819e838b16547ba419f929a043457341718e562d120b3c1cb0e161b4c0848cbd208a3e140b8819904a2099c1348963061e01040b081671eea3efc3918595207e0714602801d00561a3c0cf42698396099c0b88269008109ee4cb8363143d099e38586d10212187c280425184a21c2c08486d10a463e1413d855b09fe1c8c1338001046a194412e427b84f60f1c13d810902e20a041d990451f0a05840b383cd1f7e03a432891531ba50a067c28f9702c109ee0e587231eea01020b8c10904aa072c128870b0da6042465e86d10a463e144898931120205c427f4267910a464c1e241cb8ca2099c0868251021209ac0e5890084d7148c7c2815684cf194438586d3021232f48f3870b0da6042465e904504a2148c7c28c9b1226059c0b08fbf04ce25ba134cc9b04a2042429190451f0a059c0b08fbf04cd055e11a815682e305c411b4267846a3dd42ca8237180a22144b942558ca2072a128c6510e161b4c0848cbd1f0a28243688a7d04a224640868a550ab62862128c10903970e7c8228f851ece394c1e68161038a0afc0748fbf003a34041758d83201d07167c28045078d05e65b283c88243048496a804a8243048434e804b038a05e429e85390852045c4848c9b1e8e236c273820320de21643e5913a838b3d1c02581c50a72326c46d84e704063a141678dd9048e0b9439041c582421a720bcc1210d3a012c0bc88db0a72326c27382030852006c0848b0b159e2aa439b87bf09a22bd20bccb0b02421a7402585390852045c4848c9b151a33b417888db04a905ce7428347057e3732090c64d1bb1012e1378121085205cc0b540278b321fdc013840f0cf2049468c804a82e72e6429f87270c9a)) (q (ReplayFast.packedGroup 6 0x45c3dc817d0bf604e20cfc7290e4e045c5488a9d033e283c11287070dd6191c54b422586d604a4121419f8e522a443938a9d0c9a2a540cf822504872a3429e92d5151108961868729054a2a420cfc19f0416261203fc07f107907ee03f8d4483a701fc545417380fe074a0b2c07f1139057603f8ce482af01fc8ab413780fe416a080c4bb026d039e958832481cb20942f8822480fb05ec1bf8a9080f30fbc105803d02ae1af435f860b23a213d201ec361007a01e403e839b268201e401e811706c2467c987824880fb01e401e811706c23e6c45682fd215100f603e82ad007a0d9c04b8a4080eb025c329403d80ea039c01e8361012e194c19080a380ee47ba03ac0e70736028c01e807d06ce0d841bb8653168e002c2aa8321046a040441c82fb2416085c3088d0b084603943bf807508c62da403d826880eb1a0c43686ef1d863ad475c857d1d8a01d42e68e6e82030d840518101022e3e3c74241018aaa076c71f843b02c9039e08080a3022e039c7b28e8481cf1924073410186c21924905864302020e6c05183b502ba2354374803d069a19fc6fb80e682bb0d8441c82931d0904061b086430f75039e01e91ee81470d1c03cc09700f102762aa8d6108b646aa03cc03d055a22d203bc56302e500f632882d10736045c1b0803d049a01dc12181fa807b0b4401e8361207900f6051871f05ce045c4cc8f9f007a076c5ca8f8f04d900f601e82d106c21934454809d22de048c03c815c813b0e6c1a581231ced00f61b082d107361934193811705ce3e7c454860101460b7c0578021007a37c404e86990dbe3b4472b858908be167a01ec2e705a20e6c1b0864d00fa0d9c1938601022e266405182df015e1a8c1f083db01ce09048bd859f232a121c77b8d85007a191c5a3403d846a3adc7598e471d7e2a7c0b7803c81cf0f8405788a50ae6119c8ca8b41216e2b1459b8aef13822c42051c11705ce1934168807d06ce0b7c193839b0dd20d841a982eb05ca0b8417481fb078e395c4cc8601172a0bcc33a80a3119a11b41f3858281470b44326807d06ce0c9c17582e905ca0d8416f839b0dd20d4c08b82e103f60b9c1e38e5713322e541798675014618041d38219015e16145a080e71dee155471f8647082e2d1c4e189f881cf090403e836706c2361455182f701ce0e0408042f79c4e0cb475d42f387361ba439284eb0dae1b64387844b1bb642a477b8df108e234720fdd19f049207ec34c42eb9da60b42173c2d10c9a0b9a16ec39b05ba0f12173c36111521a14091836122de20e216fc3270736045c1b085a508a22fcc74283470b16077c72b87bb11a90b4603e82ad06ce13da087d2d50c9501f6087864d022e025c03e81d5885229ca087c09700fa045c087811f88523672087c11f05a20bfc08781171231047e04b807d05a2263c10b821f022e043c1b084050736002c6af82e7083a002c1cd811706c2047c78385ab0b3a1e740db81d5028e16e47eb410f812e47bc168839b022e025c03e8199021e0d8446d83c7079a139c15f8a730ac6002c1d18d0b02e646cc70084230c86447413442dd846220e2168c2ad022e0b4404b8a0685a30ab445c864d020d0ab61b4809706c601f20e5c20703950a9e2b080f880170074005413f8dbe1b4c299813f0431044e1d381128483090404b8b22848309045148727054e2c8458d8429255a0d1415685a513c90ab6144916e8483090416889e5055a24f41538b1b044208343938b2105ba0c643e388551e7a191c58e42dd821a4b5456942ad855a0b444f28af704410b4615687271642099421442b18cca1242156cb1b054f19343aa42a187c20fa431e428f820e25f2134c6530c2211120f6c9d704d105fe08b8a47141a0d8c4c140d381a6106c1b240d3822e07b44ba40c7873e031c1da817f01a606dc0dc880b2025046e09384090236085c10f855f0d0d046e209811a850319ac8278b470d2209ee8f186b284d71674172886513ea0d4c43940b7816e029211cca13122202144e2407f84f60a04150823900fe0a3c2148111022e231479088bd255a0d141b5826a84f70a8411c827b04064ab414788bd041622c2150c64d05010a3e140864d11b10a0611c872711c909ee21488d884d722a48b742558aca03e211cc8eb012f159c07c402f89b6136413a8097005d088607881f1822e10a2078c0f1085208e46d98703044207c432542398392069a110c7030e5226ec8f741f18e060834897872905de0bc41108909152103c6214890903e209bc11c8429022e1c0c394864b15222bfc10680f0847310a40e48c5d034d07c61448603085207c4119d2ad068a1d2a0f8c4291212045c3818869041a1ca48f78a9105e21f820ebc36b0251072639489ad04120664087811702222a440e48b2d0dd6413c42c88550f962234849870702f60dac094823883931c0c060419f822e1c1c73c86b52121066e214816a83270edc6ca4149846605ea09dc7a7141902462a58b61032213547bd880702762a1c8cb8d411c5e4aec0c981490336024449986fb04e61c7c45d839d055624b428e40918e3e0e7421180e509820aac04889dc8337152c09d8a8701f20b948f741498a6a47fc22281492329064e09d8d4104ea064c2ff89332406465c17286650335064e09d8d41073a17fc7178a870a9624cc21181c9032603f4149819f0296) (q (ReplayFast.packedGroup 6 0x344c29e833880db1b9c374895712c501764db803d04c231e4036871b0dc61b9c2288aea808734a46848c750566098401b80430e8e1d3c7f487bd25be035468b8c3b176d013637286e90c5e009411180550c2a18ac02680ab1a1101360088615009a344c6818c7f083e1d9c021404d8d5226dc1308c6d18d6107c3ff88490d19009614480550c2a000437286c70e3a1b8c38c86c9004a2df43158b870d5226dc01e8b6b00ba013421e8b5f05562e040748c3b25a62cf43348341210e048202ecb7d0d520acc5ba80e316e6107c16b87fe804b015437286e900ba0274684862b1a261aa44db803d04c2333c636804d034642fc0128cf7175e339c601847b039e057204ec62b0512015430a86e50dd2027405580c11a0600e420f87f9100241743a88bd700862f040d18c7e8183127c000823d00aa185435489b7007a030460a8ccc81834b4c24f833d0682030460a8c008183127c0bb86a90566127c02e81cf02e605940ae81d303f60b6c67f884908e60f3c67c84b3266e1a2a055c001047a34a466e8cfa813b000438e8719009a0aac61d809d18ea345c01b8e090085027604e8c7f1a3e00dc021876711e50276969811705661aa44db826118e2318c16d8c070682319c0e78bf080ab18540008cbb16ce18bc31580dd1966331c04e8ba325a6045c6548c07068232b45fb82b9039e07ec16d8055196102760008cbb01ba027462f86e50e3a1c643748083055602c204ec0010dca1b8c374804d1efe068c1118cb100622e8c14481aa80ab30ec65b404d80ae3dfa021c261252100460088b7300862d7a012c34125a5004601c803718d5001e37486e5051202c2000c0250dca1c743718001000e045c1b78909078e30fc868879d0022013402a8139168101561b7811708e6236c0cb8cd5086e110c21e80e1199e2dac4578ccc809b001c08b836f00021c741e3890921a21e740088c6302120ee461f80250e361c64374804d00aa012c09c888911b63e240cb80d901e233540a48443087a174408f848f19b612cc3ad4055800e045c1b78c3f00021c741e3890921a22fec0e1879d07720ca4012871b0dca1b1c38c86c90156027417280750c2a18ac317824519be333c09a84930a22336466d8563087a12cc11785bb091e0fac0c28d26809b004438d86e30dce1c6402680550932333409c86a08023014c7bf400780020044371824f0c8e27548f7400183d6030438d86e50dd201d417286af08a2088c1368437000e045c1b78000800f1b9437480c100ea0b9401286e3035a001c01e80d3051e041c0d0896d135e133c5a384c505de3c9a003c0c103d61c6c372807508a209b421b86e905ca088c35780c500032dac0008ccf19be318c12b8006818b03040f5871b0dca01d4228826d05ca0f0c0a9819b0dca1ba411186e3098a031462d8c67065e2fc2136c6e50dd201d41728223004a1b8c373819704da03640a08c7518b630cc21485d7031507ae06080250e361b9437186e70dd2110c228807505ca088c0cb827903d600f408383bb098a31e213cc6e50dd2030403a82e50446110c21d814f02aa02c46cc41eb8dca1b9c04e8cd908520dc20cbc11706de336406c8c6280271b9437186e70dd200f40838013077646fa060c71b08a203020bbcb6f182a338a0a0c3711581030637180c080231c6c37286c70d861b8c17082bd058201d42108010826333c46038cd8823f1c6c38c8473093210f45dd85bf1701036637286e30dce1ba404583bb03d6082c1b88b00818b1b9437186e90446131404e8b5f186605640a9813081571c7408b836f013a0b8c0c983c6804b009437286e3007a1ba408389b8804b00940a080aa815b314c64e8cf118f2036415a8bb0815702ac01280c50d861b2c1ad83c306bd02ae01280c50c5e1b240cb409d8dca1b8c3748223015901b60558c62804b09e4372811f00da1b9437186e9148226e45a0820b004a318c7cd80c50d8e1b0c3648e4b0139009637182790dca2d043748a411372082c03682e3018a0094055c5070d9211542aa814b015501b613c80c50dc61ba414982ad14822d344dc8a7f13f20bbc90a81770f8e01b442a842b0aaa49ec6de42ad8dca1b8c5a042938dca047a13cc6470189065e2aa9306818b1b8c37280c50ca503a63748a3f041626da062c6e50dd20b9411180c501d21c6c371855508a2065c2628c5b18ea31e44c8818a832f1c6c2288429032d09b637286e9044602c463c41978dca1b8c40940c5818a03a60748555032d03a615e86c30d924594074824f02823e4413c8192832f0af40cb824e82632fc40988bcc84d30214406425d87624b4a06ac0d505160b4a126cf8904931ca412e422b873e08ac9784243880612420f6c1ed147d063e13f82830052063a114ca07046a25b2112c729137107d616380c3206d072601e887c833f165430980088253193445c404b8e06012c8f7804b06de1c9c08b92d502523d646ec8706825304a4152404b84ca067c02585530096067c326836f0f724b0464d84e700d2012415b8f8d03ea08a20cfc7290e06067c4f58221034f1934409419f80960644172836f025219045fc404b9212067c3948117044a2bfc3768707009609bc386866b015e20fc326817b034e2c9c17881c913d60e742ba8e250c8e2c5c2738b2d09a6080c793422584ca045c11287070c8e2562112c5390c9a) (ReplayFast.packedGroup 6 0x3f84002807080330094323903a80230004012823d0d461b94374801104460a24002804d003200943518001197630dc65b404d804a1a8c000804c800b00040028039196233ec6468cf9180212741578157188d01366588a6f191900665378c95186e3262008c01100aa01740268019004a1a8c76b8c9480bb000411e80250d4633ec67c849d0baa1322023c001004a10cc21b8647047a1c6435986e50dc61b9c37480871baa4b3c260801100aa01bc3a8881f008e4c8c1dd4019800208f402a806f0ea2207c01286a3009a30dc64c82af0031011e01286a319fa348c61b8d1a8057004c01280010dca1b8c37387190dd2077429386b3086e021c6ea84c1005601540a3832913aa04041dd80ac8033036c7d740138032011c009850700ba2d545c0805f16d612fc0a68b5280bf01740238b550032054c5c0405d8026006402e85551a45017600080250026017411e80190d461554036892a80bb1b0c3648dda8027011c00c80250d46017c0098c091822303421e8c0126661d4440f844d17d9004e000805d0002017c11e802500321a8c38d85df1a4601b466c8117002501b669684a1029646e45f184c92046355202fc04700322d545c0800100bb054c495404d804a1a8c0008cbb16ce063465b4047825e1b0c3648ddb00be006401280010e321acc34086e50dc61ba402682030446464426082cb0512021c02e80d301160744036899f008e026c04e86e30dca2c043748a230dce2b3410180250d4600048bc8935021a023c5a98bd517a20fc4537409d80021c6435986910d8e1b0c36586e30d92434c77b81f509e1026e37186e51602196458440478dc61ba406986e516061a0402386e7095607443748acf144a1ca407d8078808f1b9c3748a25155210a40258acf154224dc3648889111a208c3ea92a71616329c023824081171b8c37480d30032000401286a30dca1b9c6928b831986343c65082af093e096c1d582d5133626744c6861b0901017600080250e321acc37486e5009a1304043822305120b2c00c86a30dc61b9c0458d251706330c6878ca1055e127c12d83ab05aa026c30b805d0fd2265204dc6e50dce1ba408386ed0e0e222442889970eea26c2045c05f03a2144403640878972268a036c0250d4600046848cb316ea324402184a1055e096c09b404d8032009400087190d660134036937700a901b603686e3137101b637389970dd21b94083864712b20174764806d09ce2fcc00086e90dca041c4ac87071112208c38c86b30e3608844af8f5307da07d43be406d80022fcc110895f0c4a262a02ec6e51361013601280010e321acc026862b00aa267a026c04d133d00d600089668033009438d86c30dc61b9c36485390bbe00d409785310c8e0eec00c804da076015200cc5390d861b2401a812f0a621b9c38d85df0dc6009400083bb007a191c374808b0dca050438c86b309824dbc222931f07da2c1c00c85e90675010e000804c806b00040218035009b08f40718b6680871c6c29c85df004a000438c86b30dca1ba46048d25009a2f8400c85070a12342432384b9085e2c942608c74806b14e401a8b8300862d5402e804d16a5017600c84ef0a122dcc2198b74809b00040a5892a806b009401a85c9009a206440d8fe10f264ccc3b892f714c6355401e805d01662f240a58bec80bb1b9437386e9199a318c5d289930446130404d8d96806b304400086471256000466186a30e32052c1b78be51cea00d476b8ca0809b172425080250d461322021c6e7053a0102018c53d0031009600086e50dd2013411181f3219a0a246118057004a32ec5b38ba3008632c2012c05d009a07cc61180570dca1ba41118289219a0094018825b19322e7c646804388f616fa018c0010dd2013486681ff03e6308c02b80310dca088c14480430dc62df45a78b7317ae11ec3ae8285103e2dd43988629170d0176374804d219a07cc611805700621b9411182890086009400086e3136e01740ff806d16fa2d3c5b986a917ae11ec5c382850c522dd2036c06d19320abc0a1406d8c2a1aa40368c8d1a060eac3148cf680db185409e87470e923fa482e841f17ae2f043148bae80bb000465d8b67174632c4043813c809b000402e8c5f004a320c0f78b67006e08f465d86e300aa26dc02186150dce01341448bcb045a08443a387491fd23fdc3cc823b041e4cfc39382ef0c5226546598339083e05d437a84cf07ae181202ec02500aa26dc021861500021c7438c805d00da2df45b186a9267a2e1c3d2804d0c5220041558b7525be107c7e2406d8086009402a89b700ba1854000871d0e3208f40368c990d5232940268629055632445e587471fd223cc20f8c9518763232036c043004a01544db805d006e185499e8ff70e8e3f4a02ec615004a2d7c62d8c7507561aa4636862918fd015602a805d16be096c62d405d84c2235a02ac00116ce317c12b8c82809b010c30a86e50dc6013401280010dd226dc02a8c5f0e4e131202ac6150d5201545af8c5b18fe0eac3148c6c80ab1b9437480b0809b00940008b7d193232ec63a823d04b618c499e40438dca1b8c32940258dca1b8c32980550dca1ba431780250446010c5be8b5f0c562e1c3548a3f136e096410389ec808718bc0128055009a18ac37186e50dd2088c30a843d008601743548c7f1a62098401b84c500da)))) (q (q (ReplayFast.packedGroup 6 0xf241e689990f0e45ec23681b702aa01ca06ac0d3073e0a5438a87130e1a1c4493186a70371034e38a86d9073e480406982a301da06e2069c7150e1e1c441cf83c9053608aa034c0d3007a01a477040d386c2045c5d040cf885615541ba839b068e38fc10c40c5865200f41138b46818334fc5f940b3824645ba056c675006902ae1ba82dc81070e7433b8082813f1c4404e809e80631c4404e80ab0e22027459b8aef015a2d04018853b162206c453f9319137102b6388809d23ed00c6388809d006202ae520809f86ea1eda018caef006204240868fa312a900c6388809d15de00c442b88291eee090402d91ee8063320432a8030813b19f42ca80428137084c34c4093869e41d2047c20d06310006000826a811b00040fb408b80020392011c001004502260008772810f00046fb40838002285a03dc0010f4501d600082c880e300045de406f80022f9a036c001182501a60008c5680c3000469b405f80020d7202ec00106a50156000931080a30004487404d80024912023c0011839010e0008f428073000486d403580021c92019c0010dc1009e15392d504964b5401380331b3610a44094033806630ac093921b02124b54614824116c200d40bd8911141a288c09d90ab10821e2c0d280831e7647ba01ac0391852100c61580350d2a111c01981270b32157c27e84cd0212090420380430ada20ec3e283190f0205fa021d2d518522d8477b4039a5aa47da01bca4105e22a7a01ac4030b32157c27e86d7073a23f2019ce210496000463b4031a0de2d2a015ce671c6615ac73140278002100c2cc8b610abe468c615811909fa049436886df004e19bc2a08f3904ea412c74686470c920d32013c0010abe100c8d1802b0b3213f436f86db0dae1b446158e2f004e00c4122816d04863ea483c80bd1e1622cc14140318fee2e2a013c02b0062157c20191a3004e0dcc32940318806468c2af859916c23cec33a81f88057157c20191a3004e16646158b610cfa00ac7468155115201d2015c0010806157c71785990cfa0ffc27e86df0db61b5c368824502da123a013c411004d00960f9832a8033163c120401783be3e7c13880cc802700044324011843a0854195400787de38c427a4005a0120f2a000c017002614e4008800500021c6c37286c70d861b8c38c86c9000e055435985e70876194c299863d01b201a46cc4017800200140a7892a8027004400087190d66004c00880050002110c6988cbf1a461aa44db803d029e3362009c01100021c643598011002634c40008cbf0566303400286e50d8e1b0c371843b0882343467e8d230d52038c32989b70c2a18f401e81fb039e04c2008c005000e053c0ad8155003210ec2208bad002200946068d2319fa34b407780168023001c002815b02aa053c00c843b175a1b243618ddb0e36178400886e3189e2f7c57e4025800a056c015401180220066002807b00021c740bc40138026001a008c007000a004400c815b004900ae0aa8be28033001c002815b005604240cc80110dce00043728019006232fc6298d2d1a46038c0e384a1237201040f28797103e130c1f78b268057001c002815b000e00ac00886e70dd2006401280311a4646e4020817b021a251a018c6e709de0102012c02b0dce001436186c917c6053c6ed826e80331b9c00c8041004a00c45ee402b82aa0012012c44100090066002844119f9004e0ad80048023001c002871b01fd001e000892a800b1c6c0089049004a000438c86b30026001c0ef8005004a191c38d86c50d9212ec001917d0ebe119c9638d468023009400087190d66004c008800780020222002c007002600142be81d9004a000438c80f4800f004c00288f911f5001601280070056000400981d90e321acc6b9871b091e001422280190a0e27546e340198032015437186e90aaa034c09c899c8057004c0ec86e9219a004c01280010e321acc0758d72800f1c6c37286e70e321ba401a80250c8e004c00087190d6612ec39c8025000200ac00c8055000a1a8c0198cb3192231b41578037000e44b2019c001004a195400981d90e321acc6b982c7005608f421e871b0d8e1b2401980390bce0b3412f809300b6063a019c01900aa004c021803307aa011a019c033006e2e6a023c4a500de18243a385070fd6295c2b484568087006402a80250d46000465b8c9518e22ecc1578037051644b201cc001004a195400981d90e321acc6b9843d00320154015871b0dca1b9c02884150bce0f3c6e38f450a0e15a401c8d1704a231c201cc4a5204e4a72015c01303b2001401286a30e361b9436386e70e321ba45ba8b79094a0f5401586550cd20d440678b7d197211cc23b8475169e2dcc02890cd087a10542f3809f0352302a015c0250c8e004c000871900561aca01ac4c1219a12546cb402b89761ce2002c0250c8e40ec000871d0792001421b8b8116fa2d6c2eb871b0bce00045b38b63055e018402180250e321acc323843316e6004c001802b22fa04045aa8f550846070c0468d4716f100ae01280010e321acc0098527002327540804005804a1a8c00087190d66191c21b8433000a33f46918039002200d40c681f51a3500460008cbf004a191c35186e50e321ba41118297051229bc64e4005800a009400087190d66191c0fa4005808e141c219802b0032000411e80111032) (q (ReplayFast.packedGroup 6 0x2547ca820701321934031806b0142012c0f68a5b0f96223c38380b90a72164c28280248097025402588891f12424c54e40a18c9a01ac73e80b880d7002432680630132038c7ca82070e4e022404a878301421f2c3e2888f0096275c035915512a62bb470f8ac280d700242f98727002222fc54e87b500d50286849891b06310266326801112120e4c0718f95040e1c9c04a8a7d168a33cc17782350f8e1f0c46187a902250226044809907460284273821712120e6c1b5827f076e0f1a044c03b01321eac1cd80890142139c04c80ed042e1e7c053c64d1be1022600480a109ce0e6c04440a180121c343378ad7014200bc38181a681430024337870d15ae02e204cc099131e085c06c83a301b6366c04cc01101c602540178099074229cc59c823506ea078a04cc02f02d600bc0048f7915e2139c6ce83950113022404c40458b2a00e201dc02f1b390046017864311d90026004870323de193401d400991b600ec008858b0e1e00240228011007602842bf80e4814300ec3268703116a011402588891f12004401d81150406193404a90930c42048405080e91ec10286008803b022a19344f4810b2195011601d864d0142011444040a18022162c01d870f0012045406c821701b50116008858b00761c3c0048115040619340718095008a0284310812111be1c1c44487ad1f122af448c89cd039629f2050c0110b1600ec3878009022a080c326809501d2188409088df1a863d82022c1290075004601d81150406193412080450746028400888b9007619343818727171e3c5453e84d11456190c2f68ffc814300ec02283a304820454101864d0096222443180a10c8622040538a3f1476430451c40a78482012c44487d51f12025484987271692394454e87891e19028601d8115008a080c01d8267009622247c483a30c9a02543818af70e4e22d478a8ecd12a5011601d864d0e06011405a8ee6808b01142cb803b022a0e7c70785570196183c01c8035014e1fec7cf80a081970e7c2cb885f193502d6071803b0c9a0454022804b11123e243d68203012a1c9c8f88a9d240e0a3451f82cf0169011601d811504061934022804b11121c9c4408f930f5a20444a94045848200ec08a91550c9a038c3818f930e4e22045c7895314fa113c04280451ffa463c11a8daf08da032c63040458c8600ee01780ef129600ec017804501e21ca406940f181e200bc4f88b3b0076011407780950e06090407a84e722aa2adc1118df1010a113c2378dbb063a421440940f5804e00ea069c785164d0116090803b01e203bc01384e71be2034c022891c81a700bc013872909ce4554120846f167627c45938ab70ab228f2022c0f101de00ec01384e704460114085916e808b386c3ef403b8e4e034c01780f1008a03b459f86212092026401d40d3805e03bc04a80f101ea252c0768223146e00ec0698aa081eb00bc570404581de0114090804b1112208c04a802f12962b845818aa11402238c51b404581de0254090802f14b21c1c444882312962b845818aa1140228dc084816b06ea002c1a38563008903c60778095005e252c07680f515c203c40908b0315421bb451b87071112208c50081090ac649cc1ba800b008a0d1a078c0ed01f60e7407882a481f703bc076802f14e603d45708b3b0c42236c1208ab7089e03ec51b85a51b3903ee268802f1296025496185fd112d03d696a80ec81e30b645d540ef95ee03b6381802f102503a62c88187073218cc86540e3805e038c4d840db8c9a0e6c1ba807701b62432072c64d00ed036610f898e812b040c01e80e50e52036404a8077135903963948103007a00bc32682df134d036639480d9007a038e3268e0281b70bec326839b0016357c1a38e851a5e108c6c482bf2366447406a40d9820600f41b0802f134e155446d8c9b1d0a08c4273409582060e8c01e89b1005f07c407180af0852012c4448851012a00bc27382030c0e1af47c480e301b603642a4824881b310a4025888910a2025401784e704060362017c4290096222442880e301ca036c1d2859b005e03b4077860d07da04ac1029055021203a415481bc81df080c07440ed81b6039436b83e501c503a604a813881cb10a407180af012a038c09c804b11122144101860d07da46d430386bd049903667c480d880e701cc44140e388520394071804b1112214404a870301d212f410184e701d72bdc8f740e981c6025444040e59c0a038e04a8139009622247c4820301c60394088913a81cb036c17280b481c7080c025888910462144071801b0c8e042450081d71e7a2c1a071c0950096222493483ef1f12214408886471e7a2a048498a10812b039407480db01c60254214867d05ca1acc4c0835081d30394214804b111a036c38188db0fce42da071c0e301cb1c0c1a640e381b619f4214839d05ca1acc4f9836f13020d4436040dd89ba090206dc429009622247c481170c06036c08889d101ba02c484989c681bb07f421440db8852180c33982210852045c025888901b61eb44288603044602c40be803b0c1a0fb48f291ae81b73e4c2148117009622243558221104621443938a3f255a006c4db8203021241d45a48af1158602bc0038aec81b3145410240d58aa21112069d0490d3901f603e8c2502f501ce57b839f0e221c3438787150482034c06a86250c82) (ReplayFast.packedGroup 6 0x41e2d0805b0ca6067c04d869f0246242c13b92d3004a034408580d91bf6113c2688ebd009608d407840c98216009409187c710ce050204dcbf30246032401285ed0ca607340cf85a10b6a026c083810b0cae03620a0ca2d01b10326329867b0be62fcc25984ae8133032405f85ca80ef038c072807711b60264076826901b104ee04a8085149904e61069091011d02ae773808501b1028605080850155043604c810d010d046696a8255023202d209bc0cd07260ecc8f9412980b6114208cc11902520954086809882532bdc12a80868233042400d86850ac63a141a383751f1e076c0b040918122439a089c135041600dc0584111811e423c44841058196168c06940fb8c9a04d496a811481eb04d4035896f016204ba079c5690b89037e2b485c081a315a423640c38ad2065205dc5870481027e2338240813716cc12040918b620902041c187048101fe271824080fb139412040738b220902036c58d0481016e2c5824080b31c3c1204057822e0a3a029c03d098d012617e809a807f02fc01f4047807a42c201bc001116900c68198cd68057191492a860b10561af423e400381da036404c8079016900062d280030002009434980c905ca00dc0548193073a01742ce80730c9a04d432381230cee1acc34080470056045408280f48057011c00080250c9a04d4001869301920b9401b80a9073a017401888dd207e0d842ce86770d6609dc06c866515ee0e9c03e83df010609040d780730282082c90781670055011e01b8af71dd500de61389f5000200943328681008e000c138869301920e7445483610c8e048c0c98809058600c45ca83df074e09dc46e81bf0c9a04d42f4805d05ca1a8c03e80370abe15540ad8159009201b42c484cd00a608942e983ae80a7011c00080250c8e048c00186930192064c4048031073a0f7c46e805d0916193409a82e51dd6019c0b880f3119e0452024c001004a09dc02383a70c9a04d40018693019222a41b086470246064c40480310bd20b940898eeb00ce03cc467857701f500de006848b009211140af84170a3a11cc03682410276134401b8bc6809310ec602852f08e601b4088813701a604ec29d87af1d823be47798efd04a60abc252807e808f000401280030d2603241ef8bf28063000401280030d260e741728677053600c40298049008e1acc1e48b6517e5012602c80a8808f19dc1728001004a0a6c0188057008e09c4323902b0092014c091864d026a016c2ba8091048204442dd864b1dfe3bac2af818102e2325c2808479109e13343a2405b8c9a04d40008025040600c433b82e50536015c0238099010e046410080b4808f0ac43594031853619344374003817a02ec000802504ee0994068400185ca000c1ce86770d66000402380c9118212ec613805b1666475c018836b013e266202dc05b04c500c6001804705ca19dc35984b90976193409a87e70d02009c32381230bd6090401891dd1dd6050c56f80f48063037c0898879006200da023c64705ca19dc35986552426309a001c00313e9010606b8099047e03b2001c6550c8e309c0018bf305ca2ccc1b783750c9a04d43408677024649fc42e9213018626640068f3f025204cc02084e9008e020c1208c5101b1011e023859f071a247c09c41438082134432681350c8e048c46780b8808305042ba809125aa090432681350bd601040778aff14da134c37a82ef11ea23da020c14101220104239813882830994078864d026a012c0f3813d8c8e048a020c041004e4b5477f4041954a236c020413b9dea16643ed41398b8e3bfc32681350bd604e408b85c70caa0b9433b813b0aea090490481110b76113c1b78eda8277193409a80d313821f6a09cc12b027209042ba80d30c9a04d43ed8119017214ec177887e8273171c2b481110272113c77f41398256034c05c84d305de2efa004c009265501f6004807c826f002447340c58012031209ac009168100c60048030806f002401b4133801208a2098c009047104be004828081e70024079412b80120712040c009010104a6004818a824b0024099401580120052091c009168d0486004895c823f002444c411980121a8208ac009066d044e004865a8223002477b410b80121a0a083c00913c5040e0048f328203002452e40ff801223fa07dc009141903d60048a0681e3002452940ef801226aa076c009137103a600489da81cb00244fc40e380122d3206cc0091589035e0048a9e81a7002458840cb80122cda05cc00914fd02d60048aee8157002454140a18012273a04cc0091481025600489ca811300244c140878012255203dc009131101ae00489c480c7002448b404b80122652017c0ab00161a642b183b51dba21b2012c009169500462ca807a80131c9c012801100121c340178b3f0cd601bc0b540259b4e0046008864d0012004402580250ce2025438180b9039a09dc3938f15153a254c01dc39d010e035c12040118022012c00480250ce21c3404a802f02d6252c0dd8ae10d3a2a82008c063004a00bc04a806b0096002401d8277062607543e087cd002224a40718b3918620722035c02f01120094048849680c700240128145011235b2025c089005e28dc0448128804b00bc044804b004a28da025c0890e4e00943268a3e804b0224012822309ce236c07680258e4e0224008800901c6))) (q (ReplayFast.packedGroup 6 0x1ac09a86550e6e285433a8045048e0b3c7dd83ca8067002c071864d022600763268135007a046418c87c710aa325c09e401b800e002c071864d022600f408c8001026a287c074808f0f8e215400d90750049006e3268135000203a408c803d011e1f1c42a81b5025d001e071864d1dd6038c000800b0036012c08c855112de002404482f1026a02c4003807b0f723baa00dc00b12de038c000804b133e3bac3268119026a02c4019801b0a7211443dc805b003a01ea019c64d0002257c474801300d20b3c3d080888037133c4b780ff09e62fd441582ef0f96015c18c400b81c60dd4019801b1dd6000495690a90c9a04d4176800b0256191c1cd8123018a03c40808095023e231a00dc0331dd6038c1ba839b0036191c01a401b8002006c1a280a71bfa45ba01ac0c50171002e3268555000200241cd823300161a6417a8423027d002e0008009026a1554005839b1be200d436f86d905da1b4c18d8d5d00a2013c83089f3046e109c1e380cd074e238487c8eeb01ae024c0124035800202cc65e403381c60dd4019864d00021f4441c4033873625e407180010c9a19ca016c035005a060a015c01723dd00260048033006a060c38f9048803b0fbc015400787de0c5c32287c91052001a004c01d03620024021c64d026a013409e40098012038a01fc64302690026484801d0e220e4c00480e5007e00f42e1403f8d4602e41a191ef211a1f1c0da803f004a170c84687c710aa1a8c40691410156119409a403f8d4647bc008802f81b2072c2e14009803a00fc08c872b0011008608680b4803b0084323802100b20e5417d871123de011c0a8802f199621b40f9808b003a4b92017c02100b210ac8f7811906861c4417d80710dfa0e5401f80110bf202dc055800f04fa190c03087d701a9008602c83950e2200bc77091ef0686194c01e811908ca154405580b7001e010c2d380208087042c34b8ccb063a36fa017c059072a0bec02e864d005e04d409183950e223bac87c8c590086413c42c87b300c602b44088efe80c70bec34c871f02463bac09a90f9209e21643d9884f10b6010c62c839505f624241c2886d1c364b9400c8eff00c61a04039405d8cd6048c326805d0d02019406086b280cb04d43358eeb21f2010c82788590f6609ea031c72d00c90176335805d0d6600fc02c8123121204d403e866b059e018c0608eea80c7048c09a85e9121201b4427885910b61ecc3fa8073012a018c04084a902760a4202ec6af00b901f602580f101d233043fa405d80b20e54582805c80e7048c77587f5017101b6303806d008a010a036cc850c0e274c104807a80b31c4401f806b1226287c1c988b50c96193408c805f008e285407d9255104e21540da880f10d6113c07a8024808f016c048403f808e193401f8647008d010e775820921f100fe0578043024600fc024c135009a043a023ceef23de010e2a680f8807f327c51984b706de00fc08d82a50086465c391806d063e037a021c409007f010c093803e80870de40c88223008e010c036859b0e0213540d88a4f01862ff429880f709f23502023c0430b3206442cd804721724c4c6a040478086166c2c98c590086164c0248135008e08343254049832243e2023c0430b3206440368723008e1f9408b80a10ed1011e08b816f06de3902021c373026a33140848191022e465c1f68d9102464b54325811121f100fe380819109aa0be4662854b1a821c5404680e6806b004c336803380661c4403791ee80671934009c035006604d402c803f002600b4484818310c219ac0218049020a02e41778047088e250409181e71dd5011e5da883b1dd61f14023403f8066482c3254013805a00cc0c18909007e47bc37e85f90cd6004c4a0869100864b4c15086f701322b6201fd20b121204d40918035007e04cc026c0b903ce03b201fc1350066048c7bd802d030619ac024804309a200fc96980b10446396c2aa85d91d1100fe0778a6d119e05ea01ad1ef0067328c03f803f0b2e0e6402e80c71212194c2fc80330da60c1c76f90d308b603ca019c02d009a01cc03f8597007e031c01990d30b2e0e6402e80f323660e3405440338732165c388803521a60e64388802d00fe00fc13e865d2482165c0db8635218e179c05f80f30b5e1464019403f8b2e0e640418043007e09f432f80bb00fa04743f1407f805a2ffa039c02d0cde2ffa02cc02d1dce01642cb802d073201745ff4059805a43e2024c04d1b45010e388839900e600d201fc07f013e02ea016caf7000247ba010c6530cda17cc3cd802114ee03f41fe86f702510086329866d19ea005c0108465080a011414c8f35017a4142010c6530be619b43cd8017188200d402d86f7005a00847cc803f1212036a01fc0171f3200b413f82bb1d09005e329867b006e026c0cf8017039a00fc34f804301fa32ac1fe86f68087194c33d8037033e2bdc08c867b0d3e03641ce802501a2042c2278df9050e007c0148049025900de02c8036807f194c33d839d002e026c0cf8af7007209dc02d802501a21a7c085804305c600fc155825d180a03642278ebd1a9e3b82021c653073a005c04d813716d206241398e7f0dba49045f9403780b6010a00bc653043600dc04d819f073a04642288bf325aa016c0838017017240247fa401784060e7419482ef062e032400b90090791) (q (ReplayFast.packedGroup 5 0x34081811901ae0e4c00180d908ca004409a80250bd6014c0764003800e1a8c001800d01ae002400583430026045c03b80b88027001c35180031dce002c1a1811901da081c84d81ca80070034003810302320c343518017013a000c01f400d801a00f42e18006801b001c00586a3001a02d48f783431dce499c3e381b511b600ba006c0070d463c541ce800b061a001c35191ef0686499c77087c710aa0034008819f004a04d4089906e801b001c35191ef00160c340108343000604d433d803a8017001c35180ea800f001c071800b001a010c325400786de001a007d0f918b2021477f400d81c61934006801307261c4402f80010012001c0058015001e302c730815917e611143238b9c801f00341c980e30e22017c32680130016000411180b1026a046400c804b00f604841f7800f2172379200cc0e30002002c32680b10232003400983930e22017c00c800f003a04c200cc0e30c9a002c00080070446046400a800d07261c4402f80131aea02941e48067003e400a00ac0e30232002c3268007001a0e4c388805f00260004058802302aa003c098801d02410036071864d00160004003822301620464006839f0b2e005405687b902b22f3a00ac00d01c6165c1cf864d001600040038223016204641b08019179e495c0db806f245e05a400a86b121a602a4033857b00aa18b403a4019801a001c0ac8c9a801b038c326800b0002001c058813511b600646058e6106de05640aa8bf3088a32d43238417096e048c217800d1a7e456c30e401981c6002c000864d0162088c46d81190b8e37ac00c8ded17e6179c6eb805b149e03846e781c103d21e5c40f84cb09922d5c2248de712e237a200cc0e30016001c1b0811900021934058822311b614e42a881250c9a04d4323843d024637942f4813901f5001e071864d01c6002c00380010445001e005801b0c96006c00380e30002006410390f88033001c01e80e318ca00b400c839f0b3a02b200cc0e3005a19d400d8007007a002c0008da318b246a46f180291b52006472f819d1c8245ac74985d30195006600480390032041429b8e928053412c7d48f1b1b2635fc0d9802926d100b600d8007007a002c0718001005a43e46d18eff18b246a4042863a805b038c32680e300363bfc6d1802d073e001c01e8001026a01e41f78109079a0f1c74882e903c200c200dc0070016038c32681130036328c00e801b000e002c071864d022600f400085530f72058c0988da88037001c01e800b01c619340898c650232378c09a803300360094335806f1816236c08a8e611d21006e00d800b000e038c3268113023200cc51284cf0002) (ReplayFast.packedGroup 3 0x9700064b548f786470002193444380028003194c0008005000601240914001800e001400082230162000c386866b107e000c2af8027022e00041b792d502c6003c6d44007822e001409a802512120102002c0af0007000c00280b901da002c1cd8375018a001c00480ce800f000c00580070d46028a002c00300164ab41a2916f00060dac956800b042e242413f82c50009000e001829f000d002e003800d00161a8c8f780b501b2190c09a811915ee021c00884f51e4a173c41086bd004a41ac13b867101ae3dbc01b401189a2133c06e80d2801b001c351802a8017001c351834c8007000c2f180068007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38963 : (runProg 6 (evenMask 217) (s38963,get4 s38963 0) p38963).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h63 h64 h76 h80 h84 h85 h96 h100 h104 h116 h127
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u21 := (R u85 Z1023 85)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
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
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
  have good : Claims4 f s38963 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3651,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u85 (R u65 Z856 65) 85),Z5320,(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨Z1746,Z6202,Z1746,Z1746⟩,⟨(R u121 Z2551 121),(R (R Z7197 u80 80) u104 104),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3840,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u85 (R Z1072 u69 69) 85),Z5537,(R u85 (R Z1072 u69 69) 85),(R u85 (R Z1072 u69 69) 85)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6400,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2825,(R (R Z7480 u80 80) u104 104),Z2825,Z2825⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1274 121),Z5805,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2186,Z6620,Z2186,Z2186⟩,⟨(R u121 Z3060 121),(R Z7847 u104 104),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z629,(R Z5108 u84 84),Z629,Z629⟩,⟨(R (R Z1470 u30 30) u61 61),Z6014,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2342,Z6911,Z2342,Z2342⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3707,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z911 u84 84),Z5383,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u100 Z1792 100),Z6256,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R Z2637 u52 52),Z7274,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R Z296 u69 69),(R Z4146 u84 84),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1113,Z5714,Z1113,Z1113⟩,⟨(R u7 Z1986 7),Z6438,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2877 u127 127),Z7578,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u76 Z479 76),Z5007,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1336,(R (R Z5836 u63 63) u127 127),Z1336,Z1336⟩,⟨Z2228,Z6672,Z2228,Z2228⟩,(R u126 Z3208 126)⟩,⟨⟨Z663,(R Z5165 u84 84),Z663,Z663⟩,⟨(R u126 Z1544 126),Z6052,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2401,(R (R Z6941 u80 80) u104 104),Z2401,Z2401⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3741,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z943,(R (R Z5417 u63 63) u127 127),Z943,Z943⟩,⟨(R u116 (R u100 Z1860 100) 116),(R Z6312 u80 80),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u116 Z2694 116),Z7310,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 Z327 71),Z4350,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1165 71),Z5750,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2044,Z6520,Z2044,Z2044⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7627,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u76 Z529 76),Z5037,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1375,(R (R Z5862 u63 63) u127 127),Z1375,Z1375⟩,⟨Z2254,Z6737,Z2254,Z2254⟩,Z3328⟩,⟨⟨(R u7 Z707 7),Z5202,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u96 Z1634 96),Z6098,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R Z2451 u127 127),(R Z7017 u104 104),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3563⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3801,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z982,Z5483,Z982,Z982⟩,⟨Z1905,Z6360,Z1905,Z1905⟩,⟨Z2757,(R Z7403 u80 80),Z2757,Z2757⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4719 u63 63) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u96 Z1217 96),(R (R Z5778 u63 63) u127 127),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u121 Z2125 121),Z6568,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2964 121),Z7802,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z5077 u84 84),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1394,Z5976,Z1394,Z1394⟩,⟨(R u76 Z2284 76),(R Z6886 u80 80),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3384⟩,⟨⟨(R Z754 u80 80),(R (R Z5284 u63 63) u127 127),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u65 Z1698 65),(R Z6150 u104 104),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2503 u80 80) u128 128),Z7084,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3670,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z877,(R (R Z5326 u63 63) u127 127),Z877,Z877⟩,⟨(R u100 Z1752 100),(R Z6214 u104 104),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R Z2584 u52 52) u58 58),Z7212,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨Z269,Z3859,Z269,Z269⟩,⟨Z1076,(R (R Z5550 u63 63) u127 127),Z1076,Z1076⟩,⟨Z1960,Z6412,Z1960,Z1960⟩,⟨Z2832,Z7497,Z2832,Z2832⟩⟩,⟨⟨Z440,(R (R Z4936 u63 63) u127 127),Z440,Z440⟩,⟨(R u121 Z1280 121),Z5812,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2194,(R Z6634 u104 104),Z2194,Z2194⟩,(R u116 Z3117 116)⟩,⟨⟨Z637,(R Z5146 u84 84),Z637,Z637⟩,⟨(R u85 Z1484 85),Z6028,(R u85 Z1484 85),(R u85 Z1484 85)⟩,⟨Z2347,Z6919,Z2347,Z2347⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3713,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z915,(R (R Z5396 u63 63) u127 127),Z915,Z915⟩,⟨(R u100 Z1797 100),Z6272,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u116 Z2645 116),(R Z7283 u104 104),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4166 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1121,(R (R Z5724 u63 63) u127 127),Z1121,Z1121⟩,⟨(R u7 Z1993 7),Z6494,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2888,Z7591,Z2888,Z2888⟩⟩,⟨⟨Z484,Z5014,Z484,Z484⟩,⟨Z1341,Z5844,Z1341,Z1341⟩,⟨Z2234,(R Z6686 u104 104),Z2234,Z2234⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨Z683,(R Z5173 u84 84),Z683,Z683⟩,⟨Z1564,Z6066,Z1564,Z1564⟩,⟨(R Z2422 u63 63),Z6949,(R Z2422 u63 63),(R Z2422 u63 63)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3756,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z964 u84 84),Z5455,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1873,(R Z6322 u80 80),Z1873,Z1873⟩,⟨(R u116 (R u100 Z2700 100) 116),Z7346,(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩⟩,⟨⟨(R u71 Z331 71),Z4555,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1172 71),Z5755,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2055 u36 36),Z6532,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u121 Z2952 121),(R Z7713 u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z574 76),Z5045,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1379,(R (R Z5870 u63 63) u127 127),Z1379,Z1379⟩,⟨Z2269,Z6793,Z2269,Z2269⟩,Z3352⟩,⟨⟨(R u7 Z716 7),Z5216,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R u96 (R Z1656 u80 80) 96) u128 128),(R Z6110 u80 80),(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R u96 (R Z1656 u80 80) 96) u128 128)⟩,⟨Z2459,(R Z7028 u104 104),Z2459,Z2459⟩,Z3569⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3808,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z995 u52 52),Z5489,(R Z995 u52 52),(R Z995 u52 52)⟩,⟨(R Z1919 u69 69),Z6368,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2766,(R Z7412 u80 80),Z2766,Z2766⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4730 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u96 Z1228 96),(R (R Z5785 u63 63) u127 127),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2136,Z6576,Z2136,Z2136⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7814,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z599,(R Z5082 u84 84),Z599,Z599⟩,⟨Z1409,Z5988,Z1409,Z1409⟩,⟨Z2295,Z6891,Z2295,Z2295⟩,Z3390⟩,⟨⟨(R (R Z783 u12 12) u32 32),Z5295,(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R u65 Z1704 65),Z6168,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2509 57),Z7089,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3677,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z887,Z5368,Z887,Z887⟩,⟨Z1756,Z6222,Z1756,Z1756⟩,⟨(R u116 Z2602 116),Z7245,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z287,Z3866,Z287,Z287⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5571 u63 63) u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z1972 u104 104),Z6422,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2852,Z7523,Z2852,Z2852⟩⟩,⟨⟨(R Z461 u12 12),Z4950,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5816 u63 63) u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2207,Z6644,Z2207,Z2207⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R Z647 u69 69),(R Z5151 u84 84),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1496,Z6036,Z1496,Z1496⟩,⟨(R u126 Z2384 126),(R Z6927 u104 104),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3471⟩⟩,⟨⟨⟨Z35,Z3727,Z35,Z35⟩,⟨Z922,(R (R Z5402 u63 63) u127 127),Z922,Z922⟩,⟨(R u100 Z1846 100),Z6292,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2651,Z7291,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4187 u63 63) u84 84) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1137 7),Z5736,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2016 71),Z6502,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u116 Z2917 116),Z7596,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z5020 u63 63) u127 127),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1362,(R (R Z5849 u63 63) u127 127),Z1362,Z1362⟩,⟨Z2238,Z6698,Z2238,Z2238⟩,Z3318⟩,⟨⟨Z695,(R (R (R Z5182 u63 63) u84 84) u127 127),Z695,Z695⟩,⟨(R u96 Z1580 96),Z6076,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2428,Z6968,Z2428,Z2428⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3776,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z969,Z5468,Z969,Z969⟩,⟨Z1888,(R (R Z6332 u80 80) u104 104),Z1888,Z1888⟩,⟨(R u116 (R u100 Z2709 100) 116),Z7376,(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4646 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1195,Z5766,Z1195,Z1195⟩,⟨(R u57 Z2089 57),Z6544,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2956 121),(R Z7723 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z5053 u63 63) u127 127),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1386,Z5956,Z1386,Z1386⟩,⟨(R u100 Z2273 100),Z6807,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3359⟩,⟨⟨(R u7 Z723 7),(R (R Z5234 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1663 1),Z6118,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2463,Z7055,Z2463,Z2463⟩,Z3575⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3823,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u85 Z1053 85),Z5497,(R u85 Z1053 85),(R u85 Z1053 85)⟩,⟨(R Z1923 u69 69),Z6378,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u126 Z2807 126),(R Z7437 u80 80),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4906 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1242 57),Z5789,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6586,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3032 57),(R Z7826 u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z612,(R Z5091 u84 84),Z612,Z612⟩,⟨(R u96 Z1427 96),Z5996,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6895,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3422⟩,⟨⟨(R u65 Z840 65),(R (R Z5302 u63 63) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1732,Z6178,Z1732,Z1732⟩,⟨(R u121 Z2535 121),Z7096,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3691,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z907,Z5375,Z907,Z907⟩,⟨(R Z1787 u36 36),(R Z6236 u80 80),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2632,(R Z7267 u104 104),Z2632,Z2632⟩⟩,⟨⟨Z291,Z3887,Z291,Z291⟩,⟨(R u85 Z1107 85),Z5582,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R Z1976 u104 104),(R Z6430 u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2873 u127 127),Z7553,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4965 u63 63) u127 127),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5826,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2221,(R Z6656 u104 104),Z2221,Z2221⟩,(R u126 Z3204 126)⟩,⟨⟨Z652,(R Z5158 u84 84),Z652,Z652⟩,⟨(R u126 Z1536 126),(R Z6044 u80 80),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2391 126),(R Z6933 u80 80),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3735,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z938,(R (R Z5411 u63 63) u127 127),Z938,Z938⟩,⟨(R u100 Z1853 100),(R Z6300 u80 80),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2658,(R Z7297 u80 80),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z319 71),Z4290,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1149 7),Z5745,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2022 71),Z6512,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2941 57),Z7617,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z522 76),Z5031,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1366,(R (R Z5856 u63 63) u127 127),Z1366,Z1366⟩,⟨Z2242,(R Z6716 u80 80),Z2242,Z2242⟩,Z3322⟩,⟨⟨(R Z702 u80 80),(R (R (R Z5192 u63 63) u84 84) u127 127),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u96 Z1585 96),(R Z6084 u104 104),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2438,Z6993,Z2438,Z2438⟩,Z3547⟩⟩,⟨⟨⟨Z87,Z3783,Z87,Z87⟩,⟨Z975,Z5475,Z975,Z975⟩,⟨Z1899,(R Z6348 u80 80),Z1899,Z1899⟩,⟨(R (R (R Z2741 u21 21) u54 54) u61 61),(R Z7391 u104 104),(R (R (R Z2741 u21 21) u54 54) u61 61),(R (R (R Z2741 u21 21) u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4691 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1207 u32 32),Z5771,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 Z2117 121),Z6554,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2960 121),Z7751,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u76 Z588 76),(R Z5066 u84 84),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1390,Z5968,Z1390,Z1390⟩,⟨(R u100 Z2279 100),Z6860,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3376⟩,⟨⟨(R u71 Z746 71),Z5274,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1689 65),Z6134,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u64 Z2473 64),(R Z7069 u80 80),(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3593⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3833,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R u85 Z1060 85),(R (R Z5502 u63 63) u127 127),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1931,Z6386,Z1931,Z1931⟩,⟨(R u126 Z2815 126),(R Z7467 u80 80),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4914 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1265 121),Z5798,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2173,Z6606,Z2173,Z2173⟩,⟨(R u121 Z3047 121),Z7837,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z621,(R Z5096 u84 84),Z621,Z621⟩,⟨(R u76 Z1436 76),Z6006,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2332,Z6900,Z2332,Z2332⟩,Z3428⟩,⟨⟨(R u85 (R u65 Z849 65) 85),(R (R Z5312 u63 63) u127 127),(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨(R u100 Z1739 100),Z6192,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u121 Z2544 121),Z7162,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3661,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z864,Z5321,Z864,Z864⟩,⟨(R u100 Z1749 100),Z6206,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2560,(R Z7198 u80 80),Z2560,Z2560⟩⟩,⟨⟨Z247,Z3841,Z247,Z247⟩,⟨(R u85 (R Z1073 u69 69) 85),Z5540,(R u85 (R Z1073 u69 69) 85),(R u85 (R Z1073 u69 69) 85)⟩,⟨Z1955,Z6406,Z1955,Z1955⟩,⟨Z2826,(R (R Z7482 u80 80) u104 104),Z2826,Z2826⟩⟩,⟨⟨(R u65 Z430 65),Z4921,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1276 121),(R (R Z5806 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2187,Z6626,Z2187,Z2187⟩,Z3071⟩,⟨⟨Z631,(R Z5113 u84 84),Z631,Z631⟩,⟨(R (R (R Z1472 u21 21) u30 30) u61 61),Z6018,(R (R (R Z1472 u21 21) u30 30) u61 61),(R (R (R Z1472 u21 21) u30 30) u61 61)⟩,⟨Z2344,(R Z6912 u104 104),Z2344,Z2344⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3708,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z912 u84 84),Z5388,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u100 Z1793 100),Z6260,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u116 Z2640 116),(R Z7278 u104 104),(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R Z297 u69 69),(R Z4150 u84 84),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1114,Z5715,Z1114,Z1114⟩,⟨(R u7 Z1987 7),Z6440,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2878,Z7588,Z2878,Z2878⟩⟩,⟨⟨(R u76 Z480 76),Z5010,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1337,(R (R Z5837 u63 63) u127 127),Z1337,Z1337⟩,⟨Z2230,(R Z6674 u104 104),Z2230,Z2230⟩,(R u126 Z3209 126)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5169 u84 84),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u126 Z1545 126),Z6058,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2402,(R Z6942 u80 80),Z2402,Z2402⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3750,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z956,Z5425,Z956,Z956⟩,⟨(R u116 (R u100 Z1864 100) 116),(R Z6314 u80 80),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u116 (R u100 Z2695 100) 116),Z7312,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩⟩,⟨⟨(R u71 Z328 71),Z4395,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u85 (R u71 Z1167 71) 85),(R (R Z5751 u63 63) u127 127),(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨(R Z2052 u36 36),Z6522,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z2949 121),Z7629,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z531,Z5039,Z531,Z531⟩,⟨Z1376,(R (R Z5865 u63 63) u127 127),Z1376,Z1376⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z6779 u80 80),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,Z3339⟩,⟨⟨(R u7 Z710 7),Z5205,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u96 Z1637 96),Z6100,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2452 u127 127),Z7021,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3564⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3803,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z984,Z5484,Z984,Z984⟩,⟨Z1909,Z6362,Z1909,Z1909⟩,⟨(R u85 Z2758 85),(R Z7405 u80 80),(R u85 Z2758 85),(R u85 Z2758 85)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4726 u63 63) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u96 Z1222 96),Z5780,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u121 Z2126 121),Z6570,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7804,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z596 76),(R Z5078 u84 84),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1396,Z5978,Z1396,Z1396⟩,⟨(R u100 (R u76 Z2286 76) 100),Z6887,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,Z3385⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z5290,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R u65 Z1700 65),Z6154,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),Z7085,(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3671,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z879,Z5337,Z879,Z879⟩,⟨(R u100 Z1753 100),(R Z6216 u104 104),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7217,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z270,Z3861,Z270,Z270⟩,⟨Z1088,Z5552,Z1088,Z1088⟩,⟨Z1968,Z6416,Z1968,Z1968⟩,⟨Z2848,Z7498,Z2848,Z2848⟩⟩,⟨⟨Z450,Z4941,Z450,Z450⟩,⟨Z1282,(R (R Z5813 u63 63) u127 127),Z1282,Z1282⟩,⟨Z2196,(R Z6636 u104 104),Z2196,Z2196⟩,(R Z3120 u128 128)⟩,⟨⟨Z641,(R (R (R Z5147 u63 63) u84 84) u127 127),Z641,Z641⟩,⟨Z1485,Z6030,Z1485,Z1485⟩,⟨(R u126 Z2377 126),Z6922,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3715,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z916 u84 84),Z5397,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u100 Z1799 100),(R Z6276 u104 104),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u116 Z2646 116),(R Z7284 u104 104),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4170 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1128,Z5725,Z1128,Z1128⟩,⟨(R u7 Z1995 7),Z6496,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u116 Z2905 116),(R Z7592 u104 104),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z485,Z5015,Z485,Z485⟩,⟨Z1346,Z5845,Z1346,Z1346⟩,⟨Z2235,(R Z6688 u104 104),Z2235,Z2235⟩,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨Z685,(R Z5176 u84 84),Z685,Z685⟩,⟨(R Z1574 u32 32),Z6068,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2423,Z6955,Z2423,Z2423⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3757,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z966 u84 84),Z5459,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1876,(R Z6324 u80 80),Z1876,Z1876⟩,⟨(R u116 Z2703 116),(R Z7348 u104 104),(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u71 Z332 71),Z4582,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1174 71),Z5758,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2056 u36 36),Z6536,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u121 Z2953 121),Z7714,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z5046 u63 63) u127 127),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1381,(R (R Z5871 u63 63) u127 127),Z1381,Z1381⟩,⟨(R u100 Z2270 100),Z6795,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3353⟩,⟨⟨(R u7 Z719 7),Z5220,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),(R Z6112 u80 80),(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨(R u64 Z2460 64),(R Z7030 u104 104),(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3570⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3809,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z996 u52 52),Z5492,(R Z996 u52 52),(R Z996 u52 52)⟩,⟨(R Z1920 u69 69),Z6370,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u126 Z2800 126),(R Z7413 u80 80),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R Z4731 u63 63) u127 127),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R Z1231 u84 84),Z5786,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2138,Z6580,Z2138,Z2138⟩,⟨(R u57 Z3020 57),(R Z7818 u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z603,(R Z5085 u84 84),Z603,Z603⟩,⟨(R u96 Z1421 96),Z5990,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2310,Z6892,Z2310,Z2310⟩,Z3413⟩,⟨⟨(R (R Z784 u12 12) u32 32),(R (R Z5297 u63 63) u127 127),(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,⟨Z1706,Z6172,Z1706,Z1706⟩,⟨(R u57 Z2512 57),(R Z7090 u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3679,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z895,Z5371,Z895,Z895⟩,⟨Z1758,Z6224,Z1758,Z1758⟩,⟨Z2611,Z7254,Z2611,Z2611⟩⟩,⟨⟨Z288,Z3868,Z288,Z288⟩,⟨(R u85 Z1103 85),Z5575,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R Z1973 u104 104),Z6424,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2854,Z7528,Z2854,Z2854⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4951 u63 63) u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5817,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2209,Z6650,Z2209,Z2209⟩,(R u126 Z3197 126)⟩,⟨⟨(R Z649 u69 69),(R Z5154 u84 84),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u126 (R u96 Z1530 96) 126),Z6038,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R u126 Z2386 126),Z6928,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3729,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z924,Z5405,Z924,Z924⟩,⟨(R u116 (R u100 Z1847 100) 116),(R Z6294 u80 80),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨Z2652,(R Z7293 u80 80),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4251 u63 63) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1139 7),(R (R Z5737 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2018 71),Z6506,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2928 u104 104) u128 128),Z7609,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R Z515 u12 12),Z5022,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1363,Z5850,Z1363,Z1363⟩,⟨Z2239,Z6700,Z2239,Z2239⟩,Z3319⟩,⟨⟨(R Z699 u80 80),(R (R (R Z5186 u63 63) u84 84) u127 127),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u96 Z1581 96),Z6078,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2429,Z6985,Z2429,Z2429⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3778,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z971,Z5471,Z971,Z971⟩,⟨Z1893,(R Z6334 u80 80),Z1893,Z1893⟩,⟨(R u116 (R Z2714 u84 84) 116),Z7377,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩⟩,⟨⟨(R u7 Z336 7),Z4651,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1203 u32 32),(R (R Z5767 u63 63) u127 127),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u57 Z2095 57),Z6548,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2957 121),(R Z7726 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z5055 u63 63) u127 127),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1387,Z5958,Z1387,Z1387⟩,⟨(R u76 Z2275 76),Z6808,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3372⟩,⟨⟨(R u7 Z725 7),(R (R Z5267 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1666 1),Z6120,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u64 Z2464 64),Z7058,(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3579⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3824,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u85 Z1054 85),(R (R Z5498 u63 63) u127 127),(R u85 Z1054 85),(R u85 Z1054 85)⟩,⟨Z1924,Z6380,Z1924,Z1924⟩,⟨(R u126 Z2809 126),(R Z7443 u80 80),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4907 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1244 57),Z5794,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6592,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z3033 57),Z7827,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z615,(R Z5092 u84 84),Z615,Z615⟩,⟨(R u76 Z1430 76),Z5998,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2323,(R Z6896 u104 104),Z2323,Z2323⟩,Z3424⟩,⟨⟨(R u85 (R u65 Z843 65) 85),Z5308,(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨(R Z1734 u36 36),Z6180,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u121 Z2538 121),Z7097,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3692,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z908,Z5377,Z908,Z908⟩,⟨(R Z1788 u36 36),Z6240,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2633,Z7268,Z2633,Z2633⟩⟩,⟨⟨Z293,(R Z3903 u84 84),Z293,Z293⟩,⟨(R u85 Z1108 85),(R (R Z5583 u63 63) u127 127),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨Z1977,(R Z6432 u104 104),Z1977,Z1977⟩,⟨Z2874,(R Z7557 u104 104),Z2874,Z2874⟩⟩,⟨⟨Z476,Z4976,Z476,Z476⟩,⟨Z1322,(R (R Z5827 u63 63) u127 127),Z1322,Z1322⟩,⟨Z2222,Z6658,Z2222,Z2222⟩,(R u126 Z3205 126)⟩,⟨⟨Z653,(R Z5159 u84 84),Z653,Z653⟩,⟨(R u126 (R u96 Z1539 96) 126),Z6046,(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨(R u126 Z2393 126),(R Z6936 u80 80),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3737,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z940,(R (R Z5414 u63 63) u127 127),Z940,Z940⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z6306 u80 80),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨Z2659,(R (R Z7302 u80 80) u104 104),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z320 71),Z4298,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u85 (R u71 Z1158 71) 85),(R (R Z5746 u63 63) u127 127),(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,⟨(R u71 Z2023 71),(R Z6514 u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2945 57),Z7620,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z523 76),Z5034,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1370,(R (R Z5859 u63 63) u127 127),Z1370,Z1370⟩,⟨Z2243,Z6728,Z2243,Z2243⟩,Z3323⟩,⟨⟨Z703,Z5193,Z703,Z703⟩,⟨Z1590,Z6086,Z1590,Z1590⟩,⟨(R Z2448 u127 127),Z6995,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3548⟩⟩,⟨⟨⟨Z88,Z3784,Z88,Z88⟩,⟨Z976,Z5476,Z976,Z976⟩,⟨Z1900,Z6350,Z1900,Z1900⟩,⟨(R (R (R Z2744 u21 21) u54 54) u61 61),(R Z7398 u80 80),(R (R (R Z2744 u21 21) u54 54) u61 61),(R (R (R Z2744 u21 21) u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4707 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1208 u32 32),Z5772,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 Z2119 121),Z6558,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2961 121),Z7756,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z592 76),(R Z5070 u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1391,(R Z5970 u80 80),Z1391,Z1391⟩,⟨Z2280,Z6878,Z2280,Z2280⟩,Z3378⟩,⟨⟨(R u71 Z748 71),Z5275,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1692 65),Z6136,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u64 Z2474 64),(R Z7072 u80 80),(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3594⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3835,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R u85 Z1064 85),(R (R Z5505 u63 63) u127 127),(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨Z1937,Z6390,Z1937,Z1937⟩,⟨(R u126 Z2816 126),(R (R Z7469 u80 80) u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4915 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1268 121),Z5799,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2180,(R Z6610 u104 104),Z2180,Z2180⟩,⟨(R u121 Z3048 121),Z7839,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z625,(R Z5099 u84 84),Z625,Z625⟩,⟨(R u96 (R u76 Z1439 76) 96),Z6008,(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨Z2334,(R Z6902 u80 80),Z2334,Z2334⟩,Z3430⟩,⟨⟨(R u65 Z851 65),Z5316,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1740 100),Z6194,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u121 Z2547 121),(R Z7183 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3663,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z873,Z5324,Z873,Z873⟩,⟨(R u100 Z1750 100),Z6208,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7199 u80 80),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z267,Z3854,Z267,Z267⟩,⟨(R u85 (R Z1074 u69 69) 85),(R (R Z5541 u63 63) u127 127),(R u85 (R Z1074 u69 69) 85),(R u85 (R Z1074 u69 69) 85)⟩,⟨Z1957,Z6408,Z1957,Z1957⟩,⟨Z2828,Z7490,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z431 65),Z4931,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1277 121),Z5809,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2188,Z6628,Z2188,Z2188⟩,(R u64 Z3077 64)⟩,⟨⟨Z632,(R (R (R Z5114 u63 63) u84 84) u127 127),Z632,Z632⟩,⟨(R u85 Z1475 85),Z6020,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2345,Z6914,Z2345,Z2345⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3710,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z913 u84 84),(R (R Z5389 u63 63) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u100 Z1794 100),Z6262,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u116 Z2643 116),Z7279,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R Z298 u69 69),(R Z4154 u84 84),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1115,(R (R Z5716 u63 63) u127 127),Z1115,Z1115⟩,⟨(R u7 Z1990 7),Z6446,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u64 Z2886 64),Z7589,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z5011 u63 63) u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1339,Z5841,Z1339,Z1339⟩,⟨Z2232,(R Z6678 u104 104),Z2232,Z2232⟩,(R (R u126 Z3210 126) u128 128)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z5171 u63 63) u84 84) u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 Z1546 126),Z6062,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2408,(R Z6945 u80 80),Z2408,Z2408⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3753,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z958,Z5428,Z958,Z958⟩,⟨(R (R u100 Z1866 100) u104 104),(R Z6316 u80 80),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u116 Z2697 116),Z7322,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4419 u63 63) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u85 (R u71 Z1169 71) 85),(R (R Z5752 u63 63) u127 127),(R u85 (R u71 Z1169 71) 85),(R u85 (R u71 Z1169 71) 85)⟩,⟨(R Z2053 u36 36),Z6524,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u121 Z2950 121),Z7631,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z535,Z5040,Z535,Z535⟩,⟨Z1377,(R (R Z5867 u63 63) u127 127),Z1377,Z1377⟩,⟨(R (R Z2267 u12 12) u36 36),(R Z6780 u80 80),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,Z3341⟩,⟨⟨(R u7 Z713 7),Z5206,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R u96 Z1654 96) u128 128),Z6104,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R Z2453 u127 127),Z7023,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3566⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3805,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z987,Z5485,Z987,Z987⟩,⟨Z1911,Z6364,Z1911,Z1911⟩,⟨(R u85 Z2761 85),(R Z7407 u80 80),(R u85 Z2761 85),(R u85 Z2761 85)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4727 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u96 Z1223 96),Z5781,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u121 Z2128 121),Z6572,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7808 u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z5079 u84 84),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1398,Z5980,Z1398,Z1398⟩,⟨(R u76 Z2287 76),Z6888,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3386⟩,⟨⟨(R Z780 u12 12),(R (R Z5291 u63 63) u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1701 65),Z6158,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),Z7087,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3674,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z882,Z5338,Z882,Z882⟩,⟨(R u100 Z1754 100),Z6218,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7241,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z271,Z3862,Z271,Z271⟩,⟨(R (R (R Z1098 u21 21) u30 30) u54 54),(R (R Z5558 u63 63) u127 127),(R (R (R Z1098 u21 21) u30 30) u54 54),(R (R (R Z1098 u21 21) u30 30) u54 54)⟩,⟨Z1969,Z6418,Z1969,Z1969⟩,⟨(R Z2850 u63 63),Z7512,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z459,Z4945,Z459,Z459⟩,⟨Z1288,Z5814,Z1288,Z1288⟩,⟨Z2198,Z6638,Z2198,Z2198⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨Z644,(R Z5148 u84 84),Z644,Z644⟩,⟨(R u85 Z1487 85),Z6032,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u126 Z2380 126),Z6925,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3725,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z917,Z5398,Z917,Z917⟩,⟨Z1805,Z6280,Z1805,Z1805⟩,⟨(R u116 Z2648 116),(R Z7286 u104 104),(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4171 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1129,(R (R Z5731 u63 63) u127 127),Z1129,Z1129⟩,⟨(R u7 Z1996 7),Z6498,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2908,Z7593,Z2908,Z2908⟩⟩,⟨⟨Z491,Z5018,Z491,Z491⟩,⟨Z1349,(R (R Z5846 u63 63) u127 127),Z1349,Z1349⟩,⟨Z2236,Z6690,Z2236,Z2236⟩,(R u64 (R (R Z3289 u32 32) u63 63) 64)⟩,⟨⟨Z686,(R (R (R Z5177 u63 63) u84 84) u127 127),Z686,Z686⟩,⟨(R (R Z1576 u32 32) u63 63),Z6070,(R (R Z1576 u32 32) u63 63),(R (R Z1576 u32 32) u63 63)⟩,⟨(R Z2425 u63 63),Z6961,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3763,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z967 u84 84),(R (R Z5463 u63 63) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1877,(R Z6328 u80 80),Z1877,Z1877⟩,⟨(R u116 (R u100 Z2704 100) 116),Z7349,(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4602,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z1175 71),Z5759,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2083,Z6538,Z2083,Z2083⟩,⟨(R u121 Z2954 121),Z7715,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z5050 u63 63) u127 127),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1384,(R (R Z5872 u63 63) u127 127),Z1384,Z1384⟩,⟨Z2271,Z6796,Z2271,Z2271⟩,Z3355⟩,⟨⟨(R u7 Z720 7),(R (R Z5221 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z6114,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨Z2461,Z7033,Z2461,Z2461⟩,Z3572⟩⟩,⟨⟨⟨Z141,Z3818,Z141,Z141⟩,⟨(R u85 Z1050 85),(R (R Z5493 u63 63) u127 127),(R u85 Z1050 85),(R u85 Z1050 85)⟩,⟨(R Z1921 u69 69),Z6374,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u126 Z2803 126),(R (R Z7418 u80 80) u104 104),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z387,(R Z4904 u84 84),Z387,Z387⟩,⟨Z1235,(R (R Z5787 u63 63) u127 127),Z1235,Z1235⟩,⟨Z2145,(R Z6582 u104 104),Z2145,Z2145⟩,⟨(R u57 Z3021 57),Z7822,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z606,(R Z5086 u84 84),Z606,Z606⟩,⟨(R u76 Z1423 76),Z5992,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6893,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3415⟩,⟨⟨Z811,Z5300,Z811,Z811⟩,⟨Z1712,(R Z6174 u80 80),Z1712,Z1712⟩,⟨(R u57 Z2518 57),Z7091,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3689,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z897,(R (R Z5372 u63 63) u127 127),Z897,Z897⟩,⟨Z1763,Z6232,Z1763,Z1763⟩,⟨Z2613,Z7265,Z2613,Z2613⟩⟩,⟨⟨Z289,Z3875,Z289,Z289⟩,⟨(R u85 Z1105 85),(R (R Z5576 u63 63) u127 127),(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨(R Z1974 u104 104),Z6426,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2855,Z7540,Z2855,Z2855⟩⟩,⟨⟨(R u76 Z467 76),Z4963,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1312 u58 58),Z5820,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2216,Z6652,Z2216,Z2216⟩,(R u126 Z3198 126)⟩,⟨⟨(R Z650 u69 69),(R Z5155 u84 84),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u126 Z1533 126),Z6040,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u126 Z2388 126),Z6931,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3473⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3732,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z926,Z5406,Z926,Z926⟩,⟨(R u100 Z1848 100),(R Z6296 u80 80),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2655,(R Z7294 u80 80),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z316 7),Z4274,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1146 7),Z5741,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2019 71),Z6508,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2939 57),Z7611,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z518 u12 12),Z5027,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1364,(R (R Z5851 u63 63) u127 127),Z1364,Z1364⟩,⟨Z2240,Z6708,Z2240,Z2240⟩,Z3320⟩,⟨⟨(R Z700 u80 80),(R (R (R Z5189 u63 63) u84 84) u127 127),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u96 Z1582 96),Z6080,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2432,(R Z6987 u104 104),Z2432,Z2432⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3780,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z972,(R (R Z5472 u63 63) u127 127),Z972,Z972⟩,⟨Z1894,(R Z6338 u80 80),Z1894,Z1894⟩,⟨Z2719,Z7382,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z337 7),Z4659,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1205,Z5768,Z1205,Z1205⟩,⟨(R u121 Z2112 121),(R Z6550 u104 104),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2958 121),Z7727,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z5056 u63 63) u127 127),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1388,Z5962,Z1388,Z1388⟩,⟨(R u100 (R u76 Z2277 76) 100),Z6829,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,Z3373⟩,⟨⟨(R u71 Z742 71),Z5271,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1672 1),Z6126,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u64 Z2471 64),Z7064,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3589⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3825,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R u85 Z1056 85),Z5499,(R u85 Z1056 85),(R u85 Z1056 85)⟩,⟨Z1925,(R Z6382 u104 104),Z1925,Z1925⟩,⟨(R u126 Z2812 126),(R Z7462 u80 80),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4910 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1248 57),(R (R Z5795 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6600,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3034 57),Z7829,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z618,(R Z5093 u84 84),Z618,Z618⟩,⟨(R u96 (R u76 Z1432 76) 96),Z6002,(R u96 (R u76 Z1432 76) 96),(R u96 (R u76 Z1432 76) 96)⟩,⟨Z2325,Z6897,Z2325,Z2325⟩,Z3425⟩,⟨⟨(R u65 Z845 65),(R (R Z5309 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1735 u36 36),Z6184,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u121 Z2541 121),Z7149,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3694,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z909,Z5380,Z909,Z909⟩,⟨(R Z1790 u36 36),Z6244,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R Z2634 u52 52),Z7272,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R Z294 u69 69),Z4062,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u85 Z1109 85),(R (R Z5585 u63 63) u127 127),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R u7 Z1981 7),Z6434,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2875 u127 127),(R Z7558 u104 104),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4978 u63 63) u127 127),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1328,(R (R Z5831 u63 63) u127 127),Z1328,Z1328⟩,⟨Z2224,Z6664,Z2224,Z2224⟩,(R u126 Z3206 126)⟩,⟨⟨Z654,(R Z5163 u84 84),Z654,Z654⟩,⟨(R u126 (R u96 Z1541 96) 126),Z6048,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R u126 Z2394 126),(R Z6938 u80 80),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3738,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z941,Z5415,Z941,Z941⟩,⟨(R u116 (R u100 Z1858 100) 116),(R Z6308 u80 80),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨Z2665,(R Z7303 u80 80),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4311 u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1161 71),Z5748,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2024 u104 104),(R Z6516 u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 Z2946 57),Z7622,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z5035 u63 63) u127 127),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1372,Z5860,Z1372,Z1372⟩,⟨Z2245,Z6734,Z2245,Z2245⟩,Z3324⟩,⟨⟨(R Z704 u80 80),Z5197,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1591,Z6090,Z1591,Z1591⟩,⟨Z2449,Z6998,Z2449,Z2449⟩,Z3550⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3786,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z978,Z5479,Z978,Z978⟩,⟨Z1902,Z6352,Z1902,Z1902⟩,⟨(R u85 Z2752 85),(R Z7400 u80 80),(R u85 Z2752 85),(R u85 Z2752 85)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4717 u63 63) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u96 Z1210 96),(R (R Z5773 u63 63) u127 127),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u121 Z2121 121),Z6560,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2962 121),Z7763,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z5071 u84 84),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1392,(R Z5972 u80 80),Z1392,Z1392⟩,⟨(R u76 Z2281 76),Z6884,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3380⟩,⟨⟨(R u71 Z749 71),(R (R Z5276 u63 63) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1694 65),Z6138,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2481,(R Z7078 u80 80),Z2481,Z2481⟩,Z3595⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3837,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u85 Z1067 85),(R (R Z5507 u63 63) u127 127),(R u85 Z1067 85),(R u85 Z1067 85)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6392,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 Z2818 126),(R (R Z7474 u80 80) u104 104),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4918 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1270 121),Z5800,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2183,Z6614,Z2183,Z2183⟩,⟨(R u121 Z3058 121),(R Z7843 u104 104),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z626,(R Z5100 u84 84),Z626,Z626⟩,⟨Z1447,(R Z6010 u104 104),Z1447,Z1447⟩,⟨Z2336,Z6909,Z2336,Z2336⟩,Z3441⟩,⟨⟨(R u65 Z853 65),Z5317,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1741 100),Z6196,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u121 Z2548 121),Z7187,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3665,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z875,Z5325,Z875,Z875⟩,⟨(R u100 Z1751 100),Z6212,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7201 u80 80),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z268,Z3858,Z268,Z268⟩,⟨(R u85 (R Z1075 u69 69) 85),Z5548,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1959,Z6410,Z1959,Z1959⟩,⟨Z2831,Z7491,Z2831,Z2831⟩⟩,⟨⟨Z436,Z4935,Z436,Z436⟩,⟨(R u121 Z1279 121),(R (R Z5810 u63 63) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2189,Z6632,Z2189,Z2189⟩,(R (R Z3095 u52 52) u58 58)⟩,⟨⟨Z635,(R Z5141 u84 84),Z635,Z635⟩,⟨(R u85 Z1481 85),Z6026,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2346,Z6918,Z2346,Z2346⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3712,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z914 u84 84),Z5395,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u100 Z1796 100),Z6268,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u116 Z2644 116),Z7280,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4162 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1116,Z5717,Z1116,Z1116⟩,⟨(R u7 Z1992 7),Z6448,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u64 Z2887 64),Z7590,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u76 Z482 76),Z5012,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1340,(R (R Z5842 u63 63) u127 127),Z1340,Z1340⟩,⟨Z2233,(R Z6680 u104 104),Z2233,Z2233⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5172 u84 84),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1553,Z6064,Z1553,Z1553⟩,⟨Z2412,Z6946,Z2412,Z2412⟩,Z3509⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3754,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z961,Z5429,Z961,Z961⟩,⟨Z1871,(R Z6318 u80 80),Z1871,Z1871⟩,⟨(R u116 (R u100 Z2698 100) 116),Z7329,(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩⟩,⟨⟨(R u71 Z330 71),Z4553,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u85 (R u71 Z1171 71) 85),Z5754,(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,⟨Z2054,Z6530,Z2054,Z2054⟩,⟨(R u121 Z2951 121),Z7709,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z545,(R (R Z5041 u63 63) u127 127),Z545,Z545⟩,⟨Z1378,(R (R Z5868 u63 63) u127 127),Z1378,Z1378⟩,⟨(R (R Z2268 u12 12) u36 36),(R Z6782 u80 80),(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,Z3351⟩,⟨⟨(R u7 Z714 7),(R (R Z5207 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R u96 (R Z1655 u80 80) 96) u128 128),Z6108,(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R u96 (R Z1655 u80 80) 96) u128 128)⟩,⟨Z2454,(R Z7027 u104 104),Z2454,Z2454⟩,Z3568⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3806,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z992 u52 52),(R (R Z5487 u63 63) u127 127),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z1914,Z6366,Z1914,Z1914⟩,⟨(R u85 Z2764 85),(R Z7408 u80 80),(R u85 Z2764 85),(R u85 Z2764 85)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4729 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1224,(R (R Z5782 u63 63) u127 127),Z1224,Z1224⟩,⟨Z2131,Z6574,Z2131,Z2131⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7811 u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z5081 u84 84),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1403,Z5986,Z1403,Z1403⟩,⟨(R u100 (R u76 Z2288 76) 100),Z6890,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,Z3388⟩,⟨⟨(R Z782 u32 32),Z5292,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u65 Z1703 65),Z6160,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),Z7088,(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3675,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z885,(R (R Z5339 u63 63) u127 127),Z885,Z885⟩,⟨Z1755,Z6220,Z1755,Z1755⟩,⟨(R u116 Z2599 116),(R Z7243 u104 104),(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨Z272,Z3864,Z272,Z272⟩,⟨(R (R (R Z1101 u21 21) u30 30) u54 54),Z5564,(R (R (R Z1101 u21 21) u30 30) u54 54),(R (R (R Z1101 u21 21) u30 30) u54 54)⟩,⟨(R Z1971 u104 104),Z6420,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2851 u63 63),Z7516,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z460,Z4946,Z460,Z460⟩,⟨Z1302,(R (R Z5815 u63 63) u127 127),Z1302,Z1302⟩,⟨Z2204,Z6642,Z2204,Z2204⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R Z646 u69 69),(R Z5150 u84 84),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u85 Z1490 85),Z6034,(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨(R u126 Z2382 126),Z6926,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3470⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3726,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z919,Z5401,Z919,Z919⟩,⟨Z1817,Z6284,Z1817,Z1817⟩,⟨(R u116 Z2649 116),Z7287,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4178 u84 84),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1135 7),Z5735,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1997 7),Z6500,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u116 Z2911 116),Z7594,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z493,Z5019,Z493,Z493⟩,⟨Z1358,Z5847,Z1358,Z1358⟩,⟨Z2237,Z6692,Z2237,Z2237⟩,Z3317⟩,⟨⟨Z687,(R Z5181 u84 84),Z687,Z687⟩,⟨(R (R Z1578 u32 32) u63 63),Z6074,(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨(R Z2426 u63 63),Z6965,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3775,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z968 u84 84),Z5466,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1879,(R (R Z6330 u80 80) u104 104),Z1879,Z1879⟩,⟨(R u116 (R u100 Z2706 100) 116),Z7370,(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩⟩,⟨⟨Z334,(R (R Z4618 u63 63) u127 127),Z334,Z334⟩,⟨Z1182,(R (R Z5760 u63 63) u127 127),Z1182,Z1182⟩,⟨(R u57 Z2086 57),Z6542,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2955 121),Z7717,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z580 76),Z5052,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1385,Z5954,Z1385,Z1385⟩,⟨(R u76 Z2272 76),Z6800,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3357⟩,⟨⟨(R u7 Z722 7),Z5233,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1659,Z6116,Z1659,Z1659⟩,⟨(R u64 Z2462 64),Z7054,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3574⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3821,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u85 Z1051 85),Z5494,(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨(R Z1922 u69 69),Z6376,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u126 Z2806 126),(R Z7422 u80 80),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4905 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1239 57),(R (R Z5788 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2151,(R Z6584 u104 104),Z2151,Z2151⟩,⟨(R u57 Z3022 57),(R Z7824 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z609,(R (R (R Z5087 u63 63) u84 84) u127 127),Z609,Z609⟩,⟨(R u96 (R u76 Z1426 76) 96),Z5994,(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6894,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3417⟩,⟨⟨(R u1 Z814 1),Z5301,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1729,(R Z6176 u80 80),Z1729,Z1729⟩,⟨(R u57 Z2522 57),Z7094,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3690,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z899,Z5373,Z899,Z899⟩,⟨Z1765,(R Z6234 u80 80),Z1765,Z1765⟩,⟨Z2629,Z7266,Z2629,Z2629⟩⟩,⟨⟨Z290,Z3881,Z290,Z290⟩,⟨(R u85 Z1106 85),(R (R Z5580 u63 63) u127 127),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z1975,Z6428,Z1975,Z1975⟩,⟨(R Z2872 u127 127),(R Z7541 u104 104),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u76 Z469 76),Z4964,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5822 u63 63) u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2220,(R Z6654 u104 104),Z2220,Z2220⟩,(R u126 Z3199 126)⟩,⟨⟨(R Z651 u69 69),(R (R (R Z5156 u63 63) u84 84) u127 127),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u126 Z1535 126),(R Z6042 u80 80),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2390 126),(R Z6932 u80 80),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3475⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3733,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z935,(R (R Z5407 u63 63) u127 127),Z935,Z935⟩,⟨(R u116 (R u100 Z1852 100) 116),(R Z6298 u80 80),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨Z2656,(R Z7296 u80 80),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z317 7),Z4278,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1148 7),(R (R Z5742 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2021 71),Z6510,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2940 57),Z7615,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z519,(R (R Z5028 u63 63) u127 127),Z519,Z519⟩,⟨Z1365,(R (R Z5852 u63 63) u127 127),Z1365,Z1365⟩,⟨Z2241,Z6713,Z2241,Z2241⟩,Z3321⟩,⟨⟨(R Z701 u80 80),(R (R (R Z5191 u63 63) u84 84) u127 127),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u96 Z1584 96),(R Z6082 u104 104),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2434,Z6989,Z2434,Z2434⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3782,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z973,Z5474,Z973,Z973⟩,⟨Z1897,(R Z6340 u80 80),Z1897,Z1897⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7388 u104 104),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4670 u63 63) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1206 u32 32),Z5769,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u121 Z2115 121),(R Z6552 u104 104),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2959 121),Z7729,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u76 Z587 76),(R Z5063 u84 84),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1389,Z5964,Z1389,Z1389⟩,⟨(R u76 Z2278 76),Z6833,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3375⟩,⟨⟨(R u71 Z745 71),Z5272,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1675 1),Z6128,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2472,(R Z7068 u80 80),Z2472,Z2472⟩,Z3591⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3830,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R u85 Z1058 85),Z5501,(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨Z1928,(R Z6384 u104 104),Z1928,Z1928⟩,⟨(R u126 Z2813 126),(R (R Z7463 u80 80) u104 104),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4913 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1250 57),Z5796,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6602,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z3046 121),(R Z7836 u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z620,(R Z5095 u84 84),Z620,Z620⟩,⟨(R u96 Z1433 96),Z6004,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2330,Z6898,Z2330,Z2330⟩,Z3427⟩,⟨⟨(R u65 Z847 65),(R (R Z5311 u63 63) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1738 u36 36),Z6190,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u121 Z2542 121),(R Z7158 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3696,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z910,(R (R Z5381 u63 63) u127 127),Z910,Z910⟩,⟨Z1791,Z6252,Z1791,Z1791⟩,⟨(R Z2635 u52 52),(R Z7273 u104 104),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R Z295 u69 69),(R Z4131 u84 84),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u85 Z1110 85),(R (R Z5586 u63 63) u127 127),(R u85 Z1110 85),(R u85 Z1110 85)⟩,⟨(R u7 Z1984 7),Z6436,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2876 u127 127),Z7561,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u76 Z478 76),Z5004,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1331,(R (R Z5834 u63 63) u127 127),Z1331,Z1331⟩,⟨Z2226,Z6670,Z2226,Z2226⟩,(R u126 Z3207 126)⟩,⟨⟨Z657,(R (R (R Z5164 u63 63) u84 84) u127 127),Z657,Z657⟩,⟨(R u126 (R u96 Z1542 96) 126),Z6050,(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨Z2396,(R Z6940 u80 80),Z2396,Z2396⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3739,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z942,(R (R Z5416 u63 63) u127 127),Z942,Z942⟩,⟨(R u100 Z1859 100),(R Z6310 u80 80),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u116 Z2693 116),(R Z7306 u80 80),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u71 Z322 71),Z4334,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1163 71),(R (R Z5749 u63 63) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2038,Z6518,Z2038,Z2038⟩,⟨(R u57 Z2947 57),(R Z7624 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z526 76),Z5036,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1373,(R (R Z5861 u63 63) u127 127),Z1373,Z1373⟩,⟨Z2248,Z6735,Z2248,Z2248⟩,Z3326⟩,⟨⟨Z705,Z5201,Z705,Z705⟩,⟨(R Z1605 u127 127),Z6092,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2450 u127 127),Z7000,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3551⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3792,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z981,(R (R Z5480 u63 63) u127 127),Z981,Z981⟩,⟨Z1903,Z6358,Z1903,Z1903⟩,⟨(R u85 Z2755 85),(R Z7401 u80 80),(R u85 Z2755 85),(R u85 Z2755 85)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4718 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1212,Z5777,Z1212,Z1212⟩,⟨(R u121 Z2123 121),Z6566,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2963 121),(R Z7798 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R (R (R Z5072 u63 63) u84 84) u127 127),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1393,Z5974,Z1393,Z1393⟩,⟨(R u100 (R u76 Z2283 76) 100),Z6885,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,Z3382⟩,⟨⟨(R u71 Z751 71),Z5283,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1695 65),Z6142,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2501 u104 104) u128 128),Z7082,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3596⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3839,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u85 (R Z1070 u69 69) 85),(R (R Z5508 u63 63) u127 127),(R u85 (R Z1070 u69 69) 85),(R u85 (R Z1070 u69 69) 85)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6398,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2821,(R Z7478 u80 80),Z2821,Z2821⟩⟩,⟨⟨(R u65 Z427 65),(R Z4919 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1271 121),(R (R Z5801 u63 63) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2185,Z6618,Z2185,Z2185⟩,⟨(R u121 Z3059 121),(R Z7845 u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z628,(R (R (R Z5101 u63 63) u84 84) u127 127),Z628,Z628⟩,⟨(R (R (R Z1469 u21 21) u30 30) u61 61),(R Z6012 u104 104),(R (R (R Z1469 u21 21) u30 30) u61 61),(R (R (R Z1469 u21 21) u30 30) u61 61)⟩,⟨Z2339,Z6910,Z2339,Z2339⟩,Z3443⟩,⟨⟨(R u85 (R u65 Z854 65) 85),Z5318,(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨Z1743,Z6200,Z1743,Z1743⟩,⟨(R u121 Z2550 121),(R Z7195 u80 80),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3649⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38963 ok38963)
