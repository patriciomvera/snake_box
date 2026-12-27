import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1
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
private def s38083 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375461) (lf 891817190561988670) (lf 57349)) (node (lf 12148056197) (lf 954857684640202796) (lf 12148056197) (lf 12148056197)) (node (lf 125907840311429) (lf 8486484176279750525014) (lf 125907840311429) (lf 125907840311429)) (node (lf 1108016365720846534) (lf 666609717644263436) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 81000833945388945089052676) (lf 1144016568389681163) (lf 8191210143922015158310) (lf 81000833945388945089052676)) (node (lf 103915460059277) (lf 8412679166894570913844) (lf 103915460059277) (lf 103915460059277)) (node (lf 129207314784459) (lf 1130507970141470742) (lf 129207314784459) (lf 129207314784459)) (node (lf 2056419) (lf 7453376395475658784780) (lf 2056419) (lf 2056419))) (node (node (lf 7822230220957885309060) (lf 819738701508034584) (lf 8191237178713918963774) (lf 7822230220957885309060)) (node (lf 1499191) (lf 9371981917422762115126) (lf 1499191) (lf 1499191)) (node (lf 14430134467) (lf 138000521297968) (lf 14430134467) (lf 14430134467)) (node (lf 3227913) (lf 738678309885607958) (lf 3227913) (lf 3227913))) (node (node (lf 1279038238836817932) (lf 7379535384781250838556) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12684992669) (lf 1035945568885194816) (lf 12684992669) (lf 12684992669)) (node (lf 14832853149) (lf 855771899257929736) (lf 14832853149) (lf 14832853149)) (node (lf 3522869) (lf 7305658335394219212826) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597603) (lf 3457387) (lf 999910178688843850) (lf 1597603)) (node (lf 126456052375714) (lf 9371909854331165917228) (lf 126456052375714) (lf 126456052375714)) (node (lf 56630687883331) (lf 1035953265466703968) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407546245323) (lf 7453178237092054122508) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 9961593105863934033926) (lf 1026932871938015243) (lf 792726999885283370) (lf 9961593105863934033926)) (node (lf 7449485359) (lf 7527109351664846848054) (lf 7449485359) (lf 7449485359)) (node (lf 114912724082885) (lf 1130512368456482842) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023639) (lf 792721505279934484) (lf 2023639) (lf 2023639))) (node (node (lf 13745439023113) (lf 7527172385566955733016) (lf 7674737355146901635140) (lf 13745439023113)) (node (lf 7010591510958326464662) (lf 8633977048683239768122) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14295802005) (lf 1130534361507938372) (lf 14295802005) (lf 14295802005)) (node (lf 3178773) (lf 6789149499130388987926) (lf 3178773) (lf 3178773))) (node (node (lf 121506572181645) (lf 7822320292945868685340) (lf 121506572181645) (lf 121506572181645)) (node (lf 17114325175) (lf 1144040757645852736) (lf 17114325175) (lf 17114325175)) (node (lf 14967070935) (lf 6494019600652427411464) (lf 14967070935) (lf 14967070935)) (node (lf 3408193) (lf 7453376403172240179226) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221568645) (lf 3187075) (lf 7010555471708161441828) (lf 13221568645)) (node (lf 1400875) (lf 819754094670823476) (lf 1400875) (lf 1400875)) (node (lf 57729259987013) (lf 1130504670667014152) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676909) (lf 7010501415318493364236) (lf 15906676909) (lf 15906676909))) (node (node (lf 12013723795) (lf 6715317487938654404632) (lf 7453340386469849055280) (lf 12013723795)) (node (lf 3691421747) (lf 1035927976698970166) (lf 3691421747) (lf 3691421747)) (node (lf 8707854107422429315212) (lf 138003608764510) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056381) (lf 6789149498030877360148) (lf 2056381) (lf 2056381))) (node (node (lf 10805780629) (lf 8486484142194890063896) (lf 936859780147445834) (lf 10805780629)) (node (lf 12416622745) (lf 1035930175722487866) (lf 12416622745) (lf 12416622745)) (node (lf 122609976533143) (lf 5460866824533992112136) (lf 122609976533143) (lf 122609976533143)) (node (lf 3375389) (lf 8191210135125922136086) (lf 3375389) (lf 3375389))) (node (node (lf 1827007) (lf 9371909845535072895004) (lf 1827007) (lf 1827007)) (node (lf 15235326147) (lf 1026930672914923592) (lf 15235326147) (lf 15235326147)) (node (lf 15772475619) (lf 855758702970912776) (lf 15772475619) (lf 15772475619)) (node (lf 3342667) (lf 90170691747876) (lf 3342667) (lf 3342667)))) (node (node (node (lf 79791760533807327459983364) (lf 918828887084204043) (lf 999889284209819684) (lf 79791760533807327459983364)) (node (lf 128655344107691) (lf 1035926877187342388) (lf 128655344107691) (lf 128655344107691)) (node (lf 13490512009) (lf 1130507969470382092) (lf 13490512009) (lf 13490512009)) (node (lf 15973843152) (lf 7010555458514021908492) (lf 15973843152) (lf 15973843152))) (node (node (lf 99516339626131) (lf 774702705234247704) (lf 882806689014251576) (lf 99516339626131)) (node (lf 1387139475112869924) (lf 9371900852629469298742) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 12396576851988690042896) (lf 1130534359494672422) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1040449) (lf 855765300040679444) (lf 1040449) (lf 1040449))) (node (node (lf 10537361555) (lf 810733701276532764) (lf 10537361555) (lf 10537361555)) (node (lf 103916399583387) (lf 954875276826345536) (lf 103916399583387) (lf 103916399583387)) (node (lf 1558297154224209946) (lf 7231799291609604079624) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3244331) (lf 999881587628425238) (lf 3244331) (lf 3244331))) (node (node (lf 12013887651) (lf 810742497369554988) (lf 12013887651) (lf 12013887651)) (node (lf 97926681115941660810297348) (lf 9371972922318135263308) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 129757741858980) (lf 936823496263729160) (lf 129757741858980) (lf 129757741858980)) (node (lf 3359063) (lf 999892586502799402) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 548869) (lf 3539301) (lf 104464342908990) (lf 548869)) (node (lf 125905692565637) (lf 1026915279751872556) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412634141899923931268) (lf 1035945568885276758) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731273498697) (lf 6272568601973985820684) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 112710479093893) (lf 117653516058635) (lf 7453376409769309945894) (lf 112710479093893)) (node (lf 103915728511117) (lf 9371927873127721943092) (lf 103915728511117) (lf 103915728511117)) (node (lf 128657491853515) (lf 1130517865746268182) (lf 128657491853515) (lf 128657491853515)) (node (lf 1859763) (lf 7674755338759085572108) (lf 1859763) (lf 1859763))) (node (node (lf 10256632912558071889926) (lf 837753100017549336) (lf 7674737351848366751806) (lf 10256632912558071889926)) (node (lf 34638307680279) (lf 954865381221597242) (lf 34638307680279) (lf 34638307680279)) (node (lf 8043744303020015894674) (lf 1130514569493037112) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3178765) (lf 828750302433181718) (lf 3178765) (lf 3178765))) (node (node (lf 103914654638235) (lf 8633913981795782049820) (lf 103914654638235) (lf 103914654638235)) (node (lf 69823350956091) (lf 1026940568519524416) (lf 69823350956091) (lf 69823350956091)) (node (lf 995415378645057692) (lf 936836692550746120) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 3522871) (lf 7453250302382673575962) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1409359877) (lf 3285391) (lf 114359947558992) (lf 1409359877)) (node (lf 12416589991) (lf 9371927868729675431980) (lf 12416589991) (lf 12416589991)) (node (lf 98531217821735768226848774) (lf 1144040757645852768) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9224444023324234498250) (lf 738678309214519308) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 3288473609) (lf 1053958868151468043) (lf 7453340383171314171946) (lf 3288473609)) (node (lf 4228243495) (lf 837769592691966006) (lf 4228243495) (lf 4228243495)) (node (lf 130305886871749) (lf 137999044902938) (lf 130305886871749) (lf 130305886871749)) (node (lf 17114783927) (lf 891800697082265620) (lf 17114783927) (lf 17114783927))) (node (node (lf 1261038683667218452) (lf 7896125281440327368728) (lf 8191291225207982391364) (lf 1261038683667218452)) (node (lf 9076653869361651826838) (lf 8633995063081749282874) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12618104422856248672326) (lf 138001997692998) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3211543) (lf 8191102048734865047574) (lf 3211543) (lf 3211543))) (node (node (lf 8117414157133615939724) (lf 9371846795140289593372) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4362592305) (lf 7896161336625625464904) (lf 4362592305) (lf 4362592305)) (node (lf 6510338129) (lf 7010591485112017682440) (lf 6510338129) (lf 6510338129)) (node (lf 3227973) (lf 7674755346455666966554) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074183301) (lf 83567178874887) (lf 7674674287159932289060) (lf 11074183301)) (node (lf 58827831877675) (lf 7379535397975390371892) (lf 58827831877675) (lf 58827831877675)) (node (lf 57729259986953) (lf 1130514566271811592) (lf 57729259986953) (lf 57729259986953)) (node (lf 61030076833839) (lf 6789149493632830849036) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1220629) (lf 7822122132363240767512) (lf 7453376415266868084784) (lf 1220629)) (node (lf 12550840499) (lf 8043681236124437119030) (lf 12550840499) (lf 12550840499)) (node (lf 6376005711) (lf 1130500274499485732) (lf 6376005711) (lf 6376005711)) (node (lf 137454792966332) (lf 7453250299084138692628) (lf 137454792966332) (lf 137454792966332))) (node (node (lf 101715631349897) (lf 1053925882802733080) (lf 101715631349897) (lf 101715631349897)) (node (lf 1531963) (lf 8634112156672061128762) (lf 1531963) (lf 1531963)) (node (lf 1761481) (lf 6493884492663606050824) (lf 1761481) (lf 1761481)) (node (lf 3522851) (lf 7453367393773962166294) (lf 3522851) (lf 3522851))) (node (node (lf 1335331) (lf 1035913683048071196) (lf 1335331) (lf 1335331)) (node (lf 14161633475) (lf 8634112164368642523208) (lf 14161633475) (lf 14161633475)) (node (lf 15772442787) (lf 7674728314962298044424) (lf 15772442787) (lf 15772442787)) (node (lf 3490125) (lf 855775199403425830) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13490004101) (lf 954862082686615563) (lf 7453277330577507614758) (lf 13490004101)) (node (lf 26941055131685) (lf 900818887963639860) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027399305) (lf 1130525561656688652) (lf 14027399305) (lf 14027399305)) (node (lf 15839396016) (lf 7010591487311040937996) (lf 15839396016) (lf 15839396016))) (node (node (lf 99516071190661) (lf 810731500105793560) (lf 891813888269008952) (lf 99516071190661)) (node (lf 1387139475112755220) (lf 9371909859828724056118) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14027432137) (lf 1130511270018580522) (lf 14027432137) (lf 14027432137)) (node (lf 3195139) (lf 8191237155624174780436) (lf 3195139) (lf 3195139))) (node (node (lf 120407060603027) (lf 9371756723147742019612) (lf 120407060603027) (lf 120407060603027)) (node (lf 102816351084699) (lf 1026932871938015296) (lf 102816351084699) (lf 102816351084699)) (node (lf 121510733439179) (lf 675614717875765256) (lf 121510733439179) (lf 121510733439179)) (node (lf 3440941) (lf 792721505682587674) (lf 3440941) (lf 3440941))) (node (node (lf 55528894341157) (lf 8043600165833586163756) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907571876035) (lf 963886874932985940) (lf 125907571876035) (lf 125907571876035)) (node (lf 1892455) (lf 720657313635139596) (lf 1892455) (lf 1892455)) (node (lf 3359067) (lf 909823892490108976) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548883) (lf 3178857) (lf 999906880153960516) (lf 548883)) (node (lf 56628540203047) (lf 900814489917128748) (lf 56628540203047) (lf 56628540203047)) (node (lf 1630279) (lf 9371981935014948159574) (lf 1630279) (lf 1630279)) (node (lf 197919140249672) (lf 7453160222693544607756) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 112160656171140) (lf 125351036977163) (lf 8191264187117543702566) (lf 112160656171140)) (node (lf 6936768500368374268044) (lf 1144013269855109172) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535388921925) (lf 137999447965722) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523800679) (lf 7453160227091591118868) (lf 8523800679) (lf 8523800679))) (node (node (lf 10268893331) (lf 954846689523925016) (lf 7674755366246876266558) (lf 10268893331)) (node (lf 65424633159703) (lf 1026922976333267002) (lf 65424633159703) (lf 65424633159703)) (node (lf 1531270608053633044) (lf 1130514569895690302) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3293453) (lf 909815095725998102) (lf 3293453) (lf 3293453))) (node (node (lf 103914386186381) (lf 954848888547180572) (lf 103914386186381) (lf 103914386186381)) (node (lf 69823216705591) (lf 125351037239360) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825498701915) (lf 6493992579054663139336) (lf 69825498701915) (lf 69825498701915)) (node (lf 3473723) (lf 7305739400187512029210) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2483134469) (lf 3359091) (lf 7010510435711887654948) (lf 2483134469)) (node (lf 11879620745) (lf 9371972904725949218860) (lf 11879620745) (lf 11879620745)) (node (lf 127008023044291) (lf 1130480481410842632) (lf 127008023044291) (lf 127008023044291)) (node (lf 1941739) (lf 855771899526365196) (lf 1941739) (lf 1941739))) (node (node (lf 1543675923) (lf 119853210615819) (lf 7453376411968333201450) (lf 1543675923)) (node (lf 35737416605713) (lf 9371783759039157452854) (lf 35737416605713) (lf 35737416605713)) (node (lf 114912724033677) (lf 138000119103530) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023609) (lf 87970863185940) (lf 2023609) (lf 2023609))) (node (node (lf 10268893333) (lf 8412670144302153367576) (lf 8191264204709729747014) (lf 10268893333)) (node (lf 31339772813337) (lf 963872581281824826) (lf 31339772813337) (lf 31339772813337)) (node (lf 14967038163) (lf 138002266128458) (lf 14967038163) (lf 14967038163)) (node (lf 3326231) (lf 7453277321781414592534) (lf 3326231) (lf 3326231))) (node (node (lf 1319063) (lf 8043735265026314502172) (lf 1319063) (lf 1319063)) (node (lf 5033730115) (lf 8486457146985404858440) (lf 5033730115) (lf 5033730115)) (node (lf 7181475939) (lf 7674674271766769500168) (lf 7181475939) (lf 7181475939)) (node (lf 3227975) (lf 936833391868379162) (lf 3227975) (lf 3227975)))) (node (node (node (lf 73735) (lf 83569326358539) (lf 855774096133701668) (lf 73735)) (node (lf 90068884478223274941366282) (lf 9371783757939645825076) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729796874249) (lf 1130534357481406472) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943847) (lf 7231889365801174908940) (lf 16040943847) (lf 16040943847))) (node (node (lf 46732801155093) (lf 8633778871607937433624) (lf 7453340390867895566392) (lf 46732801155093)) (node (lf 12282388643) (lf 8633977046484216512566) (lf 12282388643) (lf 12282388643)) (node (lf 7449731147) (lf 1130496976098770982) (lf 7449731147) (lf 7449731147)) (node (lf 8523604031) (lf 7453313349478921994260) (lf 8523604031) (lf 8523604031))) (node (node (lf 6789122479188201341064) (lf 6641602571436743295004) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 32439015923739) (lf 954873077803057216) (lf 32439015923739) (lf 32439015923739)) (node (lf 1646745) (lf 720657313366704136) (lf 1646745) (lf 1646745)) (node (lf 3162407) (lf 8191246163922941165590) (lf 3162407) (lf 3162407))) (node (node (lf 87650737709102135901454371) (lf 8634103132980131954716) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 55531042021443) (lf 963882476886474828) (lf 55531042021443) (lf 55531042021443)) (node (lf 57731139018789) (lf 7674737322161552801800) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244369) (lf 936839992696242214) (lf 3244369) (lf 3244369)))) (node (node (node (lf 221195) (lf 100059853537291) (lf 7453313359374526644262) (lf 221195)) (node (lf 1351106279510458404) (lf 918833286473154612) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 58829979623499) (lf 1130507970007253012) (lf 58829979623499) (lf 58829979623499)) (node (lf 811091) (lf 7674674273965792755724) (lf 811091) (lf 811091))) (node (node (lf 117108525670533) (lf 8633886957998994522136) (lf 909828286778523704) (lf 117108525670533)) (node (lf 103916265447573) (lf 9371927874227233570870) (lf 103916265447573) (lf 103916265447573)) (node (lf 6107603027) (lf 1130525563669954602) (lf 6107603027) (lf 6107603027)) (node (lf 3318163) (lf 7674755343157132083220) (lf 3318163) (lf 3318163))) (node (node (lf 14698373275) (lf 7527091322972686172188) (lf 14698373275) (lf 14698373275)) (node (lf 9224227824150619963546) (lf 116554675683392) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 120410684874907) (lf 7453178234893030866952) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211569) (lf 891800697484918810) (lf 3211569) (lf 3211569))) (node (node (lf 11611185315) (lf 7379535393577343860780) (lf 11611185315) (lf 11611185315)) (node (lf 117111747322053) (lf 1026937269984690260) (lf 117111747322053) (lf 117111747322053)) (node (lf 57731273252903) (lf 6493920523659648335884) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490139) (lf 855785095008075832) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1335429) (lf 3342697) (lf 999907979665588294) (lf 1335429)) (node (lf 10847144912193109417990) (lf 7896161321232462676012) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 56630151028807) (lf 1144034160576036954) (lf 56630151028807) (lf 56630151028807)) (node (lf 1630363545429098538) (lf 6272586616372495335436) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 139275) (lf 109957605818379) (lf 999890383721447462) (lf 139275)) (node (lf 8707709976289488437388) (lf 9371981916323250487348) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1495239061920104516) (lf 1130500273828397082) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 7986798647) (lf 7453178241490100633620) (lf 7986798647) (lf 7986798647))) (node (node (lf 14429642899) (lf 1026904284635594776) (lf 936853183077679166) (lf 14429642899)) (node (lf 101717107957927) (lf 7822320309438543102010) (lf 101717107957927) (lf 101717107957927)) (node (lf 14295916741) (lf 1130534361105285182) (lf 14295916741) (lf 14295916741)) (node (lf 3244303) (lf 6272631657866327261206) (lf 3244303) (lf 3244303))) (node (node (lf 121506840682645) (lf 1026906483658850332) (lf 121506840682645) (lf 121506840682645)) (node (lf 11732696719070832541742) (lf 1035953265466703936) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 69825364451407) (lf 7305658325498614562824) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244351) (lf 855768598575562778) (lf 3244351) (lf 3244351)))) (node (node (node (lf 4630814725) (lf 3506547) (lf 7305676355290286866468) (lf 4630814725)) (node (lf 96768164659336) (lf 7379517383576880857140) (lf 96768164659336) (lf 96768164659336)) (node (lf 126458200129735) (lf 1130493675550572552) (lf 126458200129735) (lf 126458200129735)) (node (lf 1941733) (lf 936836692819181580) (lf 1941733) (lf 1941733))) (node (node (lf 10403094675) (lf 139646433230859) (lf 909820590197129258) (lf 10403094675)) (node (lf 1369129474381430800) (lf 963870381587300406) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 8707854109071898132676) (lf 138001863934020) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056411) (lf 7453223277486374420500) (lf 2056411) (lf 2056411))) (node (node (lf 10268893321) (lf 8043744270026546003992) (lf 936857581124190278) (lf 10268893321)) (node (lf 12416639157) (lf 8486484160886587736122) (lf 12416639157) (lf 12416639157)) (node (lf 16577716439) (lf 1130534362313244752) (lf 16577716439) (lf 16577716439)) (node (lf 3244315) (lf 7674674279463350894614) (lf 3244315) (lf 3244315))) (node (node (lf 1564827) (lf 8634031075386093895708) (lf 1564827) (lf 1564827)) (node (lf 6644392003) (lf 9371909869724328706120) (lf 6644392003) (lf 6644392003)) (node (lf 15504023779) (lf 7305766411889671651336) (lf 15504023779) (lf 15504023779)) (node (lf 3457353) (lf 891802896910827556) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1122313) (lf 837764092583575559) (lf 7674737337554715590692) (lf 1122313)) (node (lf 129205167038635) (lf 963869282075672628) (lf 129205167038635) (lf 129205167038635)) (node (lf 13490512069) (lf 137999447851020) (lf 13490512069) (lf 13490512069)) (node (lf 16040960209) (lf 8191120057635816423436) (lf 16040960209) (lf 16040960209))) (node (node (lf 83418980840616371454885892) (lf 774702703086764056) (lf 8781505964177399201848) (lf 83418980840616371454885892)) (node (lf 6863008549520194945170) (lf 918834385984782390) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1712209) (lf 1130512369261789222) (lf 1712209) (lf 1712209)) (node (lf 1148555360443678910) (lf 7231979442191768993812) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 50031738707987) (lf 8486276978811053899804) (lf 50031738707987) (lf 50031738707987)) (node (lf 1414162721943142426) (lf 1026930672914726976) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 52232909840411) (lf 7453151213295266594824) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309863) (lf 8191264178321450680342) (lf 3309863) (lf 3309863))) (node (node (lf 15235063971) (lf 6715425585324827770924) (lf 15235063971) (lf 15235063971)) (node (lf 55531042086981) (lf 1026932871938179148) (lf 55531042086981) (lf 55531042086981)) (node (lf 1603336999258325028) (lf 7674755336560062316552) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3424597) (lf 855777398426681386) (lf 3424597) (lf 3424597)))) (node (node (node (lf 42333143965709) (lf 1144014369366392843) (lf 8781478932684030279718) (lf 42333143965709)) (node (lf 103915728511147) (lf 8634031088580233429044) (lf 103915728511147) (lf 103915728511147)) (node (lf 99740291179273090748661770) (lf 1130494776001740822) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056439) (lf 8191210129628363997196) (lf 2056439) (lf 2056439))) (node (node (lf 7822122132367603810436) (lf 7379517368183718068248) (lf 1071957873766760504) (lf 7822122132367603810436)) (node (lf 846777897163571348) (lf 1144014369366736950) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 14698586323) (lf 1130512369932877872) (lf 14698586323) (lf 14698586323)) (node (lf 3514795) (lf 999880488116797460) (lf 3514795) (lf 3514795))) (node (node (lf 15944730714125) (lf 8412535038512355262492) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685107373) (lf 1144030862041055296) (lf 12685107373) (lf 12685107373)) (node (lf 9224362949183415074970) (lf 747685508200841224) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3391797) (lf 7010501423015074758682) (lf 3391797) (lf 3391797))) (node (node (lf 125906229436579) (lf 8633913990591875072044) (lf 125906229436579) (lf 125906229436579)) (node (lf 117111478853765) (lf 9371972926716181774420) (lf 117111478853765) (lf 117111478853765)) (node (lf 131407143526567) (lf 7305577262904345001996) (lf 131407143526567) (lf 131407143526567)) (node (lf 3318163) (lf 936849888300892216) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 90117) (lf 3424613) (lf 909831589071503422) (lf 90117)) (node (lf 15369412773) (lf 963864884029161516) (lf 15369412773) (lf 15369412773)) (node (lf 125908377182341) (lf 8634058128869695373398) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108016365720846502) (lf 8781316788803793485836) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 81000834017446539126980612) (lf 112155286831115) (lf 855775195645329446) (lf 81000834017446539126980612)) (node (lf 130303739125901) (lf 9371909858729212428340) (lf 130303739125901) (lf 130303739125901)) (node (lf 129207314768067) (lf 1130511268676403222) (lf 129207314768067) (lf 129207314768067)) (node (lf 2056403) (lf 7674737324360576057356) (lf 2056403) (lf 2056403))) (node (node (lf 1237015) (lf 9371765728147973521432) (lf 882809987549134910) (lf 1237015)) (node (lf 34638441930791) (lf 9371999931821271629878) (lf 34638441930791) (lf 34638441930791)) (node (lf 14430134419) (lf 1130534360165761072) (lf 14430134419) (lf 14430134419)) (node (lf 3260681) (lf 747685509140365334) (lf 3260681) (lf 3260681))) (node (node (lf 156132597465100) (lf 7527109337371195686940) (lf 156132597465100) (lf 156132597465100)) (node (lf 851282596235411612) (lf 1053959967663112256) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 14832804045) (lf 882793497022201864) (lf 14832804045) (lf 14832804045)) (node (lf 3359031) (lf 7453232287984164061210) (lf 3359031) (lf 3359031)))) (node (node (node (lf 106663500726404) (lf 3506539) (lf 111061412675658) (lf 106663500726404)) (node (lf 11879637157) (lf 981879283209945132) (lf 11879637157) (lf 11879637157)) (node (lf 56630687948871) (lf 1053967664244621408) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407411962059) (lf 8191048000041778364428) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1140957193) (lf 1053954470104891403) (lf 7453313361573549899818) (lf 1140957193)) (node (lf 3154468903) (lf 7822257256844736544822) (lf 3154468903) (lf 3154468903)) (node (lf 121510062301387) (lf 1130514567479771162) (lf 121510062301387) (lf 121510062301387)) (node (lf 2023607) (lf 828750302298963988) (lf 2023607) (lf 2023607))) (node (node (lf 31337759301653) (lf 7822320290746845429784) (lf 891820485338775620) (lf 31337759301653)) (node (lf 9076653869361651925158) (lf 9371846811632964010042) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 990909030104334484) (lf 1130514570432561222) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3195157) (lf 7231871356900223533078) (lf 3195157) (lf 3195157))) (node (node (lf 6936696433977169445004) (lf 8043681221830785957916) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 139650796044470) (lf 1144042956669141056) (lf 139650796044470) (lf 139650796044470)) (node (lf 17114587355) (lf 7453250292487068925960) (lf 17114587355) (lf 17114587355)) (node (lf 3547567) (lf 8191246166121964421146) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000375941) (lf 3219847) (lf 7305703376888051138596) (lf 10000375941)) (node (lf 32438747504683) (lf 8486322028001467220020) (lf 32438747504683) (lf 32438747504683)) (node (lf 40136939708425) (lf 1130507969201946632) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906480301) (lf 7305649320498383061004) (lf 15906480301) (lf 15906480301))) (node (node (lf 14161207443) (lf 702645109048705048) (lf 8191210149419573297200) (lf 14161207443)) (node (lf 3959857203) (lf 1053942375476887606) (lf 3959857203) (lf 3959857203)) (node (lf 8707854109071898083468) (lf 16845635688) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941725) (lf 7453232284685629177876) (lf 1941725) (lf 1941725))) (node (node (lf 101715094446217) (lf 9371927857734559154200) (lf 1071967769371410506) (lf 101715094446217)) (node (lf 1515701) (lf 1053944574500405306) (lf 1515701) (lf 1515701)) (node (lf 9076798001593970114710) (lf 720652915320127496) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3440925) (lf 855766399552307222) (lf 3440925) (lf 3440925))) (node (node (lf 999903581619568790) (lf 981870487116922908) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 13624729795) (lf 1035937872303882312) (lf 13624729795) (lf 13624729795)) (node (lf 15504007363) (lf 8781505937789120135176) (lf 15504007363) (lf 15504007363)) (node (lf 3375437) (lf 765703206855852070) (lf 3375437) (lf 3375437)))) (node (node (node (lf 9740205138888510980100) (lf 94564442800139) (lf 6789167522324991524902) (lf 9740205138888510980100)) (node (lf 1053944578930204834) (lf 1053941275965259828) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 14027399365) (lf 1130512367516958732) (lf 14027399365) (lf 14027399365)) (node (lf 15973843120) (lf 7305703363693911605260) (lf 15973843120) (lf 15973843120))) (node (node (lf 117108525670547) (lf 8633850929201975492632) (lf 7453376419664914595896) (lf 117108525670547)) (node (lf 1387139475112869908) (lf 8043744286519220420662) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 12396644407632502292496) (lf 1130500274902138922) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 794689) (lf 7305793440084505690132) (lf 794689) (lf 794689))) (node (node (lf 12550643867) (lf 8412526031313100505116) (lf 12550643867) (lf 12550643867)) (node (lf 105015911276715) (lf 963882476215304256) (lf 105015911276715) (lf 105015911276715)) (node (lf 1558295504352788506) (lf 7305586267904576503816) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260715) (lf 738678310154043418) (lf 3260715) (lf 3260715))) (node (node (lf 15235113123) (lf 9371756731943835041836) (lf 15235113123) (lf 15235113123)) (node (lf 97926681115943860034904068) (lf 9371981929517390020684) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 125909249589412) (lf 999873891047030792) (lf 125909249589412) (lf 125909249589412)) (node (lf 3408215) (lf 855780696961564720) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 286731) (lf 3359079) (lf 891820489096872004) (lf 286731)) (node (lf 125906229436549) (lf 1053936877918748716) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412670170696942895236) (lf 1053959967663194198) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1621353597059760200) (lf 6493929530858903093260) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 112711552835717) (lf 119852807749643) (lf 8191246172719034187814) (lf 112711552835717)) (node (lf 130304007577741) (lf 1026919677798645812) (lf 130304007577741) (lf 130304007577741)) (node (lf 1053962173263995074) (lf 1130525562327777302) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1728691) (lf 8781650055176219508748) (lf 1728691) (lf 1728691))) (node (node (lf 10256777027746147745798) (lf 9371783742546483036184) (lf 8191246185913173721150) (lf 10256777027746147745798)) (node (lf 30239992635415) (lf 963872580610555962) (lf 30239992635415) (lf 30239992635415)) (node (lf 1744981) (lf 1130525564609478712) (lf 1744981) (lf 1744981)) (node (lf 3195149) (lf 855771900197453846) (lf 3195149) (lf 3195149))) (node (node (lf 121506840682651) (lf 9371783744745506291740) (lf 121506840682651) (lf 121506840682651)) (node (lf 35738356211759) (lf 1035947767908483136) (lf 35738356211759) (lf 35738356211759)) (node (lf 1826911) (lf 999887087334047752) (lf 1826911) (lf 1826911)) (node (lf 3359035) (lf 7010555466210603302938) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483101701) (lf 3309935) (lf 122056528953438) (lf 2483101701)) (node (lf 11879637129) (lf 1026915279752134700) (lf 11879637129) (lf 11879637129)) (node (lf 98531217821735768159698950) (lf 1144042956669141088) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9224444023324234498218) (lf 747685508469276684) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 5435957257) (lf 981902372551442443) (lf 855777394668585002) (lf 5435957257)) (node (lf 7449468967) (lf 8412553067204515938358) (lf 7449468967) (lf 7449468967)) (node (lf 112713566560397) (lf 1130534358689366042) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577781975) (lf 909815095591780372) (lf 16577781975) (lf 16577781975))) (node (node (lf 88520954929301) (lf 918817893310365720) (lf 936856481612562500) (lf 88520954929301)) (node (lf 9076653868811560468630) (lf 954865382027067450) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12618104422856248672278) (lf 1130534361642156102) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3227927) (lf 747680008495218710) (lf 3227927) (lf 3227927))) (node (node (lf 8117414155484147122316) (lf 918820092333621276) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1441187619047669808) (lf 8043735289215570313288) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 193520556818512) (lf 7231952413996934955016) (lf 193520556818512) (lf 193520556818512)) (node (lf 3342661) (lf 8191264180520473935898) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221666949) (lf 83567178874891) (lf 7231979450987862016036) (lf 13221666949)) (node (lf 58827831894059) (lf 8043618184630142189620) (lf 58827831894059) (lf 58827831894059)) (node (lf 57729796874309) (lf 1130517864806744072) (lf 57729796874309) (lf 57729796874309)) (node (lf 69826438324303) (lf 7453232280287582666764) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 29139004497941) (lf 702645111196188696) (lf 8191264192615101841456) (lf 29139004497941)) (node (lf 12148170915) (lf 900819987475267638) (lf 12148170915) (lf 12148170915)) (node (lf 7449747535) (lf 1130507971080994852) (lf 7449747535) (lf 7449747535)) (node (lf 2089087) (lf 765693307493105684) (lf 2089087) (lf 2089087))) (node (node (lf 10805780617) (lf 1143997876692320280) (lf 10805780617) (lf 10805780617)) (node (lf 34638576115755) (lf 9371981919621785370682) (lf 34638576115755) (lf 34638576115755)) (node (lf 1761433) (lf 7231754255613330292744) (lf 1761433) (lf 1761433)) (node (lf 3195173) (lf 7674728322658879438870) (lf 3195173) (lf 3195173))) (node (node (lf 2617548835) (lf 1053928081825988636) (lf 2617548835) (lf 2617548835)) (node (lf 15235375299) (lf 7896161338824648720460) (lf 15235375299) (lf 15235375299)) (node (lf 8634112179769926238370) (lf 8191237149027105013768) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3539277) (lf 882796797167697958) (lf 3539277) (lf 3539277)))) (node (node (node (lf 13490135177) (lf 981883680853491723) (lf 7010591501604692099110) (lf 13490135177)) (node (lf 26941055131661) (lf 8412616116499787612212) (lf 26941055131661) (lf 26941055131661)) (node (lf 936859236700815496) (lf 1130534357749841932) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 974947) (lf 7231952416195958210572) (lf 974947) (lf 974947))) (node (node (lf 117108257235077) (lf 810731502253277208) (lf 8781541992974418231352) (lf 117108257235077)) (node (lf 101716973740197) (lf 981884780768084022) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027423944) (lf 1130512369530224682) (lf 14027423944) (lf 14027423944)) (node (lf 3227907) (lf 7453376399873705295892) (lf 3227907) (lf 3227907))) (node (node (lf 120409073885339) (lf 6863008536317934354460) (lf 120409073885339) (lf 120409073885339)) (node (lf 7010609527555859234970) (lf 1144026463994478656) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 121510733373595) (lf 720660611901636616) (lf 121510733373595) (lf 121510733373595)) (node (lf 3457325) (lf 828750302701617178) (lf 3457325) (lf 3457325))) (node (node (lf 10773132750418740527108) (lf 819749696624312364) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 117111747289283) (lf 9371909876321398472788) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731273482311) (lf 6051198665889813790732) (lf 57731273482311) (lf 57731273482311)) (node (lf 3391835) (lf 936845490254381104) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 548899) (lf 3211625) (lf 107762877792324) (lf 548899)) (node (lf 10846928735012479320070) (lf 8043699245025388494892) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 47833655337027) (lf 1026940568519573594) (lf 47833655337027) (lf 47833655337027)) (node (lf 1925227) (lf 7674521151578461880332) (lf 1925227) (lf 1925227))) (node (node (lf 112161729912964) (lf 126450682822667) (lf 909818391173873702) (lf 112161729912964)) (node (lf 8707709976289488486564) (lf 8486529193584326639668) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535388921869) (lf 1130493676758532122) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523800663) (lf 7674521155976508391444) (lf 8523800663) (lf 8523800663))) (node (node (lf 118207768879251) (lf 963853888912883736) (lf 8191264200311683235902) (lf 118207768879251)) (node (lf 93696104730989123407855654) (lf 1035930175722225722) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1531270608053633044) (lf 1130517868430622782) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3326221) (lf 936836693490270230) (lf 3326221) (lf 3326221))) (node (node (lf 121506572230797) (lf 963856087936139292) (lf 121506572230797) (lf 121506572230797)) (node (lf 69823216672815) (lf 126450683084864) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825498701911) (lf 7674584199774221926408) (lf 69825498701911) (lf 69825498701911)) (node (lf 3506491) (lf 7453313352777456877594) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630618117) (lf 3391859) (lf 7305658340891777351716) (lf 4630618117)) (node (lf 12416491657) (lf 9371981911925203976236) (lf 12416491657) (lf 12416491657)) (node (lf 117661167575234) (lf 1130485978969063432) (lf 117661167575234) (lf 117661167575234)) (node (lf 15906726117) (lf 882793497290637324) (lf 15906726117) (lf 15906726117))) (node (node (lf 1812111379) (lf 1144034160575987723) (lf 891806191687614506) (lf 1812111379)) (node (lf 11215908654132681342992) (lf 900819985864589366) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 121510062301325) (lf 138000521756720) (lf 121510062301325) (lf 121510062301325)) (node (lf 2015416) (lf 6272631656766815633428) (lf 2015416) (lf 2015416))) (node (node (lf 88520954929289) (lf 8486457120597125791768) (lf 909835983359918150) (lf 88520954929289)) (node (lf 35737953558553) (lf 9371909862027747311674) (lf 35737953558553) (lf 35737953558553)) (node (lf 14430134471) (lf 1130534361910591562) (lf 14430134471) (lf 14430134471)) (node (lf 3408153) (lf 7010591492808599076886) (lf 3408153) (lf 3408153))) (node (node (lf 1564833) (lf 954848889352650780) (lf 1564833) (lf 1564833)) (node (lf 5033746499) (lf 8634031099575349706824) (lf 5033746499) (lf 5033746499)) (node (lf 6778806307) (lf 8191183105831576469512) (lf 6778806307) (lf 6778806307)) (node (lf 3260743) (lf 747687708834709540) (lf 3260743) (lf 3260743)))) (node (node (node (lf 188423) (lf 810733698323546123) (lf 7453367401470543560740) (lf 188423)) (node (lf 90068884532267570048622602) (lf 900818886352961588) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12101532530700077023300) (lf 1130484879725854732) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 17114718443) (lf 7305676342096147333132) (lf 17114718443) (lf 17114718443))) (node (node (lf 46732801187861) (lf 9371648634557661675544) (lf 7674701319752812838968) (lf 46732801187861)) (node (lf 12282388627) (lf 9371846809433940754486) (lf 12282388627) (lf 12282388627)) (node (lf 6375989319) (lf 1130500274633703462) (lf 6375989319) (lf 6375989319)) (node (lf 69826438225983) (lf 7674674278363839266836) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1269787) (lf 774704902110019612) (lf 1269787) (lf 1269787)) (node (lf 1414164371814629418) (lf 963880277192015936) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 117661972889752) (lf 6789068426640514777096) (lf 117661972889752) (lf 117661972889752)) (node (lf 3211559) (lf 891795196571336726) (lf 3211559) (lf 3211559))) (node (node (lf 11208532131) (lf 9371972895929856196636) (lf 11208532131) (lf 11208532131)) (node (lf 46734412161093) (lf 9371909871923351961676) (lf 46734412161093) (lf 46734412161093)) (node (lf 1603338648727339076) (lf 8191246156226359771144) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3342673) (lf 999890387479543846) (lf 3342673) (lf 3342673)))) (node (node (node (lf 352267) (lf 981884780365135879) (lf 7674674288259443916838) (lf 352267)) (node (lf 1351104630041640972) (lf 954862083492184116) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 58829979639883) (lf 1130525562193559572) (lf 58829979639883) (lf 58829979639883)) (node (lf 811059) (lf 7231979437793722482700) (lf 811059) (lf 811059))) (node (node (lf 117110136348821) (lf 9371756720948718764056) (lf 8191291218610912624696) (lf 117110136348821)) (node (lf 101716973625493) (lf 1026920777310273590) (lf 101716973625493) (lf 101716973625493)) (node (lf 5704933443) (lf 138000118644778) (lf 5704933443) (lf 5704933443)) (node (lf 3326211) (lf 8191264177221939052564) (lf 3326211) (lf 3326211))) (node (node (lf 120409073868947) (lf 7822239228152575868956) (lf 120409073868947) (lf 120409073868947)) (node (lf 9224218816401005428890) (lf 1026937269984591936) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224371956933029675210) (lf 7674539163777948139528) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3244337) (lf 909815095994433562) (lf 3244337) (lf 3244337))) (node (node (lf 12148056227) (lf 7527109346167288709164) (lf 12148056227) (lf 12148056227)) (node (lf 125907840344261) (lf 1035944469373648980) (lf 125907840344261) (lf 125907840344261)) (node (lf 61029808136231) (lf 6789068428839538032652) (lf 61029808136231) (lf 61029808136231)) (node (lf 3539291) (lf 882806692772347960) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1597573) (lf 3359083) (lf 108862389420102) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 954857685445673004) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 56630687899719) (lf 8634112174264247173210) (lf 56630687899719) (lf 56630687899719)) (node (lf 1630363545428901930) (lf 7010456379322219577356) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 385041) (lf 1026930672914726923) (lf 8781650069469870669862) (lf 385041)) (node (lf 3288719403) (lf 9371999930721760002100) (lf 3288719403) (lf 3288719403)) (node (lf 1495239061920104460) (lf 1130504671874973722) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 7986667575) (lf 738678309751390228) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429905047) (lf 1035911484024553496) (lf 8781587032269226901566) (lf 14429905047)) (node (lf 101717107957911) (lf 7896107285733515526202) (lf 101717107957911) (lf 101717107957911)) (node (lf 14295916693) (lf 1130512371275055172) (lf 14295916693) (lf 14295916693)) (node (lf 3260687) (lf 6493992586751244533782) (lf 3260687) (lf 3260687))) (node (node (lf 103914654638221) (lf 1035913683047809052) (lf 103914654638221) (lf 103914654638221)) (node (lf 12819325111) (lf 1053967664244621376) (lf 12819325111) (lf 12819325111)) (node (lf 12913288357932669026382) (lf 7453232278088559411208) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3277119) (lf 7453367395972985421850) (lf 3277119) (lf 3277119)))) (node (node (node (lf 9463472261) (lf 3539315) (lf 7453250307880231714852) (lf 9463472261)) (node (lf 101166211170440) (lf 7822239241346715402292) (lf 101166211170440) (lf 101166211170440)) (node (lf 126458200121538) (lf 1130494775062216712) (lf 126458200121538) (lf 126458200121538)) (node (lf 1941709) (lf 999887087602483212) (lf 1941709) (lf 1941709))) (node (node (lf 12013707411) (lf 1053967664244621323) (lf 8781559999676346351658) (lf 12013707411)) (node (lf 1369129474381414416) (lf 981884780365217846) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 8117504253868195217548) (lf 138001998151750) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056379) (lf 7674584206371291693076) (lf 2056379) (lf 2056379))) (node (node (lf 12416393367) (lf 963853889584152600) (lf 999907975907491910) (lf 12416393367)) (node (lf 12416639129) (lf 8634058113476532584506) (lf 12416639129) (lf 12416639129)) (node (lf 14967038103) (lf 138003608305758) (lf 14967038103) (lf 14967038103)) (node (lf 3277083) (lf 8191183113528157863958) (lf 3277083) (lf 3277083))) (node (node (lf 1826971) (lf 9371900838335818137628) (lf 1826971) (lf 1826971)) (node (lf 13356277955) (lf 981894676372734024) (lf 13356277955) (lf 13356277955)) (node (lf 15772459235) (lf 7453340364479616499720) (lf 15772459235) (lf 15772459235)) (node (lf 3490121) (lf 909817295420342308) (lf 3490121) (lf 3490121)))) (node (node (node (lf 13745036271621) (lf 94562295316487) (lf 7674755351953225105444) (lf 13745036271621)) (node (lf 129205167022243) (lf 981883680853590068) (lf 129205167022243) (lf 129205167022243)) (node (lf 110514274869385) (lf 1130493675819008012) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040960177) (lf 765688909446594572) (lf 16040960177) (lf 16040960177))) (node (node (lf 86321931657363) (lf 7822194189957278826520) (lf 7305793459875714990136) (lf 86321931657363)) (node (lf 1482805) (lf 8412634131997808754742) (lf 1482805) (lf 1482805)) (node (lf 44535523156041) (lf 1130514568285077542) (lf 44535523156041) (lf 44535523156041)) (node (lf 1148555360443547838) (lf 7305766418486741418004) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 10404224881745549475850) (lf 9371720694350722990108) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 105016045559963) (lf 1035937872303685696) (lf 105016045559963) (lf 105016045559963)) (node (lf 50033349713947) (lf 7674512142180183867400) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326247) (lf 909809595080851478) (lf 3326247) (lf 3326247))) (node (node (lf 11476983971) (lf 810742495222071340) (lf 11476983971) (lf 11476983971)) (node (lf 46734412128261) (lf 1035940071327137868) (lf 46734412128261) (lf 46734412128261)) (node (lf 1603338648727093284) (lf 8191264170624869285896) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3473749) (lf 882798996190953514) (lf 3473749) (lf 3473749)))) (node (node (node (lf 42333143932933) (lf 102258876825611) (lf 7231979452087373643814) (lf 42333143932933)) (node (lf 97318390292621) (lf 9371900851529957670964) (lf 97318390292621) (lf 97318390292621)) (node (lf 99740291233317385788735498) (lf 1130496975025029142) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023651) (lf 855760901994168332) (lf 2023651) (lf 2023651))) (node (node (lf 7822230220957885309074) (lf 7527091320773662916632) (lf 7305793463174249873470) (lf 7822230220957885309074)) (node (lf 828761849185206420) (lf 8486529194683838267446) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14295916739) (lf 1130514568956166192) (lf 14295916739) (lf 14295916739)) (node (lf 3547567) (lf 720660612841160726) (lf 3547567) (lf 3547567))) (node (node (lf 1279038238836817932) (lf 8486322014807327686684) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12685107357) (lf 981902372551442496) (lf 12685107357) (lf 12685107357)) (node (lf 9224371956382669815962) (lf 765699906710355976) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3424565) (lf 7453223280784909303834) (lf 3424565) (lf 3424565))) (node (node (lf 12148121765) (lf 9371783753541599313964) (lf 12148121765) (lf 12148121765)) (node (lf 125907571875973) (lf 9371981933915436531796) (lf 125907571875973) (lf 125907571875973)) (node (lf 135805726941383) (lf 7453151215494289850380) (lf 135805726941383) (lf 135805726941383)) (node (lf 3408225) (lf 999900283084193848) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 155653) (lf 3457381) (lf 936853186835775550) (lf 155653)) (node (lf 15369281669) (lf 981879282807078956) (lf 15369281669) (lf 15369281669)) (node (lf 8412670172896167502018) (lf 9371927891819419615318) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1108012517094375590) (lf 720658413146783756) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 81000834017453136398098442) (lf 116553870213131) (lf 8781505954281794551846) (lf 81000834017453136398098442)) (node (lf 103915728511141) (lf 981883681256456244) (lf 103915728511141) (lf 103915728511141)) (node (lf 119860459299010) (lf 1130512368188047382) (lf 119860459299010) (lf 119860459299010)) (node (lf 2056371) (lf 8191246158425383026700) (lf 2056371) (lf 2056371))) (node (node (lf 30238247673875) (lf 837753097870065688) (lf 8781532989073698357310) (lf 30238247673875)) (node (lf 34638441930775) (lf 900822184887844922) (lf 34638441930775) (lf 34638441930775)) (node (lf 14698569923) (lf 1130507972423172152) (lf 14698569923) (lf 14698569923)) (node (lf 3293449) (lf 765699907649880086) (lf 3293449) (lf 3293449))) (node (node (lf 88521223397525) (lf 8043618171436002656284) (lf 88521223397525) (lf 88521223397525)) (node (lf 1564735) (lf 1144031961552699456) (lf 1564735) (lf 1564735)) (node (lf 14832803997) (lf 891800696276959240) (lf 14832803997) (lf 14832803997)) (node (lf 3408183) (lf 7010528444612839030810) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1089541) (lf 3539307) (lf 1071967772726902858) (lf 1089541)) (node (lf 12416508069) (lf 8412697176895033917484) (lf 12416508069) (lf 12416508069)) (node (lf 98530627489893313900199942) (lf 1144039658134208608) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407411962027) (lf 693631315408535564) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 3288473613) (lf 963886874261880843) (lf 7231979454286396899370) (lf 3288473613)) (node (lf 4228243499) (lf 7896044233139708969014) (lf 4228243499) (lf 4228243499)) (node (lf 114912724082829) (lf 1130517866014703642) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114783975) (lf 855771900063236116) (lf 17114783975) (lf 17114783975))) (node (node (lf 31337759301641) (lf 900803494800850968) (lf 7674755369545411149892) (lf 31337759301641)) (node (lf 9076653869361651925142) (lf 8043699252721969889338) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1761367) (lf 1130517868967493702) (lf 1761367) (lf 1761367)) (node (lf 3227925) (lf 7305658333195195957270) (lf 3227925) (lf 3227925))) (node (node (lf 8117288054694580748428) (lf 900805693824106524) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 35738356228145) (lf 8043699260418551283784) (lf 35738356228145) (lf 35738356228145)) (node (lf 17114587351) (lf 7674611221371986198536) (lf 17114587351) (lf 17114587351)) (node (lf 3178821) (lf 891797395594592282) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074117765) (lf 3416479) (lf 792723701350400036) (lf 11074117765)) (node (lf 58827026571307) (lf 9371765743541136310324) (lf 58827026571307) (lf 58827026571307)) (node (lf 57729796874311) (lf 1130511267736879112) (lf 57729796874311) (lf 57729796874311)) (node (lf 1957999) (lf 7453223273088327909388) (lf 1957999) (lf 1957999))) (node (node (lf 12013756563) (lf 7379400274593406222360) (lf 855780693203468336) (lf 12013756563)) (node (lf 3959873587) (lf 1144014369366474806) (lf 3959873587) (lf 3959873587)) (node (lf 5436465227) (lf 138004682506350) (lf 5436465227) (lf 5436465227)) (node (lf 1941693) (lf 6494019607249497178132) (lf 1941693) (lf 1941693))) (node (node (lf 10268876937) (lf 1026904284635856920) (lf 999913473465630800) (lf 10268876937)) (node (lf 12416622745) (lf 1144016568389992506) (lf 12416622745) (lf 12416622745)) (node (lf 1761493) (lf 6051162634893771505672) (lf 1761493) (lf 1761493)) (node (lf 3490077) (lf 8781505945485701529622) (lf 3490077) (lf 3490077))) (node (node (lf 10805813401) (lf 8486484144393913319452) (lf 10805813401) (lf 10805813401)) (node (lf 14161600707) (lf 1053952271081799752) (lf 14161600707) (lf 14161600707)) (node (lf 15504007331) (lf 7305793433487435923464) (lf 15504007331) (lf 15504007331)) (node (lf 3440973) (lf 792724804620124198) (lf 3440973) (lf 3440973)))) (node (node (node (lf 9740205143286557491204) (lf 1053936877918584843) (lf 7453250308979743342630) (lf 9740205143286557491204)) (node (lf 128655344099490) (lf 1144013269854847028) (lf 128655344099490) (lf 128655344099490)) (node (lf 114912455598217) (lf 1130514566540247052) (lf 114912455598217) (lf 114912455598217)) (node (lf 130857723101360) (lf 7453277316283856453644) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 117110136283283) (lf 9371720692151699734552) (lf 7674737348549831868472) (lf 117110136283283)) (node (lf 11363446580124630417428) (lf 963870382258569270) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 12396644407632502259728) (lf 1130504672948715562) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3162371) (lf 7453367392674450538516) (lf 3162371) (lf 3162371))) (node (node (lf 14698127515) (lf 8486313007608072929308) (lf 14698127515) (lf 14698127515)) (node (lf 105015911276699) (lf 981896874993221696) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610379350219) (lf 7453160220494521352200) (lf 122610379350219) (lf 122610379350219)) (node (lf 3309867) (lf 747685509408800794) (lf 3309867) (lf 3309867))) (node (node (lf 8338730055520019054755) (lf 6863008545114027376684) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 112713432342723) (lf 9371999943915899535436) (lf 112713432342723) (lf 112713432342723)) (node (lf 1062975421309026468) (lf 5534689831825006821388) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3424599) (lf 882802294725836848) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 548875) (lf 3408231) (lf 909834887606386756) (lf 548875)) (node (lf 8412526040113556504708) (lf 1144008871808335916) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670172895966150788) (lf 1144031961552781398) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1621353597059760200) (lf 7010438364923710062604) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 112711552966797) (lf 6442975239) (lf 891803992664358950) (lf 112711552966797)) (node (lf 103915460010125) (lf 1035926877187604532) (lf 103915460010125) (lf 103915460010125)) (node (lf 128657491845314) (lf 137998776467478) (lf 128657491845314) (lf 128657491845314)) (node (lf 1126035161941164210) (lf 720658413683654676) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 10256777044238889312262) (lf 900803493190172696) (lf 891817186803892286) (lf 10256777044238889312262)) (node (lf 34638307581975) (lf 981886979388473402) (lf 34638307581975) (lf 34638307581975)) (node (lf 186922681647172) (lf 1130511271360757822) (lf 186922681647172) (lf 186922681647172)) (node (lf 3244301) (lf 882793497961725974) (lf 3244301) (lf 3244301))) (node (node (lf 86322065875085) (lf 900805692213428252) (lf 86322065875085) (lf 86322065875085)) (node (lf 69823350956087) (lf 1053962166686400576) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332690034775) (lf 87970057879560) (lf 53332690034775) (lf 53332690034775)) (node (lf 3391803) (lf 7453277323980437848090) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630585349) (lf 3342703) (lf 130852622024808) (lf 4630585349)) (node (lf 12416508041) (lf 1053936877919010860) (lf 12416508041) (lf 12416508041)) (node (lf 127007083520195) (lf 9371981942711529554020) (lf 127007083520195) (lf 127007083520195)) (node (lf 9224444023324234301610) (lf 792721504743063564) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5436219409) (lf 117654187327499) (lf 8781505956480817807402) (lf 5436219409)) (node (lf 7449600047) (lf 8486340043499488362550) (lf 7449600047) (lf 7449600047)) (node (lf 121509793849485) (lf 137999716450340) (lf 121509793849485) (lf 121509793849485)) (node (lf 16577781943) (lf 936836693356052500) (lf 16577781943) (lf 16577781943))) (node (node (lf 84122774184073) (lf 9371864807339775852568) (lf 999906876395864132) (lf 84122774184073)) (node (lf 1515577) (lf 9371900854828492554298) (lf 1515577) (lf 1515577)) (node (lf 12618104419007622332438) (lf 1130517869235929162) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3277079) (lf 6494019608349008805910) (lf 3277079) (lf 3277079))) (node (node (lf 8117414157133615890572) (lf 9371864809538799108124) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1597507) (lf 954873078608461896) (lf 1597507) (lf 1597507)) (node (lf 1859683) (lf 7305739390291907379208) (lf 1859683) (lf 1859683)) (node (lf 3162439) (lf 909811794104107034) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221798021) (lf 954846689523597323) (lf 7305766427282834440228) (lf 13221798021)) (node (lf 58827831861283) (lf 837768493180338228) (lf 58827831861283) (lf 58827831861283)) (node (lf 44535120437257) (lf 1130525561388253192) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826438324271) (lf 8191102043237306908684) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 46731190542357) (lf 8412417942723020161048) (lf 7231979461982978293816) (lf 46731190542357)) (node (lf 12148170899) (lf 8412616117599299239990) (lf 12148170899) (lf 12148170899)) (node (lf 5302214727) (lf 1130525563267301412) (lf 5302214727) (lf 5302214727)) (node (lf 8523735135) (lf 7010591491709087449108) (lf 8523735135) (lf 8523735135))) (node (node (lf 12416458905) (lf 9371972893730832941080) (lf 12416458905) (lf 12416458905)) (node (lf 34638576115739) (lf 9371999934020294885434) (lf 34638576115739) (lf 34638576115739)) (node (lf 1745097) (lf 7453115184498247565320) (lf 1745097) (lf 1745097)) (node (lf 3227941) (lf 7453376400973216923670) (lf 3227941) (lf 3227941))) (node (node (lf 2885984291) (lf 1144000075715575836) (lf 2885984291) (lf 2885984291)) (node (lf 8338874188302428700867) (lf 954875277631717452) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876069) (lf 882780300735184904) (lf 1876069) (lf 1876069)) (node (lf 3178833) (lf 891803996422455334) (lf 3178833) (lf 3178833)))) (node (node (node (lf 109961364447364) (lf 98962489376779) (lf 7231952430489609371686) (lf 109961364447364)) (node (lf 24741897609229) (lf 8486403092794760036404) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663051) (lf 137999447916564) (lf 1663051) (lf 1663051)) (node (lf 974931) (lf 7305739392490930634764) (lf 974931) (lf 974931))) (node (node (lf 117110136316053) (lf 8412526029114077249560) (lf 7674755362948341383224) (lf 117110136316053)) (node (lf 103915996995749) (lf 8486484158687564480566) (lf 103915996995749) (lf 103915996995749)) (node (lf 1728595) (lf 1130514568553513002) (lf 1728595) (lf 1728595)) (node (lf 3252619) (lf 7674737328758622568468) (lf 3252619) (lf 3252619))) (node (node (lf 12550627475) (lf 819740898383806492) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150620029098) (lf 963886874261880896) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122610245066955) (lf 7231817306008113594376) (lf 122610245066955) (lf 122610245066955)) (node (lf 3506477) (lf 855771900465889306) (lf 3506477) (lf 3506477))) (node (node (lf 10773348923200854310916) (lf 9371765739143089799212) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125907840311491) (lf 981901273442500692) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029942616135) (lf 6124985642184786214924) (lf 61029942616135) (lf 61029942616135)) (node (lf 3440987) (lf 999895885037682736) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3228009) (lf 909835987118014534) (lf 77978150488493595035746308)) (node (lf 10847144907794593103878) (lf 918828888426643500) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 56629748359235) (lf 1035947767908532314) (lf 56629748359235) (lf 56629748359235)) (node (lf 61030076604459) (lf 8781325796003048243212) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112161730035853) (lf 139646432968711) (lf 8781559997477323096102) (lf 112161730035853)) (node (lf 8707655931444491223180) (lf 8634103146174271488052) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 42336231399437) (lf 1130494776270176282) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523800631) (lf 720660612706942996) (lf 8523800631) (lf 8523800631))) (node (node (lf 14429659287) (lf 981868287690801176) (lf 909831585313407038) (lf 14429659287)) (node (lf 93696104730989123407855638) (lf 1053944574500143162) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 186922681532436) (lf 1130525565012131902) (lf 186922681532436) (lf 186922681532436)) (node (lf 3162383) (lf 999887088273571862) (lf 3162383) (lf 3162383))) (node (node (lf 88521223348365) (lf 981870486714056732) (lf 88521223348365) (lf 88521223348365)) (node (lf 11732417495893935570990) (lf 128649974775872) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 52232909938767) (lf 6789149491433807593480) (lf 52232909938767) (lf 52232909938767)) (node (lf 3522875) (lf 7674674281662374150170) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483200005) (lf 3424627) (lf 7453232293481722200100) (lf 2483200005)) (node (lf 12416589961) (lf 9371999926323713490988) (lf 12416589961) (lf 12416589961)) (node (lf 126457260597442) (lf 1130488177992351752) (lf 126457260597442) (lf 126457260597442)) (node (lf 15906726093) (lf 891800696545394700) (lf 15906726093) (lf 15906726093))) (node (node (lf 1812127763) (lf 125351037239307) (lf 7674755355251759988778) (lf 1812127763)) (node (lf 1369129474381430828) (lf 918834384642506806) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 130306155323533) (lf 138001058627640) (lf 130306155323533) (lf 130306155323533)) (node (lf 2089211) (lf 6493992585651732906004) (lf 2089211) (lf 2089211))) (node (node (lf 10805780631) (lf 8634031073187070640152) (lf 8781560015069509140550) (lf 10805780631)) (node (lf 35737953542169) (lf 981886979791339578) (lf 35737953542169) (lf 35737953542169)) (node (lf 14430134423) (lf 1130525566220091472) (lf 14430134423) (lf 14430134423)) (node (lf 3162395) (lf 7305739397988488773654) (lf 3162395) (lf 3162395))) (node (node (lf 1826977) (lf 8412670146501176623132) (lf 1826977) (lf 1826977)) (node (lf 6644359235) (lf 8043744296414825070664) (lf 6644359235) (lf 6644359235)) (node (lf 7181492323) (lf 828737105206640648) (lf 7181492323) (lf 7181492323)) (node (lf 3293511) (lf 792723705108496420) (lf 3293511) (lf 3293511)))) (node (node (node (lf 319495) (lf 85766202163211) (lf 8191237164420267802660) (lf 319495)) (node (lf 90068884532267569981440010) (lf 918833285130879028) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12101424440460528091144) (lf 1130485979237498892) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 17114718439) (lf 7453250294686092181516) (lf 17114718439) (lf 17114718439))) (node (node (lf 83417800140907063963435012) (lf 6641602569237720039448) (lf 8191210153817619808312) (lf 83417800140907063963435012)) (node (lf 12550824099) (lf 7896125297933001785398) (lf 12550824099) (lf 12550824099)) (node (lf 7449731143) (lf 1130504672680280102) (lf 7449731143) (lf 7449731143)) (node (lf 140203773386943) (lf 8191183112428646236180) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 32437539397651) (lf 7822194192156302082076) (lf 32437539397651) (lf 32437539397651)) (node (lf 1414164371814629402) (lf 981894675969933376) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1794139) (lf 7010429355525432049672) (lf 1794139) (lf 1794139)) (node (lf 3227943) (lf 8781541974282720559126) (lf 3227943) (lf 3227943))) (node (node (lf 11476967587) (lf 9371981903129110954012) (lf 11476967587) (lf 11476967587)) (node (lf 55530505183301) (lf 981896875395989580) (lf 55530505183301) (lf 55530505183301)) (node (lf 1603338648727339044) (lf 891787499989942280) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3375445) (lf 91270203375654) (lf 3375445) (lf 3375445)))) (node (node (node (lf 614411) (lf 981884780365135883) (lf 8191183122324250886182) (lf 614411)) (node (lf 1351106279510409228) (lf 8412670159695316156468) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 58829979607107) (lf 1130488178931875862) (lf 58829979607107) (lf 58829979607107)) (node (lf 679987) (lf 7305766414088694906892) (lf 679987) (lf 679987))) (node (node (lf 117110136283269) (lf 6863008534118911098904) (lf 936849884542795832) (lf 117110136283269)) (node (lf 103915996881045) (lf 1035927976699232310) (lf 103915996881045) (lf 103915996881045)) (node (lf 6107619411) (lf 1130534359763107882) (lf 6107619411) (lf 6107619411)) (node (lf 3350935) (lf 909808495569223700) (lf 3350935) (lf 3350935))) (node (node (lf 981886983818403986) (lf 7896026204447548293148) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 9224227823600260169882) (lf 1035944469373550656) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956933029675162) (lf 693629116385280008) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3309873) (lf 936836693758705690) (lf 3309873) (lf 3309873))) (node (node (lf 15369281699) (lf 8043618180232095678508) (lf 15369281699) (lf 15369281699)) (node (lf 112713432342661) (lf 1053958868151566420) (lf 112713432342661) (lf 112713432342661)) (node (lf 108203214782563847118798918) (lf 7010429357724455305228) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244383) (lf 891813892027105336) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 1335443) (lf 3391851) (lf 1071965573703647302) (lf 1335443)) (node (lf 15503515811) (lf 8043744281021662281772) (lf 15503515811) (lf 15503515811)) (node (lf 47834057990211) (lf 9371981937213971415130) (lf 47834057990211) (lf 47834057990211)) (node (lf 1630361895557480490) (lf 7231817308207136849932) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 647185) (lf 1053952271081603083) (lf 7305703380186586021930) (lf 647185)) (node (lf 3288719399) (lf 837769590544482358) (lf 3288719399) (lf 3288719399)) (node (lf 1495237412451287052) (lf 1130507970409906202) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2089207) (lf 747685509006147604) (lf 2089207) (lf 2089207))) (node (node (lf 963870386017198226) (lf 1053925882802470936) (lf 999903577860980798) (lf 963870386017198226)) (node (lf 105015777091751) (lf 8043681238323460374586) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832804037) (lf 1130514570298343492) (lf 14832804037) (lf 14832804037)) (node (lf 3293455) (lf 7453223278585886048278) (lf 3293455) (lf 3293455))) (node (node (lf 121506840682637) (lf 1053928081825726492) (lf 121506840682637) (lf 121506840682637)) (node (lf 140200551866551) (lf 1144039658134208576) (lf 140200551866551) (lf 140200551866551)) (node (lf 12913288357382577635406) (lf 7674593206973476683784) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3309887) (lf 7674728324857902694426) (lf 3309887) (lf 3309887)))) (node (node (node (lf 10000343173) (lf 3252619) (lf 7674611236765148987428) (lf 10000343173)) (node (lf 101166882275464) (lf 7896026217641687826484) (lf 101166882275464) (lf 101166882275464)) (node (lf 1646665) (lf 1130496974085505032) (lf 1646665) (lf 1646665)) (node (lf 1941677) (lf 87970326315020) (lf 1941677) (lf 1941677))) (node (node (lf 14161191059) (lf 1144039658134208523) (lf 936842187961401386) (lf 14161191059)) (node (lf 1450157) (lf 100062001102902) (lf 1450157) (lf 1450157)) (node (lf 8707800064226900869260) (lf 138002266587210) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056429) (lf 8191093040436098662420) (lf 2056429) (lf 2056429))) (node (node (lf 88520954912905) (lf 9371909843336049639448) (lf 8781650087062056714310) (lf 88520954912905)) (node (lf 1515703) (lf 9371927876426256826426) (lf 1515703) (lf 1515703)) (node (lf 16577650887) (lf 1130534363252768862) (lf 16577650887) (lf 16577650887)) (node (lf 3293467) (lf 7305766419586253045782) (lf 3293467) (lf 3293467))) (node (node (lf 1564823) (lf 8043744272225569259548) (lf 1564823) (lf 1564823)) (node (lf 13624713411) (lf 8634058121173113978952) (lf 13624713411) (lf 13624713411)) (node (lf 15369789635) (lf 7674701293364533772296) (lf 15369789635) (lf 15369789635)) (node (lf 3162443) (lf 936838893184614436) (lf 3162443) (lf 3162443)))) (node (node (node (lf 40133852274697) (lf 94562295316491) (lf 909817291662245924) (lf 40133852274697)) (node (lf 102266125508770) (lf 98962489475124) (lf 102266125508770) (lf 102266125508770)) (node (lf 14027399367) (lf 1130496974353940492) (lf 14027399367) (lf 14027399367)) (node (lf 16040730801) (lf 8781415867995595816972) (lf 16040730801) (lf 16040730801))) (node (node (lf 99516071190675) (lf 7895981166252251250712) (lf 7453367412465659838520) (lf 99516071190675)) (node (lf 31339638579221) (lf 9371864823832450269238) (lf 31339638579221) (lf 31339638579221)) (node (lf 53331750395977) (lf 1130525563401519142) (lf 53331750395977) (lf 53331750395977)) (node (lf 1148555359906676926) (lf 7453340371076686266388) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 10404368996933625331722) (lf 6715425576528734748700) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 103916399648939) (lf 1053952271081603136) (lf 103916399648939) (lf 103916399648939)) (node (lf 1558297154224275530) (lf 720658412878348296) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162411) (lf 8781559988681230073878) (lf 3162411) (lf 3162411))) (node (node (lf 12013854883) (lf 7822230229749414133804) (lf 12013854883) (lf 12013854883)) (node (lf 97926090784102505085681668) (lf 1053954470105055308) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 125909316706469) (lf 909801898499457032) (lf 125909316706469) (lf 125909316706469)) (node (lf 3490133) (lf 891806195445710890) (lf 3490133) (lf 3490133)))) (node (node (node (lf 42334217805837) (lf 954865381221548043) (lf 7305766428382346068006) (lf 42334217805837)) (node (lf 103915460059301) (lf 8043744285419708792884) (lf 103915460059301) (lf 103915460059301)) (node (lf 120410282221763) (lf 1130500273559961622) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023635) (lf 8781505939988143390732) (lf 2023635) (lf 2023635))) (node (node (lf 7822230218758660702340) (lf 7822239225953552613400) (lf 7453367415764194721854) (lf 7822230218758660702340)) (node (lf 846776247694688404) (lf 9371972910223507357750) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14295916691) (lf 1130517867491098672) (lf 14295916691) (lf 14295916691)) (node (lf 3178761) (lf 7010456384819777716246) (lf 3178761) (lf 3178761))) (node (node (lf 156132597514260) (lf 9371765730346996776988) (lf 156132597514260) (lf 156132597514260)) (node (lf 12685058221) (lf 117654187327552) (lf 12685058221) (lf 12685058221)) (node (lf 14832853205) (lf 792721504474628104) (lf 14832853205) (lf 14832853205)) (node (lf 3473717) (lf 6789149501329412243482) (lf 3473717) (lf 3473717))) (node (node (lf 11611185285) (lf 900814488306450476) (lf 11611185285) (lf 11611185285)) (node (lf 125908377247941) (lf 981902372954128470) (lf 125908377247941) (lf 125908377247941)) (node (lf 135805726941351) (lf 7674512144379207122956) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490145) (lf 101165808025656) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 286725) (lf 3506533) (lf 999903581619077182) (lf 286725)) (node (lf 125906229502117) (lf 94564442964012) (lf 125906229502117) (lf 125906229502117)) (node (lf 7822338331541218279556) (lf 1026938369496318038) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9076870067985174806694) (lf 6051207673089068548108) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 95118293049477) (lf 117653516058631) (lf 7453367402570055188518) (lf 95118293049477)) (node (lf 97318390243469) (lf 8486484157588052852788) (lf 97318390243469) (lf 97318390243469)) (node (lf 128656552321218) (lf 1130514567211335702) (lf 128656552321218) (lf 128656552321218)) (node (lf 1859795) (lf 8781541968785162420236) (lf 1859795) (lf 1859795))) (node (node (lf 47832447000599) (lf 7379535382582227583000) (lf 7453376422963449479230) (lf 47832447000599)) (node (lf 31339772698647) (lf 918836583665762362) (lf 31339772698647) (lf 31339772698647)) (node (lf 14698569875) (lf 1130512370469748792) (lf 14698569875) (lf 14698569875)) (node (lf 3326217) (lf 792721505414152214) (lf 3326217) (lf 3326217))) (node (node (lf 88521223397517) (lf 837755299040804892) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356244535) (lf 119853210615872) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832738461) (lf 909815094786473992) (lf 14832738461) (lf 14832738461)) (node (lf 3424567) (lf 7305676349792728727578) (lf 3424567) (lf 3424567)))) (node (node (node (lf 872488965) (lf 3244399) (lf 999913477223727184) (lf 872488965)) (node (lf 11208532105) (lf 8486484153190006341676) (lf 11208532105) (lf 11208532105)) (node (lf 98531217785703672605851654) (lf 1053968763756265568) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407411765419) (lf 8781343810401557757964) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 5435957261) (lf 981901273039798283) (lf 7305766430581369323562) (lf 5435957261)) (node (lf 7449468971) (lf 8043618185729653817398) (lf 7449468971) (lf 7449468971)) (node (lf 121509793849541) (lf 1130525562596212762) (lf 121509793849541) (lf 121509793849541)) (node (lf 17114783959) (lf 882793497827508244) (lf 17114783959) (lf 17114783959))) (node (node (lf 31337759285257) (lf 9371846792941266337816) (lf 909834883848290372) (lf 31337759285257)) (node (lf 9076626847213796245654) (lf 918836585008037946) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232641372183) (lf 1130525565549002822) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162391) (lf 7453232285785140805654) (lf 3162391) (lf 3162391))) (node (node (lf 8117414157133615939732) (lf 8412616103305648078876) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4362592313) (lf 918844281589432392) (lf 4362592313) (lf 4362592313)) (node (lf 139652943790294) (lf 7453277314084833198088) (lf 139652943790294) (lf 139652943790294)) (node (lf 3195205) (lf 8781541976481743814682) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221601413) (lf 3383707) (lf 7453313358275015016484) (lf 13221601413)) (node (lf 32438613270563) (lf 837768491032854580) (lf 32438613270563) (lf 32438613270563)) (node (lf 44535120453641) (lf 1130512367248523272) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826438324327) (lf 738667311682322444) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 7748434236364146507923) (lf 7526974227183351070744) (lf 8781505959779352690736) (lf 7748434236364146507923)) (node (lf 3959840803) (lf 7822320307239519846454) (lf 3959840803) (lf 3959840803)) (node (lf 5436465223) (lf 1130496975964553252) (lf 5436465223) (lf 5436465223)) (node (lf 1810621) (lf 7010528441314304147476) (lf 1810621) (lf 1810621))) (node (node (lf 12416393365) (lf 1035911484024815640) (lf 1071978764487688286) (lf 12416393365)) (node (lf 1515673) (lf 9371972912422530613306) (lf 1515673) (lf 1515673)) (node (lf 14430150809) (lf 6272523563778688778248) (lf 14430150809) (lf 14430150809)) (node (lf 3522845) (lf 7305793441184017317910) (lf 3522845) (lf 3522845))) (node (node (lf 10805805208) (lf 9371927859933582409756) (lf 10805805208) (lf 10805805208)) (node (lf 15235342531) (lf 1144024264971386952) (lf 15235342531) (lf 15235342531)) (node (lf 15772442819) (lf 7453367386077380771848) (lf 15772442819) (lf 15772442819)) (node (lf 3457357) (lf 828753601639153702) (lf 3457357) (lf 3457357)))) (node (node (node (lf 9740205143287027277830) (lf 98960341893131) (lf 6789194543922755797030) (lf 9740205143287027277830)) (node (lf 1417261) (lf 7822320306140008218676) (lf 1417261) (lf 1417261)) (node (lf 13490495625) (lf 1130517865075179532) (lf 13490495625) (lf 13490495625)) (node (lf 15973613744) (lf 792710507210866700) (lf 15973613744) (lf 15973613744))) (node (node (lf 99516339658901) (lf 6715425574329711493144) (lf 8191246182614638837816) (lf 99516339658901)) (node (lf 1387137825643986964) (lf 8412679167994082541622) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12396644407632368042000) (lf 1130507971483648042) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 3187075) (lf 7674728321559367811092) (lf 3187075) (lf 3187075))) (node (node (lf 102814874558611) (lf 8633886960198017777692) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911211163) (lf 112156629106752) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610379350171) (lf 7674521149379438624776) (lf 122610379350171) (lf 122610379350171)) (node (lf 3375405) (lf 765699907918315546) (lf 3375405) (lf 3375405))) (node (node (lf 1351717) (lf 819749694476828716) (lf 1351717) (lf 1351717)) (node (lf 117111478853827) (lf 8043744303011894837332) (lf 117111478853827) (lf 117111478853827)) (node (lf 129757741613220) (lf 5682263784414951669772) (lf 129757741613220) (lf 129757741613220)) (node (lf 3490135) (lf 891809493980594224) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 286739) (lf 3457383) (lf 936856485370658884) (lf 286739)) (node (lf 1368103) (lf 7822320301741961707564) (lf 1368103) (lf 1368103)) (node (lf 8412670172896167501956) (lf 9371972927815693402198) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 197919140266056) (lf 7231799293808627335180) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 94568470126724) (lf 6442975243) (lf 7674755353052736733222) (lf 94568470126724)) (node (lf 130303739076749) (lf 1053941275965521972) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679437) (lf 1130534358420930582) (lf 1679437) (lf 1679437)) (node (lf 2023543) (lf 7010438369321756573716) (lf 2023543) (lf 2023543))) (node (node (lf 10256777044238822162438) (lf 918817891968090136) (lf 8781541996272953114686) (lf 10256777044238822162438)) (node (lf 65425170161687) (lf 102261024358458) (lf 65425170161687) (lf 65425170161687)) (node (lf 186922681647124) (lf 1130512370872401982) (lf 186922681647124) (lf 186922681647124)) (node (lf 3260685) (lf 891800697216483350) (lf 3260685) (lf 3260685))) (node (node (lf 121506572230805) (lf 918820090991345692) (lf 121506572230805) (lf 121506572230805)) (node (lf 34638576148527) (lf 1144034160575987776) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690034767) (lf 6272631650169745866760) (lf 53332690034767) (lf 53332690034767)) (node (lf 3440955) (lf 7010591495007622332442) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1409392645) (lf 3482023) (lf 6789149506826970382372) (lf 1409392645)) (node (lf 12416589989) (lf 1144008871808598060) (lf 12416589989) (lf 12416589989)) (node (lf 127008023060679) (lf 9371999957110039068772) (lf 127008023060679) (lf 127008023060679)) (node (lf 9224435015574619766954) (lf 828750301762093068) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 1204243) (lf 1144031961552699403) (lf 7453367404769078444074) (lf 1204243)) (node (lf 1450033) (lf 8633913996089433210934) (lf 1450033) (lf 1450033)) (node (lf 121510062301381) (lf 137999850668070) (lf 121510062301381) (lf 121510062301381)) (node (lf 16577650871) (lf 999887088139354132) (lf 16577650871) (lf 16577650871))) (node (node (lf 101715094462613) (lf 954846690329395224) (lf 7674755370644922777670) (lf 101715094462613)) (node (lf 35737953558581) (lf 8043744288718243676218) (lf 35737953558581) (lf 35737953558581)) (node (lf 12618104422856248573974) (lf 1130525565817438282) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3293463) (lf 7453250300183650320406) (lf 3293463) (lf 3293463))) (node (node (lf 1319067) (lf 7896161312436369653788) (lf 1319067) (lf 1319067)) (node (lf 4765294659) (lf 8412670170690432434248) (lf 4765294659) (lf 4765294659)) (node (lf 6913040483) (lf 7453313342881852227592) (lf 6913040483) (lf 6913040483)) (node (lf 3211591) (lf 8781559990880253329434) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7231862348606289805445) (lf 83569326358535) (lf 7453340379872779288612) (lf 7231862348606289805445)) (node (lf 90067113590792198824411146) (lf 8486340042399976734772) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57729259970569) (lf 137997836943368) (lf 57729259970569) (lf 57729259970569)) (node (lf 13503584176538181550126) (lf 7010528436916257636364) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 29138736029701) (lf 8486204919017992585240) (lf 7305766438277950718008) (lf 29138736029701)) (node (lf 12550856883) (lf 8486403093894271664182) (lf 12550856883) (lf 12550856883)) (node (lf 6375989323) (lf 1130534359360454692) (lf 6375989323) (lf 6375989323)) (node (lf 8523735103) (lf 7305739396888977145876) (lf 8523735103) (lf 8523735103))) (node (node (lf 12416393353) (lf 9371981900930087698456) (lf 12416393353) (lf 12416393353)) (node (lf 34638576050203) (lf 918844280247222336) (lf 34638576050203) (lf 34638576050203)) (node (lf 1745049) (lf 7674476113383164837896) (lf 1745049) (lf 1745049)) (node (lf 3309861) (lf 7674737329858134196246) (lf 3309861) (lf 3309861))) (node (node (lf 2886000675) (lf 8486529180390187106332) (lf 2886000675) (lf 2886000675)) (node (lf 1613893) (lf 8043744298613848326220) (lf 1613893) (lf 1613893)) (node (lf 55531981545509) (lf 7453376393276635529224) (lf 55531981545509) (lf 55531981545509)) (node (lf 3211601) (lf 909818394931970086) (lf 3211601) (lf 3211601)))) (node (node (node (lf 106507) (lf 1144013269854748683) (lf 7305739406784581795878) (lf 106507)) (node (lf 26941055082509) (lf 9371846808334429126708) (lf 26941055082509) (lf 26941055082509)) (node (lf 50032947060803) (lf 1130496974890811412) (lf 50032947060803) (lf 50032947060803)) (node (lf 974899) (lf 7453313345080875483148) (lf 974899) (lf 974899))) (node (node (lf 99516339626117) (lf 8486313005409049673752) (lf 8191264197013148352568) (lf 99516339626117)) (node (lf 99517816152213) (lf 8634058111277509328950) (lf 99517816152213) (lf 99517816152213)) (node (lf 5839167571) (lf 1130517867088445482) (lf 5839167571) (lf 5839167571)) (node (lf 3293443) (lf 891794097059708948) (lf 3293443) (lf 3293443))) (node (node (lf 14698111123) (lf 7379517370382741323804) (lf 14698111123) (lf 14698111123)) (node (lf 9224227824150620029082) (lf 981901273039798336) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122610245001371) (lf 7305604282303086018568) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178801) (lf 882793498230161434) (lf 3178801) (lf 3178801))) (node (node (lf 10773348927598900822020) (lf 837764092986343468) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 125908377182403) (lf 8634058127770183745620) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029942616103) (lf 6272559594774731063308) (lf 61029942616103) (lf 61029942616103)) (node (lf 3473755) (lf 96767761514544) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1204357) (lf 3309929) (lf 936857584882286662) (lf 1204357)) (node (lf 10847144912192639614982) (lf 9371864818334892130348) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 47834058006599) (lf 1053962166686449754) (lf 47834058006599) (lf 47834058006599)) (node (lf 1630363545429098570) (lf 720660612170072076) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 918828892453707908) (lf 139646432968715) (lf 936839988938145830) (lf 918828892453707908)) (node (lf 8707709976289488486540) (lf 9371972909123995729972) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535388872717) (lf 1130496975293464602) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986798679) (lf 7010456383720266088468) (lf 7986798679) (lf 7986798679))) (node (node (lf 12282159251) (lf 83569326686232) (lf 8781560010671462629438) (lf 12282159251)) (node (lf 93696104703966975552176150) (lf 1144016568389730362) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14832804051) (lf 138001460822078) (lf 14832804051) (lf 14832804051)) (node (lf 3211535) (lf 87970997403670) (lf 3211535) (lf 3211535))) (node (node (lf 103914654638229) (lf 85768349941788) (lf 103914654638229) (lf 103914654638229)) (node (lf 11732696719620923899950) (lf 139646433230912) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 69825364451415) (lf 7010510420318724866056) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211583) (lf 7453340374375221149722) (lf 3211583) (lf 3211583)))) (node (node (node (lf 4630683653) (lf 3473779) (lf 7674593222366639472676) (lf 4630683653)) (node (lf 101166882275492) (lf 819754092523339828) (lf 101166882275492) (lf 101166882275492)) (node (lf 1035945575462789314) (lf 137999447818248) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15906726061) (lf 909815095054909452) (lf 15906726061) (lf 15906726061))) (node (node (lf 10134659219) (lf 126450683084811) (lf 8191264189316566958122) (lf 10134659219)) (node (lf 1369121227842879504) (lf 954863182198341686) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 130305886822541) (lf 138001461280830) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056427) (lf 7010501419716539875348) (lf 2056427) (lf 2056427))) (node (node (lf 101715094462601) (lf 9371900836136794882072) (lf 8191291226307494019142) (lf 101715094462601)) (node (lf 12416639157) (lf 8412697184591615311930) (lf 12416639157) (lf 12416639157)) (node (lf 14967038151) (lf 138002668781648) (lf 14967038151) (lf 14967038151)) (node (lf 3195163) (lf 7453313350578433622038) (lf 3195163) (lf 3195163))) (node (node (lf 1269911) (lf 8486457122796149047324) (lf 1269911) (lf 1269911)) (node (lf 5570650179) (lf 963880277863219272) (lf 5570650179) (lf 5570650179)) (node (lf 6913024067) (lf 7231979435594699227144) (lf 6913024067) (lf 6913024067)) (node (lf 3342663) (lf 855774099891798052) (lf 3342663) (lf 3342663)))) (node (node (node (lf 581639) (lf 85768349646859) (lf 7453376408669798318116) (lf 581639)) (node (lf 102815948431523) (lf 954862082686713908) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912455614661) (lf 1130488178260787212) (lf 114912455614661) (lf 114912455614661)) (node (lf 139654017663206) (lf 7674611223571009454092) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 83418980732527781374738436) (lf 6715389545532692463640) (lf 855785091249979448) (lf 83418980732527781374738436)) (node (lf 12550824083) (lf 8043699250522946633782) (lf 12550824083) (lf 12550824083)) (node (lf 7449862223) (lf 1130507971215212582) (lf 7449862223) (lf 7449862223)) (node (lf 1148555360443678942) (lf 828743702276407316) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 50031738724379) (lf 7895981168451274506268) (lf 50031738724379) (lf 50031738724379)) (node (lf 1414164371814563866) (lf 109957605818432) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 52232909905947) (lf 7305577260705321746440) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260711) (lf 7674755344256643710998) (lf 3260711) (lf 3260711))) (node (node (lf 12013838499) (lf 9371999917527620468764) (lf 12013838499) (lf 12013838499)) (node (lf 55531042054213) (lf 9371927886321861476428) (lf 55531042054213) (lf 55531042054213)) (node (lf 13134550210374361710628) (lf 8781541966586139164680) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3391829) (lf 792727003643379754) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1155085) (lf 100062001020939) (lf 828753597881057318) (lf 1155085)) (node (lf 97318390292645) (lf 8486457135990288580660) (lf 97318390292645) (lf 97318390292645)) (node (lf 99739700883462732043010058) (lf 137999447932950) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1666396739890462770) (lf 7453340366678639755276) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 6641530511650192507012) (lf 819738699360550936) (lf 999900279326097464) (lf 6641530511650192507012)) (node (lf 846777897163571364) (lf 1053942375477149750) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14430150867) (lf 1130507971886301232) (lf 14430150867) (lf 14430150867)) (node (lf 3416479) (lf 8781559987581718446100) (lf 3416479) (lf 3416479))) (node (node (lf 1286173) (lf 819740900531290140) (lf 1286173) (lf 1286173)) (node (lf 12685107381) (lf 1053958868151468096) (lf 12685107381) (lf 12685107381)) (node (lf 9224371956933029609626) (lf 738678308946083848) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3375413) (lf 87971265839130) (lf 3375413) (lf 3375413))) (node (node (lf 125905692565667) (lf 837764095133827116) (lf 125905692565667) (lf 125905692565667)) (node (lf 125908377215173) (lf 1144030862041153620) (lf 125908377215173) (lf 125908377215173)) (node (lf 108203214782563847118798886) (lf 7231790286609372577804) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277151) (lf 909828290536620088) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1597587) (lf 3441003) (lf 936859783905542218) (lf 1597587)) (node (lf 15503646887) (lf 963864884700430380) (lf 15503646887) (lf 15503646887)) (node (lf 56630151012419) (lf 9371999951612480929882) (lf 56630151012419) (lf 56630151012419)) (node (lf 13355938164155175485482) (lf 7305604284502109274124) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 647215) (lf 112156629106699) (lf 7453277332776530870314) (lf 647215)) (node (lf 4228259887) (lf 7379535399074901999670) (lf 4228259887) (lf 4228259887)) (node (lf 1495239061920055308) (lf 1130511268944838682) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2023655) (lf 765699907515662356) (lf 2023655) (lf 2023655))) (node (node (lf 1253401) (lf 1143997876692058136) (lf 1071961172301643838) (lf 1253401)) (node (lf 135802102669463) (lf 900822186498523194) (lf 135802102669463) (lf 135802102669463)) (node (lf 14832803989) (lf 1130525565414785092) (lf 14832803989) (lf 14832803989)) (node (lf 3326223) (lf 738672809240461334) (lf 3326223) (lf 3326223))) (node (node (lf 103914386137229) (lf 1144000075715313692) (lf 103914386137229) (lf 103914386137229)) (node (lf 17114325179) (lf 1053968763756265536) (lf 17114325179) (lf 17114325179)) (node (lf 140202699612375) (lf 8781397851398063046664) (lf 140202699612375) (lf 140202699612375)) (node (lf 3350935) (lf 882790196339834906) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074084997) (lf 3449251) (lf 765702103586127908) (lf 11074084997)) (node (lf 101166882259080) (lf 8043600170231632674868) (lf 101166882259080) (lf 101166882259080)) (node (lf 44535120453701) (lf 1130500272620437512) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676941) (lf 6272631652368769122316) (lf 15906676941) (lf 15906676941))) (node (node (lf 10403111059) (lf 6346382606463792283672) (lf 7674674293757002055728) (lf 10403111059)) (node (lf 1466419) (lf 1026920777310011446) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898132620) (lf 138002669240400) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056413) (lf 6272640663966070390804) (lf 2056413) (lf 2056413))) (node (node (lf 101715631349909) (lf 981868288093667352) (lf 8191291228506517274698) (lf 101715631349909)) (node (lf 12416639129) (lf 1026922976333529146) (lf 12416639129) (lf 12416639129)) (node (lf 14430036119) (lf 138004682096744) (lf 14430036119) (lf 14430036119)) (node (lf 3326235) (lf 7453340372176197894166) (lf 3326235) (lf 3326235))) (node (node (lf 1826967) (lf 963856088607408156) (lf 1826967) (lf 1826967)) (node (lf 14161584323) (lf 9371927884122838220872) (lf 14161584323) (lf 14161584323)) (node (lf 15369789603) (lf 8191210127429340741640) (lf 15369789603) (lf 15369789603)) (node (lf 3195211) (lf 999889287967916068) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9739988966106397196292) (lf 900814488306286603) (lf 936838889426518052) (lf 9739988966106397196292)) (node (lf 128654404575394) (lf 1026919677798383668) (lf 128654404575394) (lf 128654404575394)) (node (lf 114912455614601) (lf 1130500272888872972) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906513073) (lf 6789194529629104635916) (lf 15906513073) (lf 15906513073))) (node (node (lf 117108257235091) (lf 8043555118842196099096) (lf 7674728341350577111096) (lf 117108257235091)) (node (lf 31339638464533) (lf 954863183003811894) (lf 31339638464533) (lf 31339638464533)) (node (lf 101553310987325458780586000) (lf 137999850209318) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1040481) (lf 8191210134026410508308) (lf 1040481) (lf 1040481))) (node (node (lf 10404369013426299748362) (lf 810733699129049116) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 103916399648923) (lf 1144024264971190336) (lf 103916399648923) (lf 103916399648923)) (node (lf 1558297154224275482) (lf 7010438362724686807048) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195179) (lf 936831192845123606) (lf 3195179) (lf 3195179))) (node (node (lf 15235080355) (lf 7896017206044386557996) (lf 15235080355) (lf 15235080355)) (node (lf 97926681079912863791333380) (lf 1144026463994642508) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 129757741859012) (lf 8191291192222633558024) (lf 129757741859012) (lf 129757741859012)) (node (lf 3539285) (lf 909820593955225642) (lf 3539285) (lf 3539285)))) (node (node (node (lf 80999653353768227677749252) (lf 963872580610506763) (lf 7453340380972290916390) (lf 80999653353768227677749252)) (node (lf 95119232770189) (lf 963869282746941492) (lf 95119232770189) (lf 95119232770189)) (node (lf 129206375243971) (lf 1130504671606538262) (lf 129206375243971) (lf 129206375243971)) (node (lf 2023603) (lf 7453367388276404027404) (lf 2023603) (lf 2023603))) (node (node (lf 7822230220957683957892) (lf 8043600154838469885976) (lf 7674728344649111994430) (lf 7822230220957683957892)) (node (lf 846777897163456660) (lf 8634112154473037873206) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14698602707) (lf 1130525564072607792) (lf 14698602707) (lf 14698602707)) (node (lf 3211529) (lf 7453178242589612261398) (lf 3211529) (lf 3211529))) (node (node (lf 156132597514252) (lf 837755296893321244) (lf 156132597514252) (lf 156132597514252)) (node (lf 12685058205) (lf 1026938369496236096) (lf 12685058205) (lf 12685058205)) (node (lf 14832853197) (lf 828750301493657608) (lf 14832853197) (lf 14832853197)) (node (lf 3506485) (lf 7010510430214329516058) (lf 3506485) (lf 3506485))) (node (node (lf 15369347237) (lf 918828887084367916) (lf 15369347237) (lf 15369347237)) (node (lf 117111747289221) (lf 8412697199984778100822) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407143297191) (lf 8191020978444014092300) (lf 131407143297191) (lf 131407143297191)) (node (lf 3514795) (lf 882809991307231294) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p38083 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6e494f42438d6a1adc9578243070a1a1433c86b7254a0e249548337036e4aaa952c243070a4a9c0db833784ce1adc35d8261192d090e12192ad25624ad41c48337256e4a94112822f186a325464c805101524764373c6e70ea14ae62318668a56f19e435943378cf2324c35986810d7a1adc2f08ac3066e298c0f48b9aa56b0e1495392b383623242958c6b50d6e4aba956c6b50d6e4ab4957c391070e2e8a956c1b7070a4a9c1c481b70d0a19e435b92a925570c9456152a98d6e0cf456152a78d0a19e435a86b716060cf419252a5846a08cc64c826919254a8e0d981a6a5434a7464e929f835e32da0c6c6b90d760632638c6b90d76009c0148c6118e2063605c818d02e94a760dc929b8366324294cc4b101254a4664b8615194545a68b48c3486771ad435d83a306764a443428679064f06f419352978d0219e435a86b7252b181432b529385be07aa948c2af23fa1ad435d83a3043e473219dc2af0d6a1adc35d833b23fa06cc32b8caf043e0e8a92acc6d192205e462c433b86764a5494881b3041e479c34086790d6a1adc94980a5015a195c62c8cbf24aa181294ad2910366479c93b9293853a083c02a86810cf21ad435b81c10cae06e4302921908224a4c91a928f099e33c2949c29d00aa1ad435b86570bd2460c91e5291855e47f293ec2c324f94a1e05091ff0ebd1d76420875c98b74a1c62d8c5ca51f1ae435b8ced230a33aa946c6b90d6e1224631848f004e0202945c0a124464762944c83d0ea94a1e137826b198d4a1641e8700a5071ae435b8c49230a311a936c05524d9489602980a1244a043a940c0a10e2a1b9e373876f057149fe15082b8a4fb0b848e083548f17211c3c5527b8bde17cc6945279860e2bfa631c6b90d6e46142448c63094a349293bc0a9186d0cee35d86b506760e8a915d22b0e1549d6134927384a249c63af922ba4560ada937c17702b9316e1348c5aa2fb00f48be526d8052017a935ca350dc2282a934ccdb0be6348a933c8430e15499635c86b7192a328c2f991851941498e66c85ed19bd498638a80a0a3d319dc8f48800983f1b3460f525f808a023a92ec07300aa073c91e925b84a249663a9925790861d7a92ac03b08be01b2911d2230ea9494e02a923ca4a30284040924f8e2a2104384524d814a09bc15b49cf8076023a4acc95912ca07a44e7524b8d821afc01d803d0355487626884d51a451bd63db80a10dea1c7a378c7510eb21b9c37886fd0f6a4872924c71901411bb605087150e321b9c37686fd0f62487690e8062a48f20f43d852458ea248f2921c7590ff21ed2920c05500ae336291fc1c904c948f60e78214a3cb1ae435b91e4a4770ecc293842aa4731ae435b84d109aa33ec8c28cf8a46f18541d9855908f548d605087150dce1dbc15b5233a30a349a918cca1230a328a917c05f000a0422916c70b2457210c3b85229a44a0282910d2210141489e41e872aa44b1cac911c83d0e31488638d91790211487e3788774a43b0024213521b8c2a321a90cc07100e6325a90bc19523a548564208726a3ab017c05091d50df9484e414873aa4231aec35b920f83b60992906c5e90855482e35d86b5063a0e8a8f6d1ed0ea1476e8eb91d123b548264208750a40f210c39b52058d821af435d86b7052e0a64901c1d504c9480642087aca3ff210c38b51fd8d7a198a8fdc6bb0d6a0e8a8fcc1b3198947de0bb808ea3eb1cb48f9c8290ead47c6084805f23df1c9c8f6c8410df91c8e4218722a3d700ec8ba51e9908e20c28f3c6bb0d6e09828f2c4a50911478e16f803503d547863788758a3bf46142a1481d908a20728eec75901421bc438e51db836a34f28ecc1cf0425475e15980a10ede47564208714a3a7010c04751d18d721adc26984cf239f34ac8c28d32a39b1adc35a86568f13195436c46fb8df61e228e0d1c10f15472e0ee81df0d1947260ab817c8ef321143bc51c78d2e106c29451c583ae008a8e1c37b01ce470a3c1c8470f05470e1648345868a0be28e0c8470eed03b616480ed05f146fe278850ea37b041c18a4835906a19da8ddc7430fb320fc3ec47e98fd2211c3a051b98d6a1a7436c51b78abe1bde3f586f70fc614aa8dac69d0d6546ce3f887ff0f2546c63ea91af908e1fa28d6c55f235719dc3f6883f106946a629491a78faa1f8642387e0a34b034c28751a38d760dbc1b891a185aa097a8cfc2e30df31dfc37c87dd0a1d46763a1877b907e1dea8cdc4f50abd466600e801f0b95465e0f1825ea32b1a6c083852aa3271a541c68312a32313bc286518f802e007c203518da302462e0ea825ea313075413e825ca30f0f0c242518587861232000c00700020a7410a9183856e1d44420876e86e71aec1bc8372a3031aec1b9517f886a1aac219517d827a01b28bdc7b322f320a439641d986ee0b2417b41d783ae076434651778d3a1a842d35175829645ce234806ca2e3052c233806ca2df06d48b4412b825602dc07c516d941a0de458b516b8d6a1adc35d8b4ca2d331242ac8c4ca2cf080c2f3515d877a45728b2c45722c70eec21a516188be10d28afc46500d945762508484a2b7117c21941f9841607e401151598c861a0c8abc58707021b228aac5870d91454e2388562a2a317fc8a5514f89f613f4011514d858a0e1c1a9514b83b608828a4c58d09ea1572229c41b08a5) (ReplayFast.packedGroup 6 0x4ad299ac6b70d72461412280a9014602ac64c8c57194a4b8c948865d19554cce1c28103048a162c0e193090d7219e435a86b70d0601c405a855926620e240ab897d038a240c57c858d0b1e2ba49128543015601748c28ad308ba34b2998c6b50d762ac4997c5911551477e08182450d721a1433c86b50d6e1aec3418c95195e06cc0da832b19ae33748ef932d0ab2336c8c2848d19b2150c010852704ca33441a78aa5071a2cca996c6b90d6a1aec9848387071a2cf28efccaf036a337408181b319ae1a1433c832b048a325435c86b70d76477c66882650042123466d855926531ae435a86bb15762e3c1c88b0ca3bf32bc0da8cdd020606cc66b8245192a1ae433c86b50d6e1aec341834f162e2c342ac859719b6477c58551d180a24742992c2a5069e0e5298dc45908654c660128027005a318497e8d0ca55f1adc35d81c9039e4aba97ec4b101214bd61dd8432a5ab12c4275528d80a2019a8f8c147034d4746015805e98e317a432b43378cae340a122c1af066e32bc0d786b50d6e4844992870b23a20912385c0731961091690881af19624bf40d781b9036e014435c86bb0e16091409292d5196a32dc9938c6d054a009c05c80a102ea1c540bb88410e1201fc135931a848b1c2c97a92fd03720144122800518e204241529228848b1c2c97a92fd00a21ae435d824502ea02bc8f8470b835e016493b80a3263232ca122c1af00b2091494681b9048a4cac0bb81af00a20284994870b04d632ca995c2a5053633da122c1af037201441229319265202841528cb6a6534bd497e81af00a21c6441e872b021202c4993cc59031a31b298cc153048606bc0558cbf18b2479498c8cbc848b05dc0a9824300a2028c385824523a91c2e051932525ea4bf40dc805100fe4b3c386870b087a20f4421872b0e2e043405085250a4e0a941538d0f1a3217fc21c5325835e06ec66052f5835e06ec97a8cc0a6471ad435b84cd09a2349c69e93218bfe195a98fcd3d263b185469752f5866e06bc97a8caea6270144016844f00c14bd60d786b50d6e4c4c8e8c4d709a6474497a8656a62706bc0dc8cb7242206bc9898cb0a62f0ab467a5313a6261ec441e871925fa06bc028805900e60a9498b80a124ee4c6e1148cb2a633185432e8cc4a62f0c1465a4d099a220c14684520d8d721adc6889185091a343c01083ad0a4e48341105313a6264bf40d780510d721adc65e9185091a330c65d83ad0a4e112421253158a4e2cca989d21102a6090c0d793130c2a32c2989d2fd035e1ad435b8cc50cae01442f4923b25eb17fc65d442f8886109a19bc1af036e31dc0d78059085e0cdc946d27719650cde97a81af037606dc02886b90d760cdc154930f25aa31b4660818d017231640ba806f02ee4c443ac87f925194c4635b86bb23b2084c91fd23f19614c3e028922f0ff21d64109800f000e47c2217c1af037610bc660522f80a21c14397922ea61b47d4084530b89ae4742217c33725ea06dc0dc86850cf2083c1958153048606bc985842f057a4c32911d22304314c3635a86bb1562479c4f68249196110be97a81b703721a1433c820f065606bc34086b50d6e1b4c2cb8591198a195c32e8cc30c0a32fc2288ae5085e2b2a985c33725ea06dc0dc86850cf2083c19586b915764c2635c86b50d762bc41c48aa6a60f32f48c28cbaa60b02841cb93038e364c06414879aa5ff32c496b8caca5eb4bd497ec1af25f706dc63b52f9a5c6315297bc6b90d6e133c2698c87230a321297ac1af03720c3465b52f399ee0c3463e52f1816a01cc1a7830d02b64b2c977d2270e7147fe00a80a123fe1ba2976c71d049e4bae3fc8764a5d34ba465552d783aa4b5a974c34f19e94b9e2468cfaa5c301c497047a9907a1ea2972c71f08521ede3cf87b6a5c71adc35d827b04c14b861ca815b0f3a4b7e3fc873ca49f493c05052dd8e2e028296dcce3069e33da96cc3e903f14b5e35b86bb04ee098a96ac12118ed4b4e1a7815aa59f014405192cea5a3028c6598cad126a3162967c07f00c24b36942870ca59702d408452c989ea16342af52c780e6093a962c1af03594b0e3708a62a51b1c7438880a10992133c269928d19791e36422878ca57b20a43b14a798fa61e7c38949b98eca259e3fc8710926b0a1c92f48f1926a23c453c80cd12cd24d649a80cb01a226e249ac93501a62342959c765002a4ac63fc86ee8fd721143f552ad8dc630aa955c71d01411f5e42287d6a53f0b0c171529d85860d52121c243255a4a7495992ab253d4abe1328ce6a55706dc95592bd0d821a1433c86bd06560c949088225052628d2955c6c10d0a19e435e8a3522d60cac1929211256145ae35b86bb255e4aac8b552bd8d6e1aec95e4a358d6a1adc35d8a34a583073c92dd25b23b14ace94e92ad04864acc64e86b50d6e1aec90892c1146b27e451a838914154b0636086790d7a0a4c95fc2250d654af69578b14a577015435b86bb23b2084c91f8c96a5674a749598c95193a1a1433c86b70d7631d4195830d255e2aba95ac75504254ac61128292a55b090c95652af8d6a1adc95786b50d6e2c0c1c48ac2a55b4ab435a86b70dc20af451a52ad8d6e0af450552a9907a1d548ec424384864aa2955c38d155d4aa68b586b70d761b8458a52a185860b82121c24325414a9e68884d11a314a960ea8262866f)) (q (ReplayFast.packedGroup 6 0x48fa940c4d700a201c40508719107a1d5438a88410ede06f40d8821306024be43699281197a156499652f98d6e1aec6738cf704c24bde13382b6a50301c426b86b90d6a2e3c94092f38ab233ea93bc30b0362091464851df861606c412291df1921499626b86e7048a014435c86b724ee090c64a92f32432325c94880a10c2a4614246871924ca32841d683bd107a327c3d8842ea5e7091402886b70d76099497180210392315c03780270142477438a85e90be6210465083b78dfa0eda93bc4d70dce0c2c0d881bd00a21adc35d807101421c5438c871b108220f441486fd0f621d543fb91df18fa32bc65b8cbd19624bfc369855904ca47442ce801d2622047c2928301023931f602886b90d6e1aec236848d00420eb41de826519d2334463e928ea3bf135c373805100e2028438c883d0f620c2c0d881bd0d721adc1dc9185091a0eb41de8051195e32ec65c8c7d8be610ba1dcc6b90d6e1aec1dc8cb698eb185459d46e7861606c40de8967048a1ae435b86bb0152028c0558c91196e33046628cb318b232fc97191e519620ee665e834f0c2a156459d430b92ce0c2c122805118ea31e4645807107724bdc8ef8c7b24ee323c15586e723ba02a405192f918f949de185824518ea259c64586b70d76477c63d8c7904c24bdc1dc807100a21ad432b85e923e6477414e82bd18f947768ee8214a3bf0c2c4b38c8b25ee31e41dc824518ea01c402886b50d6e0a8c8ef8c8f0cae17a410a87590ff21c7405091f3815202ac63e865d1911477e1858c790546259c64592f7048a31d435c86b50d6e477c6438559183f185460f51df8772014435c86b7230a123464283ad077a17cc6418443084e1ed43fc87590429259e18581bf036a31da373c5ef19190ee635b86bb0392073c1328c7a86171a1433c810323be0c2c1dc838506561b9c4b34ca98eb21d543fc883d0e5e1e6408783970b2e4ca24b3c30d195249dc9798966a3b71ae435b84d109aa4c1a4b3c6bb19fe4ca44b38a9c8dcf477c18583b9061a040c3428679070a0cac65482a900a202a437391db24ee47cc69e5277861a4ccc65451f380e20aa435c86b50d6e1aec8f98cf1069e2a9c5589339155d47ce35c86b70d760994130802104ce12348eb84d11a5d476e02882a9061a02a43738ca900e209148f9927723b61b4c26b9304a5774c0c05051db8d6e1aec8ed92e904ce0982373c6b50d6e195c2f486e7043132a61548245265e4aec3ac87510eaa1fe4420883d0e3a1c143b78799072e1b4c6558ca9193202a415c4ca9848a014432e8ca5195202ac26484510142000c03152f38d6a4ca494dcac50b222af293bc6b90d764cc455343b9848a49dc64e91df255e040c342867906560c4495a830b00a24cec1dc8d1926124bcc054929aa6131adc35a86570d721a0433c86bb0c0a46146888559161a2e3415e8261140a092467343b9848a327403892af0206014435c86b70556135c94092f3077208543ac87f90e3a1ed4050931901463444630855925c62e3430a8ce6a5030aac02880a925014a6e14e86b50d6e195c2f486e7042949de18892b5048a06cc93b8c90a2d70994658430b848a45ac188830b108b4a6c64e4311836a070465b430b820645ac95a91df0d0a19e435b86bb24ee0cac99d830b053a0a8c98492f286174abc05a807100a21ae435a86b70616344c05584c901421c5438b87191082210c41e86fd0dd21cdc3df8755042a17a432b8d190be6343c8c28d110ab205740bb8311075a00241dbc435087a018a188c051002a11dc0128027091e0244630430ba6760c1c188830b255e02d40288845042a1d643fc87b5263234442678559076d4c6635c86b7230a123468783ad0a4e134c21548458d6a1adc2f486571a320ee62f78d16876f01c4028871d0dde1cf4050815d015205dc98c83ab002a1e841db83b9106721144198676a6774abc05a80510d721ad435b933b04261d643fc872f021e149c68791851a221564578859315d54cee35b86bb266f0a741518cf72613339c968c2bd04c149de8ef86b50d7606cc1d1830123e60a741518cb319620af48f351f380a202d48f98cbd0ab2133c038805926221d643fc871d0dde1cbc39e80a12596043c0ae92770156016c292852702ee32fc65d92d108ba072c21983ad002947ce35c86b70d7646142468cbb0042149c132810f19621cb415191f323b14ad668a81b3198145ae8ef8103048a014436086850cf21ad435e86b70d760e14154830d06564c248b592b5265e01c499981c3266e33fc054930f024231cc99c8ab1069e055c678897d04ca09840ca81d505314ce635c86b7267208643ac87f90e3a0284239864b1a5e34f48c29296a6731ad435b9338a66f0e14081824503860c3415480510d6a1adc35d896715624cdc3fc875904324ce62f486470cae34f299bc0b500e20144397873d2596056c08f933582ee071a4b3c0710552014435b86bb069e055c678826504c24b8c0e4826718d2084c051802700fe259c3ac5333861a0aa40da80b500a21ae435a85a70a4a043c39688290eae4c42997cca7036a324295ad16b061a4c2415486bb26664ad41c4932ea56b091402886b510f24ad4293859519424cd40508719107a1d5495d52b58d6a21e42c58103048a014435c86790d6e1a0c5748543230a328c26793350142489438c800f107a) (q (ReplayFast.packedGroup 6 0xe4c42292e7061648443d6923308221a0435a86b70d761a0c00d83ad079a49bc1a792e5085e4c0c0da9304a6070d3c35a86b70d764c0c0df9305969a34ba981c34f0d6a1adc35d9303169a321a981c34f048a0c2c908921900a2028438b88430f7e1d7c39b80b502b605dc97e8c59197a4bfe30a825300fa11e2972c34f08221ae433c86bb0d06162c97281b10a864be43698c8f1a66149c2ac8b2ea5f31a0c2c586790822150c35c86b50d762cf459985590a4e321a973c30b24220914948c243252232aa972c3850772331295ac61508f549be42282450616484490c87ad00a20e4c91980a10e3620a43fb8cf5192e48e66768cb1036206d463d8cf10a4e1b4c2ac859ca4670a9498b48458f5a0e4c122830b2422486402886b90d6e122424684a123ca123c4228cf519d20ab468d80a0908b0eb400d801f0f5a0e4c122830b2422486402882a50142211468d8d21193e1b4c1a79233036232e2919c58b082219e435a86bb0d06150c98a8c829a371c5442086fd00a2346a422c2450616484490c87ad00a20a94050871510821bf442281b51a3e346e016844300c52116122830b242248643d68051054a028438a88410f4a1bf438486c10d7e06a465c8c59005a110c1ee808100c2142c92a811f01f11eb61c984d509a610be69e81b519890e4e19b865d0726134c2638d35036a32fa1c9c3370d6e1ad432e86570bd20c2c12292112432014435c87ad072633cc69b82a5088e0284422871909c220f424787b10912109c1d98d3087271eb419b86b70d6a197432b85e9048a0c2c908921900a21ae42248845085e0e4c21484270a4e0eb41d9848d190e340e0d88cbc8727486435c86b50d6e1aec3d887b3107a20a438c872d01420a946588c9719de06c42708c7b091e02d42938489021e33b41c9838f0ab22cf2217c0510616484412292190d6a1adc32b85e90f5a112468181b5085e33c2681c0510616484412292190d6a1adc32b85e90f5a1124658842f854a028438f87b700a21ae435a8429084e14941d985a7085d211635c86b70fa21f4c41e879f0f621c7c21380a1075a0ecc152848d19d91eb612288450f5a345c0d98cc28f5b0cdc35b86b50cba195c2f482450616484490c80510d72112467d8d03196e344c0d88c81016a149c21487ad0f5e1ecc420884310521f3439b872d09c2042c247811f091234442ac926f038d340e224830b00a2482c0d981bd196a31dc09280b50a4e019c8f7810a99f70c4495a46eda50a1f4219bc6ed066e33dc0d98cb2866f0c2c37683372472340c6808cf909a633fc0da8cb2866f0c2c90886ed19c6091464c834f0d721ad435b86bb066e33e48c28cfb1a02340c5a6c6150d9e2d32680c6b50d6e4c824f8c2a5069e0044009815f08ea095219bc2450616484490c86ed19c60a9402880a10e3220f43d886b90d6e34042248337084e0eb41d992e6866f1ad435b85e90bda0cda37ac5270da62cca376c2450616484490c80510d721ad435e86b723fa195c2f485ff0cd2136437a829f25ca06c40da89f101421c6441e87b11a361bb469d8c8d2476149c698842b075a1232376c4490dd9346e122830b2422486414f805101421c5c42187371942349c6758c85069e02d40af92350ab209ac6318d2293e31af433484d90616484412286c10d721adc35d92331942349c6758d29099e0d3c691848918c647948ae84e904d60a5c68d844f13e148ce35e86690616484412286c10d721adc35d84d3099a4cbc6788d3b1a5e0d3c224848923ca13a4634829724654b9637a829f0d6e1ad48fe86bd061619a432b85ff0bd2091490892190d821ae435d8c911962330c65d834f08921bb42668cbd09124794274829718b248ce13589f08ddb014437646f5a3fa0c2c35a86b70cae17fc2f482452422486402883110dea32c465b8cc31976330414d81bd0892134c63b80a10a4e4b9237ac31123fa0c2c35a86b70cae17fc2f482452422486402881b1036632041db8d171a1e3454224852709a61bd421451db89a2476a217c0510d721adc6979185091a349c1d683bd085d476e35c86b723b6135c26a81b5246548fe8c28d2ea41b48fc0508719107a1ec435c86b71a2248348c283011a1e4a062939224a43b487469584cd1a6549de68a81bf1901259e8f28d10876f4cac14f8ce686170c2c0d88caf061606c44b38cc1061606c412283b7192148c690c8c97039e47728efc6b90d6e133c2699230876f477c35a86b7076e195c2f4830b0362014435c807122d649948ee84cf09a64c1a932c0a9015632cc32e8cbea2d71adc35d81c9039e45aa91fc6b90d6e133c2698d11230a343a8efc6b7061606f435d91df05524cda8efc6b7061606f435d8cd7054a0a7c66892d119a50ede18581bd076e31f663e82ab055a335a63ecce1055234621dbc30b03620edc66246e7a65a4ca21dbc6e7061606f44b382450d721adc63e8cdd1a2a329c1db8cf1069e477c26884d5246748cc69751df876e33c40e78245194e01c402886b90d6e028438b8719108620f43af87b104aa18546979185091a349c1d683bd0be610be2178d1e876f0914653807100a21ae435b86bb04ca00840e481d5091a3334697802b09a2477405085e90be61c546938841076d31f6373830b0362014426b926523be49dc03880a10e3220f43d88c7d195e4a040d886b70d76) (ReplayFast.packedGroup 6 0x48640288311085e06c40d981b5054e1eb405087170e36210c41487370ebe1efc3fb87191a021adc35c8719230a1ad42cd864b0f3602d40af834f1a2a307c688464b991e192c68c459b8d721ad46738cf119ea1b4c2cd88458dc62e3a38ccc8519d6343c325c0b5069e057a217c42f0e32070418881550d721ad435b86bb1956211465d9185254e0d3c59e8b3b0c963312422ccab085e0c2c0aa871903820a9c0df8311048a484490c80510d721adc050871710861cdc3af87bf198a32ec8c2879b016a48dc0af479b9902321c4f892b48e3305541859211085e1c6491c82a68e3310bc185833702aa1eb418892110f36482c0de91f9048a0c2c908921900a2028438b88430f7e0c4435c86b71956320c8c28719002202d495a8c868e331adc35c8c83230a32ac122830b2422486402880a10e3220f4395871710861efc38a88410dfa0c4463b8cb5197a049495a810b0a4a01441d68009086610f403047b188ba13aa3cdccb1198a32dc35c86b50d6e1aec1a78cbb167a2cec8c286d326391c7e38f80a08623055419b82450616484490c80510d721adc18881b1036606d41c982a702b21eb4050871b10521e6c3d88845230a1934683834f169a34bc3698399045234225a6c34f0d6a1adc35d8b4c9a0f322c2ac8c868c9b34f42ac864c908b48440ac834f1a56349c64286d307320c141148d068f63091418592112432055418881b3054e014419b81b50f5a028438a88410f9a1ae435b8d010cba34a46938d2508a2156427087b11a450c460aa830b108a07041538311190634048ed42a7a41a0a941538d0f1a023462906d21119ce33ac680923286230c4442281bf03820554122830b2422486402886b90d6e028438b88430e6e1d7c90691851a0232ac91f815b001e02d412a921b191d48fe4228cab038248de1a78cb6a41b32146758d0f016a4b4a188c311085e476e8ed8cc4a39f14942194311908a07041859211085e0c44919927686232114217815702ee0554122830b2422486402886b90d6e028438b88430e6e1d7c3df8cab197646146628311197a27c430a847904a6123c03e8267012a3162655c30b242232c2641c1551975211666081550d721adc2ac93068f5b1ae435b87ad2616349c991923e8f5b340432e8d2709923492326c6b90d6e473a217c1550616340465d43938d721adc6878d15230a15646884159a51e15646784155848a0c2c908921900a20e4c3d681551956325c42282a70141055621783930616484435c86b70d7605640aa864d1676320c0e08ce71a32483468dc6151a21320e35c815902aa1adc35d864d16761ad459e92370726104412286810cf2070c8fc86470c022ce2326c42f0622056491b87ad07260914185921124320144326926f014119360ac8d1b016a320a0acd237085e0e4c208830b24221ae433c86b70d0606cc0da8cfb19ce34649068c810a86149c68886150ab2300a0aac155246e10bc3d68393048a0c2c908921900a2056497f80a125ca104435c86790d6a1adc3418543038619348fc52ffa46e0914185921124321c5c421873702ba02d463b4159a46e10bc3d68393048a0c2c908921900a2056468d80a124de4b960e0927799ce0a9c68c526f8616484412281c3247347e41538cb09a3710bc1888719107a1cac91b842f061609140e1920b24dd320e91b86b90d6e322c2ac8c87091a346c1de8c82a46f10bc3d68393048a0c2c908921900a2040c0de927719ce346415380a10e2e210c3df920d246e3442906c2450616484490c87ad00a210bc1c98d1919ce0a9c05086b90d6e123468d83bd1a19055621783930822091418592112432014435c86790d6e1a0c0ab8155247206c40d981b519f632042a18ce71a32149c1538c030c2a483291cd23903820e4c91c91f9037a104418592110d7219e435a86b70d06150c972864d854e31ec67885271806193460252e5a47206f4185920b085e1eb41229211243201440508719107a1cac937c05119f632d463b8527024a042a91cc42f196d348635f86b90d7a1adc04780950036011c24684b8999f1b4c1cc442f872610bc64fc6bd0cc131ce050871510821bf403148458726091435c86b725ce123468d83bd193d1ec62478488885f0914185921124321eb402883932466028438d88290fee2114973842f247233d2217c42f0f62112466147b1848a0c2c90892190f5a01441c9923301421c5442086fd066e088c031802b195910be1c9884525ce0d3c122830b242248643d680512466028438c883d0f621c5c42187bf0ebe1cdc0d881b5085e31cc68f8c8b1a7a34bc1d880b50c2a056c129847902ee099c247807d012a31a2639c05125f21b4c6908d33191e110c1d88527084910be0da81b107262114973834f048a0c2c90892190f5a014491980a10e2e210c39b86e9085e0094025804d008e31cc97c86d31a66323c66783b3016a073400a4c73991631cc63480b502f2056a217c1b507262114973834f048a0c2c90892190f5a014491980a10e2e210c3af842f03920954972931e885f06d40d88393108a4b9c1a7926f048a0c2c90892190f5a014491980a10e2e210c39b8023015e057c21792f90ab21b4c699442f87262114973834f048a0c2c90892190f5a014491980a10e2e210c39b926f004602bc0ad817725fa1efc3af842f1a5e31a41d992fea4df)))) (q (q (ReplayFast.packedGroup 6 0x1adc35d87f50dea33646688cdf069e185438c4c478cf21a0430386c10d7e1ae435d8ce1191e34ac1868d3f0be22ab457692e902ae4b8c0d4897a8b371a1433c8bbd06564a5c2cd4bbd8cf24a5c34086070d0a06fc5de823506461b9c2ac8cdd1a160c0c6234c6b8656321c1868aad16020e2456046f5861a1bd41a78c7a8feb1adc35d8c6b069e1fd23fbc05d187a0d3c3fb4c8980ba31442688c3b00aa346a2cdcc850cf21a0430386b90b36338466c8cdd19be15642f68aec8b371a0c33c85430d72311c5768ae324f6166c6954c478d6a156469e927b19a52ef633c86810c0e017435c86b5187631446239169177a313262ac6bd0d7e12fc35c86b50d76341c6448c5509262c945eb839115ad346e02e8c3b189630e461882a90062124c0538d19a49e020a666c7f90e5e043a642c6e718eb1564683830d19b92bfe6668afe92d725ac1c6897e8deb1adc35d830d190a323c63a86f48fef017435b86bb187630cc3fb8c509a13072c1094cf98d721ad4678815919d71b4c5784c6b99ea1a0433c86b519d6181c6358cd38d9e2c02666c307046a3412662cc79060631fa602c6850cf20cac02e86b90d7630ec6198c4322d2301261bc05d186d319e63382a50546335a633cc6719cd32fe2ac86e6995701448ea4c7598ea323a650c30d23b10ede99583b719c5322e2088600990713643304c758c2a31ea635ccf50be63342633c2a919a13196090805e8e2b480437e433781420cdc38a4c6386461b9a60fc26b13e930161a7830d154d20362fa883310192ef636985f318392cf635e86688b3b1ae435a86bb0b3a2cf25a6d22301412d2615191d896771ebc3dfc8430f7d2cbe02880a10e2a210437e8063000e4772594c48f09c127c663092e319cd259e35c86b709191fde18687f58c2a2aba26fc44d09bd1eb60da8cba8e3701c438d479b8a4a48923bac30d261d1cde14f82a919a51c6e05a830d24491c662f68b488deb17cc5a4464ba3f23462237c027010510be050871d0ff220ac32743b99a661a0433c86b50d76181c9348b4a87534a143b043118ee60c4219bc8410f9a1382188c3a905710c2e91787f90eea0ae2153c2690675091635d86b704ca008435c848c82ab1a0433c86b50d6e484494a405d848a055405480a30156017464c8c57194a479432e92e680bb055405580a301520c2c35c86b70d760a9c0d981b50622318c19b83b9085e017468a8d2f1a7a0d3c63a405d885e0cdc0aa80a301560c4463182a703661ae435a86b70d7611bc59d8b3d00ba1b4c68d405d8d6a0cdc35d86b908de2cf402e859d965e164c59a405d848a0c2c9089219066e0a9c0d881b3085e055405480ab06220ee43258739107a1cac64780b51a7234ac02886b90d761494085845d00ba2c72237c2a703660c2c0aa80a901560c441dc842f069e34640518c631a2218546308d131a1e0cdc35c86b708ba2ef427584b11a1a113c68b442f8616055405480ab06220ee419b82a7036a06cc90886b90d6a339c6758cf119ea33bc369842f08ba2efc21983bb19d2113c679442f8616055405480ab06220ee49088cf5054e06cc67381b519e21b4c0d88c7b016a33bc6758337013a014435c86b50a4a167422e87f5177e20f402e872b02150ee66808cf90cba349219bc311054e06d418581550152028c05583370c9a06cc1c98c63077234bc3698c651a5a348c9088159069e1ad435d845d164613ac2588d1d089e34c21dcc311054e06d418581550152028c05583370c9a48440ac81b307260d3c2ac86151a4e055405581b51a6a028c63486b70d76117459084eb0962347c2278d3a866f34042178d2486230a9c0da81b30362055405580a30616484435c86790d6a1adc35d86830822150c19b8311077211bc1a78b3b165e2cf42cd86150da61c6437a8c8a8b3734f42938c8e88df1a0c33c84110a861ae435b8d15190234646898c610a4e479468d8c0287731a0c33c84110a861ae435a8ce718f633c467a85270da63012188c3370d060a9c0da8679036210442a181b302aa02ac05180a9061648441dc846f0b360d3c37a87190ab20c4467f46f58e361bd463491e51a691bd635a86bb0de91c6e63591e51a711c666998d2f0da64be2188c30b2422055405180ab054e06d41dc81b30b360d3c0d8846f016a0cdc04d824524320ecc2ac8d3d0c2a0c441118ccc8b3734546898c610ab2259a237cd0718aa479464443b999e23174677855923ca33b219bc683054e06d433c81b10822150c0d98155015602a418592110d721aec8f983370772166c32e92db08de33fa2cdc6b90d76344c69a834f08df149c59743b9861648440aa80a901560cdc15381b50366028c2178d13069e0ee2217c65d18be33fc8f292f287730a9c0d881550d6e47cc34181b50cf210442a180ab0146016435c86bb1a6a319c69b85590a4e11246968b1b091212ac235433799c6197467742a7861619e4153920b0d650a9e0aa80a318b202ac65f91e5197a0c2c9088cb1054e331430a86b90d6e1aec65b8337069e0ec459d8cb908de12c4594433782aa028c62c80ab197e479465e830b242232c41538cc50c2a02a4659809b048a486465b83b9069e33040df8c77016a0c441118cac8623014401581cd25660952153d26502ab0c2c12286b90d6e05541538ca1230a340497342a782aa0cdc122830b2422) (ReplayFast.packedGroup 6 0x93c68886f523fa06d40aa47f580aa1ad435b8c7123b9055668a8559256e017462186810d7a1adc35d814904662cf438c8d0d0bca1fd40aa826508be006403647f5999633dc36086b90d7a339c1498269144a174468b47198082457a37ac24f196d193635a86f507122b72325c26913e9093e0ac824f23f9166e02a821487731b7c4cf424f8d7a056435b824f0d7609941dc81c900321cdc34286790d6a06c432b832b0bd2192c0da81b100ba30ec8b48c4d186601549968215016a0c3465443b982b21af435b824f0d76099401086810cf21ad432b83b9186e19a4302853722b50ee601080190d0219e435e81c3186e19a4302845f22b60454036424f8d0a19e435a86b70cae17a41278cdb19da32f40d881b50656321c38c8d2e849f1adc35a865702b21a1433c86bd049e06c40da832b0772166c602803b0c9745d4334459b836a06c42f4873719a233c463d80550ab202d4186932d195208621dcc1590b36192c60287f50771166e36086bd052e1a1433c832b00ba1ae461e8ce319a233c463d8559061a16744f4823318b5093e35b86b50cae17a40ac87370d0219e435e864d037e166c6588c37007619a4302845f00da047c657834f00e201540e7923d0eaa20f43b0824f04ce273c0bb92f118ed166e0ac86b50d6e195c2f4873700e232c41a78cb3195e015491e81cf0eaa20f43b0859b049d19360ac86bd0c9a19a23fbc0ad09920282325c34f02b21cdc03886c10d721af435b86bb052e1fdc325826b014a27d442c89f90ab211cc66e80a1039e4bb23fbc05d0d721aec8b48c1f18611fd61a786b9036a017436086bd0d7630fc67f85590b3a08cc1498cc913ea09b48f58c5e8c9b056461b864d19620d3c4bd803b0d721a1434086790d7a1aec2ce86e7065604dc8af82330bca32e46568cc30ba22cda326c6c10d7a0a5c658834f196625ec35c86bb13ea166e1358c5887731b0435f86b90d7a1aec14b84bf07720d3c325859b19fa34d4135855913e9192e36086bd052e1ae435d8c5f18d215644fa8c5b04661676342867918c5166e35c86bb092627cc592826b0ab233fa1dcc6c10d7a0a5c35c86850cf21ad435d8ce318ba33c467785590926284c5928bd718b60e44119832315ad0e4e23384b882b31adc35d8159193a0e4c9689290872732541548055194601d435a86b70d76197432b8ca50bd213141c992e304ca315c0e4859c8727328c32e8ca5098a1ad435b86570bd24a5c64a805d186a1a1434086830726029c62b8c9100761fd40d887f687270aa402a923082b3017434086790d6e1aec03883b902b2310c66b8055255e166c63e864b254e0e4c67389f104ca00843018d1722c217bc2ce8d12872705642cd864b19ae344402e8c4307721a1434086790d6e18541c9832b1902180c68b82350bde49e468243938c96335c20886b90d0219e435b81bf0726180c68b85ef1835166e35b86bb25a205642cd81b5196d166e63381590b361ad435b86570bd219746898cd71a22017462183b90d0a1a0434181c30c9a318401d87f50fef07140ca806d0462031c21681e500451fd632e8afe8c9b1314957805500e2167605391dc8b37166c0acc6850cf205642ce8cdb0c9a0cac643830d0fea34cc34086790d6a1adc35d834f15622abc323860315591936681859d82b20ee434086790d6e1aec32681b50b3a099401087f7188e30da3fbc6bb0d6e1674132802104c2099c97192d70cf205641dc80710d02322430184610869167632686850cf21674195815907721a043fb8c9f08be180c628c53708712ef602a92f08c9b1a1433c859d065605641dc84110d021adc35d864d04ca008464f8bbd188f180c8b04bbd80ba1ae435a8c3b186631448b48c4d061a33aa326cbbd069e32143264bbd99ea334463d830d19f125ee2ac8cc08c9b1ae435b86bb155e2a9c30a864c82b31a1433c86b50d6e195c2f4815919b6340c1958c870fea1c6469781b519791fd635b86bb25a233b238cc30d016a0aa402a86b90d6a1aec1a781cf154e2ac410d8597199a1d620acc6b70d764b4434286790b3a0cac32e83b902b206d438c87f5069e25ec6574aff857a34824bdc1b500ba25ec1868303186608d463f497b8cba1afc34086bd0dea12e41dd8047186e116c03682310866151c2f0840a8feb06d465847198d7e1af425f8cb1069e1fd437a41598d0a19e42ce832b0cba0ee4208805d0d7e1af40e187190dce45a40ac8c7500760d3c37a917109711c6635f86bd18aa12fc38c834f190a1bd238cc6b919de334462e815909260c3456b459d8d6e1aec968859d197e06fc0d88cc08deb1ae435b86bb155e2a9c2388aa08b3b06fc342867902360c8c11a805d22d2313461e834f0b390ee60389241252e48741dc8d1119ae192c68792af076617cc2cd8c81016a1bd430a8ce713e24b5c6658031002a1ba442187af247633ea37ac59b19021a1433c832b19ae4a5c3258d0f0be6017462186810c0e1adc57f459b836232da1dcc679252e1a0430386850d6a1aec2cd8cdb1a6649a463592971a6649a433c86810c0e1b0435f86b90d6a06c40df8d2f0da60ee460e834f02ae33b44ea92e30351166e94b86790d02181c36086bf0d0a2ef4195859b036a311c37a92e303521c643faccaf061a31da38cc71924c649ec38cc6b90d762ab4576815712f51bd633c86810c0e)) (q (ReplayFast.packedGroup 6 0x1ce483f90c11f2e42a46dd8f3f00ce047c09087ad2005019e05481cf00e20a744c180671dba06548014067816a02a40e78071053a0154014926d0dfa210437287270ea2498400a810b042a0eb420f852500ce441a4c1d27304ce09a492f904e80cf0154033843b0dfa17a4420924480cf017c033802d087a4bd487e47ad86d63b7239ac0710e691ce610d87ad20d241946cd8f831e4e01cc1a780b50e72057c0ad89831f9d27d636585a6930705dc039829f1312260c4f9c1b52121260e0548051053e260c4f8c11f038d2626039825504a60734133925f2069260e3b0875f107a210c39587171306042a39cc0a9069e01cc14f87390e7620f441487010ec60954129800704ce3f3c028921718ca3b0a3e0c0b5015201441a78073053e1f040af8599212206d47e745999312489408785990e5e1cdc1cc49898b2e165495d83988f83014403987390e7620f4414872b0ec64b2c129812104ce3f3c90b8ec28f5b086c02a82a90f5a0c3477f8f311aca3cbc038834f039e09543b0875f107a210c38087550e2e08542f487c11eb206d4788498580e205dc0ca815b01663a423e0c0a901421fdc2698f571e9a45947a4802d00c6113c7ad47ad855201543d68d711f1a3e2477f80a900e6073c8ec930f1ee61d54090883d1d321d8490b826704a11eb6154805500e22614154909f1e5e368c0548fdf261e047c090879d9d920dae0ca81c684371f0410d83b706d641a48328d9b1f06392c14f8073069e02a4013826b04a61d943fc871100fe05dc0bc8fcf1d86163e09f81c686d70c343ce8efe84371f043d687c106d601c410d906920ca366c7938e4b053e0d3c02880a9004e09ac12987610eca20f43fc872b0e224b2c03f811f02ee071c7e7421b80e20154154858f1b4e427c7988e65069e073c05a80a3004e09543b0875f107a210c375872b0eaa1c5c00a810f043602841d6841f0a4a17a421d90c88b1f0aa402a80710b1e26161a781cf0feb095495487608b1f3cbc6d18fdf036a02a485b87f5216e0aa44c4871b0b1e26124c4c58d130b216c57b47f581521fd24c1c59501411fd615487f50e3616642c78af88feb165c2c68af88f8341fc8608f97215236ec73b829d00e2073c054826b24e50dae3fa836b0f5b3e0c7c68e211f120154154806f04d64b021b5c7f500e21f0403882a906d6427c798834f039e02d439ac15f08e71eb412a436b86d611cc05a8735036a3f7a39ac2a900aa01c41a7873488e70aa402a80711e5e38441a791d904d64964129436b86d611cc577885b8ca61b723fac7f51f060c3477f47f580e21e743e0d06920ca3c9c725829f069e02d4135815f04a61eb695e873a8f3b01c4154830d1e6235947978e1101520d3c0e7826b24e2095239bc7f90f391cd68ec815f25be1d62373c307261d192e84f83a5214511d6154834f23b20e643aa883d0f3111ce2bd867d0db50dae1b584730aee2aec5788389154e0dc41ba86c50d1218ba239c6c30d8e18bc1b886870af62a9c55d838915e10ede1938f27060a41c21b5caef16062b0c2bd857707121a2c363836b155d0c9e18683031e6d06360aa818d23f5093e3cf87c0831b055433c8685031a0c9a121c8410e6906360aa81b3046a30da0aac155031a06bc65e418d82aa06bc65b81550f5a11cc42d86850cf206dc19286c10d7a0634908822705264bec6598cb5195a32c41d2830504d2279a0c6c15502a61a1433c81b708e60c9412187ad10b6093c3258737076e4bec0c68cb5195e31b498880b102464c320c6c1550d7e1af40c684bf0982051438c447382aa06bc0aa87ad197a216c1168233035e32dc0db824f0d0a19e4195807502a6090c39b86e708e611d497d8cb3195e32b4186916b26221d643fc871d0dde0284052932701621fd24bdc01525621d6242dc1af186d216600f840c8feb00d400a47ad82aa06bc3d6464b8c9633121dbc3b70dcd1eb633c8c370c9b08d435943b788e231dc1db864b860a0c3466a43b78c9a2ad2127c05300aa31e20aac05d0d821ad435e81552422093c64e8c35192e1eb464c8c91045a089c0da8c9b19260a4c65383a504d21b44506424f82aa017433c824f076e310a127c1550cf2093c1dbc22d0d65093e1db834f0f5a093c0aa921100ba1ae435d8c3f0fea192c1128c41074a2c32325c05d187e1b0435c86bd0d7630e4149864a8feb01748b743b782aa48443d683b7049e486402e86c10d0a1a0435e8c3d19c633b4116822719e617846728293198e0bdc1d287f50076485c63782df14be17448b88ce88feb1ae462e8c5b014a28d4502885b08e6475a3d6c1550cf21bd611486b2849f093c65b459d98321b845c3424f997a093c8fe8155049e1b0461b9211076e486435e8d010b3a1bd4658834f0fea089c14989830f5a25ec42c8cb3014a31624bdc09309d225ec03647ad899a1eb24c1c057197525ee36086bf139e05140d348599966316c91a47f58d7e1ae435e86b70d7600f401d924b008249542608985131211c44c146f58d6e1ad432b821f12f61b9a2cec24f16790c8e9438254849f05541158c3682ab093c0da824f02aa328c03a815923fa329c64c8c95193a1a1433c86b5167a1bd41918c9b0b3a0e94181929a8deb325464c8ca723be017461a8737029208cc64986f5014a315c01d806d08be4a5a37ac1cb0fe9093e648815582b2) (q (ReplayFast.packedGroup 6 0x17e028805e80cb0144032406180a201820adc07102b5084e02a8212810701bc041425180e609420aec07102b9057e038815e884f015c213407f80de01fa23cc07508f1109602b84248857015c215442980ae10a210bc055042d086602a8218821f014c087410b80a6042a086c053021911de03a8476810301bc040408580de021212ac07304a911ee03a847a84a701cc129482b8d6a216a40ac83f10691f9641f87e48f0f20fc3c34803907e200a375c83d0dd51ffe41e88148e9b20f43a64725907a1c923dec84124c11b9642086e48f4721043de41d18f4607423cac7a30f291e063d187808e8f1e8c3a347fd8ffe1ff23f8c7ff0fe11f9e3ff87e68fbb1ffc3ee47c98ffe1f223ddc7ff0f751d163ff8744904320bc410480f905e203a3e3c82f0f8d1ee641787b8900b20bc40246f3908e1bca40dc8471035202e423880a8f3f1e7c41648198f3e20623e9c79f0fa51eae3cf87aa8ff31fe441548178ff2205a3a7c7f90e9d1ba642186e88f4f210c3d3474b90861d2a33bc83b0ced20c641c86768e9320dc33b46f3906219da0e8c74903a1005637980148ddf1bbc00a46eb8dd60052374c6e900291b963728014969301545a44b37816a04260298108964b011c97e47898d6a1e22076c37701d918ae35b862a8dbb1ad436e46d98d6a1b621b7c6bb06dd1b5e35a86d68db71ad436d45758d7215d2317c6b70c5d15de35c85768af31ae42bc45738d7215ca316c6b70c5918a635b862886eb1aec1ba43718d760dc21b6c6bb06d915ee35c857a831b11b40c64b0380ba4a0a57fc3c308652b5e0209170955f01746254a3580ba3122512c05d1889284e02e8c3e93f3017461e498380ba30e2414c05d18611e7602e8c4e8ed712d4364475f851a1b223aac29b014301cc939406780ce028439cc1b120050286033873900ce02840d2473d8b8e008a38bc6350d911c063be8137905e1daa050c13700ce1e740508fcf1ee6073c039829f069e1c0412a8761107a1d5439e8eab025e3fda050cfcf01423dca10ac04301ee474c04882f305e20852050c1cf00aa01cc14f834f04aa1d7c42187170e023aac05b811d037e361c05480a12042134c29f90148e030a7c03981cf069e09543b0883d0eaa1c0437580550166361c0548029247a005403185e9075a105421e87f7886a405239ec0550e791fd6054926c8f5b18c4334479d8362019a3cbc63f0d9104de03381370e7306c47f4413780ce192c09b81a583623f7a0d1c1a50d8e068a10ac643052504de0d882151ee6073c039829f069e095409b87388ecb0c0c7374751815e02dc239872d9c6e05e47554137839e04dc13582690466391209bc137053e01cc1a782550ec220f43a68e37014a1d440bc872d007a3aaa3a8c073069e09543b287f90e2211cc002807e8e5b05dc71b81791d5602dc07b82db05e63eec01881ea842b3dcc0e7807300aa0a7c1a782550ec220f43aa82150e591cf618191d8842b073c10a826904663eea39cc761107a1d5402a829f0e5b4764393c3031fed08563af88430ee21d8441e87550076015414f813700da085439380ad203e1cae811845f0be24052393c29f056d11ce039834f08e6056a325c1b11f9d019e033864b20fe43047cb90a91e7e400c0a4c0b500e2052473b829d00e2073c13582510ebe210c3b8875082930a7401d872b21a208cc0a48727209e01b488a80ad04d2444492e845f0be2441a395c1cf053a015418391d90eae20a43aa872d107a04243b0812304a23b7413392168e4f073c14e823324ea413a325c64b1f1a41a484f8f3100e20d3c05a80550552073c18682550e6a1d843af883d10861cac3cb810f0732165c7f481b52195192e14f871d0e721cf47c48f2f1caa0c34052875920763f7c01f830d00e2015414f864b023e01b48ba8461217242d485884c70be22d32325c30d083e1c9c396884110521dbc3ab864a8eb3029402a81cb04de460c109473d853e01cc0e7873d1dfe38441a782550ebe210c3b8826b0ea3029415b473d861a073c0398055053e1cf4710826b24b51cf618681cf00e6015414f834f0fe91ce614f90651f063c9c7258073069e014c05a80a504d6094c3af876510861fe438b873d0142056c0bc8fcf1d8645f40da90910fee134c847845f21111c7614f821b0e763e24797830d13f23f7c01d873913061c7239cc11f2146048c3ce471d816a01c402a87ad0eb21d443fc88410e3a1cbc39e876f0142043c39c817702ba16540da90b693f30c3401d841f0e4e1cb442088290ede1d5c7ef864b853e1eb432582b9130702b48ba90b48f5b01541198d0920751cee14f873b1dfe0c344c181cf00e601548ec8755107a1d84128826704d23dec1198f9302461eb47b94983861a0a7c4c18f72930b05dc13389ce9307073c039805523b21d643aa87f9107a1cbc3b0810904a202c413387ada42e3a6239dc1cf00e6015414f834f04aa1d843af8765107a210c3fc87550ee21cf43d680ad1942073c02a803b053e1cec7ab8f11029201b47ad845f042a17c47a647ad869e015414f91d9061a3c444c287388e77015414f83b723b11ce697b89ce883f015418692ca843700ec7c1821b015a423c8ba8fce84373c9c05a9065069e01cc14f821b02ee056c39d88290ec609540e6903504660edc83883a525c1086e14f89cf1312099c93840678436) (ReplayFast.packedGroup 6 0x4244c28729206a481c49a817702b5326e8328f8320fe0d3c64c907100ce08c481a89851d86485c14481b106e20c841db88f4930b073415280b3006a11cc4c2821a993308d40334c95854620bc929826723c2023c382802500c9324e136821a99230f042054c8f860e2cda644c5bb0c5d0f461e881ee990f0c1c59b91f504313216318862e98ff0a540d549b984da26e22dbc2c306a5028624b808080cf019c2db80670142315262cc19f0d9131560d98fde988306842598090987f0eec2034c3b80421022050c067014230d60d98f728feb0a742f791830b3516de0d98fe889cf149c08743a98f2a19da1a8cef10992070477942b9807645ca14ac6c50cd1050e31785bb0b920832050cc55039e050c05480a1186a0a52146c12518d9028661a806718aa050c14683511d56010c054805d053602840cf81a118b2099c13480931f76123c3648c41096a403480f802d089a018c3828707243e1f4c15c86e309cd028602180a9039e0a6c047826701410d460908c6c851b30d40a18c5500ce0d441468c6e851f0ebc80a428d828e0ea47dd805d051a067c0d08c3e851b0bcc02291d301220404147828d09e7160c3644351986a050c1d48fbb008a02a462a81cf00aa0a6c0398eab01661fd401486fd0dfe1c14904875d0dca1c8c90f821324a6094412a85b70d32099c1a891f701aa30ec2794c7d83ae0832631d28500c513ce06a84f301ad1d562588ef0875302a414d8269075113ce95084f304a71bcc3bb414398aa073c0338143036638dc13580a50ea9050e0a1811f18aa0a6c0338c351b0e00ec036843d18c60274056901f0e32117c8069023202a0ebc2f8825324a5318e08f803b00da11a408f8c631fee00ec036829b203e31b463dc05500e60c1c5a491e108c24aac63cc4c720290e4e2c381a70d8a0e4a631c1cf0466318c7dd4c57a1e217c4871472b839e0154039872b18ea31dc05981231eb6315c01b84611e9a17c41d7897b24a531de02a80731d220c1c5a491e108c24aac2638eea98eb43c423090e318e317c4263883e8e5743b477881231ead050e0338143014a1cac0d98e3698cb0ebc213472b828602b462a8067186a361c80f872b18ca3eea395c269105e1cac637cff718be31b60de8f108e57053c01d872b00d931ae25a809298d343b462f8f5691c71a9c36b414398aa073c033814303660a5671b826b0ea90a4614a86c50521050e62a806718d2010c0d98cbd1b0e050c63589cf0126067c0d088e3187e3eea471c2690e2e238a635c1cf04ce1d520a1c143025a3fdc62f8f1098d331540e78c351b0e00ec3aa826704d2273c0498fbb0b0e069c3628c6904663fdc62f81391e2131a601d806d18cf13a43344c65837a3c4462f82331fed318e14d826901413186022828d0336023a3b5cc870ed63d5a62fc30718b72d248fa8b3698b3073c3aa4c5795ae3d223f3c7e71061315661a8fce989f4a149464c4d8df619da1d4c1cd005609441d4805e937300c40e6807f13720942625c5950215311e6238704989348ac03f4c47a43e0ada622c19b033a1b22621cc410d910f061e083bf0d193106022828f096e024a3afc28f0ebd30fe3648045051e18ec0494c3d80be47bc59b4c3b865e0ae261cc7830eed30d60d98066908f00d410dc1cd05be09440f581498e9a1d82033c15500ce0c0410d8149108d216e3708398862305e45a641498292216a10ac1d70d1a1d64106414982aa019c10d82151f12052472a81b1062130ce27883d30a191d662de8022862342a41908f2f060202d43ac8da3004e029414e930f0242047c764831104321d5c8f091790e0a043c0318525087a154c29090af089e42e2188c301014a0a7405a87591b46009c2f490b90be242c41889285244e018c087843d0a4a10e2602c05504261d5c8f091790e0a4aac087852500c61bbc21e8417075a10cc8584759853a08cc3ac903a842b086c0e7829d029205540338301042a3884135825106531d849448b48842b073c14e832904aa09441a7826b1ced052610d815500ce0c044238149043605540338c051f12368c7ef829d015206c410a4c318a7e10e210ac07106020c8479780b5261e047c0908ec9032a06d485b8215003e0b4c19586ad0d5e10ec85884d32501301610d814902aa019c6029003039e0a741808b490ea6495c12a834f1ee530160e7829d060230146dd8b490ea6478492b870504a2099c90b8edd0fea048460fc1b11e7d301618081b1039e0a745a4875323c2495c12a8251069e099c6b88eff242e02a491781211d31052610d815500ce0c04423814910b7086c0aa806706023f7c42d8f72969b02cc239485b839e0a745a4875324ae09541a790028293086c0aa806706020524423d0c11f1a427c3e0c2a5069e073c38ec25506531d84944821286430c8433f83288293052485481b10e391cee10c8253a486109a0a4c1b104361cec79f81491f2d086e7c1907f20ca41a41a782a50436392c13580a524e2094a10dd07f20ca41a40aa80670602086c6cd8fcf1f061f04421c1b11e4d192e9808394843741fc834864b043521060378d18907f01548ee483d80aa2d3241dc03d22e51bc602b86f088e70a94239447580aa11d226fc0ab09bd1c6e154871a9073133c91d483780de4b3a41ac587038d11be037846e905f0a8c92e482d80ba45a2031c05100c5))))) (q (q (q (ReplayFast.packedGroup 6 0x14099875d2152428c15486e702591d760028133034a1d7403349d18f921dfa3bac53f02391d76854875d1f111dae8f682128ebb0aa43ba8f2f00e20154117903b2172072c8e886fd24121ef42cd85ef217606fc85b84c90cba42d20d2c00518aa06923aac67b0d650d46230806c834b001485480671b463e2409982352146035418182a90396084c3ab9179083e04b60d28f2e81ab08c481d40058266019c096800501aa0d4471080270546073c02f86fd24121d745a4825104da3dec11787551f250d4606a83511f261dac37e91d100be4a347bd8025005a0a1c0498f9b09623ea42288fac8ed748245a48755860e32fa1a8c22f1ef60a8c039805523a21bf43de8cbd1969035606a81b30eaa06f415183508eab06cc11781cf0546331c1288fbb04da38da06ac1b3054606f406a83519e221b9c7fb40d58eaa1bf49048b4906020a8c92981cf0eba0944133825506921bfc3d3874b0e46015403987bd0486485402e81bd074608bc0e0876b06a200a44e8817701aa3eea4e8c0b302ba3c44625902081ab408c133808f012a011c247863b0bce02cc0e785ef188603540f489d10ca64092621cccd20191dae02191d30342067c64f43519dea0d442f7865d1ded1d568e8805f251a009401680291996317c49a82870126161c3aa819f00ba1dac62191268ed711440de82a30ed631a437384b121b91d5677a8ee508a21d5262fc1bd18bd332e21e822f1996414c75c905d0776114482d85210962101a665c22f20ae112482e4005825a00140998ccb1ee5333601585d1089e07bc06983e299973e5c15187750ec93326013844d092e0184660d2cd01011ce602480b705e604bc07b441d998239ba002c067026604b420e82a3039e00146638255069e1ce2663c2a300e601543b09257250a4a2496e805f251a494c0168027087a10642f48e7f22c63a02002c067026604b400287390839331631a862e800b0a8c0e7807300aa0d3c002825502ee1d8492b8935250a4a2496e91d100be4a34929802d087a10642f4905322c6415a660c3111da1107615181cf083a3cfc1a7800504aa05dc3b0928523a2017c78e80271981107615186e7261e0c3486880b5083a08bc827441d85464c3c18681cf00e6015401591d10dfa485490487bd0dca042c92983ad0a4a1074661c5e90876441a660c9351c2104b60998067025a211c61a4cbf837a3bfa65ec4d709923ebc32e8fa8996b07047d54847908e32d265bc6310d9132d60d98d86996716ec2ef4c5f9e3a317c8234847836606f44234cb18c62194c31648479e2208d462f8ff68ea3099c423412d8266019c0968f971ae21d447b94ca9861a2d223a8c2a30ea205dc5de8e211372307e1188f7a977b1d9411a8f930606065422f8e988ea30ca471087510ecb06c477f47518546073c186823116923dec3a9826d24ae094222fc0b102121cbc8f08b4886530a8c0e789cf046a099c7c9825106060ca2096c13300ce117c2a0812d1b0e0a8c4dc82311f7504b603b82a3039e05dc3968d87200600f41a782550ec2489c3a6841f1e221d44096823101ee3eec16d803104da07aa2a0c2a3039e32cc2a08235183d150615181cf069e09543b09289036208d4653445f8eca32a46c38e370266019c801803b0546073c0398055069e11cc5de8255015e02cc3b0925725124b7478882351d5604b40368b4924a60c041818c57023a117c2a08cb899531d940998ca91b762ef46584ca98eca04cc6548e77177a32b2654c7650266019c11a8ca9032a32d460fd0d118be307a65ac2a3039e0d3c239825501661d84768928906062d223b2c067026632d46c382a3039e32dc73b834f04aa1d8494482350eca2d2265bc1770546073c0398055139e099c128925725ba400c0e782a302ee273c13382510ec24a2401d8091126a32dc2588cbb839e0a8c1288761251208d45a48303208e43c486e85d10072052265bccb7037e32e611a8b49060643bc26490ec996f2d2411a8326996b05dc09982a3039e32a4659cdbb069e09543b09227083e32c60d88d64995304cc15181cf00ce32a473b8caf869e09543b09227083e32b60d88e1099530a8c0e789cf04ce09443b09227251206c411a8c8f194f0edc5a44c8f9e7e323c86841339f9e06cc099465f8cbe1b224f9c5af0bb12626051802700bd04ce7c190650266366c4c48e4b0146009c03389f300bd31862aa815e93e73f3c83f82a50146014403886fd0f7a3184847865d212a135c4f94c61899227ca4c4c9891f9d001663086fd00be0014003847298c30d3c15282430eba328400782549313019c0998cdb131208ec49a8c61008a0a1c0ce8c9f930a024a4c4c98920ca3e0c0338c9f032a3b0c0598ca708e63272653c1cd194b08bc81a4ca1869e056a4c4c067026641947c181771311327e0338f8320ca04cc4c4c989193b06cc83f49899b3624d481a802b054a0d3c4c48761250a017c03280ab211e424c2278b25210d04ce0998fce82930734128814903d9326e07c810101760bda64cc3af084904ce0d98132992700bc64949858c761b22099d0651f06019c83f81331c961194118903488cb0d3c1528071039a00c4136831104aa3b0c3b0925722fa1d340f690930ba2421c22d84652112423c02b80a7098e4b72099cf8320fe41941a78c9920e2019c64d8133027a3c9c1db8ec3016a) (ReplayFast.packedGroup 6 0x116c3a89111222a118463891068ea30a8c0e78c4a88b7073c02a90d10ea2116c65d8267193d1d4686890ed21c6131c191428b823e0e4c01e806d046a0a2c193c327037a3fdc393c2a3203e31ec7884327807a01b411a82310546073c02a8847069e0c8c12a876125122d2465c81bf064d0a2e01e806d046a08c40cf89cf0122326c145858307e212e21c9c11f04620a8c7b982350e4e1bbc0d1803b00da26e460f839301261d447dd4c1f8546073c0398c7521d926e61518ef11da206f463b472784620a8c11a8727105f1cb471b89b91f751c9e15181cf139e099c12887610e9a3eec75591e31fed1bbe15187268dcf04cc00280670dde1b9c1948d710546073c02a8073036606c40da8dbb1aca376c395c34f016a0c342ccc5990e691b9e0e7872b1ae227c40bb81b30dcd1cae3958e99046a3e4c09187648e5708c411a81b323d6307a377c133039e0154395882f1ae21bbc6ec4c5585463152417c1330546001408f8067046245f46368f7b1f5a0dac710803104da052441785d10be23e6c22d8fa098db019c002811f026631ae8be823504620dac63581b3108d31ae15181cf069e09543b081b12512329a423c2a31cee413c88a803104da052441785d10be243f422d91068e57019c09981cf00aa1c8439586ef1ae11cae0338133108e0a8c118872b1d323e4c7bd82df006a086c6498ad704ce38847cd803b139e06740cd809305fe2a5625c8a951f591cae03380050266211c3954a958c6a18fc2e88a948e5708c439581b3183f0a8c20e472b8546047c01d806d03621caa423c847177b08d46b848478e42073c02a82350ddf06cc0da8dbb0dde376a421ce771372413a390c2a31bb23bc4118905b006a08d4876821b1926099c7448ad7139e00ec0ce80930c7612e2099c1331f9d0c7e29f845d023a10cc18d831f027b0f1c1e2868c826704cc6cd8005023e1c840518e4b027a0dac76147218266366c002872120e20494421471f80e60a94191871f00261edc212472180ce00140998d9b027a3b0c08f836b1c9627c40bb8c9d054a26e465246ef89920c8a09ec121108504ce7e7813d0136019c002811f046240d40998ec306d6392c84980a7006209b484781490e321744843413380ce00141189035039a3e0c03980b30266392c1888c9c827b04f47e7446586fe0bda191c073054a0d3c191445fa4ae095209ec067000a047c09e8231206a3e0c1b58e4b08ca327209ecfcf00ce001411890351d8600d47c180b3039a01cc0998e4b04da05e403f870d046a1d3494990708267047c1189035006a00ec11a806d20e20b7c8498ad708c2421c84485d100ae03561d781ef01331d3c377400580ce04cc002809b013203546d180ab01463f7c85a8e551f1233b409e8c1f207504f60d9813c884311242f88065083f47b42cd413d839642a4096830d083e47d410940d5813203547ef412f87520d4a06ac1b301323e24002809b0266019c06a812d83623cba06ad0a9061a107c39791e10426072c06a4099800a026c09981cf027a028c04c8f731c4204b474c9217032a099c12881c70ec206cc0d8813f2512329c7cb412d83663e5c3b2830d08bd0266002813d0146026c09980991c6e04b40e78cae825b06cc73b4099800a04f405580990266019c096812f0366407c637804318d2310402e81bd045e3c447dd80b5005631645de412f825a010c002813d0156017409981cf0136019c2109003203e0d3c6208c6904aa1d84913874d2512107c5a48f11060602dc7fb812f18b2010c49a808f01ee3eec13382db005607aa210c1cf242e065413382510ec2489c9448b490362163c1db8c8e825b001409e8133025a02ac04c809b03663aac80f80290166408c5de8177037a3c4421086fd0e42019406b843d089e1124285900d202a011c2588c3e8843073c02a921524121b940859253075a149421085e9108d2ef68118c35177a31b261ac44f164a40325dec1cf00aa019464a86fd0bd24854372810b075a14942108847887640523fbc3c1080d04b6002813d0266073c04c809b00aa04b48018eab069e02cc01482550ec24a1494486eb075a0194929843d082a17a43fb412d800a04f4099812d00cd15060e78edd18963b42096c1b1013602ac2a0805d013204b40598029108e3cfc5de904f183f24d40228c6918892ef60e780990136015488a8bbd0036011c87e844f00ca1bf490a92090dca042c92983af0a4a330a5dec05d18d2311404d808f0122099c25881490ba243f2423c1cf00aa0d3c12a8761250a489c94486eb00ca107c92983ad087a10542f484351e9904b676e812d1d2115060e79111069e09543b09227083e06c47ab413d800a04cc0338541027a35c2194c03d22e904f609e8c351f2d04f642383291c42029c7d48f73027a08c438c8f7b04da32ea423c09b1d320ca471082351f26324c60f43299ee62ef419445418266019c42385408513117421c419f8512067c4e74c69851631aa62fce371fee324c7dd4c438fda157220ec41d1dba39dc8688c93209d10760e7834f188610722a0c13300ce001404d854098b708d4373cdbb169a35622a0c6e70a821c9e0e79003069e09543b092890e4e2d2262ac1cf1b7636bc625c34f18870c0c38e46e78dce1d7611a8d868dcf06c411a8dbb1aca04b61868c5a800b001462a812c834b04dc138412d834a)) (q (ReplayFast.packedGroup 6 0xc42193c5b10c390c7e3718892862313c42b142df80aa1ed492391e12492002c2cd42b98afe15e2147c3bb26350a36023809085170d3c1cc4255884e1c54031421b80a6149c41c917b021d07ae90a870882b300b4054844f00c505262e086288267029424a8033108104b627f857281ab1a9c36c4067860a042202dc63319110016033800500b6419406a8fde81b30a1c04940d581aa368c06c90a3024a04b206cc0d51b46047c06c813301460dac72a4133825a03546d18f8901b2052472a802700e202d40ac8133036642a2099c2a9026505660e5822f20750526038921703660a1c0d890a920763cbc15481cb005602d4099c30d1809036606a8da31d92048409640d59fbe047c118903b03963e240388055026642d406c80a71caa08d41b590a31d9202cc01a82df15ae03548574133846a0ca48518ec9024604b206cc11f046240ec0e580551f1242d411a90a301b23b241b5917d1caa00c485c812d00e2015405a830715ae118485790b10be20ebc4bd821681b3047c118903b00e202cc01a82df15ae42bc06a8e5502f2125c040870d0e4a1d3437583d101b10356118903b007601b485c84610ba20354858405b800a019c0998159043602ac02d80a305163dcc80f8e3702923fdc092875104aa3c420a4c2a3039e01540f58043188231a402e82a3045e408c7dd8c59011e024413384b10292174480641eb9ee6017422d8eab03d609560de900283d702cc039811f069e11cc12a817701961d8449a874d0dd63eec0f58267011e005c023831f051e4032145c28b023e0a341b58e6f024a32b2146c28b0362117a145c28b1c420a341db8e988517073c145828d195a047c05a81c7036605dc2398e76851b06542c7428b839e06c408f81c7036605dc15c8e91169a3cfa10dc21b1ee6086c099800500ce0a2c1468d87000a047c41d428d8546361c118823508d2047c036803b18be3aaa145c21b0266019c145875d037a1bba10dc159000a047c10d828d1ae20dac1948e21014e3ea2146c21b051a04cc002854100cd086e14681330546019c1888d711d323e4c1188f7b006a0b7c56b821b19263e6c1338e21139e06740cd803b05fe45d454a809286230a340998067062206cc1518c55046245d401d841c862306c4145428d80ce2ef40d8828b0266073c0028067051a0ca4188428d823e071c0d9828c851704cc0e7805500e6001408f806705160c9c6c38f110eba08c401e80b51fee3eec036830708c2119c5a49015201a1d4c1d780390dd10c9e1458133000a019c193854183661662193c2350623359405a81b3036a1cd2145c00500ce0a2c7888eab0eba048c7fb428b82b204cc00280670e42029c18881b318aa0a2c79f87511e6d0a2e1458dfb02461d92145c2a3023e00ec036854108c2048c145431186220c9c05981b3036a08d439ac2a3039e36ec6ed834f061a095439a87610ec6489c980810f0b2e0e623b2d0ed014e39ba2ccc11f18d63152193c2351ac90c4611a8d58851b05dc62d4159864e3dcc193815902660014033828d0622070415181cf00e64084811865d204a135c191c5ef107d0c46002813302b20c9c188811f0b32070c05b82a3039e01548019021069e0c8c2698255202a1d849448b4906021dd239ec02b00c516661938133037e166480146e78b921cf22ccc1cf05460d3c12a876326021d849138f11016a0c340878735073214942aa89f4851b0a8c02a86e7051a0704039901f0b323fdc9249285045e3eec811802b08a2018a373c3110dce02dc0df9003039e015408f83230f820c0408e853f0e4f1c9c26484d3225d1c9e89f84c722611b9e80181cf05460d3c12a876326023c44186885b26490c4622d8727037a116c15181cf20060d3c12a8761250a06fc37380b300520c4423990231c6e05dc61a80628dcf073c1519003069e09543b0928900aa116c37392530a7e11742f484388e4f01540e7845b037a116c8018323037e166680f84c92041116e78881211d550c9e0998067064e06cc0d881b51f2e3bfc7d58cbd05460154039830d25150ede0908764864f06cc033800502660564393832708b606c40da882f0546073c02a8073069e1d441db90ef0b323cda22dc2a3023e06c40da8847038e05dc0ca845a908f073c02a8323108e3d6426b865d1eb9211e0e782a3069e09543b0928919510c9e03380050266056439381b3064d210e2e5868c8e57196c36443278e5606c40da8327105f43440928f3e8e570a8c0e7805500e606c40da83272222444c26492ab25d6094413392171cee08bc136904e864f0a8c0e78055069e0c8c12a8761251232a419347278366073c08f81b1036a1c9c05981211e7e4cd423947278546073c02a80731dba3a443958ef28b3302d42cc46e79dba3bcc77584d30645117e22f8f37024e3a4222fc12502423b4222dc22f10850e4e3628660864f3d5c2648f58857302d409084731db9056637381591b0d067e2c286c882b304cc002806702b23dcc08f883b033d0a2e15181cf18ae4344929834f08be1d4a0cfc231054620bc08f82b882b3019c09982a3039e01cc002811f072600f403681591f523eb42308c711f4105660338005023e04cc1c9803d00da08d41938067000a04cc1c9823502b23fdc08f803d00da06f4393415987260a2c0d0819f023e00f4036823504620a8c0e7807302b2) (q (ReplayFast.packedGroup 6 0x388286ac07500de38da865c7672193123c049801904bd42ee43687670c7a123c038806f00e6121c2448021003615bc12f80931c31219631e8864914719fc1b648a183d209ca430c16b21011d9e31c87670c7622823b3c63b0c7a01bc03988610c6207a445182730ece0daa436c86d21731b8c43350b786de0dd41bc9196a16b1a2430250b18b7618cc2f046f185920ddc1b7425584aa1bc2857c59f0201428e1ec8c94a13f111c7c1509b94d62ebc06989a6a123072c1548212a10f28ac1ec8a1aa10313e42ba507f8d1a0f04834c5c5004541961d8849108ed417601c844b0ba20f7a82dc6350b8e11fc314505383a60882827c047011d411e03880b523fd410600d8432a077161c0d650358b06148a812c18701214086278850ca01b1d4c2cd4fe9888644aa32fc65f04793ebe293810a9f073e0c226844f22713eb611785e09f5715fc25f4fa980e6073c3744fa18d0e148a7cdc58307fa148c34385de9f2f160c27b85229f27360c6c4843f1b093cfe2228f3e9f1b09bc0414f83a24211448914eef8c72344a6abceef1aad3dee0e582129ee309248a64f5d8fbe1e041744f598d1619fc2a14f558546494a420c29d039609bc420808308321c34944859a854f0a9c4fc4f41831a28d26a7cdd9092a353a777c4511ddd3cfe2208dc89e6f16e42f04f31804e4752797c44321bd3c9e7b881791c69043618682a90219369e0e58da69e3b0ecc23b4f119aa2350c0bc8d6a9e1307a42ed4eff8c7618c42434ef79da236b2720c4ef1c82471a77ac33d16990956009800704a93a061bd8e809de718e42ef4eeb805a01841ef87a70dfd3b562d785d29da3111c22690da820b04148ff4ec9888e11146f14ec381a2145275cc7a707b93a6674c8ea3024a3a3274cc121024e3c226d9cdb31e76048476a4e919d12426484585ed21353a26744913b0bde44f2744c5f10be6451a61ac38118693a062c0816b034d39fe18690089ccb0ddc3644e6186fe455237dc6fb062939562c086c89c9703446dd8e45999a4a7a720d1a70a19384e1a391b49c1f19042f34ddb8b7218126ddc0d1180918363da88170c1936be38187b3088e109400480609b4f0a7441f46f18de2166a0f2c6870d1607926d1c26504be0b3c6cdc37906dd35c60e582ab0b35318e63187d09ab300ec0364d3f895634f61de84849a7702cc0bc815c9a73023c0498d3786f6455269ac55902bd333e1568cce9a6702d40874d3180a64aaa697c5011a5b0f2c3464d2b809614842064d2783b6097a53ac68d0c47188c4dac3cb090d258e41087ee9263206c3bb48ed91da24c446680d1136924c606580d3126123b64768963019a29d2692c8d700fa2302691c2c502ae46b2690c55f02ff1fa40bf4d0580fa341268fc6550d4b1a9436b4d1d87ae14543ed87df100a1e042ec867305c9346e1eb866f8b62174a336c66d0cde467a68cc4ff0ae62a542a14d1789021302689c5b90bbd344630485af0ba61264687c7c9100d27d62f085df009a27d2686c5b11002206c30b4d0b8702190c04682969a131b1425f4d0787d20fec0114d05830646ec2894859802e216204bc047012d340e6ca906d088641ba449c5b10baa224c404441f883e018a3c4c6a50f1134061c286d899ff1a843594cfd99fa384c2488e0e99fb124c24a8f4a99f71a7c3594cf9a1aa3d04183908099ef20c467ac7dd0a1933ce31c86c899e3161c25f4cef8baa33b6402877c99d70b0406582e299d30b041714ce784da09a47304ce59c8209ac8204ce38b621752670c4710c2d337e2d882490c31337634d91bc99b71dfc66cc7dd1809335e2788cd381a2467a668c2e3199b1e043ef479190421e42665c8050ba51bbe27886ef0f1d331e27f859f0af5330e7b68ea502f238c23c6c78d0f0932fe98991ef021119ae02380928a5319ac3388528997b07840f1868c99771a340f1918088f7024c1c08090885713341d9842b167611ea65cc487091a15fc0804cb580ea133c3de4caf85524922656c0a51a8532a607482fe994f09ec0494ca584ee327e0ea825c993b00fc0364c9b89fe1d4264ac5b10bb1324e24984911bed323e7a98f550bde3c92644c269258d31ee0138493010131de2ac847698d304846344c75809203f2638c5ff044131be05a815a989700c46254c6d8dda138203fd2cd00fd31ae05880b51bcd12d625a863d012531a6058817902b64bbc0854c5f809a008a62dc14b00d9315e2e186ad0d19315626a85ed084d312e249826f2456020a086d22902190d9e1b3825c986b161c04681ac983f16bc2ea4c0589de143a5dec80b1001039e07382f8969b1a8c359410189fe15d207dc101002e03ea54ac3c30869103e31c8668880b101400d840e93eb0ef420349b98cf6178245bc2c111271e04170485b8fde1f1c24e484789f2148a1abc38906ad20be0b581aa8d5f1abc2a147f18d0e17842ef804d077e101a3b3c81b0ecd1f061fe85e48eeb470494f476584b20dca3b1c7d90f1d1d862dd86288ebb15fc24085728eb316043a8c16b0ae91cd62df80228e4b01c403a831109e21c863f686ef8fb2143a375c0f10a4516662df87588b1f13e42b9454186f21b22239c1650ae9117e0dc86da863f0c7c45b445b81a6060220ec20305ed0f463c58740876f0964315439985860d621b5c07500e60c9a1a7c07100de05fa194c7930fe2) (ReplayFast.packedGroup 6 0x368e097913d06f21aec36483630ad647f45cf824108da293c89f8327103e1f649088da3139a1b844cb4da388da090489f8327103e1f643bd80d31b461a7c6d786b29b47034c2368241227e0c9c40f88030ef6368c8a5921b157a2d9c674920d2145486e370913115f1368e12b839b1b4548661e585caa4231b8c36f899f16d6034c1ec8514a41b0cb40f3920b857a08da8fed1fd216e09dc4da85e0a3ff079c17051fd8b72177c53ac3bd090d15a628381730ae90d8e35d869d1ca21b2436b83630ad229d28fdc39d0d521b6a8fcc2bd0cd147de1ec9190a3df0f0c243513d8b0244f2256c6570cc104be09783790a8212b48d348a391461b6a8efcb8f22922e128d3c2bd052d389637186df112d0f4622d83d12195387e03780711c4e387c8d3831f0bda38928d2c0d30e49150635d85408c0f1a7c3034eaf81c6008a5ffc5970ab90dae01180f706d521062c98bfe8dd7160c1ff86ea8c3702e407b427d814a2102097c12f04fa477c8d8427da362186c13e88248c3709048f7827d230a2e7c1bc86bb08da1b2425184a71d5e186c37086e31832273427880d30a1e1f6c41083270c3a44fc2d685de8c37458427791f7172e265c5c3861b234947de36f899f171e034c8d64eaf8a9603ec0e385491d5e1b843719171178e3a9c754843f1d593abe0e38eaf172e2e1c84f84f10a1e186e3ed87d5104246bc30d91f58d9a1572757c6df22e23abc2d48eaca3e70e7c36d51ef84fa293a8f2c01f003603f28f1c5010045477e35d9156a3bb47042db51db8fba201a8ecc3cb077a177a8ebc1e303aa17828d8c265004212328d6d149236230128d3c5b922f5465e0ff85e6a2f71a7c30051758ef60ba28b9ca53071a28e25f3c5910b262f9a8b8c0d301a2234a13ec48d07920f2c13e516f80460b5c8b5c5030d1945a62788311236214328acc5971811455606980d1118509f634e86bb0d1a0d8c36d412f825e05942bf827ca27f44fc37086e3184944fe5ce86df17212c5e58b86df161d15c63708a9087330e648e092a084fb45642ba412f8afe15c42ba867d227e04bc236827d104b209472bc6e10dc62fda412cb7105031b7c5bc427d84821b6c36b83850c8a09f4140861b104a1e542db8b2b0dc62c22140ca570dc629ca13ecbf50dc62dda097c571227e15fc2ba86870cfa0404097827d0afe1ae4140826503aa1b2413c915485031ae42bf920f08fa1b2413c82811cae13a421992950cc545865c2915f8dbe2df286ac1d50bc9293e79f867395221b8452e427da27e09f4236857f020215d4276867d04821b6c36b83850c8a186c40f88250fb21e542db8673149e1b8c8d28986949f25fc0698c048ce72c2c3718b3084fb11b435c857f020215d4276867d0d0e44fc13e461f87ae464213ec2411a3e1b2436d86d704f209f41c2864521aa17941e7850d0fb61f54410878b0c3e19cc2da8353149d4356120861b103e200c3ec915f0dc62a2c86a8c6714d1457e4128795070a09045238353058a0e8451b412f8ae244fc2bf8575020204bc5cfd111173d455633484a10bc9444637092ac973f44445ca412fa28e1a1c33e84ed0afe1ae412086c90db61b5c13e83850caa17845cf86e318162d0c613812f18452e7e58a8b8317362e7c097c2c30d2e16bc0974a9ba5862a6a72bc4c318ce395c205514794c61b8c547513f8afe44f635c8540a2630cbc674512b809a130a889c3f50985444636f8ba2a1fb13a41f9846a8ae305c42b850f1857a319a86ac3d71a3646443048c088ae306e47288570a1771b845b845718d7215fc2b886c904f2397434f90b78cae198a84fc0d101a6232a832c3d719293f7e1c8927c9f53034c28a91bb02f93e367ae85149e7f1b8c36f8a649cbb32f41324e5780320992728c69d0db538fe05c80fe9b5f143c196867505c534e635d8d3899cf02ac6d74ce599ce3392688c3d51a2132be02a8cae85170a941454d178d1242da664c4d9213d32b60188f8c994701547d44c9b88923cfa64bc57f1a2d028605380a098cf18ec6334c41814e332241cc057107120de013883690c315f443048bd898a4192073c37f01cd22ee0548cac9137160464d446f814611ba122c07100ea328c0398245192d217e35c86bb02ea007c35b848d037205523b0c6330ec11d9e0218c4080d718c40354751808a0832035cfdf00d61a96038806f00ea38840d790d486d70ef4291406b9fbe01cc03780710d8621b43b3848f217618f403582731c32059424442738912121c01083c90ea2098a035c6391fbe21b485d82730ece123c03a806f00e643c472c806b09b2196424d8e5d1cb6121c3e183c31036394c1b586cd0bda22f4352831e80d721b43b3848f11763f7c436863d0ece123c03780731cae01c470c863910da1b0c24484870ae2008400f83bd078608347288e531c7e10fc42f846b00d6396c07b85d11bde148c476485f913607a442f50f190da18f43b3848f2193097c01084869fbf21b4878863d0ece123c04a807100ea01cc8648f89030e3f7a878c86d0ece123c31e90e3812622ee00d848691531b14361889d82d621962ba868b230109ce3b3807500de01cc4328639117607a4139876d0f9212741ec83d51152153444e50cb80e201cc1cc50bba176432c87150ef808a024a871c07100ea01cc0dd8f88a19721b431e90bb219601bc03a80710376)))) (q (q (ReplayFast.packedGroup 6 0x469e37091a71725490e35685c50d1948f612f9180a4770b3c562522ba35e477a86ac597180d200e3bd880305ce43542ec521b8b7e07d42f05211825e47d627c857d02e215d28f4c1e9145d43561e780c90a4541562be84f912b701340248522825f04bc4ad88249d7b18e43304d1b8d760b3c351868c8d9b1b3412f4a1989ea2862097c95b025d33d627883d71a3633d44034ebb8c72488a10ac3d322d104be10a812f0c761222422c84518313ade8f48c949a6f034428746cd8b7e4352097c12f0d9a30bc4d64d2d81920b9a617c6bb1a6d28ae026840a93330f644cc87db0a1904be0978b9e8e931b7c51189eb145613c416086950b621d2440a88210fda47d430b412f842a04bc8ec848c825f1b340978a4f01a611b461786e10dbe44fc50381e91d6e0b9c82a82c10d462af2617c6cd025e293c10a846d185e13a489f8be51dea07a4915921107ae2d7a617c17708da1234010801f0036083407f80d3227e2f940f48ebd1d7616a45cb8ef51a592f9691d8a0c953727b4510810711c904be10a812f091123ce350868c8f97033447946cd8912085610a86c30c761f2c3668824893704dc3e3882104ea126c30b82af09b2191433349538a4e37fa366c6cd042a1b0c90d47cb8d761a7472886d7090e188c1e4857506ca1a32193c241064d1b3610a863b0c7a11b4366923d12a618ec3618a9b248630bc3e58be4985f18e461786df1845490e31e926aa47b085431e863b0d9a11b4527923d248649140f483d92146484440388090f921f743c0849923fa492c37086df132d492e8b889cd09ba15444d45245842a18e489f5243842a490c37086df0c762d9a921c63b142d49063718b6aa423034c9088c94a47f0344454523d842a48f436f86e10c7a281a91ec2150c7a283431e923b8dc628ba91cc6a11db136be2e988a99b5e201a366c6c304e622a210ac6cd0afe085490dc171073e15d433e86daa2eb08bc334435ba15e0d6c36d516d8d320b0412991309f530b0434c86f28e6b179c2f084010e69085610a882486c70b0417042158d9a0d8c8b68215135a0dec2bf816b0aea1a1c345918d06de179425581b303510cfe344918c842b1aec1b186cd0afe15a48b6821508fa11b45278b9f0d92034c90d8fa90dbe0cfc27f86a102021acc1af832d0d1a16fc2dc8023172610048d385e7103e079c8ba433f8dbe458419f84ef0d262af428782c10faa1f7c379878124713ea635d86c92436293c069817716be3ea48b0833f09de301456287df0fba0b0434d8781106248e617385ad03ce178290dca4f01a605dc35d86e10dc62f1c90d8fa989fe1a84080815306be152c34680fb038e3ea290dc6e10dc6034c606833f09de1be490d4fa98b722a547d492379d621104754433f969a0cfc2a9421587e613a42ef868907e6130c2ef85e70d0e19ec0228214a2db1b342bf916d246e26b64d683b9132d26b637089aca46f1aec919c37b0d9145b65cf83630d9a293c2bf846d227e3bd4915916d03d2034c2368eb724630b9c160922f958a48a636f8abca2db1aec1a486c9245245b2915c6e10dc628bc0f48d2d8dc61b842d880d324361df44028821192a185c1eb86451a5943261eb85149d6f16c43be88210c2e19144028c9507ae3adc36f8c8316ad415676c82e89d6f1df43bf88050fba325460283d722c215245af4da399a236ea696c66109d22f1a687c68b06e9320e2748660913b22741704c2185820cbc1704be185820cbc0f482e095bb185c3228a098d3a1b5a4ebc49d1a1e17623e5c3d900fa1f2a4ccc5b10f8e208424c8c830c2d1b36366895b873e394244ec32d2369199626c86450cc91b3641290c9113a2824366895393ae1b844ce46cda4460d8c864889d14122b744a9846d12b62f8437089990b6207a41ec90a3090e2004010801b077a206c10690550d9a185a5f0c99f135b1b8c4e6495b935a1b844c7495392b61b844a94add92d21b844af489d8b020dec44e4a0994122e7a518c3c91a5928269118a4f01a643248f7836308da282491586df14621b1c2b5837123020e1415f867f0d120b3c56e807d1b462bcc34a8ed905c61df43bb88210f06469c1898c21041e181256ec6df17c22b6456e85b103d21a543be87770de620142778c9517a20f5c2a48ba69463293c9158a0908da034c0bb8a310dc22da40f4856906c61aec36484870042006c1e480ff041a15d475e835b0da23ada915ca0908da293c50b8a3180fa368c89f4a1796d61b8c5ef4a0986c6432452780d3142e2824363856b23020afc33f8a310dc248a636f8a06946328c41ec8ee91db30cb43594a0986c6293c50b80d302ee48ac3708a0907b23b62774d22905c53b662b486bb0d92121c00d83c9077a03fc2ba8ee906b61b4476c522b86c6285c51883d9090e0f242ba81531f511f2e069849d0f8a1f2c3ec87470a26116c27681530ae9285e50b86e113fd368e0f483d91b4548a66d7877ea447476424351a78b6a191c30b4be597ba1b7c5f24add95ba1b7c56c91a714292b7650b8add234f07a416082e697c32f6436f8be0a1930d8c864513d808a02421b1c379025e44f41b18487003602448d351ff858247fa90ec313187233a2908c80710121e043ee91fda3fa0b9a906c2bd03fe0a4a8fec6750a25320e3228c829b5f1f7428a4da3a146343c24e4363825e0de46d183631049) (q (ReplayFast.packedGroup 6 0x14ae17e8b9115160cbc16084ef0d3605ac94092c1128a1d6406481070b160b8c927852aa37b25241c291bca64732541ea8baca64329c45b38be115b14c3e9878a7298874c1c6214c1998322f7c1938bf697ff11c45ff4253983228bc2d88af9181a094c5485315a62a2dc298fc0c902a64b0298ecbd507aa2eea129c1e9058213d434d825318414c6e5f68a7317d22b7c987931989ea1a6c98bc2c104a54c565c3832716cd1bee5428a5d148229fc47584f50d36041c19986fb0ced32ee1bd869d1976161428d927aa623161416480f324f54c3e50d8b7117c22b7a986c1ab028206a28d0c37b0d3a30cc8d0839f06e14c2e11082389137168444d530985820cc406882e290070b0498384ed10054c1e160869b10294c161ec9020a60706dc08e801d247b0b5c91e51aba3564522980c5871309465607982f88673470c164837b16d62e145d1891f259211c427a858d01e6477c17c87ed06721f948ca8ac4a5932dac5c78ba3064e2de2696c37b230206ac15f8d2c927316442c98938a5830dec0d381b32345496e2d8861884e74b04345827299771aec65d923c84e705ac1bd918124b609ca940c4f92501224e0f488928e671de439946f789ea163437b92c8a5ff28c4246496392c6185a97ec0210a114bee1a182f8a5f30b041988cd68f8711c419f87c309314b5e96b855e983f182460f52e188e2126296ec1e906c54af65b48b5925522e6a95dc1e91a394ad65a7890f13fe2ad41eb927781a20cc493b529185922dcc9488b88a5672da426e8b58a52315f4079816b24f54a2e1a191b4864f11c41ec902122d21f6c0a98821064e4602941d2810b461d6293bc1e91f19492e27a924a98671aec91e9181003a30ca925c58d24964b22931c669046211aa8f8c13d087530ce010850919790cfe8d7881b15b90bf619f82fd24ae498c1bd86bb173e209467985810b3a13c44958471256a30cc0a991530fde20848b483cf25163bbc8d34c33a56a0dec948867f25061aca495cb670dc22f7a20ed1750d650cfe17e833f24c61a7493a8adf0d760dec6798581083a46d40b19282883b0bf4931925725ba29cc1608bed0c722f345fa837b0a924aec5f491f102ce13d434d8d0725650cfe70991b5065a0cfc20e927505fa495c619892b14e22f5495e8ad8a33f0b04668c4f1233d30ce970833f236a49d4941815324c6154c196841d05fa4be493b8a8f12922bdc61982c101a2334297ccaeb150a24fc5dd82c101a20f4c77452838c72495c1bd92830bc24bde11792f389d619a293ec1a724c306a402180fca3e3008493e441da4c60dec0b58581215e10742a989d1a3e246d220ec33f24c6154494092c0867f0dec164841c85fb498c19f882505fa495c19f926113a14bc60688f8c93a31b8c36f8a4f173e21145b5847125522d7c2a49161235a03442a8891e867f4bc417e92750dc6495c931837b14ae2d845bb8ab724c218e41608b6f236a11c419692b516a213740b19283067e17841e781e70932274417052b58c720dec0b192b4a5e30bf48da832d24c249d4371925724c64b849788a6315862e341608cd7068e2472978c32d0dc64ba42a592ed25ce4bbc9548ab3257a2432977c90f156a4af61608cd6a4ef18e493b8471257a4a3a976cabb14b6245494982c125d7034477452e9868e154a973ca5325522952972c69725c713bc67b52e1a36a45d434492e0a2eb18e477985e108c645d2970c37b02c64a4217ed26325c6209497192e10dc61b7c92b8b9f108a2dac95482fd16bd4b8e93192570d3a4b72970c37b059205ac94842738b0209cc2bb52dd86f60b2494881670d760bf496e527788e218e48b483cf24ee177a948c63925214b66322858b1411030e061811ca42348448a442fd86f60b2417e92770c724aec77992d90bc110761a1841ca5b3059c96c52dfa31a0bda17ec0ef04160bf296eccf30c72063c3f882fd0d1a16f40fc52db8d661a842a952d78fda1f64810528182d616041bd9280a5a7162c1c28e50a5a3011c0d552cf89ea16348ca4add88e2454c2b086710b162b72965c3470d654b1e33f86b29b4703446d152c383ce0f3c2f352818d16141c91e801925014b061bd816b24b61d628f8c14d23e130ce2a48c33178949862c09260a57b0f3c8b452bb8c724ad6948833f05aa0b5c68352b3867e177c0a985ad2356454a958c5b90bc54abe1608314a55b18e479b52ab8c72179a954c4f107a61374238850d254f1264951c7c70fb5157e278855ea537024c0d55297803200842035295808208e2949cb5507a62d92948d283231a1782947c2050bcd4a2e5ef83d3178d49de2df85bd24ed4a1e2cf889aa5071a242df923ca50303f493d527d803a14249324a89a4e60db2541d27d15121634541527d8b26164453e527b86f64a8c1b75279a4e60dba93bc37b24e6008c0b3923ca4eb0dec0b19254a4e70b5416b8022a4df12342605269a4d2240419a8abca4db06ec92d5269865e0cc448b52658d760b542df868ca4c71614930c37b0d7633ca19fc5df067e179a92ec4330c09496e0e091a2a4af18fc6174bff89ea2ffa92ac2cf073a0dba929c3cb0bbd41fe35d802305aa41fa927c7790fc5492e3f687e5232949161de848aa4231f943f6436b8c7a1502097c12f24220dac24448418b2221021b5c63b0b0630bc2468021003e006c1e4854f06d5) (ReplayFast.packedGroup 6 0x347a19cc69b19ed0c9e1bd839f06dd0c8e666851286271a6c160883085fb034495d427385820cc46d1425386461514129827305fa1aec1bd8b9126022f6461183231136304c2388549178244fc244927515e62fc420284f107a60c4c545832f05824374669834712890c8e129827305fa1aec1bd930117b244fc93a8af3180e0c8c2c2831315160c9c6098759070a153c27a82c105fa2e44197869b1846251408383150f0a1de43f582e3263e454a193c25305fa44fc430832384a609cc17e8c070d760dec5c8930117b244fc93a8af318462fc41918c13091211c41898a8b065e0b046d189450aa22f0420283d3068e4372191c25304e60bf46038bf1227e49d4579837b02d6160418989d10a550c4e12982fd251644fa139c2fd04a60dec35d86e326020c4c17e8253227e49d43718abf04e6297c16086bb06f64c045b48b9b0d3a2dfc1918b8908e216348a491ab0fda16b42da87e5173214a432a8c8a86471b8c12982fd227e2dfc43082fd0dc6094c1398a5f0d760dec980913f24ea2afc5b9832317124be495e855112310c8e17e82530dc62dcc13986bb06f64c045b4913f02d616049418551261a4acc5ac807707a64644951849e84e71aec1bd825305fa1b8c98082730627226c2a2854917124af45b9427384a60bf437191c3123244fc93a8abf16fe1a6c08382730a164c4494881530ded09ce17e8253227e49d43718abf238624645bf81070d360dec16486bb26021a745b984ef04e62e24619858d02a646da129cef5067249b4191892b173e094c44d859d08e2200c52782fd0a8a209418981e90e922f92191c2531136200c936833905fa49d42448545064628b45ca911117e90c8e2a285b106460cfc19389e11446421c50d89eb08e213c419782c10a92101486e834711c203443368cf6864f151419f8323064e07a42a483ab093620243c08313261d126e85193228757477c57543278a8a0cfc1bd8a8514e613c423883d90a92101453491270a961824193916913322a3416b81530d861e240d9927c867f28549908bcd14e215240f4877d14c6201464a4323940e2d9c52e8b71170e07a4189c3d9214630644034253900649b419c831304e62e7c495859d08e23bd42ce825318861b8427a8b7c862749b444e8803067249d42a68313145a2e545ee8c0b151e2bdc5e2869b065e07a416083d518421df43bb88050f063c243048c270a9e46f43c44313913a49b435d837b0b0a1b242a69275100601ac19c85b123423adc56c833f13c2288c50f89eb14220cbc16084710eb21a6c27a83d5102a20cc1c286f30f8a207c3c28801093a126430e86170626325433780a709b60a8c0e68322867f0ce4936880324ea16c48d08ad9113a16142a683ab15d62904565847103d20f5464a89d71002202403b881b067e1e0430e8153048234b21d5c33924da200c93a85b123422b6444e837b0a9a3adc8da832d0eb20e148ef84710df607a4610877d0ef2208424d87a10c3a09ac1d546fb867249b440192750b62468456c847106f622742a78759070a4c0c24482fd0d761a742a68a7f14d223ac37d83d5020e0afc7a48f5b19760f04204815300821f0c2288d64a3bf2a1498e81e918422f466768c9495b328549908bd115b22f5498c8a709d6f16c45038b6714ba2df455e8b57247607a434d84f505820f5475b51a190c22276401926d06720dec44e8273173e2094495859d09e211c462182cf064d310e2d88a4f0b3a094c3708b7d157a165c621425384a62e5a44ec80324da0ce493a889d145a2e545fa827322232f745478af7182e0f640f48c210efe30663ee9020913b49b419c8c19113a288c8d08a14913b0ce440192750b62306498d926d2222468444e8aeaa3430dec60c8803067249d42d8875923424c6a44ecbfd113a2a12888cbd115b222745384c1990064b02531c3d9249d22760f4889c90070b241bd91df1006298c945911094c7200c37082c924da0ce41bd8a6325163062927c3d7174d200e164837b23be0ce49368b9505920dec4019314913b0b042d884ef0d3619dc3c0889ca457476c64a51df81e64bea531c37b100705ac92743398dbe1b8c5318585245649dc1398b8f16d62e7c23883390a8a1b7c3718a0d14ca07a45cf85b122c2477c3f688031dea2b1219ccb8f0a8a0ce293bc37b073e1d628d5c69b09ea46aa91dcb65157628145c68a5b16aa07a42d882c107aa1764404878105c2153c198891490c3168c430522b94c616141bd86bb1309298e37186df24da4a0496f932514c62e3c5b58a65173e283495483d908e216c40f48b5f0bb21524915880094c7384c99292df250249b437186df06f6298c5c78a65123e4b2497c923a94c74c9496f92810dc649d493b8ac3123a298c97c8b8ca4ef49d499292df250249b437192770a924bb497392b52552243497c8ab2a5db2aec48a8a5b06624bb293bd28124da4b7c992927524ee0dec3ac86e3236a0cb497791a1864e0d948d052efa5de295293bc6e316ca2aec502891514b60f6493b5325a5be49b437186df06f60b2494592c8a5bf49b41395281a4da1b8c4128b7716c2280493a8ab72502295c0f482c125be2dbc44e84710efa1ddc40291af192a45241ea8b6d0a922d4296fd281104a4b061bd816b0b0227449415281a5162092936c37b0d764c02927c2c906864b7a3acd26d1ca1))) (q (ReplayFast.packedGroup 6 0x252a1acc24906b14e1e329936ca70b0e040cf53838a6e2bfa1e4c3c90ada12329c0c0bb00454dfe15c937d837615ca680c6451a0130ee00c8c3aa6f70f648d4537983fe4dde32085e0a6eb1a9c2d286da9ac701446b142a78d821af414982a69ac7014c02b8d62a6e7008400c837b15114dc627c934ca6df1ae42be86c8a6db28240e091b8a1fb0fcc87e82310bcd4dae01d8092a6d3454c1de8154a353464427791a8a6cf38bc0bc8f6aa30709bc0529182a6cb18fc2f351438b0a148a0a4c6510291433e86785f120d51cee2f882a90e7544d65d08b1307222b0284ac0a300c5424e33a852c9edf3dbc84991330be6450a7b7cf6f211217b484a4f6f8be217bc89a4e339ede05e4719536382f23dda9b0c39119854d7e3af8a28a6bb02d4085535b816a05729acc5551a794d5e65e825c84ab17c412a445788ae4bd29aac3b3099a109a9a9c02700c14d3e00b934ea6a30b141aa4e1980e601c470c4a0b8546282a9a7c01f08114136010801f05b20f02818d03120de0c348675031860e0c1483e49a9935217c482685d121f526a681885d120f5268e4d489a50b22268a994c03d01f9403608e801700d935c61e1843a907f17bc6b8875b1032182a306c5f10c1a109a16fc2df084e0034009883e936b26d42bc8a750bc5328e31993289417328c80649ff940a27fc505934d89020ae29a5c0b702394d260698ce8a68f02a46238062a68b13142705343809a083250aca150dc627fa4dcc34304064b1c17b86c513714d06166802301ba0be22e1c5c3086218124dac687136a15e299fc6b91ca94cf635b8716a677177c69684a11a5d4ce62e08602937326e43595337890615ca92dc5b1100a208492d85d4a66b01348d540bfa4f202fc01146ad8d2a1ab2999c5f30bde43a2639c05118e54cc6248905ca65f13341d98424a65b098412e81e30c514cae23484ea9fdb3fb47f385271e0d4ca62dd862aa64f194c33153258ca618aa840c57d2101336e66d8ce8a64702a40315321a33a05f22fbc67f0cfa15d4363836e842308442fb531f86f60dba98ec3f71de53ca618283031e514c6e27f859f0a854c660908d8ca62f0afc379525ba4b6079c1208292a62b024414c46378d120caa1dbc637076d25ee0e5897b2121339e2638ce6a62318e4947530f8c4e46c293ac641232d1f0631f87c0995b02946564c978c6a325a0b4c58102d149c63209274a36f0ddc8db427d80ae09f2082c0530209488614e9270821b015408644bd80a6488225dc4bd0d8612ea986c30321214c0e226802d00c14bee15e81fb047d4bbe01e806ca5db0df40fd82f6867f0cfc3c452e78bbe486c68352df81a64a7a964d20718dd4b068e4919d253d4af60d986daa37713c4066850f2376472295dc67d0cfe031a95ac63908024a3a959c5bd07de177a957c5e70bc216f420352a98c72100c94752a38642088c2f086890cf60c9294cc06d04754a460a68ad704754a0e0d181b702a117f62fe868ca503051c0a2823c91eb0e2447a4d2f8c7216ec4fa8d2ea4ef06ec2bc41f9a4e616140fc8022a4eb16fc0fb85e0a4af06b40d480b918e9493e02580fca4771a04364522b8366068a8f3c5bf1489477e011816724f1082e53990211509038610580e09aff09241384a139d3235fa414c9310c310cee509833b1051475e2448154a3870fbc27d8522a2d71aac8b54a458c7217824f2c1bb03820dba4c1c38d07122792153ca1302aa0a9c4c14865870e29120b4c16910c946f6124835293f301342ef433ba3ce0cec13589f8814300cc05051b785920be28d5c3bd0045122e24585bd077a179266bc2c319ad4686058810a854f1adc13082a6a2d300840dc915392ce0552888c3c90909226e34586891135428e2788cf681c30dfc07041a782c2069c0d880c6a10f16ec31c862f03aa34b2834c30d08e922762c0850702d22272621c487151d1ab66108c39188507e6071816724f503860fc82cd01c10b4e35682d30d19038607082f89eb70e2454f4f4b8c7234b41314eb7a2763b248a24d65888a11446d645398a6214e40eb4d618bc21a2417b4d2f8c7216ec31791d71a5b09743174cd381c2008a166c2cb059a008a169c2d105a528a60239298944328bc514858d14410b4e16980229833195c3334be797ce306265dcb850b1a2e3a64acac30c8e2b02645c4f50b2e471a552c389071a2a92621c38d065e4aba485c387121530ce48f80d116f130665f4859717d924e649c893f0b2e24ea5f2c94317b3163449e4bd19fda0e948034b8796120e4455b46af8b0205942bc411b82361aba05dc0bb017a1a325b4c6370d6e1b2256cc1b5034d2a3e2c0857294330b0c1608aa893af4c0436485810909219628385748ac328dc1c88a4686e30e0412c856102d6160443281c106e1158692b85bb0c6e09643178485077a07fc2f2436582a60d942b0858b114527467a58d61088e3d1a4cccb531566041c486489d890e15e244dc3cd24e521861dd8436903716c430b4803847a327411b47e58582224a3e2c49f05ed1f0e2808d2f07991e8627884ef16f51d6691590208e931a6c98b8be0864f058c19346fb89e2286237bcbd105c119b627d925c8b8b1aac346852b8b8641a210ec5c5043a1812294c597143d136e1f58522893f07cc1008022893b0b0434a8814893718ec26143ab87b222a4851433f8382) (q (ReplayFast.packedGroup 6 0x1a7c328933885fb004421242f1865a3ca467c42eb919e26dc068896484fb23d447b4143a70e3a6435b863105e24eb49b886c90c0e154c13e85391cfe30cc33191e90ca2127417e81b50a6e14ec29886b302860a5c31282590d1a3bd40e0823305d6079c19682d9272e005c0ff840b0c6d050e74c93ad0d660d0c31893871d321adc17893ad26e21b2430385530a7630cc33191e904fa070477a853903ce194424e82fd036a14dc359832d0466050c9a1863781f618dc4ac87ca8c6f3ac47528ea71d3a3aa47468d51089e0c342f88ace82874e1c74c86b70c620bc49d686b304fa4dc436486070aa614ec298823305fa03ec29c81e71cfe12740da85370a4a0cb42e685bb1966081499d868d2616050c1a483690c6e25643e58de91d523544634c4491b411f2e8b887cb12d12566318935e8c6f36347588f771c7a31a478b427d9d324e1c35b863105e21b2427581bb275a30cc33191e926e2181c2a985310a76070473f8299094618dc257848f2162194424e82fd036a14dc29286b31fbe01b49778343004a09f44ac8fb51f663ee47b18e291e023eec7db80a5099a1c6a4acd3a5227e18242e8895912df38cc753427d9f823ac47f789ff1c7a406c7ea827d12dd3f7e74c8631275a30cc33191e9047139fe25984ea98671adc3188e9905e21b2432e84eb094618a431686890b9227945abc2bd04b927fe78b8e7f1fa91c863718af88c0f4e842bf84ea893b4e1c9b8882485fb4c0427542f1a6e24e1c412872127624ebc74c93710d660d1c2a985370c0e0d0c0da82f1065a13642c5938705fa1272390d3af1d324dc435983470aa614c431886b7216216ec6598205243607fc346933b22de0d741de862e893b44fc24e8721149e1b8c619472192960344548449d893a1fec2d58c29178e19d63048eb0893b1de43eb850f0a2a19d41eb82e314dd0bf69d78e9926e21acc1a385530a620d0c77a81b505e20cb4363858b0c620bf438c932b046a35641198cb3091e198c64b84c108da06ec31381a305221b8424e45cf89e21c842ae449d8c262d5c7ef849d13fe07a452d449d89e215743f687d920420f5c2e78ab3093a294a7efcabf17124d8452f46078ca2170430342fda75e1acc1a38343065a4e1c7ef822f057a42c49d286e10dbe0bf29b0d2f912310bf6503891714ba0bf45c84fdfa75e3a649b886b3068e154c1a18ef5276206d4178832d0c621adc11c81c103ce14e47ef837b26bf1b845abc6df122e29744cb8b57019a3e341e783d719662e427efc1e7065a1b1c35b8fdf02a64d7c1c0875f0dc21b7c55e8b0f26c2265a9afc6c70d6e0e0c0d1935f19661d427efc6e11fbd4ece1c4838d15513f7e36f8abd14ba3f7c58753b1a75e1acc31891e925d308a433151e98d664dc435b865123d214c497451e9a396347677a822085e33bd49d786b3028e0bc49b880fb06f61adc68e804b249e413405d85bb081534763188cb3275e1acc0a3937105e203ec1bd838101920cb49c391e9009234728f4c63119664ebc359814726e20bc407d837b07020324196938701fa00741068d1da74a4ec49d98825227e293c37091e91a394ece1d18b9116e229745cb8abd140e2c3c1eb81e90722412a9d8c825227e293c36f86e31a3a07a450653afa75a3a627adc38d1eb52cb65708b2d070e2de2599cb3315d20e1c5c253719d324e1c2a285a709d606ec9b853ad8cfa45dc27593a983764d329d1d3a316bd18de31b86310d6e1a3468d82d11a594e6e49386e112193a669cd93a894273a645098d51024635729d4d387274b4e945af86e3178d4e9637093a38dbe2d5a9cdc6310cd24e1c9d2939b00824e8c036539b8c6219843288c51273606d49d493ab889211146c453a98c6219843288c51273606d49d484471b194ea60da9028a74f111c21f8dcca74b18c4330865118a24e6c0da93a5205210fc80953a588821114807539ba73606d480d53a3a74206ec9d3539b8c6219a49c381b5273606ec9d293a127464e9e11890b1046a1acc33e854f269a10129d2c06d00824e8e80b844b20154e862a585a6a73706d49cd8d84a73f27d4202539da596154a9cdc1b508a2405a985c4a70aca34f295fc0190042102a8abcddf089244da670c5b519c142d6956930a9f071be41734f6989e20334287496388e2258c2ae4c838c76320a75ac26d04d63ad2793c64322ad38b61a18cfa9baf19fc34486009b43009c308909510321c1a6c8c4491f05363e7508e2d02f23da26a4ce291ec605e474d4d478be2375a6a2c1791c5520e67938ea88857351c2158d4504d23522215c26b04da3642126c5b90d3e181495f8f36849719fc85a421b9bd617446fb41058a42102a03dc54d081901e605a83b3099a149c2ac821b107210ac3d787b3240e1efc8bc8d3502ba11dc085824b049a01e403d81049a8f351c6c7826f1b414e6627f857a8e6b18fc39a50fd8b7216f431f854918ce10ec87e53978042007c16c53958c7e177a983c63d0d913e8627a8471260e207c30b47c18b060ff47d087c0a6ff14149bf52cd837246020fbc5bf03ee1f0247ec37d03f60a4a473c59f11c511be966846e9183239c47e80d311814e4e37e9215234125be51c80d312dd4e4619f8946a71f0a742cd538d975a034c4d2538ba4021e929c4c5af1f514c0e055930297cb04bc2b944218052108249cc93917ca) (ReplayFast.packedGroup 6 0x37fa033c4cf054237ea006c00d1bd2086c0d881af036a06cc6a08de51bce37fc6fa8395024a01c47018df3045208947008df11bd602a414f802b00ce37f410f8c7309a6133c6fc8dfb0bfe0a8622e8a94843f113c2248df71bf217fc8b2406788a21cba02fc4a109d5003659b9215001a37c4114838b1be637d46f481b105421e7a006c00d015223d2006c429001a37cc116838b1bea0a7c6a0805f0e0a487c25e8dff250a014410f82251bd62cdc121921500ce380c6f481af056a31ac1598faf04d237e48a88dee87172cdc90a821f037a06e45a38de518d637e4033810b1c06182c63842b5836206bc0d9879f1bca379c6358df507160e1c085807102be1654924400d801a0e94413400d801a1dcc9428ada801b0cb4157821f056a00346fc823f03a631c493f8e02801b0ad46a0805f250a014459b9215043e2d1c6fa829f16ae414c70085e9097a37fc2699249001a1c525abc32d055e08fa5a3c1bd037207046f28c6b1f5e37fa59bc6fd15b7017c47ac2b51a81017e70088f51be2088c6f5802b00be01946f48449036237e46f285ff00ce380a47ac21f0152056494691d11bee11246f58df920a617fc1478e030a7e019c6f2421f843e0ad46a08b37044637c470080a911ea1bf40ac928d1bee11442248adb1bf92cde15a8d41043e37ac0158e0100be23d437e405f80be0194055844f089237f46fb8adba2ca37e247ac301242a1e7c6f447f98cba380a3cfc1b1035e379459b8de68e6f1144055872f899231ca327c1bb0db512f60da8de8872b0c1470084bd1bda0aac2f783951bca37a40da81b31bfe37d4369830d04321d6c3cf864e897b019c214cde5072b06c46f4430589aa135c26584d11bf237fc6fe8dfb08ba4e0a145c5270851019e3cc82b500ce01c41ca40679a8237d41568067024a37cc6f48229044a06d46f88e011bd637fc054802b09ae1b4c6988c730ff2112422784510c9e37e46fb8dfd0bd24592033cd411bea0ab46f481af036a379c6ff84d700ce00ac6f58223097a02a46f84067836a37fc36984d7035e31ac6f382ad00a647540548df1045237cc18280670e5e1cdc1458ccf1bde0d240ed8b56897b02d403884bd19560c140158c5e904f37d43ccc1b31bd11cee0558c728c171cec2ff860a8e771494010843b0c17182c6fc43978bfe10ea190c4c5076211e215ac21b1bd10a861828de484372b5c1cb8217044e37ac6fb8039056a37e41d78e010882086c1508dfd036a37fc2698527084a11a43d787a707be0c2e24784ea856b06c46f28217036637d4116822b1be637c4182830a842f38046f6814b15ae06d46ff82171bf2118415a8c5b193a37bc00d80251bd6086c0e78435086617a429f8f551bca1d4c3a581ed04d237c411a8df3060e0c8210bc217072f06c46f242179bda38042f88ad71bee11041d781b51bfe134c21387b523c21ecc8bc8217061a0e5a10bc217001e139a150c2a111e90c8656b823125620c841cbc1b31be90c8656b82311c02086c6fb832d02060e1439d8df908c20e5c62d8525003608ac57f915b064212ec6198ada8e77380456b8df709a60ebc220873b168d0e5e1188deb104e1cbc11591e1212237b2185c29f074a0e5c6a080a9024a0c2a1cbc3a5053e0abc1968461029606d456b8c9d00da37fc6fb8deb003634743cc83970da610d470185ff046d347623092270f52209c2928aff22b637ec6fe8e0107624cc2413cd33072b209c6f342b5836637d40d882a9035e37946f3830d1a3a1cbc39b921f23c23dec6f5823303aa37cc1188df1074a0e541a4825d04ce0ad268ecd330a4a11848208c5a98bf37cc1128dea8e2b1124213871525192afe8f6821892a70f0462f460d80563212305c1c112a50a861d78abf098e0a8421281b11bca06d44a942a18ba200e41d787af0f4e417424787b70e0e1ed440b8abf190a35043068df10542182a642c0ab00c50a8692384c700ae02b415081b324920a7c6fa460d95ae37dc1d78abf098e08c410d860d168f08ac6f64b118be2166a55fc447087e350447acad71bed15ae3138487091200842b5826506d6097a150c0711bce01d46fd80731bde0a842f88e031bda189c90784891a4e15ac1b54827835e37a23ffc09b09c1107e2508a74801715bc8c240038bde23d4001800b083d0a8615080ad0bda111426387ff0fa2209c27286df0c9d1ffe2f684450ffe183a3bac77525392ab61438a2892ab17fc4aa8abf087635c45564abf8a9225542ff8a95086a2ab601083c7044232141d0865691fb18f415e88fc955744d45a58387160127ee57e8b9d070e2d1a4f7c9ef157e0e4458849ef871a0e2455549eda26a0e341c48aac8a7b14f4299868c9307260c4f389ef072228324c1c98313da0e1c4fd490b84fa242c48f49dda0a608fa13ec27d120526de55e8391161d25562ff89b71ae2152454a495192a209b41348e0a92a3381c1358f1a91ab1f2c49b48bf917e23544aa80d112a1235606580cd13b922fe46d88bf01a62352239c58108e526de4db85ff0876008468e4e7fa6ce3a8a714cd831fe604947864c6399263b9a619cc331de212546fe4c33892e12446fd49b78bfe26dc3188acfa6ea195a53cc0ab18c625624dbc5ff26ea195c31783c70a9210d24b2c04b01fd2566248934491eb0aac59746378372031a303c111018d14e653c84e0893b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25927dac39112d93ece52d88e92376295a7bdc43d00c53d8e1968e459c8a46fa528d321253d21964328a509e93031c2954f31870e4d42796c389070e25f24fdc6c70d4227ec2cf845f215d346636f8b6a93f71a841c0837d06f21b142a485450d660cb44fd8825149e4e9468c89ad0e1e2c5e58b86e10dc62d1268cc3cf07ae344c89f49fb8a921a8436389fb0b423462794ceb126323c5a78ccf191e3b247c78dc6df122d3c6637186e112953c561eb870e9e0316ec9bc4eff865e4d22152c2a9054a418a77bcccd05cd3bc668c89fb8a7606dc08049ef93de27ea773c65311cd03ae63b857881bf037c07580228517134c1454eaf888a4e9a74cc47d26fd0a9e35d82a69d27133478e432189220c82306c4510c190a8626382a0849f051412744db8b06136a19dd2050675399e05193529cb7009c84a45c38d56170a723c6312649163e2be858e9c3311a44ac4cb38c6632ca0a4c63102910d960378e1886bf0d7c1b2471f80ae1c7a705c37b23bd34b63188d2c93af3bfc4eb4e0780a6411a625c0a518952efe320920c85a30b4492143c587760f142914bb5976a2efc2c98bba990f01248e24c3d824a0c1c61e809b190d380e2b7848c9c03189c8c54c49814a3122217c6d3085d37fe77b90e49bfb19ec3448681166d37ee07880e30a5537e631e93849bef0ccc1c38cca9beb1a842cf8e51037a3462375c63f07fa4acc77986870b7e450c3758eae9bb71a7c6ed82251e6d37ce1c0930699970b1466e461f9996187a6f8c3d9199647da6f7c3fd1ddd332e66587da9bdb16bc30485f49a0b0f6427780cd1a0937ae06985149bd3034c0be4de79d3212b26f2c06f00a2028c7984dc98b4211ca18ec37b267d086631e82bd243607fc9bc90b10bce1a2433d8719216a08fc11c831d04321b6a6cdc29905220de4132421983760864149829107022c926b3c6c706863506359867f05f10fce1f98ef29a67065c0e34c5f8a423182082c04b0209254662f89511c1134c69cb813c9a3b041c0944a0b839e282a667c9fd0dc6284265bc4c709c132be2fe8687269932ae2338404992f032c0688990992716bc34b867684ef16ec2fe863f04ee325c022827f011d31de9be817498d737242498dc698cb33f47a44c61809647942054c5f80ee254478c826f1e59316e09e843294ef006400e80f891df007401092970e6a102a175c2eb14ee033406988ee94ef24cc0658a7698a7034c7c64ba5898615fc24684ba96bf0e1c1c88b5e96af0aa439d44cf899e31da3c8c0bd23c50d4e30c879106a52d1e2ef8cb30b7a49ba399c043012104a6065833102521ccc6744b37827a10da597cef515f12b6e2c684f52422471a567c2cd22a61a3253ccaa5157126d6010825c92b3051497747898b4e07043c4490b8b06261247ac63121620134659483d8ca61b62413c6b7196d1fe6973921b0b32341c94745d387b2174a3cfc3ff2069175e67685d68f37130c25f83bd09191e6600f801b01ed1d3e06680d112c116562ca8e671c8e09a472d473f8e7e3a4c79c81271acd1cfe39f8d5b024a3b4a39fc123024236c2397cc010b26305238dcffb1e2a04946c543258cfa1a2c192471580de0a6c13592348e1f034c305ce450a29180e85889b48bff0af433145fd890233122fcc023229e0fac8a1419f86f61aec0cf45e58c8207fc79b44778956491213ec27d12160e341c8890486a302c4186897a849f00f41a840098992029c249855902ba1cfc909824f0e1e11dc00480808b2b1654850826d20891656137826b207d12f60dc922a885312948714395805a11346424305805a0c121c5c44719090c162268a7885bf072c0158c8503da1d3c38242b588962562159c4c7087e319213bc5bb0bc9087e313826484371234243857f0ae908661328d9b04bd085e2fc85fc821b366c6938374801f1b5c006c67b0c51000e47a8003001e37f42288e008007003c6fe80030992086a001cde9001e37f40868003001a37b410b81af036635046f38df500e20aa4597410d815623d2001c5e9043e37e40018d4108c2043208ac1d504ee097a086c21f1bf2003c6fe800d1bda10d421c8a9500360eec1e285251bf612ec03680751926047c08a8de5021a37d40dc81c11bce15ec6ff85591749000e2f4821f1bf208640018435152a0eec6fd8df700ea0aca10cc00d043237b2001c5e9043e37e40068ded08b238046fb8003005a380c639807300ea01c46f78dfb1bce35c431381b9159d0ace0168c72843f087c21442a1887e326210fcde9001e37f4263800d1bda085c0d781b5036635046f38dff1bea02ac293871a80cf0c34848400f91ea380400780a91be20e543fc400f80ce00346f6800f1bf217c422482df04330aa4413400f801a37b403382191bf601d422e87991bea32bc944842905520c3441e82130bd2003c3cd84388433117410c40038556000a10cc3c3001a37b425e8c53152a2bfc8bf85e900be37dc016844f00c61bf49048f551bde08648c28cb909fe05c472e42198b82189c3014067897a37fc2678dfb00ce10f4227821880cf0c14701809d097a37fc2698df900ce1bf42678dfb00c600b422e821980be37da033d2090486027c0068ded00ce17a47aa859b043237bc0e4800f043e37941868826843f06dc0df8de71bfe133c6fd83c30c4e0994246834918c1019e033821b897a) (ReplayFast.packedGroup 6 0x2b441aa8bab16322ebc5a8833f17621bbc4d0928b14ce2b1c0ab83a912da13d40658ba90a96248a377c63b0d6a39847938a67141e2b1c5f087770f164534124938717650d5677a8ccf25163bdc19f8b210d3a13c43a38b5914a62d6c559898d01a60b0c2d7869902ae1bbc1aa92d31a451d1e27889a72122055c3a38f310f1e1dec1d48eff14d90ea62d783a88e8f1d1c51c49a7934e29ac84d8acd02ae25b2848c6e313493ece3718bc287530b1434c83a91e61333e568863b0d6a39847938ef71f3e2c848488ccf03d2384c1618d371ed32434371892499271e046494ef7960a1b8c58f4d3789e2034477b8d368ec7055c7b4876326a12b465688b4f0dc62e9a5e4c653224e20f2568cad1163b2c745a84ac79dea2b1a58ec6e317592b467cf9387163a2b44590d0a116a92b461ec855d15a20cfc5e44ad189e22c8477a8ad0964316bc1628fb2963b2c742ae8b209f3f3e7c5ac5127838228227cfc6e3178132c665891c11c8d003e3188653001e18a40e0867b10791c5e0e086d68abb11c41ec84f120421f6c3ea8821235e206c96c855c8803007497e435da25a449c2ac8f9e84ef0d7433e827686bb05c49a642778c6610042dd871706ba09da200c37b1ca90d762fe840104b60d7479951c79c224cdc011482f86f620ba06ec0dd0f891c5e2bf8716a38b0f645a851c18b8e1212778c631264d352e3538ef082cf059c6684cd381de334a666c08d0b0e30d40d781aa98d731ac6a542e5999a0b928cbc1251b1935861d783dc840f081c3208d6085cb0b041725171a2f2339a8b2c82704a5187e1eb85af0c3d45462d792e284eb01f413a48478afa211a89cc555090944d62f88eb0a25f024c0d1503187020a4a321c381011a190c14c4f3d81e60dfc8a1868b05f13c968188f3d06063c927f4c04b25a133266648de11fd244e27c7c6df13153dfe7c78f7f060e3bf2757d3570c5d33266648eaf1ba9448616282c3148143e60df81bd1ca13e6e31f8f9aa1c74b4c29743a187424dd206ac39f01a940ee81d85870d8a130a7dbce3902f23ab24e1c9c3137e165c4e64a8395063edc5424e5fa1c639c40568e5ea1c7029405390bea1ab04e480650459bd6034c77b42b3892e00cc21f83af05664e2c1ef4e839d0644bc24a9120a08302b47f34e2180de01d4710456d8ada444281fd14f0a4540b678380a51c093d5e31e86629e9313d45b74f338d721a34708c5070a0a008a67ec6871e91319667e8c651c22125c7ab4f2da05a406c2f98fd49d9b106c41c4d5f828e148407d4251839e0a8c1284d559abe36a40918d549abf04840928ecc988f3a3c79981271abd2bd60318e5b0052000a15ac0ad05692b9603887bc81530a740548001268d05660548c4702b1262e5658af508362b924b5c96b1e5a262a7dbca910b2e29fa7b1d0d518493c562c8858d17713ad6097858e9c8b014c02a8f2a9b5f00f49c04cd181b6068a59dd0f9266641da528c92d127a4dec4a64a479d6a000a4fdc3a321a5202e039806f1ca5201e0518e348f773a4c59d932e8413190410492711a0d1c3e1ec88a90ba512e625f904f097117fe36285fe8ccb182420d86970d8a2004403880b0f7637b4332845284330864371870e932b032c19a92c08e1f27ec1c0837906fa15143508219148e26544e18bed166a15245dd870f0a9624fa387c3351e2a1c3c60949958a8a26542a589871656034c0e380fb12120cd4751833d143233424cac995136629442a588cb066a3912528c54b213d26560ab899514a2032c89a4a518a9624bc19a8a50932b3edc2a588d59dea49a23a3c0d30bcb3d8c359421993f60e0452385e5043226545c5854516de1d1c5c488d50a922d5246ac5af01a618241eb8dae8e8f08644fd8379070215145b786a1161a2654523870fa4ea0f3c359832d0e1d19d615e81ff2162235210cc74706fa0e042f285450a922d445238b7520821b14412903f057a152c33481c701f6086433a8b72a07f032c8b84747948e0e041bc874712fe48e4722854b22a91d1e06991bf0fbe1d1c8e4854b120a4be477a8a9c9f671a6467b4a4793f60df41c083790a8a152c52386e3149a258481f8a84948f257c7d98a468f371b1c362879a91ab0e0436281ff232e103c93888d492db44c48e08f308bcb438c822896d0bca45448b280d3019615148b8c54b122145462f2896d21c641148a891658d561acc19692c0a2a325b482280d30196151437191358a9624ba871c379067e2c5a822c37d06f2411452686e3148d424653486e314a541164b689fb06fa41142a2854b1f6541161be896d0bca152c2a286e3207f23ac8dd8a728bcb15244b686ab13f60df41bc85e50a8a1acc196903f208a42443718b34a123424484a8f1521431b8c5dd50958dc6304a848c6e317d940fe1be8379161a296c5aa903f1e2a2dba823c6e3127d41163718a8492db27ec1c0896d19af265437189c292db3bd41bc837d070225b42a586e3130e258493488cb0a8a335c4d9496d9dea152c4b6895f11864be4820c545132140fe2f28b88995b32b4916924c96473d6c5914fdfa6c638f253dd15d0c5126ee0ff82bd255649c4858840f11ab2c946cd42098412177a3e5c7cb11aa26ec0658a7a9f77006c9374fb782ae4b7c8ce8de88413166410485e692d73cb44b54fb583e207f40114f2d9e5a3ed44cf4965a31e)) (q (ReplayFast.packedGroup 6 0x1f06768843f1b5504160258105003e03e23d5c6b90f5507de3e083fd0b0618fc8e1926f008a40fc0fb808e85a7315c29582d2a2df0354537516da722252a47ed2ed11fa0b2c1324e5587aa47123d5c6411ca90d061a0820303b1026604c81ec8f431e843d5516787fa211a8b2cd4d1e6d45561298b2a992f455464b891081e303c40718598a2b32d842388b6ea25f18e48b34649836e4d2c0d8912e842316d43248210a29b088494c41a7823a03040d3513d87fa4d9206ec2c901b9181e16b860686570e6c1954ccd8702333239acc6b0e6933ae1988cea905f1604417413f827e34ca74cc57f1d31227600f889c98d716f46354e2180e2388226dc4fb09b544b60a081990a3e03ea893c29d23052d5e0158b5686a301541a8497b8d7645ba1b4c05512f50d7e1b4835e8e2b029438a407980ea01e287ed0fd07e52d1e36f91a684ab112412a49d78c7e2d1a477c01911dd03be4b389d681c3038407750dda21a37042219102a1271a2c27e84fb093e0bea7a4c5010a85332e1c88cca8f8b041c8498cdc8f573d245b643e186820b341f04359858a0d621f0d341003a1f1206ec34106ee03748db4015802a1eac1f050a188d208f22b1c6bb0ac5426e14e934688f7088400c847a9eaf0af47ab50918746071c0e14bb18c7a47e2420c84117613ece34386890cf6031c7cfc1bf037a1b6a471c5a511c52eee0b88bba9f0705c42bc4d2589d234927b1c01903e24c52103c37d040d2aae1bc801f002e05b493c49ed93da2aaa4eec9dd04793d7616b839f02da0dd274ec5070b4605bc2bd4d4b907217c46a2ce9d1a8a3d925d2c4e90c7612ec5d2846b08fa4612559c39f26e90fde2c2931d07ee2acc3438d4b0b311cbe397859122b10f9e0b9923c81e703cc1bf8f3d05f20fe41f382cc9eb703bc10081f31eb503be1bf846505fe03bc1664f5b86fe334c16682f89e631b7c48f4d2587ca10b423544d79a4a23ea217c4d7085d39ae164837703b239ac164837703b2462c1b64ef78036023a737c3d916d536461c086411cdd336631e8d90937718f44dd429399b20a4a773c0d31dd139be3218299010e4aba6c8c2bd25e5326e6c88c9b1b8a112c6e84d659aca36c422490e48c0f05b43034e6b83724632730ce1102de0ae2691c6df15952efe2ee8d228ceb19d45df4deba3a649ba6f4c3fd272904b62cf812c9b931b143fc4d4f9c2215ca6a6c20503ea008a667cd7f026e1f6a559c0170806333c95985df0d0e1a0433d8ab296ab2d540aa4d4b81c6450a691c5190d19336689e8296999f179c2f08cb188061662649c59912a63bca643c0230b3231ae1f68ef297cb16346144bc58b6a258a5e1d19901752f068ed85d8977738442bd4bb3887611aa5d8cf6318252ebe27f8dc89757118c291462da65a18b20b2d1e501f6160444e816524c12d7e0db939896b718c4328866096ab3d0419d4b23879e464258dcd2b08d52c16362866294a703d45294ac98d86198a559cc870a452a7e0269294949313e45244a63817205d2529c0e50045292635c905518f9284627780d31f05171628085c493fb46348db89a7817203e24d2c4f106464a7a4c6cbb50b22165c5db4925870202342c381a8921b2434559890d16be2c12486cb23070e3d6c56948f9997a098a06acef501a90cae16781bf0376043419540d5a5161ad406a88f90ac6384c2a2890d0dc62edc5658925134a3474534490d956624344c64995a69e40fa47cc8f901aa3e7c4c089948ddf0e1c37743a9870e0ea24cacef52516151477b91b5065a0cfc4ca8b5316aa294c5ad8ab313fa13d41618c9325b926562a286e314222f0c5dd8bb70b5e13d44d348f981aa23e44c0c5a31ca2241e0dc908091f33bd494586b51bf215144838e13174e23e44868981214124365a98a531a3a24324c0c1570dc6298a47ccab314722b244ca88f8920f26045248a9f16363474709890697533ecc5ad4ba7a12226322b1cdf90b0a2e9a0bfc17f0ac51a9e353859f0db52e9e1bd916496bb031c3cf802288bf06ec22f4b598ab21eea5a7cc65163a049458ccb19169e124c2488e6a969f437424b8e6e963b31ac6a78491092e353258cce7121da125486f4ad18536418a0d5d2c503552b360dc937494db03cc8db4a6ba09a1022531cb1f124a2b2c5db8333070e3cc43c68cca8c2f12f436d44ed808201b21aad39718b5035658e835514c62d649458a5314d62d3c19f8b5b0b5e0cfc5ad926d131a3bd43a38e1314da2acc9c380d5121a1df43bb877f16ba191497c88211f521d1430b8de916aa13b42368153057129ae1ec8a6b131a37ac3ef878114db3bd455991b5065a4d22535c747270e29b2531c3552516298c93686e317820cfc5e1874714d616bc534938d177613c48b68ef5159529ae2cf857f1dce13fc5f24a63a5160d543718bc114d2298c3a38a6b250e167c4d2938d23f637ac56587df0f0244c2535cbc1270e29ac5d343b784b232c21b9c653076e0964344867b06e606ec36b4ac78ca61982536d28716ba15745aa43359b760cd47ae4a6b978a15745dd49a185920d04976435586aa1a744d0857f0e8e13fc2cf8ee71ca206e42bd91ef14cf06f42a149a186aa26843a34a0f89de1a5c2d78cf6934f3bd49458acb0e9229a2418ccd9106126862cf8d1f1a95248e1bf88268e8f384c2a946ef8b620ea6124835286ab) (q (ReplayFast.packedGroup 6 0x443c2248dc28bdf1acc2f7867f232917be35985ef25b517d62d785f5177a17522f7c67f01cd17664f782f713da03a428885af0bb213bc34b80c910024c5c17c45ed8bde17b483e479193de0bdc4f680e90b5e13bc34b88308e2b1c5446590fb0896442238ad10d14a644620c6c0dd1eb603740c6871500420f1c63887910d661a7c32b47919a5a07ec905471587863d6a23fc9b508fd06360c680dd256e4c020c6c0dd031a1acc33f867b0d3e4bb423281f31a5a195a288c9ef05ee27b407484ef0b5e2f0428845fb968a2e5c1c38af88683171c696418d831a037496380e6831b03747ad83bd1e7a188c963846505f2080c06482ff031a079c01083bd08da19142a9869f0682176e481913f173e209440d83ab103e2f4c3ec8c0487c327bc17b80e9180a1f6c410881b173d03a60748b328683188493182210cba42820c6c62301ba3d6c963818c85ff006c0108a311e661adc244418d877a1f0c35b86b9091104f6269871481db189c13140e994f20e445528b0a81bb063407489a107c2209c06e80ed05921aec09e83c7077646dc29e91d31cd612ec82d845d0bf610e2076c0e9236e06340a2879107c2209c06481d903ce0374010834101da268416482ff13ca2eec735905b0b8e1acc33e83cd079e0f9434f89dd0cba44fc41293a50a2a1f6c40285db183e298c51acaf11469298e8ab84511d92374a3c8c0e9031a0bfc06e86a10f210f8641380e9031a268417f83e11cd51e468db80210f220b244f29196904f03a40c680dd068203b44d086b30aa219f433d86a10d3e101473588270b12120c76848a98ca239aa3e1c6a10f850d166e09119088e4432074c0e9258e4bb217bcb2d170e0e241c68aa281d3063453189b901d21544359867f068a0bdc06481e7227e4e945cf882507ae22a483242ff840232a2074c18d159203a40f9820107c21acc33d8d2c81d31adc17f82f701d21a2c33f868915352b260c68ac9238607cc10093409593298c2e380211a5a42f44134a9b87c218d47574a638a9e06360c68f1893fb1b8c4a542f18dc23c6a145c27d0746071c2d38939200d06368e1820103f6359c145818d059227f20c6c28b1c5a06348e18d671a8207ec0f9826307461524100820303ce071c06480f9178e4d2c4d380bd011e0bc48d3823118ce240c7f18f0b1c623f641358a9a920744fc5cf88250dc21b7c1d58b6685e315240e3898313de27b42d782f10b4e10ec4818c67090e15e432b8ac8920708c4111865713a10bc617886d1843615ea178c3a30a92071c368871b1ff608c41138bd105e2319c3d08abb15862b1455a8c9512c51b460e38b9f162e1b441248b331206041c782428b9c5a06342a491c30402080c0fd81f3038e359c21e8a6306920b248db8f030442032407c8bc7134e279405791810876090431888271a0a15545dd86270cc211a45a5871b13a2183c4098811240e48040af8efb05163e440928d6e9a0b15240f381c70b1213a46339263055e08c41e7871b227e1cbc608ca2104e21da43ec851510491cbe5f3872f0a2a16bc5e04a33982227545198be31a0a2fea531cd41031a15248e1820103f607cc6b389a70d6619ec4138d2d269642442b28a6293a327445a54a63a696298c2d390909acf15340c64a53887e440a465c445088243fa35ecbd315aa0e345b1418da376063223cc3a3038e09f466182ef91961b7c469418da5b6359c7358d412386080404781c7031a4bbc61b890b09d506368e181f30402294c8a784790a420bbc00f81c7238a470435e83c3078e0634346853d0d3e10e28e4c27d1c662d2a8e2c5450239470e96382f6a3830e8c0e3890d234e4e6a8ddc47925f5469e7f88f0b024a36027c9c1c71f25359e6b392da9c6727b430489ee8d7b0e8c71986bd04f93e4e4d190069acf1adc31886c90a3e359a781c1b7037a0dba6ffc221047510b62168dd6998b19fc34581bd0382150a23fc47f19893436233823c983b163438d4b4b9bfe3ff2578c72f183a16346084a358e5e30a24e8cd471e0636623b1c72f16962fec5808c1d0ec62752491c8e10dbe23923e0c58d17a511e664e806d007a0bfa002c47900091afe8db82530332248a35ec7c113a23e4a19dc6bf0d721af435b815526d234320c6c155146a0cec111818c92072ac44be8af1120646ec570519989e21bca8cbc1310a8500260598008a2d735141868cc29bbb15646ee5127a052111c80d4637837a18da772c6b923ad38ce7199127088611348844e33a1fe36dc22390fa98c720e478884431c66465a2e2d16b0b8a008a619cc3318c63b928cbcea708863aa28c6c01f081546162c285870809449e6dc843f1b79425e84b8d94a1d7048479a4a53859a294a6cfc58309810f8623f83e09b3336642f785f121d5366683785ed20f1351e6a38d990bda367a781cdff024a3c3c2f88f02a17b120c2c45097a0de111c8394f419e8210e2373c6e70c553d3e025840a9e832bfc21985fb1e8204f26a3c5ef1a8d3cee25784049e5f263467cc2f119f23cec18690749da310e41e64dffa32e3c5a686c4c309112f1e00f801b01f12ed685e82a3212d26364c68bb51e2a2f1a671cd0d19c5332601480270005326e64d8cc893a304944e8844d08863d3a6b2cd651da11f066ff87c11e5e36c281fc1cb224e4e3a768cdb521ea111c8744a5394a60be262bc471254d) (ReplayFast.packedGroup 6 0x11ca159c7170db10a2e7508d7d02423c1a101c463095908065238eb283f7023c6cf41f38ca6238a0ecc2350cd1048e2fd93b3136d03d612f80f481bb0d0c06e410598662c740908c6481eb4b341b640e592a2048421540dd81ba154407240dda74a0374359867f02460bec0828e2d0d8a03d411890b681eb03741bb86b30cfe048c17d837d020a4a94100837f1c5a26e407a80e50a960acc08f83a30d8e1b144ee8223126a07640f9886108160ef474c84bf274219743e181fb040617b451a4203a21611246df41fba21a42ac6e08e7b210613541518de483e704f454a84c083b3101409e84eb1e820e4a09ec2f921b90416359867f02460bec10081f301ba0ddc1bf837d1c5a26e407a80e50a960acc33d83a30d821b14082814303f64624110862b027a4e920c6c5f1141504f638a808f0cba27740a58139027a40042208ffe827b44348558e7b218a391409e911c824703741bb8e2d137203d4072854b05660e8c17a8141028a37fc01088ef0866402417c93a4820b2a5421a8021068103d62a780e481d708c497940e581ba0ddc1d1837d06fe1b1c3628e2d01ca04141e780f501d6048c2748c6707ea0f941f884b9059a12b417d848103ce414c11885490d6645dc0e383ab031a3c6480490070ec6433c1018ea4831b25ac17b827d019a1442091d2db01ca03d407581051c5a03741bb83a306fe136c35986a109da10d40e389dd031a24d40f9849f0596048c0ec91c1118a06dc66141d98746071c804867f0d42146426d82ed16ba06ec1ff81d90942163c14541d98d8a298c49c81d909590bb60db81bf060e330c49c88cf119a182488e4123838e048c80481b7037e0c1c6618f93200e28d4304884113a50b2e4b5890d13da472407481b71d99080e0938d8081eb080c522868905f503ae07580dd06fa0dfc082809701ca38b41bb86c701ea21642a486b3038e0474233867d142606340f9933518ee11e20c6c2fb059637fa07ac54d01d7041471684ed01d6101494b82031bfd03ae06e86c51c5a0414276837f01ca0ddc36386c101ea30ec9a790931bfe0bb499a895301d61a8408e81c714260a2a07ac203255203d2082c0e51c5a03741be8377069a1524359867f05f611fc234834d01ba1b1c1bf837d1c5a0f1c1bb854901ca1acc33f82fb225e0e8c08281e707c2025423289dd090606344d64483838e3fc20c6c3a3038e330c0db82231c62063426b447f8d8a0eac931446581ba0dfc1bb83a301ca0d341be86c71c5a0f1c04a8549020a1acc897867f05f6079c1f081c7024606dc216ccc313590f864b582f704fa27bc066851107b2098e131850e878f13a4633849b139e24d404780191bfd0eae6b8843b00420f1c69684ac869b039406e86c70d6619f429192da85f30be46db844921f50be622784411b710ace1d5890c820b039406e86c705f1039606e80e507c2039402580dd05ea38b41bf86c501ea148408240f5a4364532072c0dd06fe039453b82f5019238b41bb837d25b637fc03489a71bfe273c0e392ab07461b1c2a4846108d2126c110825d01ea402478c81c7200a0acc4d48a3306971b7c3708b928567071c7ff8e311f9240042f882b281eb071c3c88b1706960d347b340e58a9a037417a837f038e03d407292ab1c5a0ddc1d1806d1bfe00842a2811d086e47048e490dd1ffe113c6c043e18a9a38b41bf82f514ee119c6ff41239fe23a940918f0a83f732440fd8404875727bc4f68e3305ee187c0744307836e06fc84042f9a126148a164c9ef07ae0bda131c26307220e34583426395420e2455a41fb881619ec23f41d9890239820d2c96b121a03a476689ec831f38442ba418d9e160c1c7e440f39aaa311a073d0a5209609b473940dd81ba03cc1648a6d03b246dc7ad92ed01ce07cc06482531e06171c0c681a50c6218a423683c313ca07ec110818f0cc61afc118826312720be436f893d126e46b44a142f9925e173c49f426393a228d438d418f81e60b2406e8f5b25da094c2e386bb031d07ee1e1917a834b05ac2c08505090615e20c7c50111e5063606e80f31eb60b2497682530b8e46dc0738f0301920764100820303e6079c53686bb0bde1524454863126021acc110831d0d921afc69c867d0d1e45dc0c79181048238040d281fb079e32ac686818d055e304438d89fc83f70f34208846108ba07ec38d8a51126d07ee49c8b4f17a62f7c2c68bd6834b06941e78cab03f61cbc42041a5879a118422e89dd055e06940fdc71b05e1069649c8be7169e28540d291bf180a2f3a0d2c1a50fb506362d3891f170a2e3c60e8b9681e703747ad818d0bde07ec47e85ef085a03740c681fb01e6006c00f80210746098c1f08c830d66152404985510cfe1a7c08e846505f203241d590d9215a39f47a285db0bb20ef423191170926446a1d5c1e7104a1b9c89f83ab173d1b9e3738b9f0c8e285a373cbdb0dbe2f8a2edc1e70746436488290ad1cfa3d142ec84950bb5176650a826b218e08c41118dc3210a049418388fa885b0fa489743e181ba06342f781fb01e6260c17b89b919061acc2a489ef0cfa19fc33d869f01d2119417c89ed03ce03242ec83cf07b22e7c216846d07c2191c287d2410bf510b62778b9f079a117433382af0a1e333c58b41fb8036007c01086310dce097497681fb057a10b411082368bdf17bc06e47c3a23e)))) (q (q (ReplayFast.packedGroup 6 0x3612216c5550b4d0dbe8ee929e86a716e434f822524b907560ea8b5285eb032c960428587220d4a0b7c32d236a05ba0eac6e3176d06b61248829253d06ae3b085bb0c723af46598143094245748fa89f482df05bc5dc41498b82052457f917a82df1b845a941278a9e19f40e3858509f613dc27c868b0d0e1a0c28c854d24ba049c0b7926f09d61b243598229052905be62d86510c01049e0e385850d8a06aa071c1970705036e31c91d9090a0dbc20780e301b618e48ec816e824b33240304119a24e3632071c63906de2914311866081b718e40d685e1035a18e48ec80e30d8e036c283857481c70dbc31c91d9090e2d6c111936f13ea4cfc06d8ef3009a49e406c81d51a9a08c411780e3038615440e340e3822e06c405b8119022235c4216896b04fa27b46a288391e2239fc093913481b71ae42b7856d0aca180c31c836f19e6198431182851c02075477983bd009a03740df866707ee088c1e781b501b2079c2aa85cd07063534118822f02ee068c06d80af2546032407189f5087a18444098811240e48540ae8769234e3bec17a81251ad51da613e8efd1efe0422333c36f0c7219843118ef30ade15b42b286030d7233cc1428e01077a06d40ea8231037e3bcc02683f7050a036431c8d4d045e4a8c5a583830346036c203c27d20110fde939837482df05bc6a6439b994a198a1b7c4eb06db18e41b6846319650db6243841f24a50d9e23184ea85eb0bdc09186df1f1a09c64328a6483ab3aec4158cb30b4634f20d6c5bd0b76121a0d4c6391bcd03b60d681a901724ca2075c7ad183102260ea863b09d203b450583f5008a12ec7008660801b075400680eb0c7613a40448a0b01db0fcc2dd825e81d7327c2b1800d01da282c0248045193e03ac00d882f05ea0dec01f804d03ce44fc4128549090a05245d984d902c612f4378836f149e0afc33f86b3065a0b843bf87dd0ffa09c449593050b3909c636f86e3197616aa120ca5f16fe2dcc6d1891881db00340758cb308c600340758cb303aa09041fd8ca501da199a120c0eb001a18e456381d51966341c1f483cf07ee079c120836704ba19a415780d90366068c66880c919a60e6c52788250a2a3e343ed9269026e1b7c3718271141903ae12992a4801b0db431c8c9f24da03ac06e836d193e18e4129926d033e1fc42dd8d1b13ea05248298cb311ea101c1dd918f079e050c9c3831d03ce090452380c9249e152c0069281055e4e944718a8314a2288413887690ef61f648fe882494a72be41978b9694a32f9c28a87df0f020b9c36f86e105822af2523ca47068e071411e80d92505291e96d822f146713ac207436d993e0db493684ea936326c4220844f1b0928c65c98a178dbe2e82006c631068e08f4359865d00190db65058045009200fc0ea825f0f5a3294117856306da4b6a505c1d501ba08324f9c63924364aac02090b482ab0e8c0aa49d383d227ca1aac3550865137e262849109bd26f621f8cb6937302b491a833704ce123c9b542fda42a480429384d305fa3eba0ebc40103ad26de0d981b51ca126d64a58901071a245a4d8d00b0892360a4d7c451088a36e24d4c0172319269e7568d8902423c4a4d0c6e31201253e78888fd088e20e2493c927129e106c49e49898cba4db24b1c01d002e08324a9d06f09a641d24a1c6270cad240e51a841b131923f67db8f748dcf164437348fb9f6a0a42479c58d12c51cd60478017008a1cd2312c63924364ad464340df81be16fc6f440ed84c218940768f4a91c7298c75b40df98d6037c7cd48cf84da4272430cdfd10c2177a283c5071a99232e65880f0918b162c0b48a829153274c54b80d317f1060e8ce818290870e0499f4841a47e3b52418c6e118191e660018a4704de3b121e2c7990789209e3cc84da869b07a4304834c8fcf0f5c20d8697232246a43ed858b101e1f9c36b48018d22106c2c991a8850f0a1c11d475da7521d723f3c6451bd9095e12b93728f8b1ad479347ab8082102a044c587011244aa3cbc5870112444a31ac6350b0e1adc91947918b0205a48e347639ab21302397c6790d91096e12d8e0a8e374c7c16b927c8e2f44342f990828e2b13d4406425b84b62a22373c59313791aa610c83828a270f64289439d873a1aa441e46bf81ba299419f8a608c670af4778462f9b5e0104423433581a20cd2108c699042118ae00b8e608c5306d40d7882c8c3f1a6c3e245fb89b62d722fac0dd18f909de35b8276885f0ab42174351806a0d422f7c471228d176e6768f088bb34e5c51845c7a356353a2e2c1211e1d14462dd86331a7a18ba078c68701e2450a287c5c500461a2c218854289ab48ec2f043fb87f60fa470544bf87021eaa105ca7314e229a41e9820a8647034c191934888df11bc4c4449f81d2243420d89ec87e3326c23580d487830f041f844838802472a23fc5991e6511e62bf847884a32d2492c825088f31ad44c244658afe1e5a1f8c1d710850eae34d83aa81b3011406c43e58d6a39721e3c3c7135e13d44d843e18d1233f21e3c4f109de26f21d5c7e7259d07de8b381f6872731346fb40dd9dea4a2c06e437f89da08e21bec41b1ea50db60e29282869b106c2fa4343946212121a0c5a514ce4dd2183c1b525790bee3968f7285f311c47a642f5890a003a176c0031a86048470242cd9072112478842cb8b46) (q (ReplayFast.packedGroup 6 0x65e2ac8d3a817b4c0c37684de817714fc84b404b9cce028c6604043a0ee012c0218e49017605dc0cb906d033610f4005845d20de0ebc70c8d951cce20dc37e82672402315483c865d20ce09bc135902f001a418a021c0bb0086012a05dc0bd01ba02ec07d4043808612d43b38cd518b107ae0da8fc683a336540058064832f012c231819a825707ac9ae404b8176012a07ccd950016313a025c04b1f8d038667d843a809741cc0cd843d017a002c0cb906d0096119c22c8d9520de03840da80f9025641d40578f210a4e45c47d740e1a0e63654055800b02ee06540c28e491efa009c73386fd0dfe090c933808118f6123c83883bd1a56038433380af26b205720cbc19b087a02f40cb8d95049e41bc06e84c701f605dc0ca8e490066125c01e4197838e002c0bb8195032d066e05e8fc702824b6a0ccc30b20e5065e6208e48830f4c4c83b4145a6ba3c8205ec54d0179042e82e902f0462419c05689bc817b02f42478545030d02f605e90730a4241b40cb850b0016042c2a381451b2a00b498186ff0f4e35841ee906f07622bfc838410b817a41cc290906d032e142c00592ef1b2a00b498186fd0dfe48543d38d6107ba41bc00883b120e22bfc292853f02163c820cbc43f089a41bc1278d94830f148483680bd20e6142c005818720de093c57f8d9520e21134016930309220ec40cb41878a4241b428f80bd20e610fc05d8186832f3ae437f41878016335449084971c92010c3998df3012502f605e81218a9a13aa05eccd501763f1c699890a817705047e3400b9f8e047c0e38fc7001641cc05d8cd5017a065c0cc865e817b3f1c05d80bd1b2902ee00590731f8e047c38c84691c32014e0e392db0d6619f48a1400b801627c47e3400b80163f1c0ca8ec10176047c029906f00ae002c7e381951d820f8c790880320da0ebc01d81871efa01c46ac843d098e02cc00a803720ee066c0ce817715b206cc83a906b0a4e0a843d787b3240e1e9c374917918de0574650905d07be16cc16384e70aae0744187867680a7002c08f805308c23562029c00b1f8e0484760921704ce3654029906d005a02ac02881b520ea41dc26481af03663df48358071043e419c14f9234843f09ec103c2a50e6d04867e380bb81763652029c00b1f8e014c05ecec1017704840f740538776047c0ca921708b214847a7820701f5002e7e3811f19aa002c83683e31e4206cc29c8d9502423b04025852100a60eec22c828f1e9e45fc21a85330b722b3c05d866680a739247e381af1efa06d483a906f0a72136484b83e31e42149c2659071001641b46ca81211d82148402581b320d60e541ed8053014e01bc08f8cd520ee10bc05e819703321caa05ed06b1efa03ec07c8a77178e1bc405e821b043e184c38f90628a733f1c0058ad720d9132e2498b58885f41e46cc842e87c706c47e340b7816e199a1cac00b20da3f1c56b823c807b029c29c80808017002c01cc44b20ed002e724800b1b2a125c0538fc707b631b41ca400b9c92002c01f803d205e3b0483b85d1092e00cc265874d0f52417401c83e289973f1c38680a1081f05e411bc1af1ef907be0d88f2080173f1c83b811f00da002c1ed8e49046240bc24b81ef0f5241741d7886483df125c05387d109c100e600980d103dd002e06e8e49092e00cc1e780a709b2419c11b80391efa002c27087cf24ce020c133826b20c6103c505400b89b23f1c08f84cb098e1314264907920de41c483a83c30eb6002c41a8621098500e624b80a71f8e047c01c84e107b7132404cc1b520e900e624b8033014e1f443e787a924ce0284041817702f2099c1358ec120c603ec505850b0b9a0f8a00ad077091e024c13380390462329c00a902f20c60f641ed81cd013100e68338237137209fc56840158462329c8179063007217440e680149007119c02092990462200a479c1b71ef92196230906e905f113c83b453b8a763c82415d0af0e8d013e034804e8c6b18d412948298c86480c685481199a2154a1adc6a90b3e0d6a0f2c1e51c211fc64dd858707024c1c34093788f5b05340e34147828e03ea0c1c0cb030633aa3ccd17314dd1da62a8891d0aa21d8637189488eb715bc242474b8d0e1a2406346678a42493a32dc107087a10e47a981b12035188e2bf8df48c07103c23192aa8adb18f481841dd83ba0e5e06e8a4e842727644f1919313b5077611281dd067a479c11041dd9dea1ad4114822d22960774633863b01aa198c11080190042255434e89b7239626c40efc519081507761cb822103be07748a580dd04521ad41168225068e1a740de856d23e2180c35a869d2396188c10980d48c47007400c854d01fa10042c08df3012612f2301c01d003203dc04882910c061b8c47480e513b5180e14888eb01ca27822b6c6b50a8a152429e9297040203521cbc3971ca1141e27a88f2872f1ad4365822d01ba1a748dc8221239614c41cb850722de15342d184008a0f10f4109cc3b040313ac64d40e581ca07b63cc820080bb08a421e8c851fa208bc7de81cb00c6026c814805d0b361d6c40c860e80bb17a4114843d190a3f441178fbd0396018c04d90291cb638e406e8459201e1744308881310221d2c90481ed0426099c180845900ba016432d85490d622ecc8f88021003e006c69c82d8872f31c40108396823304649d5901708a2) (ReplayFast.packedGroup 6 0xf69c38bf50a922fa42da803d17e218e49b6864521fa2f3491180dd1dea1fe45398adf1f423a745f6403d96e203745398bf50a922fa434b85b50aa224bc8da832d007a2cac1618ef515be37dc3c2877910664b7467584f5143626cc5f6863d108500f65398bf50b6a0d242a8892f0a922fa45fa8ef515be041c01e9155025226ca01ecef515be1a742a48be91eae43c43228bcd073e3e8436d85a317d900e612482c5050900be86790d6802306ec3a58022801700bc21e80431d8200e46ca8029007a3f1c008907100ea002c22e845920e641dc83680ab260612441d88eeb0dfa1c1c2e887a30fa640bc19082b50c26419c08a81b5036641d4103906a805f00e46ca804720da20bc01780431d8200e46ca8029007a02ec8bc870303a100be01e804b20e6014c028802f20e9014e023906d007220bc6ca405180863b0401c8d9500520744008907100a2011c83683b11f8e1bf43d184cf046d01460cc804b802241c4023906d0762010c76080391b2a00a400580ab089a4c0c05e84911dd61bf437f85cd0f46012c06a88bd1e2a41d2023c03d0776473c01e801120e2010c760804720e6115c96a8e49005e41d405d812b0e523df49038196808f41dc01c8d95007a11440ea824f001600e46ca907708a2010c760802901564e4c0304039808e41cc01e8fc70022002c230814b15ae35648368b19097600e449040479f8e010c56b8052807b3f1c0d8906f1f8e3c8401e8527013100f601e801120e241bc02387290f7e3a4c0f590750ab204ac7be40479e42010c760800b234100f60218ec11e4202c4008907120de13347e3800b007a41cc023906d092a39240288d0301f20262028d1eb1f8d011e790803d20e6123c1b3403d891e00448388fc709261244724906d008e0a3481281771efa010c76080b11f8e0044838803d0e52481c0ae8559013100f60218ec1016241bc7e3800b0079012e3d387bf092222f41ef85550b9a03542d3403ba4ee169a017c45d19f6314200ac62704c100467e38015005e392425284eb087a1ec4837801120da010c760800b036a06bc0d8907512a63df479085270166035c7d74015802241b40059073002a365402880ab26061bf4121803b009641bc1e1907703623c840da81af036641d47be8cbf20d6132457282ad054a0e3c83c862702be015e2aa848c809707bc01d800b002241b400a8d9526061bf490a803d9f5e026201dc0431d8202c40f74015805e3924008906d0076052c036846120de41dc00a803d0096485400581b1036a3c847d7907480970ebc3d287cd021500560a5802f1c9200ec036846120de131c008906d075e015c21e80431d82123c8128f7d00e202cc00a402f8022010c760804b00ee0404207802e8203052c23484eb1f2e4b6a03bc04b00ee0044836800b1b2a028c08080bb22f21c0c0c341019b2a1494008906d00863b04005906f1a06049437e9201242a32644a991a10a75012e00880431d8206bc7be8179005e014c025843d15fe340a025c04300223b040d78f7d02f200bc0298d9520da00dc005804b106e123c133815a80a7052c234805281f33ebc29380d78e621edc64c40118086002c06b8e490022051483780f920e6029c7e38ad71b2a425c09286fd03623c8417e809881f3118c02f40d7808e12ac0488d3f0b0212ac335804701220ef424380a187022da2040c01705ae1d940474041895e13aa01ec0431d8202c405988f31e4100be83980431d8200bc07c8113008241bc01e810120d900f6263803c8083029c0218ec1005e002c230853f1e4202ec058872924ce1c8c050808101ae41b4247850b008230fa089c0f920e6029c0218ec1005e01dc089906f08c22bfc8388493098a020438487130f461f4c271810108c22bfc8389073001641b425d88bd0aaa066c83a858d1f8e052c494419b8f123142089d07300863b0401784c7022641b401ec497087e00f2089c10101f341cc0218ec1005e002c6ca8c4120da03e4733804b0dfa123c249907100220514837811320ea06ec69e8f7d0aaa091a089c00b05fa044a0a2c45915fd03e68398d9508a241da05dc0431d82002c292853f23423c82008c3bd0a4a002c05d843d08b2119c231906f1b2a41cc0558e67098e03e437e87d124021094008814502270f8c79040bb8a4a010c760800b022602ec29f8f21234245e43818e670335044e089805f20e5044e089819b82023652089c0a7022641bc0218ec1005e14940058ce700c2484c37f926703363df40bc8d3b010215542478d3c833714941de906f0226029c00580431d8200bc03087070fa6131c37e9201084a00440cd81458016339c8bc84c726ba3ebc7be907516521d6a089c4d9212e040656b8fc6817710f49c1843d15fe149454a83bd00863b04005812b1efa040405d848f094212a4255804120e63924036802f02f2029c2a3808108161c348b2922702260512127c53f1e4104ae0d78fc681773654127843d15fe14940218ec10052002c7be8101091e12842559073017639240538f2102f204ac0404101952a0ef457f8cb90b82461c8408101080a1b0c4fa424f887a4e0a123c0431d8205e405986fd048605720adc0431d823df40bc8d95005201440598071001641b462090730f6241bc68183af106e399c37e82430dca07240ad8349048e0974831421f8aaa45720cdc1b71e41))) (q (ReplayFast.packedGroup 6 0x261c7ab8645057a03745268e13067e24245a08ceb0c1204a43be925b020e1aa459842a581ba2934197889303d21b845a28e13067e24245a08609163e15342a48247166108de5879387046d0a86150828512122aa42a280dd166229340838129130e1614152833f161e2aa45a2812307461ab464081e91be627da152d0f9162d0a8602383d7050a04ac48480dd149a2864975428d81ba2932121c69f0d6618e49568eef1bb6079c22c83bb049e151412142858d3e4b2a13bc54f121109d621c90e884bb2cc42a68b1f023e18e477a92b302562aa4083824f168210e420d80dd2552486c526802304ba1ddc67589870b0a1bac8ff8b271dea18e485884d5168622741c08b350916192417c425d96622aa4083869b0f061f8430f852f070a162c7288122849f33ec1a98f36848f0cd402342439552152c09589090d421acc02386390b720cfc689804b1bb605cc1e783ed0a66090c52680d105ca3b0a121c3a3159d09064dd82bd0c06364211bc6e11689084e5a28b31008e13bc58f87e11f52322c2d785b5166a2cfc5a1875d26f234ba03fc0a300fe2bd2107cc9712bd083600f8dc8840f406c80984431b1907d690892ce83df00fc24641eb89f215d442390550c350526328814883c71c6464e85e683c33bd482941d1863604720cdce3b033638d20d3c807014638ec0cdc5271c09066648886e1126d065e48786e11259061e20d865a82e727e42f040f7809203da04cc1b326d102261d181d501d2035a02ec6310736328a026c01d07cd01166cc8b3a807f18ec01f857f0d7248ca01fc05d0d7215fc31d8e65030e00fc24081a704ee282c044805120aa05ca01fc1d1032e0f2402e81870d7215fc31d8e6501320144701918b0b4606d40cc85f500920114026803f174a4e0c9d28c631359065e0e881870132017435c857f0c763994028819b032e13e452485a30d4200ea0b9c63b02e5074602e81870d7215fc31d8e65013201440978eb50336065e31d84e902e728ac92f84c0813315fc04c85690c4902660c3805d03ea097c635805d040a49cc3128173013101760c3857f00ba09dc52292b50d1219ec2df825f08fe05cc04c856880bb065c0d3805c816f04c405b41a782e232ba0cdc63b097101760cb857f00ba066c0b88d0f1f05066e2bf81c102e215da02ec1970d7215fc31d8e6508fa04bc2b7819900ba00640e083f6833304bc33f809983820dd202ec57f0c76065c35c8e65025e15bc364831d08fa11b40c38199067e06d40e081bf0b420cac1ba83f7057e1a240cd805d07ea074202ec63b0b42069c3308025057e06fc2f4857f0936273c8e9884703c211ac4aa823b25960cb421e864501323ca430788190e0e078c478805d1aa1078e0f18a4f227e0b8c498881a83c726b40658a4e81331da404c87cb01621b8464b40998132207c3bd82e3149d026640d80990dc225320f0c68903a31bd492e41a789d210cc32e8dd6833718ec19f85e908fa11b4247829518ce198c25284a10866497432292cb004a066c10786b30aa60cb4116850b034e074440f926b103644fa0e8c77b0f0e0b8c10941a7885616544a889b10c1e266440988190f4e1c1c72d80631c6a0ac46b08fe48337032442385528333486435c857f0c76399409783c908fa11b434682bf059e49cc2d184ad09d2128421a86b325960cb42d084e909b206d42c586b90aa6195c3cf862f044203249d28b9f149e0b8c3be877f10421ff45a385ab13623cb461441978c7615fc0cb86b906c21b220cbc63b032e12042bf819b0b46061c0cb84810afe18ec0cd83c904be1ae40cc84ad0d3e32f20ccc1870c6a065c240857f0c7611f40cd83c904be1ae427484a50b4210cc65e869f04be078c0f0801d0032349c0cc419b8d723994097419986921ae44f283c9036a07042d083770d1a066407f854f01ed066635186b1135a330c6a48d45107239fc1548303261a262c3ab86e30c95065e0c3863b0afe1ae436483610aee0ae427c850503323eac26084e9081600640cb41998afe061c31d831d0d721b241b08577011e12e400c84e9032f050c12f41878afe1ae41bc898482df16041b5415f80fa09d40c087450ed905769a580c32069056e9a580c3034d04ae77a926901ba0494475833314b9049677a812524d2037452041258dc60cb48da81159dea1b7c5624113879e3bca085c2c1142241141e9816e820303340658a3a81f3356497781a281af0d144d79109089236f205ecde90aa502ee1478dda816323a437188ea8133152412040778dc6011a030c6870bba148a028c02100360832025c69f1a263cdc3598ddb009a30fa023c04700a2012c7098824809726cc02580dd14e624bc0e380fb01963ac2029c33f104901460288be90a92014c50d863d057a19a441287c509d5014606e8a7305821a6c030805117e62eb420d85250096014c50d807717e23c0432081ff0fe2218425f8bf509162f345f68471226501de5f98bad0836014c50d8381009616bc31e8f57267e191438a8bec80c3149434f92cb00a2154a025d0bb17ee012c01e8ef500a6286c5d6860917e218f415e81ff0fe227cc957405380a62dc201cc5b50c8e00e2029ce571dea2b7c0298b2b058a4e1c19f936d17ea2fcc32285b50751014e412803d1c262acc2a94051904a00f601e804b867e2fca023cef515bd010e6fb878d1ee1) (q (ReplayFast.packedGroup 6 0x18f4043808d00e201d4039837105623e2413f827b255e4ae470743e780e201d403786df1162011c18883d910b50ca619483579c4a22e2194c3810c7a4cfc1d582451bf23894038807500e6223c4588213008e0ca41ab43e3836e461c3508f5906850f7644786e111710eae0c9838101420f741d586c887bf393474585f31d090f7612291690d7606bc132870a87b7217c12240cd819a02c21e4c07100ea0c448a488a4878b034439243bf80d64dba1dec5bb1de618c464f90870bfa036c483939e87771b7c43743b1a67e0eae06e806a874301ac99f439b806e06b21ccc39906620cb4359869d1e7e047c0954399823e04920aac6bb02a9002673f8ea31ff23fec7178f6b00123fda1cac6c325e50e3e36a8c8286fb025c950821286ef167c5af931a84af095c12942fd8a4a270c2c982fc86cf030c060868c86c31ad434e91f086b3176c96e43538ba619c4289434581620dbc1524101918204044b980d112b90cd636f8b00866727540698bfa86431b7c023431b878a10ca189d17d0f3e01b2187c6c50d824e140e3430b8522483c11c430986f249540dd91fa85fb16344e341f5a49607d42ad83aa85f31b8c4f542f3805a426a053c2f30156029c6a142f39b12028c71c42e585ca131463c42e5a02e133480f42df83363fb41358fdd1fc2149c78242cf93961b8c4ce42c793361b8c4e442b9931e1b8c4d542b5934223da158c6bb1be6160424441cd8536073464442ad85824872152c9050dc6084a0fbc03f0b06209c0fb83fd1bd503de17980f685431a7c35888611ac9081e3ee8312817718e477780bb19f507be4d88206825b194409641df83de121a0e8c3bf03bd030606081d0853318c4563428d803a18aa127c6ab0a1d05f63c88c4282f3032c0be404b8c7205e4777824f07de012a0eec63924360772120cd2315a508361068ef515960cb48da86df15a50836197832d236a4e8a105c4b3053107ce4dd81ff1bf209020eec2650ce9017602e90b0812f055c04b41798d3e1acc9568c6b06a5055e77a8157149e46d42f4820b1c2607740bc927503fe0af4301837e82f3384c05885e9236a077434e8a4104162a2c304863d057a29a463386690a921534538846308ba29fc7cf8047020e0f6479185f11e8d055e527820b041a1f140ab8a690a9a154405881c70519055e105820d0f8a25840bc8a850d3a1ad42f4843d03e629fc21c841b05422a2c3f3804712160de4109845f02ae3e92150c20b0fe208320f9c1f315160e8415041f38416083435a821903e6451c0bc8a85121633d4023420d841618cc53885e9228e16d477a82a514d215242a6820d14fe37c402342a5887a336410542a1887a1a7410585e924e208840ff9275057a4b2c1bf428d808e03ec3a78eb0841b2a2c2a48a7f0aa202c41059271087a099c520822121f2041c79581ff24ea3c7c23384631ad20b7c7af420b94ba00e49c38570825b1a7c24e863125d21aca01cc039012f2a3419f8672809b06f41ba403980722a2c31c91470b6a278477a921b1482097c527936d0c8a297404b8213009a3d74312404d94ba27848a385b51dea29049b68645012e084c1298961136e17a431c921b044229c4911807d012a38ac71e8e37009a17c423886c71c6a2a140968439041a10ea026c9e1228e16d477a8a4126da191452e80970426094c4b08a7100fa18e491189b70bd2486c1108e2b1c7a38dc2f884711c6a2a1411b804d0ff1025e89083a880730a3401c82131dea293c129828d14821a744f08a7112c201f42f48e130162071c04b85450a9a29fc7cf8a690872041c304837c812f011c07d83d90e9e000c04b8ea68073451c2da89e11dea290489080391522384c52e80b11ee20ea4021878f0c8a29fc3ec854911ce1514105428d949e451c2da89e1051a49b452e82131dea290489083a90c8a4db2146c179150a451c4b0828d0426055c77a85b513c22904890869906b21e3c40a84f109ea011c2a28a7e851b0e7c77a8a410d3205e454291470b6a17a48dc8e510c8a26dc55981bf037629fc8d184f5051a13a421c8a690c12106c78b880d06124432146c6c70c7612e43cd8ef703dd05e62bf869d007e0cfc1098a8d270e451c2da8ef5148244842d18a5d26da1b6c322898103720ea441590f113c100de0f485b10586092495083990dee1df43bb8037026e20843c588a11afe186430e85b7014a05e424a82ad09a2494213bc2c303d24a843be877710421e2c66f86cf237909761968f248487337c68091bc84273bd455482b101ba293450c8213056a15444844213851a084c77a82a5155108de21a91630b7a3bca109c23704262d0477a824284272c3c13b825d008e2c7c2f480dd1dea29345548c2114321ddc3bf87dd0426242419a86e11a6e3b0c5988b45166a0f4c3118b2684273bd455480dd149a09742a592cb1c2619f433d821284ef08dc0f380dd149a291433d92ab079e09740238ef525962864975890884bb08dc31c854525663bd4127825c846f2cfc13b8ef5046d09de58b8ef5164e03745268b3f163e384c48482a1168209742d78609008e0344387425d84ee097459f8b410a8a153458f860916622d045548187163d09762a2825d04ed0ad62a68549008e368c59842b181ba2934152c32f161d08de06e8a4d143218ec5548b0f046e2d0c15289f721e20af458f8829162e) (ReplayFast.packedGroup 6 0xcfc66b86cb007a1a7410481eb0c12021a104c6cb007a10f48b18c1b18061f9c20d8bef0a4220e20f5c3cf0d9600f433781eb171619945bd41eb879e19bc365803d0dc630543328bfc82af055c5d8405d9c2601720eec239003208820c9ce5d080209920abc6cb007a10f4275405d80e6211402e833f010f30543718b8a80bb0374043805d02ad021e01e8609010e0f5c420417f8fc21e0c34d810721c6187a0bdcb7b1576061c5c5403d908a4e1c01e405d8dc6296a01ec845007a03542a8854d236a0cb40c0854901ba05ec02e854d236a0cb42a8854901ba296c5bd8b65122a2dbc3d08b89067e47dc72585b102fe2e2a0bdc5510a9a46d419681810a92320c32a80dd02f6296c5c58b7b122a2dbc3d085b51b76392c0bfc7d5161a3ea403a8aba82f7037402ec6e3012e304c5fe8047127e091c139817b03d22bac1098309144500f6590800f807a05fc007403d80ba00e606e803d14b61b8c01c4181982e1b8c5c6403d8aa200f4043d047122900f62a68087007a1b8c5b74087a36a0cb42a480870dc605ec5fe821304e601d4575408796f609cc7258abb00ea2c3202ec209010e01740ee4087873e2aaa02ec65300b9013e043804e82ff16ec65983f31a7905ee3718e4b17f905e62ec8484818714d4061416384d609bc81c413b82760d9a09bd0f70be2439a089c63d267e0a4a03ac6a323f60e74195407380ee2dba038c41908460752037c3fd0c7e179c65986eb18d607ac6f5406b8aca04ba00ac01500d6212c06e8867056201bc3a1877b19d63bd4438406f802a01ac42580dd10ce01bc15880cb00e20602035c0151c26064a00ac06b002a1b8c431406b80e6037403580971c260eea035c073068e0ac437183110a9e1acc160832f00d6011c33d8ee7022622d2039c28301ba046c158807100de032c0bd87430ef633ac371831080d701bc03988a10e022f8200ac015042a01ac13d81370a8a01c40378075111e22242c684f51a4101d609b854500e201d403786e3115a13d40bf413781ba01ac00a807100ea01bc09b886b10a605e4278817e826f058c34e80dd00d600541ed807100ea01cc1588137038e03ec16488a7109a0d3c1cc80cb05ea1d0474a8e9f1d5621f48d7835f04b24bfa164d1a504f70ca445841379dea0ac4035854b04f6469409b888b065e21d213dc8a7008e0f243f4834e826f01c4037845b234a1d0c43a877b269101ae03580dd10d9046e371809680d704dc038806f05b60ac40358183023621ec4258379077e221422d80d30e861f64602854b1111046e371806b056201c4037888f02361dfc3a2845b008e0b240c0411b865e44c49a482c9008d01ae08d8357026e01ac109887706f20c741b5406b826e09ec16d806b06f2150418e86e310e10c7692a856723f50ac600a821590ae00543718854826f005409b82150dc6215a10ac137042a0ac403880dd012e0b244b683119dea21da164c0dd012e032c2a7885085630854038806f01ba025c1e88046842b1b8c09b417981ba21a209bc01500e201bc42a80dd10ce432c3c9874508b605e4442854f1095046e37086cb0325005606e801506f61aec08d858506e1046e09b811b002a0ac4141855124da1b8c03880751162011c44c8215113d0ac606e813702361b8c04b88b1078a011a141c6e310a109fe1cc8938848b0344023413781ba04dc00a411b802a046c44580dd026f01ac18e411b8236217400a825301ba01c403a806f00e6219c035819f110a0f14188884b0fda1fbc3ec8137114222442a58889164632ca0c9ce25111d005600a81639c4a0f7200ac11b00e201cc0b1816f03263944504801503663d9a0c9c1630d3a070441e8ef50d6a03742d18191a5fe4e5c246416f837609fa0b1c0dd0d6a058c0b7811b01ba01c403a80731f1209840c8806b0c59064603a807100e63e2408d865304c105be0c8819306e1058e7108163037639420b1c1b91c41046e0b786a50562058c141816f02360d94122827f83723942122c38106ca01bc0398c5d0372393c980807300de0d940db8e091cb231748c383e31016149c122411b8562058c141816f00de4c3c504811b0d421a8c34f83a3063e35c48a582c907be06dc13f42c9856228240b1816f00e201bc7118e271c361b4c44b8881070e3bd443c411b82c60a0c98791b10d6e046c2c38381267909fe164838882370ac45048163050605bc88891871a7a0d0c08d81b703720f8c1c48e2504fe223a164c24500de0b2474385271c290e260378e791cea383429388ad115e1644455411b856228240b1828302de01c40378e231c4e387c70e811b0592386c77a83a285931b4c12288b90b1a22ca08dc07100de1514662811b0a92386c164890c856305bc038806f037606d470b4163a4da05bc14182b102de058c710437180d61b22158c48904b2058c1b2428387020ec213fc8b90712084a122c889115e0e2443f416f870203741d0816f01ba0eac122808d070201c403a807304fe16149c28b69050612247c4427f80e201d413f88b10426011c04b83112366432a13fc2b104fe0ca6371888a84ff01c403a827f06210ac6371888484ff42e43f98795219609ee371887a82df0eac13d8245011a01c403a816f0c7a0edc2448c451ee509ee1d58245011a0e0431e8df9267e0ca41ab827b04fe1b84441427f87ce44fa13dc2451bf2))))) (q (q (q (ReplayFast.packedGroup 6 0x7ee078854d0c72198c126921b047e0d1c07b85df0d121a1c06e91cd2622179c35880fb03f643e4649816f018d07ee31c824d01ee198c659865681e318e412680f72622177c11f834703e604f42a980f103f64bca09ec6390cc63bd4126823f19660ca42ef85bd0d121a1c0f985e723161ac42a181b70da228cc11b825321f206f419b813d27490cde0f7890c86632e8c5618391162908de0db85cd24be1ce44eb86c7230243e40de8237121a318c4b54237827a0c5c66189a280a701dc02940f78c7219a4231921b0cc607cc11f83470d62473411b85bb216223d4843833101ee154a198c6b112f631ac2754237847e0d1c11b4329936e195a11fc23d03c208fa11bc6390cd2118c77a921b0cc607cc11b82210cae2a7c34e8e5100c21fdc0de8f590aa508de31c866908c6198c1fe8553046e195a18fc2fd063b270c37389c083ab26340ea43179cf236fc6d0911c85f307cc1d180db210d0ba695984870b1d0b2602384ef213e1be494f41ff8da247642bd41f383fe4ddc34081f2856b246c3718946852715a42e34281860a36a212dc2931ec609920facb810dc630220c3c5ed0e2d06061bd825a82ff3bd4029c18116e605fc41280dd14ae07a450082bd03ce014c5ba8ab71762384c0c384691222152411c8b6d229634742b689908303209435a805316ea061c0f98ef51c264e1c87e8ab703022dda0d6c54919b105fe023817f065a46d4140417f9dea014c5ba8ab70d3216bc02381ad0c122d442a4855101ba2db44888a57020e3474160899103ea2dbc35c85811be6280496e87770f060c5c2f886df02fe2de20d6cef5156e014c5ba85af0baa037440488b714ad061e34e86b51dea1acc1a38ab7270e2ddc0c38b7303e60ad40c04187a70e2ddc06e8a571dea2adc160869d0d660d1c488832d0bd22d443048893030e28045b6863d1eae0af410c864524b61df467589910f8a2ebc5a886b5008e2d8426e8e131dea2adc9c38b7722b2060468881f316e5061e29281868303011c371891101ba295c19882c10c261a745b08a0103022dcc96e81e90efa1ddc37b88210f163954121854916122db41298d1d1321060630980dd14ae0b0448880470c720cfc9b6922316ea19142da81810aa62db40fa82db16dd06063098549035900f603b93870c72488c8da832d007a1d8406e91470dc603441398c0b233e0b240c0403d81ba046c31c9387244600f416482db0aa500f616091b5065a1b2c31c803d03ce179c52283cf0b5a3ba406886e322da24fc34c90a2807b0b048da832d0d960b843bb877f0fba0ba43718d371d862f541e9803c85d31b8c19f8947127e1a642da9198856b43f42a98237a1fa1a7419f8625046e140c1a041ad81ba0e6431c8ebb059206b45ba8b5116c245645b784dd19c2207c411877b0f920d8c9618498835b0b0406892f925263ba2045d1b500c2384c2a991750b5a43f431c8ef5243608849c380dd04be17340d6808b012d06b613681ad05f2279a136cac30dc62bda0d6c26d04a64db432282e9035a034415a41ad835a084c3718a9c84db03742a9843d020203ec04a800309ae0c7c1368dbb05d30c74023426d8fb61f7c410878105d209b430c8ecb107e3afa18fc97500fa2b5218ec6e3156d0c4651e8a391486390451d430983760dd217ac047012e084c068860a85b73a743fc42c98d4e06e466342c58cba0aca06fc0d90cd6179a030c63900c2037c52285e70a42232c0b78fb281bf18e48da854d01be4bda030c6390a9a037c35a80610d9214742f392f3045e46d2030c69d270e037435a838300c2100c28c926504be03dc5228f5d0b3103de2018639256649cc5df406181ba0e0c363854f0c7246d49c385df0bce1b340308f5d01ed07560e381d51b1640ac6d0819a81bf4e1c31c80dd0d6a242c37580df03ee0e0a111c6df14dd00de111865d0089005600a8036856300545ab42ab802a0d42141c0150e7509ee00a836884b300546394247802a369a10ac015066d082600a87bc83d7005491241cf8556073c30a871c82f72e747378b7882af1b7c54c408b8dc628da043c8450dbe167202ec22f0d65010602086cb007a1a7406e833f0d66384c77a9387065a021c8dc93750c8a022c3048a8715da250402e8c0104a634744e2408b867e4e1c77a804101ba022c5438b8b1836289c57685b100e5022e365833f1c261a7477a86b3065a021c8dc864526ea010401e80dd0116055c51f8ae30d2e0d320abc6cb007a010419f869d0d66384c77a832d010e4dd404585af01ba055c05880731229055e365803d00820cfc34e86b31c263bd4196808726ea022c2d78e51037e26dc06e817b1e2e01cc0838a7c8117237c4f481871439021e3659387067e010401e80dd03820e7c504864500ba18242d78087008228143718a22810f022c0438a5b0fca2e32045c015147e21cc577839b154d021e039914714960b141d4407383d233bc610405d950e2e2c59c8c1b144e2bb416186ee80831a745e4815700821f1402e8b25176101760ab804101161b2c4db833f007a10f402e85450872384c03681ee80bb1b2c02e40418d96055c3e2816f136e18f401e80dd0082021c66b81eb12de0f5c03941eb81ba18f43e280871c2603ea043cd9f091a153c41340418d9600f421e86b5010e4c1c0208bb0810f055c3e2879b13121a7422f8219136e) (ReplayFast.packedGroup 6 0x3bd405d822103e6014c11786b30cf63bcc02d8141001a071405e85108283016c025863924363bd405d822100a608bc359867b1de601bc0d883cf0462079c07b8439001203740e3854f0282055c87388e319f208341884157931a2a0c150825d02ae0b740af904505fa25d20afcbe715c1055e6ab8eec80df197453d405b809618e490d8ef501760884029822f0d6619ec07b805b026a0504037413da21e442c0c38a348217243417b89ed0246238c40080c78b1a2112037c6390d6619fc33e81af095a031c31284ea80b718e42a984ad1bd213aa029c0f7017618e485885e72522154c25683fd09d5002631c921b00963bd405d822103e617340048053216229142f392910d0e1a0456b81c7136e094c62281b308e603c403740538c72012c00480bb03e608bc35991b50cfa19ec77981b300a643f42a8846301b6071c0068a8f0a2212b2029c04b0c72002411781b30d6619f40f9805300b60ef40d781fe80b706bc2fb405380963bd431c8009045e46d40d986b30cf619e433e8231243602ec11081f30b9a016c6f4810b0aa6014c0a0849f0c0e1892085cc450e69016e025822f236a08c431c921b1dea02ec11081f30b9a037c02d83a300df127c029405b809607cc31c80df045e1acc33d8ef3236a08c40f3800924363bd405d822101ba17342758d3d00b6071c2a781350366014c0378f2f048101be20882a111c604f44818a830d7a0e9c4c9810b157100260048ef5007203dc0dc83a3037a104431c921b01ba07cc2e6815725524acc2a7914f033e420469c9273004601b40ea80c70a42147c037820082af012c77a8009007203dc1d181bd082202ec06e8553068e4b2c33d8a451de6079c11883cf02a2032407f803f02ae06ac32e819702be05fc51885151f1a1f7c106878108360b9c0b3c2c11571057e0af8166832f025c54188e30445059e20881190481055e06e8ef501ee104431c921b0176088432b811102ae057c120898b066a106c36f8ae882af025c5418e9102ad057e160832f1dd22092088c0dd02fe28c428a8e910fbe2a0c3c0923081ff29140f9863913ea016c4b240f783e6384c0308552807302ec025863901ba07cc2a690fd0aa206f407b86cb236a1a749c386d7065a08bc7d692230c8a179c04583cf007a05fc0b787f905b600e47d9902101921f6c8cf8821228e1afc6708a5481ef154487e854d1dea18e41d181b90ff203c400f80170c72486c06e804b03e608bc359867d0cf64aec77980fb001a05f4288825281e318e485882030bcd002631c804b01763944004822f2162179c10181f30c72486c0258009045e42c412f8fad0d12179c1a382351ca2104477a80bb044217342a992a90a420ff404980db0b1e014c24f819f06ea06dc0ea81190cba03c474881f5082603dc8308f611df20aac84c40f78822112405c40f1882224e451a8f290892351a05ccd47146a362a029c41101e1002600480530c4a18e406e921b00963bd420886b30cf605cc7798a450462002402980b90aa246ac33e8e51017608840f985cd012603dc0af815101fe2a3c078c11101ae19743e18187146a03c20afc1b70af613ac06b8111931a0c5a07bc04b0c721acc33d817303e6024c06e921b1dea10447798a450462002402980b90aa246ac72880bb0442127c02d896502a206dc2fb84eb01ee2ea43cc898d041a04dc00540f78822253c47189030639016e006805b04a502e668385528013012c359867b148a08c4779863902e6394477a80bb01ba07cc2e6854f0a9a14846f4809301b6163c05c80f70732284c0db84eb001103de4da86df124d02e605c8f69127203c66df8449223902e606e8399201236a46348e6880a71acc33d8ef3079e012c522823103ce18e40b9867f0cfa3944208921b1dea02ec11080dd055e07cc2e68053087a154487e84630126036c75e805901720fec0788317127228d41cc802e81e303ec07881b701ee0bbc1cc800881ef351473f8303024903c60638a1302a6066449c8cf925ae23fa05cc6b30cf6291472880bb03e6421c32b4059951e15ec07d8153036e284c0588199032e0bbc069815f1245014e02586b30cf6291411885530222070c05c8150809707cc31c866909b2037477a805300b211a470c81e325e63e6c2a583471c264b2c0a5813918d6012c8ad867d0cf219fc33d8625148a3bcc31b81e1079e28a425084af19e615cc07880f70c0e0e0a07bc16703f503c607b817f0f4214343ed87b908aa03c44c690e683f707ec7fd898d146a106c074802e83f703740fd823719f248ba11bc98d146a106c8b041fb97a226344628a3508360cbc7c78ae8827b263451a8be708362faa07bd0011fea0e947f340f184ba1154120405381e218e4334845d2436198c77a8c71047203dc63584350b7210cc0f98d13145212845aa853d057e347c29984af0ae637bc11e83cf03ce0d1c1968053072e3e3406882e10efe1f7481088450dc2245207bc6390cd2117497940f181e203dc51980f101ee18e4126823f068e19a425081fb027a154a0fdc639243603740f992a9229e160c037903481ef18e43348c6706d903c631c921b049a08fc3588347065a198c0f980f70bce177c65993110d0e16b42de80f118ce43bc0fd817d0cae18e40f985490a9a319c33180dd0c8a185c045800f019200f40bf919f012e29648a3850714a9)) (q (ReplayFast.packedGroup 6 0x1c677a8ab9067e07d434c869d056619147098913270e2e0c06e8a59110e280c87882bd0f8a014c4db89930c1237b40c18fef0cde0844038813281ab457c5c28e1312263bd455c80dd14b2031c0048b7f25ba33ac50187c51325031e0048b7f16c62df40638a0301ba296477a82bd15720b0436f8b851c26035c48980d50a9a4bac0bf40d58c7a4bca063c0c700122dfc5b180d501ae04b45c181e91dea059c37b40d787b20f540bf854d00a5035606a8ef5157103560048b7f03ea16bc5b180d50c12014c06e8a5925ba1df440289d307b215340bf40d580122dfc06e8a5903d233bc96e40c781ba296205ec0dd073102ee18c824a817306c40d140b78032006c2e540af8ca61b5a045c95b0be9021e058832f024901ce27782071b7501be1eb8052808301bc0048041212901be0048b89008301040434061853a2afc991405b898e0ac202cc1cb0ed61cf2029c00901aa4e92025c52703d50126007804901ba451c2e691b5065a3bd4167826d05823b9c1eb85d101aa28442a480531815012634e82cf1db23bd406e91470b9a034c0298b9515ee012c3be877f100a1f741a98bdd067e309c2d78ed500e60f5c0248a2c80a703748a380d30b9a1b8c5618ce919b61dfc5c187dd0a92432406a404b93962e5477f8af6809343c406a403d8d6a120c110403988760fc201bc0dd0d6a05e2008c0dd0d6a0642004c0dd0011003e02386e302fd0026004858b03e618e40248011236a384c9c38061065a16942d181bb01ee022c87e800f22ea1fe401e8fb302fe03248cf85cf0bde2952008c037001207040df81bb0c72486c2a6854921fa15443fc85a701b6005c00f8e110d5e03ec00892bb083900de00481b5038206ec77a80490c72486c0f9814304be00e40d4865718d64ad431284350cc6454c1fb80370096169c232828d0706129437588108097486c11081c1037e152c2a285a125b60cb41178fad0bce00441e780c9009602c47b482a504fa0b0c3e18ee9030e24ca025c2f50dc605fc58b8a4f134a021a024c0090c7202ec67d85371bb500e600484eb035100363718c0c8013012c0f9863901ba486c77a80090a4a15242a585450d4200dc96d822f1f5a4ab485885e70d0e1a0434485bd04be10d42a180b7036e1b447cf81bd06ea06c4006804903461aa43648589094e123c25780388093003402586390012152c35085490a8a4b6c7d68687045e4ab42de84350a863bd47cf81bd03621a240f9921b2162097c0db83750da2179c01b85251452037c23b848f007300e4471890d200d00e601c8119121900e606b900316b23db2006c04b0c7200242a586a10a92151496d8fad0d0e08bc95685bd086a150c7cf81b103e642c42f3800d145212b2006c639009600242a585490a8a4b6c7d6868903e6486c11790b104be3bd43508687255a16f421a8543036e3e7c0de83750da203742f380b70d0200dc41c81a3001a25ac885400d8c7206f44d183750d5225ac36480d7095e1622004c0bb001a0024078800d00723942004c04b03e618e400690fd01be154421e800901ba173411782310d6646d433d8ef308b2118c05e804912720e646d690e91b4239b2024c639001a012c11791b50d6619ec77983e90cfa08c410281e70aa243f42a6921b01ba0abc0f9817d038e00e406d8058801b03740f9800d0d72012401f84650c4a05a41c140498096012411786b30cf63bcc00682050c72486c02982930a3a27d45dd40538096012411786b30cf63bcc33e8639006e003407b8ef501ba0e8c17c82e901b607fc2a98a8f036e06bc4b281508093012c31c8037001a486c77a80bb044242c411d83470aa644f41744037846208d43aa8a44801b03dc31c8ef5017610e4004921b009608840f985cd001a06f41d181b900920d1c965867b148a05cc1188d39006e02f47428dd31ea2422c8738fa30cba009c7448c3c8093012c77a80f7001a06cc1d1863901ba07cc2a98053033e197427581ab03ed00de06e80f703e6012c4c68ef5001a06cc1d181bd0c7202ec21c921b023e153c1a392cb02a237fc33f867b019201247798d39079e03fc01b806f023100de0258ef501ee003431280af0c720e8c0f380dd03e62a0c05d8a35069206e40de84390012486c110825f025e03d43cd8657006e323c7b78111065e042439492071a6a3e9c7c081cf1f0d003607b86391dea02ec21c80092436012c11080dd001a016c2a78347259619ec0b98a451de608c41e780b902a2406406380ff185e38fc0e140c7931a042c32e813d01d2048c36f80c68217022408580d68173016c965867b1de60f3c0258a45046218e40b9867f0a9e003407b8ef5017610e400481f30b9a04c40db80b902824c7c044810b2216035c4c64141811e20e418f80bd91c644ec6e98da11d0902e677a81b700b618e40258131259619ec7798a450cfe003407b80bb0872002490d822103e61974556806f027a068c41c825f06ea25aa02dc00d01ee18e477a80bb0872002490d804b0442154c954806d00a6197402d934b1f3613aa02dc05b1272406202dd019146a274411785e70a423ca405c85c51d51014e02580f701763af4029822f2162195a029cef5009602ec31c8553255201b407b8439001203740f986b30cf63bcc6f4852101be014c0db864910722e9c150827f11c5014e50981191ed1003631c921b0096) (q (ReplayFast.packedGroup 6 0x43e4130804108762ecc28483cf01361a3416c801903921034247803500c6001480b8059806a018c4d3928d0dfa4824015809f099a4504588908e8057269c94686fd2402358c0158209076a2ed42f58426800b123c34e86b3068e43e46b1807d00ba021419f803d0d6a03740049387012608e49b6816f0aa619740898011087a26dc130804100b2131c01584e1076a1f443e792470f7e109c2da800480b3123c21e8059211a40cc844860d098a31b202cc48f087a02bc04f84c500b2415a057c21509c20a8c3e890b320724a14306409b8d3a1acc1a3807d067e10ec042855300ba00f435a80dd00124e1c049823926da19745d9816f0226004421e89b704c202dc2e5840d0392123c04d8035815e00d46c28d871af202cc2f88d8c81674d543da924723c21f443ff859a806b36946ce8dd91ae6356c6c98de11ba20ecc0598035031902be0578dd9099a3742057c4c7098a373a04dc00900ba0104042807d270e1ad406e833f0d3a024c35983470aa600f411c936d0cba044c21d8bb3016e103424785cb039216b41e78011087a26dc87c826100c60b9401540599e9a1c9c02c830d071e441a031c09b0156269c7569029202e10847e8402b805602bc27087d1250a018c0148e9a815f417c81e903720b20a8c12a402b80561cf412c87050e0e205c3e984e1134e0a9405882c3176a18440f486fb11ba236c19c88d68127075c028896305b2172c05e403781ba1a74359805d00fa26dc87c80850aa60cb49c38261067e00f400480410d6a08d4034823308ce04942348c670cd20a5404980370d8603b40b780af03da16544a8810105d6352c0e880d7020e03de3718070815f22fc084407d810a1a74004833f01ba1ad42a480531c2606ac0af85030a0214c456680af0dae26dc0c782610d6603dc32e807d034e08cc6ac84ed01f206a445f92371d4d06a60f6859505d6182447641a7867e002434e80dd0a921ad40d5815f0a621b5c4db818f010a140407b865d00a607bc35a8a2b11de088407a40f780a6002407b87ab0231063e34e80dd0d6a0cfc2a481ab02be14042818219260e18f45d882bd1f6a082c275415f8d3a0d02042c545136e1a743599387067e1a742a6843900a60cb40b78f9f0a9e057c28c84ed07ca073c08c869d0a9a153c27685190a3a0cfc21c84eb058a02120afc54f067e1a742a6805300ba4e1c0af91b9002210e407b84eb0cb2160c2608d5903dd03de07b805282bf1a742a68009067e037435a9387031e14640d38a6b18764d3c05b815e834f153c87c833f0d3a153421c818f09da14640e7938707ca1474029832d02de02141628118810b123c00480dd18be0f3c9c380530d3a0cfc35a837f01ea079c1e08267124a1d7c15f81a7059a06a414582ed11760214388921f056e0a7414d8fc2835302c446886f71199069e7948d8d08de38f20c7d38701ba153c19f854d0872014c35a818f046a35640368019002e006c13288fb037203e41c1890b09d603da0c7c33f0a9a10e40b2c1ef00a5044e9c3869d0aa21524004833f01ba1ad45e1866723ca2eca084c1ed1866285203ec0dd0d6a31d409281dd01f901760e1854d236a0cb42a88549270e063c0e280dd02de168c2bb858103aa070c34e805d08d226242a689b7270e168c2a88113031e03740e2816f0aee160419f85490af61a2c1b086c702ca025436d838521f246d4196843d0352155441c81a70dc6025c1098047213e042416480030e5a287c03e87ba834f3c4403881a715ea1c1490f8d8f05be0aea02ec69d038615344db93870b461544089818f01ba07140b785770b020cfc2a4857b0d160d843638165012a1b0c8da832d087a06a4334805d046a08a40f2802503aa23f441c8f111a8a131c1c580ab05061c1c15187d309ca16a47f041d583a21b8c0bf8071118625fc725895e83a3025c10982c9137d073e35a91cb0441070e19f869d270e063c0e281c301ba1ad40d58376838b1a7406e86b50bb2121a0c7c1c50d3a0cfc35983470c46063a0e2c4790c76044c0d4869d01ba319c27491b500ba0e0c11482cb0f2e0792089c11321e2044c23c857f0d6a0374793869d06b6070e34e86b3068e063e4c085528227336415e8bb108d206a419f8113031e0a4423d8238831f1b1c0f881fd02de168c0c741ab9a6210d20d4c1a90b4639420d4d3870d3a0f9427c826109fe06a423c827918ce4e720d4d3870d3a0f9413081c1037218f428284870aee1b1c2c082bd04b5065e19f914b1c8e17241104191a072390c13590428093012461186e31735061e34d839283071374029417d8c12014a0bccf99223a156488a416982d201020b9c2bd0c85059e27c804082bf0b643464157908e01020a8c573008105068408040827b010451085910a5104ce1e98052824b2f0c9944111803a2652085ce8100810426069877481ff114c02940f781ee405c8148441201d03de07b9013088a402a07bc44b087e406a07aca9f047207442fa40f19ada15646e340df8702495a06dcc9b00a5035e46888cd1192157446340d5882e091a063c019002e006c05b82d9017b1424346407180e202f44898e1322c101c6063800916fe037477a8a5915720b048af8b85067e4e1c34e82b303ea2e0c32285af01aa1df43bb8805101e20843c58fa9103601c419f81f50d3a07a41218c1f1616014c01f854d0f41) (ReplayFast.packedGroup 6 0x156002838304ce0e8c4b582bd0616004c11288bb022e0154000829d056e31243b78e77196a39e208bcd97016641f205dc0bb05a20b4c08b85fa82330fe41ff84ea82273c440598838821b01d40a841098ca2196420f819f00b6413207dc68709ee19b2015c4630012001489f817d000a0d2c0158ba081f31b8c56240f5818e43d2076c093025d019621e806481d710f42124053882a014a073c43f00a5035e222805281ab110c02940c7888e014a05ec44d00a502de22880528167112402940af8896014a055c44100a502a62278052814f106c02940a58aaa142204fc555091102762aa8174808315d4020409b8aee010204ac5790081024e2408040810f05c4020408588fa010203fc5a1008101f60b5804080f7160402040758afa0102035c4ff0081018e35c80408097134c025404f83fa013a030c399010d01762a6831280b71ad40aa40598a56093a024c00501d500fe77a8a52807b0f2c17f4039832200e472982691cc500e60b188ce805b153c38c802d046a1acc33e846912b200de81a84ea805b153c38c85251dea0014234895900a610e40368d59193a40344238041006a19f4359822d09d618ec6cf866308da250c016926d097a00dc2ca803901ce339422090a68073048c56d89ec806f169c09e89832202442c220911c805b14942d387ad05be3fb40cd813d005a02947df8fd30836035201ac79f072a148a016c1c70b4e04f480c402b8dc630a2009d0c11f161564861401187aa014a002c0111dea0012008c01300222ec2009c69d002200ac334864d00220a641298307005a0b5c19f8013012a413c047862500362acc01c40138d66004419f80350026014c8b1811880270374008829904a600d46af83cf005a01d47098f9f005619a411786891f5a0cb4330864505aa097c19f868b039e0afc21e85490a9a11648f9858b0daa06ec00985a300821e6c0248037007a269c02c8d451a923c4441c805b198500f606e80b101ae3b9c6a58932806f037479480b101ae3b9c0074035805a01d47098f9f002200ac33486891f5a0a6416a825f067e1a2c0e7825323e60fc414c86610c8a0cfc2c586d518a214dc21e854d022606ec2d1804907e235c425d80dd0d96029c01a8af50e0a205c01e803711fa25bc18282fa807b0bac3078eb0806f01041e3803c8057004414c802d05aa097c015402d80220a64016825f23e60e7c184402d805a18e490d402d802200b414a89e523e500b6008833f0d6a47cc2d291f1005a193401b83f0805b47cc00c80110532094c047803f0f360e7c01640378042006403d8c3a805b008400c81bb24f1004603a8011067e065c34e822105aa0e7c327810c80571b140094011867e0374559839f00560dcc1b58aab002200b4936832709d61a2c33f86890db21974234828908c608e41e68fb4805b00ac1bc863d0d6a00b42798120805b03741cf802b06e60dac00883790c7a2acc19f869d0db21b6c32e85a313ca162416a8c67096612bc6cd843903fa226a015c39f005626247788253005a1964728816f0b46468c36380370d3a002477880dd0d6a15342a784eb01ea209c11c925f24dd00de34e86b313123bc412980dd028e0e7c72885a3008226240168ef102de1a74195833f15660a247cf89b70012191406e82530056384c2a9843d09d2025411c81e72316014402483f7004a00dc080800309ae0a2c794805d1e2235146a5806080bb25c44bc855d12e500de06e80411ca2162c01b8059878e0b1c01ecbc5057100de6618f111a8a20e48b582a91d1a40b447682eb04b2352c2668ce2805b3bc41cf86dd160a06ec8d1402b93120e7c7788253139e1a7435991b91ca205bc234814f0cb2168c99591a300da1c643638fba80270e7c8d181bb1145004603584a30911001e4ac85230aa6053c3594005867e037435a86cb00121a7402e8041010a01f49c3803d018e4db400889b702de3e7c0c9800504ce001c26c82890cba004c21e855108d213a4231823903ce00b4015858b03821b2c2d587fb0fd6207401a807f006e0a8c02c825100c62b748cd855f1795016603f89ff01260c3402c40939e0e0564786407f9faa3f2c7e28fc9053e0562031c03708ea0a8c80480599ffe05647f140379fae0bcc7ed40359af235746bd8d6b20d23602015c02b1b0e35ac2ac8d8a805b1acc19680970426011c1be85e509e203443bb916d128a4e24480402b84ce0cfc0158035005a3f4c7b285591f9d00b684d80a9005a17c41ae40359fde3fb47e285f103e900ae31e826701ba1ad401583811be60a5c0d080351f9a426c7f34035805a00a4771402b81f60244664883900fe38d2009c07d010a1d1a003cbb1000b01f4042869d0d6600140a7855308c200da002c69d0d661ad406e833f00120174042807d270e024c130803d068e08e42a989b7087a4db4008865d022605bc04d843b1766018c42c848f000a00d46bc81cb1aed0016004805d0082021403e93870d6a037419f869d01261acc1a38553007a08e49b6865d022605bc04d843b1766018c42c848f079e004421e89b721f2098400380ab0009001e4d3901700b2004c00380650dfa4804015809d084e40a42f88fd080570b94015409b8d3a037435a8d31209a11aa031c07d00ba1a74042833f007a1ad406e8009270e024c11c936d02de1acc1a385530cba044c008843d136e)))) (q (q (ReplayFast.packedGroup 6 0x301a025c18104ad009619e8347036e06fc041400380061544012800500961b84008404b8dc60092019cef515f60cbc54940258006009400280090aa233ec91c80710053153c0bf807f00de46443ed87b9146205f407f4003804a000c06e8005004f04ac0308f30804b009c06e8549236a012c012802900d23fe40d881c7035e06d40d9816900f6050407e80410d160c9493d804b236a000c13e89fa80533bd40138549236a012c012854d01ba000c01481c121a609f4019807b06f601f40da871a8053009c033846b21ca15248da804b004a36c400180dd21e6028c0b48667023a3b4c79c80290a4e4e4c03240a3809600ca033c0270a9246d402580250d6619f433f869f1ae2019c0a8807b0065019e0258027236a152400181c121a600ec13e86c713c9012e2a88027804e012c0a58ff8809736c4013854b02760a1421c4043896e3112013d2db19f6008c8728003004e029c15a40278a8a000c07b893a804b000c09781188047151421c400381ba0e640118db1004a010c0018aff0275000e02180dd07323fe4012802700461cfc08f8553038e06d400140438a8a009408f92da804f03741cc8026804b0374011811f0a92009402181b10e7e15348f280e0808703741cc8ff8804b03741cc8ff901ba0e640218009004a06c479c404381ba0e6408f8033838e3fe2013c1b11ff100960bb80230a9a03741cc8db1023e040c39f8ff9032a479458d8e71091e028c0138cc102bd008e06e83991ff22d3408f89b701ba0e640e381b102ee06bc0da81b31e723e5487990d3004635642a48ad708c2437c87283af0a4e134c07580e90f5e0d24964402381ba0e6408f8e7100460094019806d08ce437a011c0dd073239c408f81b321a6071c0bb80430016089c11590bf00460a7c624404381ba0e640d88f39023e06cc869830d055206bc7ca80b5036a43cc56b90df008641241188c9d1cbe118402590e480870c3413d8067075a0ebc3ab90e522f211842198525021d00fe3718011972e0024612801102fa30a434f8cfb025a3bd406e92cb065a30ac57c8097129616c4160803f0a8a30340838129139a158c1098043030e28bc27a8120807f011c037816a8023066c2a78009184a00fc0088bdf079e066c2a28c0d01ba025c4a58ef515f205740838c8d0252242c4e6837b02460e8c7a1403f8336037404b81a1165e252c2a28c0d007e0024612830106b2041c51781290c7a27349c2819f0b0a0e0409183a302b632020d0c54f0337066c0048c25008e01bc06e8097007e3bd457c82c106b228bc5d8836b02d6252c1a38f3b21c105ae023816b012d066e0048c25008e01bc06e8097007e3bd409183a321ae440c1a38c61129605847704197800a293a0c9c6e10ac10646053817d21d1063e160869900de45420c6cd531d9e02cc76b418592de20e405581759fbe3ac206ac96f1072035478841718d221a4c0fa416b82c23ba205dc2c305822ac201cc03902d6035c05d416b82d6374a0b7c5f101f105ae6e785591add058e67d827482c3091404b415f81463dea0acc5970b2226fa0aac01d12c637fa0a9c5450635051e0a380b7015e035c6e24147828e37340738dd481e31e7451280af155d033e067814f01e2054c05480bb817635ca0a9d1250ab23e72078c0b7015e03c20a7c14f016e02bc6e5414f9bbe02a489440cf80720d7405e80ce828f02f40639122827b136c2a285f90a56472c92e413b81ea43a405b90e4805f17a40178d7108b20a2423090d1219a0a04869412f825e2f644a5412f8b2e04ba099c185038d04be2c8893a824b1b8449e412180c637e208cc42d21e5024e2c1854502ce024c01d8117812604360b3810c822313bc34986f2821304cc81040038a360614001810c81cb031c8758ece8173039405c40f983ea165c5f240f581ea02cc06b8db081eb03d46da40e581ca36ac06390da81cb039c05e8dac819f3ec48a28559228102ee6ec85591bbd02e686f8db101aa439203fc005227d01ae035807f0081000e00190ec8107030c020407980de283a02ac06b02a100e66f18ddd1ae900ae0159017205202cc6c4402b8056031c06b8d8c8057361405b901a804739c485f826f2091000e87985591f2900060048ef500aa000408c85190b0a00ac001852b1bf62eac08884b1002714ac0b080b907c1000e00081190a32153c2c2802b0d3e01342f486010c0a020c06e86b3021204b4002854d0a8a197411281f90046107c132803b08121484666805b021a123c258813b02c2000c491842b016600e2001c3a301ca260c009800300f202ec062cdbf0166442a05dc177118a033c2ac90a91cee0a6c62440799ef23e1470d829b1959000e0018e8f1dbe3b6c76e8e9700f23b1a041c0212396076c0e989670cba0a9a000c463000101562a28456809b153c38c4001805604b428c851d083e000404a81bb0219000608c804d1dea00ac34f854508ae33ec06e854f043a217c0a980050e3204b43d68519164a17a427581b9091e0fac485802302da031472e838304ce17fc15e821700aa000408b405581d209f409186df249603e2000cfe31176000414e82b70ee61dc494492671eaa020c727404d8056151434f8005085a153c38c812d083e115c67d87ad01ba14742908519164a04642f4882d022613ac1f5890b01760874011805505ae0dac2fd825f0099) (q (ReplayFast.packedGroup 6 0xa3c28c83ff00862614793808b11f204f40c481690e96086c8bd8cf10cba00040bc85951305005e001814d035e356405880da802704b400180170b0e00242a68549029a004c12989b7004d004e5d8800301ba005c0ce912d0d861a7c22e846300ce013c00982bd0c0a08946cd4017802e006405081b31dca37ca00cc0191e4d005e00b8003003215240d8869f0c764c0463384e9188a1e5c678813f031208a424d814507c2181200cc003067a1a7c340805b0366454c1e18605045a349200bc003067a1a7c00b868500b606cc01e9152802f1a7c00c83070006007c00b801d001215342a4814d0366382c09680268033000c004854d0a92053400c85c104a6012c013c027104a000c005833d01ba0114527404180822092025c69f060d006600c837b0006002c06e80090a9a15240a6833d000a04b40138a4f104a011636f86e30176247c6d18070804f000c06e854d067a009c04b8a190016084c04b913f173e24ac1ec82f51dd2238442780148083000c00580dd149e0cf436f804101763ba2020c00b0dbe293c89f8b9f162e1b8c00a8a0c803301042a4854d0d3e04b4001801b00320cf406e8253090e0b6434681b5014a06bc04d4041800603740a6854d01fa06bc94d4033813203c2017c00b25e100a61a38002804f1534023400b865a000e77a80030052154400280dd0732009a001c0290aa2000c2a4811d03624d2c0df854d19f6001406e800b005e03e40b482eb1d4500be00181b1037e3fea005c0290aa2000c2a4811d003a33ec110800b0066007c21d8017037a06fc002802f008a04dc32b8041030205a42c681228083001401480030aa215240de811d003a33ec110802f03624d2c2a680dd019a3a8a019c0290a92000c2a88cfb023a007c21d801d0442005c0d881bd269606fc06181b7000a037403881f500c200bc022800b01d2195c09b80bf030202043638e7f008205644e0402999f600140018c310172152c01480330022012c028819101ed01460258033000602e409c813119f630c4014818d0a9e001406e8a9917f60ccc03780c701d5012e0198003017204e40988cfb186200a40c6854b0a9e002400280dd181e30b445480a7018e43a46d680a901d500ce0048033009601fa019c0b90a9e003a014c0b90a9e001441286b30d1e02e400181390a9633ec6188009000a040c06e8051014600cc27780a70a5a1f8c3eb9191079e051c01480770dbe017203bcafd065e2a5a028c0030172152c67d8c31000a0374037804b0022023c0be807700a2031c89180a701ed031e00180b9026204d40db81a30272153c67d800901ba4afc2028dff186a1d4203bc003017206dc09a81310272153c67d8c310012037403b9013257e10142588dff17621d42047ca9916020cbc5d04077822605d2028c99f12fa0cbc4b4404b80de000c05c81b7026a04c409c854f19f630c4004810301ba1b7c04b804b00ee08f411d82bd03ce24d40288a2b01aa265c356897680ef012c359867f000602e409a81310272152c2a78cfb186227740db8009057a031c110817d00324afc4e4808f01a9012e00180b90272153c67d8c310012001403b8221037a4afc025812321f636dc059910280ef000c05c8131026a152c0db81a30d6619f409c854f19f630c4004800501ba08f411d807701b201440de926d0b0e06fc51581230082440487d907b02de440a063d14b036e002400282bd044206f400c92bf06ea023c0d29102817333ec004800301ba1acc35090d5023a055415e89dc816b00e406380b7226644ec2ac8fa481632bfc14780cf013501de143823c80bb025c1978af2800700240018cfb00ee01742a581710aa202c403880b50dbe2e4c5c8818f157902d606e809714c2297c2c980a700de46a2039c07b1be5000e001832100ed017667f800300ee33ec06e805d016a02c4038817f0dbe025c5c98b910b5e01ca05ac077245202c6370807680bb0bc403b400380fe153c001854d00ee33ec02e817d0dc2246a02ec05d0a9e000c2a6854500ee33ec36f89471276029c0b1405d8a9e000c03b80dd01621b7c46a40038a9e15342a2807719f603741cc80ff087201740018c5f22fa02e2001c0030a8a15342a78439038e03741cc80e50a8a153421c854f0d6619f48a183cf09da03d405a405d8a9e071c2c286cb036606d406e83990a9a13ac31d86b30ac606bc397867d00820c3c071805d01e636cc2c8812281ff03741cc854f0a9a151467d80ff0872041c38c81011fe602ac7fe41078a8a33ec2a684390006040406e83990a9a035c7fe410181ba0e647fa40ff81ba153c2a68a1318be38a407f8003015e2d2a07fc0dd0a9e15345098c5f1c520e642a28cfb05122d2c05580a91b5901de002810101fe037408d80ff0aa246d44fe80ff236a152400680ff236a1c842a680ff04e601da080c03f01ff03fc67f807081ff33ec06e810101fe00145d08a65173a247c16085af0aa2153c0bf806f25c9040607f8cfb000a03741cc81070a4a2e845328b9d0b5e01cc0bf854d014e10e479a40df811a037c0b940ff800a2b12066c7cb02020e3464b820f019a05fa075d0e121b602cc6d540e18e321d8a05ad0db09da36b2019c0331731028e0388ae7065e2a02041c19304e1012e0108019009501f60b08213012e269402340698b1a165c00840678d3e0872032cc0f0b22) (ReplayFast.packedGroup 6 0x1c6401b4011802200042a680331ab2151421c801d004600b47de8feb202e38e40218020805b00042a680331ab2151421c801d00060d2406b8e351f723f9c820826f00863f34910829d039607346568c4b0fea3f7424790150ad64072011c0010a9a151421c801d2052406c07384ed20250046000854d006635642a28439003a3bd4021900d002240a480d8fef1f8238f47bb8fd51e2e131c0568031053a072c81f80531c0d00460198d59003a00447de8feb202e38e4010cfd1053a072c8c18b10802300cc6ac801d015e035c71a900b1f723f9c018826f0a42010c41c8c49053a3f32000c0290a9a008c01d854500420014216801d036e00b4015800120560044097403b8a8a153421c854500420014216854d003a00b4015821f000240ac81185591eed00b62a6801d02c900862a68021021a000c06e802d01da13aa016c545004204346b8801d0055008600b807500420254002802d0a9a15146b884eb01b6050c53a402d8006024c04281de8043021c001401d8032022200bc003002e158c04440178a2e153406e854f0a32005c00c815302c900662b18002802f19f42a6804301f600f4024867d0a9a153c02180fb00061aec2a2868b18b61a1c28c80330bc600f46ac8167000a10b428b851b01ba158c275836b121618ec58280e1005a195c31381f5003a0234032817d0b2a3ac44ab80cb13bd0046290802b00023ca2001c0051dea000a003d027205602bc80840038a9a000c008854f038e15140da801901ba004c1d18439000e0104010858d00c6005a010c0212216447456b80ab2201006600c800913dd00662a785450006004c00880dd0a9a127c07489ed02fa10e40da81c7008234a489d858d002f050408681890031000e2a68002800f151407b8010800700442a280f70a8a005c2a7800300da006c219804d12b2055c00380110b1a007680c902b01564042001c007002e151400883a3003a148428e800100763ca400181b7043e05e4074858d205500ee00b801d0002153c1d18406803b151400e4021818a447200ec04101ba059461b8354803317640774007802e01042a280dd085a018c03a816706aa00ec0038164802f153c0208545002e10b403a8167003213b400340198a8a010400b842d00c600ac06e8354802f15142a7804100220e8c00c86830d0e1a2c28c851b018613f40b384fb002e03a413e858d00423564021801d24ba02744b58b37030900860a78f28803b15141d180110082153c00c86830d0e1a2c28c851b02ce13ec00b8d59008640ec92e913904c62cdc24f81831d05005e00b804324ba2cdc00e90088033153c06e80110746006436185850b06147c28e8021002e00f43344021810609f44b582630196060c756401980a200ac2a7802100a200642a280e90082087486a803d1ab2010c30285c104ca2ec416f8982803317a42a783a3005600f46ac803300860064276801c80a301042a280dd15fe016c1aa40218082151406e80211ae210dc02d8d3080430084291802b0a9e13b2010c5450082148400380208023048c2a28011106201c2022c12500e100462a6805104260e8c2a280dd0022025c020854f00be01140648157085a01a4880911d015634541aa910a808b01143bb87830dc22af4045891680bf151428e851908ae0004886803b223a01a429380031e8500ee02f803a80a3084c004913f0a9a153c06e8011012e44843708bb1157a245c503805518720142046c553025e045c275405d8bae0172012c5450a9201bc0bf4003804a000a005c00b06b1022e0058cca81131eb4001408180160dba03ec00b068901ee0058276802b002c00a407780160ab2035c00b0ee9019e060800280c3002c191405d80160d8a02cc00b1dd1015e0058ee680ab002c66e405180164b72027c00b18a5012e0058f8c808b002c94f4043845a000a020c6b1000500f611a80028073002c17140338466000a013c00b0629008623580da803f24ac2c887c08027000c0a68013038d007600e80af0156442200ed0ff01ae43ea00cd0831cf6414481f90c4802f005c00c80af017a370200ccdbd0152446200bd0ff1b6e02dc881401380060cf406e8009029a004c09680170a8a00641e78405230a49b400e89b7083e06bc035805b1e4e007c36f86e3112a010200fc00b002201f43708916803b000c00b85450026002400c89a901ba1014936833d257e0b648c28ad7025a1a7c0198043209a32440da81af1fd232e46844019836a000c096801300321b0c2c3807b09d6062c04f81d9019d00660018017025a004c19e869f003213ac0d881af0c76007465c84311e91007602d8c45098100660018017025a004c0a6801f035e037400c8cb90039007e0018021003e006c2e181b100b208a459e401d800601540678d59046a31fa00cc5450266479465c8055026645f4067401780060534009801909d6154c2c2812d067a00142b181b3036a005c56b8a75051e14640a8808900d206bc01c80b5228a02cc89b4017800605342a9833d01ba1a7c00b833b06aa036c8be8127000d00660018013029a154c2c2812d0d3e49b431d81b5003206bc0a0801d011a356400b8c45085218a200ec003067a03742618d9f08da015c26d85d910761e7458180ab14490066001814d000a06d419e81b30c7649b400985530b0a06c409680dd00121a7c2909369209a))) (q (ReplayFast.packedGroup 5 0x2e00085b10052325c77a800b058248a2003c00702ee49b40068013025a0042005c00102fe00e4007800a80230014003807f24da065c0148ef50032005400889e7158a2b0c03d8a9c802b065c46c891d054a212413e8249002a01f200cc0010052161c06f4011800205fc06882c1000a4c243bb87810f06003c03884ef00aa1a6c33b85b10661003e000817f004a0162006c00102fe000c0cb8b13000a00a477a82c31742246c56089ed0d2a0344984806b00ee02043bb8f550f061d4c0458027240e01c49ad86a10bc9001e003800d000a065c008800f0032265a007c0010a9201c40bf84ef0dbe267c0308016800f00340028003001e001c0088a3100021524038817f025a46443ea91af00362d9c5cb8bff1729006e36f914916d611c45d14011800201fc002801102fd003e000800d00fe00140bf800f00230f640bd86df16cd003e00d812d0aa2003c008401b800628c2006c07f000a003426c801b0306346200dc00102fe01bc0018b93025a2ec4008400d800201fc0bf806f0006065c0068b9316ce04b45ca80110032265c0038c5720410066000817f00ae0b0477a8abc802300045ca80031726004c446817f032e281c0f4804b009e1d640648015132e042c109400d800201fc0bf806f000a3464008800102fe01bc0cb800d00ae0b0408a400d800205fc037800d025a006400383b8803300040bf81090fb61f1c9708b9e802300a4007c00102fe065c36f8a0d123e07a4017400d8006285a005c07102221dda001c19700220b0400c800d001601e4001400b800600640068011032e003c005802905e1002e00c800d02fa065c008806f001616bc16080050052006c49e88e5057a017402b81e711a6190c0d6401b803200340088197001f0344160800e801b000400c8011000a00a40cb800d033200140148f1d003616bc34c86e109de0b0400280290e9233dc47283d921e224b200dc549000a00a4022400d8a9200440cb800304e601c4370854900e200140064019801201fa008c011002f001477a8721158900463708ef52451003e0378058800f018c0394003801e00062a2854d002e008c00892f5206a13ac0ab801d000a10b40038017002200042a6854500464bd481a80190866006c048869f09d6153c00186bb18b6019c0ab8aff0042007c097402380220064000869f0a9e15142a680dd002e000c35d81490046209c3cf903520fe49cc0b6868d0c6e345a011c54d00420074275802a804300442a7854d002e00f42768020803f041400f4021806a01b2008c54d12b200642a78521003a15342a280dd0a3e0c6c0b240018a9e15340008021007a0042010c01712b2) (q (ReplayFast.packedGroup 2 0x1524005894b0002303413980168017002406e86e30005001e06e80090006001400340018002011a003c6e1007d000e000807f02fe000c0cb80070016266c0148ef501a6246c0068ac08017065c000812d02fe00a477a8c97001e002c48e800d1585003e0008c97000a05fc48f8ac5001b0b04139800f00e1) (ReplayFast.packedGroup 0 0x12037400186e1000e03740cb80050aa2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38083 : (runProg 6 (evenMask 217) (s38083,get4 s38083 0) p38083).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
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
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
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
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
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
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h16 h64 h79 h84 h96 h108 h112 h116 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have good : Claims4 f s38083 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3775,(R Z7454 u16 16),(R u1 Z3 1)⟩,⟨(R u84 Z904 84),(R Z5237 u96 96),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1757,Z5791,Z1757,Z1757⟩,⟨(R Z2660 u116 116),(R Z6899 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z269,Z4419,Z7602,Z269⟩,⟨Z1110,Z5384,Z1110,Z1110⟩,⟨Z1905,Z6200,Z1905,Z1905⟩,⟨(R u121 Z2958 121),Z7016,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z492,(R Z4806 u112 112),Z7773,Z492⟩,⟨Z1341,Z5502,Z1341,Z1341⟩,⟨(R u121 Z2123 121),(R Z6528 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3353,(R Z7188 u16 16),Z3353,Z3353⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4967,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 Z1546 126),(R Z5620 u96 96),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2384 126),(R Z6784 u16 16),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3570,Z7325,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3806,(R Z7476 u16 16),(R u65 Z33 65)⟩,⟨(R (R Z969 u67 67) u87 87),Z5284,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1779,(R Z5838 u112 112),Z1779,Z1779⟩,⟨Z2748,Z6926,Z2748,Z2748⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z4531,(R Z7641 u116 116),(R (R u7 Z317 7) u15 15)⟩,⟨(R u7 Z1139 7),Z5420,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1951,Z6268,Z1951,Z1951⟩,⟨(R u124 (R u121 Z3047 121) 124),(R Z7071 u16 16),(R u124 (R u121 Z3047 121) 124),(R u124 (R u121 Z3047 121) 124)⟩⟩,⟨⟨Z548,Z4838,Z7798,Z548⟩,⟨Z1388,Z5528,Z1388,Z1388⟩,⟨(R u108 Z2177 108),Z6628,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3412,Z7217,Z3412,Z3412⟩⟩,⟨⟨Z696,Z4992,Z696,Z696⟩,⟨(R u79 Z1598 79),(R Z5646 u96 96),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u79 Z2440 79),Z6818,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3615,Z7377,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,Z7513,(R u65 Z65 65)⟩,⟨Z1023,(R Z5320 u112 112),Z1023,Z1023⟩,⟨Z1821,Z5992,Z1821,Z1821⟩,⟨(R u126 Z2816 126),Z6950,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4736,Z7699,(R u65 Z427 65)⟩,⟨(R u57 Z1239 57),(R Z5438 u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1975,(R Z6340 u16 16),Z1975,Z1975⟩,⟨(R u126 Z3199 126),Z7097,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u108 Z585 108),Z4878,(R Z7835 u116 116),(R u108 Z585 108)⟩,⟨(R u84 Z1434 84),(R Z5567 u112 112),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2233,Z6713,Z2233,Z2233⟩,⟨Z3451,Z7262,Z3451,Z3451⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z5028,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R u65 Z1695 65),(R Z5687 u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2544 121),(R Z6854 u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3670,(R (R Z7409 u16 16) u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z163,Z4211,(R Z7564 u116 116),Z163⟩,⟨(R (R Z1073 u69 69) u87 87),(R Z5347 u96 96),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R u108 Z1853 108),Z6068,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R u120 (R Z2925 u116 116) 120) u128 128),Z6983,(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R u120 (R Z2925 u116 116) 120) u128 128)⟩⟩,⟨⟨Z472,(R Z4777 u112 112),(R Z7746 u116 116),Z472⟩,⟨(R (R Z1310 u30 30) u58 58),Z5472,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R Z2053 u56 56),Z6448,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z7143 u116 116),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u79 Z626 79),(R Z4945 u112 112),(R u79 Z626 79),(R u79 Z626 79)⟩,⟨Z1481,(R Z5598 u96 96),Z1481,Z1481⟩,⟨(R (R Z2319 u46 46) u61 61),Z6756,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3521,(R Z7290 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z854 65),(R Z5201 u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1736,Z5742,Z1736,Z1736⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z6876 u116 116),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3716,(R Z7431 u16 16),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3783,(R (R Z7459 u16 16) u116 116),(R u1 Z7 1)⟩,⟨Z909,(R Z5241 u96 96),Z909,Z909⟩,⟨Z1761,(R Z5797 u112 112),Z1761,Z1761⟩,⟨Z2669,Z6905,Z2669,Z2669⟩⟩,⟨⟨Z291,(R Z4435 u96 96),Z7612,Z291⟩,⟨Z1116,Z5396,Z1116,Z1116⟩,⟨(R (R Z1921 u69 69) u103 103),Z6216,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨(R u121 Z2962 121),Z7022,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4819 u112 112),Z7777,(R Z514 u15 15)⟩,⟨Z1353,(R Z5511 u96 96),Z1353,Z1353⟩,⟨Z2131,Z6548,Z2131,Z2131⟩,⟨Z3372,(R Z7192 u16 16),Z3372,Z3372⟩⟩,⟨⟨Z681,Z4975,Z681,Z681⟩,⟨Z1557,(R Z5626 u96 96),Z1557,Z1557⟩,⟨(R Z2396 u112 112),(R Z6788 u16 16),(R Z2396 u112 112),(R Z2396 u112 112)⟩,⟨Z3579,Z7337,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3823,(R (R Z7481 u16 16) u116 116),(R u1 Z37 1)⟩,⟨(R u84 Z1001 84),Z5291,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1790,(R Z5846 u112 112),Z1790,Z1790⟩,⟨Z2766,(R Z6932 u16 16),Z2766,Z2766⟩⟩,⟨⟨(R u7 Z340 7),Z4575,Z7654,(R u7 Z340 7)⟩,⟨(R u7 Z1146 7),(R Z5424 u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1956,(R Z6288 u116 116),Z1956,Z1956⟩,⟨(R u121 Z3057 121),(R Z7075 u16 16),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R (R Z569 u16 16) u44 44),Z4850,Z7809,(R (R Z569 u16 16) u44 44)⟩,⟨Z1392,Z5538,Z1392,Z1392⟩,⟨(R Z2210 u44 44),(R Z6648 u116 116),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3424,Z7224,Z3424,Z3424⟩⟩,⟨⟨Z702,Z5001,Z702,Z702⟩,⟨(R u64 Z1615 64),Z5663,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u64 Z2462 64),Z6839,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3635,Z7383,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3997 u96 96),Z7526,(R u65 Z69 65)⟩,⟨Z1032,Z5328,Z1032,Z1032⟩,⟨Z1828,Z6008,Z1828,Z1828⟩,⟨Z2838,Z6961,Z2838,Z2838⟩⟩,⟨⟨Z440,Z4741,Z7712,Z440⟩,⟨(R u121 Z1268 121),Z5446,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u7 Z1986 7),Z6360,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u126 (R Z3210 u122 122) 126) u128 128),Z7112,(R (R u126 (R Z3210 u122 122) 126) u128 128),(R (R u126 (R Z3210 u122 122) 126) u128 128)⟩⟩,⟨⟨Z589,(R Z4885 u112 112),Z589,Z589⟩,⟨Z1447,Z5577,Z1447,Z1447⟩,⟨(R u124 (R u108 Z2276 108) 124),Z6720,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨Z3486,Z7266,Z3486,Z3486⟩⟩,⟨⟨Z811,(R Z5037 u112 112),Z811,Z811⟩,⟨(R u65 Z1703 65),Z5698,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2551 121),Z6858,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3677,(R Z7414 u16 16),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4275,Z7582,(R u84 Z183 84)⟩,⟨Z1077,(R Z5356 u112 112),Z1077,Z1077⟩,⟨(R u108 Z1862 108),Z6092,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R (R u120 (R Z2930 u116 116) 120) u128 128),Z6992,(R (R u120 (R Z2930 u116 116) 120) u128 128),(R (R u120 (R Z2930 u116 116) 120) u128 128)⟩⟩,⟨⟨Z480,(R Z4786 u96 96),(R Z7752 u116 116),Z480⟩,⟨(R (R Z1314 u30 30) u58 58),Z5480,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u120 Z2068 120),Z6464,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z3319,Z7149,Z3319,Z3319⟩⟩,⟨⟨Z632,Z4951,Z632,Z632⟩,⟨Z1490,(R Z5602 u96 96),Z1490,Z1490⟩,⟨Z2326,(R Z6762 u116 116),Z2326,Z2326⟩,⟨Z3530,(R Z7296 u16 16),Z3530,Z3530⟩⟩,⟨⟨Z882,Z5214,Z882,Z882⟩,⟨Z1741,(R Z5754 u112 112),Z1741,Z1741⟩,⟨Z2613,(R Z6886 u16 16),Z2613,Z2613⟩,⟨Z3733,(R Z7438 u16 16),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3793,(R Z7465 u16 16),(R u1 Z16 1)⟩,⟨Z935,(R Z5251 u112 112),Z935,Z935⟩,⟨Z1765,Z5810,Z1765,Z1765⟩,⟨(R (R (R Z2692 u20 20) u56 56) u60 60),Z6911,(R (R (R Z2692 u20 20) u56 56) u60 60),(R (R (R Z2692 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R Z4447 u96 96),Z7620,(R (R Z295 u69 69) u72 72)⟩,⟨Z1123,(R Z5402 u112 112),Z1123,Z1123⟩,⟨Z1925,(R Z6236 u16 16),Z1925,Z1925⟩,⟨(R u57 Z3029 57),Z7047,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u79 Z520 79),(R Z4828 u96 96),Z7782,(R u79 Z520 79)⟩,⟨Z1361,(R Z5515 u96 96),Z1361,Z1361⟩,⟨(R (R Z2160 u44 44) u58 58),Z6580,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3378,(R Z7196 u16 16),Z3378,Z3378⟩⟩,⟨⟨Z686,(R Z4981 u96 96),Z686,Z686⟩,⟨Z1566,(R (R Z5632 u96 96) u112 112),Z1566,Z1566⟩,⟨Z2404,Z6795,Z2404,Z2404⟩,⟨Z3594,Z7355,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3833,Z7492,(R u1 Z41 1)⟩,⟨(R u84 Z1008 84),Z5302,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1805,Z5956,Z1805,Z1805⟩,⟨(R u126 (R u120 Z2800 120) 126),(R Z6937 u16 16),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4623 u112 112),Z7667,(R u1 Z389 1)⟩,⟨Z1196,Z5430,Z1196,Z1196⟩,⟨Z1963,(R Z6304 u16 16),Z1963,Z1963⟩,⟨(R u124 (R u108 Z3107 108) 124),(R (R Z7080 u16 16) u116 116),(R u124 (R u108 Z3107 108) 124),(R u124 (R u108 Z3107 108) 124)⟩⟩,⟨⟨(R u108 Z576 108),Z4862,Z7820,(R u108 Z576 108)⟩,⟨Z1397,(R Z5552 u112 112),Z1397,Z1397⟩,⟨(R u108 Z2216 108),(R Z6668 u116 116),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3430,Z7242,Z3430,Z3430⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z5013,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R u1 Z1666 1),Z5667,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2512 57),Z6843,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3645,(R Z7390 u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4023 u112 112),(R Z7537 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1046,Z5339,Z1046,Z1046⟩,⟨Z1837,Z6028,Z1837,Z1837⟩,⟨(R u120 Z2852 120),Z6974,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨Z456,Z4747,Z7735,Z456⟩,⟨(R u121 Z1276 121),Z5450,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u7 Z1993 7),Z6404,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u64 Z3221 64),Z7131,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z593,Z4921,Z593,Z593⟩,⟨Z1464,(R Z5588 u96 96),Z1464,Z1464⟩,⟨(R u124 (R u108 Z2288 108) 124),(R Z6733 u16 16),(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,⟨Z3498,Z7275,Z3498,Z3498⟩⟩,⟨⟨Z833,Z5043,Z833,Z833⟩,⟨Z1720,(R Z5718 u112 112),Z1720,Z1720⟩,⟨Z2576,Z6864,Z2576,Z2576⟩,⟨Z3691,(R Z7418 u16 16),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4319 u96 96),Z7591,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5366 u112 112),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1879,Z6136,Z1879,Z1879⟩,⟨(R u57 Z2945 57),Z6996,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z484,Z4795,(R Z7757 u116 116),Z484⟩,⟨Z1326,Z5487,Z1326,Z1326⟩,⟨(R u57 Z2089 57),Z6484,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3326,Z7158,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z641 79),Z4955,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1497,(R (R Z5610 u96 96) u112 112),Z1497,Z1497⟩,⟨Z2339,Z6773,Z2339,Z2339⟩,⟨Z3546,(R Z7300 u16 16),Z3546,Z3546⟩⟩,⟨⟨(R u84 Z891 84),Z5223,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1749,(R Z5768 u112 112),Z1749,Z1749⟩,⟨Z2623,Z6890,Z2623,Z2623⟩,⟨Z3739,(R Z7444 u16 16),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3800,(R Z7471 u16 16),(R u65 Z22 65)⟩,⟨(R Z942 u20 20),Z5268,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1771,(R Z5822 u112 112),Z1771,Z1771⟩,⟨(R (R Z2741 u54 54) u61 61),Z6920,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4487 u112 112),(R Z7630 u116 116),(R u7 Z302 7)⟩,⟨Z1128,Z5411,Z1128,Z1128⟩,⟨(R (R Z1945 u46 46) u54 54),Z6252,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z3033 57),Z7062,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4832 u96 96),(R Z7789 u116 116),(R u79 Z532 79)⟩,⟨Z1369,Z5522,Z1369,Z1369⟩,⟨(R u108 Z2164 108),Z6600,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3385,Z7203,Z3385,Z3385⟩⟩,⟨⟨Z691,(R Z4985 u96 96),Z691,Z691⟩,⟨(R Z1579 u15 15),(R Z5638 u96 96),(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨Z2415,Z6811,Z2415,Z2415⟩,⟨Z3609,(R Z7368 u116 116),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3840,Z7505,(R u1 Z45 1)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5315,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R Z1816 u67 67) u103 103),Z5976,(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6941 u16 16),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4671 u112 112),(R Z7676 u116 116),(R u65 Z418 65)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5434 u96 96),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z1971,(R Z6320 u16 16),Z1971,Z1971⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7089,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u108 Z581 108),Z4868,(R Z7825 u116 116),(R u108 Z581 108)⟩,⟨(R u124 Z1424 124),Z5561,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u108 Z2221 108),Z6688,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3445,Z7252,Z3445,Z3445⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z5017,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R u1 Z1678 1),Z5679,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 Z2535 121),Z6849,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3656,(R Z7404 u16 16),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z141,Z4197,Z7547,Z141⟩,⟨Z1058,(R Z5343 u96 96),Z1058,Z1058⟩,⟨(R u108 Z1846 108),(R Z6044 u16 16),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u120 Z2907 120),Z6979,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z465,(R Z4771 u96 96),Z7740,Z465⟩,⟨Z1282,(R Z5457 u112 112),Z1282,Z1282⟩,⟨Z2030,Z6424,Z2030,Z2030⟩,⟨(R Z3259 u128 128),Z7137,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z618,Z4932,Z618,Z618⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5592 u96 96),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2310,Z6742,Z2310,Z2310⟩,⟨Z3505,Z7280,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z847 65),Z5193,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1729,(R Z5732 u112 112),Z1729,Z1729⟩,⟨(R (R Z2585 u54 54) u58 58),Z6869,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3710,(R Z7425 u16 16),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z262,Z4367,Z7596,Z262⟩,⟨Z1104,Z5378,Z1104,Z1104⟩,⟨Z1894,Z6184,Z1894,Z1894⟩,⟨(R u121 Z2954 121),Z7006,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z488,Z4801,(R Z7768 u116 116),Z488⟩,⟨(R Z1337 u122 122),(R Z5493 u112 112),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u121 Z2115 121),Z6508,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3337,(R Z7170 u116 116),Z3337,Z3337⟩⟩,⟨⟨Z657,Z4960,Z657,Z657⟩,⟨(R u126 Z1535 126),(R Z5616 u96 96),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2346,(R Z6780 u16 16),Z2346,Z2346⟩,⟨Z3564,Z7311,Z3564,Z3564⟩⟩,⟨⟨Z899,Z5231,Z899,Z899⟩,⟨Z1753,Z5778,Z1753,Z1753⟩,⟨Z2652,Z6894,Z2652,Z2652⟩,⟨Z3756,(R Z7448 u16 16),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3778,(R Z7455 u16 16),(R u1 Z4 1)⟩,⟨(R u84 Z905 84),(R Z5238 u96 96),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1758,Z5792,Z1758,Z1758⟩,⟨(R Z2661 u116 116),Z6900,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z270,(R Z4427 u96 96),(R Z7603 u116 116),Z270⟩,⟨Z1112,Z5389,Z1112,Z1112⟩,⟨Z1914,Z6204,Z1914,Z1914⟩,⟨(R u121 Z2959 121),Z7017,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z493,Z4812,(R Z7774 u116 116),Z493⟩,⟨Z1346,Z5505,Z1346,Z1346⟩,⟨(R u121 Z2125 121),Z6532,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3355,(R Z7189 u16 16),Z3355,Z3355⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z4968,(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R Z1547 u96 96),(R Z5621 u96 96),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R u126 Z2391 126),(R Z6785 u16 16),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3572,Z7326,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3808,(R (R Z7477 u16 16) u116 116),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u84 Z997 84),(R Z5285 u112 112),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1782,(R Z5839 u112 112),Z1782,Z1782⟩,⟨Z2757,Z6929,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z335 7),Z4539,Z7646,(R u7 Z335 7)⟩,⟨(R u7 Z1141 7),Z5421,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1952,Z6272,Z1952,Z1952⟩,⟨(R u124 (R u121 Z3048 121) 124),(R Z7072 u16 16),(R u124 (R u121 Z3048 121) 124),(R u124 (R u121 Z3048 121) 124)⟩⟩,⟨⟨Z549,Z4839,(R Z7801 u116 116),Z549⟩,⟨Z1389,Z5531,Z1389,Z1389⟩,⟨(R Z2187 u122 122),Z6632,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3413,Z7219,Z3413,Z3413⟩⟩,⟨⟨Z699,Z4994,Z699,Z699⟩,⟨(R (R Z1601 u87 87) u96 96),(R Z5649 u96 96),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R u79 Z2443 79),Z6823,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3620,Z7380,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,Z7515,(R u65 Z66 65)⟩,⟨Z1025,Z5322,Z1025,Z1025⟩,⟨Z1822,Z5996,Z1822,Z1822⟩,⟨(R u126 Z2818 126),Z6952,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4738 u96 96),Z7702,(R u65 Z428 65)⟩,⟨(R u57 Z1242 57),(R Z5439 u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1976,(R (R Z6344 u16 16) u116 116),Z1976,Z1976⟩,⟨(R u126 Z3207 126),Z7101,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z586,Z4882,(R Z7842 u116 116),Z586⟩,⟨(R u124 (R u84 Z1435 84) 124),(R Z5568 u112 112),(R u124 (R u84 Z1435 84) 124),(R u124 (R u84 Z1435 84) 124)⟩,⟨Z2241,(R Z6716 u16 16),Z2241,Z2241⟩,⟨Z3454,(R Z7263 u116 116),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z754 79),(R Z5029 u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u65 Z1698 65),(R Z5688 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2547 121),Z6855,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3671,(R Z7411 u16 16),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4227 u112 112),Z7568,(R Z164 u20 20)⟩,⟨(R Z1074 u69 69),(R Z5348 u96 96),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u108 Z1855 108),Z6076,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6985,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨Z473,Z4780,Z7748,Z473⟩,⟨(R (R Z1311 u30 30) u58 58),Z5473,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R Z2054 u56 56),Z6452,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7145,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R u79 Z628 79),Z4946,(R u79 Z628 79),(R u79 Z628 79)⟩,⟨Z1484,(R Z5599 u96 96),Z1484,Z1484⟩,⟨(R (R Z2320 u46 46) u61 61),Z6757,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3522,(R Z7293 u16 16),Z3522,Z3522⟩⟩,⟨⟨(R u65 Z856 65),Z5207,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1738,Z5746,Z1738,Z1738⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z6881 u116 116),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3718,(R Z7435 u16 16),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3784,(R Z7461 u16 16),(R u1 Z13 1)⟩,⟨Z910,(R Z5243 u96 96),Z910,Z910⟩,⟨Z1762,(R Z5798 u112 112),Z1762,Z1762⟩,⟨(R (R Z2689 u20 20) u56 56),Z6906,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨Z292,(R Z4439 u96 96),Z7615,Z292⟩,⟨Z1118,(R Z5397 u112 112),Z1118,Z1118⟩,⟨(R Z1922 u69 69),Z6224,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u121 Z2963 121),Z7035,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z515 u15 15),Z4825,Z7779,(R Z515 u15 15)⟩,⟨Z1355,(R Z5512 u96 96),Z1355,Z1355⟩,⟨Z2136,Z6560,Z2136,Z2136⟩,⟨Z3373,(R Z7193 u16 16),Z3373,Z3373⟩⟩,⟨⟨Z682,Z4978,Z682,Z682⟩,⟨Z1558,(R Z5627 u96 96),Z1558,Z1558⟩,⟨Z2401,(R Z6790 u16 16),Z2401,Z2401⟩,⟨Z3589,Z7344,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3824,(R (R Z7486 u16 16) u116 116),(R u1 Z38 1)⟩,⟨(R u84 Z1002 84),(R Z5292 u112 112),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1791,(R Z5849 u112 112),Z1791,Z1791⟩,⟨Z2767,(R Z6933 u16 16),Z2767,Z2767⟩⟩,⟨⟨(R u7 Z341 7),Z4591,(R Z7658 u116 116),(R u7 Z341 7)⟩,⟨(R u7 Z1148 7),Z5425,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1957,Z6292,Z1957,Z1957⟩,⟨(R u121 Z3058 121),(R Z7076 u16 16),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z573,(R Z4852 u112 112),(R Z7810 u116 116),Z573⟩,⟨Z1393,(R Z5544 u112 112),Z1393,Z1393⟩,⟨(R Z2212 u44 44),Z6652,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3425,(R Z7225 u116 116),Z3425,Z3425⟩⟩,⟨⟨Z703,(R Z5005 u112 112),Z703,Z703⟩,⟨(R (R Z1627 u16 16) u30 30),Z5664,(R (R Z1627 u16 16) u30 30),(R (R Z1627 u16 16) u30 30)⟩,⟨(R (R (R Z2476 u16 16) u44 44) u46 46),Z6840,(R (R (R Z2476 u16 16) u44 44) u46 46),(R (R (R Z2476 u16 16) u44 44) u46 46)⟩,⟨Z3641,Z7385,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3999 u96 96),Z7531,(R u65 Z70 65)⟩,⟨Z1038,Z5332,Z1038,Z1038⟩,⟨Z1830,Z6012,Z1830,Z1830⟩,⟨Z2839,Z6965,Z2839,Z2839⟩⟩,⟨⟨Z452,(R Z4744 u112 112),Z7720,Z452⟩,⟨(R u121 Z1270 121),(R Z5447 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u7 Z1987 7),Z6368,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3211,(R Z7116 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u108 Z590 108),(R Z4888 u112 112),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1458,Z5580,Z1458,Z1458⟩,⟨(R u124 (R u108 Z2278 108) 124),Z6723,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨Z3489,Z7267,Z3489,Z3489⟩⟩,⟨⟨(R u1 Z814 1),(R Z5038 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1704 65),Z5708,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2556,Z6860,Z2556,Z2556⟩,⟨Z3679,(R Z7415 u16 16),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4283,Z7588,(R u84 Z187 84)⟩,⟨Z1079,Z5357,Z1079,Z1079⟩,⟨(R Z1867 u116 116),Z6100,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u57 Z2939 57),Z6993,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z481,(R Z4792 u112 112),Z7753,Z481⟩,⟨Z1316,(R Z5481 u112 112),Z1316,Z1316⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),Z6468,(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,⟨Z3321,Z7152,Z3321,Z3321⟩⟩,⟨⟨Z635,Z4952,Z635,Z635⟩,⟨Z1494,(R Z5607 u96 96),Z1494,Z1494⟩,⟨Z2330,(R Z6764 u16 16),Z2330,Z2330⟩,⟨Z3531,(R Z7297 u16 16),Z3531,Z3531⟩⟩,⟨⟨(R Z885 u20 20),(R Z5215 u112 112),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1743,Z5760,Z1743,Z1743⟩,⟨Z2616,Z6887,Z2616,Z2616⟩,⟨Z3735,(R Z7439 u16 16),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3794,(R (R Z7466 u16 16) u116 116),(R u1 Z17 1)⟩,⟨(R Z938 u20 20),Z5260,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1767,(R Z5817 u112 112),Z1767,Z1767⟩,⟨Z2719,Z6912,Z2719,Z2719⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R Z4451 u96 96),(R Z7621 u116 116),(R (R Z296 u69 69) u72 72)⟩,⟨Z1124,Z5403,Z1124,Z1124⟩,⟨Z1928,Z6240,Z1928,Z1928⟩,⟨(R u57 Z3030 57),Z7048,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z523,(R Z4829 u96 96),Z7784,Z523⟩,⟨Z1363,(R Z5516 u96 96),Z1363,Z1363⟩,⟨(R (R Z2161 u46 46) u58 58),Z6584,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3380,(R Z7197 u16 16),Z3380,Z3380⟩⟩,⟨⟨Z687,(R Z4982 u96 96),Z687,Z687⟩,⟨Z1571,(R (R Z5633 u96 96) u112 112),Z1571,Z1571⟩,⟨Z2407,Z6801,Z2407,Z2407⟩,⟨Z3595,Z7356,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3835,Z7494,(R u1 Z42 1)⟩,⟨(R u84 Z1010 84),Z5306,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z1813 u67 67) u103 103),Z5964,(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨(R u126 Z2803 126),(R Z6938 u16 16),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4647,(R Z7671 u116 116),(R u1 Z392 1)⟩,⟨(R Z1203 u20 20),(R Z5431 u96 96),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1965,(R Z6308 u16 16),Z1965,Z1965⟩,⟨(R (R u124 (R (R Z3119 u116 116) u122 122) 124) u128 128),Z7083,(R (R u124 (R (R Z3119 u116 116) u122 122) 124) u128 128),(R (R u124 (R (R Z3119 u116 116) u122 122) 124) u128 128)⟩⟩,⟨⟨Z577,Z4863,(R Z7821 u116 116),Z577⟩,⟨Z1400,Z5558,Z1400,Z1400⟩,⟨(R u108 Z2217 108),Z6672,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3433,Z7248,Z3433,Z3433⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R Z5014 u112 112),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R u1 Z1672 1),Z5668,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2516 57),Z6845,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3647,(R Z7398 u16 16),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4059,Z7540,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1047,(R Z5340 u96 96),Z1047,Z1047⟩,⟨(R Z1839 u44 44),Z6032,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u120 Z2853 120),Z6975,(R u120 Z2853 120),(R u120 Z2853 120)⟩⟩,⟨⟨Z459,Z4750,Z7736,Z459⟩,⟨(R u121 Z1277 121),Z5453,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u7 Z1995 7),Z6408,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3231,Z7132,Z3231,Z3231⟩⟩,⟨⟨Z599,(R Z4924 u96 96),Z599,Z599⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5589 u96 96),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R u108 Z2290 108) u112 112),Z6738,(R (R u108 Z2290 108) u112 112),(R (R u108 Z2290 108) u112 112)⟩,⟨Z3500,(R Z7276 u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z840 65),Z5046,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1723,Z5724,Z1723,Z1723⟩,⟨(R (R Z2581 u54 54) u58 58),Z6866,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3696,(R Z7420 u16 16),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4337,Z7592,(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5375 u112 112),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1885,Z6160,Z1885,Z1885⟩,⟨(R u57 Z2946 57),Z7001,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z485,Z4798,Z7760,Z485⟩,⟨Z1328,(R Z5488 u112 112),Z1328,Z1328⟩,⟨(R u57 Z2091 57),(R Z6488 u116 116),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3327,Z7160,Z3327,Z3327⟩⟩,⟨⟨Z644,Z4956,Z644,Z644⟩,⟨Z1498,(R Z5611 u96 96),Z1498,Z1498⟩,⟨Z2342,Z6774,Z2342,Z2342⟩,⟨Z3547,(R Z7301 u16 16),Z3547,Z3547⟩⟩,⟨⟨(R u84 Z892 84),Z5224,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1750,(R Z5769 u112 112),Z1750,Z1750⟩,⟨Z2632,Z6891,Z2632,Z2632⟩,⟨Z3741,(R Z7445 u16 16),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3801,(R (R Z7472 u16 16) u116 116),(R u65 Z23 65)⟩,⟨Z943,(R Z5270 u112 112),Z943,Z943⟩,⟨Z1773,Z5828,Z1773,Z1773⟩,⟨(R (R Z2743 u54 54) u61 61),Z6923,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z305 7),Z4491,Z7631,(R u7 Z305 7)⟩,⟨(R u7 Z1132 7),Z5414,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6256,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z3034 57),(R Z7068 u16 16),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u79 Z538 79),(R Z4833 u96 96),Z7790,(R u79 Z538 79)⟩,⟨Z1370,Z5523,Z1370,Z1370⟩,⟨(R u108 Z2166 108),Z6604,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3386,Z7204,Z3386,Z3386⟩⟩,⟨⟨Z692,(R Z4986 u96 96),Z692,Z692⟩,⟨(R u79 Z1591 79),(R Z5639 u96 96),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R Z2425 u15 15),Z6812,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3610,Z7371,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3841,Z7506,(R u65 Z62 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5317,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R Z1817 u67 67) u103 103),Z5980,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z6943 u16 16),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4679,Z7677,(R u65 Z421 65)⟩,⟨(R (R Z1208 u20 20) u56 56),(R Z5435 u96 96),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨Z1972,(R Z6324 u16 16),Z1972,Z1972⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7090,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u108 Z582 108),(R Z4869 u112 112),(R Z7830 u116 116),(R u108 Z582 108)⟩,⟨(R u84 Z1428 84),Z5562,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u108 Z2222 108),(R Z6704 u116 116),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3446,Z7254,Z3446,Z3446⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z5020,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R u65 Z1689 65),(R Z5680 u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2538 121),Z6850,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3658,(R Z7405 u16 16),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z152,(R Z4201 u96 96),Z7552,Z152⟩,⟨Z1067,(R Z5344 u96 96),Z1067,Z1067⟩,⟨Z1848,Z6048,Z1848,Z1848⟩,⟨(R u120 Z2908 120),(R Z6980 u116 116),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z467,Z4774,Z7741,Z467⟩,⟨Z1288,Z5458,Z1288,Z1288⟩,⟨Z2031,Z6428,Z2031,Z2031⟩,⟨(R Z3260 u128 128),Z7138,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z620 u15 15),Z4936,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1476,(R Z5593 u96 96),Z1476,Z1476⟩,⟨Z2313,Z6743,Z2313,Z2313⟩,⟨Z3506,(R Z7281 u116 116),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z849 65),(R Z5195 u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1730,(R Z5733 u112 112),Z1730,Z1730⟩,⟨(R (R Z2586 u54 54) u58 58),Z6871,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3712,(R Z7426 u16 16),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z265,(R Z4371 u96 96),Z7597,Z265⟩,⟨Z1105,Z5381,Z1105,Z1105⟩,⟨Z1897,Z6188,Z1897,Z1897⟩,⟨(R u121 Z2955 121),(R Z7007 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z489,Z4802,Z7769,Z489⟩,⟨(R Z1338 u122 122),Z5494,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u121 Z2117 121),Z6512,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3339,(R Z7173 u16 16),Z3339,Z3339⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),Z4961,(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨(R u126 Z1536 126),(R Z5617 u96 96),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2347,(R Z6781 u16 16),Z2347,Z2347⟩,⟨Z3566,Z7314,Z3566,Z3566⟩⟩,⟨⟨(R u84 Z901 84),Z5234,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1754,Z5782,Z1754,Z1754⟩,⟨Z2656,Z6895,Z2656,Z2656⟩,⟨Z3759,(R Z7450 u16 16),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3780,(R Z7456 u16 16),(R u1 Z5 1)⟩,⟨(R u84 Z906 84),(R Z5239 u96 96),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1759,Z5795,Z1759,Z1759⟩,⟨(R Z2663 u116 116),(R Z6902 u16 16),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z271,(R Z4431 u96 96),Z7604,Z271⟩,⟨Z1113,(R Z5390 u112 112),Z1113,Z1113⟩,⟨(R (R Z1919 u69 69) u103 103),Z6208,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u121 Z2960 121),Z7019,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z496,(R Z4813 u96 96),Z7775,Z496⟩,⟨Z1347,(R Z5509 u96 96),Z1347,Z1347⟩,⟨(R u121 Z2126 121),Z6536,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3357,(R Z7190 u16 16),Z3357,Z3357⟩⟩,⟨⟨Z679,Z4971,Z679,Z679⟩,⟨Z1553,(R Z5624 u96 96),Z1553,Z1553⟩,⟨(R u126 Z2393 126),(R Z6786 u16 16),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3574,Z7334,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z35,Z3809,(R Z7478 u16 16),Z35⟩,⟨(R u84 Z998 84),Z5286,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1787,(R Z5842 u112 112),Z1787,Z1787⟩,⟨Z2758,(R Z6930 u116 116),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z337 7),Z4555,Z7652,(R u7 Z337 7)⟩,⟨(R u7 Z1143 7),Z5422,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1954,Z6276,Z1954,Z1954⟩,⟨(R u121 Z3055 121),(R Z7073 u16 16),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z554,(R Z4842 u112 112),Z7803,Z554⟩,⟨Z1390,Z5534,Z1390,Z1390⟩,⟨Z2189,Z6636,Z2189,Z2189⟩,⟨Z3415,Z7220,Z3415,Z3415⟩⟩,⟨⟨Z700,(R Z4995 u112 112),Z700,Z700⟩,⟨Z1611,Z5655,Z1611,Z1611⟩,⟨(R u79 Z2446 79),Z6824,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3632,(R Z7381 u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,(R Z7520 u116 116),(R u65 Z67 65)⟩,⟨Z1027,Z5326,Z1027,Z1027⟩,⟨Z1824,Z6000,Z1824,Z1824⟩,⟨Z2825,Z6953,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z430 65),Z4739,(R Z7703 u116 116),(R u65 Z430 65)⟩,⟨(R u57 Z1248 57),(R Z5442 u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u7 Z1981 7),(R Z6348 u16 16),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3208 126),Z7107,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u108 Z587 108),(R Z4883 u112 112),(R Z7846 u116 116),(R u108 Z587 108)⟩,⟨(R u124 Z1436 124),(R Z5571 u112 112),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6717,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨Z3456,Z7264,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z785 79),Z5031,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u65 Z1700 65),(R Z5689 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2548 121),Z6856,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3674,(R Z7412 u16 16),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4239,Z7572,(R Z165 u20 20)⟩,⟨(R (R Z1075 u69 69) u87 87),(R Z5351 u96 96),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨Z1857,Z6080,Z1857,Z1857⟩,⟨(R (R u120 Z2928 120) u128 128),Z6986,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨Z476,Z4783,Z7749,Z476⟩,⟨(R Z1312 u58 58),(R Z5474 u112 112),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R Z2055 u56 56),Z6456,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3317,Z7146,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z629 79),Z4947,(R u79 Z629 79),(R u79 Z629 79)⟩,⟨Z1485,(R Z5600 u96 96),Z1485,Z1485⟩,⟨Z2323,Z6758,Z2323,Z2323⟩,⟨Z3524,(R Z7294 u16 16),Z3524,Z3524⟩⟩,⟨⟨Z859,Z5208,Z859,Z859⟩,⟨Z1739,Z5749,Z1739,Z1739⟩,⟨(R Z2611 u122 122),Z6884,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3719,(R Z7436 u16 16),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3786,(R Z7462 u16 16),(R u1 Z14 1)⟩,⟨Z915,(R Z5246 u96 96),Z915,Z915⟩,⟨Z1763,(R Z5801 u112 112),Z1763,Z1763⟩,⟨(R (R Z2690 u20 20) u60 60),Z6908,(R (R Z2690 u20 20) u60 60),(R (R Z2690 u20 20) u60 60)⟩⟩,⟨⟨Z293,(R (R Z4441 u96 96) u112 112),(R Z7616 u116 116),Z293⟩,⟨Z1119,(R Z5398 u112 112),Z1119,Z1119⟩,⟨(R (R Z1923 u69 69) u103 103),(R Z6228 u116 116),(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7038 u16 16),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4826 u96 96),(R Z7780 u116 116),(R Z518 u15 15)⟩,⟨Z1358,(R Z5513 u96 96),Z1358,Z1358⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6572,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3375,(R Z7194 u16 16),Z3375,Z3375⟩⟩,⟨⟨Z683,(R Z4979 u96 96),Z683,Z683⟩,⟨Z1560,(R Z5628 u96 96),Z1560,Z1560⟩,⟨Z2402,(R (R Z6791 u16 16) u116 116),Z2402,Z2402⟩,⟨Z3591,Z7347,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3825,(R (R Z7488 u16 16) u116 116),(R u1 Z39 1)⟩,⟨(R u84 Z1004 84),(R Z5294 u112 112),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1794,Z5856,Z1794,Z1794⟩,⟨Z2769,(R Z6935 u16 16),Z2769,Z2769⟩⟩,⟨⟨(R u7 Z344 7),(R Z4595 u112 112),Z7659,(R u7 Z344 7)⟩,⟨(R u7 Z1149 7),Z5426,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1959,(R Z6296 u16 16),Z1959,Z1959⟩,⟨(R u121 Z3059 121),(R Z7077 u16 16),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z574,Z4858,(R Z7815 u116 116),Z574⟩,⟨Z1394,Z5550,Z1394,Z1394⟩,⟨(R Z2213 u44 44),Z6656,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3427,Z7227,Z3427,Z3427⟩⟩,⟨⟨Z704,Z5011,Z704,Z704⟩,⟨Z1659,(R Z5665 u112 112),Z1659,Z1659⟩,⟨Z2507,Z6841,Z2507,Z2507⟩,⟨Z3642,(R Z7386 u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4011,Z7532,(R u65 Z71 65)⟩,⟨Z1041,(R Z5333 u112 112),Z1041,Z1041⟩,⟨Z1831,Z6020,Z1831,Z1831⟩,⟨Z2840,Z6968,Z2840,Z2840⟩⟩,⟨⟨Z453,Z4745,Z7733,Z453⟩,⟨(R u121 Z1271 121),Z5448,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u7 Z1990 7),Z6392,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u64 Z3219 64),Z7128,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u108 Z591 108),Z4893,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1459,Z5583,Z1459,Z1459⟩,⟨(R u124 (R u108 Z2282 108) 124),Z6725,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨Z3491,Z7272,Z3491,Z3491⟩⟩,⟨⟨(R u1 Z817 1),(R Z5041 u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1706,(R Z5710 u112 112),Z1706,Z1706⟩,⟨Z2560,(R Z6861 u116 116),Z2560,Z2560⟩,⟨Z3689,(R Z7416 u16 16),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),(R Z4287 u112 112),Z7589,(R (R Z189 u67 67) u72 72)⟩,⟨Z1082,Z5358,Z1082,Z1082⟩,⟨Z1871,(R Z6112 u16 16),Z1871,Z1871⟩,⟨(R u57 Z2940 57),Z6994,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z482,Z4793,Z7754,Z482⟩,⟨Z1319,Z5483,Z1319,Z1319⟩,⟨Z2083,Z6472,Z2083,Z2083⟩,⟨Z3322,Z7153,Z3322,Z3322⟩⟩,⟨⟨(R u79 Z637 79),(R Z4953 u96 96),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1495,(R Z5608 u96 96),Z1495,Z1495⟩,⟨Z2332,Z6771,Z2332,Z2332⟩,⟨Z3533,(R Z7298 u16 16),Z3533,Z3533⟩⟩,⟨⟨(R Z887 u20 20),Z5221,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1744,(R Z5761 u112 112),Z1744,Z1744⟩,⟨Z2619,Z6888,Z2619,Z2619⟩,⟨Z3737,(R Z7441 u16 16),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3795,(R Z7468 u16 16),(R u1 Z18 1)⟩,⟨(R Z940 u20 20),(R Z5261 u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1768,(R Z5818 u112 112),Z1768,Z1768⟩,⟨Z2735,Z6916,Z2735,Z2735⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R Z4465 u96 96),Z7622,(R (R Z297 u69 69) u72 72)⟩,⟨Z1125,Z5404,Z1125,Z1125⟩,⟨Z1931,Z6244,Z1931,Z1931⟩,⟨(R u57 Z3031 57),(R Z7053 u16 16),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4830 u96 96),(R Z7785 u116 116),(R u79 Z526 79)⟩,⟨Z1364,(R Z5517 u96 96),Z1364,Z1364⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6592,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3382,(R Z7199 u16 16),Z3382,Z3382⟩⟩,⟨⟨Z689,(R Z4983 u96 96),Z689,Z689⟩,⟨(R Z1574 u15 15),(R (R Z5634 u96 96) u112 112),(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨Z2412,Z6808,Z2412,Z2412⟩,⟨Z3596,Z7357,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3837,Z7495,(R u1 Z43 1)⟩,⟨(R u84 Z1013 84),Z5309,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z1814 u67 67) u103 103),Z5968,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u126 Z2806 126),(R Z6939 u16 16),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4651 u112 112),Z7673,(R u1 Z398 1)⟩,⟨(R (R Z1204 u20 20) u56 56),(R Z5432 u96 96),(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨Z1966,(R Z6312 u16 16),Z1966,Z1966⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7084,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u108 Z579 108),Z4864,Z7822,(R u108 Z579 108)⟩,⟨Z1406,(R Z5559 u112 112),Z1406,Z1406⟩,⟨(R u108 Z2219 108),Z6680,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3441,Z7250,Z3441,Z3441⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z5015,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R u1 Z1675 1),Z5672,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2518 57),(R Z6846 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3649,(R Z7400 u16 16),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4071 u96 96),Z7543,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1049,(R Z5341 u96 96),Z1049,Z1049⟩,⟨(R Z1840 u44 44),Z6036,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u120 Z2856 120),Z6976,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨Z461,Z4768,Z7738,Z461⟩,⟨(R u121 Z1279 121),Z5455,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u7 Z1996 7),Z6412,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3257,Z7134,Z3257,Z3257⟩⟩,⟨⟨Z605,Z4927,Z605,Z605⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5590 u96 96),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2295,Z6739,Z2295,Z2295⟩,⟨Z3501,Z7277,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z843 65),Z5050,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1724,(R Z5725 u112 112),Z1724,Z1724⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6867 u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3707,(R (R Z7421 u16 16) u116 116),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4339,Z7594,(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5376,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1888,Z6172,Z1888,Z1888⟩,⟨(R u57 Z2947 57),Z7002,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z486,Z4799,(R Z7761 u116 116),Z486⟩,⟨Z1331,(R Z5489 u112 112),Z1331,Z1331⟩,⟨(R u57 Z2095 57),Z6492,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3328,(R Z7161 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R Z650 u69 69),Z4957,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1499,(R Z5612 u96 96),Z1499,Z1499⟩,⟨Z2344,(R Z6777 u116 116),Z2344,Z2344⟩,⟨Z3550,(R Z7302 u16 16),Z3550,Z3550⟩⟩,⟨⟨(R u84 Z894 84),Z5227,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1751,(R Z5770 u112 112),Z1751,Z1751⟩,⟨Z2634,Z6892,Z2634,Z2634⟩,⟨Z3753,(R Z7446 u16 16),Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3803,(R Z7473 u16 16),(R u65 Z31 65)⟩,⟨(R u84 Z947 84),Z5277,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1776,Z5831,Z1776,Z1776⟩,⟨(R (R Z2744 u54 54) u61 61),Z6924,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z306 7),Z4499,Z7636,(R u7 Z306 7)⟩,⟨(R u7 Z1135 7),(R Z5418 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6260,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u124 (R u121 Z3045 121) 124),(R Z7069 u16 16),(R u124 (R u121 Z3045 121) 124),(R u124 (R u121 Z3045 121) 124)⟩⟩,⟨⟨(R Z543 u67 67),(R Z4834 u96 96),(R Z7794 u116 116),(R Z543 u67 67)⟩,⟨Z1372,Z5524,Z1372,Z1372⟩,⟨(R u108 Z2173 108),Z6608,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3388,Z7209,Z3388,Z3388⟩⟩,⟨⟨Z693,(R Z4987 u96 96),Z693,Z693⟩,⟨Z1592,(R Z5642 u96 96),Z1592,Z1592⟩,⟨(R Z2427 u15 15),Z6813,(R Z2427 u15 15),(R Z2427 u15 15)⟩,⟨Z3611,Z7372,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,Z7507,(R u65 Z63 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5318,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1818,Z5984,Z1818,Z1818⟩,⟨(R u126 (R u120 Z2813 120) 126),(R (R Z6944 u16 16) u116 116),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4691,(R Z7680 u116 116),(R u65 Z422 65)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R (R Z5436 u96 96) u112 112),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z1973,(R Z6328 u16 16),Z1973,Z1973⟩,⟨(R u126 Z3197 126),Z7092,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z583,Z4875,Z7831,Z583⟩,⟨(R u124 (R u84 Z1429 84) 124),Z5565,(R u124 (R u84 Z1429 84) 124),(R u124 (R u84 Z1429 84) 124)⟩,⟨(R u108 Z2223 108),Z6708,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3447,Z7258,Z3447,Z3447⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z5021,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R u65 Z1692 65),Z5683,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2541 121),Z6851,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3661,(R Z7406 u16 16),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z159,(R Z4203 u96 96),(R Z7555 u116 116),Z159⟩,⟨(R (R Z1070 u69 69) u87 87),(R (R Z5345 u96 96) u112 112),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u108 Z1849 108),Z6056,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u120 Z2914 120),Z6981,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z469,Z4775,Z7742,Z469⟩,⟨Z1291,Z5463,Z1291,Z1291⟩,⟨Z2041,Z6440,Z2041,Z2041⟩,⟨(R Z3261 u128 128),Z7139,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z621 u15 15),Z4937,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1478,(R Z5594 u96 96),Z1478,Z1478⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6749 u16 16),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3517,Z7282,Z3517,Z3517⟩⟩,⟨⟨(R u65 Z851 65),Z5198,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1734,(R Z5734 u112 112),Z1734,Z1734⟩,⟨Z2596,(R Z6872 u116 116),Z2596,Z2596⟩,⟨Z3713,(R Z7427 u16 16),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z267,Z4383,Z7598,Z267⟩,⟨Z1107,Z5382,Z1107,Z1107⟩,⟨Z1902,Z6192,Z1902,Z1902⟩,⟨(R u121 Z2956 121),Z7008,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z490,Z4803,Z7770,Z490⟩,⟨(R Z1339 u122 122),Z5498,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u121 Z2119 121),Z6516,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3351,Z7179,Z3351,Z3351⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z4965,(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u126 Z1544 126),(R (R Z5618 u96 96) u112 112),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2380 126),(R Z6782 u16 16),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3568,Z7322,Z3568,Z3568⟩⟩,⟨⟨(R u84 Z902 84),(R Z5235 u96 96),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1755,(R Z5789 u112 112),Z1755,Z1755⟩,⟨Z2657,Z6896,Z2657,Z2657⟩,⟨Z3762,(R (R Z7451 u16 16) u116 116),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3782,(R Z7458 u16 16),(R u1 Z6 1)⟩,⟨Z908,(R (R Z5240 u96 96) u112 112),Z908,Z908⟩,⟨Z1760,(R Z5796 u112 112),Z1760,Z1760⟩,⟨Z2665,Z6903,Z2665,Z2665⟩⟩,⟨⟨Z290,(R Z4433 u96 96),Z7606,Z290⟩,⟨Z1114,Z5392,Z1114,Z1114⟩,⟨(R (R Z1920 u69 69) u103 103),Z6212,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R u121 Z2961 121),Z7021,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z503,Z4814,Z7776,Z503⟩,⟨Z1349,(R Z5510 u96 96),Z1349,Z1349⟩,⟨(R u121 Z2128 121),Z6544,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3359,(R Z7191 u16 16),Z3359,Z3359⟩⟩,⟨⟨Z680,(R Z4972 u112 112),Z680,Z680⟩,⟨Z1554,(R (R Z5625 u96 96) u112 112),Z1554,Z1554⟩,⟨(R u126 Z2394 126),(R Z6787 u16 16),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3575,Z7336,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3821,(R Z7480 u16 16),(R u1 Z36 1)⟩,⟨(R u84 Z999 84),Z5287,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1788,(R Z5843 u112 112),Z1788,Z1788⟩,⟨Z2761,Z6931,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z338 7),Z4559,Z7653,(R u7 Z338 7)⟩,⟨(R u7 Z1145 7),Z5423,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1955,Z6284,Z1955,Z1955⟩,⟨(R u121 Z3056 121),(R Z7074 u16 16),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z560,Z4848,(R Z7806 u116 116),Z560⟩,⟨Z1391,(R Z5535 u112 112),Z1391,Z1391⟩,⟨Z2207,Z6644,Z2207,Z2207⟩,⟨Z3422,Z7221,Z3422,Z3422⟩⟩,⟨⟨Z701,Z4996,Z701,Z701⟩,⟨(R u64 Z1613 64),(R Z5656 u112 112),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R (R Z2448 u103 103) u112 112),Z6833,(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3633,Z7382,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,Z7525,(R u65 Z68 65)⟩,⟨Z1028,(R Z5327 u96 96),Z1028,Z1028⟩,⟨Z1825,Z6004,Z1825,Z1825⟩,⟨Z2836,(R Z6957 u116 116),Z2836,Z2836⟩⟩,⟨⟨Z436,Z4740,Z7704,Z436⟩,⟨(R u57 Z1253 57),Z5444,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u7 Z1984 7),Z6356,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3209 126),Z7109,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u108 Z588 108),(R Z4884 u112 112),(R Z7852 u116 116),(R u108 Z588 108)⟩,⟨(R u124 (R u84 Z1440 84) 124),Z5576,(R u124 (R u84 Z1440 84) 124),(R u124 (R u84 Z1440 84) 124)⟩,⟨(R u108 Z2272 108),Z6719,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3458,Z7265,Z3458,Z3458⟩⟩,⟨⟨(R (R (R Z810 u72 72) u96 96) u112 112),Z5035,(R (R (R Z810 u72 72) u96 96) u112 112),(R (R (R Z810 u72 72) u96 96) u112 112)⟩,⟨(R u65 Z1701 65),(R Z5692 u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2550 121),Z6857,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3675,(R Z7413 u16 16),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4263 u96 96),Z7578,(R Z166 u20 20)⟩,⟨Z1076,Z5353,Z1076,Z1076⟩,⟨(R u108 Z1859 108),Z6084,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),(R Z6990 u116 116),(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩⟩,⟨⟨Z478,Z4784,Z7751,Z478⟩,⟨(R (R Z1313 u30 30) u58 58),Z5475,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2056 u56 56),Z6460,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z3318,Z7147,Z3318,Z3318⟩⟩,⟨⟨Z631,Z4948,Z631,Z631⟩,⟨Z1487,(R (R Z5601 u96 96) u112 112),Z1487,Z1487⟩,⟨Z2325,Z6759,Z2325,Z2325⟩,⟨Z3527,(R Z7295 u16 16),Z3527,Z3527⟩⟩,⟨⟨Z864,(R Z5209 u96 96),Z864,Z864⟩,⟨Z1740,Z5753,Z1740,Z1740⟩,⟨(R (R Z2612 u116 116) u122 122),Z6885,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3722,(R Z7437 u16 16),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3789,(R Z7463 u16 16),(R u1 Z15 1)⟩,⟨Z917,Z5248,Z917,Z917⟩,⟨Z1764,Z5806,Z1764,Z1764⟩,⟨(R (R (R Z2691 u20 20) u56 56) u60 60),Z6909,(R (R (R Z2691 u20 20) u56 56) u60 60),(R (R (R Z2691 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4443 u96 96) u112 112),Z7618,(R (R Z294 u69 69) u72 72)⟩,⟨Z1121,(R Z5399 u112 112),Z1121,Z1121⟩,⟨Z1924,Z6232,Z1924,Z1924⟩,⟨Z3018,Z7044,Z3018,Z3018⟩⟩,⟨⟨(R Z519 u15 15),(R Z4827 u96 96),Z7781,(R Z519 u15 15)⟩,⟨Z1360,(R (R Z5514 u96 96) u112 112),Z1360,Z1360⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6576,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3376,(R Z7195 u16 16),Z3376,Z3376⟩⟩,⟨⟨Z685,(R Z4980 u96 96),Z685,Z685⟩,⟨Z1564,(R Z5631 u96 96),Z1564,Z1564⟩,⟨Z2403,Z6794,Z2403,Z2403⟩,⟨Z3593,Z7353,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3830,Z7491,(R u1 Z40 1)⟩,⟨(R u84 Z1007 84),(R Z5297 u112 112),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1799,Z5859,Z1799,Z1799⟩,⟨Z2770,(R Z6936 u16 16),Z2770,Z2770⟩⟩,⟨⟨Z387,Z4619,Z7661,Z387⟩,⟨Z1182,Z5427,Z1182,Z1182⟩,⟨Z1961,(R Z6300 u16 16),Z1961,Z1961⟩,⟨(R u121 Z3060 121),(R Z7079 u16 16),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z575,(R Z4861 u112 112),Z7818,Z575⟩,⟨Z1395,Z5551,Z1395,Z1395⟩,⟨(R Z2214 u44 44),Z6664,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3428,Z7232,Z3428,Z3428⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z5012,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R u1 Z1663 1),Z5666,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2509 57),Z6842,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3644,Z7387,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z87,(R Z4021 u112 112),Z7533,Z87⟩,⟨Z1044,Z5335,Z1044,Z1044⟩,⟨Z1834,(R Z6024 u116 116),Z1834,Z1834⟩,⟨(R Z2850 u56 56),Z6973,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z454,Z4746,Z7734,Z454⟩,⟨(R u121 Z1274 121),Z5449,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u7 Z1992 7),Z6400,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u64 Z3220 64),Z7130,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u108 Z592 108),Z4897,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1461,(R Z5587 u96 96),Z1461,Z1461⟩,⟨(R u124 (R u108 Z2284 108) 124),Z6726,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨Z3495,Z7273,Z3495,Z3495⟩⟩,⟨⟨(R u1 Z823 1),Z5042,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1712,Z5717,Z1712,Z1712⟩,⟨Z2570,Z6863,Z2570,Z2570⟩,⟨Z3690,(R Z7417 u16 16),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4311,Z7590,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1088,Z5362,Z1088,Z1088⟩,⟨Z1876,Z6124,Z1876,Z1876⟩,⟨(R u57 Z2941 57),Z6995,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z483,Z4794,Z7756,Z483⟩,⟨Z1322,Z5484,Z1322,Z1322⟩,⟨(R u57 Z2086 57),Z6476,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3325,(R Z7156 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z638 79),Z4954,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1496,(R Z5609 u96 96),Z1496,Z1496⟩,⟨Z2336,Z6772,Z2336,Z2336⟩,⟨Z3545,(R Z7299 u16 16),Z3545,Z3545⟩⟩,⟨⟨(R Z888 u20 20),(R Z5222 u96 96),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1746,Z5764,Z1746,Z1746⟩,⟨Z2620,Z6889,Z2620,Z2620⟩,⟨Z3738,(R (R Z7442 u16 16) u116 116),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3799,(R Z7469 u16 16),(R u65 Z21 65)⟩,⟨(R Z941 u20 20),Z5267,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1770,(R Z5819 u112 112),Z1770,Z1770⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6917 u16 16),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R Z298 u69 69),(R Z4467 u96 96),(R Z7625 u116 116),(R Z298 u69 69)⟩,⟨Z1126,Z5407,Z1126,Z1126⟩,⟨Z1937,Z6248,Z1937,Z1937⟩,⟨(R u57 Z3032 57),Z7059,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u79 Z531 79),(R (R Z4831 u96 96) u112 112),Z7786,(R u79 Z531 79)⟩,⟨Z1365,(R Z5520 u96 96),Z1365,Z1365⟩,⟨(R u108 Z2163 108),(R Z6596 u116 116),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z3384,(R (R Z7200 u16 16) u116 116),Z3384,Z3384⟩⟩,⟨⟨Z690,(R (R Z4984 u96 96) u112 112),Z690,Z690⟩,⟨(R Z1578 u15 15),(R (R Z5637 u96 96) u112 112),(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨Z2413,Z6809,Z2413,Z2413⟩,⟨Z3608,Z7364,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3839,Z7496,(R u1 Z44 1)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5314 u96 96),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R Z1815 u67 67),(R Z5972 u16 16),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u126 Z2807 126),(R Z6940 u16 16),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4655 u112 112),Z7675,(R u65 Z415 65)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5433 u96 96),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z1969,(R Z6316 u16 16),Z1969,Z1969⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7086,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z580,Z4867,Z7824,Z580⟩,⟨(R u84 Z1422 84),Z5560,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u108 Z2220 108),(R Z6684 u116 116),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3443,Z7251,Z3443,Z3443⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z5016,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R u1 Z1677 1),(R Z5673 u112 112),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u57 Z2521 57),Z6848,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3651,(R Z7402 u16 16),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4095 u112 112),Z7546,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1054,(R Z5342 u96 96),Z1054,Z1054⟩,⟨Z1845,Z6040,Z1845,Z1845⟩,⟨(R (R Z2877 u87 87) u103 103),Z6977,(R (R Z2877 u87 87) u103 103),(R (R Z2877 u87 87) u103 103)⟩⟩,⟨⟨Z462,Z4769,(R Z7739 u116 116),Z462⟩,⟨(R u121 Z1280 121),Z5456,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u7 Z1997 7),Z6416,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3258 u128 128),(R Z7135 u116 116),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z609,Z4928,Z609,Z609⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5591 u96 96) u112 112),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2308,Z6741,Z2308,Z2308⟩,⟨Z3503,Z7278,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z845 65),Z5053,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1726,Z5731,Z1726,Z1726⟩,⟨(R Z2584 u58 58),Z6868,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3708,(R Z7423 u16 16),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z247,(R Z4343 u112 112),(R Z7595 u116 116),Z247⟩,⟨Z1103,Z5377,Z1103,Z1103⟩,⟨Z1893,(R Z6176 u16 16),Z1893,Z1893⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7003,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z487,(R Z4800 u96 96),(R Z7766 u116 116),Z487⟩,⟨(R Z1336 u122 122),(R Z5490 u112 112),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u121 Z2112 121),Z6500,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3331,Z7162,Z3331,Z3331⟩⟩,⟨⟨Z652,(R Z4959 u112 112),Z652,Z652⟩,⟨(R u126 Z1533 126),(R Z5613 u96 96),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2345,(R Z6779 u16 16),Z2345,Z2345⟩,⟨Z3563,(R (R Z7305 u16 16) u116 116),Z3563,Z3563⟩⟩,⟨⟨Z897,(R Z5228 u112 112),Z897,Z897⟩,⟨Z1752,(R Z5773 u112 112),Z1752,Z1752⟩,⟨Z2635,Z6893,Z2635,Z2635⟩,⟨Z3754,(R Z7447 u16 16),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3805,(R Z7474 u16 16),(R u65 Z32 65)⟩,⟨(R u84 Z952 84),(R Z5278 u112 112),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1777,Z5834,Z1777,Z1777⟩,⟨(R Z2745 u61 61),Z6925,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4527 u112 112),Z7637,(R u7 Z316 7)⟩,⟨(R u7 Z1137 7),Z5419,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6264,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u124 (R u121 Z3046 121) 124),(R Z7070 u16 16),(R u124 (R u121 Z3046 121) 124),(R u124 (R u121 Z3046 121) 124)⟩⟩,⟨⟨Z546,(R Z4837 u96 96),(R Z7796 u116 116),Z546⟩,⟨Z1377,(R Z5525 u112 112),Z1377,Z1377⟩,⟨(R u108 Z2175 108),Z6620,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3390,(R Z7213 u116 116),Z3390,Z3390⟩⟩,⟨⟨Z695,(R Z4990 u96 96),Z695,Z695⟩,⟨(R u79 Z1595 79),(R Z5643 u96 96),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2439,Z6817,Z2439,Z2439⟩,⟨Z3613,(R Z7375 u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3861,(R Z7510 u116 116),(R u65 Z64 65)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5319,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1819,Z5988,Z1819,Z1819⟩,⟨(R u126 Z2815 126),Z6947,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4734,Z7692,(R u65 Z424 65)⟩,⟨Z1235,(R Z5437 u96 96),Z1235,Z1235⟩,⟨Z1974,(R Z6332 u16 16),Z1974,Z1974⟩,⟨(R u126 Z3198 126),Z7095,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z584,(R Z4876 u112 112),Z7834,Z584⟩,⟨(R u124 Z1430 124),(R Z5566 u112 112),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u108 Z2224 108),(R Z6712 u116 116),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3449,Z7259,Z3449,Z3449⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R Z5022 u112 112),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R u65 Z1694 65),Z5686,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2542 121),Z6853,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3663,(R Z7408 u16 16),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4207,(R Z7559 u116 116),(R Z162 u20 20)⟩,⟨(R (R Z1072 u69 69) u87 87),(R Z5346 u96 96),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z1851,Z6060,Z1851,Z1851⟩,⟨(R u120 Z2920 120),Z6982,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨Z470,Z4776,Z7743,Z470⟩,⟨Z1302,(R Z5466 u112 112),Z1302,Z1302⟩,⟨Z2052,(R Z6444 u116 116),Z2052,Z2052⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7142,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R Z625 u15 15),(R Z4939 u96 96),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1479,(R Z5597 u96 96),Z1479,Z1479⟩,⟨(R (R Z2318 u46 46) u61 61),Z6755,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3519,(R Z7285 u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z853 65),Z5199,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1735,(R Z5737 u112 112),Z1735,Z1735⟩,⟨(R (R Z2607 u116 116) u122 122),Z6875,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3715,(R Z7428 u16 16),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z268,Z4387,Z7599,Z268⟩,⟨Z1108,(R Z5383 u112 112),Z1108,Z1108⟩,⟨Z1903,Z6196,Z1903,Z1903⟩,⟨(R u121 Z2957 121),Z7010,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z491,Z4805,Z7771,Z491⟩,⟨(R Z1340 u122 122),Z5499,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u121 Z2121 121),Z6524,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3352,Z7182,Z3352,Z3352⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z4966 u96 96),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u126 Z1545 126),(R Z5619 u96 96),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u126 Z2382 126),(R Z6783 u16 16),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3569,Z7323,Z3569,Z3569⟩⟩,⟨⟨(R u84 Z903 84),(R Z5236 u96 96),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1756,Z5790,Z1756,Z1756⟩,⟨Z2658,Z6898,Z2658,Z2658⟩,⟨Z3763,(R Z7453 u16 16),Z3763,Z3763⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38083 ok38083)
