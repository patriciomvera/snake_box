import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s31879 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 131949851967495) (lf 90117) (lf 90117)) (node (lf 11476983971) (lf 1080962874132135988) (lf 11476983971) (lf 11476983971)) (node (lf 1712325) (lf 1130484879725854732) (lf 1712325) (lf 1712325)) (lf 15906676941)) (node (node (lf 918828891648401540) (lf 8265105198911463276568) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 58827831877675) (lf 8634058111277509328950) (lf 58827831877675) (lf 58827831877675)) (node (lf 1712209) (lf 1130525562998865952) (lf 1712209) (lf 1712209)) (lf 2023543)) (node (node (lf 117110136283283) (lf 117653516009500) (lf 117110136283283) (lf 117110136283283)) (node (lf 132503030849709) (lf 1008918473160097856) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526963769429) (lf 1130534362313244752) (lf 66526963769429) (lf 66526963769429)) (lf 3293453)) (node (node (lf 120407194820755) (lf 8043600165833586163756) (lf 120407194820755) (lf 120407194820755)) (node (lf 434205) (lf 9150593983432754987092) (lf 434205) (lf 434205)) (node (lf 15772459235) (lf 1071946878650351652) (lf 15772459235) (lf 15772459235)) (lf 3424613))) (node (node (node (lf 106663500726404) (lf 7822194189957278826520) (lf 106663500726404) (lf 106663500726404)) (node (lf 15369347237) (lf 8855419039062914973748) (lf 15369347237) (lf 15369347237)) (node (lf 99739700883462732043010058) (lf 1130491477332590612) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 110621361574202983892762670)) (node (node (lf 1695919) (lf 8634103130781108699160) (lf 1695919) (lf 1695919)) (node (lf 3288703019) (lf 125351036977210) (lf 3288703019) (lf 3288703019)) (node (lf 16175079633) (lf 1130507971215212582) (lf 16175079633) (lf 16175079633)) (lf 2039929)) (node (node (lf 84023517546408279781031942) (lf 128649974513692) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12282388643) (lf 1080981565829988416) (lf 12282388643) (lf 12282388643)) (node (lf 15101305037) (lf 1044909887320686600) (lf 15101305037) (lf 15101305037)) (lf 3244315)) (node (node (lf 4228128799) (lf 1035922479140831276) (lf 4228128799) (lf 4228128799)) (node (lf 96114251522628260181950494) (lf 1053959969005453398) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 9003074085041038983332) (lf 999903583229689918) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3391859))) (node (node (node (lf 11074183301) (lf 7822239225953552613400) (lf 11074183301) (lf 11074183301)) (node (lf 12282290339) (lf 1008906378532044854) (lf 12282290339) (lf 12282290339)) (node (lf 42336231399437) (lf 138001058545686) (lf 42336231399437) (lf 42336231399437)) (lf 1657386792662138928)) (node (node (lf 14026940557) (lf 1035922479140667420) (lf 14026940557) (lf 14026940557)) (node (lf 3288719399) (lf 1117009263874179130) (lf 3288719399) (lf 3288719399)) (node (lf 14430134467) (lf 138001058758704) (lf 14430134467) (lf 14430134467)) (lf 2105565)) (node (node (lf 18143619768329) (lf 1008923970718318620) (lf 18143619768329) (lf 18143619768329)) (node (lf 11437512780695877238806) (lf 1053967664244621376) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123710025195735) (lf 855765298966937620) (lf 123710025195735) (lf 123710025195735)) (lf 3244331)) (node (node (lf 14966841503) (lf 9150566939844758159404) (lf 14966841503) (lf 14966841503)) (node (lf 1859779) (lf 1035953267077333092) (lf 1859779) (lf 1859779)) (node (lf 66527500755045) (lf 1044946171204403274) (lf 66527500755045) (lf 66527500755045)) (lf 3473791))) (node (node (node (lf 1253513) (lf 1026904284635594776) (lf 1253513) (lf 1253513)) (node (lf 12416589989) (lf 1116992771199598646) (lf 12416589989) (lf 12416589989)) (node (lf 5436465227) (lf 1130514567479771162) (lf 5436465227) (lf 5436465227)) (lf 2007219)) (node (node (lf 14161191059) (lf 98964502642716) (lf 14161191059) (lf 14161191059)) (node (lf 12819226791) (lf 1035953265466703930) (lf 12819226791) (lf 12819226791)) (node (lf 1098999269653250196) (lf 1130514569895690302) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3260675)) (node (node (lf 101715631349909) (lf 1080989262411497500) (lf 101715631349909) (lf 101715631349909)) (node (lf 136901614297241) (lf 8855464088253328293964) (lf 136901614297241) (lf 136901614297241)) (node (lf 1585320401054597152) (lf 1044917583902081046) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3178833)) (node (node (lf 87046201075363972919787536) (lf 7896026217641687826484) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 15369674949) (lf 1130485978969063432) (lf 15369674949) (lf 15369674949)) (lf 2040041) (lf 112155286781959)))) (node (node (node (node (lf 286727) (lf 83566776254488) (lf 286727) (lf 286727)) (node (lf 8338730055520019054755) (lf 7896161325630509187124) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1908873) (lf 1130493675819008012) (lf 1908873) (lf 1908873)) (lf 62129856929895)) (node (node (lf 253969) (lf 8855401009271242670104) (lf 253969) (lf 253969)) (node (lf 90068884532267569981440010) (lf 1026920779055136822) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12396716465226540220432) (lf 1130496975964553252) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 8121147447)) (node (node (lf 117110136283269) (lf 126450682773532) (lf 117110136283269) (lf 117110136283269)) (node (lf 132503030833297) (lf 1008922871206674496) (lf 132503030833297) (lf 132503030833297)) (node (lf 1794139) (lf 1130534363252768862) (lf 1794139) (lf 1794139)) (lf 3260687)) (node (node (lf 119857371898002) (lf 954857684640153644) (lf 119857371898002) (lf 119857371898002)) (node (lf 35738356244511) (lf 8634058128869695373398) (lf 35738356244511) (lf 35738356244511)) (node (lf 15772442787) (lf 999900283755282474) (lf 15772442787) (lf 15772442787)) (lf 3408231))) (node (node (node (lf 2483101701) (lf 774702707247513624) (lf 2483101701) (lf 2483101701)) (node (lf 99517413499013) (lf 1008905281033994292) (lf 99517413499013) (lf 99517413499013)) (node (lf 120410282221763) (lf 1130500273425743892) (lf 120410282221763) (lf 120410282221763)) (lf 1080995317913796814)) (node (node (lf 2214731789) (lf 8855491081263790243864) (lf 2214731789) (lf 2214731789)) (node (lf 3020201997) (lf 136347495432250) (lf 3020201997) (lf 3020201997)) (node (lf 1728595) (lf 1130525563401519142) (lf 1728595) (lf 1728595)) (lf 206716307046488)) (node (node (lf 100615985488019) (lf 963882476215304220) (lf 100615985488019) (lf 100615985488019)) (node (lf 1387137825643986964) (lf 1026940568519524416) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332690034775) (lf 720652912099065868) (lf 53332690034775) (lf 53332690034775)) (lf 3244321)) (node (node (lf 4228112407) (lf 8043699245025388494892) (lf 4228112407) (lf 4228112407)) (node (lf 105015575691422) (lf 8634112174264247173210) (lf 105015575691422) (lf 105015575691422)) (node (lf 13208400242012188368994) (lf 882809986475393086) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 3424633))) (node (node (node (lf 73735) (lf 819738703521300504) (lf 73735) (lf 73735)) (node (lf 15503646887) (lf 1080963973643714614) (lf 15503646887) (lf 15503646887)) (node (lf 121510062301387) (lf 137998776336406) (lf 121510062301387) (lf 121510062301387)) (lf 141303419314353)) (node (node (lf 11879587985) (lf 819754091852234780) (lf 11879587985) (lf 11879587985)) (node (lf 4228243499) (lf 1053959967663112250) (lf 4228243499) (lf 4228243499)) (node (lf 1744981) (lf 1130517867491098672) (lf 1744981) (lf 1744981)) (lf 1720444884563640414)) (node (node (lf 48929945329673) (lf 1080981565829988380) (lf 48929945329673) (lf 48929945329673)) (node (lf 100617327796375) (lf 1080990361923141696) (lf 100617327796375) (lf 100617327796375)) (node (lf 1008928926708973774) (lf 1044916484390453268) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3211569)) (node (node (lf 35736342749209) (lf 8855464070661142249516) (lf 35736342749209) (lf 35736342749209)) (node (lf 55531042021443) (lf 8855491124144743727206) (lf 55531042021443) (lf 55531042021443)) (node (lf 15638257893) (lf 1071984262045827160) (lf 15638257893) (lf 15638257893)) (lf 3892543499))) (node (node (node (lf 614411) (lf 1116976278525181976) (lf 614411) (lf 614411)) (node (lf 15637717129) (lf 918834387998048310) (lf 15637717129) (lf 15637717129)) (node (lf 7449731147) (lf 1130531060154433562) (lf 7449731147) (lf 7449731147)) (lf 2023603)) (node (node (lf 12013756563) (lf 954863182198259740) (lf 12013756563) (lf 12013756563)) (node (lf 1450033) (lf 125352782102586) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151126) (lf 1130531062570352702) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3416479)) (node (node (lf 828746454143238280) (lf 126452293746716) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4228341787) (lf 9150666036628746534988) (lf 4228341787) (lf 4228341787)) (node (lf 1153045214564942032) (lf 828755800662294560) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3375445)) (node (node (lf 123156108132504) (lf 1008905279020417076) (lf 123156108132504) (lf 123156108132504)) (node (lf 117111747289221) (lf 1130494775062216712) (lf 117111747289221) (lf 117111747289221)) (lf 1630363545429098538) (lf 131948912001031)))) (node (node (node (node (lf 548899) (lf 963853888912588824) (lf 548899) (lf 548899)) (node (lf 11611185315) (lf 954862085505450036) (lf 11611185315) (lf 11611185315)) (node (lf 1663051) (lf 138001058463756) (lf 1663051) (lf 1663051)) (lf 69826572574823)) (node (node (lf 647199) (lf 981868290106933272) (lf 647199) (lf 647199)) (node (lf 129204361715875) (lf 1053942376819408950) (lf 129204361715875) (lf 129204361715875)) (node (lf 15101206735) (lf 1130514568150859812) (lf 15101206735) (lf 15101206735)) (lf 7986798679)) (node (node (lf 954862087049461892) (lf 8456192028) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3691421747) (lf 1080980466318344256) (lf 3691421747) (lf 3691421747)) (node (lf 9224371956933029675210) (lf 675614716802023432) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3227925)) (node (node (lf 15944730714125) (lf 1080958476085575724) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638576148511) (lf 8855446079352376918102) (lf 34638576148511) (lf 34638576148511)) (node (lf 1603338648727339076) (lf 101166881636400) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3457387))) (node (node (node (lf 4630683653) (lf 7822230218754297856024) (lf 4630683653) (lf 4630683653)) (node (lf 1368103) (lf 8855473082258443518004) (lf 1368103) (lf 1368103)) (node (lf 981897982156300482) (lf 1130525562193559572) (lf 981897982156300482) (lf 981897982156300482)) (lf 1080995317645164718)) (node (node (lf 3288473609) (lf 810742494416699420) (lf 3288473609) (lf 3288473609)) (node (lf 97318390243469) (lf 1053954470104891450) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839151171) (lf 138001058709546) (lf 5839151171) (lf 5839151171)) (lf 1153058410180968632)) (node (node (lf 963857191877664914) (lf 963886874261880860) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1098979476296319124) (lf 119855223881792) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 69825498701903) (lf 693635712381304852) (lf 69825498701903) (lf 69825498701903)) (lf 3227941)) (node (node (lf 10805829783) (lf 8265096202707324796972) (lf 10805829783) (lf 10805829783)) (node (lf 4362477601) (lf 1053962168028708954) (lf 4362477601) (lf 4362477601)) (node (lf 131407277777063) (lf 936853182003937342) (lf 131407277777063) (lf 131407277777063)) (lf 3539321))) (node (node (node (lf 9739988966106397196292) (lf 1008889885857628184) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11208532105) (lf 954863182198341686) (lf 11208532105) (lf 11208532105)) (node (lf 114912724033677) (lf 1130491477735243802) (lf 114912724033677) (lf 114912724033677)) (lf 8892402629997261095088)) (node (node (lf 1543675923) (lf 954862082686615580) (lf 1543675923) (lf 1543675923)) (node (lf 7449600047) (lf 1035947767908483130) (lf 7449600047) (lf 7449600047)) (node (lf 1531272257522515988) (lf 1130534360165761072) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 17248952545)) (node (node (lf 10330573015638421454856) (lf 119855223881756) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 9076653869361651925142) (lf 128651317035072) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1004422578034032798) (lf 738672808166719510) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3391797)) (node (node (lf 53328528777241) (lf 1035922480751755308) (lf 53328528777241) (lf 53328528777241)) (node (lf 13758931139) (lf 1080990362862747750) (lf 13758931139) (lf 13758931139)) (lf 16712016103) (lf 94561892663303))) (node (node (node (lf 80999653353768227677749252) (lf 8265096191712208519192) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15637880969) (lf 954863185017077814) (lf 15637880969) (lf 15637880969)) (node (lf 14966989007) (lf 1130496975696117792) (lf 14966989007) (lf 14966989007)) (lf 1859795)) (node (node (lf 29139004497941) (lf 1026920777309929500) (lf 29139004497941) (lf 29139004497941)) (node (lf 62126769446929) (lf 126452293746746) (lf 62126769446929) (lf 62126769446929)) (node (lf 135804653068439) (lf 1130534361507938372) (lf 135804653068439) (lf 135804653068439)) (lf 3383707)) (node (node (lf 50029725442067) (lf 131949851967516) (lf 50029725442067) (lf 50029725442067)) (node (lf 532539) (lf 8486466160781729382484) (lf 532539) (lf 532539)) (node (lf 1153045214564843680) (lf 101165807894560) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3490135)) (node (node (lf 1335331) (lf 918833285130879028) (lf 1335331) (lf 1335331)) (node (lf 1695939) (lf 1130507969201946632) (lf 1695939) (lf 1695939)) (lf 9224444023324234498218) (lf 128649974513671)))) (node (node (node (node (lf 1597573) (lf 1080947480969052184) (lf 1597573) (lf 1597573)) (node (lf 125905692565667) (lf 8855401024664405458996) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979623499) (lf 1130525561656688652) (lf 58829979623499) (lf 58829979623499)) (lf 61030076833839)) (node (node (lf 1433745) (lf 8855446045267516456984) (lf 1433745) (lf 1433745)) (node (lf 128654404575394) (lf 116553870213178) (lf 128654404575394) (lf 128654404575394)) (node (lf 14027432081) (lf 1130534359360454692) (lf 14027432081) (lf 14027432081)) (lf 16577781975)) (node (node (lf 84022336846697872777953286) (lf 119852807749660) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3691405331) (lf 1008923970718318656) (lf 3691405331) (lf 3691405331)) (node (lf 15101305051) (lf 101164197281800) (lf 15101305051) (lf 15101305051)) (lf 3293463)) (node (node (lf 2214830093) (lf 963864884029161516) (lf 2214830093) (lf 2214830093)) (node (lf 69823216672799) (lf 8855464093750886432854) (lf 69823216672799) (lf 69823216672799)) (node (lf 9003074085041039229124) (lf 999895880608448560) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3309935))) (node (node (node (lf 13221568645) (lf 8486313005409049673752) (lf 13221568645) (lf 13221568645)) (node (lf 10847144907794593103878) (lf 918834384642457654) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1053962173398212802) (lf 1130493676490096662) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 62129856913457)) (node (node (lf 5436219409) (lf 963864884028997660) (lf 5436219409) (lf 5436219409)) (node (lf 1062944631225090188) (lf 1026937269984591930) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14698586323) (lf 138000118513706) (lf 14698586323) (lf 14698586323)) (lf 2056429)) (node (node (lf 1253401) (lf 1053958868151468060) (lf 1253401) (lf 1253401)) (node (lf 30239992635415) (lf 1080987063388209216) (lf 30239992635415) (lf 30239992635415)) (node (lf 69825364451359) (lf 936849887495585812) (lf 69825364451359) (lf 69825364451359)) (lf 3260711)) (node (node (lf 12819095707) (lf 8486466138791496826924) (lf 12819095707) (lf 12819095707)) (node (lf 13624713411) (lf 1035951068054077536) (lf 13624713411) (lf 13624713411)) (node (lf 16040911015) (lf 1071961172301512766) (lf 16040911015) (lf 16040911015)) (lf 3359103))) (node (node (node (lf 1188963496839159814) (lf 918817891968090136) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 15637815463) (lf 1026920777310011446) (lf 15637815463) (lf 15637815463)) (node (lf 8707854109071898132620) (lf 1130500273828397082) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 811091)) (node (node (lf 5570256915) (lf 1026919677798285340) (lf 5570256915) (lf 5570256915)) (node (lf 16040468655) (lf 1026943867054456890) (lf 16040468655) (lf 16040468655)) (node (lf 1098999269653364932) (lf 138003608961118) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3195139)) (node (node (lf 101715094462613) (lf 1080987063388209180) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416639157) (lf 8486466156383682871372) (lf 12416639157) (lf 12416639157)) (node (lf 53332689952801) (lf 101165136805910) (lf 53332689952801) (lf 53332689952801)) (lf 3277119)) (node (node (lf 53330676293657) (lf 1080958477025542188) (lf 53330676293657) (lf 53330676293657)) (node (lf 125908377182403) (lf 1117021358905032810) (lf 125908377182403) (lf 125908377182403)) (lf 16712016101) (lf 100059853537291))) (node (node (node (lf 112711552868493) (lf 8855392002071987912728) (lf 112711552868493) (lf 112711552868493)) (node (lf 1044936279761125512) (lf 9150548930943806783542) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 16040714443) (lf 1130511269347491872) (lf 16040714443) (lf 16040714443)) (lf 2040053)) (node (node (lf 46732801187861) (lf 100064014286876) (lf 46732801187861) (lf 46732801187861)) (node (lf 91882494649641645491191824) (lf 1117024657037197370) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 48934106603545) (lf 1130531063375659082) (lf 48934106603545) (lf 48934106603545)) (lf 3293449)) (node (node (lf 85231410240267290920763402) (lf 8486313016404165951532) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 532533) (lf 963886876946251860) (lf 532533) (lf 532533)) (node (lf 7181475939) (lf 1044923081460219936) (lf 7181475939) (lf 7181475939)) (lf 3440993)) (node (node (lf 11208532131) (lf 1008905279020466228) (lf 11208532131) (lf 11208532131)) (node (lf 1892559) (lf 137997836812296) (lf 1892559) (lf 1892559)) (lf 15906726061) (lf 119855223881735))))) (node (node (node (node (node (lf 155653) (lf 774702701744455704) (lf 155653) (lf 155653)) (node (lf 12013854883) (lf 98964502741044) (lf 12013854883) (lf 12013854883)) (node (lf 1613961) (lf 1130485979237498892) (lf 1613961) (lf 1613961)) (lf 15906676909)) (node (node (lf 112161729937549) (lf 8412679151501408124952) (lf 112161729937549) (lf 112161729937549)) (node (lf 90067113590792198824411146) (lf 981884782781349942) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 62128917192781) (lf 1130531060557086752) (lf 62128917192781) (lf 62128917192781)) (lf 8523817079)) (node (node (lf 99516071190661) (lf 119852807700508) (lf 99516071190661) (lf 99516071190661)) (node (lf 16174686383) (lf 1026932871938015296) (lf 16174686383) (lf 16174686383)) (node (lf 53332287332377) (lf 138003608223832) (lf 53332287332377) (lf 53332287332377)) (lf 3162383)) (node (node (lf 10604470418) (lf 819749698637578284) (lf 10604470418) (lf 10604470418)) (node (lf 368669) (lf 1026937271729553492) (lf 368669) (lf 368669)) (node (lf 15369789635) (lf 101166210547750) (lf 15369789635) (lf 15369789635)) (lf 3457381))) (node (node (node (lf 1089541) (lf 8043555118842196099096) (lf 1089541) (lf 1089541)) (node (lf 12148056197) (lf 981883683269722164) (lf 12148056197) (lf 12148056197)) (node (lf 99740291179273090748661770) (lf 1130493676355878932) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 132507192090855)) (node (node (lf 113261375897744) (lf 8855464059666025971736) (lf 113261375897744) (lf 113261375897744)) (node (lf 26941055131661) (lf 126450682822714) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101206673) (lf 1130514568285077542) (lf 15101206673) (lf 15101206673)) (lf 1693419988264484952)) (node (node (lf 100615582834835) (lf 131948912050204) (lf 100615582834835) (lf 100615582834835)) (node (lf 12282388627) (lf 1117010363385823296) (lf 12282388627) (lf 12282388627)) (node (lf 14832804045) (lf 1071931485487562760) (lf 14832804045) (lf 14832804045)) (lf 3293467)) (node (node (lf 2080595991) (lf 1053936877918748716) (lf 2080595991) (lf 2080595991)) (node (lf 12819284142) (lf 9150666042126304673878) (lf 12819284142) (lf 12819284142)) (node (lf 1892455) (lf 1044946176573243466) (lf 1892455) (lf 1892455)) (lf 3252619))) (node (node (node (lf 13221666949) (lf 7896026202248525037592) (lf 13221666949) (lf 13221666949)) (node (lf 15503515811) (lf 1026920777309962294) (lf 15503515811) (lf 15503515811)) (node (lf 44535388872717) (lf 1130507970141470742) (lf 44535388872717) (lf 44535388872717)) (lf 1657386792259289136)) (node (node (lf 10805715081) (lf 1053936877918584860) (lf 10805715081) (lf 10805715081)) (node (lf 4228259887) (lf 116556688949306) (lf 4228259887) (lf 4228259887)) (node (lf 14430134419) (lf 1130507971886301232) (lf 14430134419) (lf 14430134419)) (lf 1941725)) (node (node (lf 48930482233367) (lf 1026938369496236060) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015777091751) (lf 1080989262411497536) (lf 105015777091751) (lf 105015777091751)) (node (lf 123710025195727) (lf 8560145015501272629268) (lf 123710025195727) (lf 123710025195727)) (lf 3260715)) (node (node (lf 8191210140627843104918) (lf 981879285223211052) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15235375299) (lf 8855491123045232099428) (lf 15235375299) (lf 15235375299)) (node (lf 66528037642343) (lf 1071967769371279434) (lf 66528037642343) (lf 66528037642343)) (lf 3506559))) (node (node (node (lf 106507) (lf 1035911484024553496) (lf 106507) (lf 106507)) (node (lf 11879620745) (lf 100064014368822) (lf 11879620745) (lf 11879620745)) (node (lf 6376005711) (lf 1130517866014703642) (lf 6376005711) (lf 6376005711)) (lf 2056439)) (node (node (lf 10403111059) (lf 100059450884124) (lf 10403111059) (lf 10403111059)) (node (lf 16040452263) (lf 1053967664244621370) (lf 16040452263) (lf 16040452263)) (node (lf 1761367) (lf 1130517868430622782) (lf 1761367) (lf 1761367)) (lf 3285391)) (node (node (lf 101715094446217) (lf 125352782102556) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416622745) (lf 9150611993433217990732) (lf 12416622745) (lf 12416622745)) (node (lf 123710025113761) (lf 720660608680460314) (lf 123710025113761) (lf 123710025113761)) (lf 3244369)) (node (node (lf 123705863954585) (lf 8412535051706494795828) (lf 123705863954585) (lf 123705863954585)) (node (lf 14295801989) (lf 1130488177992351752) (lf 14295801989) (lf 14295801989)) (lf 61030076604459) (lf 119852807700487)))) (node (node (node (node (lf 286731) (lf 83567178907672) (lf 286731) (lf 286731)) (node (lf 1351717) (lf 8412670159695316156468) (lf 1351717) (lf 1351717)) (node (lf 14027366537) (lf 1130494775330652172) (lf 14027366537) (lf 14027366537)) (lf 69826572574827)) (node (node (lf 385041) (lf 9150548914451132366872) (lf 385041) (lf 385041)) (node (lf 96218878664867) (lf 8634112154473037873206) (lf 96218878664867) (lf 96218878664867)) (node (lf 101553901350691461298487312) (lf 1130500274499485732) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 8523800679)) (node (node (lf 810731505810817156) (lf 128649974464540) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16174686353) (lf 1026937269984591936) (lf 16174686353) (lf 16174686353)) (node (lf 52232909840411) (lf 1130534363923857512) (lf 52232909840411) (lf 52232909840411)) (lf 3293455)) (node (node (lf 18143888236565) (lf 981879282807029804) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823350956091) (lf 981902374967394390) (lf 69823350956091) (lf 69823350956091)) (node (lf 8634112179769926238370) (lf 1044936280029069354) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3457383))) (node (node (node (lf 4630585349) (lf 6715425574329711493144) (lf 4630585349) (lf 4630585349)) (node (lf 125906229502117) (lf 8486529193584326639668) (lf 125906229502117) (lf 125906229502117)) (node (lf 129206375243971) (lf 1130507970007253012) (lf 129206375243971) (lf 129206375243971)) (lf 1080995317913796782)) (node (node (lf 3288473613) (lf 9150638986443679940632) (lf 3288473613) (lf 3288473613)) (node (lf 97318390292645) (lf 8456241210) (lf 97318390292645) (lf 97318390292645)) (node (lf 5839167571) (lf 1130531060959739942) (lf 5839167571) (lf 5839167571)) (lf 1153058410315284712)) (node (node (lf 118209782145171) (lf 1035940071326973980) (lf 118209782145171) (lf 118209782145171)) (node (lf 101716973740181) (lf 1035947767908483136) (lf 101716973740181) (lf 101716973740181)) (node (lf 69825498701915) (lf 855760900920426508) (lf 69825498701915) (lf 69825498701915)) (lf 3277089)) (node (node (lf 6375596055) (lf 8855355984270085161004) (lf 6375596055) (lf 6375596055)) (node (lf 4362592305) (lf 8855473103149164445786) (lf 4362592305) (lf 4362592305)) (node (lf 108203214782563847118798886) (lf 8560172060188781084734) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3449251))) (node (node (node (lf 188423) (lf 83567179153432) (lf 188423) (lf 188423)) (node (lf 1035927981531652258) (lf 1116992771199549494) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 114912724082829) (lf 1130525562327777302) (lf 114912724082829) (lf 114912724082829)) (lf 132506789224625)) (node (node (lf 14027071633) (lf 98959939239964) (lf 14027071633) (lf 14027071633)) (node (lf 7449468971) (lf 1117010363385823290) (lf 7449468971) (lf 7449468971)) (node (lf 46734814781461) (lf 138000521166896) (lf 46734814781461) (lf 46734814781461)) (lf 1720444884563640382)) (node (node (lf 48930482233353) (lf 117656200593436) (lf 48930482233353) (lf 48930482233353)) (node (lf 105015642742935) (lf 126452293746752) (lf 105015642742935) (lf 105015642742935)) (node (lf 1008928926708973726) (lf 828750302432985110) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3244337)) (node (node (lf 53328528793625) (lf 8634112148975479734316) (lf 53328528793625) (lf 53328528793625)) (node (lf 55531042086981) (lf 9150639029324633423974) (lf 55531042086981) (lf 55531042086981)) (lf 15638257893) (lf 4295196679))) (node (node (node (lf 1155085) (lf 83571339952152) (lf 1155085) (lf 1155085)) (node (lf 12416589961) (lf 7896161326730020814902) (lf 12416589961) (lf 12416589961)) (node (lf 7449862223) (lf 1130534358689366042) (lf 7449862223) (lf 7449862223)) (lf 2056419)) (node (node (lf 1220629) (lf 963870381587218460) (lf 1220629) (lf 1220629)) (node (lf 35737416605713) (lf 1053968763756265530) (lf 35737416605713) (lf 35737416605713)) (node (lf 12618104419557713788950) (lf 1130534361105285182) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3482023)) (node (node (lf 828750302635278472) (lf 1117021358502264860) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 3959840811) (lf 8043744303011894837332) (lf 3959840811) (lf 3959840811)) (node (lf 1013431976714698912) (lf 7010555469509138186272) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3391829)) (node (node (lf 123156108132496) (lf 1026919677798334516) (lf 123156108132496) (lf 123156108132496)) (node (lf 125907840311429) (lf 1130496974085505032) (lf 125907840311429) (lf 125907840311429)) (lf 1630361895557480490) (lf 119852807749639)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026904284635299864) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148056227) (lf 8043744285419708792884) (lf 12148056227) (lf 12148056227)) (node (lf 50033081294923) (lf 1130507969470382092) (lf 50033081294923) (lf 50033081294923)) (lf 69826572574799)) (node (node (lf 647215) (lf 8412724187497681911832) (lf 647215) (lf 647215)) (node (lf 95669055742114) (lf 1080963974583681078) (lf 95669055742114) (lf 95669055742114)) (node (lf 16174948559) (lf 1130517866685792292) (lf 16174948559) (lf 16174948559)) (lf 7986667575)) (node (node (lf 954862087250813060) (lf 112155286831132) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 3959857203) (lf 1117009263874179136) (lf 3959857203) (lf 3959857203)) (node (lf 9224371956933029675162) (lf 828750301493461000) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3162391)) (node (node (lf 1946378253) (lf 1116987273641410604) (lf 1946378253) (lf 1946378253)) (node (lf 69823216705591) (lf 9150593984532266614870) (lf 69823216705591) (lf 69823216705591)) (node (lf 1603338648727339044) (lf 7231979457584931782704) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3211631))) (node (node (node (lf 4630814725) (lf 7896017195049270280216) (lf 4630814725) (lf 4630814725)) (node (lf 56628540137507) (lf 1035926878798266420) (lf 56628540137507) (lf 56628540137507)) (node (lf 1053955576194228418) (lf 1130534358286712852) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 1076488969238724782)) (node (node (lf 5435957257) (lf 819749693805658140) (lf 5435957257) (lf 5435957257)) (node (lf 792728653582860428) (lf 112158642372666) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5839151123) (lf 1130507971483648042) (lf 5839151123) (lf 5839151123)) (lf 2056427)) (node (node (lf 963870386017198226) (lf 1008922871206674460) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1098977826827436180) (lf 1026943867054456896) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 69825498701855) (lf 828750302298767380) (lf 69825498701855) (lf 69825498701855)) (lf 3162407)) (node (node (lf 12819112095) (lf 8634031084182186917932) (lf 12819112095) (lf 12819112095)) (node (lf 1597507) (lf 1080983765792981082) (lf 1597507) (lf 1597507)) (node (lf 15638257831) (lf 8191291221909447508030) (lf 15638257831) (lf 15638257831)) (lf 3187075))) (node (node (node (lf 9739988966106397196292) (lf 1035911484024504344) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15637733541) (lf 963870381587300406) (lf 15637733541) (lf 15637733541)) (node (lf 8707854109071898132676) (lf 1130493676758532122) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 9445818464107209818288)) (node (node (lf 1812111379) (lf 963869282075574300) (lf 1812111379) (lf 1812111379)) (node (lf 11879702699) (lf 1053962166686400570) (lf 11879702699) (lf 11879702699)) (node (lf 1531272257522401300) (lf 138001461477438) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 141303889133792)) (node (node (lf 10330573015638421438472) (lf 1026943867054456860) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 9076626847213796245654) (lf 131949851967552) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1843297) (lf 747680007421476886) (lf 1843297) (lf 1843297)) (lf 3359031)) (node (node (lf 53330676293661) (lf 8855491092258906521644) (lf 53330676293661) (lf 53330676293661)) (node (lf 14295802051) (lf 1117019159881777254) (lf 14295802051) (lf 14295802051)) (lf 1908967) (lf 98960341893127))) (node (node (node (lf 81000833945388945089052676) (lf 8412670144302153367576) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 828759099600830600) (lf 8265105215404137693238) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 16040730831) (lf 1130500274231050272) (lf 16040730831) (lf 16040730831)) (lf 1859763)) (node (node (lf 46731190542357) (lf 1035927976698888220) (lf 46731190542357) (lf 46731190542357)) (node (lf 11215908654132681342992) (lf 1080992560946430010) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1108007568553951382) (lf 1130517869235929162) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3178761)) (node (node (lf 50031738724379) (lf 810742495222071340) (lf 50031738724379) (lf 50031738724379)) (node (lf 483381) (lf 8634040113371674230868) (lf 483381) (lf 483381)) (node (lf 1153045214430625952) (lf 7674701306558673305632) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3391835)) (node (node (lf 2617548835) (lf 954862082686713908) (lf 2617548835) (lf 2617548835)) (node (lf 1761475) (lf 1130511267736879112) (lf 1761475) (lf 1761475)) (lf 9224435015574619766954) (lf 128649974513675)))) (node (node (node (node (lf 1335443) (lf 1116976278524887064) (lf 1335443) (lf 1335443)) (node (lf 125906229436579) (lf 963869284760207412) (lf 125906229436579) (lf 125906229436579)) (node (lf 58829174300739) (lf 1130534357749841932) (lf 58829174300739) (lf 58829174300739)) (lf 69826438324303)) (node (node (lf 1695889) (lf 9150593950447406153752) (lf 1695889) (lf 1695889)) (node (lf 128654538793122) (lf 117653516058682) (lf 128654538793122) (lf 128654538793122)) (node (lf 132506252353741) (lf 1130496976098770982) (lf 132506252353741) (lf 132506252353741)) (lf 16577781943)) (node (node (lf 84023517438318590189256710) (lf 123151745286172) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12282405043) (lf 1026938369496236096) (lf 12282405043) (lf 12282405043)) (node (lf 14832853205) (lf 855758701897170952) (lf 14832853205) (lf 14832853205)) (lf 3490073)) (node (node (lf 1302559) (lf 981879282807078956) (lf 1302559) (lf 1302559)) (node (lf 96111964126363120197550110) (lf 8634112172065223917654) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 9003074085041039229092) (lf 1044931877553242160) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3457393))) (node (node (node (lf 10000375941) (lf 8855247886883911794712) (lf 10000375941) (lf 10000375941)) (node (lf 10847144912192639614982) (lf 954863182198292534) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1679437) (lf 1130494776001740822) (lf 1679437) (lf 1679437)) (lf 62129856716849)) (node (node (lf 9731940489) (lf 981879282806915100) (lf 9731940489) (lf 9731940489)) (node (lf 1062946280693858444) (lf 1035944469373550650) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14295916739) (lf 1130525563669954602) (lf 14295916739) (lf 14295916739)) (lf 2056413)) (node (node (lf 18143619768341) (lf 1080980466318344220) (lf 18143619768341) (lf 18143619768341)) (node (lf 34638307581975) (lf 1117015860944044096) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825364418639) (lf 101165002588180) (lf 69825364418639) (lf 69825364418639)) (lf 3309863)) (node (node (lf 14966579355) (lf 8634040091381441675308) (lf 14966579355) (lf 14966579355)) (node (lf 14161584323) (lf 8855491120846208843872) (lf 14161584323) (lf 14161584323)) (node (lf 9076870068535266394278) (lf 999906875724726340) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3383707))) (node (node (node (lf 1122437) (lf 954846689523925016) (lf 1122437) (lf 1122437)) (node (lf 12416508041) (lf 1035927976698970166) (lf 12416508041) (lf 12416508041)) (node (lf 8707854107422429315212) (lf 138001058578458) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 679987)) (node (node (lf 10134659219) (lf 1035926877187244060) (lf 10134659219) (lf 10134659219)) (node (lf 11745452199) (lf 1035951066443415610) (lf 11745452199) (lf 11745452199)) (node (lf 1098999269653364884) (lf 138004280049768) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3219847)) (node (node (lf 88520954929289) (lf 1117015860944044060) (lf 88520954929289) (lf 88520954929289)) (node (lf 101717107974297) (lf 8855401037858544992332) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332287299617) (lf 1044936278686892054) (lf 53332287299617) (lf 53332287299617)) (lf 3350935)) (node (node (lf 87045020344130017658339344) (lf 1116987274044571692) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 14295867589) (lf 1117024657439916144) (lf 14295867589) (lf 14295867589)) (lf 1908965) (lf 100064014286859))) (node (node (node (lf 112711552835717) (lf 9150539907251877609496) (lf 112711552835717) (lf 112711552835717)) (node (lf 1044936280432230536) (lf 963870384271835190) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1827023) (lf 1130514567882424352) (lf 1827023) (lf 1827023)) (lf 2007269)) (node (node (lf 83417800140907063963435012) (lf 4295442460) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11216124835161333678096) (lf 131949851967546) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 66526963769431) (lf 1130534361910591562) (lf 66526963769431) (lf 66526963769431)) (lf 3178765)) (node (node (lf 85232590831888008332066826) (lf 8855247897879028072492) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 532525) (lf 8265123246295321624660) (lf 532525) (lf 532525)) (node (lf 7181492323) (lf 855774095059959844) (lf 7181492323) (lf 7181492323)) (lf 3490145)) (node (node (lf 11476967587) (lf 1026919677798383668) (lf 11476967587) (lf 11476967587)) (node (lf 1892567) (lf 1130525561388253192) (lf 1892567) (lf 1892567)) (lf 16175177957) (lf 1053968763756265479))))) (node (node (node (node (node (lf 286725) (lf 810731499300290584) (lf 286725) (lf 286725)) (node (lf 12013887651) (lf 8486421107193269551156) (lf 12013887651) (lf 12013887651)) (node (lf 1908945) (lf 1130488178260787212) (lf 1908945) (lf 1908945)) (lf 15906480301)) (node (node (lf 112161729912964) (lf 8486466127796380549144) (lf 112161729912964) (lf 112161729912964)) (node (lf 90068884478223274941366282) (lf 1008906380545622070) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62128917192721) (lf 1130534359092019232) (lf 62128917192721) (lf 62128917192721)) (lf 8121147495)) (node (node (lf 117108257235077) (lf 123151745237020) (lf 117108257235077) (lf 117108257235077)) (node (lf 11879686289) (lf 112158642372672) (lf 11879686289) (lf 11879686289)) (node (lf 66526426865689) (lf 138004682096728) (lf 66526426865689) (lf 66526426865689)) (lf 3211535)) (node (node (lf 14631026843) (lf 94562295431212) (lf 14631026843) (lf 14631026843)) (node (lf 1564735) (lf 1035944470984310868) (lf 1564735) (lf 1564735)) (node (lf 15369789603) (lf 8781505954281794551846) (lf 15369789603) (lf 15369789603)) (lf 3506533))) (node (node (node (lf 872488965) (lf 8264916047727113371672) (lf 872488965) (lf 872488965)) (node (lf 15369412773) (lf 8412724202890844700724) (lf 15369412773) (lf 15369412773)) (node (lf 99740291233317385855918090) (lf 1130494775867523092) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 132507192058031)) (node (node (lf 1187857) (lf 8634112137980363456536) (lf 1187857) (lf 1187857)) (node (lf 24741897609229) (lf 128649974513722) (lf 24741897609229) (lf 24741897609229)) (node (lf 16174948497) (lf 1130517866820010022) (lf 16174948497) (lf 16174948497)) (lf 206716307161192)) (node (node (lf 118207768879251) (lf 136347495432220) (lf 118207768879251) (lf 118207768879251)) (node (lf 1482805) (lf 117656200593472) (lf 1482805) (lf 1482805)) (node (lf 1008927827197329612) (lf 666609716570521612) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3178785)) (node (node (lf 4228112411) (lf 1080958476085624876) (lf 4228112411) (lf 4228112411)) (node (lf 12819284126) (lf 8634085152666482901082) (lf 12819284126) (lf 12819284126)) (node (lf 61029942616103) (lf 127555697705048) (lf 61029942616103) (lf 61029942616103)) (lf 3375481))) (node (node (node (lf 13221798021) (lf 8633895965198249279512) (lf 13221798021) (lf 13221798021)) (node (lf 12282355879) (lf 1035927976698921014) (lf 12282355879) (lf 12282355879)) (node (lf 1495237412451287052) (lf 1130514567211335702) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 132507192074449)) (node (node (lf 11879456905) (lf 1080958476085461020) (lf 11879456905) (lf 11879456905)) (node (lf 7449485359) (lf 981902372551442490) (lf 7449485359) (lf 7449485359)) (node (lf 14698569923) (lf 1130511270421233712) (lf 14698569923) (lf 14698569923)) (lf 1153058959936815324)) (node (node (lf 48929945346057) (lf 1035945568885194780) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015777091735) (lf 125352782102592) (lf 105015777091735) (lf 105015777091735)) (node (lf 123710025162959) (lf 8781505944386189901844) (lf 123710025162959) (lf 123710025162959)) (lf 3309867)) (node (node (lf 1318945) (lf 8412724198492798189612) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 1053967665586847844) (lf 1613893) (lf 1613893)) (node (lf 66528037642341) (lf 1044949469739286608) (lf 66528037642341) (lf 66528037642341)) (lf 98959536390151))) (node (node (node (lf 221195) (lf 1053925882802470936) (lf 221195) (lf 221195)) (node (lf 12416491657) (lf 8043699250522946633782) (lf 12416491657) (lf 12416491657)) (node (lf 7449747535) (lf 137999044771866) (lf 7449747535) (lf 7449747535)) (lf 2023651)) (node (node (lf 12013723795) (lf 100059853537308) (lf 12013723795) (lf 12013723795)) (node (lf 16040583343) (lf 1080989262411497530) (lf 16040583343) (lf 16040583343)) (node (lf 52232775720983) (lf 138001460691006) (lf 52232775720983) (lf 52232775720983)) (lf 3293443)) (node (node (lf 101715631349897) (lf 1053968763756265500) (lf 101715631349897) (lf 101715631349897)) (node (lf 16711622837) (lf 8855473095452583051340) (lf 16711622837) (lf 16711622837)) (node (lf 123709890896033) (lf 1044919782925336602) (lf 123709890896033) (lf 123709890896033)) (lf 3293521)) (node (node (lf 123705863905425) (lf 98960341942324) (lf 123705863905425) (lf 123705863905425)) (node (lf 15369543813) (lf 1130491476527284232) (lf 15369543813) (lf 15369543813)) (lf 58830516477995) (lf 128649974464519)))) (node (node (node (node (lf 286739) (lf 918817891967795224) (lf 286739) (lf 286739)) (node (lf 10773132750418740527108) (lf 8486457135990288580660) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15637979273) (lf 1130496974353940492) (lf 15637979273) (lf 15637979273)) (lf 62129856929871)) (node (node (lf 253959) (lf 963853891597418520) (lf 253959) (lf 253959)) (node (lf 129204361732267) (lf 1035927978309894198) (lf 129204361732267) (lf 129204361732267)) (node (lf 12396716473473078771728) (lf 138001058660388) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 8523800663)) (node (node (lf 954846693886673028) (lf 131948912001052) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1080961229026328720) (lf 1035944469373550656) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1558297154224275530) (lf 666607517547266056) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3326223)) (node (node (lf 18143888236557) (lf 1026915279751823404) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823350956087) (lf 8412724221582542372950) (lf 69823350956087) (lf 69823350956087)) (node (lf 1876069) (lf 8781505956480817807402) (lf 1876069) (lf 1876069)) (lf 3391851))) (node (node (node (lf 2483134469) (lf 810731499703140376) (lf 2483134469) (lf 2483134469)) (node (lf 125905692565637) (lf 8855464075059188760628) (lf 125905692565637) (lf 125905692565637)) (node (lf 129207314784459) (lf 1130514567077117972) (lf 129207314784459) (lf 129207314784459)) (lf 8855513644349823500462)) (node (node (lf 5435957261) (lf 1053925884144992280) (lf 5435957261) (lf 5435957261)) (node (lf 97318390292621) (lf 981896874993221690) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107603027) (lf 1130534359494672422) (lf 6107603027) (lf 6107603027)) (lf 9445854497302812360888)) (node (node (lf 118209782210711) (lf 1080976068271767580) (lf 118209782210711) (lf 118209782210711)) (node (lf 101716973625493) (lf 1053962166686400576) (lf 101716973625493) (lf 101716973625493)) (node (lf 69825498701911) (lf 1044912086343942156) (lf 69825498701911) (lf 69825498701911)) (lf 3178789)) (node (node (lf 6375858207) (lf 9150503889449974857772) (lf 6375858207) (lf 6375858207)) (node (lf 4362592289) (lf 1035947769519194202) (lf 4362592289) (lf 4362592289)) (node (lf 13208400238713586335782) (lf 8781532989073698357310) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3473785))) (node (node (node (lf 319495) (lf 954846689523875864) (lf 319495) (lf 319495)) (node (lf 11879637157) (lf 100064014319670) (lf 11879637157) (lf 11879637157)) (node (lf 112713566560397) (lf 1130531059885998102) (lf 112713566560397) (lf 112713566560397)) (lf 9445818464107210014928)) (node (node (lf 14027202705) (lf 98960341893148) (lf 14027202705) (lf 14027202705)) (node (lf 4228243495) (lf 117656200593466) (lf 4228243495) (lf 4228243495)) (node (lf 48933972254741) (lf 1130525564072607792) (lf 48933972254741) (lf 48933972254741)) (lf 1720444884563509310)) (node (node (lf 10330573015638421454868) (lf 1008926169741606940) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 7010591510958326464662) (lf 1080992560946430016) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1008928926708908190) (lf 720658409657204758) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3260721)) (node (node (lf 18143888220177) (lf 8855473077860397006892) (lf 18143888220177) (lf 18143888220177)) (node (lf 55530505150469) (lf 1053968765098475622) (lf 55530505150469) (lf 55530505150469)) (lf 16175145191) (lf 125351036682251))) (node (node (node (lf 24740152582149) (lf 7822338305145354944536) (lf 24740152582149) (lf 24740152582149)) (node (lf 15637881009) (lf 8634031089679745056822) (lf 15637881009) (lf 15637881009)) (node (lf 14027448523) (lf 1130493677161185312) (lf 14027448523) (lf 14027448523)) (lf 2056403)) (node (node (lf 15944596496403) (lf 981884780365135900) (lf 15944596496403) (lf 15944596496403)) (node (lf 62126769446957) (lf 1080990361923141690) (lf 62126769446957) (lf 62126769446957)) (node (lf 12618104422856315822102) (lf 1130514570298343492) (lf 12618104422856315822102) (lf 12618104422856315822102)) (lf 3514795)) (node (node (lf 828750302635262088) (lf 128651317035036) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 3959775259) (lf 8265105231896812109908) (lf 3959775259) (lf 3959775259)) (node (lf 1153045214564941984) (lf 8781442900588476366880) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3490133)) (node (node (lf 1008894837821472912) (lf 1035926877187293236) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 125908377182341) (lf 1130500272620437512) (lf 125908377182341) (lf 125908377182341)) (lf 131407411765419) (lf 126450682822663)))) (node (node (node (node (lf 1204357) (lf 1035911484024258584) (lf 1204357) (lf 1204357)) (node (lf 15369281699) (lf 8265105214304626065460) (lf 15369281699) (lf 15369281699)) (node (lf 58829174317131) (lf 1130514566540247052) (lf 58829174317131) (lf 58829174317131)) (lf 69826438324327)) (node (node (lf 81605370723245044590002182) (lf 8486511163792654336024) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1053937981860438178) (lf 1116992771602710582) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 15101206733) (lf 1130525563267301412) (lf 15101206733) (lf 15101206733)) (lf 16712130791)) (node (node (lf 1237015) (lf 116553870213148) (lf 1237015) (lf 1237015)) (node (lf 3959873587) (lf 116556688949312) (lf 3959873587) (lf 3959873587)) (node (lf 9224362949183415074970) (lf 720650713075810312) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3227927)) (node (node (lf 18143888187405) (lf 94566456180780) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823216705567) (lf 1008923972731666518) (lf 69823216705567) (lf 69823216705567)) (node (lf 1603336999258325028) (lf 855780692129726512) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3244399))) (node (node (node (lf 9463472261) (lf 8264952076524132401176) (lf 9463472261) (lf 9463472261)) (node (lf 56628540203047) (lf 1080962875072053300) (lf 56628540203047) (lf 56628540203047)) (node (lf 1053962173398221003) (lf 1130488178931875862) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 1974385)) (node (node (lf 3288604689) (lf 94561892663324) (lf 3288604689) (lf 3288604689)) (node (lf 1062946280693907620) (lf 963886874261880890) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6107586579) (lf 1130514568553513002) (lf 6107586579) (lf 6107586579)) (lf 2056411)) (node (node (lf 963870386419859607) (lf 1026937269984591900) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1098979476296204436) (lf 1035951066443415616) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 69825364451415) (lf 720657310145576980) (lf 69825364451415) (lf 69825364451415)) (lf 3211559)) (node (node (lf 14966595743) (lf 9150539918246993887276) (lf 14966595743) (lf 14966595743)) (node (lf 5033730115) (lf 1117012562812010586) (lf 5033730115) (lf 5033730115)) (node (lf 16040911075) (lf 999903577189843006) (lf 16040911075) (lf 16040911075)) (lf 3219847))) (node (node (node (lf 1188959098322862084) (lf 1053925882802421784) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12416589991) (lf 981884780365217846) (lf 12416589991) (lf 12416589991)) (node (lf 8117504253868195217548) (lf 1130494776270176282) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 9445818464106941382832)) (node (node (lf 1812127763) (lf 981883680853491740) (lf 1812127763) (lf 1812127763)) (node (lf 11879702695) (lf 1080983764853276730) (lf 11879702695) (lf 11879702695)) (node (lf 117112149942421) (lf 138002266783818) (lf 117112149942421) (lf 117112149942421)) (lf 3162371)) (node (node (lf 88520954929301) (lf 1035951066443415580) (lf 88520954929301) (lf 88520954929301)) (node (lf 9076653869361651826838) (lf 136347898544192) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332690018385) (lf 792716003695263766) (lf 53332690018385) (lf 53332690018385)) (lf 3522871)) (node (node (lf 35736342700049) (lf 9150638997438796218412) (lf 35736342700049) (lf 35736342700049)) (node (lf 15369543875) (lf 9150666053121420951658) (lf 15369543875) (lf 15369543875)) (lf 16175145189) (lf 98960341893131))) (node (node (node (lf 81000834017446539126980612) (lf 8486457120597125791768) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1044936280432230564) (lf 8486466144289054965814) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1695947) (lf 138001058627616) (lf 1695947) (lf 1695947)) (lf 1728691)) (node (node (lf 46732801155093) (lf 1053942375476805660) (lf 46732801155093) (lf 46732801155093)) (node (lf 11216124835161333678124) (lf 1117021358502264890) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 53332287348821) (lf 138002265997386) (lf 53332287348821) (lf 53332287348821)) (lf 3211529)) (node (node (lf 50031738740763) (lf 7896017206044386557996) (lf 50031738740763) (lf 50031738740763)) (node (lf 483373) (lf 8855401042256591503444) (lf 483373) (lf 483373)) (node (lf 1859683) (lf 855771896036704288) (lf 1859683) (lf 1859683)) (lf 3277151)) (node (node (lf 2885984291) (lf 963869282075672628) (lf 2885984291) (lf 2885984291)) (node (lf 1892547) (lf 1130514566271811592) (lf 1892547) (lf 1892547)) (lf 15906726117) (lf 8456241163)))) (node (node (node (node (lf 1597587) (lf 83571339657240) (lf 1597587) (lf 1597587)) (node (lf 12148121765) (lf 8265123228703135580212) (lf 12148121765) (lf 12148121765)) (node (lf 58829979639883) (lf 1130485979774369812) (lf 58829979639883) (lf 58829979639883)) (lf 110620845065368920025317422)) (node (node (lf 1433759) (lf 1008889887871205400) (lf 1433759) (lf 1433759)) (node (lf 1417261) (lf 119852807749690) (lf 1417261) (lf 1417261)) (node (lf 123709085556881) (lf 1130500274633703462) (lf 123709085556881) (lf 123709085556881)) (lf 16577650871)) (node (node (lf 84023517546404981246148614) (lf 125351036977180) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12148170915) (lf 1035945568885194816) (lf 12148170915) (lf 12148170915)) (node (lf 14832853197) (lf 8781505937789120135176) (lf 14832853197) (lf 14832853197)) (lf 3162395)) (node (node (lf 2214846491) (lf 1008900880973955116) (lf 2214846491) (lf 2214846491)) (node (lf 96114251527134608856825886) (lf 1035945570495938646) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 9003056068993060733092) (lf 1071953475720118320) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3482023))) (node (node (node (lf 11074117765) (lf 819738698957897752) (lf 11074117765) (lf 11074117765)) (node (lf 10847144912193109417990) (lf 963870381587251254) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535388921925) (lf 1130496975025029142) (lf 44535388921925) (lf 44535388921925)) (lf 62129454063665)) (node (node (lf 10805715085) (lf 1008900880973791260) (lf 10805715085) (lf 10805715085)) (node (lf 1433647) (lf 1053958868151468090) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 1130531061228175402) (lf 14295916691) (lf 14295916691)) (lf 2105589)) (node (node (lf 13745439023113) (lf 1117009263874179100) (lf 13745439023113) (lf 13745439023113)) (node (lf 11437512784544503578662) (lf 123153758814272) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 105785658228184424664121374) (lf 999900282278887444) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3162411)) (node (node (lf 12819095703) (lf 8855401020266358947884) (lf 12819095703) (lf 12819095703)) (node (lf 1663171) (lf 8634112179761805312100) (lf 1663171) (lf 1663171)) (node (lf 1908841) (lf 1044942872669519940) (lf 1908841) (lf 1908841)) (lf 3408255))) (node (node (node (lf 10268844169) (lf 963853888912883736) (lf 10268844169) (lf 10268844169)) (node (lf 15637880999) (lf 1053942375476887606) (lf 15637880999) (lf 15637880999)) (node (lf 8707854109071898083468) (lf 1130507970409906202) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1666396739890462770)) (node (node (lf 10403094675) (lf 1053941275965161500) (lf 10403094675) (lf 10403094675)) (node (lf 12819226795) (lf 1053965465221333050) (lf 12819226795) (lf 12819226795)) (node (lf 1098995421161226388) (lf 138004682702958) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3227907)) (node (node (lf 101715631349911) (lf 123153758814236) (lf 101715631349911) (lf 101715631349911)) (node (lf 12416639129) (lf 981896877409255500) (lf 12416639129) (lf 12416639129)) (node (lf 1585320401457315920) (lf 855766398478565398) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3195211)) (node (node (lf 87046200935750735069642768) (lf 819754092523339828) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15369609413) (lf 1130480481410842632) (lf 15369609413) (lf 15369609413)) (lf 16712081641) (lf 4295442439))) (node (node (node (lf 94567664820356) (lf 954846692342661144) (lf 94567664820356) (lf 94567664820356)) (node (lf 1044936280432214152) (lf 8265123229802647207990) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1958095) (lf 1130517866417356832) (lf 1958095) (lf 1958095)) (lf 2007253)) (node (node (lf 99516071190675) (lf 112155286781980) (lf 99516071190675) (lf 99516071190675)) (node (lf 11216124835161333661712) (lf 136347898544186) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 53332287348761) (lf 1130525566220091472) (lf 53332287348761) (lf 53332287348761)) (lf 3244301)) (node (node (lf 85232590957989897477251082) (lf 810742499382820908) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 532509) (lf 8412724220483030745172) (lf 532509) (lf 532509)) (node (lf 7181459523) (lf 8781505953182282924068) (lf 7181459523) (lf 7181459523)) (lf 3514795)) (node (node (lf 12013838499) (lf 1035926877187342388) (lf 12013838499) (lf 12013838499)) (node (lf 15503843523) (lf 1130531058946473992) (lf 15503843523) (lf 15503843523)) (lf 16175177933) (lf 1080992560946429959))))) (node (node (node (node (node (lf 548869) (lf 819738698689249304) (lf 548869) (lf 548869)) (node (lf 15235113123) (lf 8855355988668131672116) (lf 15235113123) (lf 15235113123)) (node (lf 1712265) (lf 1130491476795719692) (lf 1712265) (lf 1712265)) (lf 1957999)) (node (node (lf 139271) (lf 8634040080386325397528) (lf 139271) (lf 139271)) (node (lf 90068884532267570048622602) (lf 8855464076158700388406) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12396644407632502292496) (lf 1130494776941264932) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 8121147479)) (node (node (lf 117110136316053) (lf 125351036928028) (lf 117110136316053) (lf 117110136316053)) (node (lf 16174686381) (lf 963886874261880896) (lf 16174686381) (lf 16174686381)) (node (lf 66526963769369) (lf 1130531064717836382) (lf 66526963769369) (lf 66526963769369)) (lf 3244303)) (node (node (lf 14631002258) (lf 918828887084318764) (lf 14631002258) (lf 14631002258)) (node (lf 35738356244535) (lf 9150666041026793046100) (lf 35738356244535) (lf 35738356244535)) (node (lf 15772475619) (lf 1044926379995103270) (lf 15772475619) (lf 15772475619)) (lf 3359079))) (node (node (node (lf 1409359877) (lf 8633850929201975492632) (lf 1409359877) (lf 1409359877)) (node (lf 15369281669) (lf 8486511179185817124916) (lf 15369281669) (lf 15369281669)) (node (lf 99740291233317385788735498) (lf 1130496974890811412) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 131407411994831)) (node (node (lf 1140957193) (lf 8855473066865280729112) (lf 1140957193) (lf 1140957193)) (node (lf 26941055082509) (lf 131948912050234) (lf 26941055082509) (lf 26941055082509)) (node (lf 8855446076609906966672) (lf 137999850078246) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 206716307161176)) (node (node (lf 118209782161559) (lf 8456241180) (lf 118209782161559) (lf 118209782161559)) (node (lf 3557072917) (lf 1008926169741606976) (lf 3557072917) (lf 3557072917)) (node (lf 1826911) (lf 693631314334793740) (lf 1826911) (lf 1826911)) (lf 3211553)) (node (node (lf 6375596059) (lf 94566456229932) (lf 6375596059) (lf 6375596059)) (node (lf 12819218590) (lf 1008926171754922074) (lf 12819218590) (lf 12819218590)) (node (lf 61029808365607) (lf 1071984267011932264) (lf 61029808365607) (lf 61029808365607)) (lf 3408249))) (node (node (node (lf 7231862348606289805445) (lf 9150404799263056248856) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15503581351) (lf 1053942375476838454) (lf 15503581351) (lf 15503581351)) (node (lf 114912724082885) (lf 1130517865746268182) (lf 114912724082885) (lf 114912724082885)) (lf 132507191877809)) (node (node (lf 14026940553) (lf 1116987273641295900) (lf 14026940553) (lf 14026940553)) (node (lf 3154468903) (lf 1008923970718318650) (lf 3154468903) (lf 3154468903)) (node (lf 14698569875) (lf 1130514568956166192) (lf 14698569875) (lf 14698569875)) (lf 69826438225983)) (node (node (lf 18143619751945) (lf 1053959967663112220) (lf 18143619751945) (lf 18143619751945)) (node (lf 135802102669463) (lf 1053968763756265536) (lf 135802102669463) (lf 135802102669463)) (node (lf 123710025162911) (lf 8781587009179482718228) (lf 123710025162911) (lf 123710025162911)) (lf 3178801)) (node (node (lf 18144022470681) (lf 8486529189186280128556) (lf 18144022470681) (lf 18144022470681)) (node (lf 55530505150531) (lf 1080989263351119972) (lf 55530505150531) (lf 55530505150531)) (node (lf 132506789404901) (lf 1071971067906162768) (lf 132506789404901) (lf 132506789404901)) (lf 3892543495))) (node (node (node (lf 352267) (lf 1080947480969347096) (lf 352267) (lf 352267)) (node (lf 15637880997) (lf 8486421108292781178934) (lf 15637880997) (lf 15637880997)) (node (lf 6375989323) (lf 1130525562596212762) (lf 6375989323) (lf 6375989323)) (lf 2023635)) (node (node (lf 14161207443) (lf 918834384642424860) (lf 14161207443) (lf 14161207443)) (node (lf 8781505959783715651750) (lf 1117018059967332410) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12618104422856315822162) (lf 1130525565012131902) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 3318163)) (node (node (lf 720660063086346376) (lf 1080990361923141660) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1116994424628740248) (lf 9150621000632472748108) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 141302345375905) (lf 738678305724858400) (lf 141302345375905) (lf 141302345375905)) (lf 3342673)) (node (node (lf 88521290481808) (lf 963869282075623476) (lf 88521290481808) (lf 88521290481808)) (node (lf 125908377247941) (lf 1130493675550572552) (lf 125908377247941) (lf 125908377247941)) (lf 1630363545429098570) (lf 128649974464523)))) (node (node (node (node (lf 548883) (lf 954846689523630104) (lf 548883) (lf 548883)) (node (lf 10773348927599370608674) (lf 8855392017465150701620) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 127557309071496) (lf 1130500272888872972) (lf 127557309071496) (lf 127557309071496)) (lf 62129856929839)) (node (node (lf 385055) (lf 8265123213309972791320) (lf 385055) (lf 385055)) (node (lf 129204227498147) (lf 8855491097756464660534) (lf 129204227498147) (lf 129204227498147)) (node (lf 132505178595533) (lf 1130507971080994852) (lf 132505178595533) (lf 132505178595533)) (lf 8523800631)) (node (node (lf 954862087250813074) (lf 136347495383068) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1466419) (lf 1053958868151468096) (lf 1466419) (lf 1466419)) (node (lf 1558295504352788506) (lf 828744803935240200) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3195157)) (node (node (lf 2214830107) (lf 1053936877918699564) (lf 2214830107) (lf 2214830107)) (node (lf 34638576148527) (lf 8634085150467459645526) (lf 34638576148527) (lf 34638576148527)) (node (lf 57731139018789) (lf 1044928579018358826) (lf 57731139018789) (lf 57731139018789)) (lf 3441003))) (node (node (node (lf 2483200005) (lf 810731500105793560) (lf 2483200005) (lf 2483200005)) (node (lf 125906229436549) (lf 1026919679543509044) (lf 125906229436549) (lf 125906229436549)) (node (lf 129207314768067) (lf 1130517865612050452) (lf 129207314768067) (lf 129207314768067)) (lf 1080995317913600174)) (node (node (lf 2214731785) (lf 9150666008041444212760) (lf 2214731785) (lf 2214731785)) (node (lf 95119232770189) (lf 1035940071326974010) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107619411) (lf 1130500274902138922) (lf 6107619411) (lf 6107619411)) (lf 1121531563521933496)) (node (node (lf 819742003801809042) (lf 112158642372636) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 1098979476296319140) (lf 1080983764853276736) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 53332690001951) (lf 675621313871790100) (lf 53332690001951) (lf 53332690001951)) (lf 3195173)) (node (node (lf 10805829787) (lf 7896161321232462676012) (lf 10805829787) (lf 10805829787)) (node (lf 35738356162593) (lf 8855491117547673960538) (lf 35738356162593) (lf 35738356162593)) (node (lf 16040927463) (lf 909831584239665214) (lf 16040927463) (lf 16040927463)) (lf 3506553))) (node (node (node (lf 1122313) (lf 963853888912834584) (lf 1122313) (lf 1122313)) (node (lf 12416508069) (lf 918834384642506806) (lf 12416508069) (lf 12416508069)) (node (lf 121509793849485) (lf 1130534358420930582) (lf 121509793849485) (lf 121509793849485)) (lf 9445818464107210014896)) (node (node (lf 1204243) (lf 918833285130780700) (lf 1204243) (lf 1204243)) (node (lf 7449468967) (lf 1008926169741606970) (lf 7449468967) (lf 7449468967)) (node (lf 1531272257522516036) (lf 1130531061630828592) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 17249018081)) (node (node (lf 10330573011789929414664) (lf 1035947767908483100) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9076653869361651925158) (lf 1117021358502264896) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1008928926440472734) (lf 8781370837496880168982) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3309873)) (node (node (lf 35736342732825) (lf 9150620983040286703660) (lf 35736342732825) (lf 35736342732825)) (node (lf 55531042021381) (lf 9150666050922397696102) (lf 55531042021381) (lf 55531042021381)) (lf 16175145191) (lf 126450682527755))) (node (node (node (lf 42334217805837) (lf 7896161310237346398232) (lf 42334217805837) (lf 42334217805837)) (node (lf 15637815433) (lf 9150539923744552026166) (lf 15637815433) (lf 15637815433)) (node (lf 1712335) (lf 1130494776672829472) (lf 1712335) (lf 1712335)) (lf 2056371)) (node (node (lf 46731190509587) (lf 1008906378532012060) (lf 46731190509587) (lf 46731190509587)) (node (lf 62125695672337) (lf 1117019159478976570) (lf 62125695672337) (lf 62125695672337)) (node (lf 14967038103) (lf 1130525565414785092) (lf 14967038103) (lf 14967038103)) (lf 3547567)) (node (node (lf 1269787) (lf 1117024657037197340) (lf 1269787) (lf 1269787)) (node (lf 34638576050203) (lf 8412679184486756958292) (lf 34638576050203) (lf 34638576050203)) (node (lf 9445746397716005126304) (lf 855785095008075808) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3359063)) (node (node (lf 123156108083344) (lf 1080962874132086836) (lf 123156108083344) (lf 123156108083344)) (node (lf 8412670172895966150788) (lf 138001058430984) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 9224444023324234498250) (lf 126450682822667)))) (node (node (node (node (lf 1335429) (lf 1053925882802176024) (lf 1335429) (lf 1335429)) (node (lf 99517413499043) (lf 8486466143189543338036) (lf 99517413499043) (lf 99517413499043)) (node (lf 50032947060803) (lf 1130517865075179532) (lf 50032947060803) (lf 50032947060803)) (lf 61030076833871)) (node (node (lf 1302673) (lf 8634085116382599184408) (lf 1302673) (lf 1302673)) (node (lf 128654538801323) (lf 112155286831162) (lf 128654538801323) (lf 128654538801323)) (node (lf 16174948557) (lf 1130531060825522212) (lf 16174948557) (lf 16174948557)) (lf 16712130775)) (node (node (lf 47832447000599) (lf 117653516058652) (lf 47832447000599) (lf 47832447000599)) (node (lf 3691405347) (lf 981902372551442496) (lf 3691405347) (lf 3691405347)) (node (lf 9224371956382669815962) (lf 855785093397463048) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3277079)) (node (node (lf 2214830101) (lf 954857684640202796) (lf 2214830101) (lf 2214830101)) (node (lf 69823216672815) (lf 8486529212276024311894) (lf 69823216672815) (lf 69823216672815)) (node (lf 125909316706469) (lf 936845485422542896) (lf 125909316706469) (lf 125909316706469)) (lf 3285391))) (node (node (node (lf 10000343173) (lf 8412526029114077249560) (lf 10000343173) (lf 10000343173)) (node (lf 10846928735012479320070) (lf 100059853570102) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1053962173263995074) (lf 1130491477466808342) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 62129856913489)) (node (node (lf 5436088337) (lf 94562295316508) (lf 5436088337) (lf 5436088337)) (node (lf 1062946280693907596) (lf 981901273039798330) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14430150867) (lf 1130517867088445482) (lf 14430150867) (lf 14430150867)) (lf 2105595)) (node (node (lf 963870386419851410) (lf 1035944469373550620) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1499191) (lf 1053965465221333056) (lf 1499191) (lf 1499191)) (node (lf 69825364451407) (lf 7010555462912068419604) (lf 69825364451407) (lf 69825364451407)) (lf 3227943)) (node (node (lf 10671579287) (lf 8265105209906579554348) (lf 10671579287) (lf 10671579287)) (node (lf 1614019) (lf 1026943868799320160) (lf 1614019) (lf 1614019)) (node (lf 16577847527) (lf 1044939574134636606) (lf 16577847527) (lf 16577847527)) (lf 3416479))) (node (node (node (lf 1188963496369373188) (lf 83571339903000) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11879637129) (lf 1008906378532094006) (lf 11879637129) (lf 11879637129)) (node (lf 8707800064226900869260) (lf 1130496975293464602) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 9445818463007429755056)) (node (node (lf 3422773267) (lf 1008905279020367900) (lf 3422773267) (lf 3422773267)) (node (lf 12819243183) (lf 119855223881786) (lf 12819243183) (lf 12819243183)) (node (lf 121510330671253) (lf 138002669437008) (lf 121510330671253) (lf 121510330671253)) (lf 3187075)) (node (node (lf 84122774184073) (lf 1053965465221333020) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653868811560468630) (lf 7896161338824648720460) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690018337) (lf 855785094336987158) (lf 53332690018337) (lf 53332690018337)) (lf 3244351)) (node (node (lf 53328528744465) (lf 1053936879261270060) (lf 53328528744465) (lf 53328528744465)) (node (lf 125907840311491) (lf 1080992561886003306) (lf 125907840311491) (lf 125907840311491)) (lf 16175145189) (lf 100059450884103))) (node (node (node (lf 95117487743109) (lf 8634031073187070640152) (lf 95117487743109) (lf 95117487743109)) (node (lf 1044931881714614408) (lf 8634040096878999814198) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 14966972619) (lf 1130507970812559392) (lf 14966972619) (lf 14966972619)) (lf 9224480056518695862450)) (node (node (lf 46731190509573) (lf 1080963973643681820) (lf 46731190509573) (lf 46731190509573)) (node (lf 11216124826914795126800) (lf 128651317035066) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 66526426882133) (lf 1130525565817438282) (lf 66526426882133) (lf 66526426882133)) (lf 3227913)) (node (node (lf 50031738707987) (lf 8264952087519248678956) (lf 50031738707987) (lf 50031738707987)) (node (lf 483357) (lf 9150548947436481200212) (lf 483357) (lf 483357)) (node (lf 6913040483) (lf 8191210140623480274976) (lf 6913040483) (lf 6913040483)) (lf 3318163)) (node (node (lf 2886000675) (lf 981883680853590068) (lf 2886000675) (lf 2886000675)) (node (lf 1761487) (lf 1130517864806744072) (lf 1761487) (lf 1761487)) (lf 15906726093) (lf 1053962166686400519)))) (node (node (node (node (lf 1597603) (lf 774702703086764056) (lf 1597603) (lf 1597603)) (node (lf 11611185285) (lf 8486484157588052852788) (lf 11611185285) (lf 11611185285)) (node (lf 58829979607107) (lf 1130488178797658132) (lf 58829979607107) (lf 58829979607107)) (lf 110621361578709332299202606)) (node (node (lf 1695903) (lf 8486529178191163850776) (lf 1695903) (lf 1695903)) (node (lf 26941055131685) (lf 123151745286202) (lf 26941055131685) (lf 26941055131685)) (node (lf 132505178579089) (lf 138001058676774) (lf 132505178579089) (lf 132505178579089)) (lf 1117028512710705334)) (node (node (lf 84023517546408279848181766) (lf 126450682822684) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12148170899) (lf 1053959967663112256) (lf 12148170899) (lf 12148170899)) (node (lf 15101305045) (lf 999873890375893000) (lf 15101305045) (lf 15101305045)) (lf 3195163)) (node (node (lf 2214846487) (lf 1026915279751872556) (lf 2214846487) (lf 2214846487)) (node (lf 96114251527134608588390430) (lf 8855491115348650704982) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 9003074083391570215076) (lf 104465953390654) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3359091))) (node (node (node (lf 13221601413) (lf 819738699360550936) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 981884780365168694) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388921869) (lf 1130500273559961622) (lf 44535388921869) (lf 44535388921869)) (lf 1657386792662138960)) (node (node (lf 11879456909) (lf 1026915279751708700) (lf 11879456909) (lf 11879456909)) (node (lf 3288719403) (lf 1080980466318344250) (lf 3288719403) (lf 3288719403)) (node (lf 14698602707) (lf 1130534359763107882) (lf 14698602707) (lf 14698602707)) (lf 2105581)) (node (node (lf 48929945346069) (lf 116556688949276) (lf 48929945346069) (lf 48929945346069)) (node (lf 11437512784544503578646) (lf 1035953265466703936) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 105785658223678075989245982) (lf 1044936278552674324) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3195179)) (node (node (lf 14966579351) (lf 8634058105779951190060) (lf 14966579351) (lf 14966579351)) (node (lf 1728707) (lf 8855473108646722584676) (lf 1728707) (lf 1728707)) (node (lf 62129454243941) (lf 1071964470836396100) (lf 62129454243941) (lf 62129454243941)) (lf 3441023))) (node (node (node (lf 1187977) (lf 981868287690801176) (lf 1187977) (lf 1187977)) (node (lf 15637733513) (lf 1080963973643763766) (lf 15637733513) (lf 15637733513)) (node (lf 1695823) (lf 1130511268944838682) (lf 1695823) (lf 1695823)) (lf 2056437)) (node (node (lf 12013707411) (lf 1080962874132037660) (lf 12013707411) (lf 12013707411)) (node (lf 16040452267) (lf 123153758814266) (lf 16040452267) (lf 16040452267)) (node (lf 9003002017000365523092) (lf 1130511271360757822) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3252619)) (node (node (lf 101715094462601) (lf 1035953265466703900) (lf 101715094462601) (lf 101715094462601)) (node (lf 16711622839) (lf 8486529206778466173004) (lf 16711622839) (lf 16711622839)) (node (lf 1585320401457315872) (lf 8781587010278994346006) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3391821)) (node (node (lf 87046201075363972919820304) (lf 7822239241346715402292) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13758931077) (lf 1130484879457419272) (lf 13758931077) (lf 13758931077)) (lf 1974505) (lf 4295442443))) (node (node (node (lf 112159850864772) (lf 8043744270026546003992) (lf 112159850864772) (lf 112159850864772)) (node (lf 1400875) (lf 8486484158687564480566) (lf 1400875) (lf 1400875)) (node (lf 16040845519) (lf 137999447425056) (lf 16040845519) (lf 16040845519)) (lf 2007221)) (node (node (lf 117108257235091) (lf 116553870163996) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879702701) (lf 963882476215304256) (lf 11879702701) (lf 11879702701)) (node (lf 66526426882073) (lf 1130531063778312272) (lf 66526426882073) (lf 66526426882073)) (lf 3260685)) (node (node (lf 85232590957989897410068490) (lf 819749694476828716) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 434221) (lf 8486511196778003169364) (lf 434221) (lf 434221)) (node (lf 15504023779) (lf 1044925280483475492) (lf 15504023779) (lf 15504023779)) (lf 3391845)) (node (node (lf 15235063971) (lf 1053941275965259828) (lf 15235063971) (lf 15235063971)) (node (lf 126458200178882) (lf 1130534357481406472) (lf 126458200178882) (lf 126458200178882)) (lf 16175177901) (lf 128651317035019))))))
set_option maxRecDepth 524288 in
private def p31879 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c4c399808f195a0d2c627843703460462414ce3b02720e8c4e0808d0562334471c8bff016201244148c850cde198c37980511c3a009c61983a702c238f617083529c7720a46428e3303cd3876024813902aa01440138c32905320a471c8bfe90530e9c1708cad0746270404682b119a20abc65f81f7057e0cdc4148e1c9c73099466e4e378f661cca4e0cc1b011a38d47088c850152018c35c8e37197e0ae471d81c1037a06e46848c4f18d606344e081411c712706025879b1c32270404a82c7049a32b271dc08d1bc238d271cc26317fd38de60d808d1c6a384464280a91c320b5c031829d0d6a1acc155829b1932006c00f802d13b631ac0c680710df61b5c38e83a7013e07040de84391a12313c67d80d50a1605ea71ac6b90d660adc15d82dd1c5538ce04b8099074d38be15d8e2b83f60a6a714c1b30d6a38ac2a84e138f6a1c12708c1b31bc30b5c1d3408d811a33724e0c0d500963782411c095136a1c920c2c6b5030902367118cbf13821bac642808d19a20e8c19b83450686313c656804b03ee0b1c130826b046e32645ff8733005202bc0a086d70de60142375c1b3074d02367118cbf011a0a7c64c82a3183600f415f86b5190a38641328bff00fa025c3758185066e0d141a18c6b189e32b406a81f7104537fe06a80951bc31c0c38287070dae1b6c36f87250e3e1c540ee817b0a52046a4edc1b90f0d270e06d812e938302647118cbf011a0b5c668829f19320a8c60d88bb807a01f2414c04d046e1ccc36b86f301623864411814100060142411c04d02820464378c23706d71c5c3cb87388627046402887130f661bca046c3a31c221ad418989c306d60e9c17083a3011a388c65f866f0cc60e1462783531c5e0d7c1ae868d1382208c3658ddb1bad0dae35a86b3012e07040dc81b31a1222ec3784313874638447118cbf1c2638a41d382e107461acc4eb8995011a0dac6ff866f0cc6313c1a98e2f06be0d641ae84af13b625f441486871bae0c4c6f087a50f761e7a718c44b0869384e7098e29011a1ad46278e311a120e9c05082dd0aa232fc2718e2f9c5e10de06780d5086d38c66278e29011a1ad429a8e2d0a1631ac0c48e23019e32fc717c04b07460e9c19b82bd05c20484656871903ee08dc373873a9c5b1ad435986f09c5702841d34e298d6a1acc0e081b91a1231ac713c50b0de11e363db878c9c4b1cec04a86e70e15385e35a8e169c471acc710c2dd052d387e1178d089c370d141d1408d833602341d34e1983361ad40ce819f1c31023e0fb8236811b066c047808d0d6a028417082dd1c3632b465f8d0903ee154427183a3066e08dc39c86e30e2e387c6358189019e038c06e8c4f1866047409f8d049c3f068c70ece11189d0dae1b583a29c371ad40d581a71c33313c6358e1781c606224eac2f3139f02544dec747136b1ecc38149ad8d6a1acc05c82f30e8e1b5c381809508c21bc245dcc6b190a26ac35a850b117526ae0c5818d1866306c3dec03b00f91e6e35a86b308ce1bc65af8cfa8dd7025c04c83a88dd31bac3cd45d98d061b2c6ed86a286d70e14378836a886f1e1c635436b8d6a1acc4d584370bb217244da89d513b627044c989cf095a1a2c2bd86cb0f7a1ba43c687a10bd20dac32e44378d721adc35a86b30cd6198c32f85990d560f741ea89d5138226b421b841919f51bc670886f093571aec336865f07c213623c3c6b503111bc670a8d050d721adc35a86b30cde19b433586630cbe0e1462783530de2166c2cc8d0b0b7601143c384f303822d7c2008cfb1a0219341ee83a701320b5c0408cd1183618f421f89aa8f0f1ad43c384e51a12070423d85508f0f1ae435b89b90b8626f420082610ca51bc635985bd1bbe275c2e489d10af61a1435287a50de21e1c2d44ddf8d06377a70ac34319b9384e1d18e11868a33721d2c4950c990e8e1d2809d0745383e35982e50c66027c1d347558cfa0f6c29184d88ddf1bbc3aa4e0d89a2382e3b686a70ddb1bb43d74e059c0a1ee2704c1d10abd381e34186cc8ea31edc3a84e038cfe380a702c6f10f4a1a9a701c31b066138060e083a70142153a6ffc98d06e2267a6fec6830d4d07f60fe80209bf71a3c36647538f761d4a6fcc117067d1c6e376871a8bbb19e42ee86aa96d31da43b7c7bb0edd2d9e33b858b803600742c54b658d2613f408b84e88ef31ea43d5877896c719ec2cc86c309b12d8625584ce8acf0ef42b34b5f88ea0ef421c46cf8d9e2d7c2df85c516cd2d7e5b485c116c91b3e5b18b610b862d7a358c6cf0d6137de17b8df58e661ecc3a341ff8f2e1c5a0fec1fd03fe19da6f9c0c30362056c0f3448b88c2122a284c509045e2b220f7c52108b907a60f7809703d137c630286c49bdf02740f54ded8d662bda6f5c0c9061937a63d987608acf11d4218454b8cc613cc2a545658ace15943624ac997ea142c5fd45638cfe08942d0454b8d662b222a4c54b013e1522117c1b50ac611c42a6421b845e086c0104de78d4a164c6f2c7a70eff1edc3bf4de38a421b12287c4190a1d37862bc865c8923124425180a29bbf1a946eec6cb1bb71e946ecc7bb0f71375e34384ff0d4d375634486a69ba7374c1b8837d1219374e4918377154d26961be838313493746491837b1189373e25d84bd00413736306860f0129372e10082db0495143629484af0a19) (ReplayFast.packedGroup 6 0x1c1c04a80b919e6393e060807c93a31acc7278bc89397328c5fa82e1016237da0ffc6b31396274430581fe80e706740c6809500e638d638187b30df52ef635982dd052e2ef471a4e6d806a01f271fc6b315e2182c5754e318d6a2eac576817312cd0476236811c977b06f435982dd052e0ea4157834504e51b8e0f8829a85c307dc11c4089810e02341708089037a385c71f8c59195e1b8c5de8ccd193a304435a86b30cd6198c5af8409198e16ec2f1850b175130462d28409199d2ef60de89d28dc72fb40598cc91c36101413d411d8d6a1acc718408985c20294044808d010e3274167804d187e304471f8caf03ee04745f680af18e6061470f8c59046e035439c86e30e2e046409c81e6823b021c046811d182238fc17080a5198200d464e8caf03ee38a4167804d0d721adc33586630cbe09c4132864f0b76333c645859b056a169404082390e6e1b7c3ca8bbd199218dc4e6861d1c9f0a045764bbd8d6611442258cc5198e163c2f18bbc98230b840d98c73016e02bc664840717d92766337866306a60e8a170c08d1c52021c64e82cf009a1acc170809d033606f40dc81b318b2019404a87070dbe1cdc6608e4f199e169411c81f103ee0a6c65742e1810e32740468e6d1c7e32bc1d380a105c2276460842e183ee0b3c02686b50d66385c62c8e6f047216946678b5f198e178c1708ccd0a162ec430885df175d39be70b8c591c520b3c02687370dbe1c1c04a81a705c23332736c6b300ca019c62c8caf0f0e0b74735c01b0535304671482cf009a025438386df0e6e387c6084e4f84ce09c47364c11809a1acc11b808f03e232bc16e829a93b30614727411d8746021c64e8e351c4632bc0fb8c0f00c6023471482cf009a1ad4359866b0cc60cdc11b87350e6e1ce436d86df0dc61cfc383871713b23324735811d182202542dd80a716be2fb466382690bc6322c15282849cd7018c0cd81b3012a02a46394c1193b2332464e8e351c4632bc0fb82cf009a0cdc11b87390dc61c5c39b86df0e0e303c0318e290d6a19bc3368663023a025405480a718e62fb41178c11199a0d4c61f826504e2322c66782a50b4a332c27984e5137138a635a86b308d2336e5af8cc69823303c03186b5045e33342358095014e37cc5f6411d8d6a047470b8c59034e0674666822f18e5276664e8e351c4632bc0fb82cf009a0cdc11b87390dc61c5c39b86df0e0e303c03180ad08ca02540cd811d1c2e31640d38ccd009a018c23282cf0e6e1b7c38380ad012a066c4e9c47b05c31ad409fc4ef0aa104760cd8337193a013461f8e4f033e06ac3c38c73199a033c06e8e291852138c08e813f1995021e170808703360e9a0ffc6b3139a27644e94087811a39ac04382e10dd607fa4ecc61513b107fe170843707460e9c19b834b038206e466082cb00ce304415180ab19b23104235804b012a1c0c36b874705ee18e40ff825f19b539b66398c8b17da391c61f4e6b810e38d47118e409cd31c5408c4e6796be3182732c051000604623a7c0b908ca1d3a17cc2f90129396672c846517ed39863da8748810f021c127808705c238540468e1d033607040de81b903660e8c19b8251188239846604e639cb60252730ce5303fd397e3d187149cbb1acc5a98b4d0c2a2d222e6c5cd0c9d396e38a8e458f461c1a0ffcbef00960b140588c7518b639140a080d50e1207fc08c4e59858a39445fb874f812a18ec17cc70b05f21b9e373874e9caf068c0d38c4a80130b1435a86b305e627543a3800900961b5c61e873d16be0a1472ac5e31889394e032806718ad394605c80b117ed021e1708087074d393e62c81a3187d393662b81a31879392e646829f196139263ae8422810f1ae41708e15056a023404b819b038206f40dc81b31c82019c1658087191630e46298c6d192a02d42358c231bfe0504646825b17cd308e0c5807d0076308a043c08d05c2385472082cb00ce06cc0de81c10336021c6398c3f199a11ac7238e4917d937fe0258dfe9c93096c6604e47809600a405781411c87014470cc095136b26d43794087811a0b8470a8e4103ea06cc0dc81bd0382066c04f86b9056a0a7c21b8e430d6a1acc04380b50172386463e8e3118f5390e16580671c861d1c36b87031c8b310466c804b08d60252721c2cb0d6a1acc17b863b1882335c0258e191c623352720c4371961386616580670d6a1acc23485e3137e0a1439f86db0e0a025405a8c510a16320270ac6b304020a6a046ce15011927060fa806708a2112c6788cfb00660ed4009443786860e8a046c437011a1ae44e0819b1c32321470882b51c7f0b741d349c1995a38fc66882d71c820e9c04689c1055a32fc1638067009a0704684879b012a1c1c36f87371c71390671f8cd11c2232140578bff1bc206f41d1866f0cc609ac1a94e3f886e326465681f3011a1ae435982e9056a0b7414d801b13b631ac0328e3f1c7602d43758c849c7f0b74719845f0f36028c0e08d089c770b0402680950e0e1b7c1d18737066e08da21bc9c1011a0abc1588cbf19a2019c15f8437033607040de81b31a12313c642879b009602d404a87070dbe1cdc70a8cad1c73023c70fc3370745385670a83a29c3b0b841d348298d6a26b44ea8d010f36387a21bce3b027227040c28c6b07460cdc71c8bff009202341588cd1055e32fc15f88290dae)) (q (ReplayFast.packedGroup 6 0x169c6228bf519f218e42d288a7028231ec37582dd196a27444e546d78c7618e467f41ff85de0224043808d0d721adc33586630dae193c2dd8b4f1922325c36f86390b4a0ad464489d103fd2d3e335865f0d72166c5a782768dbf1ad435986de969f1ad43598b5f19f218e42d28bbf0b1e1b6e2018cec8daf013436d82ef04d2023404482c50d6a1acc1388b5f188a32445fa81f3016200a45a78bc905ee182411c87330dae1bcc0288e31828a33d25e4c04d0e8e1b5c3998e70969f0a7414f8e2319691b6e17782690d6a1acc36d879596be311236dc087011209a417787950cc619bc1d18353066e023435a86b300962d7c36d49db93b6315236dc067058a1ae435b86b30cd6198c65181f7011e1cd436d873f050a0a7c64882670c9e16ec73f8cf88f2b023435985a7196a328c16e829b0dd60e9c0f88c7b033607040dc80b519ee318423580651c751b7e16e829b074e007c04f84388b4f1ad43598b5e8a7302d40588be485df2f2429c8e3103ee02342f18e7d009a11a40348089058a1ae435b86b307460cdc1af808f0e6a1cdc36d86df0e7e1e54142829f05d60bbc5a78b51169a1874341864f0bae169c2d28de716812f260468e310bc63a0473e853908d201a404482c5010e3a140cd81a31c720a7c5e48267030a314a5e4c6b90d6e1acc33586630c9e16ec74482ed179216940c28c689d131acc5a38e5d0c222d4271cc1f7009a38e2743c35d07453a160fb8e3a9c633a0473e8539009a0234234806901120b147188e231d0a3a1c638819f012a1c1c36f87371d122fac1388265197a32242d281f304713a26026819f012a1c1c36f87370e061b5c3798e47028232240288267000a32f42d282389d0f39f40d986eb01320e8c1ae81e69d0b388c05280b5017202c40558c71196e2fac60681b302ca00d4040849503d939360dc81849c6339f429c804d011a11a4034826901120b1435c829d1c620ad41338265197a2fac31c80b1139e066c0c28e4c9c633a0473e8539011a11a40348089010e1ae435b86b30cd6198c16e829b0dd6006c0f889db1d0638ec05a80b118a22f94138864f0b76320c31c85a51c613a0e0cf81a318a13a0673e8539011a11a403482690112021c3598e81187a0b7414d86eb003607c461b89db016a30d40ce8e3a9d0301a416286b90d6609fc2f181f71d0209c41338be118720ad4058829f0ffa0a144eb86110e7e398417b4e818d721adc359866b0cc6193c2dd8c4d1cff18e42d28bc89cfb021c13489d8971313945c44e79853e3022547c6b315222a3c3088a8a8a73021c29c8c9e9c93009c0284539811a021c04482690a72326c2f186b90d66392413382b5190e0a7c4c783711345392635c86b70d6619ac331864f0b7632ac31c8af306e2397229ccc3b009611a403482c50d660b7414b829b053a006c10889db190e31540d186eb13b231bc05a8e4717d2273c1388639195509a6043853904d12ea65af8ca2939f273c17b47fb823a194a134c08d010e09a45d487fb01112eee19b808e84d32ea40de8e1704d20224043808d0d761ae435b86b50d66178c7248c550b4a31a44e98c671cf210143298baf17ae14ac2b48bba9cf318ec2028c629c9302345d481bd04d2021c7248e789cf71ad405a80b918de08bc6524e798bc639e44e98ca89cf31ae435b86b50d66142c5d88611175e39de2ef864e9c9302345d481bd1c2e394c04482a11c9139d64e98cfc9ce7274c60c4e4983ee01342f182c51c730a1439f86db0e6a38e25dec36d15a52ea60de8e171ca609a40468089058a021c35a86b31936315c0268b5f13a62ea465a8cbb08d2069c28580950e0a1c1c36d86df0e3e1d7439b8bbd1c9239c670f82369cdf18443048bb09c930a7435986b516be32d423486b90d6e003400881f302f6109c2108c890c1218540378bb3181a194c722c0c111752ef60268469058a025438286db0eba1c0c36b87471c760bdc0088609084d09a60de8e17011a022416280870d6a1acc5af89d304d214e464d8cbb18ae32d42358069175201340de89d31976069c04a87070dbe0e8c39b833704792ea605c80b1196e26fe2038bea8a7306f435982dd052e0a6c5de83a904220d14204827484d306f44e98e17011a022416280870a721fec2f187fd18aa09a465447fd80ce01340fb82e10fef0a1439a87b50e7d09a60468087011206f429c87fb0bc611a413f8067058a1ae435a86b30cd6198c0d3850b0fee2ea44df85bb056a099c13487fd012a1c1c36f8c9f0e6e0b823fec0b117dd1fee03381bd13a61acc35a8b5f1c2e31846518cf7034e07dc2358e3b017202c4679840717e914e603389d30d661ad45af8e17058a0a7414f82a30ff618ec31c82ed05de14e46308ca319ee069c02682e108d63892310ce450e6d14e635a86b308d2178c3fe8539009a39c43fb453988d2178c3fe80670a721b7c39b82e1194a101465545398d6a1acc3838795012a188429c8b2c8ffb019c60c8c95195233f401e804d01820204170843b08a21cd467786db076a39223fdc9d31c2e0b1473784690bc618743ca86df0e6e1fec654804d05c11fee35c86b70d6a1acc3fe864f0b9e1fec7398ba88ffb1ad435987fd175e39ce1708e718a163152737c2a3053e0a7403389d30d661ad45af8e17058a30546308ca3192233dc02682e1007a11ac0d387370dbe) (ReplayFast.packedGroup 6 0x1acc04f81bb0c5e312c3638c4e936b26d402948239046077a707c7970e1131fe63f8c3702962f8263fc14502862f92624cc4918fe05045fc4df78c8e18ba455c4ad0a0a3832376c6ed0ed91ff63bc855e8f871a0c35247738f6e1dca3d4c7ab0f511dc638580948ed7317470b8c4287131dc43be87c286bf1edc3b542618d6a1acc758826111560e2470b835f1986310c0258e9718ee02d40cf8185013a027c0dd8ce70ffa32cc14d8e15003e07ec6508439191e0b04670806908ce273c7238cd30c6a2fc4317827119d618e467447fd8d660afc6fb8ceb0c66168c3fe85b9194137de23582bf00ce02d404a89cf0e0a334c31c87b519d21cfc12e828503ee32825e6c6b70d721acc051862f0c6603045e2c5cf0cad2bae669863904ba33a23fbc27119d11fce14d8cb286bf385c1af874f0cde198c35c835706a2091470a824f056a1ffa1afc66f0cc61ae43ff87e706ae0d441228e1506bd1f9e35987f2871322ac3598c5d07121f9c3f9ca911d6637b23f3c8ab18ba0e243a7c6b30fcd0e261c4809d04c231644558c5d05863ac433786630d660cdc1228c5506ae01343fb82df18d61d3c62883af16a21b1c5e6474f98d6316416186b50d662bac1d58b51072a1b1c633822f18c61fcc3a74aeb98d6316435a86b70d721acc6f686c718ce08bc631865313af18ec57947ff8d66275a3fbc04d18ae394c0fb87f7011d0e2645582611d620e2462e86b31c2a1ffc4ebc9d7131d1ffe35c82b5049e316a3f3ca9115490e2662a826118b222ac62e82c31d621ae43598aeb178a31441c48ded131e1f9c552838d148e2f5c62d873706ba1e8c3a0828718ae0a6c0fd82bb092302f40f34389978a314457588ab18aa098462c8c5d1d6219bc3318a91069e0d741c480a5017207b42488c6287132a4419b804d05861acc6fb838b07122f5c39d87330eee1ecc385874705ee18d470787ff0129383e359845f014618bc0658c6b08ca318a5ebc04d0d662f5a6fbc04d0d660bcc3a587a30e6e2f5e04782370dc6315a5e2caeb11562f1462a804d04c2316462e82c31d621ad435981a1075e02d43f98b2d16a2275429b8bcd93a6319a575c8ab178a2bac0d88c50978b315462e866f0cc61acc61a835706762a445234aeb83363154026826118b222ac62e82c31d621ad433786630d660ebc05a8aa50fe62cb45a88a9113aa0d5c29b81bf18cd22ae1308eb10d663a340448e4d18b239f462a804d05820e8c1d38e0f066e027c0d985a30c5e314411e8635016a37da413c737046d0d7e12782b484c33ac45758e8d1d6a3ac457583a31d622bac7088c511d1a197c337866b0cc61ae435983a7037a30d45e283531d0e0984135826d06be2f8c634859b0282228441388ab060e17144544bc59d1a0e9c0e08c67037a30d40cd8e1118a2093412b8e791c2a314c5f1808d18ae394c23582cb1c8d2bae575865f0cde19ac33186b90d663a9c62e8eb7060e2a44756838b17ae3aec1a7824d04b20924634859b179a16fc5e24ebb8cbe19ac35c86b304c209b41af8c690b362f642e28bc49d5b2bac7538c5d1d6e2a4417f83070cde198c75d8249069e09b47568c689d771acc3158e8918d53ade7538c5d15d61acc4ebc9d70716268a753caeb0cde198c70b8ea704aa0d5c75b8a918d662a441c3839316a12a463598a910716297275bcea704da2bac67483711d5b1acc335865f04c21ae4136859b04aa198c4d18b41060e0bfc5a685bf1d722d1a753ce170cde198c1a88aeb0d663a9c52e8b510726334a753c66f0cc60d4457586b319a60e2c1c38a9095d719bc33186b31bda263c18382ff15e62a947538eb71c2e2bac1a88eac95d71acc5798ded0cbe19bc33586630d720954130826d06ae166c5238ae3071a33a42df8aeb1d7316ec23e862e9d6f37b432f866b0d721acc62e838d148e316c130826d06be31a42cd8af50b8a2b8a753c3a703723a9a75ac1b9074d3a9e62d8e1118a23a343598e8704d60d1475388549d630dd47584eb3871a291a758c6b306f62a92757c7a30dee0142756ca47071a334a755c2890e821cfc3d187b50e6e1d2404782e1071a168c754c2fb0c6a18a2753cc3502822f8a752c68d0a5a1b32751ccd3049e0954647829f19853a862d38ce09d3f33842348cea9d3b1acc14c8297003602743c34e9b83e20a6274cc02b00a93a5e0d781849d2b02dc04a81cb090d385e0db8e169d271ad47474e918d6a009c6158e8f81ba061a746c2e505ae0222703c2e5074d1ef605e87bc8f731eec3dc8e068e1f1c3c3da86f49d17315c2f18c6095932b245f14e858d6a1adc35c86b3045e11fc32b862e9d070d4c0de83a69d030afc1608c9a9cff001402a4e7d85d2022473cc3a30492383a738c46717510d160de83450751392605d8e6c9c77025c3de4c019c763924600818b180939260ca818d183d38ee6108c510322301a71cc1650186079a709ce83186a067461b4cff812a384c39f42a7854e39e46064c978d6a1acc5af8cb4979330f46138beb169f04f408c49db816202ac5ee42a7854e0a8c64449d18f461bda4e5c04d1c911b7e2f18ca285df1ad43598469175109a602580951cb60482133c0cf01aa276a044c0870d6a1acc1778ba904d2021c04489d883ff02e404a4089809a0bbc134808d01120b1404386b90d6e19ac3318e8703fe099c132864f0b76))) (q (q (ReplayFast.packedGroup 6 0x2bc005819b1cd206bc62c823b18a60aac0dc8c5684770504057800b0336027c04e80490d6607cc18987db059e1ddc635873b047506be0cd8e69035e050405780491d761c4c3d986f3136a303c01280509cd3050405782c1062526d6024814103363aec38b87970e721c4c3d986f3015e027c04e86b3136a0c4c02882cf000a00a4723823b8476168c3194e63831a01c2723ccbf055632624dac141033602bc0dcc2c7062506be0248141033606bc75d87130f661bcc38b87970e720504057819b013e027402486b30626014416082c7059e00140148ecf04763b242d18633197d06be0a080af0016066c04e831305820b1c62c8ec918ad002e04e86b50d6606ec00581af1d8232a20d7c09f013a1acc7568ee503723c140d741b980ce01a464b41af9d5a391c77581af0372066c0248e63196631c405781411d4e025438389b50f46000c7344ea79d5a027c04e86b305a2307465f49b59dd606bc7568c71028202bc4da4e639dd606bc70b8e631d4e050477f4e639de2391c77581b90336012476d80031d2204641648e629db73bc47238eeb0336012435a8eda9de306bc02780af0a72029c7788c729e070b2415f8cc2936b01244da4eff9d263082778c16f04c206bc04f809d0d6602bc0598c7d180e047477f8c7a9dcb3ab47238eeb035e06ec0dc819b0092339c6408cbb015e019c1648ef1012a1c1c3d187151dc93bc60dd809f0d6a1acc7848f0319ed391e775800b035e06ec0dc819b0d6a1acc7788ca919ce32047568cbb19b2019c164824f192a391c786cf091e172d7c67b4f09813e02743598469183a3422783c5e319ed3bc6005809d0d6a1acc7788ec19d823b7464d4ec180163c1c7388eeb035e31bc0a081b919423b040cd804900ce0b247214f07804e3a4c6124e718d6a1acc7384ef1813e02743598ef11e0b11ac60e879a9e0710e400e81869e030b4465f4eff8bc637dc6424ef7875e0bea778c6b50d663bc477b8efd049e2d7c66a4efd8d6a1acc5af8c909df73ab4658824f19113bde0dc8ef11d423ab477b8c969df32d7c6704ef780ce3bc477581af03361ad435982c91c8e3bb2778cead1dd605bc13081af0372066c0348ef10bc632cc63882d11962093c779ce4719113bc619b8ef11de616e477acc99049e3372779c09f013a1acc125863303f23262778c0691d5a3bac0d781b90336027c04e86b3183a33ac6428cbf0592391a775c00b02de098470b8c3b1d5a30f42d38c450bc6313c770c09f013a39963598c1d8b7218ca3ecc5590919002e0d781bb0372385c0cd809d009230740058c371886312c05782cd0f2a1f6477080950e0e1e8c39b86e3813a1acc04782370dc630f23ecce170372002c62182cd035e30dc0578c1d0cde198c118835702de09840248c3f075e1f6470a400b835e013c0058e65015e14e46394e65983a06bc70b819b0d6a3bc416683131d4e05047478c2086d70274359808f046e1b8c638431380921f6c3bb873b046e00340028312801730740d781bb0336027402486b31de20b341b5800b190205043ed87770e76023c11b8a738dc632ea3edc0490df21c64732436b9de20b3460e81af0336027402480af014e301c7498ec9184231c409e80d1011e0dac08c400b9de20b3460e819b013e027402486b30fb61e5c3848739046e08f400585a3012a18cc4c1c46b0f351f6e77882cd183a385c0dc866f0cc608c41ab816f04c206bc0cd809f013a01243598ef31dd629cc3ed8983060e18bc5498c850c123734310c6210479260e5268e9d13060a046384a73983a385c0dc866f0cc608c41ab81af0376027c04e86bb0d6e1acc36385350a563214319862f0c8e15bc1fd8a729de73bc460e8e17037219bc331823106ae1ad47778a549de330740dc81af0336012435a8e9118ee02bc0a08edb80a21bcc3d987131db53bbe35a8a83071628fa776cb5f18f53bae38b8ee49dd302541cf87090f2e1d62773cc71055631b2772c19b00921ad40a08edb8232033c0c34c1d9db605bc13081af0372385c0248c37188602bc1668c1d1dae0ebc70a87df07261fd270ace17035e30dc0dc8c43075e06ec62587950336027404a89d50e060a743d98e9d0e8e30f417d82810c6a38545554ee3988e37dc6274c1d9c2e06ec62587950372310c16681af186e02bc0cd8049013a3b8404a87030f661bcc7498c1d004e051c0284ee180ce018c61e8edf9d92300a3cac6b50d66119c3ca4edb835e06e404e80490d6a1acc19d8e9118ee02bc0a080510de61ecc3818edb058e32cc76ec29b0036061a76dc1b9035e31dc05781bb19ce066c02486b50d662d7c67080691db3119c04a4ed799860cec61f4ed58fce2a92769c70b05063b463bb87449d9f1acc6458e2b195d3b367668c6a855707ec1554ecd86de32fa765c2d319353b2635982ad052d3b1e71a80949d8b1c1404a4de9812a37a42434ec3812a12346f4cde90e051c3e0138049015e062c029870f01f53b060578e9718dd3afe657836f19850aae35982ab05313a9e09e8ea6989331fc6244ebd8092029c03880530dfb274437e4ebb81aa046275bc1b91bc13ad603382829d67383c04a4eb185760ae4169829a9d5b1acc1004e5f809202bc0cf81db0232397c3944ea7828e30da73ec7770e010b6e05f82b11175080610082db053539e63a280131c9b1ddc3724e159c2e) (ReplayFast.packedGroup 6 0xa5c00f829d087227542348cf684cf0124166833b01622f5c00080650016066c04e8ba904ce20a4363846b1dd120a635988291d9a37d614e829697af027c04e86b30c6618bc2d186351bea08f2000c2cd0016066c04f809d0d6627645eb873b0e661cdc3bb87b30f461c2c37c87470eae0e7c3638c6b0c5e18d40008c5901620bea000c09f0d660274317800b033601243238c630166118c04a800100a926d6133838f02e62392133c6b504ce28fa4cdc00b1d82317402c81b90fe6045404e8eef136a1f6c0248edb1e2633ac4cd8ed701623c3a4cdc09f0d66027431786b516be33842858a9d165a0c1c14b899b050232ca789ccd30016317403287f3022a066c04e80490d6a1acc167846b1e223b5c78982390e761ddc38580950b4e029c6708c130a163b2459685e319653c4e2d2826d19d13c4616780490162025438187070f661e8c3a3873705f608e431a86090b463a22787c2c1013e027435986330c5e168c31a82391beb37d417d4ec1813a016400586eb1d823142778c29b18e13a1e30380888fb70164005809d0fb63bbc7438c5d0dd63142777c1b5038231da743c09d022a01643ed89b50372027c3598ec11db63bbc16082c7059e3a1c76b4eef8fe60354032819b00921ad43598eef19c602cc23180950e061c143d987b50de61b643ae8b5f19c2142c7788f09800e0152778c0970092004c2108023004a10ec03f8c129ddf1fcc06a80491de208e439d87770b4e33842858eee9de3027c04e86b30b4618cc67585a5080a33a2777c06503361c8c775c37d02f53b963db87a18f42197276dc7f30336012476d82370e761ddc38c8ebb028a339276dc09f013a1acc16082c7059e330c743ccb319d63a1c14b4ec18372016404f809d0d661bac1d1833717520b0416382cf18e631c46428e231d0f0c1c3174ba9809204540cd804f175126d667386eb19011f6e0dc8059022a002c024866f0cc60e14166833b06ae3bbc3f387db13b201946128e87199a02c475389b514993a9e0cd86b50d663a9c11e873b0eee1c2c04a841d1e153a9e04f809d0d663a9a743c33b059a066c04f809d00921acc73e8a4d1d0e1ddc39d823d1d4f168c30a86331a113a1e02487191d7605146814e7d80ca0b3404e80490d660dbc0b98cbb05360a5c76481f1053a306411b80a7004a01c473e873a984b0cec16681150336012402781b51753312475d87170f2e1ce41b549d998ce06d462847db86763bbc005809f013a1acc4ec87db0d8e0e2c29a8c6b147a0fec31947db80161f6c2728c648fb7149c08a86630cda1f6a413c7a3104d27667778267071626d60b988f88fb713cc53d42678a4e0454331866d149a14d42798a3c8373016408a800b013a1ad433786630d66315463786eb036a0d5c6508ca904ce06e43a6c6b51dde0e1c1c68ad684cf016463781b51952027408a86eb194219bc33183570016315404f86b50d66099c64d829b003e10e4651850b071f1ad452a8b3107262a72133c05918de06d4654809d0dd632840058c550d6a1acc1b78a9d0373142c5d441af8a162cc202cc38f038206e40d78ca904ce05040578115033601244ec80590de61bdc3d987a30e261ca408d81e10d6a14a42968e87112106be70f81ae8dff01244da438f83720504057800b033601241c786ff1cd21d3462e8cc301aa3aec72f8713031a1ecc60986f300a60b6c0148c8e8e9b066c1c786ff028202bc16683128dff0e3c0e281150016070c0dc8141015e066c04e804918aa328406a8ebb0dfe397c38a8c0b03161e8c61287571c761d3464d82c907670dbc1cd438f838a045400581c303720ecc62a8ca1031e0e3a3a6c29d00923b241578c9d190e0b0c01482f300a21c9e4e8874a871f1bfc605800b18aa06e40a080af0336027402486b303b61b54395838f06de1e5c64d874d052e3b2414e82f319391bfe0058c5500ca06e40a080af0336027402486b3031a076c36a872b06de1e5c64d86ff052e0a7401280708dab0354032872702f10ece005833b18ba01943f980af022a066c04b80490766338c36a8023004a00a40158c13191e337c03e807f05b60a742268ed719c20b0423089d48373050405781150016066c04b804903720cdc1d187db0676317403287f30766338c36a8023004a00a40158c13191e337c03f82db089a3b5c67082c108c2386670c80588dab002c62e80d5038a04540e18141015e066c02486bb0d6a1adc02986f30f661c4c08d84e30ae615221d9c00b18ba035403281c5022a070c0a080af0336027c02486b50d663a9c02986f30f661b54389801302360ecc27184390a9233842a98ec09d4f025c01180250056304c7538cde9d83002c62e8065015e066c02480530de61bdc3d987a30daa1ca400981dd076a3b0466f47f3813a1acc0f881f70fe53b0604b818b031a30ac609803b1d4f114403f47278d6a1c8438f87a30f6a1c54393811b1cc7077427185530a911f6e0dc8337074632841c3838d001631540e280970d761adc488818b031a074c6128c0b15be00ec03f84950ae506e60a080af022a002c0cd8049035e31540328ebb0e261c5c3d987970de61c240dc80950fb6321c4dac02900a11f6e057809700920144011802518160b6c03e8c9d055e3a0211dc0251cc506e635a866f0cc61acc7388ca903820d5c6508eef0fce10745d441af8282)) (q (ReplayFast.packedGroup 6 0x38940f8800d000a07dc14d8c9708ce142c04a87030e0a1c1c38487b30f6a1e8c3cb86f30e3e1cdc3ba805102fe05ec11e839303a214f2712c6350fb608e423184670e6633cc3d986470e8e3bdc6634c4d812a0ebc4dec9bd05f51fce1b78ace80031c0404f809d0d6606bc31985a304ce06c40de80590002066c024876b18ee1fcc6738065015e1f6c4cdc6b50d66119c77c4701813e1acc04e81af0c5e099c0de8701059a0b041638cb30736330a380c09f0d6602740d7862f04ce06f465082c90586326c64e839b860e0a5a0d7c267037a06bc11dc23b059e0b44650423b995a0b3467541af8e02099c0d881bd00b2002c0cd809d00921acc0d78cad18d632146758d090f36019404a87030f661bcc11d8cbf053607ec73e8c988477002c6358065033601243cd80950e0a1ed439f871f012e1ad4359836f03ee0a0c14e89ab1c4e05f20d7c70104ce06f402c800b0d6a1acc0d78ca919ce319c11d8cbb06de0e6c3fac4691e150e6e11d8cbb03ee002c63380650336012435a86b3012a1c143da873f0512178c785423b8016319c032819b013e027402486b50d660a6c00f81fb0872325467b802908d22ef20d7c70104ce06c40de86b504760e6c3fa899b189a31bc6508ca3193a1b1c0d74dcd875e2cc2626cc4d037a06c404e86b50d6607c40f987f305363b3c3638c71196a06be1d781ae989b11ac0cd804900ca025438487970eea1c1c3d187370e061ecc3a381bd03621f6c11b83371c4a1b1c6268dcd18f6142c3a64e258b4611ac0cd809f013a1acc6708cb31986142c14d8297003e0a741ff82f709c6184429f4c4d8d8e37341d78c4d0e993736032846b0d6a2cc47888c4d8a16331a3fac267037a06c4235800b033602743598c5518ba314462c8c570d8e0ebc14d87f503e23c421cdc267037a06c411d846b0016066c033839b18aa31746288c5903ee0ebc788423b88d61c0400586b50d6608ec1308c4d16be3a2a626c00b033602740248ec9180a018c0128bbd812a2ea638187b30de6015211dc46b0e02099c0d881bd0336027402486b300ca025438187070e121ecc3d187970de61cdc3ba839b133608ec6378c7718f631c477386c70a160a6c37f853f00360dac09c84e3066e04ca11dc46b0e02066c0248065012a0e6c4cd87090f2e1dd438187b30de61bec13381bd013a1acc5de86c71752142c65a82971d920a7411d8c14977b019404e86b319660a5c764829d0476304a5d4c701033614f42ab8cb9013a1ad476482ab12a207440c686ff181126d61b48ad69337027c04e86b50d66104421c801f0536325a1cdc46b0e02066c0248065012a1c243cb875904ce06c40de86b50d662d7c0cd86b50d661b8c414839b19c120a6363836f075a0e72371c6b50d661b8c63b47958bc62b4a380c267036206f402c800b013a1ad435980af0162029c0598c5118ee32046428c73180e31f4764811d18e21b8e63d836f0bc6142c569426780b20004005819b013a01243598c351876312c03282670f2a1b8c61e829b003e1c0462782cf10521f6c05880a71dbe30fa414c09f0cc619b42d184f307fd1c06000800b186a0164625809f0d6602743718c3d18760a5c3ca826700ca066c02486330c5e168c38087db05820c1c61f47db9c4a08e2371c00100b2312c3ca8c3b04ce002c61a80650336027c04e80490d660b1c3718c4f0c6618bc2d182390e761ddc38580950e0302c40598c3f0c8e311a371c00100b2312c0058c350d6a1acc2d38c450737142c0dcc5e31779016600081bf1876099c0058c3500ca070462182cd036a30dc057866f0cc60d5c0cd809f013a012435a86b300b20ebc3f3874d187e06e462786330c5e168c3238239188e1cec5af8777188a1c2c2308094837331041d78c3f04ce002c61a8065059a02bc0cd804903721cec3bb870b012a10742d38c4483730b3411c85a504da313202cc001037e30ec133800b186a01940e08c43059a06d461b80af0cde198c1ab819b013e027402486b50d66016411c85a3073618cc61f8c4f16be311423480950e061c143d987b50df61cfc0dc8c3d06de178c144439b84ce002c61a8065186e02bc621819b00921d3c7878c4f0c2e3c42133c09d0d6607c40fb829b187901660248001037e0704621800b186a30ec0da8c37015e016403282cd0cde198c1ab819b013e0274359873b0e661ddc3d9870b0e8e099c76b82fb0e9e18d46e6862f189d099e0df8001036a30dc057800b186a019461d81c118860b340cd80490e761ddc38580950e6e1e8c3ab87410e02027c04e86b50d6606e461e81f706de0e74144861b189e18bc3238c4716be118462241b9801606fc61a8065036a30dc057809d0d660a5c764829d0476300a02cc065059a066c04f809d0d6a1acc371873b0e661cdc3bb87b30f461c2c3a38757012a0e6c1b78c3d05360a5c00f829d08720bcc6228c3f08d2118477140018cde198c08a805903721f6c4cd838506ae099c000439f83361cec39b87770f461c643ab8121073e14d41c74001867600045d489b5105139f60148054984b1ad435984691dd920a6666838f1cfa28da133c05903721f6c4cd833b022a19bc331838506ae0004166804901622f5c1338ba9105234225d4c33b184a0002414c065059a1ad4359882919760dbc51f8a4d1d4e291a414c19b013e027435a86b30536) (ReplayFast.packedGroup 6 0x3ba604f809d0d6a1acc73289831e193b9e0008ead1db606f477082c906de002c729819b00921ad435980950e0a1c243da87970e7e1d6402c8ee71a1230c66408b5f0316063467b8c311832178c71d829d050d3b9e77082c906de1ad4359850b1c5a1b1c1ce8ee716be1b8a773c6bb0d6e074c2b68ade9dc31ad43598ce716be142c6704edb992e142c65d4ec38bc6338275dc0d51879398e65982cb19d5302660481411cc639c270fc1411c3e3aea75ec09f012e1aec35a86b90d6601f40418019007e10e42294ea3801600047568e5305060a1c0fa8c990bc63bf2750c2590c993a2601f807c9ce301240a0811a9cbf0e0c1434cef80023ab40058c1d84c23a2c63544278bc6109a36ac00b00023ab462b819b00921b525a6c0011d5a31c40058c5703360124606818d15d632ec36ac1bf187a050475d86d5070e076a575c6b50d8e142c4a847ff85923c023cdce9919dd1bde0a086d486db156476140098002027c04e800906da330c732808686db0004004809f013a0db47148e6519a10db60008ead001232bc164800b18b20dbc729819b013e027402486b50d66025438287b50e3e1cfc5af8cc71cca3344129c5e305120a1c006838302f106be164836f001e00440bf841f05110026000809f013a1acc60e81af001600047568e5303360124043826700123bbc63b8c5d19d632cc67381b108d6310c04a80d50e0a3a843da850b0e3e0db40bf400984a60004756808704ce06bc00586b30f3611ac0048c5118e20dbc5558aa50bc61bda235c46908d500260da81af0002021c756826704a61e6c0058e530336012404a87030f661d1c00486c71976336412787ff1929002600580011d5a394c04382670336012404a87090f2e1d640d88253073a002461e836f1869002600580011d5a394c04382670336012404a87090f2e1d64129839d0e061ecc3a386f3036206bc3cd86b9001232c477d824f00520ad41798051054e04f43de8c268013002c0008ead1ca6066c1b78261050200223cdc00b00023ab4729819b0092321465f81b51a121e6c04a87030f661d1c77a87ff853e0bca129c049001600040d780871d5a099c1d582528def1ad435986c70c2606d477646138d6a1acc785446b8d6a1acc612846b036a3c2a129cead1ca6066c7778c7718ba339c0d8899b1886025406a87050f6a1c7c750850b1dd506be000809f013a1acc0d7862f010e1bdc12983af15d633aa129c1af0002027c359809d0c5e021c37b82531d5a099c0058e530336012435a86b90ffe184c6358cbf1d9a1c0454e8aa5056e27544d6841d1a02047467d4613801600047568e530336012430947ff801600047568e5303360124675861393aa1acc306861316a1094e04f86b3013a18bc0008ead0ffe33ac6598639053e33a41298c8e8fff0bb404f86b3013a18bc0008ead00161ffc552874f1d9a092474447ff85da027c359809d0c5e000475687ff1556182c65f829f1de91ffe04f86b3013a18bc00580011d5a3b341408639197a097465846f78002027c359809d035e18bc0438ead00161ad437b87ff16a62cbc5538b4d050232fc62b8cb30d8e05dc0b98393197606fc61e8e258282397a3ffcead075e3a8c65946f780023ab404f86b3013a06bc317808704ce002c0cd80490dee394c35982f916a62a9c5a6861b1d9a33aa37bc3af19d61bdc2348ea08def002c0008ead1ca6066c02489ce835f000475686b70d7206bc02c80870c9e099c37b825305691f660a08eba8def18d400580011d5a394c0cd80490dee05040a58c0919721ffc14f87d89813339c0df8c428def18d400580011d5a394c0cd80490dee389460480251ce20a8c3ff8c5d031a3af23ffc3af0e021ffc17c89a70c3631aa738c00b037e0004756819b0092315c6598c3d031a0ebc06a86d51cbe0e4c49346f7809200a402886f70f461d2c17b8ef718470a7c6594c0980023ab4005819b012e012471281bf1ce230e46478c531812308c644836f0da939c612980009c4b094c64a47d980021f640df8c95049e3362539c11d19c11f660a08c39049e3102380c3af06de26120d7c001013e02743598f050c6a002c0008ead1ca6066c02486b70d720164043864f04ce3ab412981ae84cf3c0c1618cb2835f02544e787030f661d1c77b8cb3053e323a02ccee10003002c0cd809f013a0124359805904ce06f40d881af0c5e18d4380800118aa31bc6508ca91ce2019405780950e061ecc3a387d91dee32723ecc2670362000463780af0016315403287010336012402c8ca91ce2025438187b30ec2027c359809d035e18bc31a86470fb23292000c701013e027435981af0c66168c13381b100b2002c02480011c4a319c6408065015e29cc7718ccd075e3c3c0f881f71db53b8e04f86b3013a18bc35a864719fa3b7e5af846119ed29ce0cd80950e0e1e8c39b809d0d661f6c1708a729db70a6c65d4e258e02027c04e86b3035e18cc2d182670362002c0cd80490d6a389462880af1cce3b3c14d801f03e210e43ed806918c13b3e7298c571d8307dc3ed4e678d6a1acc2338e669c4b1c0404f809d0d6606bc31985a30c5e099c0d8819b00921ad40328e251c4e3a9c3ed84671dd93a9e05880b318e6191c63e4e27813a1acc0f881f71de1389603280010e02027c04e86b3035e18cc2d1862f0336012435a80af16be)))) (q (q (q (ReplayFast.packedGroup 6 0x31646028c63023a37dc67740018002027c04e86b50d6601640d981b50b4e0d84732854b082a339c67b8d0906de1e5220ac54b06c2169c02c81b30d6a1acc36a8ad315ae10543638ec2882b0d8435a86d5013a027c0008e6500b206c46278415158a139468246d58a96027404f80011cca0d842d38059036a06cc0d886b50cc61acc336836f188633ac67085e309e62e24672454b813a027c0008e6506c201640da81b303623ab435a8cb3187a32ec65f86c7082a2e2c2728cb8882b01640da81b10cc619b427943618012029c059809f0b4e01640da81b303620004756809d0cc619b47708edb082a0dbc732809306c233dc36384f319ea1394566436180b206d404e809f0002002405380b31cca024c7568edb03663b841b781b1082a19bc33186b30cda142c2f18d030a96051442a81e3154a2b743f384fb06a20d8457a443799ce338c609850b14e510560bb8c03023a311a02cc009015e000402c843718e9016600480af014e301c0598c7d023a31ec0008ead18e2016464285e30d6a1acc63b841506de0ed45698c79082e11445584415801202bc0538c07016631f408e8c7b00023ab46388059190a178c0588c730116002c7298c770dc60dbc64081bf186e035420a824d18d91056024802903ea39e41444059801202bc04f809d0d663a9c31740098002027c04e86b50d6600245af8e6519dd002600580011d5a394c0cd809f013a01240048059036206cc0da82b11dd2025438287b50e3e1cfc3ae8e65082a05ec3908eba882b1acc35a8b5f0daa063c20a8e40831f313c0c78cea8dab30f420ac0d506ee05fa0c7c0d506de05fa02cc009001600047568e530336027c04e80490d6a1acc60481c1037e0ac402c841516be063c390871f0f6a1c1404a86f71d3e0dbc56b8ad30daa186c642472182f605f406a836f1885063e04e809f00020704158800b1d5a394c0cd80491bfe063c04a441580b230240df81c10012002c0008ead1ca6066c02486b50d662d344d58b5f0dee3a7c06a836f15ae2b4c0bf861b0e42321471687a3031a118420a86dd1836340455689c11de926ae5a68059013a027c0008c0903820ac40df800900163ab4729819b012e012435a86b3012a1c0c38287b30f6a1bcc38f873f0eba26ac5af8e4101aa05fc1b78c7719c2050471d84269c83310c6228e1f835e109a5a6c059013a027c0008c0903820ac40df8ead1bfe2d32604c0011d5a302402c809d013e0ac404682cb1c81302602c80011dd200240058ead1ca6066c0248095181210dc0de808d1c3e31d435986b516be002c0008ead1ca6066c02480950e0a1ed43ae87030f661bcc0048c41028239542138cd49cab012471dc00700a5387e0008ead1961302638487970eea1c143da875d0e7e1c7c729819b0d6a1acc604817d02f6003c70f836f19d62d7c2138ce09c3f1c243cb8775196631c465d8cbf0d8e14f42ab8cb89813066c04b86b50d6630244d58e1f18ee2d7c0c5818d19c230ac60985e30076109421d807e9c3f1ad4359836f15ae2b4c5af8c318d8e3c1a4d5cc8519d626ac1b7829d02fe00341414c098d6a32cc6388cbb197e1b1c29e81d31661002600580011d5a394c0cd809f013a012435a86b3001206c40d981b51dc20ac476d8ee906de025438287090f6a1e5c38f873f0eb201645af809302ee302406a817898130dbc2358cf70d8e0df41ce446b86de178c72f41779896142c62240939a12142c71640098002066c04f809d0d6a1acc61881c1037e0024158817708d62d7c7328e9f06de1bdc36a80928def313c2348c448dab012437b446b9d5a39946ff42b185620b241658e6519d50ac67568cb31cca1ffa0bbc009186206fc00580011d5a394c0cd809f013a012435a86b3012a1c143da871f0e7e2d7c732818f02ee05e400680d5051239546274177986200240c787070f461c5438187b30e4a0704293819b0d6a05dc1b78c0918ed063e38387a30e2a1c0c3d98725038200047568cb30daa31c2004cc31037e063c02c8009012711ac642400980023ab46ff809302e600240058e53012e01240c5818d056211a42d38c45185a30540a082db1c76324414e802903ea0a0c757874085630634049817102e61acc71689ab1836118420e8413053a0ac46808ab1050e32644e087410f461b726ffcc9708d232fa0c7cc31038200047568059031e108e3ff8e62831f30c40e081bf00b205cc00580011d5a394c0cd809700921ad435980950e0a1ed438f873f0eba2d345af818f190a3bbc63d81af0bc6108c143843b00de0a740418c06969b002c0008ead1ca6066c02480950e0e1e8c38a87030f661c940048cb3192e31c461e8cbf169a0b6c7794c31801600047568e530336012476d8ee91dce070c02c808d0596025438387a30e2a30c46258e1f190130c661880011d5a3b6c0058ee70386016404682cb1dd2394c0cd86b50d66142c5af8c7b188a05046ff4c31801600047568e531dd2066c0248edb1dce070c02c808d0596025438287b50e7e1ad43598173186205cc00580011d5a394c0048ee90336012476d8ee70386016404682cb012a1c143da873f0d6a1acc2858b5f18f6062c0c68c2d182a0b6c71d829d1d453b9e0008ee91d5a3b6c0058e53033601240de8ee106de0b2404a8ee70e0a1ed438f81790006002c0008ead1ca6066c5dec0491779) (ReplayFast.packedGroup 6 0x32ec2f1836f03ee0a2220bc17500b234242348065034a01241688095082e333424f863b0c7233f42028d06893f0b4404a87030f661d1c1d582fa882f1c143da86d90e061ecc37d817500ca012435982d31d920a5c14d8c19053a07c4012839d00e2105c0b88012886f11b41d0c0cd014502360468cea859f1acc167439d804a01d2167c97112da0966304896882eb1acc35a8b5f0a1605d421b850b059e32d40ba82bd00b233ec4c181a700ca01241b786c704b20b5466380b1012a1c243cb875907560e7212cc0590a1633ec36382cf196a0dbc0ba82bd1306069c03280010092328c0fb8259012a02bc63d83a1066e0cec0bb8cd502ba215c09780db19ea052461643a180920e84413875684b3142c65181f70d8e0dbc0d380650e0a1c243da87970e7e1d6412c42cf82ea0af404c80590a1633ec4c181a700ca000402482dd1d5a0b4c6708ca3198e1b1c05880950e121e5c3ac82cf07420e7419d83af02ee335463d834582ba079a167c1750a160b741b48ce082eb05d402c850b19f6260c0d38065000201241a28cb50596191439e8ce107520cdc3cd80950e0a1c1c38487b50f461e5c39f87150e6e1d6424f82ce8f3702bc0588b8918f51cf605180cd169919162378174893f1914043434580b2142c67d8983034e019400580b1014e331c7648c1482eb01642858983034e0194000804919e602cc0ba82bd012a1c243cb8759093e32d41a284379d1a33821a2c0990a1633cc67d86b70d720dbc363834505aa10da1a2c50b068a33ea24fccf319f61adc35c82dd05a633843298cc70d8e18ec1b48afa82eb142c67980b300b233ec4c181a700ca00040248175001632d416580950e0a1c1c38487b50f461e5c39f87150e6e1d64167849f19c20ea404383370c8b0d2c70881770fb231ea24fccf319f61adc35c836f0d8e028c1a180c9086f194c663863b15f50d0e67986bb0d6e15bc63d855915bd0b3e165800119460b3c67083a9066e10da167cca303ee0b2c0d3806506de1b1c12cc28306f60e72005c0490d663ab414d8ca303f60b3c00541758a1633cc059805919f6260c0d380650002012404d8175196a0b2c04a87070e121e8c3cb87370eb2096477083a9066e10dc651834319a910de024808e84b3142c67d8cf30d6e1ae41b786c7068a0964750865284b32bec31d8637198e096467c434586de069c16586c70742142c35d86b7194620a419d8c7b02ee33540ae856903d905d602c850b19f6260c0d38065000201243598ead0536328c00d81f103f60b3c648809500521c0c38387b30f461bcc39b8051046e04e419b812f075205dc19d8ce080b31ad43598b5f00b205d403280490d6633dc21b8473068a0af416c82e305ca0b7c6668ca919ce32ec05881f7034a127c20e8eab1bd9127e02480950e061ecc20086f30f350d1621b847300b233dc0ba80650002013c359862f0c8e191466686e31976127c0d28e5719ce0d141d4834b04f5127e15f80b10d6618cc2d180491cca32a40fb82e10fb61cdc20e87a30e820a2221bc05919ee019402486b319fa02cc230843701420af416c82e305ca0b7c6668ca919ce32ec0fb81a5093d1c8631486350542273a21bc05919fa000423e843719761c840d289aa8e431acc31985a300b233dc23080b300ca01247328ca9058e3b0221bc6b30c5e18cc00086b70d720a5c05183091789002602486b31d5a0a6c65481fb059a002464a405980b210dc285817500ca1ad43598b5f05be0b8c16c82bd009232d46638ca3016207dc2008ced0056015437987b30e7a0a841414059886e0b94770843705c60b6415e80a10a16069c03286b50d6601645af80490d6633cc6638ca30166118c0fb849f812a1f6c38185a30f6618a43a3863505420bda21bc50b00021acc21b872108e618bc24f8a728e43000435d86b50d721acc23e8721086e2b725c4ce11198d10de28580010d6610dc239862f0c8e1b8c24f80a3169b331c65a86b90196030463d89c1982a0adc380c2a30e01127e35a86b3093d1b8e35c86b3052e0a6c05181fb0dc510de00086bb0d6a1ae43598059059210dc23c8721886a10e405183b91382117221bc50b034e019402486b319e602cc23180950e0e1e8c39b847d0c66168c73282e11945016628581a700ca016436a8c9680b333cc231805882eb05d421b8b4d05ca1c846734b4d80021c844d5c3a719cd152e31a82fa886f05cc0ba80650092152c4d58481169a0af416c82e505be10dc659899b1986029c01282a31d8e01c25a6c9ab08e6000435a86b30c5e2d3424fc49f08692d362a58add8a160004539c3a719c126ae2a589ab05ca3b824d5c6b90d6626ac35a8479086a1aec21c83b908ba000405189c1817e2f324d5c54b0a1600047038ce08e43019400086b90d660dbc65d8ead05be0a5c36a829b195233dc0f881fb059a26ac3908cfc9357012435980b308c21f6c42ac5a308fa18ca24fc49f0145152e285817500ca000435c86b306de3b6c75682df052e0a6c0f881fb0daa152c390c46f0c5e028c32386e381820aea36ac6b305be0a6c00f86b508f210e22a5c0490d6633cc651847d0166118c16684158c660d862d187da80b301243598cb519e63ab416f80b300b106ce16f829a80b30a6c65181fb059a002e6488009812a00a45d440018d66027404f800b001202c405380b30002)) (q (ReplayFast.packedGroup 6 0x387404381dd1d5a2acc14386b50d66330c5af8a7304ce3a7c70c408783ba021c35a805900022acc2a682871c7633940668cea99cb1aec35b857283bb07746728e3f1d0d395639281e09c7f11ac672c1dd0c0e0a1c35a86b31caa0a265af8e9e83bb0a1c0468e0700b20a1c55986b5000215442a680871c7e154c2718065009e1acc6508ce3198633941d48b5f13a61f641178e8118fe06746708c431966386420e80d503ee39c438987170f661e5c392874303ba05cc1444e3f8d761adc35982d91c7618bc3238572810f2acc1438e3f14e602342328e57010e330c1628e189caf2acc02c86b50002153471f84810d761adc16a8e571c2215ca72bc287156638fc539808d08ca0ac470c4e3f80020a1c71f808d08ca39546f080889cab08ec70c4e4793a6310c67280d50346051404a8e5b023538fe2408ab300b21adc35c86b3082e38fc15e8ced8c5e33b43194e3f850e1ad43598e071c322d7c2308ce09c0f00047034e1980b2000414380650092274c6218ce50346051470c44178d6a000420b43a98d6a338c1178c76869705bc0ce8e1318ee0d2c1d44e3b8d6a08bc7088ce29bdb1ad4359843895db18d43598af70c222ac2559c47b00b12ac671f8aec955f18ec4e7406b8d761ae4035843f08b21acc5588ab30c2a2aba143c05900021ad433786630d660e1414380a5015e02c405380b30dc616c41b7847b19d6169c6f6822f18f631bc4e9879b06ae30dc6428e31867638962f18a469bdb0e14293866f0cc61acc6798e75194e32941ab833b0f36291c2f18d0099d70b5405146e38d6a31cc1178cc88b631ad424e822f18e21914603449d982e191465b4437997e191460d42538e3e1cfc12942878d6a1acc5af8286886b1adc35c86b309021194716841385c616c431743138d6a1acc21c83b9086a1ae416a8437014602fc0f742878dc6069402c800100921ad4675845f0aa215342718553050e274c6228cf501aa051408d87130f661c941898a7319f61194679822f18f607841d78cc705aa2e22189cc4505920c4c651428780b21b8c67586b50002117c2a6855306de0b240d28065009e1acc2348461082610745588ded14e631e468089d30e261c5c117849b093a1ecc3cb8c8518922bcc05187250e860b540f0828705da33426f6c385000219bc33186b31a07274c1ab8ed499df0ebc5524ced8b5e195a675c6e30592069402c80650002012435a80950e0a1c1c3da87a30e3e1cfc38a8ceb04a6274c23d8c450aa203542718e31023533ae37182c900ca069402480950e0e1e8c38a805900021ad423d855109c631e45398bcd19d6022c4e98c4498f31ad4000847b0aa2138c0248c7901aa046c0a28d0499d71ad402c800108f615342a9855109c61b8c1648065034a012404a87070f461cdc38a87050f6a1cfc38187b30ec20dbc29386b3179a07dc1448419011631e464a86290c6a122c653849b15662a5c1c6808e994f39d46234c9580920d8263cc9d3189d022e0d280650115105602486b3082930261c1828297530124784425386de0b240d2806504a516c631985b10cad2e2e2a9848c95f711c423f8d008dc71ad43598b5f034a016400086b513562bec371846508d237fc4e98cf31d5a1bdc11782ef067631ec7348b8b198d1b8e57d82d1034a0164032800100921ad404a87070f461c543718ead13a611ec61e855101aa138c08d814519711b8e57d805904d22ea402c81a505a2019402480950e0e1e8c38a86e3179b000402486b513a611ec61d855101aa138c08d8145194d1b8e1688049012a1c1c3d187150e061ecc3a3838500021ad435986e30142154427189d3023e2f3414c829d07560bca5e6c7070f461cdc38187b30de601240f881fb046e0cec73e8c38823f012476b8ccb187e051408f46e380021aec35a86b70d721acc14b829b03f60aec23d854d01461b8c05e8572978b07c43ed4ba980b200045c5c2d317131aec35a86b708f6153405180cd019215ca134c2d100ca069400086b51936274c23d826918792bee02c89ab070a000435a866f0cc61acc65f8cfb1d5a32b457d8461083a274c6808357189e08bc3f380d50676321452381731c492bee65f8ead195a0e1411d81a500ca000435a89d308f6313c134c55101aa0cec271826895bb1c1c3d187370e061ecc3798cbf1d5a32b41c2823b000201243598e4705a607cc37f829b046e04e400d8337067604bc62749ab88fe26ac539c2e31cc926ae000847f034a1e6c41489d30fb2326c65c8c3d12db0514189c33b062520a616182cd1939209e35a847f0aa2138c0d2806513a61f6464d808b18791f6635b86b90d660b7c31786330b5e1b8c32b479b8d6a11fc20bc54d0d761adc35982d90c5e191c2b981758192028a045c0d5067609a202cc6b50d662d7c02c81751a1201940008cf7082e029405780b1014e02cc6408ccd183233f47088ce70c8a32ec2f1836f01160b5439ec46f0145022e3598af7016233340538c190c8a32ec0598cfd0116342465481f705121d043d187370e7a18442d28af30c96341a39ec08b00920b82322c2d31d91105e0ba8cf7082e339c02c808908d700046f0441780b205d4684846900ca01240d282d1012a1c143da871f0e7e105c7568cbb0bc60dbc2358289001a05e220bc05902ea34242348065034a012416880950e0a1ed439f8ca9082e) (ReplayFast.packedGroup 6 0x1a2c3da85bd0b521c7c3c4817f0f6e036406b87a097530dbc20a4aeb8c760772209c6b70d721acc20947f580ca012404a87070f461cdc38287b50e3e1c0c3d987470de601643598c9b1966395c02a85a300060014314817f046e18d41c382fa8f2b33842f18bae882b0164032804908290e8635a86b31d7e33445698ad70627182c56a41dd8d6a1acc5d98baf0c2a2eaa0baccc30e5a3342004c00100123ab416a817508be077473289830f2a023423483a106251e564c1879486271ad467e8cf3062615320eec45f08ca11845398e2c82eb002416a8001074e05d400482d51d5a016400089b51cca2bac3fa81dd15012bae1d08ce283bb1cb40ee4a81874232da4dac47b08fa0d2c2d9817d05621cb635a836f0d8e2b5a2d9c47d08de34021a5c46f196d077605180cd1a0105d600482d5000216cc0ee81a502ea0d2a0eec72d0b66002416a800103ba29cc3fa8b8919cd1fd616a8ead0f2b01640008b890561191e271804909de30f465c80d5028a046a158c6b50d6632ec6848b5f06de1e5467b41dd80ca01242d9800905aa0ac404a8ead00b21ad435987f503ba191a3fac5b314e600220eec5b300120b5400081750e121e5c3ba852700123ab402c86b503ba1b1c56b853d06de156463845b38b661cb6004800105aa0e9a37bc6b515ae2b3c2968ac48b6716cc23d81a68b670024756847d00b21ad435985b30c8f32cc0468b5f037306e467045b380123ab423e842300ca012404a848100b21ad435b86b90d6633c4310864706de2b4c56b860b0c2a2b5456885b30c99191e23d8cba8c431ad44da441582fe000c02a41a7834a069c673400980023784004400b8c420252004c0090016338c066805900021ad435984150bba02345af8ce101460b4c0dc8cb28bbb1acc16c8df6882b0024005817d88de338a005c00900b2000435a866f0cc61acc0d2800b08be05f42a6879b0aa62d7c4e983570dee1d3420a82ef06762a0c30d8a80882b013c35a8d0118f23414117871318fe32143d98e5482fb1ad4359817d13061fd4684417d88be1ad435982d90c5e2d7c3238cfd08ce33ca005c1a500ca0004024800b0f3608ec04a87070f461c545e6800b001211ec0d280650092000402c879b0476025438187b30e4a1ad42a685530aa2138c293804f0cde198c0458ca7045e274c1ab8c3718921d340f0400b834a002402c806500021ad43968415001632a46528cad0d8e033456b80a306de3b2a005c1a500ca0124004872d082a08ec04a87090f2e1dd438287b50eba1c0c3d986f300b21ad43598b5f02fa002c1b78ad318622b5a005c6b30d6a2d7c0d2806500022b742ee8c9705a6002a56eccfd1976033471d45dd834a016400086c7156614f456e80a305a632dc2a9805900ca1ad433186b71752108421d84a71972177427d8bb495bb0334064849d18fa06be0c68aea82fb06940328049012a1c143da875d0e7e1c7c02c8d0115ba38b4066836f03ee06bc210817d050610ec037829d0106306a20ac0010d660b6431786471c7e329465b82cd03ee1052396c1a50012016403280490d6a1acc050847d0476025438187b30df61bcc396846f19fa34043638ad706de32dc24e82ab05360a5c0128c93002e006c0f8829d0dfe08340388139064a03c40858c2e981307dc20bcc0902f900260048e1d08be119423084171c59387670e800900ca000402486b508f6154420b84e30476391a70ec0090002387423284610f3638b270ec1a50012120402c80650002012435d86b50d6e1acc70e85510a9a138c3cd823b012a1c1438387b50f461c7c39f875d0e2a31e45e68b5f13a6022c720857304d2032471dc2d30145387623d80088fe72ea4210400980b2019402486b50d66002470c87f319ce32840d38b5f19c2387411d808d012a1c0c38287b30f6a1bcc3ae8ba91c75387600086b305b218bc3198e3f0b4632cc1638e569c331ad435984631dbd1fce0048e5f047601940d28049012a1acc35a8b5f0e0a1ed43ae871f0e061ecc37981a500b2019402487f31c320dbc56b817f0006014c09c8e63084e3872731c0011cc6077270cc6b30d6a2d7c38487970eea1c143da875d034a0164032800115ba3864363853d0aaa32e4169800b1c7e10842418bb29cc703240f34e5f834a0164032800100921ad435982d90c5e18cc31a85a31c7e397c6548c9b05920dbc04a8ad70e060fec3d98ac50ec214b42464e5f834a01941668e578092025438187b30de6015400287da9c7f1acc14b800f8612028a004c05900ca012435a86b308be002467381a716be11f4670823b011a025438287b50e3e1d7471d800f02fe0ddc0bd4e3b884e1084659843f0c8a304a004c45f00ca01240d2847d0476002404a4e1d8d8e33da70cccf719761084322843f183133c638287b50e7e1c7c0d280651c5a2b740d78cf0936b1b1c4da40098d661ad45af87050f6a1d7424080590d6e1ae43f98cf100121b1c5d883f9175a18245d985df0c9900260d2845f01420164032800899e31c143da875d08be026c02c80651c5a108421d843d087e33c460d8ce5807e01fa004c00919ee109c65d4ab38d8e14fa3f9c7030f661bcc5d442879936191460541dd89021adc35d856f00b21ad46848c8515ba15643f94087982619146594059800201641438087015e02c405983a91bc21b8a043c00103ba))) (q (q (ReplayFast.packedGroup 6 0xc4c680418f800a001c21080650092047c00480031d5a099c04a87090f2e1dd438387a30e2a016400086b50d6e1ae465f8cb3196e26d40c7855105621b1c202864f197a0b8631c8bb2831f32fc02c84e30c8e2acc158413f8e9a0e3a002c00708420194024811f0012000c7568267012a1c143da873f0e3e04fc0c7800519c5063e003800900b201941b7817f001a034c141829d05460a7c0028c2f182e324c2098041013601f209fcead196e00162398a728007001c210811f00b2019402486b50d6604fc11d80950e061c1438387b30f6a1e8c37987470e3e1d7439b80050006338c0468b5f19c2109c1da80858802337a001c05904761ad4359836f15a6169c00186df1959000e003842100ca01641b7817f0006033c35a8ad70002012404782e100a20cdc0428139025e063a002c00708420194024813f0476025438187b30de600142a58ce284d319ac33184050b750016003842100ca012409f823b012a1c1c3d187150012016435b86b9000a32b45e68ca5082a32a2002c00708420194024813f0476025438187b30e8e047c00480590d6a1adc35c86b30bca09a42408005010a2ec43048e771765021635a86b30c2a18440428ad2800b047c0328049012a1c0c3d986f3000a38b2134c13f023e001c004805900021ad41738cbf136a09a415886c70146032c6e68c708bcb1ad435b86b90d6632dc3298d010902168c73781dc8903025438187b30e8e1acc00587db066e07c43a68299053a0bca21ac299053a273a09fc007084200240328049086a3c0c04a87030f661bcc240813f0a97100474c8cde827f019402480950e0a1ed439f871f08fa047c02c86b506de2b5c0bf800d05060a74151829f027e012404a87070f461cdc38187b30e8e1acc0478c95071a3aa2240c007084201940248009086a3c0c04a87070f461cdc38187b30e8e11f408f80590d66329467181f7011e325419b86290e9a152a21ac47d0012000421a87d9196510d6003842108fa047c00482c30fe910860d2819d0752069a09fcc0b1c8a321a08fc009023e0224703811f800e0024664805900ca012466181a5027e334416880950e0a1c1c3da87a30e3e1cfc3ae871501ae047c7568e1f195d047e2378cc319a2069402c86b70d72327408f8ccd082b1b1c20a84050c9d105635a86b3176219ac3318bb30c12101417dc5bb175904fe0048007199211cc5398007001233242398cc3034a01640328001009220a464e80950e0a1ed438f873f0fb232bc75f8c08800f002435b86b90902001c22f846508c238b421a8e07027e195c2ef813f88ca11847168e1908be016400086b50cde198c359862f05be325c5af89d319c2328c1ab8c4501b30dbc19d8a3e81af1ad43598cda800f002406b80890902002435b86b901ae194c02c80650002012435a813f0bca001c75684230f2a069404a87070f461c5406c863b07422b54158836f0c8e154206cc0d7000e3ab421180650092016424080090d6e1ae4329813f0f2a069404a87050f6a1c7c38187b30de605bc20a40078bca000435a80d901ae08ec09f848100121adc35c865300b2019402486b3000e023465087950c762bac2d189cf0fb60a7474d400781ae08ec0328049012a1c0c3d98747027e120400486b70d72194c02c86b5000e18ec5d98ad5010b0e2c17d400781ae08ec0328049012a1c0c3d986f3027e38b4656800580aa019402480950e0a1ed43ae80590046001c00280250842187c60d843b053a02122f2c13f0902002435b86b901ae194c02c85e51d5a108c3ca81a50c411e5635a86b3011a32cc31d8b5f0f2918860328049012a1c143da871f0e061ecc3798ead01ae01640b7847b0562188420a45e588f6069c35986b500b2035c24080090d6e1ae4329813f16be08ec0508065009217940468ce10c762ebc4e785e3053a0a5c65945e580b2035c24080090d6e1ae4329847b01421acc2f2829b052e07c414e861f195a0e84654461f80ca012404a87070f461cdc02c89d5046e0cdc3a645e580ca012404a87050f6a1c7c38187b30de6120400486b70d72035c329805902de0ac41d084159d9a10521d0c6b50c761b1c5d9413f8902002435b86b901ae194c02c806500921ad43598cc319a20e840d28b5f05a23ab46638095193a1c1c3d187150bca047c66686c7027e187a08fc0010d6a154427784e3023d187e0d2806500920b4404a870b0eee1e6438487970eea1c143da875d0e061ecc37980590d8e14f430f84830fe517960048ead193a0b440d2805900ca012435a86b3014211ec14d8ccd03e21b1c3ed813f976218245d940d79c0e120400480d708fa104a06bc0010d6a11f406b80d9834a068c0d3813f1885035e24085e508fa0024032800100921acc06b8ca10fb20b0465981f7192a18cc31480990c6a273c14e82a3053e304c45d8c8e81af12042f286070012016403280490d6a1adc35c86b30586025438287b50e3e1e8432b85bd17520dbc5698ad702fe036406b85af15a215ec34585a91dca1e225d4c00909021794161847d0feb1fd400087d88f43019402484810bca0b0c04a87050f6a1c7c38187b30de62ea424085e508fa1acc31782df0fe91796303800900b2019400080490d6a1adc35c86b3198606945af847d0fb2331c5398caf1d7e327441481f715a62b5c64a80950bca18a456887050cae) (ReplayFast.packedGroup 6 0x44000823b030a000c0008c6b01ae31646308c5500d211a402881ab835200240a4c9d318690146058800304c2012435980950e061c1c3d987a30de61cdc0288c350676002c11b860903e210d2028c0b10006014406d8c1f139605246324051800601240d586ff00a2314c011802b03f600841db8c5e835700040248139025e0cdc73f8236831f3ab404480d682eb05d46274189998e32bc2f18cd0814b11f4539847d002200040c288290006000435a8c5918c2315405880a50aa213bc61a8c65035225b2052c00300021f6462b81f700d2316405880490d6600246338e67192a1c82042cf0304ce32ba02cc55518c9004600182610002012435a86b3010a016462e876b011a0624748801d01ba30ac09e801100ce0b2c2f18ce10872117c2368477014a339c0d58e428023016400882d31965016635a86b316be021402c8001030a000435980d705a60a5c18280a281af000c60e40598006098435a86b301ae016475685b30696178c5af846f19e5016600180d7031e0024050808500021ad4359823b0372385c0c4801b019e037414d8b5f00b211bc05241b988de318a0c7c0a10006098400086b50d6611c457d847718c633cc0c485e300360a6c65b40d78142021400180010d6a11ec00480d71d5a1ffc0c78e170312006c1fc811e81af000c23d8009010a08ec05980a100021ad4359818f1c2e062400d80cf01ba0a6c5af805988be000c130804900b2019c04a87070f461c540dc85e31946311406b8c2c837301246278c3301ae32b202cc45f014201240278059193630f4034833b012a396c5e4418f8166117c050800304c2012435a86b318d62d7c7458c610556191414b806918a6301414e8095005210fc71a807482eb178c61e40d786762d3a044c00103090216001800101ae021c0018001011211f416c800102ea02145c48e1882eb1acc16c81750c5d021635982d908fa18bc31985a3010a021c0528003000201243378663171238fc004813f06ae385c62a82cd1d9d05d6000830b19d5047e3378663049609541a8411d859a326a042c0030002021406bc18518b9021604380030002022423e8a730d661ad404380a508fa2d7c16c862f0c66168c04282c900ce000c00080490f36002470c80950e061ecc3b080d71cae328a06bc635010e0294001826108321222052c003000202cc044c18518c50216043800300020214756818518ad021e23985dc8023000c00086b50d6631740088cb2810b021416c800300021acc23e86330c5e168c71f8c97196e326c0348461059a2e240048e56810b029c059849c80b3000c00086b50d66318465a80119cd60622004c1a9035a312c70b8c668007000c05780b100120044639808905ca1baa008c46b0013000c05980b1015e0164004808500221b8c0ba8ccc8023021402c80030162029c059800900221ad435980871826023408e81b8810f1ad40008003014a0164042836f0166002405880a7002211bc05182ff13160dec54e408580b2000c05880a70166002400880af0d6a02143718cc319a232bc6668ead0d8e32740438bad0b4a10146674087800602c40428009016601640538011195e3ab413440858002016400180b1014e02cc0048011010e021475682d508de2a02042c003014e02bc05985b1001210dc0008059014a1ad4337866b0cc61acc0428add0d8e2ec40518303176604fc304834f175a09b42dd408580b2000c05880a70166002423780118d6a1acc6648ce31a0212741b78ad30bc6047a004c00908e6177400180b100b2330c09f8001001211cc2ee80030162029405182e3015e31cc337866306ae0d141a74009800602cc05880a50002332416c800788fa028a001c0090006022470380038006002402c86b50d66004400389830106063c042836f15a62b5c30d8d09045e3214048c3af1539021600180070d6a1acc14440078006117c539838f0006024422f80070002012402786b501ae266c6738551075208bc27784e31886312406a8e710e261ecc37980510056021206bc059000219bc33182b101ad10564e9835681af105402c8011071e035c09f836f00b21ad4000866f0cc60d3c1ae8a9d075e320406581e6882b0e3c2d3801106de016435a8ad7000614c4567853b158a119c293827f00122d3409f80010d7619bc33186b706ae049c0f3856c876b0a8c4c5438f8022000c22f80070012016400086b50cde198c3598ce308260dbc6528b5f19e6119c6538e7506760d5c51f40d78006117c53980091986000c02c80010cde198c06b8467199a0ac64e98357027d0046001800900b2000435a866f0cc61acc00889830106063c15884691bfe3ab4309822f184a2d7c4e9835719c20c4e1d7838e85631ad43378663011a32fc6848ead045e321468283af02960e3c42f828586ba0d3a0c7c003000e1ad43598d0108d2047e5af8cf2810738a466840118006002400080051966325c23389ab1975001622f87d88007002400180891c0e000e08f800700120164032800100921ad4359842100063ab413380950e0a1ed438f873f0eba00140c782b119c602345af8ce10bc6109c212801108760a1414e82a31826030404142b184ce1084032836f02fe0c4c00680d301aa0a0c14e82a3053e169c1da8e410e5a274c15843b59866306c64c80411c9d0c4e35a8ad70d662b4c35b86b90ca6)) (q (ReplayFast.packedGroup 6 0x6be00086b517d22f845ff8ac917f60cec185417780ca19ac33181ab04de16ec0bb4093835e0dbc2778092835f32fc64d8c3d06760d0a044c05100da06c40df8089080e05e2049c6b50d66291c51f85e3012505e60008bff15922fec5f2872d17d619140d78bdc811301b40df81b100a208ec0cd86bb0d7205e40dc838f0c8a11640448436871f0194359842706de0d146848c8119fa11a42f18253016e1ed438287e501290d16285872d071d06e63378663068905e635b86bb0ade000435a8bff15922fec5fb8be50d8e15645d3405180ca01b40cd809f013a19bc33186b3010e18cc31785a30c6a0144651804d059a06e41ab8c4501aa0cec1cd836f03ee0db411f8cf70e761cdc0da87770f4631ec38c87230eae04640bc81cf07650e6e359839b19690db619d80d5059a013435a836f03ee28fc526823f0a6a11ac39d41b999e6066c0d881bf18f606e467b8e1906d90146036809f0d660274317839b00a110de09f815b04cf05cc29f40518cde198c028835700da027404f86b30c5e021c21b81b504ce12761838ebc801706d4032819b196e31c464d8c3d08c202dc026833b0015099e35d86b908b212741b7815b0b4e0cec6528c6f04ce302a2d3cc37188e099c601449d996e31c464d8c0d187a10fc0c6833b11cd10de337866300a20d5c04380010d761ae409f8ac91db612741b7828982b604b6201845280a301b404f86b3013a18bc1cd806d037e021c0d8806501ae04b42138051195207dc02681bf0362027404f86b30c66168c043819b1dc632041448cfc884f1adc35d856f0d6a32dc6388edb1976156453e8ba707262b3a210cc19190233f4133c18d087e23f20bec6b70d7615bc00086b515922fec5fb8be50ab22b3a0adc6b50d66291c51f8419147104b603681bf010e1adc35d81b10ade19bc331812d069e09ac0008ac917f62fac1b786f682af000416440c586de3892052c00117d60dbc213406d80da0004052406d84ce01b416980010d6e1ae40ab8bf1011a03140518b8902b609bc2108ee102fa1934674863703b9055e032826700da1acc1698297053a1914155827f0cde198c35b86b9034a2e240ad85a702ae0d5c210826f0c9a05dc67c8ca319f633cc30986370b4a1b1c5e841778d6e1ae432686bb08b205dc21b854b093a0cec0ee8ca50c6e32aa2a5c54b151e18543048a92886f32b419d8436884319ac3318420886f1ad46808437012610fc53245a7800206ac5fa415b819a1cf20abc06d0d660b4c14d8b8900361914337866304d60d3c097815702b63004044853e835700045ff846917d201340d5454b8d6a1acc53f8a8b0832299a29fc8f911c60e2c472453b819a109623880a284cf01b423e86b305a638fc31741778d721aec22c86b502ee311c601843f155a2d741c98a64835700045f48bf717ce2f74166802d087e02b403acec700e901b6036826703563172133c1a50346069c08ec9d3188501b67298001023a099c60e8425059219bc331835701ae1ad4359836f00da328c6228cfb009a07dc06a833b149a291c363861519ee08fc23d85510e76138c235c7770e320482036c66f0cc60d5c06b836f084e031403686b308d60cec1358c4089df04fc24ec50b02ee0cec654406d86de1ad435987d7147e291c20e850b02ea178c20f80d5195a342423d81f70aa2138c04581210e2e1e5c370874300260a0c011806d053a01f460d42c985922fc2240c8e3071a23ea235ccad086b178c76a442780021acc5f48be11c622ffa212c267183a19bc331811d06ae035c00086b517d632cc64d8c3d197e013406a833b068611ec2a884e302421c5c3cb873904c632240f98236884309bc2dd43438d6a32ec76d830b8d8e2a0a133c00105b20c2c16c811d0d6a1acc133847d0c660d0c1fd855086870b6413480d8859309ac66940d98cde198c1ab80010d6a2fa45f08bf115920362133c2d900020b245f5411d8d761adc08e8267183a0d2c06289d30686056c0f684070ad10d0e08e8267183a274c1a580d706863384770808d0bc6101c6738c770d761ad435b86b30ade338c2ac8ba48687274c60e8e5306de108421286130d8e101c1a1442586de274c08a86b50d6611a42f187e515a6142c1298c810f6a1c1404a80b7080e329a210c9d30126101c1c7cd090d761adc2b7838f1a01105e2f18aed15e50e3e35a836f0e5a2b3c2ac8c848697000435a86b317e22fd45ff836f0bc62b4c4e98ac884cf0b6413380c9000d0d16135834e801b1cfc38f850b000200345f8426785b20004133830b97c60b26062800684cf021c16c811d01ae394c359847d0c66274c2d18267195233dc6408cfd009a07dc2308289816e1f6a133c9d305b2000413382691591099e04386b70d76274c2b782d90002099c1b78bf104d303140514267810e0b6400086b5159e028c0628bf90aaa2fda0dcccf3016e31ea006c36f001a105a0c7c00117ca02dc5fb417f8e121e5c3ba817f13a632ea0bfc00117d6056c65a8cbf08d2315c65986b50d8e142c29e853f112213f465c411d80022fac1358cb081af035c16482c71941035e08e8cb2814b2f8c1358c5a81130cdc000813f159209ac66a850b19b10146285813e80230a0c006c00d03ee05fc651850b1951000e23f84128003000c7468001074e000e001801101123172008c6b50d662d7c052818f014a) (q (ReplayFast.packedGroup 6 0x14dc67b822f19e611644c384430db50c2e65a836f00022fd466386bb0d6a1adc63d83af051211fc158c54d080e15ca144c6b5153a2aac35d86b719ee14ac2b68a9e80d732d466386b91381003603582890562101c006401180ca1c7c39f81570021003635a822f001620a40d2806500022fa45648bfb009a00343da8735177604fa143c36f001620a40d280650d6a1ae435982b706160a1c15180ab13161f444c7850b083a32a404a81f71da50c2e00086b515920ed45ee42eb86de032c35a822f00021ae43368bed199a142c11d8265056a322c4c582a5181e00d404087bd08161d546148cc51996133455b42b1800226fa144c06b08e6002c35a86b30512326c64e8c6f06de0ebc5528a9d0832142c54b8ca9092a1532144c00b00d611cc41481a500ca1ad435c804d012215342a884e305120dbc0fb839b06160ac41b08421082e0e3c1758c7505061d043d18737046e0e344ca82650569108633786630d66107468144178116274c61b4361809a11cc35983af016a2a9420c841d152e126c1b086288617000435a86b317ca0ebc552830b15390e6e005806b012220a423986b50a9a154c05680c100021ae45f680351982099424a82b501010e3e359838e85131ad4239854d0aa620a43598caf18e20ebc05a82b105120e3e552830b8832125454b42b18cde198c1584289834a0194337866302e6077c39587970e12025420e8415152102b602681a500ca1ae435982b706160dbc0fb8289015a0e3c60382a30156263c141841d19fd0e3e1c7836f015a1aec35c86b3075e2a9420c8a970816116a1c7c00117ca1c045ee428986de00045f68c73181e063445a82a50512322a185c1a500ca1ad43598caf181a31c40c680ab075e06e60ef892112321cac20e8eb28123002c203806c80df1ae415b806f06de0244056850b19021c0460c40ad8d6a2a744c583af0546301a048c6b518e6303c666818d0a16240a037c6b5195e30346388cbb031a0ebc285891880db000435a8beb17da2f94564836f012101ae00586b900da01bc64d836f00d602b41a182b504ca327a056cc9d1936329435d86b9056e1164605843f0546261a035c06f19360dbc0058c9d0d761ad435b8c6f075e2a74285806b195101be005806d1052069403286b9009a01bc0bb80ad03720dbc0fb8343053a0ad4185828304ca1d143bb870b19ae07fe23081fe868700d4061812d8d761ae4096430b8d720ad4144c265198106e64148caf196e02e40dc40ad88fe1ad42a884e30a9a154c29388290d761ae435982b708b20a241b780ad1992305c151898f131610644c340ad88c202b460780b9059f022c7398c02815b118402681a500ca02b421f8de8851320a46578c0d196e02ac0dcc461104d05de0268829034a06ac0dc836f03ee0a2467e846102ed0a260d5803501861aec35c850b0476099415a812d825a02020bbc0c300ca333405c8177012906e601a80c31052069403286b9195e32ec65b80b908ce142c04a823b0e0609943d982b50ec209c40408cbd087618f424441ab8d761ad435c82b708b206ac1b782870372332467e82a30a16262a143c6b9056e1ad46078c190a16262c1538265047719bc331834f027d06e635a843f130e2ab4151850b199906ae35c82b70d6a19bc3318caf181a32ec65b850b087e26a45568b5d054e0e4c132834f14c901be005806d10521aec35a86b700de01ac049c0bb009a0694032807306de07dc04981778e0a1ed439f828302af0a7473640938112332463e8cfd016a3b62044c461012a02e405b8c7280e71adc35d856f0d6a32bc6388cbb196e0ebc2858559164d01be35b800b0d761ad435c845900d61ae415b86bb0d6a1adc2b7807306de10842858903155a2b3c54e898b00de074c60340738d6e1aec2b78caf181a31c465d8cb7087e0ebc2ac8b0080db20a40d2806500022fa45fb8beb17da013405c846106de07dc04a87050f6a1cfc141829d05460a7c5ee8be7007a01b405e807c80db0dbc35d86b50d6e05f4035c47f00a315cc2a6400b8cde198c359866d00da02740cd800b18ba318462a8069009a0b340288c1d18d60aac322829708d2314c602829d005a01ac03a80a913b2314429386c703620d5c61a8c6509e60cec2728a7a80d700045f18441087e317c2058c6280a33154166804d18c201a40cd809f013a1acc043863318c6168c230806b0c8a0a6c60281f100a101ae630808718c6118404e809f0d6618cc2d18c55033601cc056806b180901ce166804d1d9d002e005815680d7027c359809d0c5e021c24e4051815a1f6a005c00b00022fd41358cd48017014411d806d0cde198c0448357012606d400582ab0c8a01ac203806500021ad43598be917c22ffc5f28be717ba013419d8469005a063405488f500e61064476406b80da0274359800b052e0a7435d8093036a1914155827f0cde198c044835700a201940cd865f0cd61adc35c81ab08b209bc32685bb0b361aac052854b02ee169c19d8ca500d60a1a0bbc393059e05cc09f40a58d6e1ae43268d011836342c21f86ce801701b4049866f0cc602241ab80510476029420380a50cd6198c35b86b90d6609bc32685bb00160dbc20b86b90d7632b4627833b0511002e65f8c9b0016169465e40938cde198c044835700a201b40cd809d0d66024c13f82ab0c8a0a5c14e8177080e) (ReplayFast.packedGroup 6 0x69403281ab050e3034055817f0129024600086b50d722ffc65f8ecd1a12099428582b51932022e14f898a801b00045f68c9d195e0bac0bb4007800a002c41481a500ca19bc33186b3000e02740068ca3198e33ec63d804d075e02d40488cf7037e0d5c622874f067628dc531836f0c36182c65a8df505f10036003809d0d6e002c00280010cde198c35c86b3001a06fc1ab808b052e03146378be5190a30dc19d815f0fce31d40568271149a193c3058a48818b0a74337866306ae04fc41481a500ca03141d780b50e9e10740b981211876012c17c860b06d22aaa0b9ccad024301344ea40c58cde198c1ab8c9d1dae0eb40af40ad84ce04fa045c66f0cc60d5c41486b30106022c6378c71190a30dc19d80c4811704fc0d28065075e02d43a7841d02ea012c04a87090f2e1d6404585e3055e326a045c1a5195a32fc19d83b281071acc0c48ebf1da900360058005000202b45f68c9d18e6020c6688ccd009a0032003c6b70016001441481a500ca000435d86b5000e2fd46518cc719f631ec02683af016a022c0488cf7024206e422f82828243331c63d80b500ca1ad43598c1500a2063405089271242153430d85531045024663d8cfb034a019435a89830d8e02545988aab0e0605cc3d9872503be155c67a408b998e31ec1d7800117ea33ec35b86b90d660b9c65a806b06de02ec5528aab0512028c30584710ca62a9a003c6b70016001441481a500ca000435d86b5000e02440568121011631bc5f28c850562013461286b3014211c414b8c7d053a02e455742af8676057e1b48a36811720a400086bb0d6a1adc0458be908f606e2045c0b5075e069403286bb0d6a1adc0af8469011606e4141c04d0d66028414b829d13a9022e0d28065016a013423483af00021ad4141855109c6022c4e98be08507000435980a108e20a5c14e8e5882bf0ebc0d2806500021aec35a86b717fe057c0dcc54d0ae602ec01a849500fd057e02686b301422bec14b829d1359048629388290d6a0144050854d0aa2154c271812118de32146128c070156105a090c1a500ca0ebc05a815f181606343e5812082bf0694032804d0242063460d8469059d048635a86b3037102b600580050d6a02b40af83af024232b41778ca90a161fac006415f8d6e1ad435c8c851902142c363823b04e2193c1708c828243048405a804d08d200342038469009a06940328cfd0c76127a090c0b5009a20a40d280651a12260c285809504760c4c38383370f461cdc132823703e63262056c0010d6a2ffc5f28ac917f60ebc3638b30812320a40d280010d6a2fb464e8c7301063344026800d199a024423d855109c602b44e98c3f1dae03543788120815b1acc0f881f305320abc6454093809a08e2048c6b5181e02a402880a10aa2138c04589d3187d014635c86b31c5e0a5a006c829034a019435a866f0cc6142c363823b027e2cc41ab815f112207640ea853d012a383c3ba4007801600141738007001a004402880bb08f6028a039c63d1a1501460058005000e1ae415b80730616003400588290d6a0144238854d0aa602b2028c6b70d76003435a847b00a101ce35c82b718e230341d7818d116e01be1ba88fa802300043598bff17d62f942f1836f19dd0036005800500220244037806d1052024c1a28ca8800f19bc33186b303123afc6688af7154a1b1c3f384151999001600586b90d66003416f8297053607ec15d8005017a01cc00340d984e23352039c6b900161acc00682df053600140f888290cde198c35b809f036218cc31783570b460e3c0da81b100022fa45648bfb17c201343a6823901aa0cec1cf4005801a0b7c359829b03e20a5c14e800b1052069403280731946331c63d804d075e02d44ea8f0f000901ce35b800b0d721acc00682df053607c4039809f0c6618bc06c838f00022fa45f28539009a0ebc78740d980021adc35c838f17d901ce35c86b305be0a5c14d81fb05760a7441481a500ca0004002807308fe028c05d80d917d901ce41481a500ca01cc06c80bb000d03660008be917ca14e402683af13a901ce00086bb0d6a1adc5f68c73199a02ec28580a308e615bc6648559164e2b3c1c58ba6801b0694005866f0cc61acc006809d013e18cc2d18073194632d406c81b1036a0d5c622836d19ed036665a81f7009a331c63d83af016a3c3a039c6b3001a027c04e862f0c66002c33786630d6e1ae403981b1036a0d5c141838f01b10a0e0da81b10b4620a464d8cbb187a013428580d506761d341cf823c8357002c141828701b20bac0d542838d720adc337866306ae000435a8beb195e326c65d8c3d0a160cec11d898104ca0a9a039c6b3001a027c04e862f0c66002c33786630d6e1ae403981bf06ae0a0c1b78343071f173c2038656868700045f48bed17ca2f841d7833b146d0a0e0df8282861731bc3808c0a850720a46578c9b18e230f402683af016a0cec5eb40738d6e002c35c85cf0122195a008c00b012201ca006c00b1052069403280010d6a1ae40068bf5194632d402681f706de0c2c1418011045e0d0c15a826519a900460008bf506de328c0268cc7105206940328cf700221ed438282a3080e33ca1b0c16519a90a8e05c8463012900460008bf501860042141ccb5198e00045fa86bb0d6a1ae415b8c15054602ac4c58283132a1cfc3da8705012a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x104c3178419092e2a5a003c0050002003400280010016016400380051d5a394c12b81a51d5a108c16a80010cbe19ac35c86b317fe2fac23485e306de1f9412987b50e0a1e4c04a818f0a7606fc03286350c9618745fe85a3023e10040fc8bf30b322f9c2c78ae280cb00047568beb06de178c3598af315da09240ae405980120012003c0050002001c006c25717e1001e0028001000e002e12b8bf4800f0014003825702f1001e0028ead010e095c003400988fa29ca003c00117d60dbc0be40058d6a1adc35c800b000a31746308c59105201a40038009045e318c23080b9001a31ac329863b18b631ac62a804d00022f8c335866304ca09c462985bb18d207cc2d28bd10fb60e54558400d98b21ad41178c63036a3154026806918ba20a400681ff03520522006c6b5045e318c05c8461036a00045f187030f661d840328c5b02ca030a004c007000a31540268c6100d2002c62e88290012319c0568c6b0d8e016462d8c6b18b200045f1865f0cd61adc35c8265001a102c629864f18d2166c62f86390b1e2f1a02ccc6b18c201a462c82610d6e1ae43298c63074202e4151863b08321c0c3d9876100b2122a056c0ad0002101c5f140ad98ce399c62e800918aa01344148c5900022f8c35b86b90d66318c05c82a30e061ecc3b08c5b02ca09940068c530cae31a40f9863d0fb6030c2d1809d0c550036000827117c5001e0028c55009a3184034800b18ba20a462c82610d6631440d083af016a001c0068c1d18d611a404a87030f661d1c4ea8ef7053a18245e28298801b02d462e83af18aa0134130866f0cc6003420e8313066e0d5c5eb89d2801b02d40d08069015a18d4032800d18c502b605a81a1009a3132032c47f0d6618d431e86290b5e31a2003c00b000a317462a882918b6316462880b518c201a40d0804d18ce399c04a87030f661d843a383af00022f8c0038ef70c6a003463582710c7231a2006c04d0d6611cc317862905be168c767400798ce314405a800117c6318413086bb0d6a1adc631856f0ab22c9c20c848b0c7a09c46344005801601940028ce11942330c00381c5015a023474f800d036a0ea405c811d19a600045f88265191e07cc160804d0fb616943fb400d801a02b60e28ca1198600045f880ad036a0ea40908c8f04ca334a090c47f00ca036408ec1a3023903660f980b908c20b0402686b303fe1f6c38185a30f6618a431987470c6a0b7c61182f6815b328403281a719ce119c669800117e2101c661800117e2099464781f30582013435b86b90d66338c05c87db0b4602b416f82710cae18aa056ccc30172323c0008bf119660a7c4e7863d0fed001e002800b19c231dc00380ad19a600041388bf0815b0234661866b0cc61adc35c864f0b7633a431c83b11cb900360008bf119ce142c006827119a500360468cc30cd6198c35b86b90c9e16ec674863903b9001e0008bf1000e101c006408985be18ca006c47f198631dc05a819d0d6e3284160804d00ca1ae43598ce308c2022438187b30ec20034056809d19d902b667186b517161532006c47f0d6618d431e86290b5e33a2003c00117e2101c63b8cc319ce142c35b86bb0d6a338c2b7855907622c9a002c0650016000435a81a510520014003800d036a08bc0568bf51946331c67d8cf3009a119405c863b012a1c0c3d9876106c2030e0618b8b03d902b6002800b0d6e1ae435a8007001a08bc32981b50cde198c09080ad01b20d3c1d58177154e2d4c1c98a5e82ef18ec66b40d980160014003800d036a1ad41178121015a11a435b86b90ca620a40d28065000203640bb8be91cf6329406181650c7607b42a9848d0ece1d6c38681ff0fd20e2c400417780ca06940058829000a001c35a800d045e1adc35c8653036a048423480ad01b238e435a822f000219bc3318bf70c76057c1ab8be1067629241c58a9282bf06d44e940d98cd6198c06c82710b761b5c72e40ad815a33020adc15b071629a20aec6b306de10d2090c829034a01946688cad1a02013423080b9012a1c0c3d9876119ba02e40008bff0186059413881ed1a16154c31e848c81b300045f48e5117ee0134062c0950c7626f2056c6b70d721ad41178653000219ac3318bed193a09c42dd8ccf0b4a0da4558409180021acc5f58bf706de178c4eb400d800a002c000800d17ea33ec67b86c701b233ec6638ca30cd6198c35b86b9018900360038005001600040af8091001a02b45fd812104e23362090cca90cd6198c35b86b90c9e16ec68386390b4a3974558838b17a102b62348829034a19bc33586630d6e1ae428586c7047604fc1ab81b102ba02b403284910d6a1fe402889db013202540f687090aa61e5c3ba853c801b002c002800702be05cc006812119510036002800702be19bc331850b0e5a08ec09f8c9b001a06c41ab417380022fac564872d17f50246666850b012208ea0afc0010cde198c5ff8d090a1604fc6f98356818b193c2dd8cf90c7216945e840ad84e2193c2dd86b50d66142c36381dd176218245d6409199a2333428586c700022fb46688c9d0d6a19ac331827118220bea006c00b000a001c006809108d20b9c3378663015a02f40628357035e1cf40bb40c5800e11a405680bd000a002c17380a3018a0d2c090c40702ed03160008beb08de05da056c04d0016001c00680051052) (ReplayFast.packedGroup 6 0x14a0adc04d046d055e026823c82ab26946e841498f561e0209fc7b70ebd004e3d18012825b1e8c39841218f461c4208fc77d0ef504763be876c82371e743c841198f3a1e2a06cc79d0f0503563dd80d4819f1ed406740d78f6a1cba06ac79f0cb9004e36e8012819f1b6400940c78cf21ac2061c67b0b3502d633f8332815b1acc2f840ab8cfa136a054c6b50a25029635985f2812b1ad428a40918d6a1442047c67b0b31022e33d85a0810f19ec2ce40858cf6167a041c67d09c1020633e84dc80eb19f426c40738cfa137a038c6b30bdd01b633f833080d719fc19a40658cfe0cba028c6790d59012e33c86ae80731ad428b400588220012000c00117f100de0008bf4805f1ca40ed402d836205544e140118c0a0ad2006ce610e7d002e0da8550801315342a784bf0a2900160018eb700060e8c00182d70cde198c741826b0009001e24b8452800b0cdc002800305ae0e9c0e080010d6a1acc5648b2d06e22b4a002c00700060b5c1d381c11c22386c7098069000a0aac3228e23053a09ac0008be317ca2b245f38bdd01aa00b40c680a900e205ec37d87b30e3900160018e111c36384c135800117d22fac16385e3000a2ffa003c0031c3600041358be0800700bc66a80071d2e000a003c02f19a6000c003802f001a01a40b7866f0cc6385c1a88261027e10740058ead04a202140048085198231d40d4804b016a0ebc72589d4801301a470b8c37187e01b41d780088017000c0b7866f0cc6385c017835104c2001c09f841d00d21acc0058011105200dc0c2809d033600e4660805118ea38ac05a83af13aa025451b870705021e8c613871500c9014674980028073385c61b8c3f016a3852017c0031d2e000c003802f00022fd412d8ca304ca32440f98ce11052385c622804b067608dc39987b30e8e19bc3318357198e05bc1308c7b016a0ebc51b82f305020a7474e8cb4805f01ac12d827104ca3a5c70b800b00d601a40b786b3006e1dac6508c77198633a4647819f058202d40f9802f0f0e027404f81bb19ce266c3ed85a30b4a18cc046402f83e60b04034816f04c2033c06e8c2b005e00e43ed82390836020201cc0690b4a023423e840701b2338a01bce17001619bc331835700d601a40b78261105204fc20e841f083201b40c2809d012e00e46378c6d0676389c1b5873b0eee1b9477f80d1006d00e60d488291c2e002c01c8e9300e602d41d7815713a900e601c805100ea0ebc15389d480eb303c6458caf054a00b403a40818026393439d4073801632746148c8b1dae07cc378806480db385c61b8c3f1872068405a83af13aa0a7414f8e9d187901ae0008bf117da3a5c161806a80133ab435987f1001205d2035c0691c2e00045f6853917c22f9402581a9075e3a4c5ef80d1027606140dd8bfb08ce025438187070f661e8c392871503c2046408d83370a5204fa032c0d102760462003c001000e095412b8bee80b300741f74037805e004a003c0031d2e001a008c011188100360008bee800f000416480030d6a1acc00382d31db9001e0018e170cde198c1ab800704d6098c0068407000d00360018e170cde198c1ab80d719aa19ac3378209027e385c005816f04c21aec35c8069083a107c20c8cb1188206a4008800d08b2114c7498035193e07dc047873b0eee1c2c3728765006e0f4401080cf00260164610802f18d9016674a8cd6806f1c2c38c80950232034461080b7185d004619d8c9e801b056c527400b8096013461d400782de098470b80010d6a1acc5f48bf517ca2f8402682cd00d2068419d800517fe11a42f18beb1d3a0aac32282d305360a745f38bdd003602a401680750f0e10640dd8a830d8e2fea002c069009a000435982d9010e2fdc0c78461012a1c1c3d18737000a08fc0f881f705362faa002c2d90d662152001c001000a000c5f1825b18b5000e00280010016001c0028ead0cde198c35c800d0022000c12f825b04a20ad466a803700b2057c1a8806c80b30b8c742403786de1ad46608cd90a16262c14f8c8c800700441b7800d000e00147568001006e000c02c824f17dd01660008bed0d6a1ae45f382b50115000e0008ac90a12000a01bc00117da2fd435a86b70d722ffc0b9822f0ca60242008c0051d5a00045f5825b196100360028257000209545f74007800e0014000800b97e2096c66940078d6e001c0028ead00021ae4359800b17ea331c63d8cb500d60ebc1b78aab154a0a240068cfb0c16185455385cd1545003601a8ead0d721acc171847f082618bc01b82510569002e00380050016101c02c8005000e002c75686b900ca0dbc0068251056a01cc00880bb025901ce23084691a0100460028ead000e0164032836f0d761ad435c86b308b200443f187e508321f82008c0051d5a001c35b800b04a2197c12d866304be1ab402c806506de06940428e5301020044124808302ba01cc66b40818cd6197c35c859b0d76116405280110bc62bb2036c15d19b9019635b86b90ca632bc65f8c71196e0ebc31d8369154d0046008803918e602ac6034039816a02a46074037818e125c0404011812a1c0c3d986fb002231cc6458c0f031a00b4152807080230a9c4e7400d8d761ad435c86b3006e00d401c8c0108b6240c485841911f9002e75680010d6a1acc5f58bed17ca01b41b78011075e0b8c23f8aa5153a)) (q (ReplayFast.packedGroup 6 0x83237bc37d0ded1bee1bf88b68def0e0c4b9403d807a01fa378c2e905691bbe23685688dcb18544fe46e396760df44ad46e186f2235a36fc38113f11b76060807e8db7047426946d9870224da36bc27d0d9f00d415d46cb86f2247a35dc3b90041171e2bf85c701851ae6467837d13e11ac62e086a48d5f0f2c5b046ad877a11d421946ab84420ad2349c4f712811a460e981cf112516862d0891c8cf3074c40b466d8d06076a260c4c10041198e1bc8b0a8cbf03d4455465d860e0aea32dc68f071a1b2a243c57b0d0a121a2d9c8db06fa27f22ccc5c30b3216cc3df46598b86102a32ac3dd073519461e2808e8c97196c26846478b8a1902322c6290ad918ae3d386a48b6b187c2da45998d16184436445378a6e1662314c3810c430de4491461f87020de4493461d8a5614b45b5461b8c16185451846139b3236743638d948be703e407a880a8be30e0447245ef86fa235a11dc4ab047517ae70584d28bcb15843bc86a8868b0d14353423b81f208ea2eec5cb0185176630585d884771a1c11d45cd86fa28022e4c11b0f821b2a2dac8e106fa280a116c3eb045a02122d9c7a90f8516c62eb80c28b5f088404545a78442030a2d2c7a70d45145629c85148b430744430459f9a7234cc2ac8d3c8b3b27ec1be88d88b37166c1c083791229166e468837d13e5166646e837d13fd16562eb808a8ae30764402456f80c2059a2b6c9ef06ee237a2b5c0dd0221152e27d886e8a7f0c1415d453b8a7614f61c08373120914ee4f4837711ad14e61bc838106e623ea29bc3790702248228bc2df0c5d1456288851386fa0dc44654511919a0ddc4f2415d81660572209c5c1082511ae345846a834b11f40d241918d0e06421d9c51d07650d860148360840f12ac10341738da205ca0b7c5fd02dd034e0a380d28a1b0e346fd450b84d609c420e450985be028a27ec4830ab913be3768dd689cb1a1c70584e381ea0cfa270c5810bea030a26fc37306e220ba26ec04102210b9e173837106ee245226dc37106ee245a26cc94b06ee2b3224fcda31b4e178c6c5433387960cca0c8c4f7095613aa0c5c18b0322358a24ec51f015502ee34886870d1a2f4a01ac0bb0069124625c80a8891b06ec08940a18c520284315448b81ae1cd2244c4f909fa13fc5c044138d0a15dc20986a4890f11843524473895a133a1b4ce050d91065675a8ed106d1062e0ca818b1a4d11c6338807288d718442d444698c220e341a644678d0e1a9a01bc0d70e910016002803688c303543d2445f8d061b2222dc42d00e1110e2fd808e886f147411e443581ea134a17bc72705ed10c62f0804a828734640a18d0e884f180c11582a500c910964a184fb12a50576243815d0ec5007e00c801f1b9e0202211c09b013218ca210c44d083f0ee4218441d8ca21afc32a441b8cfe37c220bc4110bcd105620a8417102603d449a441781e203e44394415906e23640798a0a88271e9c3bf859088171a1435143c18d3a19da0bbc177081d0efe2bc8590876b1a0c35143b3885a116a1cdc57f073505262bc81490bcd0eb618f810101690eae304857b0bcd0ea61ea83e50041016600a805887430ba4320439f843a01aa1cec3c501010e6e2e4808e872b1064286438f8a3e094a1b7c5790b250db633980b486d71a4c6fc433f895613e426842078d26045c27c80f309d22da42684063867e1bbc3d84053897e0252012c02500a61bf40314191832234a2102c205040e19da1b4c067057e1dc2066c0cd094d0d860f9820c86ab040c035434d8d161b2a064c0c9036a028a1a5cb3f06f6271a1a2c7b90f490d0e2bc8de6866b379435243338af21652198cb0f06f626ca197c1dd0bd10c4e320830b8dd21eb217dc7a706be134217cc69b0ced003615f82f3001a3ad209bc1b701c604da177c37706e62332175c2eb06e20ddc1ba821d116d0bae17588fb06f6087445a42eb86fa0e0c10e898485cf23fc1be8a9885c715dc2c942e1895613d426842d5843a0192169c51f0d890b3e28f8074859312fc054411381ba060a087c113002a043a163c60b0d950ac625c8754855f12e403a42ab8182129a0a4c59102921e3a153c5fb0cad0a963398084854714ac2af42998a3612e4055429786be1dfc2c88659099d0a26255828786be133a141c4b900e5099e11580b484cb175404742638d3a0d42130c3e1096e020212fc3e10105095e36884a10ae5094e25b80aa84a30f9c042423f8d3a049c1a8423d8cfe1b1211dc4f71c1908e628e842d012108de34e812709e508be030840e83ff1e9c35341f98b0a160c01041f789720242007c301001d07c6112806483db100403a41df83be1f3a0f0c5810185077e1be87ee80d301a403381c483bb1ea43c741db8f521a9a0e2c5790bd506e628e8094819706d40658424805700ac0588054835f161c0384035806a01fa0d5c1b701c6060a0d4c5710d8215aa074c0e90305069e25f85190a8202420d2c01d01be03841ff81a38b6a16dc33b41a187820efc33b419d8816066e25b8074831f0c6c0324189837e04ba0c2c581011d05fe086811301be01920bec6310c5e161c052417b896e1d520bcc3b707fd05de23783fe82eb15dc6f341738942195a0b7c4970cad05962fb86c482bf0d34334835482bb274402a40d381a61c3a031c06307390156024805480af012402b40538092) (ReplayFast.packedGroup 6 0x220e28288828f771d943dd889c818b02e406243578d360d5a197c57b0c12170c19746f184fe1bc2458c2e901b122be0dc848d891a0242455c6c300e92246110860301851bf62fd86fc8f0709d413b806106cd0afe05882bf03ea00a414f82f3006e0832366c68d0f061b32447c4ab0d1a3a9429684f50f0508de25b823690ff182c2f4486f8c02022a0c7c359031d055e16681568c872d2c551839314b518be2eb84e08617148c041418d9a4a34c40c68d3485cb0c2c321414b85ca18ba0a1c143029605046ac4293840a0a4a393c72705e50ee623683b890bb06ec0c141bf837e04d2062c2c5018920760fa829f0019019e03382bf053e2752395c955102a076448f41b78aaa1caa071c0e3036d0ffe23a83bd07fd1f0e3e18b3d10d6074449347c38f8625740e7889c8f8707640e9881c8bbb15fc2ee415982b21d8e06d81328ddf06f409a45438a861bbc04846bb824e05aa34bc10700d505d634281748cdb2d84376846680971a5c025459389f619b223bc7e7004203f403643c38ce202a404a83c308ed118e2c385ba8897170c3e1411b8172118c4ea40d98af2036408d87630b2510de35a8436808b011435d42ab88960aaa144c4f7051237f228bc5ed0a2d07862fa85db03c1169e2fc85db0b02169a248c51b0921034606884b309d108d611a85aa8e3b140438e430b86161a9242bc30f01a90bee17d86a285c71dfc3c682e30ec71d8c105827f0569215603f82ba85130a243d345138bf60f841cd43038b9e0c0a003c523000d08b6302822c84a31804128445786f2144a1d9c5f707650b2628c82c88433180c10c42af8a360aba22ac4570d86115241ec307043a09f241bc08f0e2a0ea241ac31f00d920ce47a837d14b920a6030812702d11c9619183210afe0fd41d487250fc914ae2958dfa86a3027404f862e849f0d4412783568e7b048c1a94625824e08dc33a826286070c0c312841c87d717ec1f5873c904f160c1ec808e849b057c12680c3104719cc332835090030e2c41e42198b0a086406147f38c46189414d47b38fe62d5205dc0bb0f650c0615c82bb06020a6a164c54105911ffe1ec84bb00e516c62fd85b08ff31fe46d4471388461072247c48f0e251fe66dd86c71b7d0f0625f83c0836f06dc09847f786e2265209ec13d1a6a34340a08d2e8ab3357c2ac8d4e827b04f468881471a9904f609d813d1a291fd66f680028aa3025c2a847f395fa0e1c54a47f18852114a031c68300c637f23dec7bd1a811f3e1ba837b15551ede3db87ce8fdf0d4c3f4c0e70ced1f9e18e831f00411f96190832300411d6e341875a86d31a0c1b447cf95520e4c530461d8c3a1f3a3f1c3ad016a0c7401046e594ba185452d44f18dca27fa0b3c4f102cd1eae57a861515dd1e8e3d587a289871a7426183230ced1f86561837314211f6e1c5838d14791f662808a3a8f7b1ef46ae47d79b3e36441d78d708fa30e1c42b47cf96da14d45bd47bd827a346a3b2c765111e14d444047bb912214a444647b995320e4c52847b7871a0e2c52540df81be038433b47b586460d3a3d9c68517391e8e3d18b128f571eac27b87ab0a0a21723d8c4ff10f11eae58384ff10b51ea65c388af09f22e8a3d1cb2309f221a239bc38d0b8a1cda3d0c60916951e7e52e8865022e2c7a3cec5df1b491e6e2e085c514611e662bc85e68f2f1ccc3514795822e35623c9c68906691e461098064815f02bc02a478f895a12ac58b43b58c160c4c1da478b878a104a2a8c09b0aa11e1e27d8b6e800f17f41ed80068f0b13fc44e4783871213a21a2c683068919b6752866d0f7d1e0627d8501135d084e1098223004114c629985310ef9065615f81948efb02e431d82c5139d1c36344870c8ef70c9c3bcc6a31bca0dba3bbc50509ee22023b6c77f06be0dbc3b684d08e43177c13b470b8e421c2a3bac4b506323b923b8c1d90a06157a3b6c0eb041602d23b5c37b13911d9e105806488630d9421847658a5614b443f45c98b921d8e2bc85e88ec30c3413b475f81d6134a3aec4f308f615323adcddd0d4d1d6658f837b13751d5e2ed874c8e9f03ac05a474d844a021a3a4c4af0a522d923a3c60b0cb50bb6176864088ef11dc219474583ea004c3a1c7411d69171e2fd85c68e7f17ec04542f98cf615fc17c473d8bae1cee113808a8e730f5c042432f865e1a92230c6850af6118432c47378c16377a399c6830d121a1454647318af618242f4472f92ea0dec4fa472d8e5a288c2948a1a8e5b14b42958a128aaf155c41a84ff1429156e4bd837b1401155e28384fb106515562aa8db30ab635da2aac5570aaa35ca395cd751b6215646da47298d121a1c5294725844e021a132c5fb04c90ee61dc84328b971a6c124857f0b9616ea391c6110b8618fa32ac6010ca91c861bf8379133917462e880508e3f14b4704471d8ffa1a9a38cc3c506691c5e6f286a28e2b161410a80c28e2711e420e47018702247219ac335077d1bde37b86fb86f20e0437d46f78dee1c02388c38111811c3e4fe837b12f11c2e38589f88d17185434586c88e1b0c4477281fe852f0f2c14b470b86f625da384c70906f20dfc4d3470992fa0dec50147038a421c0a36dc6db0f091c1e29686c88e0b175c32b4703893615a2372c6e514051ac634286b08e0322c41bd88cc8dff13dc2808b8c8dfb175c326412d825a))) (q (q (ReplayFast.packedGroup 6 0x3cc26842638646098a31ec781136e13dc4d846378c6e18f46ce472d84020ad22f3c72d0bce2872062c46501891dde1be84808d731a1c3bb46b18a3e020a27acdcf00e5122624484f48cef1c1c04044c78d6a19dc262c4c7098a00820f7c60503dd0a7e35287a70f1a0c4c14f85e882eb1a1430486b1065e05d418987ad103a1ba405c863e865f1a1419745898d720de43fe428f8bf2162414780ac85ef13dc3d8415d80520572015c0b105ee00aa240c48110f624422f3ca290a6a285221ec43d0bcd211e6ea8ddb0cb5077632c81dd0e61210e25f84f2837706ec4878375118d210642088af108e13dc42148af89f2141453c4841908229ac27f8a6e8db7371c31c8d968bcb0f442f24471915e11c222cc6d10a42126c32b8459017e282a1adc3cb0db60d6a509c6690ce616ea505c4591d12114a4ffc28f0411098e093835d04c527564ea870693a7246c28089148e0b0884183873f0e0a030415d4979880a25e226fc7e509bd120643d8480932b084410f802090f721ec4ca892689bf1a7471e84de932b0e4c472498f896e0b3a47ccabf0b862aea43dc38b070e23e21a6cdd90699060e0748b67030519e633c856090bb07640e789048ffb0e04489414d829a2cdc4ab81cf112d165611085948fe3175c110873e8fdf263c4ca477d95420df448346618cd219843378675088d081633986690cde19d41028201036616ea21fc43f0049061e0c380948eef1a243418a7a8e0f03fc08280208773146c1dc47058bf61c12346c68d0e0d10a6214885c8a8714642a1471d8c0a274a236c4a310f510de3028436855711b4155451788f2145a05dc6a1017507de28d81f6830b17d40c244518d6611f435a8b5f0296000a060c0c108a11c0e19187ee860317fc180467988ca1df22f2c51d0fe10f0635a83c081771a0c05d455d8a021dda284c071014a11f428440bd817a33920fec04103f913a6085810f00860aba129c5210c0212541ee8452833f1b44381414d829a07440ec8920829b19e4432413b820e094a090c3b10bc903ee1c389d681a3045c0a640b78ffa119a018c5d3081d00be25586870a021a9c38e87a70f4a1ebc1af876f023e13445b084e901a21574018819f027603ec05b8121005d27be0bc840e93b704141f1808093b30c3c77249d7862a0daa39dc5db0e7527561e9807486270c4c35249d387ba16be2ed85ae85f703cc17d43b9855e0ee40fb479589fe1e52277c0f309de1342169c67d05a522be4578bcf0c2a2f52457c60b0c222f2a238cbd317b618245ec442d88e2345a132c3dd04c90ece21688af098e0434021803b076526765bc8505111918c6052807105be18c24c9c3151dc9110e4d985ba864319cc19183210752110a45ac5db0ac521be1ee886e80df01bc45b8371116901be1bd806e91b70e0c1be899c83770e0c1bb8992830f060c0c381bb012103e600b801b021903c646d80f101e603e441c40f190ea03c450644c188ba147421c845481c30384260448d891a014a4e7c1f9045627024e5c22b0fc51b7601d86dc938b00ec03f42a584561b0c4e282a501691f0e3e189c983d235c23fac67f0fce1fd433b49038fb6294a210c0a5057211e4210445b8bee116a465c5c51bbd2276241863e906f17f43688de285a71b44169465d8bfe087c32e473b906e1c540fc83a90e75226e3f380b486db0db4043435b8796164211fc31b06b608fa0a6c6a9029a1c6c3d74173860e17fc0b9488b843a063a43dc1e50351140e2818a9c90e30df41b889028a070ddc48c44898912140c282850716d9152e44e88ca8a0712242818b9283df12540f745038912140c5bb44f58a96226c43d84f51115152e2a5877710e1152e280854a8f6f347c69186c71a35050e0a187b6938b0f641f684d70fc50c2e1ed830a9383180c042483d86c620f24dfcad906ea27124dec3731449018e1c98315022e13fc03146af89ee1aba4ddc3c5051126d62bc870c845308a408480b4936719cc332834e9003180c11085dc8fa320043e8838d0726212a1a4c4fb0a022c1a101c2030692092a4d6c5f9057526ae21c84330a3a02a23f4c09d0535111e102829a81cb03943f440b3816601521dcc447077126a6282850716f9266e2ff830711d9190e3218af1070e2a324caca89168a0e1c574498f931e29641c98aa0931f0e341c58a4290d7190c1c6838b14891f4640087d110d5262e41788498702202a400c80110911ede6b88d13028a352a3d9c7b70f651f664c5838b13060e343ec498b8f7214044c4ca5707262a7a4c3cb15167a14045aa48bd86e22622416c37d1179137e3f28262814f137c42583791059009605380248223010c08844638c46118a49bc1e30351236e40a893701ea236a400c801107d260e1c5838d148126065388ac3070e2c524becacd14f60e1c59249798802023a4bbc24904f507c61ad831b03e125d6241856089a312ac27b84d0831b12b407984d08317062c0c6497387c2066a4b6c51f04bd257605c881c92b71afc15c44719ade05046ab416981fe04940b443e78a460f9c238825090bb007426281b910ba024238bc717077d252e15c80bf00fd23b610e82b48c9b15a4361864c91bb0f2c1df416f8bbe0c1c0b7445188a23392468c24b04e5233e1fb80a291972dfc283887491770dc455d489d8a02141444a482986ba20a2331c6631415) (ReplayFast.packedGroup 6 0x32441486bb0dd608fc13186250196044411740dd938a0aea04ac4b90a36061c06e809484270df448041fd878a2d820c5c78716f9057e30e845e82af0b441628d9480df01bc1be838306ee2612098c7b70ff200ac30941158212119a071c5230976373c38383e9010502de36885fd0749025e36186c10c9d008e1fd85bd012e008c0b980e30ded02be4ce84f709fe21f2011c15f012e008c09880b701c602bc4fc40e384921a6c2de831b06b20d4c0ab834e815f09242de89f50aae02ba011c15f0b7a025c34d824908c604c408a8023142a22045c7831b06b2222c0f48941069e38844db8ac7039e0a046b44023822a04c405b815f0b7a025c34d824908c61a840118557091213fc18d83591116225c4128353069e3884700885101c60a0424887651b11008e0af80b702620454011869b049217bc18d835903fa0d4c1a78e010316253407184911265045609881150426141c11bc37d1021084e0af811502da0d640c581bd86e224020b6c37d11a5045608a80b782da02dc2da83590f8505b61fa85bd012e1a6c124835d064601844bb8279060e084c384415f86f205a430f853d022b16f412484fb015f37f43d2876f1bb21a0c2c9868d0a5a0e143038a13015d02de05b8b950a0e223205bc4fb0f0902be1ab811509d900be48e8383133d008e098855d015e057c0118359105e27d44fc8a030a5a02dc0e8802e8047057c05781310aba092434d85bd00460e140b681bd06360d4c0c58115122e223c48d41bd93ea0e244fc416d9406062c49340238262008a0afc0af026215740b484e5109102be09880af06b20de42ae85b50bde37f43d7811f06e2029c26e89e6815f04c42de80970d36092401180af06360d4c0abc1bd1bc20e9c4bb8407060502be04b81310aba0de40f480af1ae20ec46c840238aba008a098c16d012d02be2de8249060e1cbc38483890e15008e1248d8307ea1a6c2d183371b3e0d3c3da815f02ae1f940988e370046016c0d886f31a3202bc6b8416d87ea092434d85bd06ba0184191897704f2084c18386f682d30dcc54d409782da13a404b40c9896e16f41ae8061046e05a44ed86bb07ee0fcc0108a0b0192090413d44e98b8a17045a485c50b820de43cd888b09cf0dec4e6446d86f2283a221c5c50ada1714314430d8702248a0b6c3fb012e17042e2816d061a1e6c44589cd0706259a186c0970b8a139c0b6c0970b8a13a428c816d08da28620b6c16d0a32092434d80970b8a0c34221856d06360d641a78353037a04c406d80e70939110e0b6851909d2025c2e2846d088514661c084e9812e171427488df11160552274c5c50c4105b60b6830d812e17042e2830d12ce13a43cd888b07062732274c0970b8a139e2e0837916910c3618680970b8a0e042e6846d91162692221ca0f09de20ea1c4c4ab0a5a13ec34d83890ce626cc1a98385022a223a1c4c6830d3616ec30384e70712117a186c46d012e1714186844312b2252440c89230a5a22ba26ec52d0ee111b604b85c512e1110e2218b9109fe2262221c50709f62222186c0970b8a1a6c124835d06460fd42de806104f2084c46f899506fe231204bc097088507962de812706ba018435d81e503c6233c122815f1bc209ea04bc5c3012e0c3404b85c312bd025e1fd809683430d7419181a10041119e0808020812f025c221cb4306fa258204bc5c3012e257c1c08a2b111626fa186c37d167d0b5e27f84f710e5025e04b894306fa2c6a0b6c16d05ad07f629a84af069e0d4c1c281150d99025e4ae809705ae07f418683c3937a2472186c09712ba0b5c0fe82d986f216720fec2490d360c6c1ac834f03fa0d4a16bc3f504921a6c2de835d00c20c8c4bb8279132a0b5c186855108d90b5e34d82d6812f1a6c4ae816d012e0b6433185190d6a19f4158829909d2037406f858707850b6626484f7082a119a04bc16d04921a6c18d835906a6025c0fec1bd0262036c701416d87ea092434d85bd06ba01844bb827903fa0c8c109899509ba05b46f582d785ae0b64221432386461cf20fec6b50cfa12e414c80ff03f9025e124815f0d360d3c3da85bd07ea0fec3f2813100b6027404b897704f2265418649c786ea267a4dfc383138d26f61be838113f506ae5a082c71689062e1fa82490d3616f418d888b069e0d4c71981ab037a07ac6f0897704ea392410980db031525764ae89bf12ba2b6444589bc92bb1df46e985c312ba28fc4b1891d07f60e2c2c98942947f0ddc3be4a298efa0dcc2ce495d967e0df44af463f92ba18fa17dc50505f50f2e1e58334944b0f144c748438a82210a2b9c6d1093614842b94a23859215040d58842943b182c32044758c4e11d40d74a1b8d860aea505c0991bdd079e04d809f03cd03e607c80b4916301ec15c45a5852e1692320c6e9116219020a4c419029126c6083829881cb039409840d189fe03424bdc22b057501ce03980b4916b22d405a48c789f22d8245ac67509390a0e28d828285db182417643138b860c4a039c67500e522be0ec80b683c308940f046ed89fe073c06843138d0a1824189452989f602da27ec52909f919b627b866c88cf119c37684d090f703ac268481d8bfe08f23fec5fb07c222d23d8c6090c7d116e22d86710471095e28f825685bf23141c0897a852701c405282df05250b7616e8660887b182421e863e8f03)) (q (ReplayFast.packedGroup 6 0x1601185bd000a011404783e1030a063c06480410256049c011804507c20324002808f031e156a064c22506a1023e0228005004616f407085c3011e0f840c2818f025605aa047c325011d02ee1f0806102ee160c25d8b62811f011401180418b7a1a7425b83e104c225cc0438b63059e1b0c339808f008207041274045800a008c2de80450176048c09c80c909c208940728a0f142228242e184ff01b62832072c0230b7a079406440db804616f42708227030a17d42c086b30cf609242e581db0c0e0edc3ad83a70fca0e140728356819302ec02280050046052c2e180c901b604ac50640c98046036c0a585c30176011401180c90341052e05d80050046052c06d8a0e8297008c06d8023000a011405d8a351432052c2ad41238176008c2de812309c208940da85c303e22834418835d03b507c601185bd024607960c283c509c208942c088910176011438482890e5d076e2de81850bea1604359867b0d36092438183b7074d06d601185bd0246138411285811122001405d855a824702ec00280230192048c0da85c3141a07c443a41b5941e07c443c41238192008c05d81230b8606d401180bb0192048c2e1804503e2068650b8a330e1e052e4dd818e8247008c00280bb0246036c41d41238046001405d80c9029601142de835d01b614dc51a8a190c3613dc2ad86031122063c39d83c502462d844118769070a0d320a5c0db1461032602280050256008a05dc14b01c2170c022802301921b6409c83a501761a9c3d3835f06fe10d427183c51372063e30185ae829703842e18045000a008c0a5837f06f22c340c7812a829703842e18045004616f41bf83790296160444889a1031f16f427082270bea1c542c08891030a1acc33d869b04920edc3f281a1103d052e1bc85c3000a008c2de812b0176218c1ae8b1d09ee076c3df816b0c06088439d8321024609345a38385058e2d2a095c5cb0b7a1a6c124847d02961144392828505f103d658880cb86fa24ea064c02310021bea03ec5750ca10116002802307f6011405080c900fa03d406585c3036a0794282812b01b603c429b8a33140a287c3058419031d079601183fb01ea032c2e180db141906d606d88388197008c00280f500fa011406483fb0142036c29b8a0f146a20ec30d8505025603c4065818f8d5a370a07ac07d0046011406483fb01ea170c1bc8863025603c45958b4b0d06197c58640f5819200141bc886701ea141458840f5800a008c064837907f60dfc5a4886706e616f447c86850d4e1e9c1af80f5086a0ca41e2820b0116180c4c8412b8d3a16f430082530e7604ac42140f18d5a069a03ec023000a0fec0788225044201f42ad81278b861c3a03ec02301e20884112800507f601f42e1816a81e30014011804501920fec05081270b8606d40c780450b7a21bc29b8a27140a28cc30584830e1e180c0458401021e03c46a341b580460fec2de81270b8603242a5837902d6180c04583c510c62c3421a811d0f5e37f45a5416b86fe1c42093c18f000a1912070c0050c51032e50385370832288203ec37f05bd011634e867b0b7a1acc2c085f509c2061403e88910e2a0ec402283bb05250326093835d0d3a008c33d85bd0192089c10a81e500c220a40b580e109e60fdc1f981b50fca137c2a683c10196165c20740c986ba16f40f2806104f2091406443b1844e085401043a78b7a177438a82270041094e1ee8253030a2d7a194c6a70f4e0d7c3a8864b06510be62bf869b0cf616ec1fc82f88737180c4bd4087810e022c33888aa86a316f41a3c08706da04a62c18585022903961a3812901c90be634d8351029603941ab40058b7a00140b982f8871304544e54349899e11cc438878e800b00142de80230bf60f842b185af0ded07060cd851b038213ca190c06106ba09f203ec67b0d6616042614005800a008c03e85fb0b7a0be42ca83070b4e02fe11082bb018202fa17cc0230dee036e112818e802b27a41c589f8800b008c2fd873b002a16f438a86a100fa0c8433d839b0d36171c2bf83f90492172c40083fb078a131c2018225083e181c4bc800505f20684254848901b61c2216dc0bb0d4e1e946ec85370bce0da41a2868b09e20e2c4f641ff8eb607fc153c35f09a61f820e0c1c10eb902fe67280bf0e25001635b8005054d0a1e280837d03a509961a48b1909ee2c220e9c6931265036e6fe83690f4e0a1c30e407d8b7a17ec1ee865504ca21bc24b81850b0616bc1f5807d0bf61154260845d08f21b0437e407d80fa0b6c38940c38e56073c0e988948083036c0858041018507ae505842303d618ca0fcc03d056d023e2de8827011e19c42c28676818716f404580c307da07e20a3cd191a76051c6b841eb813e07aa05bc0b70bfa0e2422c402f86b200ba16bc2d711062dba1d2c3a516e213fc43a43a58a0a13dc442417989421b44117817908f611f432643898c0e105a1acc37d06f622fa1a9c37d10250d3e1bb891c866f0df42124323968a0df44b1431b86fa250a168c37d12690a06449850110e5008e011828106f20dc44f5888b06f62632140caa106e627ec44589c680470a042e0802306f20dec1be85b311162302162c37d12890a062e08023123e1704011838113fa222c131c3831341090659a84fb163908fe1be8371121104465518377123d0326030835d0b7a) (ReplayFast.packedGroup 6 0x181403c853e83cf0fd40f340939b0e36dc6bf8dbd03e60b34019820d0916024a0f3c6050cfe081445887e6812b0024167400b8a3e1b442508257012a15a40f3800a83f326043dc838d03e30dc451d41ed87a20f7c3fa41e59af20ebc6db41ab8d122c5c54e885f0fd6069e18a89930966064a069cd651a9235e40698d2083071a2435187ad0dd21e9c3c687790af2176430583b510fe0e4c31f411d8fde06aa064c3630fce060a004c3e307a604546e7849c800f18dc36d40058012001c2e181a7044a16f40af80b501d605dc064800503ca076c0c783c505ce047428281f103d70df440a411d85ce134c08e87af0d4e1a240e041e5900201ba0e1c74f067d06e60928794834f069c003c0071ba5069e2e2819d8efa0dc41a741938ea6045c1b5834103e60b340498735019e15f425880d48317182c423418388ee006c3c84181820e0e3a0bbc22502be0d8c032416f97862efc5e381678c2a211a0afc673063a0c7c1d4874c81930f840644145968617045a4405d8a82069c1dc805d086504960998763097a127204ac2af056212e42a1809507a610ca079c1930889039617b8b750a0a2222004c0e50b86016400488010ded0396003856d000e18a206fc0eb050502a61be88f081130f840c7407782ee12ec1674009800e002202cc5b307021b2a01ec2c51639005e6ab81451a2d00262218a28800f16f4002806f001200f400b83071336011424b80f3000d005e2de806f007a1a8400285ff00120c1c00b8657083a01dc02f821f0422108c36086b70216162c02c81b301c9016633e817b07b61a7c06f84f4802f01bc2ff803d060e125c00b84a50926022407240258882009200bc5bd00de125c01e80bf094a0c1c004867d0bfe0014350864f012e1adc02f801701ca087c6e7810b1b9602ac054858b06ce037c13d819d0d3d014e1d181e9038500f6004812b00de0c1c2ff85bd007a10740298125043a00d402c412580de00f418385bd083a014c2ff86570d82002400286a10122087c1088dcf01520d9c2de80350b7209ea085cdcf0152042c01083d309e902a64ea80aa807b01bc2de80a9000a01bc25285bd00121a84092821f007a08446e7830700a6025c0f64125860e17fc04840f3883a123c04440dd8b820912054c5ff060e087404dc40700b101de18385ff1002088402fc7831b960ad2004c06f0bfe16f400484a50612107402f807905760adc0fd81b280bf002404d809900de12942de8309083a18cc00a805f00ee023e20783f507dd01de03b865c801301bc2de800909260c1c23e841c801316f403780150011011618385ff008a266a00ac8010e3a02fa004c06f0b7a05cc3508009002a02a40dc401580de0c1c2de8009011e125c20e80151336087407c81b2802b0024047849700de0c1c2de841d0c0e05cc2da810f000a1a841b381e90eb60da424087d10a4e0e0400a837d0b3e03cc3dc40918e5a1e0a047c5bd00de05cc04881b9060e17fc00280e5011e01166e5821d008902462de806f02e61a8404880a987f61222048c06f060e17fc2de808f0cfe266c10e820501ba02d2047c5bd00de1a8418385ff000a0d9c36b820b0b6a1a0c6fe87a70efe166c2c48537066610544de832911b1002603785bd00c220f40b986a1060e17fc0028009011e024434f8059002e039410f80890536193c04b809d0d6e1af42a780a9024a09940c582870b8204c61bc8a0c824b16d429c82da812316f40378173011e0024030883d060e17fc00b80e50fe60a6c04e82bd0a9e02442de841d080200141d1806f053a18d4092408f801216f40308497011e27ba054c4c5030602a2047c06f0b7a018424b8009107a05cc18180a3011e024622b8264811f01841fa85bd00de17fc183816f092e107430386c1000a1ae441e8173011e1a9c3d387a506be376421c8453078a16d41a4815e811f01bc0b783070b7a125c20e805300f617fc03080590422181c360883d085213144ca808f030226ac29383690b690166396827680a70c1c2ff82bb056e08443f9400980de16f4030883d02e60c1c2ff83fb0012005c07280890536080404e82bd1416014c10a837708ae274a029c6a100de0c1c2de800500c220f43c185ff0c9e1af400486ad012e05cc1fd83a3053a18d400080530a9a024402c8125826216d2048c3f31329014e25f809100a612340b38182801301bc2de8061107a0fec00283a302e60c1c2ff816f092e1adc360841d07e608bc30381eb0c6602241e283df013a0adc15a844d132a04942b780eb0ad600240fc81e50fb2155429d41f9800a1ccc35381ff0f4e07e41534017802e084442a424590d6190a0c5c6ff0315089e1b88b0a842b1df410a85c10a022aea10acad90b822b6a093c685024d06e62a585c1037107e600287ef0b8221aa0f8cb0d0a0a218a0f2c1e50b822e0c2808bb683cb2e142808bb883b7076c460837b123d076e1be82628383296c1be88f2837326a41404091897e1ab4048406d822601b20dac3e307a61f9a0d0c37b0c7906163e787f7134d052e0a5899682d7207c1ba884a82970dd454c40f9863a03e2095c00705622d7a093c6870d1229d205fc5ff060e02fc2ca41238bfe1c12072c1f90569025604a829881c320744cd86d50005036e19385ea811f13140c081b880bb079c0d440458d9e09da020c30500ba09f2011c0df0219)))) (q (q (q (ReplayFast.packedGroup 6 0x1a8c3d68119029a03843d7871b0f4a1dbc3d3878d0efe0dbc1df8069041600cc1e28125038e093435187ad0232053407087af0e361e943b781cd03bd071e0e5880a824b1a8c3d3877f077e0f141b780330f1a01a43d68119029a03842bd87af0e360b3c3588125095203ac4c9817503aa071c12641d59016248c08b81d4832701dc02a8073059a00140b68193005d07562ef8d608327049c35187a50ede1e9c3bf83bf078a09ec35187a70efe0efc1e2836f00661e3403487ad0232053407087af0e361ac4075819303730df41bd880282db0df41bd88b880ef094c02ac073059a049c00286a30f5e1c6c3d2876f0f5a04643d3878d0efe01542bd80e100ee07541b783bf00d205b401983c503ae05340dc898b03bf072c1c081c713f203ac3a4828313ed06e6350836703720ccc41741d782d227d20eac005059a01cc02a8077145105b63508005059a01cc02a807706ce0de40a7816d03d20b146b8416d83720df4402414f86f205b203bc1270d461ebc38d821d075a04cc03b821303ae218408b81d5043a0c9400188b51aa22d0c075832f06260afc0a741d7843a049c35187a70f1a1dfc1b783bf00d20f1401981df034e073635187ad0232053407087af0e361e943b781cb038e03ac05a8283061e121c1bb84af1539071e08b80d1029e071c0e68bbc8397045c48d874912320a0c07580d1029e075c0e58bbc83bf1dfc1df83c50af6049c00182cf0952264c0e7c175154d03b64c9817480ef087409386a30f5a046407080ed029a01dc1a983ad02661a8c3d7871b022e073c0eac1e905b635320e7c117116a354407580d1029e073c0e481d500521f345de4077824e1a8c3d2876f0f4e1dfc1df83c500ee09ea0dec0111019064e08b80d1029e07240ea8bbc829b15ec30b85a880ef1a8c3d3877f077e0f1416784a900ee069a076c37d037903862bd86190469015629b821d075a0ca409980c303fe2484432879f00aa07a40a68d4c80ab08741d68133053a01cc1668127000a1a8c3d7871b037222d46a88d6101d609b412e841301a2053c6aa8d530066073402a82c10e4d030e4a3837d163d01ce166805900e6076a03bc6a30f4a1dbc08b84ea80e70a741668127000a1a8c3d3877f0f4a0d240ef87af0e360c9410e83ad026600f4039891f10c61fb459f836f077e0f1401980c301a201dc0e881b91669030e07580ed016a0c3c0c94077822e03440a781d1039a013c02a8b3500ee1bd412e80d706c2354a039c005059a049c35187a70f4a1d4c1a4803d0ede0944039851b0a3e0df40704073843a1dfc0938579077e0f1403980eb069a030c06881ea869b0b3c254899310a61bb4484434992ca0df45a3434186f220e2128c89f172e03ec570412984a204a41f34295826604d400d809d05290cce38684a901021d8c1c083791ab2245c08b880a85a704f40d340e192aa251440a8749129d000e2ff821d060e0aec368851f05a60e8c00180e10ff508a61d689cf138219cc114408b8c06209c10c808b07da0e2216dc2db0d221684599432996820c861b88ae282ef176c0bb415f8bb6057a091c5d7024505ce2ef81728607151c49b42f98a3a10a2056c42101590bde28e83b285bf1a841b380051b490b6e48e881303b2254a166c263000a174c35083671b490b1615e88cd105e07444fc42bd86fa15c446b42b7919a237c0c588e0856328bc4f18a2d031627ea0e9c1d30a0213ec49842a7808605fa14cc763106a04ca109c4db04260a02131c06f04c60d8c1cf810305270fd4064428b82960a261bd88bc82a703ac0a941a7834e0df41b8880884c70fec005426186fa203a005c00b00dd095e12b80df09fe05aa126c383103d079e472838312fd06ae46d891a81bf26641c189168017093400540498af20982005c5a30016200410e888b0092001435c86a30f4e067404982e703d2087c2e981e7016a1db407584ab04c60a02024c0050d721a8c3d2876f0f4e1e343bf819d01260efc1b780690af20f14019827b05020a140d382870e92012406f81aa850f28dc1bb88e4834f202c1bb884a80931a8c3d7871b0f4a1e9c08b80d1029e074402481a711f50a1648d8377153d0a0626d8a9a84f70df41b8890511c62404404874910ba21c406f80d084c70d7c1be826309a224cc474880f03b20342131c37d102225040ec85d31af1002e005806e84c312ac42b876c84af0dec1be880309fe22e2129c25313460e0c490425386f60df4461424f849e13dc282884e849f213427f8ab4849b0924126837709b613fc405424d909613fc54d424986fa0dc440484ff1201091e1b88a3c843f08142d282e6840b080454b83771225024e0ff8aa506ee2482005c88b0d7208744008005033a087c00582e70ba605cc6e982050d46024c3d387ad0c0a287426c81e709561db2102c6a1015e210439b87a281271694102400b8016024a10fc1ff10ca2d445528b1f00c62972049c21d1002067444586b9000a024c45a8109043e1c641678dcf0cea19c433385d3048608241458eb8843f07fc43284ff163d07fe1be83711215024e10e88b5000a222c35c86a30f4e1dfc10e83ad026607fc400819d11160e8c10e829d064a168c1df83c50ba60b3c04984bb042b090c08a420584022c140c18a4e84030df41b888fc83ff00141d185d31ac236dc3bb879e83f7091c17f827280f3) (ReplayFast.packedGroup 6 0x2c00286890d461eb437487a70f1a05ec6d285d30bbe016451485890af61c5c21e801b861a2802005c00b007a29dc02a8a6d108a13bc47a400b807a013c3ac804f00ce006c002800b024e00f435187a706be01540698330809f00f40618055007a019c0058005024e1a8c3d287530036013c3d3835f03fa063a027c87701962c3a00dc03d04a6015401e80670016001409386a3016e1e946ec801b009e2e6c5cf84691741013e02a803d00ce002c00281270d4602dc00d87a51bb2013c45288a908d222b2027c055007a019c0058005024e1a8c05b80d10f4a1d4c3d3835f01f61e04485401b81a2001409386a30f5e1c6c3d3821d060e266c0b985df1b9609dc6c3804f0036358419c833b1b6e038416e8887171e02d40ec815281c312ac08b8ee5114a15dc45040d1800a049c35187a50ea621dc065cb7301f62af205bc7a706be2c3c4328b1f0f022482033c03d0a6d01366e58272803704cc09a801b0fd100f6033803d038e032c05b8067000a013400581270d461eb401e80e10c0a03441be81c111ee039c47840e1824e1a8c3d686e90f4e1e341af837d038223ac40388f711ce15ec21e88c681a3176c06840cb816e019c002804d001600f406581c681a3089443740cb8bbe049c192829d043a0c1c4cd8dcb1afe361c6cd81f30582056c39a80d7041e08341e78716816f019c01e805503e1013601e8067009a0de44f0404d807a019c02680b7105608ec40340b789de0de4464404d80ce00f402a837913bd00f6033804d046e01340338dd50f5a1ba43d3878d0efe015400280cb001602dc068803d02da37543d3835f031e057c1e2875f04cd00f60058dd50f5a1ba408c87a70d120014070812d007a0df44a482ed117104b6302837d129225144a180e78c121902070c005063615e414b8b5b01722d62068cb7516e215ec176832f062626bc13f82e9043a00444768b570c0610f41df8b6e816f02dc00a806e816f0154033804d01a237543d3800501c20c6c2ef878d0af20df40738173016d039e4a081e903b235e2070c37d12860a5c49440d186fa24c2065c04d029e019a059c5db1b4901360338dd50f5a1ba43d3878d06be1dfc02a80050166002c02680cb01a203842ed822516c213441e280eb06d903866ea87ad0dd21e9c344800506fa206440a881305da0cbc1898779052e200c13f82e9041606f2069c22502be21ec05a40d190ea21e42bd82ed065e0c4c410827f05d2087400888ed10da180c21e83bf10e5032e6ea87a706be00142ef8261019637543d387a50d1201241a9404d9baa1e943b7811703220132065c1fd037d013603380b30016015400280d10196013445d40d1822e02cc1928067000a177c0688d61026a04dc377815903620794069826b1b35034614c8d5a8167019c3508367016612ac09680d1059a37543d68119000a038409885db01ce356c1a086890af6182424383390b5504c61be8131107226d444f41318af61c3440240e1914e20ec188848681a304b4350836700ce0b3408b800501a2039c6ad40d18f2a051c09a86ef036209bc3eb40b3859a019c02a8005025a02cc1bc8830816711b4098804d822e37543d2875301f61ebc38d87ad0dd20464344857b01c20534176832f0c120c4c3d885ab05e2013411981951d6a07243a080d102a2274401380b2837f17ec2b14067800a019c529805514a220fc39486a30f4e0d7c3c088e4825b177c16f4067859a1ca400286a30f5a04640968067163a2c84076c57b017318242d44067839a04b439480050d461e9c1af805500ce08940768b0d0172218a076c5db044a21bc39486a30f5a1ba43d3878d06be15ec076885b10ce216421e8b6081db176c112858d064a1ca435187ad0dd204643d3835f01da00dc6bf40ed844a2c4405cc15f0385019e00286a30f4e0d7c0338b0d10c61e0448f4067800a1a8c3d686e902321e9c2bd80ed037e0cbc30483130f6216ac05c823300ce2c2c255899305420032033c6a30f5a04642bd86090b56013437487b1062602e4197814d0f4a1d4c3bc817500ce0e444eb41bf800a1a8c3d3835f16221e0449140e7826604d409b81bf00360074073809d013e0a6c4d5862d093d00de2bd80e1065e182418987b103ea0a7c05c82f3006e083a076c57b000a216c4338861095603b20e6c12d000a1a841b38da50bb6073458e8b1b13ea2c841b98174839b001435083671b4a01540e68409028d073642d882f10ce12ac188846110c5051e3ca81350ec606c40a3412d8bbe1ca400286a30f4e0d7c02a86a11b4a0d9c09685fb0ac60f1400a81cd1ac2037c08b8b6110b5073611285b10ce6056405a40158bbe0052096c6a10bbe001402a8da506ce1ca435187a706be1dfc0e6812d078a0efc4308b1b118e2c2a0e6c7a50f4e2c3459f8049163904b635080050bbe36f46d283670e521a8c3d6811901c204b406f80050bbe1a846d283671b7a1ca435187ad02320384096857b00aa0ffc2d685a91b82178c6c782951ac2045c19c885b0956121a096c3250c6a0a7410e8307133635fc6cd8dcb00660bd46c3874b046604b2092c5d70e7d0156092805503970df41b888e2838f0df41bd88b283270de41be88c8824b015414340778be22772039c5ff060e177c02f405580aa176c1f0818f0dee08941a34055859a049c002807300aa01dc0c980df005e)) (q (ReplayFast.packedGroup 6 0x3b941df84a90739009e6a48d211b36009c02b80b10df21b9c17e400b8d120014075800b04ca00f635187a706be0f0c00a803d004b0e0448a400b80020014012800b02c21e72048c9f909f627d203ecb3309f62c6a012c6f7060e177c000810501fe17fc00286a1004a084404840258bfe1a240858021012e181c1fa82410af616a43c482e30785002e0008689000a1a8c3d3877f078615e41b78591078a04e400280610bbe08bc69086dd0d5a002c6968dc1053a0092039c35f09562d8403e8ee480131ac40048217116901764f982e113e9015600a89fa807b1a8c3d3835f0b4a134457f400396062ccc58d83951651000601e800110ca0df440b4001807a00042828003161e0df449c400380ba0004283803d000601cc4c783c50a3e0fec4b9805508260c82039c37d12ad000e01e8b3707f6147c4c78b4712e6000a02ec00109fe030c01ec05d007a20fc1be880680bb00f4000850500ba07c4528405d8002141c27f803d00ba02dc03980a9014d02de5298a570153147c4b9405d8002141c27f803d000a017403980a7131e0f141fd8733066a02a2053c37d11dd01ce27f824680bb294c52b8a59131e05ec1fd83c507a6293c039805d0292295201ec03d014e06e4053803d02d5029e0008505016e029c01e8288816f000428280a7007a052a053c0a7007a06e401e816b014f00f40008507014e02dc065851f12e6034a05bc0a70002141c27f803d0356147c4b980de814f00f434480050d4a1e9c3bf80b7014e034e000803d04ad02de00080b70a0e00f4065c37b105902de000850709fe00f434480050d4a1e9c3bf81ab01be029e4c783c5077e00ba01ec1a7007a0004022c50505cd00f6053803d016e0df43448005016e1a943d3877f06e20114065898f078a0efc48340cb816e092400040b7814e00f4344800109fe011400280b70d4a1e9c3bf83771536263c1e283bf154102de48b80b71239011600085070a0a0114499837d161101160008507008a03061b8837d12090116000850709fe029c0028b19007a2ccc0bd891b06ee0fec59a8045039d029e05380010a0a166c060800109fe032c0448689000a1a943d3877f029e03464c783c5077e0b62065c0c1000213fc065851f12e6075a065c0c1000213fc002868903ae02dc1e140c18002141c29d40bd86fa1b8205cc6df123500de1888036816f289419a408b8d4a1e9c2bc83351dca0f1425482ce80ef17fc04c83090cc20ad200ac9f513e21abc4f94001800220cc00080b7000a000400a807704c608740458603017207041be88f703ba1bc418940b994b6297c32c860903ba1eb413f86e907420ad2045c001002a01dc13180050116296452d8a5f0af21a1432c86090e2e1e9c3d686410f1a1ba4302843d149d02de0e381e681171aa43d6811906fa070447b868501d9005603b82630002001400a808b0d520df406588f08117098c00a800514b62964065840a80ef00040c9807680e71b94531405586fa259201ec21d0bb6022a001c78b16810006049806f0002000c01e86890c06176c44885630ce60f1413380eb0bd60b9a000c0030c0600f4002868900e61a8c3d28dd9044a098c35081290452022c1f683d9075a1f8c3f3879109ae09b41388001047a0e6c47686d3017a030413f81a90a4e01541b8850d01670df448840558d121a8c3d3878d1ba61cc402a40738d1200f40018225024a0f142d88673002a02cc3fe8073051102ce01e8003044a04941e285b10ce600543fe8689029601ce05a80eb0bd501565a582450bb100f63508367000a02cc0014037862a2792001c06f007a000c01b826300aa02dc0b74055806e08741318003007a266c6e5827f060e37543d28dd90f4e1e342ef827700aa181c203841c80ab196c2f4857b178100de001803d000a015435083670f39000e01e8dd50f5a04640018689000a15e42d2837d00e6098c06580b90c0a00da05cc92b017224b2039c37906fa1a841b3879d056d00f63448005007a1a8c3d681190786098c59f857b168a18542d4403d80061a24002803d04c601cc26486890d461eb410f86051ba6060c3d0864080e7032c351403d80061a2400286a106ce1a8c3d3877f077e00f4264810f0ba634fc2f984cb105e0bec466403d800a1a2435187a70efe0dbc10580030d4201cc34486a30f5a169402c85890c0a039c00d400380060a2c001803d01a20b446ea8263000a032c1be80f5031624fa068c003007a098c3448005161624543518b0d01962c441bb817481971eb410e8307133617fc2ef8dcb01b209d413b8607080e142a001c03d000601ba033c6091139002e6bc8d2d0552066445b400380ce000c131800b02f601141be8961016f062c19140678006001400582630d121a8c3d3877f077e0f143d6817b03360114361837d006f00dc0c582590c8100de4b8816712cd000e00286890d461eb43748119043a098c192800b00ce2cfc05b8003168a02845a18611006e360205bc1e905b62cfc34486a30f5a1ba408c821d064a05ec6b38045006e2d0a033c00b000a1a8c13187a70efe0efc1e2898f0af21ebc08f87ad0dd21e340bd8045050a08146e9843d12ea247c0e881a6808b177c022404f87e61f9a01ec59b009e00f202ac3790561013e00584b7000a1a841b382d90d121a8c3d3877f077e0f141bc82cf057a272201ec6a106ce) (ReplayFast.packedGroup 6 0x18ac3bf82e7040a017646e819c803f004c0068589003e0f0c400805902e6006c024c603065e0c4c13f82e90d55007e2cd8689000a0f2a009c00d0006263c1e28001030200143c983e1078500360378013001a000400f837d06e201cc482850105cd007e00f80278a020a1200fc05d05cd004e14e800d000a1624009837d06f20dc405e85010b36007c04488d8803f1a2435287a70f1a1dfc3e2858d0af20cd41b78067079a0f1c0134013801a02e4280859b002602241e14013801a02e4280859b000a1a2435287a705de0cd41e282af0b120f1c3bf836f00660a7429c878d0ee623343e989f7083201a425a81710a1d0036037800d0d12007c1b8837d120a081400280130122374a00fc049001a1a2400f800506f202f42c48013012215b200fc29d001a001400f40678d120abc1e28379066a167200fcdd50f4e1e34344837d06f20dc42c48a290f8a15e400f87170ef20f1401983c7055e009e46a84190eea01a2006c001001a05dc37b8001001a019c03e8689000a1a8c01387a680cf1a2400286a3001a0224006880100b216243d686e90d1200142cd82210122063c2ed8d7f078a036c4fc806714010036037800d00930004002819d0d12017410f400d8dee1a24002800d0786007e2cd85a50b11003614e8689000a16245148717078a0abc3448717078e1de401986a30f4e1e342bc87a5001a0e041bb87d313ee106403484b506320352006c6890e2e0f1c3bc80330d461e9c3c685790f96233448c83730e1a106425a806880130b9c27b82128007000400180850092002404b837d06e20b9c27b89008013000c0248083000202140068009003e0df41bd828909ee22e200fc10712d900360418049000606840048085003e0002004c083009202143448003000a1a943d38001001a0024144877f06fa029a006c1a10d12001435287a7020e0cdc2bc800d1bcd020e000808502ee020a03ec10700f9020e04280490d12000c00286a50f4e1dfc000808300120df41b888ff014f13dc05389288013001408388b50012082c1a140a791ba250a041c049010a000c000837d00ba074a00ac363002901561b180830cde0b52024c001010a01540bb8005033a1a2435287a50f4e0b9c024821280d301a43cc81c505961d12004c10700120d6202ac0850002041c02a806e812f041c18540919002175c05f40878baa0f7424b822e8027120c009408588ae000a009c12105c9000e00980250005017e115842700ca0f541f287e6804f0d8c04240038122004c00280030d42176c37b86031002088402c805f05d20c4c013856c8007000400180130a3e0f8412f85db059e03fc04384bb0761024600080030026024413185d702f1024600980030dee022e3688122810719fc2ff839f043a0c1c16a883702060aec03b807e807b177c11740158af21dfc772836f061e1d9a009c03d1636005458580050d1213dc35187a706be13440758013000201540174037806e2c4201ec0130d1215e40028de704161a943d38015010602d41878ee5007a0a02041c2810d12005400286a50f4e15e4075803d1326001435287a706be134454c403d89560b9a01bca1d1629005600980030002041c28f80ab010626c434483c5097612a408380050d4a0cd43d3891d165200541f480e3005e085c44d40158ee604fc581841901e6143a009c037000600141e186f7053a1a2435287a70f1a0d7c3bf87a50af201a419a836f078a00cc01e808b119a27d43e9801513e603bc29084950c0a12ac1e4845306ee03542088317038a1e6400982cb0e85022e34480a70d4900f61af8689007a27d426889f2806f000c0028689078600dc045408586be08ac213806b078a03ac26982e680fb0a94115822904ce1ffc1f687e680e7000402ec10700ab0d8c1cf400b80c2177c41e40038006002c012c1770001007e08383e104be020400f86c30ce212f410d80848007002c000800504261a24001819d04ca1a2435287a70f4a012417340038d4a1e9c3b9877f020e26c4185800306de003604b820b061e02d2005c689000a002c35287ad0dd2015402e8265004a195401388cd13f227d44f98a0113fa12ac1c187b103ba0c4c2438377090a0c5c00640278622166c02c8381004e121a012c2650d121a943d7811f0f4e0d7c2c486f70b36180c01288cd13f227d450082e1032e25d2012c5db00490176005805507c2063c37b40558d12001435287af023e1e9c1af87ad00e6099402e86f700fa23344fc89f50faa1f4c4fd89f300aa280407b866d01de15e4255860507923b940cb83170c8214a42b080cf0c1e183429784851d8901ce34480050d4a1e9c039875509520f0c2bc80371dc901ce34486a50f5e047c3d3877f0b1201cc04883810a7a13ec48b4073945215e41df83c5055e01cc4fc89f50ada13f44fb40738e1a0e0448b84af1231002e000800500161754054868904ca1a8c3d385fb004a27d44f9866d078a1fc437b402584ca1a24188802500e605a2054c5d50a2602ea005c689000a002c09582650d461e9c02e851100fb01f4380405d86be0f0c2bc803d00ba27e201ec31107023b942cd80278956245a005c6890002001437b800b004e099435187a706be015401e86890e0209943bd40a78f4e01f63bf832706dd009e14e8635027201842ef8307004e01f40488689062218ac04bc5790efe))) (q (q (ReplayFast.packedGroup 6 0x1ea201bc037127900ee4d6806e8073161c12189fe806f0df4589402d8a4601ca014c02907260e3454b402994720e2c527401b81ca0b5c46580ae802b01143d940118f562bf2007cadf167a0e1c542400b92fa240c1c987db15350016037805f00de0b54334843100de003c008800b002a148406483d107e6001200ac00b00de0b5418e821d001e005418380550bfe266c36b82bb051a173c01a88d0802b01bc10e829d0746003c09c832500c2005400087b3003600a200ac00f00de0b5433980110bf203240168014806734ac6d88daf087e346a00ac3bd07e218c2006c94b0569002e037800f0016003c008806f001a181406482d5063a19bc10e829d074604e419286d3083601841e88039000200543d983f508e235f46d68d1d006600da01cc67300920fc41fa8630802b181405081b3056a0ae417f844f07fa05f2006c00f00de087416a831d053a0e8c0088139064a0054000800d0f660184016802988e202846be8d1d005200de02b86f501ae08341b081f51b0a372c6c6402d801e006e0088292802b01bc10e85f9002a0c1c4cd86d70576173c01a804c802b003c008806f0bf2032410e869705aa19cc33786750da608f4292842f00e2006c318809f08fe005401c401b80c217e403886270ba601040314017844e2ae2009cd7b1b52163c6db401184460d52007c1a7001e013c009806f043a0e7c01b805b05aa0e8c00887b300361d8c00b401b863e005c1fd802d0312270c0d4809d080a080c13c4011801e013c009806f043a006c1cf8037007607bc02d80eb05aa19bc0b9805f074619fc00085f900961d8c00b81430fde01142b2840f0ba609146e982e700220812025c6730cd20fec1fb86311446159a022c7a310820e340574017802e367a007c2eb009e01ac03280f9003600dc33a866f0cd20c7c01d805b00de1974022827d04f20bfc182824b00ba012c028800f0ec61afc3608475057238ec029818705ee145c06681a7074607a4216848105ce084c001837706fa081c08b8aab050a1b1c2ac40538ec63a3c2a4805280bb09f418283a30da601743e8840f07f611bc253848900d2147420d405d83d2050c1fd8762808b013c01b806b0076019400d806f0cba016c33987570ba617840d385bd00d600dc01d83a300ca0c7c334866f0cea07a433f814313860624202809d00ba0ba403a8d9f036e011437140758f6601d428281f880eb1b4c24087ef0f6609140fc87330f2e16943d387ad06be1ba40c68075086e081203ac0750c8e0ddc3088ad680eb0df459740678fde03743d9404f85d6019433a831d012a01940da80650cea01bc0358109009e1d8c0338755006a01f418e82af00ea3a3c2a486c300a61b5c08a82ff07e209a203ec40d04de286c03a406783d20e8c0a181b50fa20abc0334077800206ea016c1b1005901ce3598164801f0b5418e821d03f6003c14d895a80db206c1be886880d315243dd8db480cf15243dd8da0800f06940034063894e023a02ec2b3057617e4223402d805a20d4097405995ca2f1c4518a8700c62e62024c42b019100f66bc8d210282358200ec0430045006600e8019021900de0bf806a804f01fc04c8446800f001c6e48d9b0c763712012c96f06ee2be200fc96b06ee2bd200dc2a700d5004e2f080c6802316fc2bb835a801f1a541b285d0800b125400240018002000a006c07700fe0c02002c22f0c0a174c1ff84528007072c14340018126000400780050d121a943d28dd906fa0dc46e9874712210006000800d010e01bc00780010006015422b4003800a0004001800d001e115c00d82e70d121a943d384570026067419a83c50021004e344837d06e206744388905095a1404013400f80de0004006800f0026007c08180fd139e0f5c064401f8456181405a801f0ce61ce200fc22b016a226c339822c802b03a40364013800600340008025001e001402a86890d4a1e946ec8013023a2d0a009c6890d4a1eb43d3877f00361814009801f06de12541818015092a082c03d8605095a00dc16485e50226226a009c6891622004c58a87c10f720b1a012c0050002000c006800f00360094173819d0d121a8435287ad003618143698437006e12b401389870a02287459c4037965e287459840258002000c0068025001d009e35180370f4d00960028025033a1a2435287a7066a0f140138011006e12b428140378af227643b640118efe0dbc105878d0c0a147421b82f9092e1174229807b0822226c3f381c500ca09fc0b180110c92103a012c2e70037148c09d400f8dee00340078025003619540248058804b0034001800f000a1a241e1801b0c0a1a943d686410c120fec02c401f866a0f140f74013806e2c2a007c6f7001e0004043800c801f000c00685fd0d12000400280130ae61b4424d819f03c6149c2a2800f0ca6181c1e185b50d9203643e04013802600343448001000a02e41e1859b0a021c5c1e284970079004e001817b001b01bc001800d0026007c0128689000a1a943d3837101e21e946ec878d06fa019c02e892e80cf1d1c486405d92e2254420c8801075625a2012c01f0116003200fc013000a007c34486a50f4e1dfc02e8200803f000400f8003001a0604173401f8d12004c00286a50f4e0034001801f0efe034200fc59b0b121a2435287a70efe237416c4013803e00940098689000a) (ReplayFast.packedGroup 5 0x3e14e83a303d2069c00185071baa1e943d78dd9023e003c1b8837d03b21f2448887c71ad6157c2b085310eb5003e00b83450eb614ac293860708b6140a004c00f13062622003c0090002001c00283650f6600640508471011a01dc006c2250bb621bc33f8603031e224410c83e50ce21994758802700190066003800506ca00240008801037500260f08007800a0d9400980070012374c00c829d0036170c308844b0b32377c3d681ad0fde1204374864706ee1c8c1be82c30fba1f7c08d401b847e044200ac0151551006600b83710165005e5558377124d00260038185002e1ccc35287ad02320554017800903b5005e00b85c50b82139c0a240178696170c3b58144801315dc2354007800a0d9400380010025001e003806f043a02d433a8009036a0202009c01306e200561bb89248027243c1be8aa8801300242dc800506c601bc10e8007016a0c7c1fd81330012181c1b285f90ba611d418e83a30b0e19fc1fa802100b609dc1828013002e00543d1801b06e20df448740178bf21acc00b85170572339420782ab0aca0b4a00bc3a30bf20a7405282ad008e0f1420080490f7a00ca009c0b50cd219d40f6807b008d0026002836500de087400380b5063e0c7433483a30bf20a742c386b30ba60d8c33f83fb0b7606bc1fa813304aa096c01089ad007e103c1558565002600540208009006e005c00c86391b5a13346a240199b26133469b40179b5613346a14013874604f43e88db71a3636e46ca8da902ae18e40154007800a0cb41958017000e0d94009803504d600ea009c67f07b6148c2fb802d08a6117421580391c91001e00b8407002e100c33f800506c61acc2c3801700b6008c34c8681021a09ac19685d306ca012c0758007004a0e8c35380590f4e0d7c00e8012802f0014195832d06ca19fc00c8017005a00c201cc039022900c62e983f507f200c425181150072161c121820905221d82018c0cd042a09da016c4950da600b200ec7d103f20cfc0054017803219fc002836506c6174c1fd801d0dba1d8c19680eb0d660fe403785f9135a03342b2804b0746005c3d98d1b1aba35d40a081a6802f005c01e81a6803b161c35984950bee0bdc24c86d30d8a014c22485088033001419586b30cfe0064080810900620f4c26a81a300420a3c0374019800a0cb42c386b306ca0d8c33f801900620f14021801d07de1a6421d85f705ee01bc03c80ad051a012434c83a307f216dc05180530aa60114025c7a306e2093c0368acb09f22b02024c1f9001619b43d940459a3636c46bd8db908ca057200bc6b90d4e069c3d3835f002e0cfc1094017802e171407a404181ca)) (q (ReplayFast.packedGroup 3 0xd9403783071336003c00483930005002614e8a3707320e5c3ee87df0f661a0c3f780090fa2141c00987af023e07a424081d10e3e38242b082a30016149c363811b153a35b425f86230bda08e403381f7005216940fc40138d4e1ccc1fd86b8801f003c0608284801f00141b28013000a0d8c0078507034d003e002836300de001c18383a3001e0dc41be8911053a0d143ad8dfd0a661ebc08f837d06e207a40d387c90f8e076433c8d6a801f005c001800506c601bc0038307043a26b41a281a71bfa1ebc08f87a50ea614cc341875b001e0e8c0f4803500320c5419e82310e41006647d87df0fba07446b580c50ac1) (q (ReplayFast.packedGroup 2 0x141b280070006089431780010376000c11280070b6219ac317800c8007001c001817300dd000e003800506ca000c00087b3003e06ec10e83070bfe266c13f800906e2292c5738afd0d1e172430380110b9e026c20e4009800600141b280010029000e0078777001e000c55583770901000e0028363000e) (ReplayFast.packedGroup 0 0x28a806f1116)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31879 : (runProg 6 (evenMask 217) (s31879,get4 s31879 0) p31879).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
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
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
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
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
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
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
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
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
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
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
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
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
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
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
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
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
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
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h64 h69 h78 h84 h93 h96 h99 h100 h108 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u35 := (R u99 Z1765 99)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s31879 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4725 u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z849 65),(R Z5349 u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 (R u99 Z1845 99) 100),Z6032,(R u100 (R u99 Z1845 99) 100),(R u100 (R u99 Z1845 99) 100)⟩,(R u126 Z2815 126)⟩,⟨⟨(R Z296 u69 69),Z4869,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1032,Z5484,Z1032,Z1032⟩,⟨Z2030,Z6340,Z2030,Z2030⟩,Z3018⟩,⟨⟨Z476,(R (R Z4970 u78 78) u93 93),Z476,Z476⟩,⟨Z1212,(R Z5601 u96 96),Z1212,Z1212⟩,⟨Z2254,Z6688,Z2254,Z2254⟩,Z3378⟩,⟨⟨Z638,Z5214,Z638,Z638⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5772,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u121 Z2538 121),(R Z7563 u108 108),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3778⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4774,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u84 Z903 84),Z5394,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1893,Z6112,Z1893,Z1893⟩,Z2851⟩,⟨⟨(R u71 Z332 71),Z4890,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u30 Z1078 30),(R (R Z5515 u93 93) u96 96),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u100 Z2073 100),Z6416,(R u100 Z2073 100),(R u100 Z2073 100)⟩,Z3071⟩,⟨⟨Z519,(R (R Z4987 u78 78) u96 96),Z519,Z519⟩,⟨(R u121 Z1276 121),(R Z5622 u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2388 126),(R Z6879 u108 108),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3445⟩,⟨⟨(R u7 Z713 7),(R Z5242 u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1579,(R Z5813 u127 127),Z1579,Z1579⟩,⟨Z2612,(R Z7738 u28 28),Z2612,Z2612⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4803,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z945 84),(R Z5424 u93 93),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1931,(R Z6196 u28 28),Z1931,Z1931⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨(R u71 Z364 71),(R Z4932 u78 78),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1135 7),(R Z5549 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2123 121),(R Z6496 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u126 Z3202 126)⟩,⟨⟨Z551,(R Z5022 u78 78),Z551,Z551⟩,⟨(R Z1365 u28 28),(R Z5639 u96 96),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2428,(R Z7141 u108 108),Z2428,Z2428⟩,Z3521⟩,⟨⟨(R u71 Z751 71),Z5290,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5856 u127 127),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2668,(R Z7838 u108 108),Z2668,Z2668⟩,Z3884⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),(R Z4832 u96 96),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u84 Z1007 84),(R Z5441 u96 96),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u7 Z1981 7),Z6272,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u65 Z422 65),(R (R Z4951 u78 78) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1172 71),(R Z5572 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2188 u108 108),Z6580,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3323⟩,⟨⟨Z584,(R Z5044 u78 78),Z584,Z584⟩,⟨Z1430,Z5740,Z1430,Z1430⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7288 u108 108),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3689⟩,⟨⟨Z783,Z5318,Z783,Z783⟩,⟨(R u100 Z1752 100),Z5964,(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u100 (R u84 Z2712 84) 100),(R Z4377 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4737 u78 78) u93 93),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z859,Z5373,Z859,Z859⟩,⟨(R u100 (R u99 Z1854 99) 100),Z6048,(R u100 (R u99 Z1854 99) 100),(R u100 (R u99 Z1854 99) 100)⟩,Z2826⟩,⟨⟨(R u7 Z304 7),Z4873,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1049,(R Z5498 u127 127),Z1049,Z1049⟩,⟨(R Z2053 u36 36),Z6356,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u57 Z3022 57)⟩,⟨⟨Z486,(R (R Z4974 u78 78) u93 93),Z486,Z486⟩,⟨Z1224,(R Z5610 u96 96),Z1224,Z1224⟩,⟨Z2295,Z6708,Z2295,Z2295⟩,Z3386⟩,⟨⟨(R (R Z651 u69 69) u93 93),(R Z5225 u93 93),(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,⟨Z1556,Z5792,Z1556,Z1556⟩,⟨(R u121 Z2551 121),(R Z7649 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3786⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4783 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z907,(R Z5402 u127 127),Z907,Z907⟩,⟨Z1902,Z6128,Z1902,Z1902⟩,(R Z2872 u127 127)⟩,⟨⟨(R u7 Z336 7),Z4898,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u30 Z1093 30),(R (R Z5519 u93 93) u96 96),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2083,Z6440,Z2083,Z2083⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨Z531,(R Z5003 u78 78),Z531,Z531⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5626 u96 96),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2402,(R Z6942 u108 108),Z2402,Z2402⟩,Z3471⟩,⟨⟨(R u7 Z722 7),Z5260,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5828,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2634 u35 35),(R Z7772 u108 108),(R Z2634 u35 35),(R Z2634 u35 35)⟩,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4812 u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z952 84),(R Z5428 u93 93),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1952,(R Z6220 u108 108),Z1952,Z1952⟩,Z2922⟩,⟨⟨(R u71 Z368 71),(R Z4937 u78 78),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1143 7),(R Z5555 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2136,Z6516,Z2136,Z2136⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z561,(R Z5026 u78 78),Z561,Z561⟩,⟨Z1381,(R Z5644 u96 96),Z1381,Z1381⟩,⟨(R Z2448 u127 127),(R Z7168 u108 108),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3546⟩,⟨⟨Z764,Z5300,Z764,Z764⟩,⟨Z1720,Z5863,Z1720,Z1720⟩,⟨(R u100 Z2695 100),(R Z7851 u108 108),(R u100 Z2695 100),(R u100 Z2695 100)⟩,(R (R Z4067 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4836 u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1012 84),(R Z5463 u127 127),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u7 Z1993 7),Z6288,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u65 Z430 65),(R Z4956 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1182,(R (R Z5576 u93 93) u127 127),Z1182,Z1182⟩,⟨Z2212,Z6596,Z2212,Z2212⟩,Z3331⟩,⟨⟨(R Z596 u108 108),(R (R Z5050 u78 78) u127 127),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u30 Z1450 30),Z5750,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R Z2501 u108 108),(R Z7424 u28 28),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3707⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R Z5333 u93 93),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1756,Z5980,Z1756,Z1756⟩,(R (R Z2741 u54 54) u61 61),(R Z4409 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4742 u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z891 84),(R Z5381 u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1871,(R Z6064 u28 28),Z1871,Z1871⟩,Z2830⟩,⟨⟨(R u7 Z315 7),(R Z4882 u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1062,(R Z5505 u127 127),Z1062,Z1062⟩,⟨(R u100 Z2061 100),Z6380,(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R u57 Z3032 57)⟩,⟨⟨(R Z491 u78 78),(R (R (R Z4978 u78 78) u93 93) u127 127),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u57 Z1239 57),(R Z5614 u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2342,(R Z6760 u108 108),Z2342,Z2342⟩,Z3415⟩,⟨⟨Z657,(R Z5232 u93 93),Z657,Z657⟩,⟨Z1565,Z5799,Z1565,Z1565⟩,⟨(R (R Z2581 u54 54) u58 58),(R (R Z7693 u28 28) u108 108),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4789,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z917,Z5409,Z917,Z917⟩,⟨(R Z1919 u69 69),Z6160,(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R Z2876 u127 127)⟩,⟨⟨(R u7 Z340 7),(R Z4921 u78 78),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1114,(R Z5538 u93 93),Z1114,Z1114⟩,⟨(R u57 Z2097 57),(R Z6456 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R Z3123 u108 108)⟩,⟨⟨(R Z541 u67 67),(R Z5012 u78 78),(R Z541 u67 67),(R Z541 u67 67)⟩,⟨(R Z1337 u94 94),(R (R Z5631 u96 96) u127 127),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2409,(R Z7064 u108 108),Z2409,Z2409⟩,Z3491⟩,⟨⟨(R u71 Z736 71),Z5270,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u30 Z1620 30),(R Z5834 u127 127),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2646,(R Z7787 u108 108),Z2646,Z2646⟩,Z3864⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4819 u93 93),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z999 84),(R Z5433 u96 96),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1963,Z6236,Z1963,Z1963⟩,Z2927⟩,⟨⟨(R u1 Z389 1),(R Z4942 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1149 7),(R Z5561 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6532,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u126 Z3304 126)⟩,⟨⟨(R Z571 u28 28),(R (R Z5035 u78 78) u127 127),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1390,(R (R Z5649 u96 96) u127 127),Z1390,Z1390⟩,⟨(R Z2453 u127 127),(R Z7211 u108 108),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3564⟩,⟨⟨Z771,(R Z5306 u127 127),Z771,Z771⟩,⟨(R u100 Z1739 100),(R Z5867 u127 127),(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R u84 Z2701 84),(R Z4197 u93 93)⟩⟩,⟨⟨⟨Z268,Z4861,Z268,Z268⟩,⟨(R u84 Z1016 84),(R Z5472 u127 127),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u71 Z2012 71),Z6304,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z2961 121)⟩,⟨⟨Z452,(R Z4960 u78 78),Z452,Z452⟩,⟨Z1202,(R (R Z5580 u93 93) u127 127),Z1202,Z1202⟩,⟨Z2234,Z6628,Z2234,Z2234⟩,Z3341⟩,⟨⟨Z606,(R (R Z5055 u78 78) u127 127),Z606,Z606⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5756,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R Z2505 u108 108),(R (R Z7449 u28 28) u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3722⟩,⟨⟨Z811,(R Z5341 u96 96),Z811,Z811⟩,⟨(R u100 (R u99 Z1792 99) 100),Z5996,(R u100 (R u99 Z1792 99) 100),(R u100 (R u99 Z1792 99) 100)⟩,Z2767,(R Z4453 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4748 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z897,Z5387,Z897,Z897⟩,⟨Z1879,Z6092,Z1879,Z1879⟩,Z2838⟩,⟨⟨(R u71 Z321 71),Z4886,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1074 u69 69) u93 93),(R (R Z5511 u93 93) u96 96),(R (R Z1074 u69 69) u93 93),(R (R Z1074 u69 69) u93 93)⟩,⟨(R u100 Z2069 100),Z6400,(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R u121 Z3058 121)⟩,⟨⟨Z514,(R (R Z4983 u78 78) u96 96),Z514,Z514⟩,⟨(R u57 Z1251 57),(R Z5618 u96 96),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u126 Z2377 126),(R (R Z6844 u28 28) u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3428⟩,⟨⟨(R u30 Z666 30),(R Z5238 u96 96),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1572,Z5804,Z1572,Z1572⟩,⟨Z2607,(R Z7727 u108 108),Z2607,Z2607⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4794,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z940 u20 20),(R Z5420 u93 93),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1923 u69 69),Z6180,(R Z1923 u69 69),(R Z1923 u69 69)⟩,Z2885⟩,⟨⟨(R u7 Z344 7),(R Z4928 u78 78),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1127 u94 94),(R Z5545 u93 93),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2115 121),(R Z6480 u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 Z3197 126)⟩,⟨⟨Z546,(R Z5017 u78 78),Z546,Z546⟩,⟨Z1355,(R Z5635 u96 96),Z1355,Z1355⟩,⟨Z2417,(R Z7132 u28 28),Z2417,Z2417⟩,Z3503⟩,⟨⟨(R u71 Z745 71),Z5280,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1692 65),(R Z5846 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u99 Z2658 99),(R Z7793 u108 108),(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3880⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4827 u96 96),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z1003 84),(R Z5437 u96 96),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1974,Z6252,Z1974,Z1974⟩,(R u57 Z2945 57)⟩,⟨⟨(R u1 Z405 1),(R Z4946 u78 78),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u71 Z1165 71),(R Z5566 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2183 u108 108),(R Z6560 u28 28),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3319⟩,⟨⟨Z575,(R Z5039 u78 78),Z575,Z575⟩,⟨(R u84 Z1422 84),Z5720,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2463,(R (R Z7253 u28 28) u108 108),Z2463,Z2463⟩,Z3610⟩,⟨⟨Z777,(R Z5311 u127 127),Z777,Z777⟩,⟨Z1746,(R Z5871 u127 127),Z1746,Z1746⟩,(R u100 Z2706 100),(R Z4319 u96 96)⟩⟩,⟨⟨⟨Z289,Z4865,Z289,Z289⟩,⟨(R u84 Z1020 84),Z5479,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u71 Z2019 71),Z6320,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z459,(R (R Z4965 u78 78) u127 127),Z459,Z459⟩,⟨Z1206,(R Z5584 u93 93),Z1206,Z1206⟩,⟨Z2246,Z6668,Z2246,Z2246⟩,Z3357⟩,⟨⟨Z620,Z5203,Z620,Z620⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5760 u127 127),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u57 Z2512 57),(R Z7484 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3760⟩,⟨⟨(R u65 Z840 65),(R Z5345 u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 (R u99 Z1797 99) 100),(R Z6016 u108 108),(R u100 (R u99 Z1797 99) 100),(R u100 (R u99 Z1797 99) 100)⟩,(R u126 Z2807 126),(R Z4645 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4734 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z851 65),(R (R Z5351 u96 96) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 (R u99 Z1848 99) 100),Z6036,(R u100 (R u99 Z1848 99) 100),(R u100 (R u99 Z1848 99) 100)⟩,(R u126 Z2816 126)⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z4870,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,⟨Z1044,(R Z5487 u127 127),Z1044,Z1044⟩,⟨Z2044,Z6344,Z2044,Z2044⟩,(R u57 Z3019 57)⟩,⟨⟨Z480,(R (R Z4971 u78 78) u93 93),Z480,Z480⟩,⟨(R u84 Z1215 84),(R Z5602 u96 96),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2255,(R Z6692 u108 108),Z2255,Z2255⟩,Z3382⟩,⟨⟨(R (R (R Z646 u69 69) u78 78) u93 93),(R Z5221 u127 127),(R (R (R Z646 u69 69) u78 78) u93 93),(R (R (R Z646 u69 69) u78 78) u93 93)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5778 u127 127),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u121 Z2541 121),(R (R Z7593 u28 28) u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3780⟩⟩,⟨⟨⟨Z35,Z4776,Z35,Z35⟩,⟨(R u84 Z904 84),(R Z5396 u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1894,Z6116,Z1894,Z1894⟩,Z2852⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z4891,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1079,(R (R Z5516 u93 93) u96 96),Z1079,Z1079⟩,⟨(R u100 Z2074 100),Z6428,(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨Z522,(R (R Z4988 u78 78) u96 96),Z522,Z522⟩,⟨(R u121 Z1277 121),(R Z5623 u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2391 126),(R Z6880 u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3447⟩,⟨⟨(R u7 Z716 7),(R Z5243 u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),Z5814,(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,⟨Z2613,(R Z7757 u28 28),Z2613,Z2613⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4804,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z947 84),(R Z5425 u93 93),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1937,Z6200,Z1937,Z1937⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨(R u71 Z365 71),(R Z4933 u78 78),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1137 7),(R (R Z5550 u93 93) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2125 121),Z6500,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u126 Z3207 126)⟩,⟨⟨Z553,(R Z5023 u78 78),Z553,Z553⟩,⟨Z1372,(R Z5640 u96 96),Z1372,Z1372⟩,⟨Z2429,Z7143,Z2429,Z2429⟩,Z3522⟩,⟨⟨Z754,(R Z5291 u127 127),Z754,Z754⟩,⟨(R u65 Z1704 65),Z5857,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2671,(R Z7839 u108 108),Z2671,Z2671⟩,Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4833 u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1008 84),(R (R Z5442 u96 96) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1986 7),Z6276,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2954 121)⟩,⟨⟨(R u65 Z424 65),(R (R Z4952 u78 78) u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1174 71),(R Z5573 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2189,Z6584,Z2189,Z2189⟩,Z3324⟩,⟨⟨Z586,(R (R Z5046 u78 78) u127 127),Z586,Z586⟩,⟨(R u84 Z1434 84),Z5741,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2489,(R Z7303 u108 108),Z2489,Z2489⟩,Z3691⟩,⟨⟨Z791,Z5321,Z791,Z791⟩,⟨(R u100 Z1753 100),Z5968,(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2735,(R Z4389 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4738 u78 78) u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z864,Z5376,Z864,Z864⟩,⟨(R u100 Z1857 100),Z6052,(R u100 Z1857 100),(R u100 Z1857 100)⟩,Z2827⟩,⟨⟨(R u7 Z305 7),Z4874,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1050,Z5499,Z1050,Z1050⟩,⟨Z2054,Z6360,Z2054,Z2054⟩,(R u57 Z3029 57)⟩,⟨⟨(R Z487 u78 78),(R (R Z4975 u78 78) u93 93),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u84 Z1227 84),(R Z5611 u96 96),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2310,Z6712,Z2310,Z2310⟩,Z3388⟩,⟨⟨Z653,(R Z5227 u93 93),Z653,Z653⟩,⟨Z1557,(R Z5795 u127 127),Z1557,Z1557⟩,⟨Z2556,(R Z7650 u28 28),Z2556,Z2556⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4784,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z908,Z5403,Z908,Z908⟩,⟨Z1903,Z6136,Z1903,Z1903⟩,(R Z2873 u127 127)⟩,⟨⟨(R u7 Z337 7),Z4899,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1103,(R (R (R Z5520 u93 93) u96 96) u127 127),Z1103,Z1103⟩,⟨(R u57 Z2086 57),Z6444,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z3118 u108 108)⟩,⟨⟨Z535,(R Z5007 u78 78),Z535,Z535⟩,⟨Z1317,(R Z5627 u96 96),Z1317,Z1317⟩,⟨Z2404,(R Z7005 u108 108),Z2404,Z2404⟩,Z3472⟩,⟨⟨(R u7 Z723 7),Z5265,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u30 Z1608 30),Z5829,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2635,Z7774,Z2635,Z2635⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4813 u93 93) u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z969 u67 67),(R Z5429 u93 93),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1954,Z6224,Z1954,Z1954⟩,Z2923⟩,⟨⟨(R u71 Z369 71),(R (R Z4938 u78 78) u93 93),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1145 7),(R Z5557 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2145,(R Z6520 u108 108),Z2145,Z2145⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z564,(R (R Z5028 u78 78) u127 127),Z564,Z564⟩,⟨Z1384,(R (R Z5646 u96 96) u127 127),Z1384,Z1384⟩,⟨(R Z2450 u127 127),(R Z7192 u28 28),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3547⟩,⟨⟨Z765,Z5303,Z765,Z765⟩,⟨Z1729,Z5864,Z1729,Z1729⟩,(R u84 Z2696 84),(R (R Z4069 u78 78) u96 96)⟩⟩,⟨⟨⟨Z247,(R (R Z4837 u96 96) u127 127),Z247,Z247⟩,⟨(R u84 Z1013 84),Z5464,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1997 7),Z6292,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2958 121)⟩,⟨⟨Z440,(R Z4957 u78 78),Z440,Z440⟩,⟨Z1196,(R Z5577 u93 93),Z1196,Z1196⟩,⟨(R Z2213 u35 35),Z6600,(R Z2213 u35 35),(R Z2213 u35 35)⟩,Z3335⟩,⟨⟨(R Z597 u108 108),(R Z5052 u78 78),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u30 Z1452 30),Z5753,(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R Z2502 u108 108),Z7435,(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3708⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R Z5334 u93 93),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1757,Z5984,Z1757,Z1757⟩,(R (R Z2744 u54 54) u61 61),(R Z4437 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4745 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z892 84),Z5382,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1873,Z6068,Z1873,Z1873⟩,Z2833⟩,⟨⟨(R u7 Z316 7),Z4883,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1070 u69 69) u93 93),(R Z5507 u127 127),(R (R Z1070 u69 69) u93 93),(R (R Z1070 u69 69) u93 93)⟩,⟨(R u100 Z2062 100),Z6384,(R u100 Z2062 100),(R u100 Z2062 100)⟩,(R u57 Z3034 57)⟩,⟨⟨(R Z492 u78 78),(R (R Z4980 u78 78) u96 96),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u57 Z1242 57),(R Z5615 u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2344,(R Z6783 u28 28),Z2344,Z2344⟩,Z3422⟩,⟨⟨(R u30 Z660 30),(R Z5233 u93 93),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1566,Z5800,Z1566,Z1566⟩,⟨(R (R Z2582 u54 54) u58 58),Z7697,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3820⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4790,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z932,(R Z5411 u127 127),Z932,Z932⟩,⟨(R Z1920 u69 69),Z6168,(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R Z2877 u127 127)⟩,⟨⟨(R u7 Z341 7),(R Z4922 u78 78),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1123 u94 94),(R (R Z5541 u93 93) u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2099 57),Z6460,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R Z543 u67 67),(R Z5014 u78 78),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R Z1339 u94 94),(R Z5632 u96 96),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2411,(R Z7072 u28 28),Z2411,Z2411⟩,Z3498⟩,⟨⟨(R u71 Z739 71),Z5273,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1659,(R Z5836 u127 127),Z1659,Z1659⟩,⟨(R u99 Z2649 99),Z7788,(R u99 Z2649 99),(R u99 Z2649 99)⟩,Z3866⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4821 u93 93),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u84 Z1000 84),(R Z5434 u96 96),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1971,Z6240,Z1971,Z1971⟩,Z2928⟩,⟨⟨(R u1 Z392 1),(R Z4943 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1158 71),(R Z5562 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6536 u28 28),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R (R Z3315 u96 96) u127 127)⟩,⟨⟨(R Z572 u28 28),(R Z5036 u78 78),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1391,(R (R Z5651 u96 96) u127 127),Z1391,Z1391⟩,⟨Z2454,(R Z7223 u108 108),Z2454,Z2454⟩,Z3572⟩,⟨⟨Z774,Z5307,Z774,Z774⟩,⟨(R u100 Z1740 100),(R Z5868 u127 127),(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R u100 (R u84 Z2702 84) 100),(R Z4261 u96 96)⟩⟩,⟨⟨⟨Z269,Z4862,Z269,Z269⟩,⟨(R u84 Z1017 84),Z5474,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u71 Z2013 71),Z6308,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z2962 121)⟩,⟨⟨Z453,(R Z4961 u78 78),Z453,Z453⟩,⟨(R Z1203 u20 20),(R Z5581 u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2238 u108 108),Z6656,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3351⟩,⟨⟨Z609,(R Z5195 u96 96),Z609,Z609⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5757,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R Z2506 u108 108),Z7456,(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3735⟩,⟨⟨(R u1 Z814 1),(R Z5342 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 (R u99 Z1793 99) 100),Z6000,(R u100 (R u99 Z1793 99) 100),(R u100 (R u99 Z1793 99) 100)⟩,Z2770,(R Z4455 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4749 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z899,(R Z5389 u127 127),Z899,Z899⟩,⟨Z1883,Z6100,Z1883,Z1883⟩,Z2839⟩,⟨⟨(R u71 Z322 71),Z4887,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1075 u69 69) u93 93),(R (R Z5512 u93 93) u96 96),(R (R Z1075 u69 69) u93 93),(R (R Z1075 u69 69) u93 93)⟩,⟨Z2070,Z6404,Z2070,Z2070⟩,(R u121 Z3059 121)⟩,⟨⟨Z515,(R (R Z4984 u78 78) u96 96),Z515,Z515⟩,⟨(R u121 Z1265 121),(R Z5619 u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u126 Z2380 126),(R Z6852 u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3437⟩,⟨⟨Z705,(R Z5239 u96 96),Z705,Z705⟩,⟨Z1574,Z5807,Z1574,Z1574⟩,⟨Z2608,(R Z7728 u108 108),Z2608,Z2608⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4796,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z941 u20 20),(R Z5421 u93 93),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1924,Z6184,Z1924,Z1924⟩,Z2888⟩,⟨⟨(R u71 Z361 71),(R Z4929 u78 78),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1128 u94 94),(R Z5546 u93 93),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2117 121),Z6484,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z3198 126)⟩,⟨⟨Z547,(R Z5018 u78 78),Z547,Z547⟩,⟨Z1358,(R Z5636 u96 96),Z1358,Z1358⟩,⟨Z2418,(R (R Z7133 u28 28) u108 108),Z2418,Z2418⟩,Z3505⟩,⟨⟨(R u71 Z746 71),Z5281,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1694 65),Z5847,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2661,(R Z7812 u108 108),Z2661,Z2661⟩,Z3881⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R Z4828 u96 96),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z1004 84),(R Z5438 u96 96),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1975,(R Z6256 u28 28),Z1975,Z1975⟩,(R u57 Z2947 57)⟩,⟨⟨(R u65 Z415 65),(R Z4947 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1167 71),(R Z5567 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2185 u108 108),(R Z6564 u28 28),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3320⟩,⟨⟨Z577,(R Z5040 u78 78),Z577,Z577⟩,⟨Z1423,Z5722,Z1423,Z1423⟩,⟨Z2472,(R Z7255 u28 28),Z2472,Z2472⟩,Z3613⟩,⟨⟨Z779,(R Z5312 u127 127),Z779,Z779⟩,⟨(R u100 Z1749 100),(R Z5872 u127 127),(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R u100 (R u84 Z2708 84) 100),(R Z4367 u127 127)⟩⟩,⟨⟨⟨Z292,Z4866,Z292,Z292⟩,⟨(R u84 Z1021 84),(R Z5480 u127 127),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6328,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z461,(R (R (R Z4966 u78 78) u93 93) u96 96),Z461,Z461⟩,⟨(R Z1207 u20 20),(R (R Z5585 u93 93) u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2248,Z6672,Z2248,Z2248⟩,Z3372⟩,⟨⟨Z621,Z5205,Z621,Z621⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5761,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u57 Z2518 57),(R Z7535 u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3762⟩,⟨⟨(R u65 Z843 65),(R Z5346 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 (R u99 Z1799 99) 100),Z6020,(R u100 (R u99 Z1799 99) 100),(R u100 (R u99 Z1799 99) 100)⟩,(R u126 Z2809 126),Z4693⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4735 u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z854 65),Z5368,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 (R u99 Z1850 99) 100),Z6040,(R u100 (R u99 Z1850 99) 100),(R u100 (R u99 Z1850 99) 100)⟩,(R u126 Z2818 126)⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4871,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨Z1046,(R Z5493 u127 127),Z1046,Z1046⟩,⟨Z2050,Z6348,Z2050,Z2050⟩,(R u57 Z3020 57)⟩,⟨⟨Z481,(R (R Z4972 u78 78) u93 93),Z481,Z481⟩,⟨(R u84 Z1220 84),(R (R Z5607 u96 96) u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2258,(R Z6700 u108 108),Z2258,Z2258⟩,Z3384⟩,⟨⟨(R (R (R Z649 u69 69) u78 78) u93 93),(R (R Z5222 u93 93) u96 96),(R (R (R Z649 u69 69) u78 78) u93 93),(R (R (R Z649 u69 69) u78 78) u93 93)⟩,⟨Z1553,(R Z5782 u127 127),Z1553,Z1553⟩,⟨(R u121 Z2542 121),Z7604,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4777,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z905 84),Z5397,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1895,Z6120,Z1895,Z1895⟩,Z2858⟩,⟨⟨Z334,Z4894,Z334,Z334⟩,⟨Z1082,(R (R Z5517 u93 93) u96 96),Z1082,Z1082⟩,⟨(R u100 Z2075 100),Z6432,(R u100 Z2075 100),(R u100 Z2075 100)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨Z523,(R (R Z4989 u78 78) u96 96),Z523,Z523⟩,⟨Z1288,(R (R Z5624 u96 96) u127 127),Z1288,Z1288⟩,⟨(R Z2396 u78 78),(R Z6897 u108 108),(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3469⟩,⟨⟨(R u7 Z719 7),(R Z5244 u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),Z5819,(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,⟨Z2620,(R (R Z7764 u28 28) u108 108),Z2620,Z2620⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4809,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z948 84),(R Z5426 u93 93),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6212,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z2910⟩,⟨⟨(R u71 Z366 71),(R Z4934 u78 78),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1139 7),(R Z5551 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2126 121),Z6504,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 (R Z3210 u94 94) 126)⟩,⟨⟨Z555,(R Z5024 u78 78),Z555,Z555⟩,⟨Z1373,(R (R Z5642 u96 96) u127 127),Z1373,Z1373⟩,⟨Z2432,Z7144,Z2432,Z2432⟩,Z3524⟩,⟨⟨Z758,Z5292,Z758,Z758⟩,⟨Z1712,(R Z5859 u127 127),Z1712,Z1712⟩,⟨Z2677,(R Z7844 u108 108),Z2677,Z2677⟩,(R Z4057 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4834 u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1010 84),Z5456,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1987 7),(R Z6280 u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u65 Z427 65),(R (R Z4953 u78 78) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1175 71),(R Z5574 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2196,(R Z6588 u108 108),Z2196,Z2196⟩,Z3325⟩,⟨⟨Z589,(R Z5047 u78 78),Z589,Z589⟩,⟨(R u84 Z1435 84),Z5744,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2495,(R Z7393 u108 108),Z2495,Z2495⟩,Z3694⟩,⟨⟨Z802,(R (R Z5327 u93 93) u96 96),Z802,Z802⟩,⟨(R u100 Z1754 100),Z5972,(R u100 Z1754 100),(R u100 Z1754 100)⟩,Z2738,(R Z4405 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4740 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z885 u20 20),Z5377,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u100 Z1860 100),Z6056,(R u100 Z1860 100),(R u100 Z1860 100)⟩,Z2828⟩,⟨⟨(R u7 Z311 7),(R Z4875 u127 127),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1053,(R Z5502 u127 127),Z1053,Z1053⟩,⟨(R Z2055 u36 36),(R Z6364 u28 28),(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u57 Z3030 57)⟩,⟨⟨(R Z488 u78 78),(R (R Z4976 u78 78) u93 93),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R Z1232 u96 96),(R Z5612 u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6744 u108 108),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3390⟩,⟨⟨Z654,(R Z5229 u93 93),Z654,Z654⟩,⟨Z1560,Z5796,Z1560,Z1560⟩,⟨Z2560,Z7659,Z2560,Z2560⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4785 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z909,Z5405,Z909,Z909⟩,⟨Z1905,Z6148,Z1905,Z1905⟩,Z2874⟩,⟨⟨(R u7 Z338 7),(R Z4900 u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1105,(R Z5534 u93 93),Z1105,Z1105⟩,⟨(R u57 Z2089 57),Z6448,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3119⟩,⟨⟨Z538,(R Z5009 u78 78),Z538,Z538⟩,⟨Z1328,(R Z5628 u96 96),Z1328,Z1328⟩,⟨Z2407,(R Z7032 u108 108),Z2407,Z2407⟩,Z3488⟩,⟨⟨(R u7 Z725 7),Z5266,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u30 Z1609 30),(R Z5831 u127 127),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R Z2637 u35 35),Z7775,(R Z2637 u35 35),(R Z2637 u35 35)⟩,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4816 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z997 84),(R (R Z5430 u93 93) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1957,Z6228,Z1957,Z1957⟩,Z2925⟩,⟨⟨(R u71 Z370 71),(R (R Z4939 u78 78) u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1146 7),(R (R Z5558 u93 93) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2151,Z6524,Z2151,Z2151⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R Z569 u28 28),(R Z5029 u78 78),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1388,(R Z5647 u96 96),Z1388,Z1388⟩,⟨(R Z2451 u127 127),(R Z7198 u108 108),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3548⟩,⟨⟨Z769,Z5304,Z769,Z769⟩,⟨Z1731,(R Z5865 u127 127),Z1731,Z1731⟩,(R u100 Z2698 100),(R Z4099 u78 78)⟩⟩,⟨⟨⟨Z259,Z4849,Z259,Z259⟩,⟨(R u84 Z1014 84),Z5469,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u71 Z2007 71),Z6296,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z2959 121)⟩,⟨⟨Z441,(R Z4958 u78 78),Z441,Z441⟩,⟨Z1197,(R Z5578 u93 93),Z1197,Z1197⟩,⟨(R Z2214 u35 35),Z6608,(R Z2214 u35 35),(R Z2214 u35 35)⟩,Z3337⟩,⟨⟨(R Z598 u108 108),(R (R Z5053 u78 78) u127 127),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u30 Z1455 30),Z5754,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R Z2503 u108 108),Z7443,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3713⟩,⟨⟨(R Z809 u96 96),(R Z5335 u93 93),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1758,Z5988,Z1758,Z1758⟩,Z2761,(R Z4449 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4746 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z894 84),Z5383,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1874,Z6080,Z1874,Z1874⟩,Z2836⟩,⟨⟨(R u7 Z317 7),Z4884,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1072 u69 69),(R Z5508 u127 127),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u100 Z2067 100),Z6392,(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u121 Z3046 121)⟩,⟨⟨Z493,(R (R Z4981 u78 78) u96 96),Z493,Z493⟩,⟨(R u57 Z1248 57),(R (R Z5616 u96 96) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2346,(R Z6789 u108 108),Z2346,Z2346⟩,Z3425⟩,⟨⟨Z663,(R (R Z5234 u93 93) u127 127),Z663,Z663⟩,⟨Z1569,(R Z5801 u127 127),Z1569,Z1569⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7701 u108 108),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4792,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z935,(R Z5416 u127 127),Z935,Z935⟩,⟨(R Z1921 u69 69),Z6172,(R Z1921 u69 69),(R Z1921 u69 69)⟩,Z2878⟩,⟨⟨(R u7 Z342 7),(R (R Z4923 u78 78) u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1124 u94 94),(R Z5542 u93 93),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2102 57),Z6472,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R Z544 u67 67),(R Z5015 u78 78),(R Z544 u67 67),(R Z544 u67 67)⟩,⟨(R Z1340 u94 94),(R Z5633 u96 96),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2413,(R Z7078 u108 108),Z2413,Z2413⟩,Z3500⟩,⟨⟨(R u71 Z740 71),Z5275,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1666 1),(R Z5837 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u99 Z2651 99),(R Z7791 u108 108),(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3868⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4822 u93 93),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z1001 84),(R Z5435 u96 96),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1972,Z6244,Z1972,Z1972⟩,Z2929⟩,⟨⟨(R u1 Z398 1),(R Z4944 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1161 71),(R Z5563 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2171,(R Z6548 u28 28),Z2171,Z2171⟩,Z3317⟩,⟨⟨Z573,(R Z5037 u78 78),Z573,Z573⟩,⟨Z1392,(R (R Z5652 u96 96) u127 127),Z1392,Z1392⟩,⟨Z2459,(R Z7244 u108 108),Z2459,Z2459⟩,Z3579⟩,⟨⟨Z775,Z5308,Z775,Z775⟩,⟨(R u100 Z1741 100),Z5869,(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R u100 Z2704 100),(R Z4263 u96 96)⟩⟩,⟨⟨⟨Z270,Z4863,Z270,Z270⟩,⟨(R u84 Z1018 84),Z5476,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z6312 u28 28),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,(R u121 Z2963 121)⟩,⟨⟨Z456,(R Z4962 u78 78),Z456,Z456⟩,⟨(R Z1204 u20 20),(R Z5582 u93 93),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2243,(R Z6660 u108 108),Z2243,Z2243⟩,Z3352⟩,⟨⟨Z615,Z5199,Z615,Z615⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5758,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2507,(R Z7457 u108 108),Z2507,Z2507⟩,Z3754⟩,⟨⟨(R u1 Z817 1),(R Z5343 u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 (R u99 Z1794 99) 100),Z6008,(R u100 (R u99 Z1794 99) 100),(R u100 (R u99 Z1794 99) 100)⟩,(R u126 Z2803 126),(R (R Z4467 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4750 u78 78) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z901 84),Z5390,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1885,Z6104,Z1885,Z1885⟩,Z2848⟩,⟨⟨(R u71 Z330 71),(R Z4888 u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1076,(R (R Z5513 u93 93) u96 96),Z1076,Z1076⟩,⟨Z2071,Z6408,Z2071,Z2071⟩,(R u121 Z3060 121)⟩,⟨⟨Z517,(R (R Z4985 u78 78) u96 96),Z517,Z517⟩,⟨(R u121 Z1270 121),(R Z5620 u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u126 Z2382 126),Z6855,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3441⟩,⟨⟨(R u7 Z707 7),(R Z5240 u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1577,(R Z5810 u127 127),Z1577,Z1577⟩,⟨Z2610,(R Z7729 u108 108),Z2610,Z2610⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4799 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z942 u20 20),(R Z5422 u93 93),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1925,Z6188,Z1925,Z1925⟩,Z2897⟩,⟨⟨(R u71 Z362 71),(R Z4930 u78 78),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1129,(R Z5547 u93 93),Z1129,Z1129⟩,⟨(R u121 Z2119 121),Z6488,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 Z3200 126)⟩,⟨⟨Z548,(R Z5019 u78 78),Z548,Z548⟩,⟨(R Z1363 u28 28),(R (R Z5637 u96 96) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2425,(R Z7134 u28 28),Z2425,Z2425⟩,Z3517⟩,⟨⟨(R u71 Z748 71),Z5282,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5853,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2666,(R Z7813 u108 108),Z2666,Z2666⟩,Z3882⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4829 u96 96),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1005 84),(R Z5439 u96 96),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1976,Z6260,Z1976,Z1976⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u65 Z418 65),(R Z4948 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1169 71),(R Z5568 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2186 u108 108),(R Z6568 u28 28),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3321⟩,⟨⟨Z578,(R (R Z5041 u78 78) u127 127),Z578,Z578⟩,⟨(R u84 Z1428 84),(R Z5731 u127 127),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7261 u108 108),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3663⟩,⟨⟨Z780,(R Z5314 u96 96),Z780,Z780⟩,⟨(R u100 Z1750 100),Z5956,(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u100 Z2709 100),(R (R Z4369 u93 93) u96 96)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u78 78),(R Z4867 u127 127),(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,⟨(R u84 Z1022 84),Z5481,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6332,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z469,(R (R Z4968 u78 78) u93 93),Z469,Z469⟩,⟨(R Z1208 u20 20),(R (R Z5586 u93 93) u127 127),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2249,Z6680,Z2249,Z2249⟩,Z3375⟩,⟨⟨Z623,(R Z5207 u127 127),Z623,Z623⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5768,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u57 Z2524 57),Z7538,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3763⟩,⟨⟨(R u65 Z845 65),(R Z5347 u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u99 Z1803 99),Z6024,(R u99 Z1803 99),(R u99 Z1803 99)⟩,(R u126 Z2812 126),Z4709⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4736 u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z856 65),Z5370,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 (R u99 Z1851 99) 100),Z6044,(R u100 (R u99 Z1851 99) 100),(R u100 (R u99 Z1851 99) 100)⟩,Z2825⟩,⟨⟨(R u7 Z303 7),Z4872,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1047,Z5496,Z1047,Z1047⟩,⟨(R Z2052 u36 36),Z6352,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u57 Z3021 57)⟩,⟨⟨Z482,(R (R Z4973 u78 78) u93 93),Z482,Z482⟩,⟨(R u84 Z1221 84),(R Z5608 u96 96),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2261,Z6704,Z2261,Z2261⟩,Z3385⟩,⟨⟨(R (R (R Z650 u69 69) u78 78) u93 93),(R Z5224 u93 93),(R (R (R Z650 u69 69) u78 78) u93 93),(R (R (R Z650 u69 69) u78 78) u93 93)⟩,⟨Z1554,Z5786,Z1554,Z1554⟩,⟨(R u121 Z2544 121),(R Z7628 u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4780,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z906 84),Z5398,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1897,Z6124,Z1897,Z1897⟩,Z2863⟩,⟨⟨(R u7 Z335 7),Z4895,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1088,(R (R Z5518 u93 93) u96 96),Z1088,Z1088⟩,⟨Z2080,(R Z6436 u108 108),Z2080,Z2080⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨Z529,(R (R (R Z4990 u78 78) u96 96) u127 127),Z529,Z529⟩,⟨(R u30 Z1305 30),(R Z5625 u96 96),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2401,(R Z6928 u108 108),Z2401,Z2401⟩,Z3470⟩,⟨⟨(R u7 Z720 7),(R (R Z5246 u96 96) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),(R Z5822 u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨Z2626,(R Z7768 u28 28),Z2626,Z2626⟩,Z3859⟩⟩,⟨⟨⟨Z87,Z4811,Z87,Z87⟩,⟨(R u84 Z950 84),(R Z5427 u93 93),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1951,Z6216,Z1951,Z1951⟩,Z2914⟩,⟨⟨(R u71 Z367 71),(R Z4935 u78 78),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1141 7),(R Z5552 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2128 121),Z6512,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3231⟩,⟨⟨Z557,(R Z5025 u78 78),Z557,Z557⟩,⟨Z1377,(R Z5643 u96 96),Z1377,Z1377⟩,⟨Z2434,Z7166,Z2434,Z2434⟩,Z3545⟩,⟨⟨Z759,Z5298,Z759,Z759⟩,⟨Z1718,(R Z5861 u127 127),Z1718,Z1718⟩,⟨Z2693,(R Z7845 u108 108),Z2693,Z2693⟩,(R (R Z4065 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4835 u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1011 84),Z5459,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u7 Z1992 7),Z6284,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u65 Z428 65),(R Z4955 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1177,(R Z5575 u93 93),Z1177,Z1177⟩,⟨(R Z2210 u35 35),Z6592,(R Z2210 u35 35),(R Z2210 u35 35)⟩,Z3326⟩,⟨⟨(R Z594 u108 108),(R Z5048 u78 78),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R Z1443 u96 96),Z5745,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2500,(R Z7407 u108 108),Z2500,Z2500⟩,Z3696⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z5331 u93 93),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1755,Z5976,Z1755,Z1755⟩,(R (R Z2740 u54 54) u61 61),(R Z4407 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4741 u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z886 u20 20),Z5379,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R (R u100 Z1870 100) u108 108),Z6060,(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,Z2829⟩,⟨⟨(R u7 Z314 7),Z4876,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1056,Z5503,Z1056,Z1056⟩,⟨Z2059,Z6368,Z2059,Z2059⟩,(R u57 Z3031 57)⟩,⟨⟨(R Z489 u78 78),(R (R Z4977 u78 78) u93 93),(R Z489 u78 78),(R Z489 u78 78)⟩,⟨Z1235,(R Z5613 u96 96),Z1235,Z1235⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6754 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3413⟩,⟨⟨(R u30 Z655 30),(R Z5231 u93 93),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1564,Z5798,Z1564,Z1564⟩,⟨Z2576,(R Z7683 u108 108),Z2576,Z2576⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4786 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z910,(R Z5407 u127 127),Z910,Z910⟩,⟨Z1914,Z6152,Z1914,Z1914⟩,(R Z2875 u127 127)⟩,⟨⟨(R u7 Z339 7),Z4901,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1108,(R Z5537 u93 93),Z1108,Z1108⟩,⟨(R u57 Z2095 57),Z6452,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z3121 u108 108)⟩,⟨⟨(R Z540 u67 67),(R (R Z5011 u78 78) u127 127),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨(R Z1336 u94 94),(R Z5629 u96 96),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2408,(R Z7049 u108 108),Z2408,Z2408⟩,Z3489⟩,⟨⟨(R u71 Z733 71),Z5268,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1614,Z5832,Z1614,Z1614⟩,⟨(R u99 Z2645 99),(R Z7783 u108 108),(R u99 Z2645 99),(R u99 Z2645 99)⟩,Z3863⟩⟩,⟨⟨⟨Z141,(R Z4817 u93 93),Z141,Z141⟩,⟨(R u84 Z998 84),(R Z5432 u96 96),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1959,Z6232,Z1959,Z1959⟩,Z2926⟩,⟨⟨Z387,(R Z4941 u78 78),Z387,Z387⟩,⟨(R u7 Z1148 7),(R Z5559 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6528,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u126 Z3302 126)⟩,⟨⟨(R Z570 u28 28),(R Z5031 u78 78),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1389,(R Z5648 u96 96),Z1389,Z1389⟩,⟨(R Z2452 u127 127),Z7201,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3550⟩,⟨⟨Z770,Z5305,Z770,Z770⟩,⟨Z1732,Z5866,Z1732,Z1732⟩,(R u84 Z2699 84),(R Z4103 u78 78)⟩⟩,⟨⟨⟨Z267,Z4859,Z267,Z267⟩,⟨(R u84 Z1015 84),Z5471,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z6300,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,(R u121 Z2960 121)⟩,⟨⟨Z447,(R Z4959 u78 78),Z447,Z447⟩,⟨Z1198,(R Z5579 u93 93),Z1198,Z1198⟩,⟨(R u99 Z2233 99),Z6620,(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3339⟩,⟨⟨Z599,(R Z5054 u78 78),Z599,Z599⟩,⟨Z1461,Z5755,Z1461,Z1461⟩,⟨Z2504,(R Z7444 u28 28),Z2504,Z2504⟩,Z3716⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z5337 u93 93),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1763,(R Z5992 u28 28),Z1763,Z1763⟩,Z2766,(R Z4451 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4747 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z895,Z5385,Z895,Z895⟩,⟨Z1876,Z6084,Z1876,Z1876⟩,Z2837⟩,⟨⟨(R u71 Z320 71),Z4885,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1073 u69 69) u93 93),(R (R Z5510 u93 93) u96 96),(R (R Z1073 u69 69) u93 93),(R (R Z1073 u69 69) u93 93)⟩,⟨(R u100 Z2068 100),Z6396,(R u100 Z2068 100),(R u100 Z2068 100)⟩,(R u121 Z3047 121)⟩,⟨⟨Z503,(R (R Z4982 u78 78) u96 96),Z503,Z503⟩,⟨(R u57 Z1250 57),(R Z5617 u96 96),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2347,(R Z6839 u28 28),Z2347,Z2347⟩,Z3427⟩,⟨⟨(R u30 Z664 30),(R Z5237 u96 96),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1571,Z5802,Z1571,Z1571⟩,⟨Z2596,(R Z7723 u108 108),Z2596,Z2596⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4793,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z938 u20 20),(R (R Z5418 u93 93) u96 96),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1922 u69 69),Z6176,(R Z1922 u69 69),(R Z1922 u69 69)⟩,Z2884⟩,⟨⟨(R u7 Z343 7),(R (R Z4924 u78 78) u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1126 u94 94),(R Z5543 u93 93),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2112 121),Z6476,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u126 Z3195 126)⟩,⟨⟨(R Z545 u67 67),(R Z5016 u78 78),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1341,(R Z5634 u96 96),Z1341,Z1341⟩,⟨Z2415,Z7119,Z2415,Z2415⟩,Z3501⟩,⟨⟨(R u71 Z742 71),Z5278,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5842 u127 127),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u99 Z2656 99),(R Z7792 u108 108),(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3875⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z4825 u93 93) u127 127),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z1002 84),(R Z5436 u96 96),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1973,Z6248,Z1973,Z1973⟩,Z2930⟩,⟨⟨(R u1 Z404 1),(R Z4945 u78 78),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u71 Z1163 71),(R (R Z5565 u93 93) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2180,(R Z6552 u28 28),Z2180,Z2180⟩,Z3318⟩,⟨⟨Z574,(R Z5038 u78 78),Z574,Z574⟩,⟨Z1393,Z5708,Z1393,Z1393⟩,⟨Z2461,(R Z7248 u28 28),Z2461,Z2461⟩,Z3609⟩,⟨⟨Z776,(R Z5309 u127 127),Z776,Z776⟩,⟨Z1744,(R Z5870 u127 127),Z1744,Z1744⟩,(R u84 Z2705 84),(R Z4313 u93 93)⟩⟩,⟨⟨⟨Z285,Z4864,Z285,Z285⟩,⟨(R u84 Z1019 84),Z5477,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u71 Z2018 71),Z6316,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2964 121)⟩,⟨⟨Z458,(R Z4963 u78 78),Z458,Z458⟩,⟨(R Z1205 u20 20),(R (R Z5583 u93 93) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2245,Z6664,Z2245,Z2245⟩,Z3353⟩,⟨⟨Z618,Z5201,Z618,Z618⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5759,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u57 Z2509 57),Z7458,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3756⟩,⟨⟨(R u1 Z823 1),(R Z5344 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 (R u99 Z1796 99) 100),Z6012,(R u100 (R u99 Z1796 99) 100),(R u100 (R u99 Z1796 99) 100)⟩,(R u126 Z2806 126),Z4633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4771 u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z902 84),Z5392,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1888,Z6108,Z1888,Z1888⟩,Z2850⟩,⟨⟨(R u71 Z331 71),Z4889,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1077,(R (R Z5514 u93 93) u96 96),Z1077,Z1077⟩,⟨Z2072,(R Z6412 u28 28),Z2072,Z2072⟩,(R Z3069 u127 127)⟩,⟨⟨Z518,(R (R Z4986 u78 78) u96 96),Z518,Z518⟩,⟨(R u121 Z1271 121),(R Z5621 u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u126 Z2386 126),(R Z6878 u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3443⟩,⟨⟨(R u7 Z710 7),(R Z5241 u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1578,Z5811,Z1578,Z1578⟩,⟨Z2611,(R (R Z7737 u28 28) u108 108),Z2611,Z2611⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4800 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z943,(R Z5423 u93 93),Z943,Z943⟩,⟨Z1928,Z6192,Z1928,Z1928⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨(R u71 Z363 71),(R Z4931 u78 78),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1132 7),(R Z5548 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2121 121),Z6492,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u126 Z3201 126)⟩,⟨⟨Z550,(R (R Z5020 u78 78) u127 127),Z550,Z550⟩,⟨(R Z1364 u28 28),(R Z5638 u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2427,(R Z7135 u28 28),Z2427,Z2427⟩,Z3519⟩,⟨⟨(R u71 Z749 71),Z5288,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5854,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2667,(R Z7814 u108 108),Z2667,Z2667⟩,Z3883⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R Z4830 u96 96),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u84 Z1006 84),(R Z5440 u96 96),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1977,Z6264,Z1977,Z1977⟩,(R u121 Z2950 121)⟩,⟨⟨(R u65 Z421 65),(R Z4949 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1171 71),(R (R Z5571 u93 93) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2187,Z6572,Z2187,Z2187⟩,Z3322⟩,⟨⟨Z580,(R Z5042 u78 78),Z580,Z580⟩,⟨(R u84 Z1429 84),Z5738,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7286,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3672⟩,⟨⟨Z782,Z5317,Z782,Z782⟩,⟨(R u100 Z1751 100),Z5960,(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R u100 (R u84 Z2711 84) 100),(R (R Z4371 u93 93) u96 96)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),Z4868,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,⟨Z1023,Z5483,Z1023,Z1023⟩,⟨(R u71 Z2023 71),(R Z6336 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z470,(R (R Z4969 u78 78) u93 93),Z470,Z470⟩,⟨(R u84 Z1209 84),(R Z5599 u96 96),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2252,Z6684,Z2252,Z2252⟩,Z3376⟩,⟨⟨Z625,(R Z5209 u96 96),Z625,Z625⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5769,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u121 Z2535 121),(R Z7562 u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3776⟩,⟨⟨(R u65 Z847 65),(R Z5348 u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z6028,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,(R u126 Z2813 126),(R Z4719 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31879 ok31879)
