import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s39306 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3539325) (lf 1044936278686892054) (lf 155653)) (node (lf 56628540137507) (lf 8265105198911463276568) (lf 56628540137507) (lf 56628540137507)) (node (lf 14966972615) (lf 1053942375476953142) (lf 14966972615) (lf 14966972615)) (node (lf 140203907735783) (lf 9150666042126304673878) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1269899) (lf 16107266160) (lf 122056528871456) (lf 1269899)) (node (lf 131953275027600) (lf 15033172032) (lf 131953275027600) (lf 131953275027600)) (node (lf 118211594469526) (lf 1035944469373550650) (lf 118211594469526) (lf 118211594469526)) (node (lf 8121147447) (lf 13288562758) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182981044251920580612) (lf 131948912050187) (lf 104465416306736) (lf 10182981044251920580612)) (node (lf 96114251522628260181950494) (lf 139653412798566) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15101198496) (lf 1117012562409111616) (lf 15101198496) (lf 15101198496)) (node (lf 3227927) (lf 127552476479496) (lf 3227927) (lf 3227927))) (node (node (lf 156132798840852) (lf 1144046256076603504) (lf 122059079008326) (lf 156132798840852)) (node (lf 44535120453701) (lf 963886874261880876) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129454243913) (lf 1117019159478976584) (lf 62129454243913) (lf 62129454243913)) (node (lf 3473749) (lf 127552744914956) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1204363) (lf 10201686040) (lf 7453205266386399789082) (lf 1204363)) (node (lf 90067113590792198824411146) (lf 9150638986443679940632) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 123709085556881) (lf 9371909859828724056118) (lf 123709085556881) (lf 123709085556881)) (node (lf 9372026984762097385646) (lf 9372063002007264231514) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1302673) (lf 119852807585803) (lf 107763145932836) (lf 1302673)) (node (lf 12013838485) (lf 16643981384) (lf 12013838485) (lf 12013838485)) (node (lf 122060489179290) (lf 1144034160575987770) (lf 122060489179290) (lf 122060489179290)) (node (lf 16712007864) (lf 6124994647185017716744) (lf 16712007864) (lf 16712007864))) (node (node (lf 84023517546408279781031942) (lf 139647305891912) (lf 891820490707484740) (lf 84023517546408279781031942)) (node (lf 13356277955) (lf 1035927976698888236) (lf 13356277955) (lf 13356277955)) (node (lf 1876069) (lf 1117021358502264896) (lf 1876069) (lf 1876069)) (node (lf 3227943) (lf 828747003226963980) (lf 3227943) (lf 3227943))) (node (node (lf 10671579287) (lf 136349643374616) (lf 10671579287) (lf 10671579287)) (node (lf 120410416455883) (lf 1026940568519524396) (lf 120410416455883) (lf 120410416455883)) (node (lf 1925227) (lf 9150566957436944203852) (lf 1925227) (lf 1925227)) (node (lf 3408225) (lf 6493974571253223391252) (lf 3408225) (lf 3408225)))) (node (node (node (lf 10000375941) (lf 1116976279800709144) (lf 108861986488346) (lf 10000375941)) (node (lf 11068532859376786292748) (lf 16643981356) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14698586323) (lf 9372062982216054931510) (lf 14698586323) (lf 14698586323)) (node (lf 132507192074417) (lf 9150666053121420951658) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3288473613) (lf 139647305891884) (lf 104464745218086) (lf 3288473613)) (node (lf 105015777091751) (lf 128657088397396) (lf 105015777091751) (lf 105015777091751)) (node (lf 123710025195727) (lf 1117024657037197370) (lf 123710025195727) (lf 123710025195727)) (node (lf 17114710206) (lf 828752500516749320) (lf 17114710206) (lf 17114710206))) (node (node (lf 18143619751945) (lf 1080981567373705302) (lf 1071984267011932264) (lf 18143619751945)) (node (lf 55531042086981) (lf 4832362540) (lf 55531042086981) (lf 55531042086981)) (node (lf 1044961022799544484) (lf 1035944469373550664) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3473719) (lf 90169349013516) (lf 3473719) (lf 3473719))) (node (node (lf 123705863905425) (lf 9150404799263056248856) (lf 123705863905425) (lf 123705863905425)) (node (lf 44535388872717) (lf 1117019159478976556) (lf 44535388872717) (lf 44535388872717)) (node (lf 130857656139978) (lf 8486466160781729382484) (lf 130857656139978) (lf 130857656139978)) (node (lf 3457387) (lf 12349243412) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1122313) (lf 14362402902) (lf 7305766425083811184672) (lf 1122313)) (node (lf 11745452199) (lf 13690830906) (lf 11745452199) (lf 11745452199)) (node (lf 14295908500) (lf 125351037042746) (lf 14295908500) (lf 14295908500)) (node (lf 1007715) (lf 792721503602212896) (lf 1007715) (lf 1007715))) (node (node (lf 7674638256168252833928) (lf 126453166161978) (lf 7231979454286396899370) (lf 7674638256168252833928)) (node (lf 136351858475160) (lf 131956025983066) (lf 136351858475160) (lf 136351858475160)) (node (lf 9371954918371161194654) (lf 1117004865827602496) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3211529) (lf 7674701293364533772296) (lf 3211529) (lf 3211529))) (node (node (lf 828750302635278472) (lf 1144039658134208523) (lf 8781695118660283990078) (lf 828750302635278472)) (node (lf 1026937276964839556) (lf 123151745351724) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 131407277777063) (lf 1053962166686400584) (lf 131407277777063) (lf 131407277777063)) (node (lf 3522881) (lf 12349177868) (lf 3522881) (lf 3522881))) (node (node (lf 15235063971) (lf 981868287690866712) (lf 15235063971) (lf 15235063971)) (node (lf 5436465223) (lf 1116992771199549494) (lf 5436465223) (lf 5436465223)) (node (lf 62129856929895) (lf 9371999948313946046548) (lf 62129856929895) (lf 62129856929895)) (node (lf 3252619) (lf 828750302432985110) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 286731) (lf 3441023) (lf 108861718052886) (lf 286731)) (node (lf 100617059360931) (lf 9150566928849641881624) (lf 100617059360931) (lf 100617059360931)) (node (lf 53331750412361) (lf 8486421108292781178934) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203907735727) (lf 8855446081551400173658) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 42334217707533) (lf 16644137080) (lf 7010528450110397169700) (lf 42334217707533)) (node (lf 3959873587) (lf 16107044928) (lf 3959873587) (lf 3959873587)) (node (lf 52232909905947) (lf 1144030862041055290) (lf 52232909905947) (lf 52232909905947)) (node (lf 7986798679) (lf 5682227753418909384712) (lf 7986798679) (lf 7986798679))) (node (node (lf 10268876933) (lf 112159514787912) (lf 8560181059691454447664) (lf 10268876933)) (node (lf 139650796011694) (lf 136355548954736) (lf 139650796011694) (lf 139650796011694)) (node (lf 7181492323) (lf 1080987063388209216) (lf 7181492323) (lf 7181492323)) (node (lf 3424537) (lf 7010429357724455305228) (lf 3424537) (lf 3424537))) (node (node (lf 2214846487) (lf 10201022488) (lf 127556905664586) (lf 2214846487)) (node (lf 44535120453641) (lf 1053958868151468076) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500738633) (lf 1144042956669141064) (lf 66527500738633) (lf 66527500738633)) (node (lf 3408215) (lf 828744804740546580) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1597587) (lf 918817895927611416) (lf 7010528444612839030810) (lf 1597587)) (node (lf 95668988559498) (lf 475180) (lf 95668988559498) (lf 95668988559498)) (node (lf 1008921229322190992) (lf 9371927874227233570870) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 62129856913489) (lf 9150639026026098540640) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1433739) (lf 125353654517804) (lf 127554355527716) (lf 1433739)) (node (lf 1351829) (lf 123158993305676) (lf 1351829) (lf 1351829)) (node (lf 53332690034775) (lf 1035953265466703930) (lf 53332690034775) (lf 53332690034775)) (node (lf 1007675) (lf 8191029983444245594120) (lf 1007675) (lf 1007675))) (node (node (lf 100615985488019) (lf 1053954472319729740) (lf 936857586492899398) (lf 100615985488019)) (node (lf 13624729795) (lf 4295442476) (lf 13624729795) (lf 13624729795)) (node (lf 59930430971973) (lf 981896874993221704) (lf 59930430971973) (lf 59930430971973)) (node (lf 3195179) (lf 7674539165976971395084) (lf 3195179) (lf 3195179))) (node (node (lf 14966579351) (lf 918817891967926296) (lf 14966579351) (lf 14966579351)) (node (lf 129207314784459) (lf 1117012562409111596) (lf 129207314784459) (lf 129207314784459)) (node (lf 59930565173291) (lf 8634103159368411021388) (lf 59930565173291) (lf 59930565173291)) (node (lf 3375461) (lf 7305631310497920057364) (lf 3375461) (lf 3375461)))) (node (node (node (lf 13221666949) (lf 12214919222) (lf 6494019613846566944800) (lf 13221666949)) (node (lf 3288719399) (lf 12214403126) (lf 3288719399) (lf 3288719399)) (node (lf 14430134467) (lf 117653516058682) (lf 14430134467) (lf 14430134467)) (node (lf 132507124957360) (lf 9127813128) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 5436088337) (lf 1008906381418037302) (lf 108862791794726) (lf 5436088337)) (node (lf 105015642841239) (lf 119861129461846) (lf 105015642841239) (lf 105015642841239)) (node (lf 123710025162911) (lf 116553870278720) (lf 123710025162911) (lf 123710025162911)) (node (lf 3162371) (lf 6494019600652427411464) (lf 3162371) (lf 3162371))) (node (node (lf 101715094462613) (lf 1053962168632688730) (lf 7674737351848366751806) (lf 101715094462613)) (node (lf 117111747289283) (lf 119852807749676) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029942616135) (lf 1144030862041055304) (lf 61029942616135) (lf 61029942616135)) (node (lf 3440955) (lf 7010528436916257636364) (lf 3440955) (lf 3440955))) (node (node (lf 123156108132496) (lf 981868287690752024) (lf 123156108132496) (lf 123156108132496)) (node (lf 12249124496039062568972) (lf 1117024657037197356) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1071985919098699946) (lf 8486511196778003169364) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3375473) (lf 8191210134026410508308) (lf 3375473) (lf 3375473)))) (node (node (node (lf 84122371432581) (lf 15033491552) (lf 8560145022098342395936) (lf 84122371432581)) (node (lf 16040452263) (lf 15033172026) (lf 16040452263) (lf 16040452263)) (node (lf 1761367) (lf 136347495497786) (lf 1761367) (lf 1761367)) (node (lf 679987) (lf 10738376736) (lf 679987) (lf 679987))) (node (node (lf 10403094675) (lf 131948912001035) (lf 108863060230186) (lf 10403094675)) (node (lf 11585104751532957909018) (lf 126458870415456) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1843297) (lf 1026937269984591936) (lf 1843297) (lf 1843297)) (node (lf 3195149) (lf 8781505937789120135176) (lf 3195149) (lf 3195149))) (node (node (lf 50031738740763) (lf 1117019160485757030) (lf 111063828348996) (lf 50031738740763)) (node (lf 56630687899719) (lf 131948912115756) (lf 56630687899719) (lf 56630687899719)) (node (lf 127008828350631) (lf 1026943867054456904) (lf 127008828350631) (lf 127008828350631)) (node (lf 3227975) (lf 7674701295563557027852) (lf 3227975) (lf 3227975))) (node (node (lf 12013887651) (lf 1080947480969412632) (lf 12013887651) (lf 12013887651)) (node (lf 6375989323) (lf 963870381587300406) (lf 6375989323) (lf 6375989323)) (node (lf 69826438324327) (lf 8412697199984778100822) (lf 69826438324327) (lf 69826438324327)) (node (lf 3449251) (lf 6493992586751244533782) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1106053) (lf 83571943604235) (lf 127553416003606) (lf 1106053)) (node (lf 1035923583015338118) (lf 8855446045267516456984) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 62127843418129) (lf 8486457137089800208438) (lf 62127843418129) (lf 62127843418129)) (node (lf 140203773485263) (lf 8634112174264247173210) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 918813498284261508) (lf 3892674567) (lf 7010555471708161441828) (lf 918813498284261508)) (node (lf 1466515) (lf 14227767368) (lf 1466515) (lf 1466515)) (node (lf 12765696389844702937114) (lf 1117010363385823290) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1693419988264583272) (lf 6493884492663606050824) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 954846693886673028) (lf 119856096297032) (lf 130853695766576) (lf 954846693886673028)) (node (lf 1144019320927797406) (lf 100059853537324) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15369789635) (lf 1080989262411497536) (lf 15369789635) (lf 15369789635)) (node (lf 3440925) (lf 5903633720499123699724) (lf 3440925) (lf 3440925))) (node (node (lf 4228112411) (lf 116558433779736) (lf 8781695128555888640080) (lf 4228112411)) (node (lf 57729259970569) (lf 981902372551442476) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803303) (lf 8412670172889455689804) (lf 136905372803303) (lf 136905372803303)) (node (lf 3391835) (lf 6272586620770541846548) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2483101701) (lf 963853892201398296) (lf 855785094605422618) (lf 2483101701)) (node (lf 1053937981793255562) (lf 14227767340) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1728595) (lf 9150611981338590085174) (lf 1728595) (lf 1728595)) (node (lf 62129722695729) (lf 8855491123045232099428) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1695879) (lf 128649974349835) (lf 855785095410728998) (lf 1695879)) (node (lf 34638307581975) (lf 131955086458956) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825498701911) (lf 1144039658134208570) (lf 69825498701911) (lf 69825498701911)) (node (lf 2089087) (lf 6493974564656153624584) (lf 2089087) (lf 2089087))) (node (node (lf 7895918115861830975622) (lf 1144026464867303500) (lf 13557497930) (lf 7895918115861830975622)) (node (lf 15235375299) (lf 119852807700524) (lf 15235375299) (lf 15235375299)) (node (lf 107598678076771388835266596) (lf 1053954470104891464) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3391789) (lf 7010483400919983849484) (lf 3391789) (lf 3391789))) (node (node (lf 4362346527) (lf 1026904284635430936) (lf 4362346527) (lf 4362346527)) (node (lf 8043708269824413548682) (lf 1117015860944044076) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 109412288176133265261609002) (lf 8855473095452583051340) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3506533) (lf 6272631656766815633428) (lf 3506533) (lf 3506533)))) (node (node (node (lf 73735) (lf 1138746) (lf 96767761055776) (lf 73735)) (node (lf 7449468971) (lf 125356540198966) (lf 7449468971) (lf 7449468971)) (node (lf 8043744303020015894674) (lf 128649974513722) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 974965) (lf 792710508485935116) (lf 974965) (lf 974965))) (node (node (lf 11879456909) (lf 9328656442) (lf 130853024677926) (lf 11879456909)) (node (lf 855785096552530070) (lf 128657222615126) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 140202699612375) (lf 125351037042752) (lf 140202699612375) (lf 140202699612375)) (node (lf 3318163) (lf 882806691161735176) (lf 3318163) (lf 3318163))) (node (node (lf 88520954912905) (lf 1026943869671735392) (lf 8781541996272953114686) (lf 88520954912905)) (node (lf 117111747289221) (lf 128649974513708) (lf 117111747289221) (lf 117111747289221)) (node (lf 61029808136231) (lf 1035945568885194824) (lf 61029808136231) (lf 61029808136231)) (node (lf 3277119) (lf 8560054939110678544396) (lf 3277119) (lf 3277119))) (node (node (lf 2885984291) (lf 1116976278525132824) (lf 2885984291) (lf 2885984291)) (node (lf 112713566560397) (lf 918834384642457654) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315742765) (lf 9150611997831264501844) (lf 7315742765) (lf 7315742765)) (node (lf 3482023) (lf 108861583835156) (lf 3482023) (lf 3482023)))) (node (node (node (lf 83572078723204) (lf 15301927012) (lf 108862389141536) (lf 83572078723204)) (node (lf 35737416622125) (lf 16107044922) (lf 35737416622125) (lf 35737416622125)) (node (lf 12618104422856248672278) (lf 1026932871938015290) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1728691) (lf 855780694075883568) (lf 1728691) (lf 1728691))) (node (node (lf 12013723795) (lf 112159514787904) (lf 130853293113386) (lf 12013723795)) (node (lf 35738356244535) (lf 126459138850916) (lf 35738356244535) (lf 35738356244535)) (node (lf 1585320401457250336) (lf 1144030862041055296) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3211535) (lf 8560172030501967134728) (lf 3211535) (lf 3211535))) (node (node (lf 981871590588432522) (lf 1080992562758418538) (lf 122058944790596) (lf 981871590588432522)) (node (lf 98531217821735768159698950) (lf 981896874993221676) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1044962122311188646) (lf 1144037459110920264) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3490121) (lf 7453367388276404027404) (lf 3490121) (lf 3490121))) (node (node (lf 55528357404707) (lf 8412634115505134338072) (lf 55528357404707) (lf 55528357404707)) (node (lf 7449862223) (lf 1116992771199598646) (lf 7449862223) (lf 7449862223)) (node (lf 69826438291503) (lf 9150566962934502342742) (lf 69826438291503) (lf 69826438291503)) (node (lf 3187075) (lf 6494019608349008805910) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597573) (lf 131950455947275) (lf 828750302701420570) (lf 1597573)) (node (lf 1400875) (lf 9150611964845915668504) (lf 1400875) (lf 1400875)) (node (lf 123709085573325) (lf 8412679167994082541622) (lf 123709085573325) (lf 123709085573325)) (node (lf 9372026984762366017742) (lf 9150639022727563657306) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 647179) (lf 9328721964) (lf 1071957877390688292) (lf 647179)) (node (lf 12416606373) (lf 15301640264) (lf 12416606373) (lf 12416606373)) (node (lf 122610245001371) (lf 1035947767908483130) (lf 122610245001371) (lf 122610245001371)) (node (lf 2040040) (lf 6493920521460625080328) (lf 2040040) (lf 2040040))) (node (node (lf 47832447049751) (lf 131948912115719) (lf 936853188446388286) (lf 47832447049751)) (node (lf 1441187619047604256) (lf 963870381587218476) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15504007331) (lf 1080990361923141696) (lf 15504007331) (lf 15504007331)) (node (lf 3195173) (lf 82472767504396) (lf 3195173) (lf 3195173))) (node (node (lf 10805829787) (lf 125354526933016) (lf 10805829787) (lf 10805829787)) (node (lf 50033081294923) (lf 1080981565829988396) (lf 50033081294923) (lf 50033081294923)) (node (lf 131957033582820) (lf 9371900864724097204300) (lf 131957033582820) (lf 131957033582820)) (node (lf 3277151) (lf 7305604288900155785236) (lf 3277151) (lf 3277151)))) (node (node (node (lf 9463472261) (lf 1026904287253135384) (lf 104463939911706) (lf 9463472261)) (node (lf 24741897609229) (lf 15301640236) (lf 24741897609229) (lf 24741897609229)) (node (lf 5704933395) (lf 9371981917422762115126) (lf 5704933395) (lf 5704933395)) (node (lf 13577312605488510992432) (lf 8855491124144743727206) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7600842271574581133446) (lf 131948911886347) (lf 12349390886) (lf 7600842271574581133446)) (node (lf 11437512780695877238806) (lf 119860995244116) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825364418639) (lf 1144040757645852730) (lf 69825364418639) (lf 69825364418639)) (node (lf 14093884496544902398014) (lf 87970057289736) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1253401) (lf 1080980467862077524) (lf 1044949475108126800) (lf 1253401)) (node (lf 46734412161093) (lf 128649974464556) (lf 46734412161093) (lf 46734412161093)) (node (lf 125909316706469) (lf 963886874261880904) (lf 125909316706469) (lf 125909316706469)) (node (lf 3244337) (lf 7674566187574735667212) (lf 3244337) (lf 3244337))) (node (node (lf 6510092321) (lf 1143997876691894296) (lf 6510092321) (lf 6510092321)) (node (lf 8634058124478159274122) (lf 1117018059967332396) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407411962059) (lf 9371999943915899535436) (lf 131407411962059) (lf 131407411962059)) (node (lf 3539303) (lf 7010555462912068419604) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1122439) (lf 1105992) (lf 891813892027105312) (lf 1122439)) (node (lf 11879702699) (lf 136351656640566) (lf 11879702699) (lf 11879702699)) (node (lf 12544308434414017740820) (lf 116553870278714) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1007735) (lf 1071933684980760588) (lf 1007735) (lf 1007735))) (node (node (lf 14026940553) (lf 119856096297018) (lf 96768432144426) (lf 14026940553)) (node (lf 12416639129) (lf 123159932829786) (lf 12416639129) (lf 12416639129)) (node (lf 140202699579599) (lf 136347495497792) (lf 140202699579599) (lf 140202699579599)) (node (lf 3514795) (lf 1044936277747367944) (lf 3514795) (lf 3514795))) (node (node (lf 6789122479188201341064) (lf 1117015862219309152) (lf 8560226103384309628990) (lf 6789122479188201341064)) (node (lf 954875284410613892) (lf 112155286896684) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131407277777123) (lf 1144031961552699464) (lf 131407277777123) (lf 131407277777123)) (node (lf 3408193) (lf 8560081960708442816524) (lf 3408193) (lf 3408193))) (node (node (lf 87650737709102135901454371) (lf 1053925882802470936) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 114362968260748) (lf 1008906378532044854) (lf 114362968260748) (lf 114362968260748)) (node (lf 7315693645) (lf 9150621005030519259220) (lf 7315693645) (lf 7315693645)) (node (lf 3391859) (lf 127553281785876) (lf 3391859) (lf 3391859)))) (node (node (node (lf 221195) (lf 15436177510) (lf 114359947362336) (lf 221195)) (node (lf 11216124826914795126800) (lf 13690830912) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 118211661586583) (lf 1144026463994478650) (lf 118211661586583) (lf 118211661586583)) (node (lf 958549) (lf 127555697860712) (lf 958549) (lf 958549))) (node (node (lf 7748434236364146507923) (lf 123154631229504) (lf 936849889374634032) (lf 7748434236364146507923)) (node (lf 35738356211743) (lf 139653278580836) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101313232) (lf 1117010363385823296) (lf 15101313232) (lf 15101313232)) (node (lf 3326223) (lf 111059801817096) (lf 3326223) (lf 3326223))) (node (node (lf 2214813717) (lf 1117024658043895920) (lf 8781695121958818873412) (lf 2214813717)) (node (lf 1035941177349128326) (lf 1053954470104891436) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129454243941) (lf 1117018059967332424) (lf 62129454243941) (lf 62129454243941)) (node (lf 3178833) (lf 8560199054298754662412) (lf 3178833) (lf 3178833))) (node (node (lf 15369281699) (lf 8412670144302153367576) (lf 15369281699) (lf 15369281699)) (node (lf 16040730831) (lf 981884780365283382) (lf 16040730831) (lf 16040730831)) (node (lf 132507192090855) (lf 9371972927815693402198) (lf 132507192090855) (lf 132507192090855)) (node (lf 3416479) (lf 855785094336987158) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 286725) (lf 3359103) (lf 104463671476246) (lf 286725)) (node (lf 10846928735012479320070) (lf 9150548914451132366872) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 16040714439) (lf 1080963973643829302) (lf 16040714439) (lf 16040714439)) (node (lf 132507192058063) (lf 9372062999808240975958) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1400971) (lf 16643981319) (lf 127554087092256) (lf 1400971)) (node (lf 131953275027600) (lf 15301640256) (lf 131953275027600) (lf 131953275027600)) (node (lf 122060220711062) (lf 1053958868151468090) (lf 122060220711062) (lf 122060220711062)) (node (lf 8523800679) (lf 13959602256) (lf 8523800679) (lf 8523800679))) (node (node (lf 10268876947) (lf 131950724382784) (lf 8781505959779352690736) (lf 10268876947)) (node (lf 140200551833775) (lf 131957099724906) (lf 140200551833775) (lf 140200551833775)) (node (lf 1859683) (lf 1144034160575987776) (lf 1859683) (lf 1859683)) (node (lf 3277079) (lf 130851011411976) (lf 3277079) (lf 3277079))) (node (node (lf 156132798840844) (lf 1144050654123114616) (lf 127556637229126) (lf 156132798840844)) (node (lf 57729259987013) (lf 1008922871206674476) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500755017) (lf 1144040757645852744) (lf 66527500755017) (lf 66527500755017)) (node (lf 3490133) (lf 130851279847436) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1335435) (lf 83572212203544) (lf 7674566195271317061658) (lf 1335435)) (node (lf 90068884478223274941366282) (lf 9150666008041444212760) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 132505178579089) (lf 8412697182392592056374) (lf 132505178579089) (lf 132505178579089)) (node (lf 9372022478413690945710) (lf 8855464099248444571744) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1433745) (lf 119856096297004) (lf 108862657576996) (lf 1433745)) (node (lf 1515685) (lf 17046683720) (lf 1515685) (lf 1515685)) (node (lf 120410617757850) (lf 1026943867054456890) (lf 120410617757850) (lf 120410617757850)) (node (lf 1040507) (lf 6493929528659879837704) (lf 1040507) (lf 1040507))) (node (node (lf 100615582834835) (lf 981896878281670732) (lf 936856486981271620) (lf 100615582834835)) (node (lf 13624713411) (lf 1080963973643681836) (lf 13624713411) (lf 13624713411)) (node (lf 59930430972003) (lf 1117024657037197376) (lf 59930430972003) (lf 59930430972003)) (node (lf 3260711) (lf 7010456379322219577356) (lf 3260711) (lf 3260711))) (node (node (lf 12819095707) (lf 139648178307096) (lf 12819095707) (lf 12819095707)) (node (lf 129206509478091) (lf 1035947767908483116) (lf 129206509478091) (lf 129206509478091)) (node (lf 61030211084387) (lf 8412724216084984234060) (lf 61030211084387) (lf 61030211084387)) (node (lf 3440993) (lf 828750302298767380) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11074117765) (lf 1143997877296545816) (lf 127553684439066) (lf 11074117765)) (node (lf 11068532857727317475340) (lf 17046683692) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14295916739) (lf 4832362554) (lf 14295916739) (lf 14295916739)) (node (lf 132507191877809) (lf 9372026982006338224234) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 2214731785) (lf 100064886734902) (lf 8560145025396877279270) (lf 2214731785)) (node (lf 105015777091735) (lf 131955623329876) (lf 105015777091735) (lf 105015777091735)) (node (lf 140202833862875) (lf 1144046255204073530) (lf 140202833862875) (lf 140202833862875)) (node (lf 17114579134) (lf 90169080578056) (lf 17114579134) (lf 17114579134))) (node (node (lf 1261025489527668744) (lf 1117010364392734806) (lf 7305793463174249873470) (lf 1261025489527668744)) (node (lf 55530505150469) (lf 112155286831148) (lf 55530505150469) (lf 55530505150469)) (node (lf 125909249589412) (lf 1053958868151468104) (lf 125909249589412) (lf 125909249589412)) (node (lf 3522871) (lf 8560027917512914272268) (lf 3522871) (lf 3522871))) (node (node (lf 88521290481808) (lf 9371765728147973521432) (lf 88521290481808) (lf 88521290481808)) (node (lf 59928551661581) (lf 1080992560946429996) (lf 59928551661581) (lf 59928551661581)) (node (lf 130857656139946) (lf 9150548947436481200212) (lf 130857656139946) (lf 130857656139946)) (node (lf 3285391) (lf 1044936278552674324) (lf 3285391) (lf 3285391)))) (node (node (node (lf 40133852274697) (lf 14362435670) (lf 7674701306558673305632) (lf 40133852274697)) (node (lf 12819226795) (lf 14227767354) (lf 12819226795) (lf 12819226795)) (node (lf 117112082825364) (lf 126450682888250) (lf 117112082825364) (lf 117112082825364)) (node (lf 1007699) (lf 101165808132128) (lf 1007699) (lf 1007699))) (node (node (lf 1543675923) (lf 128649974464523) (lf 7453340383171314171946) (lf 1543675923)) (node (lf 34638576050203) (lf 136354072559706) (lf 34638576050203) (lf 34638576050203)) (node (lf 9371954918371161129118) (lf 1144026463994478656) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3227913) (lf 104462731952136) (lf 3227913) (lf 3227913))) (node (node (lf 828750302635262088) (lf 1144039659006836836) (lf 7674737355146901635140) (lf 828750302635262088)) (node (lf 1630279) (lf 125351037042732) (lf 1630279) (lf 1630279)) (node (lf 128108608413863) (lf 1080983764853276744) (lf 128108608413863) (lf 128108608413863)) (node (lf 3547567) (lf 1044936278015803404) (lf 3547567) (lf 3547567))) (node (node (lf 11476983971) (lf 1008889885857742872) (lf 11476983971) (lf 11476983971)) (node (lf 6376005711) (lf 100060390490166) (lf 6376005711) (lf 6376005711)) (node (lf 69826572574827) (lf 9150666041026793046100) (lf 69826572574827) (lf 69826572574827)) (node (lf 3375481) (lf 87970996813846) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 286739) (lf 3473791) (lf 8560181045397803286550) (lf 286739)) (node (lf 127005875298467) (lf 9371927857734559154200) (lf 127005875298467) (lf 127005875298467)) (node (lf 53331750395977) (lf 9150503894947532996662) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203773485287) (lf 9150593986731289870426) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 5167751181) (lf 17046683655) (lf 7305676355290286866468) (lf 5167751181)) (node (lf 3691405347) (lf 16643981376) (lf 3691405347) (lf 3691405347)) (node (lf 52232909840411) (lf 981902372551442490) (lf 52232909840411) (lf 52232909840411)) (node (lf 7986798647) (lf 5903588682303826657288) (lf 7986798647) (lf 7986798647))) (node (node (lf 117108257235077) (lf 116553870278663) (lf 114361021104176) (lf 117108257235077)) (node (lf 139650796011678) (lf 139654083887216) (lf 139650796011678) (lf 139650796011678)) (node (lf 6913024035) (lf 1117015860944044096) (lf 6913024035) (lf 6913024035)) (node (lf 3490073) (lf 7305577262904345001996) (lf 3490073) (lf 3490073))) (node (node (lf 4228128799) (lf 10201071640) (lf 122059750096976) (lf 4228128799)) (node (lf 57729259986953) (lf 1080980466318344236) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642313) (lf 1117024657037197384) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424599) (lf 82473304375316) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1597603) (lf 918817896196046872) (lf 8560054946807259938842) (lf 1597603)) (node (lf 1053937981793255562) (lf 524332) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1080978823360118928) (lf 9150593966940080570422) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 62129856913457) (lf 9150666047623862812768) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1695883) (lf 126450682658823) (lf 130852890460196) (lf 1695883)) (node (lf 101167016476820) (lf 125358016593996) (lf 101167016476820) (lf 101167016476820)) (node (lf 53332690034767) (lf 1053967664244621370) (lf 53332690034767) (lf 53332690034767)) (node (lf 1007725) (lf 8559964864919107715080) (lf 1007725) (lf 1007725))) (node (node (lf 118209782145171) (lf 1080976069815566412) (lf 13289062470) (lf 118209782145171)) (node (lf 14161600707) (lf 4832313388) (lf 14161600707) (lf 14161600707)) (node (lf 59930162274341) (lf 1008918473160097864) (lf 59930162274341) (lf 59930162274341)) (node (lf 3244331) (lf 84671790792716) (lf 3244331) (lf 3244331))) (node (node (lf 14966841503) (lf 954846689523761176) (lf 14966841503) (lf 14966841503)) (node (lf 129206509461699) (lf 1026943867054456876) (lf 129206509461699) (lf 129206509461699)) (node (lf 59930564976683) (lf 8855464088253328293964) (lf 59930564976683) (lf 59930564976683)) (node (lf 3391845) (lf 7674566191972782178324) (lf 3391845) (lf 3391845)))) (node (node (node (lf 13221798021) (lf 12214255627) (lf 828755800662294560) (lf 13221798021)) (node (lf 7449485359) (lf 112162400469046) (lf 7449485359) (lf 7449485359)) (node (lf 14430134419) (lf 119852807749690) (lf 14430134419) (lf 14430134419)) (node (lf 1085498367650955440) (lf 720652914045222924) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 5436219409) (lf 1080963973643681803) (lf 114360350015526) (lf 5436219409)) (node (lf 100617327796375) (lf 123159664394326) (lf 100617327796375) (lf 100617327796375)) (node (lf 140202833862863) (lf 117653516124224) (lf 140202833862863) (lf 140202833862863)) (node (lf 3187075) (lf 828759097586614280) (lf 3187075) (lf 3187075))) (node (node (lf 88520954929289) (lf 1053962168901124186) (lf 108864402407486) (lf 88520954929289)) (node (lf 125907840311491) (lf 123151745286188) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029942616103) (lf 981902372551442504) (lf 61029942616103) (lf 61029942616103)) (node (lf 3473723) (lf 7305676342096147333132) (lf 3473723) (lf 3473723))) (node (node (lf 1008894837821472912) (lf 1026904284635545624) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12249124497688531337228) (lf 1144046255204073516) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7584194667) (lf 9150593983432754987092) (lf 7584194667) (lf 7584194667)) (node (lf 3408241) (lf 8560145015501272629268) (lf 3408241) (lf 3408241)))) (node (node (node (lf 684626317392527492) (lf 15033171979) (lf 107762877497376) (lf 684626317392527492)) (node (lf 16040583343) (lf 15301640250) (lf 16040583343) (lf 16040583343)) (node (lf 52232641372183) (lf 139646433034298) (lf 52232641372183) (lf 52232641372183)) (node (lf 111830139851395718072385586) (lf 10738425888) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12013707411) (lf 131950724382778) (lf 8560199070791429079082) (lf 12013707411)) (node (lf 11585104751532957843482) (lf 131956428636256) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 53332689952801) (lf 1035944469373550656) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244301) (lf 7305793433487435923464) (lf 3244301) (lf 3244301))) (node (node (lf 50031738707987) (lf 1117019160754192486) (lf 8560199085085080240196) (lf 50031738707987)) (node (lf 98530627489893313900199942) (lf 136347495497772) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143297191) (lf 1035951066443415624) (lf 131407143297191) (lf 131407143297191)) (node (lf 3260743) (lf 104463000387596) (lf 3260743) (lf 3260743))) (node (node (lf 15235113123) (lf 1116976278525247512) (lf 15235113123) (lf 15235113123)) (node (lf 7449731147) (lf 981884780365217846) (lf 7449731147) (lf 7449731147)) (node (lf 69826438324303) (lf 8486484176279750525014) (lf 69826438324303) (lf 69826438324303)) (node (lf 3473785) (lf 7305649325995941199894) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1138821) (lf 1105931) (lf 130851950936086) (lf 1138821)) (node (lf 1035927981061849222) (lf 9150593950447406153752) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 62128917192777) (lf 8855392018564662329398) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203773485231) (lf 8855473103149164445786) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 112159850864778) (lf 3892674571) (lf 96768029491236) (lf 112159850864778)) (node (lf 12282388643) (lf 14362001480) (lf 12282388643) (lf 12282388643)) (node (lf 12765696388194831515674) (lf 1144031961552699450) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1693419988264583272) (lf 76974940848136) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1237015) (lf 123154631229512) (lf 882809992917844030) (lf 1237015)) (node (lf 35738356162593) (lf 100060390408236) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789603) (lf 1117018059967332416) (lf 15369789603) (lf 15369789603)) (node (lf 3490077) (lf 6051207673089068548108) (lf 3490077) (lf 3490077))) (node (node (lf 4228112407) (lf 117657945423896) (lf 127558247841886) (lf 4228112407)) (node (lf 57729796874249) (lf 1008923970718318636) (lf 57729796874249) (lf 57729796874249)) (node (lf 136905372803301) (lf 8634031101774372962380) (lf 136905372803301) (lf 136905372803301)) (node (lf 3440987) (lf 828747003763834900) (lf 3440987) (lf 3440987)))) (node (node (node (lf 2483134469) (lf 981868290710913048) (lf 12349292570) (lf 2483134469)) (node (lf 26941055131685) (lf 14362001452) (lf 26941055131685) (lf 26941055131685)) (node (lf 5839167571) (lf 9371972910223507357750) (lf 5839167571) (lf 5839167571)) (node (lf 62129722499121) (lf 9150639028225121796196) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1433759) (lf 128652189450284) (lf 891813892429758502) (lf 1433759)) (node (lf 11437260579116744491030) (lf 136353133035596) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 52232909938767) (lf 1053968763756265530) (lf 52232909938767) (lf 52232909938767)) (node (lf 69826438225983) (lf 828750301493461000) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 7896026202252887867526) (lf 963886877818667092) (lf 1044946176573243466) (lf 7896026202252887867526)) (node (lf 1613893) (lf 123151745237036) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304034852) (lf 1080976068271767624) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3457325) (lf 7231844329804901122060) (lf 3457325) (lf 3457325))) (node (node (lf 4362346521) (lf 1053925882802307096) (lf 4362346521) (lf 4362346521)) (node (lf 8634004080183119200394) (lf 1144037459110920236) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 109412288176133265261412394) (lf 9371981929517390020684) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3359079) (lf 6493992585651732906004) (lf 3359079) (lf 3359079)))) (node (node (node (lf 188423) (lf 1105984) (lf 8781442900588476366880) (lf 188423)) (node (lf 4228243495) (lf 126456051843126) (lf 4228243495) (lf 4228243495)) (node (lf 1744981) (lf 131948912050234) (lf 1744981) (lf 1744981)) (node (lf 958563) (lf 855760903269236748) (lf 958563) (lf 958563))) (node (node (lf 14026940557) (lf 9328721978) (lf 828759099868315690) (lf 14026940557)) (node (lf 828762948696850582) (lf 131955757547606) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 122610245099679) (lf 126450682888256) (lf 122610245099679) (lf 122610245099679)) (node (lf 3350935) (lf 891813890416492552) (lf 3350935) (lf 3350935))) (node (node (lf 101715631349909) (lf 1035951068926492768) (lf 111063425695806) (lf 101715631349909)) (node (lf 125907840311429) (lf 131948912050220) (lf 125907840311429) (lf 125907840311429)) (node (lf 108203214782563847118798918) (lf 1053959967663112264) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3309887) (lf 828759097855049740) (lf 3309887) (lf 3309887))) (node (node (lf 2886000675) (lf 1143997876692008984) (lf 2886000675) (lf 2886000675)) (node (lf 114912724033677) (lf 954863182198292534) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584194661) (lf 9371972926716181774420) (lf 7584194661) (lf 7584194661)) (node (lf 3506545) (lf 8781541973183208931348) (lf 3506545) (lf 3506545)))) (node (node (node (lf 83572548509830) (lf 15301959780) (lf 8191246169420499304480) (lf 83572548509830)) (node (lf 35737416605713) (lf 16643981370) (lf 35737416605713) (lf 35737416605713)) (node (lf 12618104419007622332438) (lf 1053954470104891450) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 15168323762) (lf 936845487368699952) (lf 15168323762) (lf 15168323762))) (node (node (lf 14161207443) (lf 117656804573248) (lf 855785096081817648) (lf 14161207443)) (node (lf 35738356244527) (lf 128658162139236) (lf 35738356244527) (lf 35738356244527)) (node (lf 1585320401457250336) (lf 981902372551442496) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3244303) (lf 7674737322161552801800) (lf 3244303) (lf 3244303))) (node (node (lf 119857371897994) (lf 1117021359777448042) (lf 127556503011396) (lf 119857371897994)) (node (lf 127008023044291) (lf 1008918473160097836) (lf 127008023044291) (lf 127008023044291)) (node (lf 1071984270166769830) (lf 1035953265466703944) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3391821) (lf 107761535320076) (lf 3391821) (lf 3391821))) (node (node (lf 1315075282931302404) (lf 8855355973274968883224) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 14027448523) (lf 1144014369366474806) (lf 14027448523) (lf 14027448523)) (node (lf 110620845065368920025317422) (lf 9150593984532266614870) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3219847) (lf 7453250300183650320406) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204359) (lf 10200743943) (lf 7010483408616565243930) (lf 1204359)) (node (lf 58827831877675) (lf 9371972893730832941080) (lf 58827831877675) (lf 58827831877675)) (node (lf 132505178595533) (lf 8486466144289054965814) (lf 132505178595533) (lf 132505178595533)) (node (lf 9372026984762366017710) (lf 9371999951612480929882) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 81605370723245044590002182) (lf 112159514787884) (lf 7231979450987862016036) (lf 81605370723245044590002182)) (node (lf 12416606357) (lf 15435874376) (lf 12416606357) (lf 12416606357)) (node (lf 120410684874907) (lf 1053962166686400570) (lf 120410684874907) (lf 120410684874907)) (node (lf 16712007864) (lf 828743704423596040) (lf 16712007864) (lf 16712007864))) (node (node (lf 84022336846697872777953286) (lf 131948912115723) (lf 12752191550) (lf 84022336846697872777953286)) (node (lf 175926222913568) (lf 981884780365135916) (lf 175926222913568) (lf 175926222913568)) (node (lf 15772442819) (lf 1117019159478976576) (lf 15772442819) (lf 15772442819)) (node (lf 3227941) (lf 5903651734897633214476) (lf 3227941) (lf 3227941))) (node (node (lf 10805829783) (lf 126454038577176) (lf 10805829783) (lf 10805829783)) (node (lf 58829174317131) (lf 1117010363385823276) (lf 58829174317131) (lf 58829174317131)) (node (lf 136355080093924) (lf 8412679180088710447180) (lf 136355080093924) (lf 136355080093924)) (node (lf 3318163) (lf 7674539170375017906196) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000343173) (lf 1053925885017407512) (lf 8191210137324945391642) (lf 10000343173)) (node (lf 26941055082509) (lf 15435874348) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107619411) (lf 8855491097756464660534) (lf 6107619411) (lf 6107619411)) (node (lf 13577312605488510795824) (lf 9150639029324633423974) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1187857) (lf 131950724382764) (lf 1044936279760633894) (lf 1187857)) (node (lf 11437512784544503480342) (lf 123159530176596) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 105784551419033653416149022) (lf 1080992560946430010) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 14093884496544365527102) (lf 8560009900915381501960) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 18143619768341) (lf 1080980468130512980) (lf 14899675230) (lf 18143619768341)) (node (lf 55530505183301) (lf 131948912001068) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108474179749) (lf 981901273039798344) (lf 128108474179749) (lf 128108474179749)) (node (lf 3359031) (lf 87970325725196) (lf 3359031) (lf 3359031))) (node (node (lf 53330676293657) (lf 819738698957897752) (lf 53330676293657) (lf 53330676293657)) (node (lf 1679437) (lf 1144039658134208556) (lf 1679437) (lf 1679437)) (node (lf 131407411962027) (lf 9150666036628746534988) (lf 131407411962027) (lf 131407411962027)) (node (lf 3359083) (lf 7305703368091958116372) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1237127) (lf 1138760) (lf 936849888300892192) (lf 1237127)) (node (lf 11879702695) (lf 139650191573046) (lf 11879702695) (lf 11879702695)) (node (lf 1531287650685190164) (lf 117653516124218) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 974947) (lf 10067288086) (lf 974947) (lf 974947))) (node (node (lf 11879587985) (lf 123154631229498) (lf 8560081977201117233194) (lf 11879587985)) (node (lf 16711622839) (lf 125358956118106) (lf 16711622839) (lf 16711622839)) (node (lf 140202699579551) (lf 139646433034304) (lf 140202699579551) (lf 140202699579551)) (node (lf 3547567) (lf 1071957875511640072) (lf 3547567) (lf 3547567))) (node (node (lf 720660063086346376) (lf 1035953267949748324) (lf 122058542137406) (lf 720660063086346376)) (node (lf 1026932878448541828) (lf 116553870278700) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 128108608643271) (lf 1008926169741606984) (lf 128108608643271) (lf 128108608643271)) (node (lf 3440961) (lf 855785093665898508) (lf 3440961) (lf 3440961))) (node (node (lf 11208532131) (lf 1116976278525181976) (lf 11208532131) (lf 11208532131)) (node (lf 112713499443340) (lf 1026920777309962294) (lf 112713499443340) (lf 112713499443340)) (node (lf 7315693613) (lf 9371981933915436531796) (lf 7315693613) (lf 7315693613)) (node (lf 3424627) (lf 5903651740395191353366) (lf 3424627) (lf 3424627)))) (node (node (node (lf 352267) (lf 15704612970) (lf 8191291205416773091360) (lf 352267)) (node (lf 11879694480) (lf 14227767360) (lf 11879694480) (lf 11879694480)) (node (lf 122609976533143) (lf 981901273039798330) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523817079) (lf 891817187676307518) (lf 8523817079) (lf 8523817079))) (node (node (lf 1220629) (lf 125353654517824) (lf 12349472816) (lf 1220629)) (node (lf 69823350956087) (lf 128658296356966) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101313184) (lf 1144031961552699456) (lf 15101313184) (lf 15101313184)) (node (lf 3195157) (lf 114358336749576) (lf 3195157) (lf 3195157))) (node (node (lf 2214813709) (lf 1117024658312331376) (lf 111063962566726) (lf 2214813709)) (node (lf 1035945575395639430) (lf 1080976068271767596) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66527500755045) (lf 1144039658134208584) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375445) (lf 114358605185036) (lf 3375445) (lf 3375445))) (node (node (lf 15369281669) (lf 8634031073187070640152) (lf 15369281669) (lf 15369281669)) (node (lf 13893198023) (lf 1008906378532159542) (lf 13893198023) (lf 13893198023)) (node (lf 140203907735787) (lf 8855473100950141190230) (lf 140203907735787) (lf 140203907735787)) (node (lf 3441021) (lf 909828289865531414) (lf 3441021) (lf 3441021)))))) (node (node (node (node (node (lf 548869) (lf 3383707) (lf 8191210135125922136086) (lf 548869)) (node (lf 10847144907794593103878) (lf 9371909843336049639448) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16040845519) (lf 1116992771199664182) (lf 16040845519) (lf 16040845519)) (node (lf 132507192058031) (lf 8486511200076538052698) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1663115) (lf 16644104312) (lf 130852622024736) (lf 1663115)) (node (lf 16107577488) (lf 15435874368) (lf 16107577488) (lf 16107577488)) (node (lf 999917328870719638) (lf 1080980466318344250) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8523800663) (lf 13959651408) (lf 8523800663) (lf 8523800663))) (node (node (lf 117108257235091) (lf 136348770959424) (lf 107763951239216) (lf 117108257235091)) (node (lf 140200551833759) (lf 136355146301546) (lf 140200551833759) (lf 140200551833759)) (node (lf 6913040483) (lf 1026943867054456896) (lf 6913040483) (lf 6913040483)) (node (lf 3293463) (lf 6272559594774731063308) (lf 3293463) (lf 3293463))) (node (node (lf 156132396138508) (lf 10200907800) (lf 8560226109981379395658) (lf 156132396138508)) (node (lf 40136939708425) (lf 1026937269984591916) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642341) (lf 1080992560946430024) (lf 66528037642341) (lf 66528037642341)) (node (lf 3539285) (lf 5682272796012252938260) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1597579) (lf 819738704393715736) (lf 87971265249306) (lf 1597579)) (node (lf 90068884532267569981440010) (lf 9372062965723380514840) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 132506252353681) (lf 8634058111277509328950) (lf 132506252353681) (lf 132506252353681)) (node (lf 1974385) (lf 9150612004428334268512) (lf 1974385) (lf 1974385))) (node (node (lf 1695889) (lf 123154631229484) (lf 114360215797796) (lf 1695889)) (node (lf 1515669) (lf 116561923440716) (lf 1515669) (lf 1515669)) (node (lf 999919527894007962) (lf 1053965465221333050) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 1007723) (lf 828744803935240200) (lf 1007723) (lf 1007723))) (node (node (lf 100615985504407) (lf 1008918476045942860) (lf 13154844740) (lf 100615985504407)) (node (lf 14161584323) (lf 1116992771199516716) (lf 14161584323) (lf 14161584323)) (node (lf 57731139264581) (lf 1144050653250650176) (lf 57731139264581) (lf 57731139264581)) (node (lf 3309863) (lf 7231817308207136849932) (lf 3309863) (lf 3309863))) (node (node (lf 14966579355) (lf 83567179038744) (lf 14966579355) (lf 14966579355)) (node (lf 120410282221763) (lf 1053962166686400556) (lf 120410282221763) (lf 120410282221763)) (node (lf 61030211084363) (lf 8634085144969901506636) (lf 61030211084363) (lf 61030211084363)) (node (lf 3490145) (lf 7010483405318030360596) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13221601413) (lf 1105964) (lf 90170691190816) (lf 13221601413)) (node (lf 11068532859376786243596) (lf 12214288438) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14295916691) (lf 112155286831162) (lf 14295916691) (lf 14295916691)) (node (lf 132506789224625) (lf 9372063010803357253738) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3288473609) (lf 918834388870463542) (lf 107763280150566) (lf 3288473609)) (node (lf 101717107859607) (lf 136353669906516) (lf 101717107859607) (lf 101717107859607)) (node (lf 123710025162959) (lf 1144050653250650170) (lf 123710025162959) (lf 123710025162959)) (node (lf 140203706269886) (lf 828753600028393480) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 88520954929301) (lf 1117010364661170262) (lf 107764890763326) (lf 88520954929301)) (node (lf 55531042021381) (lf 116553870213164) (lf 55531042021381) (lf 55531042021381)) (node (lf 127558718357668) (lf 1080980466318344264) (lf 127558718357668) (lf 127558718357668)) (node (lf 3359035) (lf 6494019602851450667020) (lf 3359035) (lf 3359035))) (node (node (lf 1008894837821472912) (lf 83567179153432) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12249124497688531386436) (lf 1117021358502264876) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 130857655943338) (lf 8486484175180238897236) (lf 130857655943338) (lf 130857655943338)) (node (lf 3309935) (lf 7305766418486741418004) (lf 3309935) (lf 3309935)))) (node (node (node (lf 9739988966106397196292) (lf 14630871130) (lf 104464342564896) (lf 9739988966106397196292)) (node (lf 16040452267) (lf 14362001466) (lf 16040452267) (lf 16040452267)) (node (lf 117112082825364) (lf 128649974579258) (lf 117112082825364) (lf 117112082825364)) (node (lf 811091) (lf 855771897982861344) (lf 811091) (lf 811091))) (node (node (lf 1812127763) (lf 128652189450298) (lf 104465013653546) (lf 1812127763)) (node (lf 32439015923739) (lf 139652607492186) (lf 32439015923739) (lf 32439015923739)) (node (lf 9371954918370892693662) (lf 963886874261880896) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3293449) (lf 8191210127429340741640) (lf 3293449) (lf 3293449))) (node (node (lf 1269787) (lf 1080990363466727526) (lf 108864805060676) (lf 1269787)) (node (lf 47833655337027) (lf 126450682888236) (lf 47833655337027) (lf 47833655337027)) (node (lf 131407143526599) (lf 1117012562409111624) (lf 131407143526599) (lf 131407143526599)) (node (lf 3178821) (lf 7231979437793722482700) (lf 3178821) (lf 3178821))) (node (node (lf 12013854883) (lf 1026904284635660312) (lf 12013854883) (lf 12013854883)) (node (lf 7449747535) (lf 918834384642506806) (lf 7449747535) (lf 7449747535)) (node (lf 62129856929871) (lf 9372026969911710318676) (lf 62129856929871) (lf 62129856929871)) (node (lf 3408249) (lf 8560009908611962896406) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 548899) (lf 3506559) (lf 114359276273686) (lf 548899)) (node (lf 127005875364007) (lf 8412724187497681911832) (lf 127005875364007) (lf 127005875364007)) (node (lf 62127843418185) (lf 9371864823832450269238) (lf 62127843418185) (lf 62127843418185)) (node (lf 131407411994831) (lf 8855464095949909688410) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 81000834017446539126980612) (lf 17046683659) (lf 93469494558756) (lf 81000834017446539126980612)) (node (lf 1499315) (lf 17046683712) (lf 1499315) (lf 1499315)) (node (lf 12765696389844703002698) (lf 1053959967663112250) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 7986667575) (lf 6051162634893771505672) (lf 7986667575) (lf 7986667575))) (node (node (lf 14295441557) (lf 116553870278667) (lf 122057602613296) (lf 14295441557)) (node (lf 139650795946142) (lf 139654620758136) (lf 139650795946142) (lf 139650795946142)) (node (lf 15504023779) (lf 1144037459110920256) (lf 15504023779) (lf 15504023779)) (node (lf 3375389) (lf 81373255860236) (lf 3375389) (lf 3375389))) (node (node (lf 6375612447) (lf 10201137176) (lf 127557308317776) (lf 6375612447)) (node (lf 57729796874309) (lf 1117009263874179116) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789404901) (lf 1144046255204073544) (lf 132506789404901) (lf 132506789404901)) (node (lf 3490135) (lf 8559964871516177481748) (lf 3490135) (lf 3490135)))) (node (node (node (lf 7158066364012550996100) (lf 954846692946640920) (lf 7010555466210603302938) (lf 7158066364012550996100)) (node (lf 128654538793098) (lf 589868) (lf 128654538793098) (lf 128654538793098)) (node (lf 1080987069898670224) (lf 8486529194683838267446) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 62129856716849) (lf 9372063005305799114848) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1302663) (lf 126453166161964) (lf 7453250308979743342630) (lf 1302663)) (node (lf 1499191) (lf 126457528238156) (lf 1499191) (lf 1499191)) (node (lf 69825498701915) (lf 1080989262411497530) (lf 69825498701915) (lf 69825498701915)) (node (lf 958573) (lf 5903651732698609958920) (lf 958573) (lf 958573))) (node (node (lf 118209782210711) (lf 1080976070084001868) (lf 1044943977549987910) (lf 118209782210711)) (node (lf 15235342531) (lf 112155286781996) (lf 15235342531) (lf 15235342531)) (node (lf 107598678076773038304280644) (lf 1026932871938015304) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309867) (lf 6272613637970259607564) (lf 3309867) (lf 3309867))) (node (node (lf 8191210140627843104918) (lf 963853888912719896) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 129207314800843) (lf 1053965465221333036) (lf 129207314800843) (lf 129207314800843)) (node (lf 61030076604459) (lf 9150611993433217990732) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424613) (lf 87970862596116) (lf 3424613) (lf 3424613)))) (node (node (node (lf 7231862348606289805445) (lf 12214951990) (lf 93469226123296) (lf 7231862348606289805445)) (node (lf 3154468903) (lf 116560447045686) (lf 3154468903) (lf 3154468903)) (node (lf 14698569923) (lf 125351036977210) (lf 14698569923) (lf 14698569923)) (node (lf 132507124760752) (lf 720652914447876108) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 9731940489) (lf 1080963975456096310) (lf 122056931524646) (lf 9731940489)) (node (lf 105015642742935) (lf 125358687682646) (lf 105015642742935) (lf 105015642742935)) (node (lf 140202833862815) (lf 119852807815232) (lf 140202833862815) (lf 140202833862815)) (node (lf 3195139) (lf 96766150443016) (lf 3195139) (lf 3195139))) (node (node (lf 101715631349911) (lf 1080983766396960858) (lf 8191246185913173721150) (lf 101715631349911)) (node (lf 125908377182403) (lf 125351036977196) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731273252903) (lf 1008923970718318664) (lf 57731273252903) (lf 57731273252903)) (node (lf 3506491) (lf 7453250294686092181516) (lf 3506491) (lf 3506491))) (node (node (lf 123156108083344) (lf 1053925882802421784) (lf 123156108083344) (lf 123156108083344)) (node (lf 114912724082885) (lf 1144050653250650156) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315742821) (lf 8634103163766457532500) (lf 7315742821) (lf 7315742821)) (node (lf 3441009) (lf 7305793440084505690132) (lf 3441009) (lf 3441009)))) (node (node (node (lf 684626317392527492) (lf 15033524320) (lf 8560172043696106668064) (lf 684626317392527492)) (node (lf 8781505959783715651750) (lf 15435874362) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 65426780905495) (lf 954875276826345530) (lf 65426780905495) (lf 65426780905495)) (node (lf 1859795) (lf 855775196517744678) (lf 1859795) (lf 1859795))) (node (node (lf 14161191059) (lf 136348770959418) (lf 8560226092389193351210) (lf 14161191059)) (node (lf 11585104749883086422042) (lf 136354475212896) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 193520556818512) (lf 1053958868151468096) (lf 193520556818512) (lf 193520556818512)) (node (lf 3293453) (lf 7674728314962298044424) (lf 3293453) (lf 3293453))) (node (node (lf 120407194820755) (lf 1144040758518464614) (lf 114362363281476) (lf 120407194820755)) (node (lf 98531217785703672605851654) (lf 954875276826345516) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1071984270166999238) (lf 1080987063388209224) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3293511) (lf 8191210129628363997196) (lf 3293511) (lf 3293511))) (node (node (lf 8338730055520019054755) (lf 1143997876692123672) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6375989319) (lf 1026920777310011446) (lf 6375989319) (lf 6375989319)) (node (lf 69826438324271) (lf 8634058128869695373398) (lf 69826438324271) (lf 69826438324271)) (node (lf 3506553) (lf 90170020102166) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1204357) (lf 117656804573195) (lf 6125039693076896153626) (lf 1204357)) (node (lf 1035927981531652230) (lf 9371954879332323426328) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 53331750363153) (lf 9150539923744552026166) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203773452495) (lf 9150621008329054142554) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 112159649513604) (lf 9328607276) (lf 8560081973902582349860) (lf 112159649513604)) (node (lf 12282388627) (lf 14630469704) (lf 12282388627) (lf 12282388627)) (node (lf 122610245066955) (lf 1008926169741606970) (lf 122610245066955) (lf 122610245066955)) (node (lf 206716307161204) (lf 5682263782215928414216) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 30238650343447) (lf 126453166161992) (lf 891817192172601406) (lf 30238650343447)) (node (lf 175926223028272) (lf 918834384642424876) (lf 175926223028272) (lf 175926223028272)) (node (lf 15772475619) (lf 1144039658134208576) (lf 15772475619) (lf 15772475619)) (node (lf 3522845) (lf 6272568601973985820684) (lf 3522845) (lf 3522845))) (node (node (lf 6375596055) (lf 119856968712216) (lf 130857453863016) (lf 6375596055)) (node (lf 12101532530700077023300) (lf 1026938369496236076) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1117024664621465828) (lf 8855392030659290234956) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3473755) (lf 7010456383720266088468) (lf 3473755) (lf 3473755)))) (node (node (node (lf 4630618117) (lf 981868290979348504) (lf 1044936278955327514) (lf 4630618117)) (node (lf 26941055131661) (lf 14630469676) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107603027) (lf 8855473083357955145782) (lf 6107603027) (lf 6107603027)) (node (lf 62129454063665) (lf 9150666049822886068324) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1695903) (lf 131948911886343) (lf 909828290939273254) (lf 1695903)) (node (lf 11437512784544503578662) (lf 139651667968076) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69825364451415) (lf 1080990361923141690) (lf 69825364451415) (lf 69825364451415)) (node (lf 14093884496544902529118) (lf 7305631303900850290696) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 7896026205551489900678) (lf 1026937272601968724) (lf 1071967774337515594) (lf 7896026205551489900678)) (node (lf 46734143692867) (lf 125351036928044) (lf 46734143692867) (lf 46734143692867)) (node (lf 128108474425541) (lf 1117004865827602504) (lf 128108474425541) (lf 128108474425541)) (node (lf 3178801) (lf 7305631306099873546252) (lf 3178801) (lf 3178801))) (node (node (lf 6509830169) (lf 1080947480969183256) (lf 6509830169) (lf 6509830169)) (node (lf 8634058124478226456714) (lf 1053967664244621356) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 109412288167125515646877738) (lf 8855491109851092566092) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3408231) (lf 6494019607249497178132) (lf 3408231) (lf 3408231)))) (node (node (node (lf 319495) (lf 524299) (lf 855785095008075808) (lf 319495)) (node (lf 7449468967) (lf 128655075131446) (lf 7449468967) (lf 7449468967)) (node (lf 1531287650685304900) (lf 136347495432250) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 958547) (lf 891789699885613068) (lf 958547) (lf 958547))) (node (node (lf 10805715081) (lf 112159514787898) (lf 7010555475006696325162) (lf 10805715081)) (node (lf 855785096552431766) (lf 136353804124246) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 140202699612367) (lf 128649974579264) (lf 140202699612367) (lf 140202699612367)) (node (lf 3449251) (lf 936849886690279432) (lf 3449251) (lf 3449251))) (node (node (lf 101715094446217) (lf 1053965467436007520) (lf 114361960628286) (lf 101715094446217)) (node (lf 125908377182341) (lf 136347495432236) (lf 125908377182341) (lf 125908377182341)) (node (lf 108203214755541699262988326) (lf 1080981565829988424) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3350935) (lf 7010555458514021908492) (lf 3350935) (lf 3350935))) (node (node (lf 3422871587) (lf 83567716073496) (lf 3422871587) (lf 3422871587)) (node (lf 114362968260804) (lf 963870381587251254) (lf 114362968260804) (lf 114362968260804)) (node (lf 7584194637) (lf 8634112170965712289876) (lf 7584194637) (lf 7584194637)) (node (lf 3539313) (lf 114359142055956) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1138699) (lf 15436144742) (lf 8560181050895361425440) (lf 1138699)) (node (lf 62126769446957) (lf 17046683706) (lf 62126769446957) (lf 62126769446957)) (node (lf 122609976631495) (lf 1080976068271767610) (lf 122609976631495) (lf 122609976631495)) (node (lf 991349) (lf 1044931878828441648) (lf 991349) (lf 991349))) (node (node (lf 12013756563) (lf 119855827861568) (lf 882806693846089776) (lf 12013756563)) (node (lf 69823350956091) (lf 131956697071716) (lf 69823350956091) (lf 69823350956091)) (node (lf 193520556703776) (lf 1035945568885194816) (lf 193520556703776) (lf 193520556703776)) (node (lf 3260687) (lf 108860778528776) (lf 3260687) (lf 3260687))) (node (node (lf 119857170497674) (lf 1144042956669141003) (lf 130855037943876) (lf 119857170497674)) (node (lf 127008023109831) (lf 1026932871938015276) (lf 127008023109831) (lf 127008023109831)) (node (lf 1071983720075411622) (lf 1053967664244621384) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3457357) (lf 8560172032700990390284) (lf 3457357) (lf 3457357))) (node (node (lf 10773348923200854310916) (lf 9150503878454858579992) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14027448519) (lf 918834384642572342) (lf 14027448519) (lf 14027448519)) (node (lf 110621361578709332299202606) (lf 8486529212276024311894) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 3375485) (lf 8560054944608236683286) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1335431) (lf 10201653272) (lf 7231844337501482516506) (lf 1335431)) (node (lf 58827831894059) (lf 9150620972045170425880) (lf 58827831894059) (lf 58827831894059)) (node (lf 132506252353743) (lf 8634040096878999814198) (lf 132506252353743) (lf 132506252353743)) (node (lf 8855513644349823500462) (lf 9150666044325327929434) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1187979) (lf 116557561364524) (lf 7305766427282834440228) (lf 1187979)) (node (lf 1466533) (lf 15704342600) (lf 1466533) (lf 1466533)) (node (lf 122060489244874) (lf 1080983764853276730) (lf 122060489244874) (lf 122060489244874)) (node (lf 2039992) (lf 81372987424776) (lf 2039992) (lf 2039992))) (node (node (lf 84023517438318590189256710) (lf 131950724382792) (lf 999903583229689918) (lf 84023517438318590189256710)) (node (lf 4765294659) (lf 1008906378532012076) (lf 4765294659) (lf 4765294659)) (node (lf 15772442787) (lf 1144040757645852736) (lf 15772442787) (lf 15772442787)) (node (lf 3162407) (lf 6125012663782550487052) (lf 3162407) (lf 3162407))) (node (node (lf 12819112095) (lf 128653061865496) (lf 12819112095) (lf 12819112095)) (node (lf 58829979623499) (lf 1144031961552699436) (lf 58829979623499) (lf 58829979623499)) (node (lf 136355549880550) (lf 9150548943038434689100) (lf 136355549880550) (lf 136355549880550)) (node (lf 3342687) (lf 84672327663636) (lf 3342687) (lf 3342687)))) (node (node (node (lf 11074084997) (lf 1080947482513244184) (lf 8560145018799807512602) (lf 11074084997)) (node (lf 59926403915789) (lf 15704342572) (lf 59926403915789) (lf 59926403915789)) (node (lf 6107586627) (lf 9150666024534118629430) (lf 6107586627) (lf 6107586627)) (node (lf 13577312604388730732592) (lf 9150666050922397696102) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1140957193) (lf 136348770959404) (lf 1071957877524906022) (lf 1140957193)) (node (lf 101717107957927) (lf 125358553464916) (lf 101717107957927) (lf 101717107957927)) (node (lf 105785658228184424395685918) (lf 1117021358502264890) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 140203773386943) (lf 6272631650169745866760) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 13745439023113) (lf 1117009265149542484) (lf 15570763880) (lf 13745439023113)) (node (lf 55531042054213) (lf 136347495383084) (lf 55531042054213) (lf 55531042054213)) (node (lf 127558718603460) (lf 1008922871206674504) (lf 127558718603460) (lf 127558718603460)) (node (lf 3408183) (lf 8781370831999322030092) (lf 3408183) (lf 3408183))) (node (node (lf 53330676293649) (lf 819738699360550936) (lf 53330676293649) (lf 53330676293649)) (node (lf 44535388921869) (lf 1053968763756265516) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407411765419) (lf 9372026965513663807564) (lf 131407411765419) (lf 131407411765419)) (node (lf 3391851) (lf 855785094202769428) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1368199) (lf 13691347020) (lf 12349341728) (lf 1368199)) (node (lf 12819243183) (lf 524346) (lf 12819243183) (lf 12819243183)) (node (lf 117112149942421) (lf 119852807815226) (lf 117112149942421) (lf 117112149942421)) (node (lf 974931) (lf 891797396467007514) (lf 974931) (lf 974931))) (node (node (lf 14027071633) (lf 125351036928011) (lf 12349423658) (lf 14027071633)) (node (lf 136901614297241) (lf 126458467762266) (lf 136901614297241) (lf 136901614297241)) (node (lf 9371954918371161194702) (lf 1053954470104891456) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3383707) (lf 7231979435594699227144) (lf 3383707) (lf 3383707))) (node (node (lf 828750302635278484) (lf 1053967666459263076) (lf 127556100358206) (lf 828750302635278484)) (node (lf 1026937276495052932) (lf 117653516124204) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 128108608643239) (lf 1026940568519524424) (lf 128108608643239) (lf 128108608643239)) (node (lf 3473729) (lf 891813890684928012) (lf 3473729) (lf 3473729))) (node (node (lf 11476967587) (lf 1143997876692058136) (lf 11476967587) (lf 11476967587)) (node (lf 114362968211596) (lf 1035927976698921014) (lf 114362968211596) (lf 114362968211596)) (node (lf 7315497005) (lf 8855491114249139077204) (lf 7315497005) (lf 7315497005)) (node (lf 3506547) (lf 828747003898052630) (lf 3506547) (lf 3506547)))) (node (node (node (lf 614411) (lf 16107044871) (lf 8560226086891635212320) (lf 614411)) (node (lf 16107577518) (lf 14362001472) (lf 16107577518) (lf 16107577518)) (node (lf 122060220809414) (lf 1008922871206674490) (lf 122060220809414) (lf 122060220809414)) (node (lf 8121147495) (lf 999903578733396030) (lf 8121147495) (lf 8121147495))) (node (node (lf 5704425491) (lf 126453166161984) (lf 1044936280431722544) (lf 5704425491)) (node (lf 69823350956079) (lf 131956831289446) (lf 69823350956079) (lf 69823350956079)) (node (lf 123709957996704) (lf 1008926169741606976) (lf 123709957996704) (lf 123709957996704)) (node (lf 3162391) (lf 8560226073697495678984) (lf 3162391) (lf 3162391))) (node (node (lf 1812111373) (lf 1144046255808168048) (lf 114362497499206) (lf 1812111373)) (node (lf 1035945575865442438) (lf 1117004865827602476) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 57731273498697) (lf 1053968763756265544) (lf 57731273498697) (lf 57731273498697)) (node (lf 3391829) (lf 8560226075896518934540) (lf 3391829) (lf 3391829))) (node (node (lf 125355399856260) (lf 9150539907251877609496) (lf 125355399856260) (lf 125355399856260)) (node (lf 14966972619) (lf 1026920777310076982) (lf 14966972619) (lf 14966972619)) (node (lf 132507192090831) (lf 8855491115348650704982) (lf 132507192090831) (lf 132507192090831)) (node (lf 3473789) (lf 936849887629803542) (lf 3473789) (lf 3473789)))))) (node (node (node (node (node (lf 155659) (lf 3408255) (lf 107762206408726) (lf 155659)) (node (lf 10847144912193109417990) (lf 8265123213309972791320) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1712209) (lf 1144014369366540342) (lf 1712209) (lf 1712209)) (node (lf 140203907735759) (lf 8634085152666482901082) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1155085) (lf 16643981323) (lf 828755800930730020) (lf 1155085)) (node (lf 1466419) (lf 15704342592) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 1117009263874179130) (lf 1794139) (lf 1794139)) (node (lf 8523800631) (lf 5460866824533992112136) (lf 8523800631) (lf 8523800631))) (node (node (lf 14295408787) (lf 139647305891904) (lf 108863462883376) (lf 14295408787)) (node (lf 105015575691422) (lf 139653681234026) (lf 105015575691422) (lf 105015575691422)) (node (lf 7181475939) (lf 1053965465221333056) (lf 7181475939) (lf 7181475939)) (node (lf 3326231) (lf 828743704692031500) (lf 3326231) (lf 3326231))) (node (node (lf 156132798791692) (lf 100065759117336) (lf 122059347443786) (lf 156132798791692)) (node (lf 57729796874311) (lf 1035944469373550636) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129454227529) (lf 1117021358502264904) (lf 62129454227529) (lf 62129454227529)) (node (lf 3359063) (lf 6493929535256949604372) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1335443) (lf 83572212318232) (lf 6494019610548032061466) (lf 1335443)) (node (lf 129204361715875) (lf 12214255660) (lf 129204361715875) (lf 129204361715875)) (node (lf 1080987069898670284) (lf 9150566945342316298294) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 62129856946225) (lf 9150621011627589025888) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1302667) (lf 125351036813323) (lf 122056797306916) (lf 1302667)) (node (lf 12416491669) (lf 117661435084876) (lf 12416491669) (lf 12416491669)) (node (lf 1826911) (lf 1117015860944044090) (lf 1826911) (lf 1826911)) (node (lf 1007707) (lf 82472499068936) (lf 1007707) (lf 1007707))) (node (node (lf 118209782161559) (lf 1026932874555457612) (lf 1044942878038360132) (lf 118209782161559)) (node (lf 15235326147) (lf 1144014369366392876) (lf 15235326147) (lf 15235326147)) (node (lf 59930162520133) (lf 954875276826345544) (lf 59930162520133) (lf 59930162520133)) (node (lf 3326247) (lf 7305604284502109274124) (lf 3326247) (lf 3326247))) (node (node (lf 12819095703) (lf 83567715909656) (lf 12819095703) (lf 12819095703)) (node (lf 129206375243971) (lf 1080983764853276716) (lf 129206375243971) (lf 129206375243971)) (node (lf 61030211084331) (lf 9150593979034708475980) (lf 61030211084331) (lf 61030211084331)) (node (lf 3514795) (lf 7231844334202947633172) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074183301) (lf 1138732) (lf 91270202834976) (lf 11074183301)) (node (lf 3288719403) (lf 12214337590) (lf 3288719403) (lf 3288719403)) (node (lf 14698602707) (lf 116553870213178) (lf 14698602707) (lf 14698602707)) (node (lf 132507124957392) (lf 9372063014101892137072) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 3288604689) (lf 981884783653765174) (lf 8560172046994641551398) (lf 3288604689)) (node (lf 105015642841255) (lf 139652204838996) (lf 105015642841255) (lf 105015642841255)) (node (lf 140202833862871) (lf 112155286896704) (lf 140202833862871) (lf 140202833862871)) (node (lf 140203706269886) (lf 91268592222216) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 84122774184073) (lf 1026940571136852058) (lf 8560172060188781084734) (lf 84122774184073)) (node (lf 97926681079912863791333380) (lf 117653516058668) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 1117009263874179144) (lf 1892455) (lf 1892455)) (node (lf 3391803) (lf 828755799320117260) (lf 3391803) (lf 3391803))) (node (node (lf 123156108132504) (lf 83567716024344) (lf 123156108132504) (lf 123156108132504)) (node (lf 12249124497688531386380) (lf 1144042956669141036) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 129207784521898) (lf 9150566961834990714964) (lf 129207784521898) (lf 129207784521898)) (node (lf 3342703) (lf 104463537258516) (lf 3342703) (lf 3342703)))) (node (node (node (lf 9740205138888510980100) (lf 15033171975) (lf 8191210140623480274976) (lf 9740205138888510980100)) (node (lf 12819226791) (lf 14630469690) (lf 12819226791) (lf 12819226791)) (node (lf 14295793812) (lf 131948912115770) (lf 14295793812) (lf 14295793812)) (node (lf 811059) (lf 936836691275677728) (lf 811059) (lf 811059))) (node (node (lf 10134659219) (lf 131950455947322) (lf 8560172049193664806954) (lf 10134659219)) (node (lf 11585104751532957909034) (lf 125359358771296) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 9371950412022486253726) (lf 981901273039798336) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3178765) (lf 8560145008904202862600) (lf 3178765) (lf 3178765))) (node (node (lf 6107389979) (lf 1080990363735162982) (lf 8560181070686570725444) (lf 6107389979)) (node (lf 47834058006599) (lf 128649974579244) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407143526567) (lf 1144034160575987784) (lf 131407143526567) (lf 131407143526567)) (node (lf 3162439) (lf 7305766414088694906892) (lf 3162439) (lf 3162439))) (node (node (lf 15235080355) (lf 1035911484024619032) (lf 15235080355) (lf 15235080355)) (node (lf 5302214727) (lf 954863182198341686) (lf 5302214727) (lf 5302214727)) (node (lf 69826572574823) (lf 9372062998708729348180) (lf 69826572574823) (lf 69826572574823)) (node (lf 3424633) (lf 6272631657866327261206) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539327) (lf 122055857782806) (lf 77978150488493595035746308)) (node (lf 819750800901554310) (lf 8634085116382599184408) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 62128917192781) (lf 8043735279319965663286) (lf 62128917192781) (lf 62128917192781)) (node (lf 131407411994799) (lf 9150612001129799385178) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 79174300680324) (lf 17046790270) (lf 8560054952304818077732) (lf 79174300680324)) (node (lf 1466531) (lf 13690830920) (lf 1466531) (lf 1466531)) (node (lf 12765696389844703002650) (lf 1080981565829988410) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2039929) (lf 6272523563778688778248) (lf 2039929) (lf 2039929))) (node (node (lf 14295408773) (lf 116557561364552) (lf 127555160834096) (lf 14295408773)) (node (lf 1144019320927797406) (lf 100059450884140) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15772459235) (lf 1053967664244621376) (lf 15772459235) (lf 15772459235)) (node (lf 3391773) (lf 5682272791614206427148) (lf 3391773) (lf 3391773))) (node (node (lf 2080595991) (lf 112160387203096) (lf 130855843250256) (lf 2080595991)) (node (lf 44535120437257) (lf 1144030862041055276) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835916005) (lf 1144050653250650184) (lf 136904835916005) (lf 136904835916005)) (node (lf 3359067) (lf 6125012668180596998164) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1409359877) (lf 954846693215076376) (lf 8560081968405024210970) (lf 1409359877)) (node (lf 128654337392778) (lf 13690830892) (lf 128654337392778) (lf 128654337392778)) (node (lf 1080987069898653840) (lf 8855464076158700388406) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 62129722695761) (lf 9150621013826612281444) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1433735) (lf 128649974349831) (lf 8560081975002093977638) (lf 1433735)) (node (lf 30239992635415) (lf 128656551526476) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332690034719) (lf 1117018059967332410) (lf 53332690034719) (lf 53332690034719)) (node (lf 208915397509228) (lf 84671522357256) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 6715326495144419672198) (lf 1117004867103031372) (lf 1071965575314260038) (lf 6715326495144419672198)) (node (lf 14161633475) (lf 116553870164012) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076773038304280612) (lf 1035940071326974024) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3375405) (lf 828750301761896460) (lf 3375405) (lf 3375405))) (node (node (lf 1318945) (lf 1008889885857513496) (lf 1318945) (lf 1318945)) (node (lf 129207314768067) (lf 1080987063388209196) (lf 129207314768067) (lf 129207314768067)) (node (lf 109412288176133265261609034) (lf 9371972922318135263308) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3457381) (lf 8560009907512451268628) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1105927) (lf 475147) (lf 7453277327278972731424) (lf 1105927)) (node (lf 4228243499) (lf 119858981978166) (lf 4228243499) (lf 4228243499)) (node (lf 14698569875) (lf 126450682822714) (lf 14698569875) (lf 14698569875)) (node (lf 132506722107568) (lf 792710508083281932) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 10805715085) (lf 1116992772475125814) (lf 127554489745446) (lf 10805715085)) (node (lf 855785096552530086) (lf 126458199326806) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 122610245099727) (lf 123151745351744) (lf 122610245099727) (lf 122610245099727)) (node (lf 3227907) (lf 855785093397463048) (lf 3227907) (lf 3227907))) (node (node (lf 101715094462601) (lf 1117012563684425818) (lf 8560181067388035842110) (lf 101715094462601)) (node (lf 125908377247941) (lf 126450682822700) (lf 125908377247941) (lf 125908377247941)) (node (lf 65428391780423) (lf 1026938369496236104) (lf 65428391780423) (lf 65428391780423)) (node (lf 3522875) (lf 93467883945996) (lf 3522875) (lf 3522875))) (node (node (lf 2617548835) (lf 1080947480969297944) (lf 2617548835) (lf 2617548835)) (node (lf 114912724082829) (lf 100060390441014) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315742797) (lf 8855464092651374805076) (lf 7315742797) (lf 7315742797)) (node (lf 3457393) (lf 107762072190996) (lf 3457393) (lf 3457393)))) (node (node (node (lf 79174032212100) (lf 15301640199) (lf 7674737335355692335136) (lf 79174032212100)) (node (lf 1450033) (lf 15704342586) (lf 1450033) (lf 1450033)) (node (lf 12618104422856248672326) (lf 981896874993221690) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1859763) (lf 101166881873968) (lf 1859763) (lf 1859763))) (node (node (lf 10403111059) (lf 139647305891898) (lf 127554758180906) (lf 10403111059)) (node (lf 1564735) (lf 139653010145376) (lf 1564735) (lf 1564735)) (node (lf 193520556818464) (lf 1117009263874179136) (lf 193520556818464) (lf 193520556818464)) (node (lf 3162383) (lf 107761266884616) (lf 3162383) (lf 3162383))) (node (node (lf 86871821664394) (lf 1080992562489983082) (lf 8560226106682844512324) (lf 86871821664394)) (node (lf 98531217821735768226848774) (lf 963882476215304236) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1071984270166999206) (lf 1117015860944044104) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3342663) (lf 8560145011103226118156) (lf 3342663) (lf 3342663))) (node (node (lf 1351717) (lf 8265060162915189489688) (lf 1351717) (lf 1351717)) (node (lf 7449731143) (lf 1035927976698970166) (lf 7449731143) (lf 7449731143)) (node (lf 69826438291535) (lf 8855419057754612645974) (lf 69826438291535) (lf 69826438291535)) (node (lf 3539321) (lf 91269531746326) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1335429) (lf 126452897726475) (lf 6272613645666841002010) (lf 1335429)) (node (lf 8486322024707295297670) (lf 8855464059666025971736) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 101553901283135817486237712) (lf 9371900852629469298742) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 140203773452463) (lf 8855491117547673960538) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 385035) (lf 9328656428) (lf 12349374500) (lf 385035)) (node (lf 1515699) (lf 15033172040) (lf 1515699) (lf 1515699)) (node (lf 122610245066907) (lf 1026940568519524410) (lf 122610245066907) (lf 122610245066907)) (node (lf 206716307144808) (lf 5903624711100845686792) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 47832447000599) (lf 128652189450312) (lf 909831590682116158) (lf 47832447000599)) (node (lf 175926223028256) (lf 954863182198259756) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504007363) (lf 1053968763756265536) (lf 15504007363) (lf 15504007363)) (node (lf 3391779) (lf 6493929530858903093260) (lf 3391779) (lf 3391779))) (node (node (lf 6375858207) (lf 123155503644696) (lf 6375858207) (lf 6375858207)) (node (lf 1663051) (lf 1053959967663112236) (lf 1663051) (lf 1663051)) (node (lf 1117024664621465828) (lf 9150539935839179931724) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3490139) (lf 7231817312605183361044) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2483200005) (lf 1008889888475185176) (lf 7305766421785276301338) (lf 2483200005)) (node (lf 59926672416811) (lf 15033172012) (lf 59926672416811) (lf 59926672416811)) (node (lf 5704933443) (lf 9150620988537844842550) (lf 5704933443) (lf 5704933443)) (node (lf 13577312605488510992464) (lf 9372063007504822370404) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1695919) (lf 131950455947308) (lf 936849888703545382) (lf 1695919)) (node (lf 11437512784544503578646) (lf 117661971955796) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 69825364451407) (lf 1117019159478976570) (lf 69825364451407) (lf 69825364451407)) (node (lf 14093884496544902529086) (lf 7674566185375712411656) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 7896026205551422750854) (lf 1035944471856726100) (lf 13960151120) (lf 7896026205551422750854)) (node (lf 55530505150531) (lf 126450682773548) (lf 55530505150531) (lf 55530505150531)) (node (lf 128108474425509) (lf 1144026463994478664) (lf 128108474425509) (lf 128108474425509)) (node (lf 3211569) (lf 7453205258689818394636) (lf 3211569) (lf 3211569))) (node (node (lf 4362346513) (lf 1116976278525018136) (lf 4362346513) (lf 4362346513)) (node (lf 8634058123378647646346) (lf 1080989262411497516) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 109412288176132714901618730) (lf 9150639015030982262860) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3457383) (lf 7305676346494193844244) (lf 3457383) (lf 3457383)))) (node (node (node (lf 581639) (lf 1138752) (lf 882806692772347936) (lf 581639)) (node (lf 7449600047) (lf 131953610063926) (lf 7449600047) (lf 7449600047)) (node (lf 1531287650685304852) (lf 112155286896698) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 958515) (lf 1044912087619141644) (lf 958515) (lf 958515))) (node (node (lf 11879456905) (lf 119855827861562) (lf 7453277332776530870314) (lf 11879456905)) (node (lf 855784546461073558) (lf 139652339056726) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 140202699612319) (lf 131948912115776) (lf 140202699612319) (lf 140202699612319)) (node (lf 3482023) (lf 12349145096) (lf 3482023) (lf 3482023))) (node (node (lf 101715631349897) (lf 1080987065200279648) (lf 8191291221909447508030) (lf 101715631349897)) (node (lf 1026937276964839618) (lf 139646432968748) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 108203214782563847118569510) (lf 1117010363385823304) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3375425) (lf 96766418878476) (lf 3375425) (lf 3375425))) (node (node (lf 6644097059) (lf 1026904284635594776) (lf 6644097059) (lf 6644097059)) (node (lf 936861435992506508) (lf 981884780365168694) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7584194605) (lf 8855473099850629562452) (lf 7584194605) (lf 7584194605)) (node (lf 3359091) (lf 122055723565076) (lf 3359091) (lf 3359091)))) (node (node (node (lf 106507) (lf 15435874315) (lf 8781541979780278698016) (lf 106507)) (node (lf 62126769446929) (lf 589888) (lf 62126769446929) (lf 62126769446929)) (node (lf 122609976631447) (lf 1117004865827602490) (lf 122609976631447) (lf 122609976631447)) (node (lf 958565) (lf 104465953677374) (lf 958565) (lf 958565))) (node (node (lf 14161240211) (lf 119856096297024) (lf 891813893100847152) (lf 14161240211)) (node (lf 35738356211759) (lf 136354743648356) (lf 35738356211759) (lf 35738356211759)) (node (lf 123710025113761) (lf 1053959967663112256) (lf 123710025113761) (lf 123710025113761)) (node (lf 3293455) (lf 8560181037701221892104) (lf 3293455) (lf 3293455))) (node (node (lf 981871590588432522) (lf 1144042957541720170) (lf 8560289157077627813956) (lf 981871590588432522)) (node (lf 963883583311200390) (lf 1035940071326973996) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1908841) (lf 1080989262411497544) (lf 1908841) (lf 1908841)) (node (lf 3490125) (lf 108861046964236) (lf 3490125) (lf 3490125))) (node (node (lf 1315106069256880132) (lf 9371864807339775852568) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 14966989007) (lf 963870381587365942) (lf 14966989007) (lf 14966989007)) (node (lf 110621361574202983892762670) (lf 9150611998930776129622) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3391869) (lf 96767089967126) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1597575) (lf 10200743947) (lf 7305631313796454940698) (lf 1597575)) (node (lf 58827831861283) (lf 8855491081263790243864) (lf 58827831861283) (lf 58827831861283)) (node (lf 132506252353741) (lf 9150548930943806783542) (lf 132506252353741) (lf 132506252353741)) (node (lf 9372026984762365821102) (lf 9372026973210245202010) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1187975) (lf 117657073008684) (lf 104464611000356) (lf 1187975)) (node (lf 1466517) (lf 16107044936) (lf 1466517) (lf 1466517)) (node (lf 122060489244826) (lf 1117012562409111610) (lf 122060489244826) (lf 122060489244826)) (node (lf 16712007864) (lf 8559955857719852957704) (lf 16712007864) (lf 16712007864))) (node (node (lf 84023517546408279848181766) (lf 136348770959432) (lf 1044939579503476798) (lf 84023517546408279848181766)) (node (lf 5033746499) (lf 1026920777309929516) (lf 5033746499) (lf 5033746499)) (node (lf 8634112179769926238370) (lf 1080992560946430016) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3211559) (lf 6272586616372495335436) (lf 3211559) (lf 3211559))) (node (node (lf 14966595743) (lf 131951596797976) (lf 14966595743) (lf 14966595743)) (node (lf 113813212455107) (lf 1008926169741606956) (lf 113813212455107) (lf 113813212455107)) (node (lf 136355549880548) (lf 9371909871923351961676) (lf 136355549880548) (lf 136355549880548)) (node (lf 3375457) (lf 6272613642368306118676) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13221568645) (lf 1116976279532273688) (lf 8560172040397571784730) (lf 13221568645)) (node (lf 11068532859376786292772) (lf 16107044908) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14430150867) (lf 9372026953419035902006) (lf 14430150867) (lf 14430150867)) (node (lf 132507192074449) (lf 9372063008604333998182) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 2214731789) (lf 139646432804875) (lf 7305766428382346068006) (lf 2214731789)) (node (lf 101717107957911) (lf 126458065109076) (lf 101717107957911) (lf 101717107957911)) (node (lf 123710025195735) (lf 1144042956669141050) (lf 123710025195735) (lf 123710025195735)) (node (lf 17114710238) (lf 6493992579054663139336) (lf 17114710238) (lf 17114710238))) (node (node (lf 18143619768329) (lf 1008923973335646294) (lf 15973417070) (lf 18143619768329)) (node (lf 46734143692805) (lf 139646432919596) (lf 46734143692805) (lf 46734143692805)) (node (lf 127558718603428) (lf 1026937269984591944) (lf 127558718603428) (lf 127558718603428)) (node (lf 3424567) (lf 7010501415318493364236) (lf 3424567) (lf 3424567))) (node (node (lf 123705863954585) (lf 819738699897421848) (lf 123705863954585) (lf 123705863954585)) (node (lf 59928551710733) (lf 1080990361923141676) (lf 59928551710733) (lf 59928551710733)) (node (lf 129207851638955) (lf 9372062994310682837068) (lf 129207851638955) (lf 129207851638955)) (node (lf 3441003) (lf 936849887495585812) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1630343) (lf 14228185172) (lf 1044936279357980704) (lf 1630343)) (node (lf 16040468655) (lf 589882) (lf 16040468655) (lf 16040468655)) (node (lf 14295908548) (lf 123151745351738) (lf 14295908548) (lf 14295908548)) (node (lf 974899) (lf 792721503199559712) (lf 974899) (lf 974899))) (node (node (lf 14027202705) (lf 125353654517818) (lf 1044936280029069354) (lf 14027202705)) (node (lf 16711622809) (lf 128657491050586) (lf 16711622809) (lf 16711622809)) (node (lf 8265145767599913156766) (lf 1080976068271767616) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3178761) (lf 7305766411889671651336) (lf 3178761) (lf 3178761))) (node (node (lf 828746454143238280) (lf 1080989264223535204) (lf 130854635290686) (lf 828746454143238280)) (node (lf 8412670172895966150788) (lf 119852807815212) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407277777095) (lf 1035947767908483144) (lf 131407277777095) (lf 131407277777095)) (node (lf 3506497) (lf 936849886958714892) (lf 3506497) (lf 3506497))) (node (node (lf 12013838499) (lf 918817891968155672) (lf 12013838499) (lf 12013838499)) (node (lf 5436465227) (lf 1080963973643714614) (lf 5436465227) (lf 5436465227)) (node (lf 1957999) (lf 9150639019429028773972) (lf 1957999) (lf 1957999)) (node (lf 3539315) (lf 6493974572352735019030) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1155211) (lf 16107044875) (lf 8781587015776552484896) (lf 1155211)) (node (lf 131953275027600) (lf 14630469696) (lf 131953275027600) (lf 131953275027600)) (node (lf 122060220809366) (lf 1026937269984591930) (lf 122060220809366) (lf 122060220809366)) (node (lf 8121147479) (lf 1044939575007182910) (lf 8121147479) (lf 8121147479))) (node (node (lf 5704458261) (lf 128652189450304) (lf 7231979457584931782704) (lf 5704458261)) (node (lf 69823216705591) (lf 136354877866086) (lf 69823216705591) (lf 69823216705591)) (node (lf 123709957996704) (lf 1026940568519524416) (lf 123709957996704) (lf 123709957996704)) (node (lf 3211543) (lf 122054918258696) (lf 3211543) (lf 3211543))) (node (node (lf 2214764557) (lf 1144046255204073483) (lf 8560226107782356140102) (lf 2214764557)) (node (lf 8486466157489704943750) (lf 1144026463994478636) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642343) (lf 1080990361923141704) (lf 66528037642343) (lf 66528037642343)) (node (lf 3424597) (lf 122055186694156) (lf 3424597) (lf 3424597))) (node (node (lf 30239724199971) (lf 8043744270026546003992) (lf 30239724199971) (lf 30239724199971)) (node (lf 16040714443) (lf 1035927976699035702) (lf 16040714443) (lf 16040714443)) (node (lf 132507192090799) (lf 9150639020528540401750) (lf 132507192090799) (lf 132507192090799)) (node (lf 3506557) (lf 12349259798) (lf 3506557) (lf 3506557)))))))
set_option maxRecDepth 524288 in
private def p39306 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x472188c2cd06210ee604283b8a5bf2bec57e85e316014b7602e825b01711de61fb84e680170ac400544178ef2105a93dd27b01351be637c809aa5330a9c168527580a204fc08e46ef8dde026a3ecd27504091d463a8809a8e4b1fe43ec866a8ddb1bb43924a4585ea291239cc05100620192371c6e30e714a0609f80c30492002a372c2d905a1002e02886e50f361c94101800b00064a02372c0510dca1c1494c47518dea1f0c3a8427f8c8a09fa378c00f01361bc4366472d8f361cb2118c08304614b6e12f8622a3a719048e952d981ce4ad23b7c7550edd1b9e373809aa5af097c32352d5a5920c6a944c1db25114b4e21d84a9091d49a602e9268a5a30974186422180f60882960c67525814b3e17a8314a59b201c3a3c7f90e8d1bb63cd86eca597034413d52a380fe034495152c98fce1d6a963c25b041d1a4e34992c58d5e1f943fc87f68d2b19d421a86948db31b643c1526984b649a2961c42f09dd4b0633d86928f23201c3abc7f90f211c06380872a8e8b1d1440287568fcf1fa43f346f78dee026a3bec7f90ef94afe18a86dd8dba1d1295ec41f0c991ae634284b10d714aee14482ff05d14ae6067926c900720144019252a56f0fe405c46d1819a1b4295ac05b034e0b0c09752b384461ca604d86f10e514ac601e91fe8e431f8439046e38fc21b8a955c05525554abe029809b251e0482956c8050e891cde394873704f101b601d806ca55700bc03246e98fe61ba239ac73504f146f633586af237a1f5a954d2a50d714a9e33a9253254b1abc8de8802a4fb19ac93e87a8a547010c047529d80f601540e9929d04461c7c38ec7f30e511b9e37787f10dcd1b4e060823b04f11b4603f8039011d1b2e3b7809b0da61be2002c71d0e4a1b2c36886df0eda0012379c6f3013500160028066a543026c1b686f30ed31f843b4529f87fa139a94ec1d304094a6e581821b14e14a66032800102354a5e01e91d4a52b1ba439bc7f30e6d4a4e04283f301714a46947809aa51b4a3404d47018fc21c02947c7010fc21bca946c6f523ee046a002c00506d949b603f926c8dfb1fc437e528b80a600c4061813f00ca49be04d926f0dbd4a26133805d0582083a93fd27f0e394a1e0c7811aa50b1fc438e406b80b201aa118c1dd04611d9e3f887668de31fcc378527ba4f61bda0b9c08102e54a0e050827a8e47039c09747038e061f0c39152818236019437e927f8fe21b7a37dc7f30df549f640287d6a4e7020c93951eb810a47aa93dc20324f31b443925277900e1ef63fc87bca4eb1c9404d86d10ded49ce131822c82ef02040bb527183a6080a0bbc0ef02ed1cd604d873524df1fc4377526d8082023a935c0a101460c42934c1db041d499e16d869aa4cb017413381db04211f3e31c86d78dae1f3a931c67b0d6e46b43485261807e473292fc08102ed46be20084e6861719ec8d74309861602cc184525d816a0c323a1c6010d811b6e36d874283cb07940f386728d2b115c3c186950db31b643f6525b836a13ba3abc757062d496609382d2a4af19f42c18690a4ab059c0c052538cf648e2915d22b0e891b563f386d50eb60c52928c0dd0391493e344836908dd48ee0d5830d016e1392278c6af09e248ec3fb524d85b61a72925c7a50db249263af8316a48f077c01646dd8dba1d5a922c6870d71490e18b82b724831d5c39dc8050e7548fe276923d8efa48ee3fc87a0a4731a8c35c5237821a118291ac6750d2948ce08b82b68fb71f6c33547118e221dfe3f4877e8f1f1e3c402870c8e171b6438552318f2e1e9c3a6522f8ef648b6402878ea45720143f152298b221a62913c0db04f5489636a873f056d488e247866b0f261fa43ed522188de487e3bd8787900a1e1a90ec6732437009c014851ea43307ac132822aa42f1a3408b8470a42b098c114521384c208aa908c34f07a9483e1d483d4a41b1a8c35a8637100620143e4520b89da10be3f387e90f45109e21380a5085d482633c843308a9481e00a802906b148167b9823b2209480e04181dd04c608aa900c1dd045147fe02c8070a3a30ca48e851fd810a0fec19483b8a3f73bec1c38ef480db016406a815100d947e63b591f78f861c0a8fac37923e7156c33951f1815602c401645338cee14cc8f7c6af0f5a1fa43fd41df83be078433951ed80be0fec1bb51eb87fa0ee28f4c0d50336052c0e151e78c8e193c12f91e5880a02e28f1c0ed08a14786336847ea3bf067c26f51dd864a0c9c1508672a3b705140738110a3b3027c0e6c0ad0391071e0e680a1038d475e05981c880df016406b806ea3ab016403751d381b60a0a8e8c08507f60ec28e4c085064647228e7c3f509c3017c190837889bb138405a84dca39b016406c806ea39701641fa8378a3930f341f983b0a38f0fd41bb51c58d5e0c543fb87f90eb1470e0fd81f900594706353839d0b9e46fe24686af0f1e46f640287f4a377099411651b983c608a28dbc6750d2614bc8dac7e50f571fe43d551b38d5e1ccc3e887fca3631a9c1ce8492a35f1a4c35b91ad8fc646ae4028802a35319d433f869485bb0b7434e417181ee05c28d3c6750d021a528d2c443088a00b28d1ca3f0ba22c0a8d0c5d704ea18f28cfc6a905120bc4173519d8d4e12a421d848ca33717541e2519984ea175c11f46918cea1a428cbc40d0826369a1cac3690729) (ReplayFast.packedGroup 6 0x4e7e287853ea73b1dd43ca539b80fa01ec9c653998fce1efa9cbc07900ee4e560dc8182a7274b4c3c993918fce48d29c7c3f7084a02e29c6c5070b694e2e1ff861ca71310d4249476980aa1db43b492790de60024102538780fe033c05c538586420dda9c1c3b507720c8c1ee52e981ba4ba29c0c31f07164dfe1b692e3a5c601429bec5150b814dee8839379870a44129bbc25d26894dd604084cb098602e400d925e899f133c223849c892f0684077816e82e3125c0b8537381ea05ba9b8c0d726df00fc8ea536d83260ac408d536b888e12fc24e536981d24d9e0cc816ea6cb0c8423d930ea6c705bc0b980f709391cde11981d10e6d4d8606b8072844b09340e982e3056208929afc0df05051d4e28e8752a6bb097c9aa45658aca19ca9adc51f0ce54d6606d81c2a6af02cc0e153558c860a0a9a9c0db038602cc13d5117865a0cac339472980f6093c17187288e070ac407192710e06046a7fdcffb222d4d468fa8358a69f0fd41bc534d887e117a9a5c7ad0f2612329a4c6070d7d4d1e21a848ca50702cc941527f839e1ce493f8202a68b037c13f534388020dfa9a0c0d124d94cfe02d81a701714cf627b81caa677131c361530b83364c2a99cc1a9025d4cde30886bea66b00440475333802a01aa998c50f0a794a062fd85c4819b4a04066532f80764752996c25f04f54bae02d92eaa6570974913532984f64c9e05b8428a64b06ac183532384ba06ac97351e583564792990c5150b8d4c7e2fe80b8a63b097413d47278eaa1c9a98dc0e7026d4c660258358a55f069c02d92aea62f47d41ae5315859219ca989c2490a9618ac2f951e584d64792988c50f0b8d4c3e200837680e300ec038530d807647fa985c14d03854c2695687dea60f00ac1ad530583be07f220bc6ef082d4c0e3a7866aa603100c27052ff807a01aa97ec30925f70c1c13586bea5e30c741b652e989ee072295dc0e7025d4aa63b086ae8e6f091c39b8222a54f1af4135830ea53b14ec1ae528b8f1a1c5a943d22d09194a061568306a4eb034c1e98090a4c71abc922c761062d47d619383250ce5466e0ce81c2900b131c35f4801807601aa3ffc7f70f4a13b2395c7770fed1c86395872124e10896112872b0e42080a3fec0d3011d0c0606781c2832f065c18046e780ee1b9a3ecc0550fb11fee35192a88ff3017c8fa400580ae00123fac18925151fce35192a686171a8c18547f183124bc23f4c05f25d11f860c492748fb7062494047d1849a4a723e3c6a925751f16351926280cf1a8c922405180a2019a032c05100c916de35285b68b671a942d945b58d4a16d22d8c6a50b6116be35285ae89231a9c248448d8d4e1232298c6770a61080e02a8202811b01dc046422380f6088a1b6c05706d90dae02b836a86e3015c1b8436f80ae0dba102c0550409081e02a82068243014c090411d80a6047208fc053023d046e029811a8f87103c8cd445b8cf2116a22cc67908b1115e33c8456844b01ec11246b58d461ad2173c6a905cd124e3538492891f1a9c24742ed8d520bb2175c6a905d50ba635482e88d2f19d434b44558cf2115235bc6a30d6d1aee35186ba8a5b19dc296452f8cee14ba3d6c7e90fb51e2e3f4878a8e7f1fa439f47098fd21c223d3c7e90f591dce3fc87f483b31fe40ec47638ff21dca398c7f90e611c3e3fc870e801f1f84007471b8fc21c6a377c7f10ddd1b263f886c88ec31d8c3b0474f8ec61d3a38ac7630e291e963d387a48f2f1e9c3cb478d8f4e1e323c1c7a70f051dde3d387768ee31e9c3b847138f4e1c4a3e0c7d10f811ede3e887b68eeb1f443ba47af8fa21eba367c8050d9d1eee40287ba8f6720143d947558eaa1f1a3cec7550f391e6e3cd87c48f331f0c3cc46cd8fe61b3238cc7f30e311abe40086ae8fef1ffc35747f58fee1aba3efc7f50d5d1f763fe86ae8faf1fec357466b8fbe19aa38bc7dd0cd51b3e3eb866a83b31c5c0ec400f8d9e003a366c6cd001d1b26364800ea4e3015493840cd81ca014c9434039819a00e403552c780ba4b1a969c6a725a51ae635186b8a433020c90c52138106484a90ac083242948060419200a38f017c8e343b1810a0ec204ac07f0129083e02e820e876702141d943b7810a0eda10bc05d042d084e02e821284230174108421580ba0852114c083045108ae041822a845b020c11651b9810646e2117c083045d0de602f8378825f016c097413580b604d209bc05b026d01ce02c8072812301fc048409380fe024a099c05b026504c602d813082e302040b8416f810205ba0bac08102e90dee02f837a86fb017c1be437780be0dda96cc14925b147b619491ec80df00f403752f981b24a5a957c26b256d4aae02d819b029a04ba391c19b00b6051439147538a3600b2399c7d10e651d4606292aa811f01fc047407180b2055403844b7808612ce03f80cf011d0c0625992af024212dc3828753060112ce25a84b30ea20c021bfc05f06fd4bde0cf84e6a5eb138c27292f3888e128a85ac5fb0d891d4e3cd87529ff742d41588ffaa5e3038c09d811aa5df00a41af52ed81d200b2975c19b017146ee0ed81fc8e531ca411246f5810646ea04dc6f501354ba606f83f501714b9e06f83f701711b9e373808ca5cb28ac51482f514854b8e3b386dea4e3093493852e18106096405c43b5810a0ed2947c09b251e)) (q (ReplayFast.packedGroup 6 0x23bca4488e4a98f19d49d754c5a1be3d8c11a90fca987021404185e90b8a2392a60c0ff283952fe1778742a97b0bbc36054bb84763d1a7c2c5cf1f0952e62828677237952de31f842ca96b103c3ff54b3867251eaa58d43709dd52be21f84c708fd52b68d586b6a9430214041931100fe009400994a0a95703ec22c47178e2e52a63c18454a44b177491254a7894e1fcaa52c5f90c913e4e04280830b8e21ea783cfa31f2605ec78354a186ba0f6a787c085010617642e788a9262222ca782cf0524860b8c78743eb87d6527e2fa948d8f361bda185c67505fe0c2a787c07f01023c3c9215091847208cc7aa4f3f9e7e08d48484f9f810a01fc20f83d89f23021404084c309413c160418f911e0a05ec0be8f9e9e0b3e4403f80831e0a05e479652338aee14fa912c085010617442ed948ca15b0e742465015886a115a78ec08501023c727f9c68d24653f6e10d839d21c63fcc15890ac9f0b141c10d839d0b693c7622084a29e1f3c741588f851fb605fc7874f8f8e7e044c15b48c39f1e48944618021014e04bc09b80a9060e527c80a94a0a947164c34c54a18d3a0a24042808129421d3c174816725e6253aa50c081101e52844a78167206152860428081088e522c2528983094e019aa4fc021014e04bc467869d202b05340a492429f1f48944618021014e04bc9fe949e9e3b01fc04090151f1e05fc78e549f919e0bc4482549d8fba1b5c31b549b8ba2086c17685b10e971f043a547cf8f9e1f72a4cc7dd292f1ebc2964f9180fe020c0408f1f202e05fc7c854958f8216c2462c2f111894e061f39380a92714242e8821b274f4e9c2d85491a54a1adaa47c7dd0dae18eaa46c9292622249aa45c0850102111c26884a4a91302140419280a90b52144b885d7116552162e585d1117551f63549464a8ef51dc2e985cd12e151de4ae85cb12bd490e03f80811e473c247915225814e008409b947f28fa48949214fa59f8e05f47b54f099e123e940be8f30a487230c46386810512044c05480a700fe0c1c47b82f124860adc78482e925571d1c39e5225a8fa230c0108167290a4aaca3b501ba44a2022791cf232035521ea4382b6a90b01fc04094851f39521e36d87eea90b40940bf8f2aa8fb029c054830728f94c260b3930905d1520e26384faa8fb0084053812f029251f44615481885a0f62a3fc08501024bcaa3ec083010240cc86e82e32235490e340828905e2490a7dec6d908ad230e4618fbc9e5305fc0bc8f28a78b4f143eb547ba7fe1152a3cc5fb0c9951de03f808128e151ce33a86910fca3e563d587730cc214ba461c021014e04bc0a4814d118604dc054807f01020c1c46894730372236c99d88ef05f63c24791cf9502fe3c8a784c17902f63c22a39c07f28e63eb4a3ac17d1e7551ce04090249f7b23444618021014e04dc054830728e6234446180a7004204dc0548307013a01fc040872303924cec47782fb20623d6c0be8fbca8e701fca39947705e251d2a3bcf5b02f64152a3ac2fb11de4cec46d81b920b951ce0409019206206e417882fb11b64cec47754719f8240cc0be8f60a8df09840f18210a8db096ca2f546b957a2a9419d8a90a8d310043fc54678d4617442f48773100e515aa32c5d104361f7c95682e6a8c707a40f58672a8c301ec12386f6a8bf076c10846c980aa073c364545da82a0ee21f4c07d07d21bbaa2dc0c1018e3a2aa2cd17109d641aaa2bc6830d6d51560ce80b8a8a7036c0cf80b8a8a3100c1be544f84b24802a26c029284e4694088544b8ba6507aa24c57f0b0615ec6bb480390061f8a8dad1b50d21511e224832d0ce550f602d943c8a63141c298544580964c5aa21c675258a469aa20c275238950fe31c86d70fd51e463c8848ea87b017c24142bb88061afa159c2b30cbe0aeaa1dc38f200d50e61338306a86f1e943fb54358b8647f2a19c267041d50c612e8306a85f03d492f542d833a0c1aa15c0a3060d4a3e029928e8443012c01641d183a208e41105429860e0c241358804a84f145c3395425816e0294108801723a9508e200837ca81b0feca06529183124a4408f428581a2024213ec285014609f2a10c2ff234e46b491c541f8a0a14baa0ec43308ad506e27794198f4a2032a0bc67b0d295056223849ea82719b429e54118882117aa07c265240150361948378a8170a9434e43618f4e1efa1abc35700320d82a04c7dd0dae18f2a03c0d3012150161918358a807164c9cf5401854614fa9ffc7830fed4ff616f869ca7f712b427753f9888211829fbc3a926d54e6e2e6939aa7eb1df43d5852d0cca11529eac5cb27a94fce2208464a7e30bd417553ef8c7e17029f6c441069e11929f5c43f08c54fa63ee87c10b694f9e336853f0a7a012c1928358a7cb10fc23053e3869e119a9f0c28d05554f7e1a78542a7bb03a40b753db883e14029ecc12705a14f5e253849ea7ab178c2d953d38efe1d229e8c50f0b814f3e1d4849ca79b1c4c3fb53cb824e11fa9e4c0a102dd4f1e289802ca78b1dfc22b53c38cf648d29e0c26306194efe20785d5078d4ef6289851100594eee220849ca77306bc27d53b78c1202e29dad2c9062d4ece0d784fc848309d412053b184d618729d7d2c524694eae9d584a0a75b0ccc1ea53ab8d864ea60d19362a74f1f043ee53a585de0c5a9d1d2ad0e194e8635786592469) (q (ReplayFast.packedGroup 6 0x7c00881532306459483880072a260d72003c05b00be40240c4805d2192007429d90a30e721b7c37e87e1023e001c15887f52296093490a90e88873094c21bc05900be3bd2129c409082a104c424838707120e0437189790d2e1f943f187ed0efa46ac3d2885f125624e4904845b08aa13bc32e8439086e10d44a68253027625a441e42539282206402e805b00b2013c7548ea109a225f491c86b50316094c2a886cb06e125a609c8189023a1c1c3b783710a8e1672495c40b08261b8c495885f10920e041c480591dde0d3c2cf485f870e0e2402c8f008dc70e241c380590dc63c0240bc2f524a51b8e371805907020e2477746e3803e0044744835d0a7616341c4838708121054209884900b2545c761885f00b20174763805b1d4e1ac474a86bd0dc6205c4b48e8b0d2e06249614e9580ba016476381cf00b63a9c0278ee303260ac4129881324f53a261c480b1015a0164a8b8ed72a263a2426f4e8b80ba0164763804f1e061b8c12a949e9d130a949fc4e879d123a5c743817b1d293a267448e8b02fa3ab2744c17f02f23a22752c05900b63a940c491d91d654dfe12a82491db61904765521f90a63b4a006c433243e493a001c00d00064dfa890c6bd05ad3e8e02d80591f45214e1c4838f2241212642c93fd109202b404f81cb00b2546475c885310395466a8a881caa2f017c02c8eff07124602a8ac05f00b60e24804813f20e1212634e82df1091542e0dc90708dc7017c02c8f030aa23bd213cc6e304f14a9e056805f00b640348be82b10aa24554953918e9093212440e485f816202b402f805b09ca542c2714849815a027c0e5869d00b20b6c42488531d712126056809f0396214c02f805b1fc604f4434884909e61204a8987a10862217c3be8456aa27017c02d9511887e1202886d193268a4432a87c0591dfd543602d805f09062182a85c44709013e8e7c48fa31d36016c02c950982763a927d1c05b1f1201647594f899f4604fc0a08f889f473e8c09e8fe090a721a40dd8852aa0f02b404f81caaa0b0bec0339503862a54063b0880ea9ff017c02e86010ae54d56057809f26a948fe91f8454a43f487c22a4849903a218408b8848a4471a2c91154fb8a1a15c2a7bc011003a07f2945c6892516493aa7ac433249e13b43c3879ea96f02c404f94b6a9bb005c10745bf8b7a16fc2b654c380b247540398013037e02e23b4c2490ed100160028204a483490418b54b38cda19c40f6548d839e09541025465807e47fa9d9c019003e00940158463a34a118a99fc40306f1384e04280830bbe16b4a6188e511c236c628a85c89a3f158ca2f4d198c1a14542b6431184ce0c42647c3230761314e0f2820e97bf063c07281208def014c0ca86f6939f11244b7c3310ce5133e1d084ce92cb52342f948e7837622de9da8696859319f4340865d0cea323c99d8805098e0bbc13582c91bde32d447588e717be314c64286150c160c1405c8cbb18ce259463a842109fa06bc0e088b7139d259632e86590b9e52ca45bc0ff062e115c1dfc77f0eb50b26647933b100a09ac33e896f12ce1a0445b8d1f060a259471c861101720b2470982ef098e197c32e86590cea059c174874d0e9e1c4c3cb86af09260e5c1df8d191b6125be647933b0d0219f440288b71a3e0c1416482ef0cbe197432c86750c2a182c70b816705d21d343a787130f2e1abc249839726762014135896f12e202e426383bf1b6a346621084fd270e0f621dfc3bf2772060a45bcc8f26760bbc340865f0cb219d4a328b23191e4cec32f86750cb20bbca3288050cfa22dc30a8bbe916f323c99d865f0cea196417794651176323c99d84c7100a09ac16485a1060a187468c865f0cea196417794650bbe22dc5d394fb16f522de99f8421116e02e299fc4fd07b222dc9c34d19877247f428b8449262a1212164cc8f2676201413582ef098e197c32c8675282a05940d182e90e8e1d6468c9465060e0b2427e81af062e2d4a68ccc8f100a19f499f8d189a3f30d43058c3a9a3334643058d1ea67f323c99d84c7282a068c177942905924ecc18b42c9991e3e4422384c7282a20149b583ff2676068c13582c9090a537402f83290c1602e421083b28593323c40283ff267609ac164933f084219cca57c3ff0b720cc41d94dfb892e11fa6f7c4c7100a4cec9f29483295e13e439182c9087e11f422f8565239d323e33e867f1bf653d46f784c30d861afc177860b191e37f433f865f0cb219d4a328b98a9eb19f433f8dfb0cbe197432d94f729ea323aa7dc6590cb653faa7ad4fb0d7e177c30594f4a9ff0e742e794fd8fba1f042d754fb85de129c0b382e929f31d343cb848ea9ef19fc32d865f0cfa37ec36085df0c1653d464747958f821e52a7acdfd02ce526c5cc54f382620b5aa78c16505d153be02d8131004202e2a76c05d0422008c05c54eb8fca1eac29652238d4e0a240b392228f1f123c3c78182a9d3180435f54e78cfa1a42a72c43f0ce5538e2cc8698a9c30cf4a6fc5070a595376223849d281a1212a6dc5af24ee1ad2a6cc33d27e9503e2879311281e1702a6bc3a907b553563bb87b0a80b14fc29e804b2809534e2ee808b0f871f743ba83ca8e571cac3e154d18bc214242d752ef802a4bbaa67c2fb062d53360228094a643021404193208f9b1e9c3e654cb8afe21e2a64c6a30d4a) (ReplayFast.packedGroup 6 0x440ad88111d720174763801d011a0ab41588ee3000e02fc78083831dde42740bf8e92800f016400580fb00b6056c75c8efb000e140441b40bf8312017402c8ec701c602c4056809f26ee3b3412480c7251e11a4235950f017e10b4a5b84e50c4a1ac474540bf815e02b404f805902f20c3c9ba8eae811b20440c4805901c602bc04f804f011a4a3406480bf018e3bec7498ecd213a3bbc1c1827f1e01023602e80591d8e092412a8ecd1e064d5477688128023033400e800b00b200444098efb07020f8477781cd03fe0fa41b280e300b2013c946807700fa3a4c77c83d101190fa602c80cb12d23b321b2c059031e494c75741ff80b2017476380af015a0ab415883071dc5073602e80591d8e02bc12482551d9a474c7814011813e002c00e80cd0022073200dc31b09ea1e943af401181c602b404f80590036004427484f71dfe06541f6846b04a61c1c3ce84bb090e497c757817d09163a4c77c83cf0121033602c800b027204ec8ec8eb880cb019400580fb1f4604e48ec406580b23b5c02f83eb00ca031405e801d07120e1406690f921ea42747a940cd80ca02f400e83850162027c066864508563d841e99124819b019405e801d0712027c008808f1ebd0196005802f00ca25f406681ff00b63ffc02c801d001603ec02d815f2a0e13dca1e913b08d620c20ffc6df0dfa1b84005802f003a03ec02e805b00b2013c0ac881106ca41747ff90b9003e1fc40c480e322620f9c18f81fe86cb016400580fb00b6056440886df0dfa1b8400e8389005e0174027905b1ffa42dc3f8818901c604741b2836703ff07fc3664253832a11ac08e41ff83fe1bba066c01d070a449200ec81900be4a7488380cd1032002c21b87390039023604f80110121007699a80fb00be00740eb801f027a0314056805f00ba013c864917b04921d4436f92e904a6460200fc01f00220f348e493f906b1007699a80e3027a0314017805f0f461d4436f86e10dfa1ba437d87190202428c7bb81cf003e004400e823b077607d4290835a803b017c00e808d1faa08d47f592152115094e0ca83e88203094c2298100a66b017c02d9008a13b004493a4feb80be016c7f5909d01c64db2066c4370016033440c504184ea0c6a066d29d00be02bc056805d00b64dec80490c9027a038c3a886df0dfa4db48a59253019a41028b1d163071e0e448bf5163a2c60e4c8b3529d815e489a93dc66d0b85001e2748006a4df1d44124926e9033002c056805f00361ce440c400789d6001a929c0ad003605ba8ecc0ad013e070a886c53d21d319b42324f8b869e3e2a442c645110913ce1c384f29faf107c4a64fd5847602327c5c50d0a793c9e0e782029ddb19044424ec58436467a760c6d90d2d3aa62f382fb28ad002e02d8ea900160a947c5400b80163b0423584a72a193b06754805f054a3f42000c3ed009e06542358815018a0924377928f0dbe00040324ea980be002c253943d00b644ac7ff846b10c125f602f897d22563a961c491369027054c4094871a2ca0e448c14845870a0e2c8b9481380be01648fd8f0082a70e241c5918c8017054c005887110260e244228ea9071602bc04f805f1d4a3b0413f83ea9d8302bc04f805d00b60a9c9a290a92106433c8088031018604fc03286df250a0a0432191950aa25232756c0af268a45ca754c2a5226d1f660e987d8908b054c42282a521f53a9627b82a5227521160a98739108a0aa41528f610476425a409c15300be204a750c219233d3a5e886918a9d2b200c960497d80b23b5a438c05910e23b5a442c0af013e0a0a43ac5bd045521c6152815290270a9489547a380be017486441d7a2fa0e4c8c1415380be054c7e8400b801621a20a9c00b10d2054c1c48fd71faa016c02c84f71f163eb40ad813f103907560eb81d50d9d1c2634886cf0fc5054e02c8e9c80170164274800b1d3a13a4005805f00b2054c1528ed289e70e0c7764153854a002c0a9805905523b020a9c00b000e204c02c84f30f461c240a1881d1dae054c75c48138016212402c88131e0207bc4be8875110a16244388e898a1a14fa4bec05d00b23b1a43ac54d10e925e6336848092d302bc04f827a902702c404f800b12d210b4a5b864500ba01641528ec526fe3b6c7658ea5039e0fbc2a880c710261f624b4c059000e0a9476a494d8b3e16744a0c50d0a8524e6282852c8017002c152893912820e2c7ec494180be3f4249cc007109215dc4428769a4161a5a005c00b000e02b489d92e9226d0fae895838b2279002e02d800b1ffe04fc82e400b800e2124058809f00be017402d8059009e058441f881122563ffc85c913720ba0e141c58189085a10a406191250d2e44f4312863f0c8a0f343f1913f21f644c48d583ef04aa154418f83eb00161da435c837092570e148914253803e004494e400780be094c003912a90bf14eca7b483d8a7607f239cc09f2669001e1528739000d20660b784398872407c0be8f34887305fc0bc8f26800f0a940038439071e0e4c1298849016202b402f805b2a2e40247e884df027a4fe441f8831105a1a5c3fac6d92411001e21c80070272541ca8a47e1827e3e2a003c007103a1ce602d80590dc747640ad46cb8cf61ad220ac3a90b81001e21c838f0726094c20484151092001c41f86970fca1df407d845b2a2620b2003c46900be)))) (q (q (ReplayFast.packedGroup 6 0x1c228ecc50d0ae9474e22c91878f061ec23d1c3ff04ca461a32ac7a30ca619542da879509251e8e3ef8eed245a1e8a8dcc331064614f28d7c1eb03ba14fa8c3c22b00560ee2787cf0f101146062bf94e6a2770ccc29e4177834205da866c585216f1dcc3f28696939f273c1dc4187a79a061a853c5050af2174ca4c509d8a123bb2848c6830bce1ad26eacddd0bce3752845c5e30bd235fa6ebc5e30bd2375a82dd1e30ce5075e225867282a7054c0eb5039886a4e249178454a04b112c0958484882f032c20b500f8b9a34127fed22d0f3d1a5607f86948ddf1bbc0b04fefa5520c627f6c42f0d2d376e2f08dda8c671e943b084f50c660c6a401c80324693fae1b485529fab14242f485b69f4b12c417a81b91f47506c35c4f7f867a48227a9c3770ae93cfe3c187ed258112f625e8d84815f02bc0164f2b83723c669da91a69e1f1f9c9604eff8bce515a0ccc19901713be602992909ddb1a949f44eaf8372013a756c6a30ee61f949604e978b9638d2745c7e50d2132a60da89d692fb4e649ea493f8cee24fa0c0c1b9030125a6132864892874b3435b493f8d4a173428393e891e739042e98e328e531a1ca10419183221ca2005c57b0015221606a94c290e3424479f470383261c0a434c0db039114c62e6853088e719fc239461b880e186a430c0331fa913ce1c584f2908b2114438485f8b9a53820cbc1a5032d0c460d383109093172ca684843818a516a41fc579289520de17d80669067067c97447f180a61fc2418c263240120b62ee8f0e90531aa4a644171834a05c240ec5bb2431206613091b8902b0ed41d9844106461192409c35b08bd20462a880028f471994249479d84ca02e236cc6d923511dbe3f386908ed3163c34c475183b6083a39cc25b04291c6e073801500524f941ae470783b6084a37ec5d30a591bee33882d28ddf04d498d8162800b034c049400380060012376c40503561af427146eb888e134423e46e989a25052371c5850afe32a2370d133228216b486f4531868214c236fc6df0dc217542e98da88dc31b7c71885d91b691b7e2e585cf0b9a36aa366cb890bae3772239c43308e51b267d2903880cb0194a3a902486e3161c1b8461b8712458a30cc4bd1b0617846c444bd8bce178c6be446d8a1a15b221bcaa10afe2a6a0a9c15323f5075e780815382a6075a1f5c47b05a50fa654c83718b162bda1b3c341067a2a3a1b2c475235d0c3e01d80e7028e044213fc1dd03f9094e220849e840f06949ee42038ce647d40ffc519005907de19091c683eb157c99f41d583c6484a0e6c0d500e5065e1fe849909c5040616f869a8163146c1d385c0815b186405b861a813f073c10181f70e321c7a02dc045011d00be03991ff014a00641bb401d8bb214b2005c67d0a0a53ac34840018162027c02e805b001600740008197005e0e141c4838b1fde401c8069011213a221478c8ff7017a02b421494b70776404c2a8885f1fda3f54376948c815b016c000801d0016065c02c8389201a03ec056900f09ee056c7f18141103902b625384fb015a027c0e1805b00ba065c7f7838b20220e14803885f1fda073c253943d071240344428ff7049204e43a881010dbd065e02d80591d4d0466375871b03e90406942820506d22182066c2a30a8502fe21a8454802310d4008408d8d6a46b491a405f8daa1a5a027d43709e9007e0c480c7251d00463be8454800f114433940018016038c00e80fb00ba016c02c8007005e0e141c4813d0002204c865916d0022056c94e910b018a1d4412486df0dc21bf494286fb0202429493f81cf055a081412992a723150046003800b027a2072000c05f0016001c09e801d070a00bc07180fb00ba016c02c804f0002056c4088011003e023441893e5098e12fc4168843106619e421a86a308aa1dec916848d091e0f9c18f818f023a1bfc38386cd0ede0dc434181d502f2411a046c00b000e04f400e805901f6016c000815b10220e2c1c2805d009e0d9c04690c51d5a41ac9bc80c3031249ba046c01d06ce0da40058007027a016407d805b0002056c408838b015e0174027909d011a3cec8419047017a4d14828875104921b7c94286ef0232081a046d25300cb05fc0bc8f2a803f00741c2800b01f645c400f909d01190046253846b287a20c2000c05f003a001c005813d01c603ec27b943d0002007c84e8011106211ac046400180be13dca1e800b000e04f400e838b070a017486291711d5a00049bc4011801603ec02f84f7287a06bc274801d000e04f41c580e300ca013c00f909d011a06541f6846b04a6004440a88f30e0e1e7434b84bb097a1fbc3b0831706360bec17e82f5018a065a046c01d07160e24005802f015e01748c990cd1efe461c74b8077063e1d4436f86e10d921bec08090a6802311ac008405f8016001c09e801d00ca017c04684a708d650f40088830811b017c003800b027a03ec02d805910921b8c41f405f800e00741c5838900be016c0468483094e1da4434408d803a001c1c4838b011a11ac23686910fda1e942768868811b002c003813d003a0e2c1c480fb00b6016449f88310d2e056c3f681af0f4a13d2008c2df1285001e005801d01f6016c02c80cd00223ae40ad800707c20d9c1f38efb10623be4a89801f105a3bbc19c882902fe0f3c7494007819a016400580fb00b6) (q (ReplayFast.packedGroup 6 0x19ec40146b98d724b5440455fb822e3f82238c43b08e157e60259304abef176c2e68bc4abe3176caf855e78c0253a432493230c8d4dfe2ed86770ee61f7c9bf87cb0f7618e411995e6abeb15ec57455f38bb617345c444718d1a045c2548470a95b0d0419e8d328a63461c2984d2b868234aa238c471091d34ae19e8d2aa73b4e741e25287a50e1ea23e4d4ad0f91548e17d85e32a45026e04d879909751e46342843b096a1e4491c55f18cee5102aefc6c32bbe137aaf7c7a7107d57b625387faa837506c91c55eb85b65472af4c04723755596ab285cb0ba217345db49ff895a12c44ff55e78a0e16c2af2c6a523de537aaf1c27523421d7418a556f84ea51043b982ef0f9655bc36055e18b0e28b2a4ac7dd0a0e5252aefc6c10f17101436144718f1611c2aeec3ff12de0ee2aedd3892bb31e542d755d780561142a64c5770d3136a6a648da8abab445c1bf553f8cee4dfa8b4c3412a7d0ef619c916d22d20ef47b94c5384d2314a1dfc3bf08b5574e91a91ad0d6d1d7636b875ca72719fc9c955d1816a10a2ae7c5df2b49573622491c2ab9703cc09954bd8bbe52f2a47c275291d572613a8a7eab8f52b43bd43b587fa0ed2ae2c4490ce550fe2f1943e8f9f09d43e755c3a45a123a3e9c7a50fa5485e21d84a9242d56b61ce91b10922199425395ad0b5d570619980beab7f0ce4a3d55bd8bc6484aaddc2750c7156e6199947a84e71ecc3e4427184e609c404d46b58ee6201c35a55b78d461a9472255b587fa0ecaad9c339241156c6223957aab5f1a943b955ad8bbe1afaad5c1dd2b0956a62868540ab4f129c36155a5894e1afa905d20b2469364e6c985dd0b9e2e226c9cd930ba22db2ad1c435091d568600b802b06b1567e23b8672ab3b10c4acc559b8cba51eaaccc50d0ce5386e3528e1a9b4b36942e785d116e536966d285dd1759565e55f858315211b3636685cb0ba22e2a608c6810cfa3042760cec108b11c8e391847ea90301fc042809d01565202acac43328f513ae8c6908309d6464a8d7c59d235d564e21183d8ab2319ec340867d1871563e1fe83ff0d7d563628485e10b61562e05284deab1341948aa84eb22b54e863f793a0a6ab4d541ed558781a610b2ac2c2590455560e05b84deab031f7c91691b0aaff0c8c1d94db99b72173c2e88b7e9b732f1c2ee8db89b6b36d42e885cb17952f0e5e185cf0ba2172c5bd4e17aafe385c2e88ba6aaff172c2eb8ba4aad355a42e885cb179155f6abe85cf0ba22df2abecbc50bba36da34fc58f0d3d483633d85e70afe4832a81d5030d6d50fea1f92c0aaf715c42b7957988060ddaabbd21305f6540aabac5e30b5e196c35b4e1b8d461a9c70d55738d4e54b2ab8c7730eb20c6aab7c5df0c7155b6198853caad339042eb8bc49b6b390c2eb8bc6978755a46da85dd178555ae19183b6aad317542eb8b788f2711bc3c5c78b0f25559eab385850b1635d2ab3ce310b123612ab2d5650bae174c5da55659c62176c5e155638cfa1a4aab0c5df0c91557e2cd864eaabb10ec2464de9895a37a2788c1171e213cd604581b31e69556e28c8672aab312d42568df2aaaf1f9ca2d55518cda5542aaac2fb0ff5554e2c48a76aaa3082c2ba46938cea1a4aaa7c44108be4fe4191804906b55536286858d0a7936ce33d867d1b65549e2849526aa531734a9452498e264922aa5c4410096011c232545785f6471293bc5e92a1a49dca2b46d58daa1a42aa4c5df04de1932aa3c5cd236a537aaa2d50d24ee54baaa1c5db0ee5550619e953fa9be52a6a5487b0aa7b10d42198df0aa770d0481c55398f361db2292c525237954de2ec9535868251eaa99c33d08a954ae1f9952aaa63012c1ae552f8bd21a0c35a552d886a51eaa95c41f076954a62e88b4ca7234b5c9c8543da87a1ec2963c017258d549e1b48583246a1fac3db8552a74b06bc9d255258ba2531a9e3c5450a7e0d4c9e352d7a5ae193aa91d50324254b6e96d864e9f4712c47d15521888e11f2a3dc67928f5547e20f84fcaa3b164434d551b883e13e2a8cc41f0c8d53f62ef94fcaa2f1a2c33b857b0d2553561e494d529bd530ea6183b2aa2b101c2ef864caa27010c04a496f865e25baa87c7dd0f825432a64c5cd2991530e05b80a52985543628485e90b5d541e04583c8a9ef191c324825b29d7037c13d54e18116090aa68c4070c9d36a66d485db0bb22de26d4cbb50bba36a2a64c5d10b9e2dd2a61c27b27fd52de04587f70eee0f22a4fc3590a8552360dc9262878f101c1e3547585f6498aa2dc57b29cd512e2e785cd1b5950f63c1845aa86f101c27c54218a1a163429f53ff87e60ffc32653e987e60eca84ec5cf21394f569ff845aa79b0ca41fd83b2a73345548a5838122894e461ff8622a48b4914407538d886a1c229bfc6a50a0e17349bdd1ef0a5d4de6135864ca6ef1a9428385cd29f94dd61f9842ca6db160c5784a0d837206cc50653698d0a12d43fd535587720fcc1ee5335836a013a217c4ef085e1a42976c08508be118419192ec9bd312c46f452e98b0a161c6c352d58cf64e42966d36909f54a9e0dc929d85e23c62948c1b9251f0bec78c5285929a1512918d23105d949be33f93aea4bf068c18650cd8ba6433290cc7c12431494e0d78316a45f4b5491a52198b9a4e32909c68705f61ada8fdc33107711c2635285090cfa) (ReplayFast.packedGroup 6 0x19dca4a53358d524cd23fac7f527855cee54d8a9d0bc22a7ab9cc5510a9644b280dc6872036019ab9bc5d91b6d5cd60f28212ae67158c270573181aa14021b5c3e7063e0daa0f5c22d045207ac2e04f87828204fc7c3572f8a1e170ab96c5fb0c915cae2fd85c2856342e4158911aab4f0bbcad35381817a4e02395c5d50e555ca616b82ef10054b4e0b392d2a2df0e148b751efa3de007292bd2c324ad5c9e09e813b1d753ef67de8690ae4b0a2417882b4ae4743a42a1552baa564e0ab11c56b2cb9537e2e696228f4716f43d148618b9a537a060c0c110c132863518ca0ad631a8cb58544d80565132946c0532519550e33b9542a7ab1aa433c93d49f2b19dc7ca5721898e13f2b8fc5730ade5c7628b8376ae3706cc38857198d7e09ac36157178c2e1b02b8ac6450b395c4e1b4912aae2353a430087430b1a4c8c324570fabce1d0ab86c04906b15c2e35e84fca56f037495b5709833a4beab83c2df038550b635f86c304d650b29dad3b50d215c1613a8318a76f181c9db56318afe58c2388c43501fe115c3889254a8a7097ca295703898613f2b80c1b909dd4b6e96d8646adff3f0476b813d1ffd5bf62568066adf7028c052861eadf3170c40c8574adef01fc04283daadeb020404284a2ad1b2114777968d1e015bcea06934f07a95bc60958978addf04ac240969b08fd5bb609582d2add759840eb56e982460b4ab73c12727965b9633882d0adc714441a6853cadc3151429f851106b102be05480ae9d47050409d8ea2adbf129c27d49bb85ea26eaa5dc50f280a52eab6ec1ab06195b6eb1f8158aca75564b298e0aad335a646924e9d8a263a72b6cc1db24b1598e1469426aa1317fcb64864c847f086c11f5329897e50527c4d663265a4ca274dcf891d66542474d56d786d2380ab6ac23306295ac635486a5197d328635386a919414ece1a693b2ad5f17742e88c72ad4717e42e153298c8e4ca4b314cdd8bba174466e54bbad265aba8b8c19d2ce6072a849c2192d4542368b89144a10f434ca5d9086a113599c325487190e243547a4823b21113d3e04296b09e833d0486c8f570472424a7a0cf41046608ec7a74f419e8208d48464b0f85f60bd458756d385ea0ba2b68d6612d9545d604e80a904f545c68b886b322e95b3e2c18b00ad9b096411656cb888e19ca97ad2f509415aee05b96baad93096412f85c2ad8f143ca1085f9289e170ab62c25904515b0e10d82e6ad830b8488d55d181425742b31d6632cce192284bd0971ec208ec87d41a1834204c2b5fc04b0a7952962c694a4ad7b59cc98e532981be4ca2996d66726595aee052827aad73077411756b7834203bc09756b588521932b0fcdf12c3e37fab59c32f08a15ac6191802cad5f4f44287966b1d3b005c015949e8fc35abc7d687e11d395abeb578ea702823f8ab57c13b027a3ae2b56c649083a5a72b55c26304555aa619783b0ad4f0b4c16781a702615a96b4895cd83ae5732b08c0a12c215a8e2ef85c289131d1c392848905d15a86093925905a25a7e1338210ad3b09ac311569b88020de2b36d66d17995a6666282f118815a5e05b830ca16f19d485b569585ea0c5ab49c50f27a2171c0ee966aad230a34339568f8436090ab46c3831de95a2e9a7933f0c955a262ee8ab4acc7193cb318648a90f19eca4393c2ad0f2a84576840b156528065008fc6acaf59843395645ac8a595ab42d6690ce55a0e17a8bcead030bc465f56718cf259c2b3fc7bb0b6159f652d8a7505e22a32522c859148a291ab3dc22f2cd64f42b3cd101213e08cc872567785a659d60798672ace7028c050830cace30bd4a33566f8ba251eab36ce4504363312769c38707263b4a9c6c675271959ae2e385ff045159a6147829100594ebe33a9591275d59861499660a4eb011493a56678146029431147098cea1c22b32d19522ba1acc8c9566387f210a2b30c2950059597e1fb842890b30bec17f8a5c8003000442c565d84d20842ae9c67b2ba5596e877915d05c6410a046c67b0119596632e8454acaf315417f8bf0acab102c27a5653896237c2b28c44b052a19ca787c4a71e1d593e33882ce92870bd44a182eaac9b0bd417d8bd4ac97467c6434c27993e467c6134a019402400ab24d11b141743ec189905c940f0bd417349d385e2274a500c13d1dc527fe4ff8a07096a2802502ca0b0952281293fc24924fd591e024964106b12f9e62382ff17cd591617d82f517c1590e60b8c89233e33c2b20c28d23e903ae07580ed0ce5585633d9614ac7f0674186563d886e2a7ab1dc0f1090158e617a8efeac671034b19562f881658bab1bc4c92c6b04b424256338baa5022b18c5d50d2558be19c916c9e1f3c3c365562d889a0eca1cfc3d927060e7c8f5562b867a5792b14c4352b85589e240933908f95896190837aac47141c2d756218b12161454f561f873a3672b0ec4a7106d586e17d8314ac3310d42198cf2ac2f19dc866560f8682583a902c4c729d13fae2f08feaa143481485055c3ab861f7ab0ac6850d0e307ab09d5010d6d584605284e6ac1f0cf469a560b8682582ab06c83f1a35582e19e8d28ac1310d421d8dc2a363108420c80b88f2b1e548d856078cea49baac0c6a52b01581633981ff8a2e07fab01d55b005958061a48464abff10fc23295fd80960d6c96ac02b03f920261ce8a2e9007))) (q (ReplayFast.packedGroup 6 0x2140408929145e22cc4118895073a059c81081b3112d24a6bfd808500fe3c7c494808b1e36209c472839d1e6e06cc4684f1baff601fc040816704363c6c41d81b311fd24a646a821b12513c7e041808112b623544158167202e06cc478495b810a01fc041808101163d3478f839d02ce2392436c07f010620d449188a301163a3c79681b311ed16ae042807f07b25fec42685ab122216247ce89468b57216c4268f9f10da101cbfd8675010a020c04085830b123e744ad88df10721c7c99a8167036a257481085ab202d3e7603f802100260204bfe811100cb01947ce496d90f65f944394955909a020c4aa97e50e3e25442bd895292c721344b6857b12c551de9909476affb0d3cb7b4927909a24b42c28926a44b48944168a2eaff7029c04e81c2aff3213447d858512055fde42688df0b0a23aa4c0c84d130216144b157f5909a22042c5885aafe33c7401080130221256642089591e3a24f4053809d0042004c48281cb03760444b83c0ff1f5959fe08693e4abb3187435f5571873a173caec848ca88314342b780a7013a1d0caa694210c924a249b2806f0392058297ac0ab014e021404092f4a47f021403f83d92dee101c199923ea7ab0d049ea4fb3847208d47d9537781560094300880506ed490e33b9376a13b086c84e4db1810a020c6d8472f8cde15b211fc23f043659fc39751638bae51021e5c08b07953c2e956919e9d7f15dc1c59162909b2224bf888511d7e213442b80a9014e0bc41838f0b2ae20a9c9215571814e0274b834f0b8152029c1838857109a0bc404e827b10e2211a75fc5770d353a4635481b92ae125de477821b12ed3a3e46c821b129510e621c8f0a9d1b3a3c75f8e8d04663a4275fc23504723afa438c07f010621c2bf9c0850106171abf8c57724cd5fbe43d884704362142764c8bb12e2086c4754ebd8152029c1834e8f9d1e3af411d8ec8af631454bd857ed8152029c18657eb90f221cc2be885aafd350349a783d8a1d30d3c87493deafcf00a42268f8789463e1c24e43a18742130424e57e58106021498857e38d4a172ca6347cd8b0e1f32bf0c4d10d7d584e17a96132d295f7e25393ceafbb155415986db0f7149f6964945a8ecf49f429647658ece1d92bedc5d32fb31414a4c52238a0a488abebc2f50fe55f560df84c909f557962e695e4afa71a049da57d189b24d22502c42514095f3e2ec87c2a8a7514c3234a158c0a4ada502c1c10a0127fe4ff8a0514295f362cf856eaf971a1c35182ff29215f2628a85c2af8f5d5439c8648af8b1454be1c60b0b855f063b78748af7f06ac26f57bd8d524712b1dd63b2c4d5eee1828130af730cbc24a83b8af6f0b3c16981a72cee539409857b588821184103c4a3040e12729fad4bd06293a2e9fa8e8aaf6719cc2ba82c783ca0b1abd8c60b0ad95ebe00b9306858f099c163820eaf5b010404a570f8b225c3abd5c27d21f95ea61c79104af4f0d3c22f56ebadd600b2b88c6010b1a5c443235453880a514abd2c441279d5e8e30586beaf43136c361579f8c1615ba7f5c5811fd55e7606280c701963adabcdc43f2f33049c24057978d7e4c8c36057958086501abc3c43f27954a1e21a8507068200741ce9286ad474f94a65c04908bd48869048433244142b617f828905cd40ae21d90ac9e431014bc3471f8a2a5a8a38cd02b29963c820f9c71f0e3207cabc9c0e901da127abc8c41f07a955d62fc937ca05705fc7904d1da22a15348584c4f80f601e48154bef9a3a313c17f8beea54b076c166943290230fbc408478b815a1e2c30e465384ca08aa2d7c6a50b965e443e085af2aea194c952579190161f7432886b6af1f0fd41be52bfa33e0bc495f578d86760072bc5d501299d407627c80dd09f53e6633c87729e671614af24f259e4a05f40bc8f329e4b3c940bf901c9e173e647854f9d9e1a3e740bd8facaf133e5c0bd8fa69f333ea40bd8f989e433cbc0bc8f20a99705f480c520da41a2bdc584857915fd48369068af50afe2bc2906c57b0b0a2bf2490d4cb1101245648e8915123e48344904119806608ec08c80c0af0f09ac30f57859dae04fc7ff578383ca0842bc0c02506b50476072811caeff518c114577d87fa323abbdc32706b50f9ea31921486db553c25140038a9a000a18fc31f07ce0db2bbcc5d70ba62d8abbbc0f3026d55fe1f9957eaeeb0e5c24e5773811626dabb8c16f2ed70054bb5576f85120ba27c3c1a502dd3a8e0d481349d333e1c7518e98aedb27d46ce811718155dae014835aaed34984280576781b201cabb2c50d0b1e14fa0f1c1e304c2083a3a8c751007a028c0355763ae6a085407980b3025d068607781a0a66704d409980a126650ca61fd832906fd5d86bb08d0d036a2772bb0c1b9036628522a0d7450946127c2a0975f864656d215cc05300aa0ae2baec3a909455d6e261849eaeb30524babc0e702655d561348214aea7069c09a4279824e0582028c0c504f20142ba8c6010ad95d3e07f845aae9b1434b529420ae97145c1b985709e7f10cc79f8456adb30b6414696d92d415d2633b94730cb619649bd57478cf61a8ca6357458cda127c25183312b695d0e35f84d12e830ff41d8573f8ce211fa3e6c40d067618dc3e6801cae7b14542b753ffa7fe17f42e04ead8cea3ab2386c289272a0bc438692ad05d15a8616c96a0a92b) (q (ReplayFast.packedGroup 6 0x40a604780a301a6483c115502187aa405e3fe83da9fd319e4b1449c58cde0b3a11fc5d70bc2142411f492584d65152464c8c9124a0bec17f89c49f3b3e7486d823921293e7611d8235211d3d36056862107fe171a7a4c3a326f93d1e051820e9e8b076c1104f378436297a796c29904413c7e12c827a91d74754a1288ea9e370ffc12f8bd89e2f0f841c092f09e2750349a7832d0b813c1e28785429de30c840fa487584ca21d2764c0f501ee384a2dcc5b91d1f127c1dc4e138ad219ca090c12123f20daa67dc5670ce532e62dd867299370a4caa8955a99270a54b3a4c7f82e25eca61cc5630421047e8fc811e86df11ac1b7437f88060dfa41ec1db107930ce02e82cb0ce647d407991a508a1305e88b837897df03c4b3a49bb9376472a5edc563284a0de25ecc05901ae02e2587d117238d08868fa8220950306a409849f1814a47524eed2c723a9274e1fe97b89387049416847d980f61f62393c3cd2afd08163938204937700648e6498181724edc9a483f70c9925de4bb8eef071245b24bbc381070a3bea47ec6a511f925c64d8896d8bba27c24b3c5db0bb22dfa4b1c5d91351257e10d94948e331c64783495d862641324abcac705ea298a4aacce905ea31fa49bcbef19720bc461c4931986634541788cb0925b24b45f682ff189924b617d82f517b5215e5f782fb10ad24a64938b1116520bfc5ab4927961e2c9c1788b3e924b23244e989dc919323244e14923ac8a5a62487c90f047208cc78b490f9e2608d47f44907acc20b42481c12d08fd23f635386a9193523e62cd864691e3100cb11856b00560dfa475c01906f12386265934891bf012c1af48db8bf25cf246ac1bf09f523264dd89bc918b232446248cd85ea0bec5ec48c9836a06cc54048c78d06584a462c9970372262a381c13d0e0522b64568aa284b7096c13d48c184220b5a400c0d9100122ee2ed91c4915b0becb4148a5982e32241788cf0911f324c61082f119f511be21d846e90f75b242ff864890cb17645ac485785ea2f72428c38907023bc2426c38d22f916aea02835681130a94230404f90a2215c4238577109a16acbfa808910ca013c29080a9014e0214041808112da21e42e8821b0d96223c18682f521c640a424587f28d971f0436548738b9e5602432c84d0b06216a42ec1b924a91f06286860126ee15b2365c50d0c0253a4a20856c8113215c02797f5109a21cc2bd86cb0d4e19d404197eb0e3e1f7c95688512fde02240b382ea8d97020c2e685db11661c7c45643c78cea4712140c761259d090e3e08896809f013c78e886481135fac17782f50e86223a027c09d015209ec4879225011220a4426804f0502090c0428081114622547c888c109420bd4a53428191ee3e44483867b298d090e044804f121e4894414884d0cea02a40538085010215dc3b987dd100e1dd414082431f220c3425084a710f6022c42e89770fe61b2c17a85df1c260f1c325485d80fe020c7a48f450626217243dc8d52fae24c242ec07f01063cb4419864e8487243c491808b04851cce16c93e085035f9446f424391b20224414884d0cea1f7439987df255a16ac03f808310ba3a3c8cf8243118e07bc43d404f850207bc044890f244a20a442686750fbe4ab42d5807f0106211c02788f912aa236c10d919f119221ee16c9086809f243c0449225109a15dc02781b910ad013e414804e8503243c0448829244a213433a87730f4215dc1408897114a06e41cdd4d109e90a0648780891052489442686750fba1ccc2bb839b0502013ea688675009d2176bf28928873724944aa88db01165a3a140c1b911e22174a704089921e21942d58139109a19d405480a7013a2384bf2828111fa0c1c46188bb10f6214442b88470436021403f80750106020413a8089118a4352044c21b21ae409c7f88f4521aa0e6c0c780e501120bcc178928c9177240c47588cd12e222ec48ac28905e251f247ec09d01520a04bf285ab00fe020c16c88fd125a3b2445d808b1e8d23f62d582d90106215c43d884704ea214410d90d290f75f9443d48e191fa249cbfb86a911c251dc42686752ff21dcc3d08915126e021404084a10946129c21884ed28f6103c1a0895e922b2384a3b884d0cea02140408f911302128433d82f52bd9243e48788652902020404284a1094e020c251866d0b8e01fca4283d9080e2452487c90f10c924de49b884c922b020404284a30cda4bcc426868f015602a401285771f220ddc30f856d122a160c2c5896691cb1aa435288e492a31a94027493792ae16144a8490f8102021425084a70946111c2188f1d109a01fc01285771f3e4bd41ec91c712a624dc2c1890f247e244a4a9c66d2ea124de49b923f12a5251e20784f49277086c49ac275257d16ae2d597f4924310d447fc0ff08ad23f6426893b0b0a24d2470c9211099237e426808501064a0438f85c512c6177c33d88e10d6d16ae2d597fb2fe201fc468c08100c921b68d3922b233d2176468885d2fca23fc10d889690bb234404188fd108e1c7c10d88fe8f8323fc47b88f112b623422d5c5ab10da24a4414884d0cea48943ee87c1108e217478d894711be256c4ae4f1b90ca21ec7c2885092b7086c4ad48fd909a23ec2bd88fc9253020c38f97ea91c32134470857b11be0bd447d48e191c20bd447e486dafca16acbfd886d2ff6) (ReplayFast.packedGroup 6 0x47e6254840b23f13886b298e2082170414085802cab77175cadd567781ba60229d2c1bb30594db62c093a4825f039c097436f87da0dba365c58d0d951f062c687c090a30e1c42843a5874a5f9a99ec19f2679491e336936c859b491c3a14149859a05224eec0d713b93c6e0428f1aa6bb037c9ae4f218d7a3c82b18c5152f3d579e21f96a2a89b0094a2644898d521222ae6c28d2b9951d63519474ab6319f4b18526f8cf249ba38bc6790e2d19563538654a9ff0a54b3b51698b9a45a29bfc6a526fd4e8633a93a0a91f175ca47536d889a56c2923d4ff2bcd0a4e149955a9acf16249b6479d9a96359c2588d5a880717042e384030f39011e0239246823b063c08e5833808a0c8c1e8835a9c9b3cec11d904492ef25dc7269164a43f487c89451379dae4be489b583184ce0852c03c5050af6601ac17d4e92b1a1d0a4ecc1b50372276292dc6771d213fbe3548fee9d170d047454fed9fda496ac16d69525924f0ac15c66905d1006e0dc801aa30f14148298579230e48aac14c2f1302d609e3b984130f425274ae784ecb04b4ab4bb758238bb61a4a961d2c32351608626a93488f93179c3e45807b00e4822c0fc1b92f1560760dd84eeb037082c0f658198cce0ad2c0bc2891fe5605633c93c4aa031a1417a92cf2a0248e2c09c33d300e3dfa98dd77726361182c08c1672b853e7633c8f9cb01f03fc7de580da8221c9c9dd580b8bae1f5ac04c3f912494c261449308b00f461c296580581fe1b64a0e5803836646a49649694b00314142be8552af175e2c41b4e4d9c9a45f2bffc4412a964c12bfdd01d085613e2bfcc50124c2056abfbc3572feb0d7402283d89c3f059c70f57f1afe238f42f48e40afe3178c2f38e3aafdf38fc72385e11c8907ce0e7823b006607cabf5c5cd0bb62d420c5c18d03163a52bebc0b909aa46ce9b184a0848b022c8d98244afab182c9be57bb859e5eec16957b98cee19e469f57858a2a1464115577b8bba1dcaa29c3a9040e113c08880490082535a959c5c70b82099431047c98f9218da7f3d4530c9d3c5603d92b2921f3f9c4878f14aec312fc6fd93288e471c8c27d4ef18902039cb1346eb8dd65f847789410aeb30b4416982672f055d461338216a747059c0d982f124aa4e8cbb756a582ce5dba954c28d2d49398673092a8ae9b0bbc702573d85de1b1ab4cc6a905121c92b47c4d12d07111c9e75659a09e19b4bae5645a9d6191aa56c7530b8d3656a568d4506763652335c5050d1219aab15c5cd2c5540a6287904f1e0e535c0ee8043205158a62b09754ac07132ca35c6150d7d23661fe88d886cf0d9ca358aaa9fcf021c4878fe704763fc2af6d11706ed56fe00b8027022156361339324a6af028c9ab5581804e00acad093c706b951aea35836706722a62abfc049262d0d9e1b3946aaaa3033c04954e1808a4c5aa1cc6a90ee54beeb2c9234a5b34bec3614149834e50e2097d75902924b64bd0812ea5c70bc417f8cda86d74b8c1b5542b833a50ac0e454d1813a029c0e454b78aee14fc90654a78fae198429645b18b621d2c1735495851a598cb0154778082501a048c0cf00820242a2ad11706f55106227844d23855096bb081c720b92fa6b268be88dbb0bc48cf86dd0631500eb298e2ca7b34f642bc858115314f6654d858715e14e962be8af4a73b00ac114822f04ca02c29bbc3a9250143e676590f9071e43d299ac027002a07f298fc6a9298d4bd619883b6a5e3164ca01804b26614b1e2fd86c0a47f0bc40d997d28b7f55d438f91d10b7d17fe2ff931ea4570d0400e51b78cda07ec1aa85429c230d442324e098cc246da703c28d05b204241554e05851a0b649ec4ded887e4f94bcd845f021604141b9966104050b261648ad89bd706cc9314ac9836622da3eac65d0cb24f12164c67f0faa0b244028ac899fb2e8c1068cf3851a0b649ec97d50619322e28b83730ad93096023803d02bd2f5e2ea87d697470a3416c925885930b243ea4b9f857a082c0eb82209297447c86f82e320692526146974c91ef0a949f247d58cf62b92164ce0924562e8c30082c90faa381c2e585df0cb623dc31c87cb0f7a16c464a821b173d23de5cf827519f923d61ee83d911b30c8c1dc48d78baa56fa3eac6150c2e19fc34087d5129625246f68c25098e4cec18288d88fab185430b86810faa235c5f5933b098e0c1447b88f511b3407405c48d78faa19fc67947d58c2e19fc3ea88d72676322a46bc67f19161af427c868117ae235c46c8305256e520a3eac5cb0bbe19fc32d8deb080e18dc3e587d50f7a1d842d8821b1c0a2e449d294829c0b4cec5c84deb8bbe13e426385cb0cfe196c34b87e50f7a16c410d8b909747382433e8e051c2219f433f8deb19324cec177865f0cea2e8a915ce090cfe19f432f867524560b243008e051bd6384499d82ef19322e8ea3e8ba2a457162c54a4f9d81fe4f12704c60b0cfa2b72164c2c91c113d465e48bb1081e2df27a1cf9d1eb23d0c1198f509deb59742e14e4d92ee0e3c77a4e4b837239ac75741879c9639340c351f98b9e0e749ce902a9e8b4f44bbd85c0940b238450280b880bb01747a247d9849a1f628e5d78520b9438e21f97a6a1af1774a5b50d38b965632847c5df2e5d15069cf8540a10f086c856505388660d0422a504f8752171a824c1b304ea413c82985ad2091))))) (q (q (q (ReplayFast.packedGroup 6 0x16404e828d31624ac43728673234a036405286d12ce65ec412388f526a1091e01e811a846b45cc8c183812319064e0b38ccc823f016401e81db23aa00d404e8f470146517c2b3828d2dd662c42b08c33023714f40fe40bb8596049cc588c32806b4ac408d803502aa44aa01ac11b0da23ddc08f811b04ae091c01e91d50146517c95881db1e8e629c2ae8139055a02ecc1d8077006a3ea483b80e307ca4a340c78193032a407c8308c7f20e500d608f811b04ae014c01e806f23aa028ca2f98a7107a091c05d818902fe3f4c7e68fbb07ca0f0401a86e7046a20647db411f823600f48ea80d922f9046e01e81db1e8e4ac416c803d23aa028ca2f98a70da2036441e811b1ebe00f48ea80a328be4ac40ed8f47314e60ec05d80d9055a1574123883d04ae046c08f813900ee0c747d5907f01c60fbc946818f032a418c8118c7f20f50c7603b92b10272076c01e8f47055a475406c80bb063a0fbc8c7431d83124a340718fbe823f01840aa91368237095c123803d23aa028ca2f92b103b63d1cc53854702720ab405d806f30761b441a3831d06de0e0478b811f0ed61db48fb879b023605547b0411b8aee151c09c82ad03fa3c342c7954d01c61fc408d8f3d032618b42fa8e951b150dbe18e86d11ee50c760ed803d1e8e4ac4c1d91d50176028ca2f8547048e095c03b831d07c204e4156906b03124a340718fcf02aa449218ec31d0a4246ea1a3d11120a23d5c882818900ee0e049504257807a4754051945f314e01bc12b836f08d63fda18ec3c1006a0e0418e8f170eca0d1a235c03d23aa028ca2f98a704ae0dbc01e91d50146517c06c983b25620184809900d0c5a11ac0aa8ffe88d7076c0fe815d0a7655349448fe3200e0e0466b436f807a4754051945f0aba076c7a392b101b20294050809d00de60ec0308059254a1d4416581272c9207f4c58853b2a9a62ac87d913f09fe44dc3168cd71a120e04a2c4257a0124ac4c1d86d1028e3f447bb817f20e1091e1b7881900de095c123436f807a076c9588f4700de044c372836f03b648521b7c24704a2092c86c4247a222091c878425780de095c128824b1fe24a9486a411f832a11ac08f836ea0c706240c99062b17312541fe96a8b16f059c3c845af8bc616ba2fac3e5049618b42fa412188d60482a9dc39d2a7562a633b86791ba1308633f8c20af9f0d04be752a1863a4a82b75d5c52dd5456e8ad846b22953f8ec548fe2a543015c1f792a0b16b5a7cc59d65d0d811b9614686e499cf10ec67358b18ce662be227844d005962b661e8d2305e23302197c32f2cc562ae36084e6b1530c4c80158a788da46eabf8cb09148209d45454751829e0b143a8535fa6be02dcbf8463d8baa103ca64863c9de31a74914934d27ca10fcb3f82db09c23bc2c52c501033e13e2c51c50f0c1e4acac50c45d23c5627e36184fb2cee13e2bedc6a72fb5627605a83b0b137109432658998d461aa4662589786d210e2c4accd7037235b25edc81924e60b3a475cbdb0ac600ac47580a30421624e8f0856eb123028405a842c9ab312b42548d58a35b469c8d69212b09f613c8f04f479e8e4752c47c64d0d7e0364b2f588d888e11fac45d20d3113165489e5739a2825ce485d4fb39f663c32c43d18f0c56442a379c07b048e1bcabf8c0df08595fbebf897eeb10b107c32783d901a261f2c41c1b32c2562061a0943d245549169228efeb0ff19bc2b7587d87b2016c1ea587bb0f636b42ee8bb8b0f7176c2ec8b7cabef57dc5dc85d11c6561e62ed85d9145d61de2039702b0eb17543ef58738afa1414bc6551589861b0aa1bc4a723814a2e253943707891eceaf685748f535e9c33693de8ee310ec254928a872b15f41b486890f521ec43d98771300254541ca58718b3a4e7ac37c1b50e2161b60dc986b82ce1d12c34c1672ec1619e33b98658ba650e2c31c14d038d5e6e33b95e4891f1d1c3ab82e90cd2123abc3c1a502e54a5621a86a927891d1617887452ec12fb621f8bec85770c8415d837897db117cbcd98632f0d1b4e5f685d917c9030606092950da5618e190969aab470c8422f5255894e5c02924d24924a93ff6ad18ffd2e0160ee06a929681eb05d407b802901ea05cc0bb80b5034a58d40d1983b06f16186b30802d0a3a5392bc0c0132f01617e17a92c8b0bb021c9ca585b88263abac2bc4f90a02129cc2b5483898e1b0cb849482b0b30bc4a7c5857835e5e2ac2ac2f12fa5240e2648902a6f30c3412e9378a5930c5c96492c0b0a719bc3369851825603e2aa9d5531505613eb4d8978b09b13ec0a6819b3091183e307937ca9f3059c21a94f92edd612eb7282670df53f8e75c814f1fc5612680e81c309f5611e2ad84e0b08b06bcb6f541781fe505ac21c1b9299d5d86178976ea6e7111cbb04fe583725a527d7cfaf2e4e3f9290ed373243a05bac20c1b9296160fe55585d31561088e2d38222b07b00e4a32976707b960ee70982d6a01f107c3274d07a01e341ac1cc4bf2a3537ee22384d11bf61ba2c1bce1305a560d626886e930131b0c0d192d8941f5dac7c349d993b2341c0d98a0eafcf068c9b95367a65212fc9b349318a1e14fca02940e925b24b449853d782ca4f5abcfc5fb2fc10aee26c82baa6cf4d9c27f40f581ea05d2b51c2ff00cd3086340867b184140aeb0a868d18811e4e21d87932055) (q (ReplayFast.packedGroup 6 0xbbc10c8fcd0cd20b9a18fcff12aae1f5a13bd1d107325eca0b5c16b1531094600085fb0c8e5cb4a4486bf26464b1a10fc0012f2d08766308c5d18b205ae1a085d92ae505a62bb82cc801f2a3c54a831f04a21b7c10e8a5f2f720cdc12b8d451992095c485890d073a3fc4c3a87dd248624fc91687bb0dae177c2f2821f2b5a1afc0b4816b094e1234aae843d1a72201469e872b0c7a0d0c13b800f0de5095ea648256866f094454e431f84a2297cbdc85f71a7d095e1a0839d250e573c1b0421d951e094436f97b91fe2095c69d8c59121a350c6a2890b1a7e351c6648585073a61d4799893f248648b495683370686087c10e85df0bca0c7c2088873092219a42538629ae7a0ba2208c16902d61bc218fc41104ee502212bc2510dbe5ee47f8831f0bee095c6b183c5886a54d212bd7b904a20c7c2fb83410dbe095c6b28f331ac1095ebdc8251063e17dc36f83412f723fc4c3a87dd0f761ebc3ba87b104ae0e74a6f862907891ec61a08861153917de6ba8d5d086a059c439431f98ca318462e8c6718d210d42c2916884a3094418f94e32f4614540b881a5285e19ca18fd0c7063d122e7f484a72f450c7e90685f7241a44142459105241a443418f83411ac635fc3d88938863f0d0418f47b18f621e0c05f431f9fe245bca968d5e84a309441cc97d5063d44de1788bfe863f538c18f50e7804e575a18fc31f218f167c65cd7b123a25f5218fd20d063e17de69a8d331a5a34bc33e85d30a9d0c7e9069105063e122e6a38d410cfa153a1ccd6a931724cda18fd20d0b2a441418f83572f7244341a0903f1fe20e64bec8d7e87333fc441e81671abd0c7e630918f18b10b1e7f8839884a309448e8831f2b1e0ec419894e30ce6182c2ba82c70d810c7e12891d1063e34d46998d2d0b0a174c2a7867d091634ba2a7cff10d250c7e12891d1063e122e2cf97b0863f09448e88ff122b648348828ff1226e0c7c2ca920d220a0d5cbdc8ff1086a122c6338d8b1afe35dc6ca867d0a0a40fc87382e50ecd122e21a9105072e5ee47f8910d06821cac8b78d6b0fee3f343bb928a863f48348828ff10b7a44dc2ca920d06ae44341a0903f22ce45e440c90c70aa2059c631425199720c7ca71825087331f743d794c91271094665c831f1fe248341288d351a662d6469785d72ac5094618f83571fe209448ad431f8a2a182c2e44251a20a5ee47f8920d0b2a443489b85a10d623fc421a834121ce122c81f916b0732463c17182e5228e1af42e491790a06146c12887672d36459c2a785f7063d463e6348c630cfa34228c1c4c7313e201265cccb922ff1b04a3191778c2608a28b7cff11079456e6ae8d3b1ac6357cb05883ca26f351cab18d408bef54e42fb510da41a44147f88d792ac635ca245d17722d6122c81f4cb984c608a40f581e9197144162ea85d91aed43ee04a94cd00821192878c095299a010c78350d5a7ce12723e9c1b90fa5429e1d493a90941423e2ce853ea0ff1674a02507b9a8e583c6bc475380021d4a83bc00109863e44c4f9060a0c7418c54f507383825c0a831c2751459418626186bea03f48f4b805013875a5f5a3aed0410eba56ea804c51b2e81401e10c908e9fef53a46314ff18d52297a7f5d7f5241d1f4e27a87d323413f8e268847e9fa7492c27a4fcf999e130c66d4fcd8d4e46fa7dfc20b0add3ef606f92dc9f77039c0984bef97de04c27dbc5091fd53eae32c86631f793dce21998149ebf174c7cc4f57886a3e727a3d3e709093cf616b867109013ce62f095ba9e2f19c42324efd85e25b548cf4ef785f63e8a730ce6106353a2ead38f189c9b0bbc85a4d098bb23a2a36cc6d924111496292947a98ff176428291ee98a71414a4b49f185e20c5a158c2b11ffd18de2e585e10c6d277628a860b0ae923ae20a866d279d21468ad9002909b04349fc483d8cee429a3f8c7651b511db65508af70afa2bfa30dc61b1dfa45bc8bf476b95da2c1456a8aa115c647e4559472f8cde19c42b88c530e5d1d962e085c704ca5dfa3a8c58914d5186e30d88511ded1b9e1a7910c8dc303549b7846688d7191c324846b29d5011e075845d008d17d68a58551218111ae05180b708524b5a1f4c51303b614fa1f0c3052f410d86430836129bd0dc60d586bf06110dbe1b7817d02f63eaa1b7cf0d02f23ce21a3c6290c6a444212bd5671c664ba47204199810206620aacf6302fe417a08fce4d20a10416082962107d22bd2082cb0906e22a8202cc8eb006a00fc190805923aa47fc052815506f2095c1bb4059864200fc02c811f068e041410591d523fe0274091802c820b00d4475803f0642047c1a38247020a4ccc1bb8147016a5ddc230410593ba047c1a38321007e23ac01a805906ea041412b806b01424aea1a3c03f064258941bc8479016e0294035812703ca085a08fc03f064223ac01a8059023e0d1cb12969b06f202ac05b82172b0210fc23f4347a8ca047c4ee803f11d600d402c89f1020b0c84123856b06ee10fc12b810503ca00b47a7808300fe013c6d88f430dc222ca12bd3e5048f3a241ae411f807e4754190803f00b20274052966106f20ddc10585692dd500d602c803d03b647547a3809d01460294a2f803511d615a412383212cc25bac1bb403583b600f47a391d50146517c01a85610ace047c12b431d8706213212bc03d23aa) (ReplayFast.packedGroup 6 0x13ba294cff10a5117de7f886c305de14a68b18a2c8a4f0b0cba94525886219a4a78975a885f003cbdc8a99085e362c2e98ff119b241dc6b787730f4249542e98ff11ade1dcc3ac86c305de2dac0dc9704891719fc21982890916148e29285230a521c5a245c67f08661a4c34887e50efa5a642939208885f3ff4007848b094e130c2688d550cfe04146b69895085d122e52f8ffd001e122c54c97b91fe217dc32f867f1aaa111cb4786e9093a36140b283970b9a490c3ef85df255a18a22fbc1051ffa2a647f885f70d25402633f86929ffb2a647fbcff12c2d3656218849c89172a64bdc8ff1091635148668d4689231f9c34b448b95323fc46a0848b092234cc6c58d95220a35cea3d865d298d1246bdc8ff10ba6124469a8d6f081e3aba248d7b90921122e6638cd9091600726a0d077001d242e7f8954316551eb614695ec803b0d04684865b0cba52a400e431f83de03ec9f0400f801e2a4213bc5050f59003e007831f04ee5ee452f924d1fd22a544858a771a8235ca7f4c0012e1e3af43a14d739ad661b45ff4d41886a3fc428281670f5a2fecc3793fd137d1eb6144868b26065d82007ca5f001e0c7c13b97b915322a549268001086a3e7cb878d41094e1eb4669922317c51eb63d6985917fd350636197092a3d1eb621a8ff10a0a2924144868b0f5a1d24c344d3ba2ea192238ac66f051e4b1c90a972a87af05a46b5431f84ee5ee47f883d71a76316469f8d4716b6176c246831f1a8112363ef92ad02ce53a43a184a705de60acae1443d9fe21f5ca5887e7094e516ca748d4087af09dc007848d1fee5ee47f883d71aba35946668b5f1ab6176c3b981b90fca10f4a5843d7af723fc421a871507ae33645a085db0ee660446afc7e5094e40221ebc3d70bb635fc5b085fb02ce56947fe495f9fe253a435f8b651afa177c4af47159fe233445b18d6902ce3ff425394e91ae61afc2ef85fb292635d2329c22b0ca6098c360443d894e516ca748d5e87af10d47f883d719b235bc0b38eaf2ae61f7c3578407066648b438a8493087a4e521ebcff107ae059c7f487d7094e1f9c804d4e928b6334a1ebc4351fe255cc3eb83330fce516c1eb840730223abc25394e91ad50f5e7f886af0e2a1f7c91681673022124c253839729d20f5cc2e8d6a9fef09dc7fb800e9ddb61f4776808e9fef3584799c41f2a3614041cf80cf096661f4776c01923d535fe2ed85cd16cd358620f85fb016220143238c5d09960ddc2cd8d398a2a5be262ec5fb0d7d123613b97b918c231a46218b2b0bb6123462f81b91a711236630800f04ee2cac62e8435083e123462e8ff12a861f942ed8435288651eca2d8bcf0666318c1ea94e9065e47aa246cc610bb6317413b800f2f723fc42fd848d28862f3a69ccff10fae52c43f384a728b63fda694c167124231969e9976e866f08642e14277952209dcbdc833714be15dc34d82db153e3fc4bbc88732bc229dc524827505e24712439cff119a22d8c6328bfc866f09dc00797b910e63fc419b8d63199a2d7c9268bf918cb0bc48b143379fe210d46328d2919ae2da49268c0305120bc448a8d8502ce53e4bb084a70e925e8c6bf8505066d1a361448ff10a0e086ca4d82ed0bbe1d2440287ad0d1a332a694c5d3086a3fc43ee87df0f5e48b4956816730224e2425383970d7e1b0c2ef82ef293a0ba42038667275a14b2632cff11aee33445b197792add2436178948c921735a4c3793fd13c921ce6308c671886174c7f8956f165521860b398248f6331842c28c668e9b4dfca5e947c8e57011425946f3ad32149c05f427784ee2a4221ec087072e0f5a13bc105154209dc54c8ff1087a36142e690b6887b5ee42488a9884ef5ee413b843d1ac612446b2443d84ee10f431ec5d30bef176c5b4443d820a10f22f2cc030b0a3012245ccd70b0a336221ed7b904ee0b1c245854f1b02182c21e454f9fe242da248cff12199123600080b129421b0435f8303060a129c8d88fcd072e5fdc1ea448b863e2a8221ec4351fe21afc2539810878b1a0434942c79fe2319c8668c6884ef35746308d7704ee35ccbbc8ff102ce122a13bcd771af23fc4a24867d04af5de4349400f801e2a3a0b5c43d04c607ac1cc83e6801f2a440b5800f2f7209dc1e28a950682176412b82c7245235f21e2c5fb258e1afc0d5843d04c6493418342779aba10d41e294e904ee129c8e08d74878b357421a8d73078a35d4284848d286e1afa246c39d0b9e3fc4a7e43c59ae631846688d5d0bf64b1c35f82ef0356129c21e8219078a098c32f8689060e0b9c6a7874d05ba20143d289e5303a35a21e2c5fb0d7e129c96381ab086a49341e2443da5024024b9543c585de31847f88bfd060e0a2413183c50a065caa0b5c00f2f7205ac6938d29086a34b462b8ff1087a53a425382771a621734c0842778e86180428a82772ae910f669a8d2d1a5e15ec33e843d1a6217342a7443d921217ec2cd8411ae5a087c32343c58f5a4d2c3a4839705ce086494043378d161eb210ec57b153505aebdc8ff102d6357469d8d652c1617643eb87e70efe4bea0b5c21d2f722a642ec816b066e350c1ce85071dda086c5ad43438a0e0e7421a83412a76414c38b878105ca486219bc5d91fe20f120b5ca990bb2087400797b91fe205ac6a386af0e9e0c7c6a094e92aea1d0c38f84a7072e))) (q (ReplayFast.packedGroup 6 0x27a460192410e8a35540b386eb1ac50ba612b924d05d20b2452f85d30cee4e1c1788a4885d30b2412b8699001e4aa437582e88593095c00786351bde493417482f318ce27a460182c91ac50bce52f85d30cee3fc43eb873f131a2a4cc148a4885d331844f28d5d17fa0b260d9986a858f3504230425795420ba41638257001e0bcc21e8c67312a0b246fd8d628593247400781670e8a0b24601443d8cee3fc42e985850fae1a4c3d3865b0dfa0ccc08693ea85e73fdcc4a8d6d087a3552174c2570c5e35da164cded17d9095e0078ff11bde18d412b891d18ce35dc6c58d551ac610ec31e863084af003c31a8def04ae174c33b84e91fe20b24634891f1aae359421d82f28593174c33b8ff10fbe4ab42c286930cba197c33f82c918b6059cc0895a705d118ce17786c284af003c6f78d791a9e19fc12b46318cea0bcec0884a7256d095e7f8810504ad0b1e00782c70c62319c6bb8d8b312a35b421e8d55020a0bca21ecff12c0e4b0c143843d094e12a4bd28d628c630b1c31786771fe24334550462f9fe218cc6bc8d69095e18c4317801a8c6b11049fc975b09864b322a7c1b3208112be0dc867527423abc3b08635063512ae0868732882f362c4f4923f18050bce34b87ed0fde1e943b0854f220a0a1c21e85d32d1e246c48c98951ada358c27788b7063613d425784ab05e6105a319cff11af235dc6688d690d2e06e43f687ef0c6642da163c105001e2a64163863d0cee37bc9d653b788825d6a9d6cff1216e1dcc4f58d570eb206cc18b82ef0d86129c2618d6508766042163c677058d4ea613a86dca697182c9a5538f98c235e466889e5247e2ff29c3cff10ee61d644628316a6ef06acac18306a69702c41bb97b0a66f0a1c2e58d74a66701b415551d78146475a991c5610ab25eda97dc60b0d8d4bb605280b503854ba6882843d1a59136626c80b8a5cf133436152e189b251aa95dc3032e2d4ade94486bea5570bc4bb092ab302d4aa66308cd11ad22ff46a789e524830bc40dd9241302d4a9637a92730d8d4a8630586f48f631ec463447b39af23344be98bfc832b2fbc16b41218cda19c43d940e3832a038c09052939ad2353c9c98d5c817703440494001800202ea023c001008d118e0008462833300040cc528d800262c2945c001315d4a26000989ea50f0004b75525580026182085c0010215100e0008402a4970004b3b4fe780023f9a921c001295937b60008dec929300044a4523d80025102916c0012b012e7e0008b9e83ff00040ff52238002581290cc0012d0947e60009494940b000450245ff800217fa8fbc0012525088600082209e5b0004796492580022492483c001120d26060008980a3df0004b2b51e780024ef28f2c0012e2128560008a14a387000495b51bf80024eda7a7c0011e9d46f600095cca3630004b6851a580024aa28c7c0012cd1460e00091b0a2f30004b30516f80024f1a8b5c00125d9080e0008202a2d300049705167800251328adc001270d4436000938ea18f00048f2501380024c8a7fec00125cd3fa600091e69a8700048e140b9800202e2016c0010059350600091a487af3fc41e2951707ad34be0dc904099a700048c146298a36571221ec5d90ba634ca217d041234206bcc3b42878b9a174c6c2400f9522003c6fd8a99085e003c21e98212f7218a466983a506ee34bc1438a929a5f18042c887431fd215cc160869a850f35fc7f88433278a03ec54e8a9b0a0e1a247ce91bd0d322634143857705be0aac0f7953e99a72a643148a93198e10cc7f8836728f5257e0d1816f089e487249fc4c32eb658b4250462980022a64217800f087a522434c8d2b2e1e15dc43297b91fe218a23d0c5dd16c518a63eb87a70efe34bc1b38938887b1e8469f800f085e18a46958d430b9a351cbdc8cc91ffa10f23d0c00f1bf6003c21786291a563ff452f97b91fe2431c3d08cd91aae35bc6c384330b9a3abca3d840706660f541cb893f04362daa3d0cff11afe1f5c3b987e70f422a5c669867f1a82257a669cd7f19964954809495f9fe235fc3eb87e728b619fc349895f0aee129c16694b10372334a863c00f085e18a47fe97b91fe235e46688d691a9e6014219867f13ca34ac5b18d750ba23abca3d93c50d26510c203833301f615dc5fe83dd0c9e4a8c3994ffd8986546a6a0c04f0d2534ae2fd83a926ee07ac693c263258d18a6217800f2f7218a469f8d270bb2351c6649077087b34f40dc843c8d9f1dec14486ce8c7347b42ba4629885e297c00797b91a823ff4314863909a253a46955013a8b6257a695cff12f72331c3eb87e71a565ee483d8d870eda5792695d45b153518e66638ff10ee61e843eb877f0fce431ca2d8d2f29d2129c31c910d2e0234aa314d7b9001e297c2178ffd2912404c314510d9fe21f5ca3d877f0cba531c8634629af3e17ec7f888650c521f5a809c001016e029405a901290cb176c43246298efe18a4863cd3520a6355a314c77f0fce469ca2d86290f5a34e4697cd2f20a635427fecd791a5a3ff46fd8d4e9ffb19fc5b185dd263d331e2ec85cd1a611c5e1a098068c73331c8298cca8c532fd48298bf68bef17ec830442f953e29dc31485d31a8210bcbdc85f68c53350452f97b91ad25de45b182751d2117de2fb84a729923fc43b987a10f9614a417786c10bbe1f3c31c8b610626) (q (ReplayFast.packedGroup 6 0x3c37e801f0f62039408e93c312261f943f187ef0e8e019c3b0976f02ce33347f28d5a823b1ec400786fd2786200c3f287e3094e1d1c08e80672ede1ca40c9411d98864ee494740e5801e2a8a00fc00f0dfa0a1c3d88681082e48d43f287e30fde1d1c3be873b0ec21cb409c87b31006574c1f8891305121f1c856948705720ad403c818f01ca074c1268873023a4a3c18a8fe502f2007ca0e8d3c823b1a0491a87e50cea3fc4664931f2a86122c11187010239244e621929118bd1ece66d8f2b1ae11cb600786fd06125b0220bc7b10d02003c37e8ff10f664f0c40195d30fca1f8c3f784a707e21d1c39d8761082e0a243e390ad290e0ae415a818f03a609344398913251e0c540db9461263e550c39682229227059433a8ff11992059c666848b2652332a439d3c30fde1d8440195d307e21f947f88d3f19a23e6494783150b4e08dc0db8f14882f3fc46308c5918863e6494785d9035e105a3d9c681001e31ac6bd8cdb1e324c7c0d785d927b634da3d8c00f0dfa301c5fe8bcf17c619ec401982d094e4c7c0d781b90bb22feca8f8bf48f2b0ebc2e0478b8f3a12b425a8d4c8e531ca4c22982c882f547c62b4287801e3fc414384171b1e35e46c58c0518d219dc2e985e51aca301466c878f036621344f5406785fe46ac9568067094e1e2cbb7478faf161d14253878b82ca094a3a4c4ad2f15105e08284168bcb059c47344178bca1ec4143800f06121bf43c787491226335cbe9878b082d1d263a487e50f291e3e00786fd06120a1c9c787b30f1704342cf878e8e93619c6c645e5850e003c5fe8c030ba6179437e8be30f1604344df81b30e911e2e33a93f927ca1e2a3d8cc6118ce1ec42e98bcf1fe20f122e4c1e30add0a1ebdc800f1fe221cc1438d8f1a8e35e46c58c0518d2174c48c874f0f8e42b40b282192f96177c2f385e31b02361c28a96590b92583c69a839721ae2daa48ccff10d5d0a1e08288732f72246448d92c10fca257c14398651a890a1e96087e50e8e19ec7f88d09123a1f1c856816504322cac6998f992cb20a1a595d2c10fca3fc47af495f8e8e3fc469f8d7717fa1f1c8568f9902ca08649749659266d24767f88f5f1805246e0078ff11af6301c6c686810ba61a4a48cc00f18c2319c63589138ba63ab23ecc2ff051219ec8d691a7253a1f943f187ef0e5206343a3873b0ec20fc485682b5259e031c3ec428184ea0a02473c7df255a1f1a439c105001e1bf4473800f0dfa5ee47f887950fca1d1c3b988730ba6244c63396a51ac5244e6019867179d21cebdc8d7710e63182473d7b91fe235e46c58c0518d235942e993088f2b1a449608681180d1e3e0d78fcb02fe05e47b7903d0da2125c0ad478b980e2fe49b48bf68c7b18f4bbc8d768e93301c60292c917c51bf64568be3115a4b8c62146eb8c1a34641fd937c8d1b400c771813f20c918e631c937c8c5f297c5168a9515262a74547836d8512086c31742eda8c608ba13bc1b9030f022c0c342578cee5262007c2ed249a003c12b82ed04ee6084c1a86fd15321d249fe868d25b2129c1b68d2b0dd51bf63008591305e5c7a1b6c2570e92003c13b868d0dfa110490e836c8dfb4b642fd92c7060e028c12e965f0c9909de3a48a9904ae09dc1768257001e5f44778427794be1bf413b474985da49341768a9904ae003c9148a5f20ee37bc13bc27715291bf6a7493770e851bae33b8ff1152e231454e85cd29611a3626b86c30346094a13bc16704ed18d626f92d884ef19dc7f88a7714922a4c54d843b04ed18c60b3843b0d1918be1ce843b02ce48c4249448d8bb62daa176c2ed15410f5e20095ec85e7133446a42ed85e6334417685db16810bb600782f31fe20bb4b3f960719950bce176863105e6003c12b83d70bb621946bf8b61165634acb3f8b5f16ba11c60b3939287af003c12b810d0cea3fc43b987e528b60f5c399967f08e2581ca4694bf1aa111c612b800f1fe2317c6b5848d2ffe356a1ebc2570cea3fc43b987e528b60f5ca4682ef0e8644dc63143d792260f5c5fd42f385da18c45b18c611ad2095c00782f30bba17446968d751a5659fc6ae816725250bce33a8ff12c0e52346a782ef05e238145fe42ed8c62095c33a82ed1fe227544f289e3134e176c3b987e50cea3fc4a46945b05de1d0c4f342ed954219d417682571fe22a641798b41199e176caa181b51abe52c2179c1b305e6176c6bf8b61258e0bbc20888e685e719d47f8877324c61f94177945b0e861b0c6b584a729610bb62388631001e095c17685f708825d6c26194e90dd50bb60078c6905e633640d98def1aae2dac09c82571aca10ec3178d8705da1a346028d35083e238447a80870c6a129c3c7462f8c5e095a375c95f0d8518d6361951f060a0c02318c00f1bde11c4318863504ad1a363ca8f848c6b19dc7f887730fca46a4a2d8c5b1aa2123430090611a9518c6318825688e3003c6f78ff11af2353c33f94c704ae2d8c2ee85d108e1104602785770bf61042176d2ab0cee0a2427486b119aa141c346821b293610ec17685df199a1d247e7873f0d8a0bbcc0b463190ca35846bf462f8bf617dc6b0816ba58e05ac35f44719a5a35846ba443d82ce11c2179c16502ce4edc6b242e98f161b0212bc25714ed0b2621f922284af095c34e82df0592095c34c800f249a0ba463398951ada) (ReplayFast.packedGroup 6 0xd2c1a99179000235746b181231a85358e02791791aba05740818d429abb013c2bb853f22de19b4091975882bb057cc1d815c811b0b4c04682d09a97000425285770a7a19bc336804f1aba479c0918d4a9ac312c4b804d5d894a15dc0fd85448dcf5b8c1a786e70a7a144c08549498a22613a485c423083602e215ec58315d1038eb678aa2811b0fa4b4f4001894a013c2bb954d2842143402589491aba2524252954d2842242c000804b0a1a0ab42bb85ab06b24f9c90391ff06420444a7d846d2b32177c15e82cb284a44ac8988ed71f823ffc046838b01c50006025850d009e15dc0008d5dadc6318e631957a8003012c286804f0aee56841ac93e7064253ec01a959923ba000415e815e92172524252954d2842012c286804f0aee0d3c1a5957b22f2082c01a928d09ba56646198d5d038e242c46290809abf029405a81c89abb1294aa6942100960d2c02785770a1a2524abd820b005a45e401a80eb251a30cc16c815e9293129402789489ab7486c0754d57860a4b9a6aac3390bba51ea6a8c5cf073a543a6a7d519083e4e44c424d4d8bb617345de4d4b85b25d62252c4a5043935162e7839d02ce576a69fc02b003207f23d8c6a90f6134f621f84849a6f094c1fe8cc69a6751bc28e85c2843b359c10e8d67153134660f585c499b705740b0803b239933569f9977104a5331e22082069917180c1ba856c98d7173451e44d3888e134cb1a41ad825a06b2631c20b1395318615282d298af11743394bf78bf2191a2dcc5190b712f3e22086729437247423249cb9a8247ba4aac2cf029e0b5a46dc71f1032236a48cd33508a1242e8f187e113fd23fe146804f0aee271416981a7255e4b4432445678032459a1a1c67f068512962528567165624642538bcf009e15dc5fb820b11fe100448549199436159c2528b2b29d2249463085df011a3354220825327760a4c62c916a921716e42b648ff8416013c2bb85b90f5a15b22dcc66d0a2e247423044a58ace0a346308b2b0c02181430187ad094a16e467d85df08620b6449295532786574c89587e505ea25543be84550706242a2dcc2d9051a0b3c16981a7061912962b38a1b051a31842bb8b2b0c061eb42ef8601124a554c04684a719aa574c17784a519f610c49e187e50efa0bd44aa88ff139512961468571248e246416b81a10b7212925fbc57718ad286e50d84a716562f3c6304a1b965653a44928a1b0bf2301c6d497469437286c59585670aee2fda48ec10f12392fdea8c8cdb17ed31862b38b2b0aee315c2bb94f69437159c5959553009e301c80e83571436180c30280b911aa15dc595901d0c06177ca74892500e6574c17a87ad2d1a297a50dcb2b0ace15dc62b820d14360b646318c8a94372cac2bb84f9083a159c6038357203a53a449286a300e64f0c3d6856d2d1a14546308a1a89cb13940d284a298c331ac6638d749217242c6304bf78ada2fdc22195a299b719b428b8c5910253356492878b0b1237a45734ccf8ae615bc200971c999b0f54a7083d89917013c80e84f9083a02e40df815d265e0582631c04f0aee191c0928425083a02e262bc5730ade145c5fbd1c70c8d159e59585670c0224942ef95532ba60bd43a8c75114bd159e6458b2b0ace129c5e78b2b009e15dc5fb82cd12492fde2bb8567165653dc146857717ee15ca5e7c5df0c02023449245bf8cda11d42b645678b7e2cac02794e9051a315c3028bcf041615ac2b3928718c6049c16c8e050212381c01e96da98c7120c1628c5b838e2f8e462905c979f2cac2ef828d29d224942bb95d305de0b5c5f18bce98af15dc59594f70aee2caca7489250b7e2e8cc4981c7118a421484086b320ba0b0c83249259546162457c45bf965616fc302804f051a33345958c57124a0b145b1c56b0905249659586030c0a013c80e80b9025a0b5c49284fa943719d496245bf9656013c2bb85bf0992318c5958577051a08342b9847b18b60b5a2dfc04f1656481467e901d09f2107466780b9025a240c03384311656301c2bb85bf1c3636a4ba38a1b1f3a2d8a667cb2b240a33f40599848991715dc645804f2bce4f9408381ff1f7e00b2666c4c9221a013c2bb8fe70a0131ae66385cf1a59318e886864698bf4d642804c5b84ba19225fed5e717f93166a65846098af1814301804f203a02e40968903090615ac37d4c07809e15dc6034c43a44e1402603c41f180b546c7f393da92ab25542c48c589397271c2c489ca97fb0d6c9a64bf7894e11ecb944be38cda11e42b84bcf8aca11f25b1cd490b12374a50dca1b0b1227b25b0c0ff0fa92d7e8dd872881d303a40ba4b5d896a205a291c4330a452cae347810492bf12fca9042458bba091248ec1070059246e2198f9c9233491cb3149138cda15ba439c2952dd1200e10585708f8f4a2c8fc47b38d4652423d8c6a519551cb607380648e5353fcb534723a2f24a1a380c4b101191bceb18848f90325f12246d2132a92586a245c4492445105e7f8954314590ae617f96fd095a059c24788068447007c6348c051af2003c6c78cd9044635bc0dc867705fe3fc4a46981f0e8a17642e684b1095a059469a8d871aae3594223975c850f107cc2b4223803e35e4246800f1b1e33646348677180a0bfc3438ff10327498c0c7d8450ff5047621f872327c9039621a86f280cf12fcc46401f850e)))) (q (q (ReplayFast.packedGroup 6 0x2ef455684a500020b2c5de843f1bde013c2bb83e12fa2374cb7182bb03be1c8c29e8e391ad20de4235812b204a1af46b5472386aa14e439142bb8aee2ef46f785450a7e0afc1a782bb0cde144c0958d3d1bda3bd416b4bbd887e1434b484b65977a2d9266ec2e91ebe1b025a8ccdd145e173c5a84c518d521a9462842cb894a013c6b38bf71ace0b2c02784a51ede15dc4a4853c9acf359c00082cb094a013c2bb85450a7e3cdc09582c323ce01249f04f378aee14fc2a282bb12f1359e16584a5009e359c79b8f6f8a72469279bcaad094a013c2bb853d0a2235ac0958d429acf00041658aad0d86134499d86c11ba612942bb85450a7e19bc28885131ace597416b8f372dc25c3402280f530c601927afc26905ad3d1e22596ee9e6f15dc29f8d630cda5bba77ac6bd08d538e602785771216193c95183dc9ba70c0c30486c081c70d340714d7d869e14f26a7cd4108bd337e66f85dd16a52ef62e585d717792d7650f85d1136900060008aad00022d746a784a50a1a013c2bb96e30a7a55ec10580e2811b35040464d4f894a013c21f95e7155a117c286834d23dd352ea8684a72ee92d765ae80011559322e645858b145a3cdc54e4c8ba53628fa5aec4a50aee143429e83330a7e07e4146804f03f64a345ae858b1fe22a445168a950bae54b25aec4a50aee143429e83330a7e07e4146804f03f64a340008ae116162b0c21a84550ef646ac8d28c0715a62d745384c63aed2058a603ca770b162a225fbc12b1ad12e7e2bb854496cb38e42e88bbe955b2ab4347963c955b162c2c18afc92070b644398d4289035a2452142cb894a14340278577234a3a22085c50d2465038e2868355139502360858460800300042bb808d25ae310c327408d8002107c25284070aee0234b71804f0596038c351848106663bd429e44818cea2ab454794d3145911266be85d116c90b2e20e84250aee5b8c027954d284214340258acf0172318c094c43f120502362528577090252ec2528577011a144429e83330902501400082cb089200a49f380e30d4619d4094864f0c92101c20e8aad0c4602cc0b78bf6825312942bb808d0a2214f4199802b0902501400082cb089237b49f380e30d4619d40948b9f05aa5aec96d8407092e2ab45fbc4a31a952ab633a85831476534c5564b9f8aee1294046848100320a8cb704129894a0b2c00084490aee2e7a046c4a500020b2c2248481009e15dc094866f0a26143c6f68bf7011a193c3248425083a00149578623059e02cc16c81c30e5a04c2046c577094a00041658449090204a45fb808d240e5c3429c8733250604c2046c577094a00041658449090204a4289854503f60a8c0464bf78a2637b4287866f05ae2e7cb56864e973f097413d96bb084a4b6a240cc0700011126027954d2842012c2248029064a47e2224d54d2842012c286804f0aee55ec0949179041654648079885251a17e430192a32a550b2e2528001009e15dc6038b9f094a15dc00084810596301c22486470c9e04a4287932c889312940008577009e107c2248b9f803214448d296e0889315dc252800109020b2c20f80e308920ccc35181271aee19d4094850f27865d1c3f28d9301fe374a224c04f094a04ac2bb853d0a8a14446a142cb8aee14345fb974b08920b2c3394481894a00040278577173e1204327864719164c046a7939f1ebe35a26a7c48125b6353c2628f4699174cc49964481883e12025cfc04f0aee5534a10850d159e2fdcba5837308922e7c242828d2dba0b425fbd4210aee3dbc32792a317ee5534025850d1916013c09491b1270662127b7c5770a1a2b3c645804f083e10949f3812901720dccb1b4f5f8a1e594277ac66d0a26286a778c8c509ea265a47fd46f1de91cb60d0872c811b15dc47f808c97db0b642bb853f1c0e2fb22fec5fd191d374e3be877308b6364a6b3c513042227125f6c04f0aee023409191e6959f1814106856e89034f9c4a484810a7a0c8409442bd83725952094c53d263214fa000c129000212942bb80e30cf6374cb718acf246a1fb43d282bd14ee359c2bb84a5051a5b8c02794e50a26252448e812b1a863bc2567cbed0cf648d43f687a5159e359c53b4bed887e4f2cb4d9798959f2fb45674d679526358454b42bd8b060af4462965515592b3e33d8583057a359c56784b124153bc60e385771af235dc3f08545299a125c0324de9aba249426e9c4a5000204a42bb94bb1f11359e2c182bd08162ab2046c66f0119352e3518a8f15362a746a88a94857f013c2bb85450a7e0d548f341299a96359c00084a50aee071c6bb8d791ba606846f482bf02520a9c0fc81fb038a03cc339850f00ca023c951842321110716027857723ce088429e41299ace352c6e981a1094a00042bb8545273e358c07381291de207143274ef18aee5aec0e292da9bd3071c2528ef1055237a2778ced71f82050482e48ff809e15dc8f381291bda2714b3988ff26f137b6b2e94f69bd3358c07393e09ba715dc2528d4b1af200046bb81c71aff472c6bdc2a50fc135e695894650a8935de4c68583133535d61a794132f4d35b62a2853d1ad719bc28982d72cba51b43244d67800212940278d670256358c6b4cd430a2246926b3c04f0aee25248d2853e838b0f4c21181c500c9358e02785771abb15141a5916e9a970b6402784a51a96) (q (ReplayFast.packedGroup 6 0x32a46834cf7a24e44b41c0913899db33b4a0e8cf6a19b139cc245089a676131ca1481a72e7d42068a78ee7070a451a7afc66f1ebe463a69bccc7076602d49ee8d36a04b05a47ffc8fd216d27364e690b6960719c4581975a9fef47d47e7c04906bd335605a8cd49f8310ac0a94f8b8ce647d422e970c980b107c7cf8c049f1324b42ed89289bbb10fc9f295e7020e488a466c8a517ce0bec46693a517a5304e0b497c11bba304a7c2c13d20213dbe28b95c49ebf0dcc2ba4f378ce258046734ef58882130cc04975a9de71fbc3b087eb0dae09d49fa95ba99cf0a3c48e8e11231d33968218fd902f2420a60ec275062a586cb404bd599ce339258cc4c3285a5c0a4e6c1690d52196433186a51906603c4e6474d82d219d4349865f0cfe1a046108b19183a30643a68bd49caf1aa435282cb1cae022c6394eeb8cea1f5c34987a70cb619fc340852d183133c651f857f14750d1e1a39886996b32d42bd8cac96c319d45b094c6971f37846448cf11d8a2e3a769c4431a8537766ee8de51716421c6424ebf888a118271cc43b096a6042718ca3104ea29ea70fc26907d2083a6e6c6a51ee536160008a569aef0d0436c49478372251a6b9d33b276220126b3c67f0d023062698d14b1dc6457c84f8f6b22a600c42a493808c3f0fe430f4d17836651d2687c57b10ad24de26d86be85fb5bfc464911a80a30bf4028485790ae24da645ca3d01162aba633c6a90d4a29ba60dcc09298d304631794c698131974340867d18223024a9b8c2c8c5f19f43174c03950615ec5424c01a4c215125ffc447282a127424b93cd09052fee6068ce305e231e23ecc573279a1f625a7c6712c75244e0d581a709051f66489849c8d730bec35c47adafd654a468746058c0a15ca3bbc1b91fdd12be253978a889357cc5c285d11b9905a60008169095e112433e8ff1145a549454e44499fe22ffc22494428c5f19fc3408c1a8a53022c6b344af895e1a040b48528895f160c0b484ae8a53160c57d8a3b0d4a5492257c00114a5061668b85d1169d05a60c28529095e1a3c000804f02d2088c3bb85771f1641dc31787d88a5312bc3d680010cea3fc439687d90fbe4ab437e8a77191614a48cf8c668eef143421f95e7269a0d3490c4185895e1eb4347857702d200041118f8b0e5a3fc433a87f70e261ddca21818497eb0bec8b1418598022c4c6018bf5030a2fea5fcc4451a8506160458ff1081e4efca698397073a0ccc5fc93f30882128c07d816503091eb60b4804f0aee1eb46b94b599a622d642e78b669a6317442ee8d309ae712bc000801f8d1e007a581c4c3160535b67188c2f176e32b43a88d109ad7387c6614b03afce1b0a257c4af1605354e264811c89e73afc2798eeb071a3bca492ced31daa0e2c89444af82d2013c2bb84af0f5b5534a1096e306aa07e448e82c6895f162451c87ad15e61744492416982d2354c548416982d2354c3968ff114ee12bc54f926f1ad512be7f880010cea1dcc3f28d6d095e2a5a6b6d1a7180535ae0008675009e29dc5248a930a52334c17d8aa29acf03fc7864d5382d22c0e000858b151228fc52b8b030ea229c269ec44b1a85301e35486a519752da66198d728e5b1cb46c285d116d11f660008a488e5b172c2eb8b6682d305a4396804f23ca151c0008a7b158e29343ec8a628e5b00040b4872d2a9a0ccc02791e5184248d43f2877d180d1cb6a1081f92a9a012c027850d0e5a19cc2258220980f301c619c66308a9301e6b992091466174456849c3948a1ada492c6a528851d4610d886c82d31a3c0828751009e05a23d6c00114a11d4649285472aa60004347801f0b121d443ec8a508e5b013c2bb84a58e5e0dcc8c740018e5a0004252804f0aee5b8c14681f903f624746a086730a72118a396c577094a000429f866d057e041c23044ff9ba6355c50242cb8d521a9459c42bba5da13fa085c34b0a79017618289c280030b2c55682bb000215dc396805d000212942bb82bb02160a34acc804f247a580c3d6846d2bba15dcb0187ad29f611b41469599009e48f40fd81f9257614346ab853d27ce30cc8c183d90546456cb8582d080bb0b2c02e8aac97db5cbc988895d8c220ec202ec2bb000215dc02e872dafaa47b4bd8446b81d6044202ec4a5051a56642bb850d05960aec027853d0c0e3a2402e81d501e611ac160872c88d7301c13e86e51916071c235472d99164372391c20b059d181e28694fb064255ea235d0e512ba4362165c04f094a00042bb91e508d607e46f681fb051a07140148903043e0aecacb8d771af21c8c18286bd237e4074165853901d62fbc39642cb809e000425291e50aee087c39182ef03f237b40fd828d038a00a44818d771af20aec30395d5082219d4165968d1fe22a3c53b98051bd6173c6a947238aee1294027800123ca07e46f6828d05460b3a235c4a5009e00048f28bed0aee151410f82bb2b2e35dca32846b060a1af48df901d0e46481cb2381310e5b071c3f04723894a013c00091e517da15dc2a294651aee0aec10f8607051a57546e9890b02a66014549446b894a013c00091e517da15dc2a282bb0a7e144c6f6821f0c0e0a346e986c305ae06a409894ef240e108c3278fe701a21cb210fc04f0aee191c10f86488597374c16583051c710b2e6e9804f23ca1b0c2bb8d6d035238e215dc4a50596) (ReplayFast.packedGroup 6 0x61404d85a90bba2aba2d4c68102d21a443f386750fae026c3a881850b4e16942f6868102d21a443f2877d1fe22b045b48aae8137169c3a881850b4a17b434081690d221fbc3b087e323561f943be84e9116222bc5bc8b890b5211a43a68bc7242620dca67961b07e2092c0db8b67067202fc0d8809a8c6719d4a1c8b388bdb0434233884d0d0205a434887ef0ec21f8c39d88fd078a341414482f117f20c5a2d4cb7917122e5cad98b668b4f061434081690b4a1a443f287ef0e8e1d842d383c50bda32945d682f10b52467a2f6c1b9253a29ba246c1850d0205a433a85a50d221f943f787470ec212345da8cab05e2467ca1c85a9846e0c52246c1850b5216942f6868102d21a443f787610fc646ac3f287470bb636a4ab28b39083e0bc4bb0848d062e059c5e381af2e062e922f6c18502d2169c1e245a98b4a061457985a902d2176c5d68b390bd706e4c2a45a98d0205a434887ef0ec21f943a392a91f29169e3548a6e8b4b061454345258d220f8e3f287e70f564412072c77d01c90b9e2238fe2830b1a040b486a507c614940c286910fca0b9c2d490e30c66169c4f883e3030a0b9c2d4852521c618cc2d384e90d0205a434887ef0ec21f8c8d587e50eae1df423486a51f321744a4288b9116a334c6da82fb2c364b2490988370bda031c0d885eb0b4a026c21a938902f2115a2d3c68102d21a443f191ab0fca1d1c56195bd0b4e2e3a319c3e30a4a16a487182e70d0206140b486910fde1d843f286a50c662cbc49389f18b963e62493cb3b13e22eba2d4c2e72aca4aaa2d3ccd31de62272173c681030a05a434887ef0ec21f8c8d587e50e8e14941f186a50ea216a487185a30c662cbc2d389272fa606e45d98b3305ce3e622d3ca370d021a443f687a50b4d2cbe5c18b2f13e306e44f846338d4a48c22d4c1850a4a0f8c35286810ea205a42d186930b9a2d1a173c2e7233d169e0dc8e8b2e010b9e2d39212830b1a940b4818523ba0f120c2c1690d021d441f1967f0b524b3435286910d261f942e8874716520a2417386cb1bf60612173c5d1165224a45ab87c50b4e0b9a2d4c6a5168a1744349418582d217440c2938d1691168e9ed841f3072546c0e08eed073d1496292863307c61d44b3f874d16de16a45c8868102d21a443f787610fc646ac3f286a50cea0f1463185d10b9e36e45b892132c3610d42ef85e90b4609bcb4c8b370b1a19225c8c1690d4a36a41e24b6f897e2ffa489c16720711d3647092052676131c97e9089182e244a319c6a50d0205a42d491a70fda1fbc3d287610d2636940dc9701299e22dc25386331b7116a6352868102d246f43494473821a4f8a1f1c74d0d0211cc0b486910fca1df43a383e3245a17442e586cd173250746548b3a8a4b1a040b486a517861a4a1f1c3e30e9a1a0423981690d221fbc3b087e323561f943be87470d4a2dbc20f848d078a17445188525167e2e4c5ce45258ba21a0434887e50e8e28a417897610b52059c219852517212dbe0b486a516de0f12631c1691b261a4a5c9cca928390f8e3a6847302d21a0434887ed0f4a1f9438786a50d265f8c2e88c63172606e4b809397253a22dc91784f507c6224417c82f701961cd25c9c5d117262ccc21985a898c72cbc9538b828b531a0433a85a897ab14349464b6f8d0205a434887e50cea17442e78d9316de2cb421985a990da16a4b4c474d88e61a94340875102d204345ea884d08ce0cccaa38c63069e3ccc6b695650e99318e0b4810d08ce318c91685d12467173c5964c638d021a443f1873b05120bc494e8bf9856e06bc08997f897ab1d440868bd527c611cc95585d10b9e36949538b2c97ab11cc0b49233168f48b42e88bab254e2cd20c0d70127ae06023c3c4670f0e1b846314b41ac322f523c3c46102c6057c22281bf026d11ce352868102d219d434887e50fd61f8c3db8787259a2fe45a386930ba247745a28b410db211cc199954d03092fe63a8810d17f21a940b4869297f317448de8897069e1ea489b8bf908c94b3634086a502d21eb4349516f8d4a45ba961c10b1a863572955c169245926a62e885cf13511d463a88a550ea226743a892ab0ea22a1a955c169247e29ba954ca3d1dfa29ba94dcb39183a32ea3a8c751252705a43528a270ba242da947c1b51695494628694e4a48f045c51952338b9a48b635283c48ea305a491687510d4a48fc51492318ba20f12916c1690d021a443f286a50cea45bc515520b869a463a3a8c9890ea22612654cca92ec1356e6ad8110a3bb17442e58b52a37b17442e78b42a36320146b983f925da5c8231bc4130c6d136626d84d8900320041c28ed896d3177419c8b6888e710cc34084729a934d5c8ad4709801e3522239c5090e120da42aa82af08e52d1e5a3916f8ba21dca682d6af167132a60bc929c941b28346548d0499cf19c467349498a1a25223b6c21d0ed940ae33f902a8d5719643554811804620426a9c1291aa53efe28c8fbea2d7107c1ee4325864a6282365c6cb23c91f063e091e4a2cf037499e410b8a22042a8a3c675315144de2219600a2631aa4c0851298d4a4e9a882c677294d1f5635192628ca319443ea4e098cda46f2001c38b000519ae33b866a8d571aac7044811802e48b23e6c5d90f99095612a8810a1bb0a34b504fb78b9a5502683c6891f6d27664ec85cd141a))) (q (ReplayFast.packedGroup 6 0x3b8c1c4914aa0b30e1482c50c9aa9e331a6d0cc77181636849d18ce0a0e7463c9ce9072a18b215c2be892ca17b19dc9bd4d1986f24cfca0680b71a313d16b3585c0937b3d3cb358f448563592415889bca1673b8c1c2914aa14b15842e14a099442280c50489d1143227d431889b6a14754f4c0a508b875e331a844c6a70d52327a83ec5d70ba626c459a8b85174261bc5d54dcf9b9e285a83ac9b516762e2c5d7986f174d41ce33783a7231d325e35386a9192d327635386a9193936361148d8ca073378c5118e1d0e2233023e4c6830f913d5ebf9928691df013cb2d966511dd0e9e1d385c69b5728746ec8f571c292cbe6dd8e351c7a2cbc6f14cb19db2417c09f9000976f1aa46584b7b96f6175c2ea85d316e92dee5bd8bb70bba36aa5bdc5d90bb62dea806ca1713693ede6f18e1d1982288cc378e2a9c43175c2ed8e349c1b594ca018e210952380a112d0cf21de4044821822522b9285e2eb85db142d373e2eb85db1c4632b46e7986f1c1920e6ac88690905f013c41788391f6e20ea5fed34d23ea2ff2805cabb095a2ae27bed3211f4d3dee29d859a9d9b16747bd4b8f8b3a109c78b8b8f1efa43b48c28ecd23213deeb1e913c9d9b16b46454b8f955a2e3a4f9c3730e5d234e4f98f7a86d7234c766403180620daa7f1c3f708553e167ec8f851e01301e8c48c0721dd14a669a8d4713d614a45b54faf97222c12609c04b18253ea683e838920e93e367d78141027e3e3269ec6732b8a34f2201c50f08052e3e5c78b089f4f14542454f9783f214342454e8788723a1c1c28f251e1a3e9c0bd8f968917075c245802c99eb28b467a85dd151d3e9e7d383851f5122d6045839d116913ce1ea940d09e53d36014835c9e2f3c5c205841315613c5e575840d15513a9e806943b1d4d217e42f8bc49dab3b348858389220d32a676a8a96871b32a478b838d071e3c0278bcefb072246326b7cd8b1a6a103c6b74eabae4e3aaa2e4c5f90b921c7a777c5f91a712e964d08ba514b13bb6289854299eb2a847568aa297f33e0488790a9202208ec67a4a11a2e65a345fc8f0093bf27a44ef840f13c527ce1c48f7693df27cc508840d13dd3b5e8f6945127a13b562588aa29da3078cb14972e886f05a421b4ecb80960d6a30cc0a928bd12f630c84bc9d8f5044604800f0c3613748c949f38816104c4f94ec38692520448e4ea59d4a152c2a6912e9d4b42cc2a490bc9d173c1c7a793109c87465c6dd8de32c5e38aa380ca41146e28cc3808a429c2f1c7cb97859a9bfb09fc6b64db59e8226126d2d12b1d4a3b5a6c9c679048936367a685c29b1347b42af93d084cb09941144d7182a6088a6b6c5c30b8a02143a94d5981fe2a4267aca27248e261265dd0831e0204fc8084ca9a2e645b41c98eee922324444c24ca5809211aa3b8c50905121dc25c1cec3214a0e24851491780920d72488ca39147a24265c18a3091a75ea488540c3994a3b1a05ec0bd01863cba44cc9171212234c44c895b12213296862838f2195318e76390c90712432a60ed0f721ea0e147654c178c5e1a4a50fca1f0bae26ca609d2d506b930268b98f012d1a0e3cbc7918c980f16b48ca4bff805200640884bf9871e471c8c64bc782d244f2316c4270c5a4b0a21bc4371b152dbe1bb897690bf2e3442f8bb88f3b02dcc55478ba22e47c4af6461b8f161e746ac8d708c3318645b744f389e6186a5dac9a115aa296459c811720152ce656a836915fd24ae59c892b07260e34768492b9db20e3c8934925924a2ed2429d21f10a624ac76a462d813a02ac2164347868e4654887862d23192ed676c9139071244b25d6d42328a21afa5d2c11715a92e766e1811718292e66ba98b939d461b0a5c8cab3073a2b8a5c7c58115fd2d165a29124970703fc42fc33d287a217a5b7d08b1b192da610d8b8c96cf102c6dd485390a60e047684b4988020ddc1d284de968f19dcb154b459dae0e148954b39a2723b541c891228a5b19e43ee87af067a14b4332947a897b12f46c44b37854a3eb2599c579165f1414c404067824e019a4f8d1e722f2539249fd791077247ac976951e924f43a41a793b326aa010c04780a501a60ee49084751aa36107cbc898a5253d0c069ed841f0ea2629418048b99aae3e7c6e98a04916b1734a6a48b19aae130c83091b307fe0ecc49f802902dd22be6ab96032576460c83980b88ea3107c1cf951a8e9b059c70646cda84e07fc8f746338cfa19fc67a45ed8cfe549a246c6510d25026e04d848d14a916a6047801502dd169e95c808f0b4b108428045a384d21b02246c09b252510be6048692830b3c5c155409b8b4e12340c286810ea205a42d286910fca1fbc3a38761013611cc2d185a9085e307494d8c132d623e64721919f046e4b3a217c751030a12342d385a50136168c2d484730d0205a434887ef0ec21fac36b87e70cea520c2f687d7085e301a2f6c68102d21a443f2877d0e8e175c3668cbb172637f22d4c4730d0205a434887ef0ec21f943be8747171218cc59c82f12ec20c5c0b2816702f2385ca0e9329172d168e3a8848d013611cc2d285a7030a168c560868102d21a443f2877d0e8e29bc5c98ad081371a042d281690d221f9c2d381850cea026c5e187d71d5a1aa465f8681178619d40b486910fce1f5c51e86a90fde1d843f586d7197610be21788fc8137) (q (ReplayFast.packedGroup 6 0x37d46e087a70a5e0c7c32843e3800219d43f287eb0fda1dcc36b87a50d52196400e83e3224631346568b35094e427cadd401d8cea1f943b986a900022e2c4a38c45189a00746234b8b8cb21aa461a8cac928f19d43f287730d521fb43d28001051a2e2c7d580fb055607bc7ca8c71128e328a5c5cc7d128e31b23a6c74d0bae2e2a5d3c5d30bb6059c5d34e238d2e19d46164d2f8d2e19d45bd8c2d8fce1f5c35386a9193a312c7798b30983754546ab84c320c20c0c9c591b281cb026c33a8d2f183631d47118b53167630b491a87e50fde1f9c3a3876101ca4034617980b163d403643682f12ec20c5411b8b8b82ce2e82072c5d30bb62e2c5d380e51645388e61694c698372dec60d4c0f981e2f4c0b38492996b2dec3b943e38d220ea4a3983e303de0ccc90794d70ffa005c020903b04c92ebe04d91252d1e1b8e64c86e29677388c2e985db16751b8e3718c2d246a531c3f28b53175e32d4953900c8dc71b8c34b90b70fca2d4c5d78e2299331a9c3548c97192a49f464c51258c5e34bc60cc675246a1f943ab91250ee62d4c5d78cb51c464a9c61192d3183144963a3809b0cea1dcc5a98baf1c464034882d761220a467a711cb350bae32b2697c68f0d521b8c2ca8e78992b1aa43538c9d1662312c6978c94996b388c2eb8baa8fa71a9c3548c9d166231bc6258c950dc6103c3e946e38dc632d25eec693078a19f45ee512399465c04626500d963e175c617416b8bf65e7c0b54d118bf605aa642c68f0b12088a63ac4c3214e1b0a61acc75190a32d46844baf8ba6550c5d78b3b253a2c8a616c67d0d0230b432c867d0d02585c61a4baf83722eba50bca1720192d4e5a985d70bb634425a9cb530ba62d32885c26f2ac11b4e36990ad189a176462250f78a0a19dc34387730d5e524439e87590e9e5c9477e90f6a20f2cf44db92411735286650c8c31195e49046fb4b738bb2176c5b9510584320594b2c50f78a9642f2870c5dd16994316b33989a9d1b512cb9b4daf9b5e17745dd4e37943238dc6898e8d217f1a8c6f550858bb2176c5a150698d465232773c6772fb1210e3a98bce84ab3ae48289085208e41c48358843070a0952750c1b513b53a2e33c87ce97eb143c0f68e8a96eb5a54b0987590bbe1d1c750972e85030a0471a8e470cee2fd2140c92331320a0471b906917990a065fa867716ea32bc5dc8d130502203a5fac9231c4262647738bf50ee61f5c35786830e7a1d6440387a70e9e524477f8bc91a4630f466097251dfa152ca0f50b3894e427e2ef88ea97eb1a8c68d8e3d186e2fd45e050878682474c91550818d221f9434995430ba62f2a773ce8d1dce2ee283ec09b1a422fc45aa908718a941d66ef8b8d190e30547628cee9a6334c48ae5069abe2349282cc8a5111e1b644914fcba81a4c042e04405880a139a746cd1318620bec71b490f921e04f47464f8d804e3e1a773ce3522c6344a755cb0f2d193a7e33681210aea100497683f509f934a66608c3d1446378c6948e1c9d2728646e88e0f195e5c6c6894e219c422f242e98bb89c873e347558e9e82833b9c83481411f950e3e8359079071e3ae266ace43078645b2507ccd5141d234e4698e9282f3186c0bc43838706420282bc57d12712e16a068d1900562e1281dc66f05553b7611082aa87070e0c76e838b22850e0e1c883831dbd379e6f386fc98a72ffc48b4b6d8fba314c5b64f6b90ae248c4968f89127256448da4baf8bb6174c5d74ee9b14a070c2804dcf9b9e41f483a41799f92419c0bc903a919b23344644ee581362f3404d8e45198a34947628c409a9f043c6a74eb38a0642f2729d0b32289285e50b85d31361379e4968857218a22947c4888f0a0a604a5f2c3552415183e28a860f2402171a5e8cbd105fe0bec6224bd197a20bd45f24de5995e086c5dc4de187ba0f6cc4880d923ed376e9ba83da93ff1bf4447989710ad14ae4ff852a99ab55acbaf8cd51029375e09b81589b2f365c63b4dd5a22e47c4aea4db79d66416482b4239a1c2426c11c8f648563472c1584d9799c2302c5be8ec51b6d36468b0915107163ba2696cddf1bb217a46f34b6daf3638ea5b4cddf16d2321a2b6cb6d1bae37522a4c54b0a9242fa28bc5170ad912f637e84bd22bd312601c81529853146c1d3d39d074d188605180a50c412e1628d8f44911f2e144474be981b25a325c2cbe905fe59346244b6d9bca376c6f046b58d461ad218ec6a30d4e30a211ac31d046921965c285d90bb62db23d0c8650f4234b218ec31d22da0e1c8b2470d82ce1c325f3cee722b20e248a7452b9dca45341c4915687870f0c2958dd0970b2e142ee8d9096e3026c4918b7096eb32bc71a8d131c6e58e471748a5914a2f9c17a82fb17a52dc66578c311c660a2487b4b158d461aa47298c7901162cfa15cc5db12ce17645968b1516e60ae45b842658b8e09942e0452b86720cf46d643c386760cf46cb423da13e3dac8a2823d078614ac5ba50f7995e51f45dc4d6fa32e35ba87acf071e9e1d927b6ce0d09ba40ec7e4817d1ed943b6b0a94909cef39dca63496d8bb625b24fcc6770cf227e2732c1c71cc906d60da81b31a152336494892d1246343c46685db01fe43b2732c677141a3992876cfab0919343e4968d0f1245439650981b913b516b68a990e50b5a457a874d1451dc60e448ae50cba2aa) (ReplayFast.packedGroup 6 0x1dda6efcc31220a245265bccb7195e20fc6604dad9bbe321a2bcd1471c421f743eb86af0dae1dfc3b0874f1b5a441c7078ddf0af2507470045799e72389c2bc8e5c9e7306e4a0e8b9b183e0bc4b824e5d9c4e2ec46158f39220a38a26efcc15220a377a6f8c77f0f2e383c72e9295283a37c272ecdc31b8e4b4c6e54e0f990e5074648466ba11238f47008cc11bc638d461e8e0f086619aa607c8612112003c607883d067a321c60a98691b8d37667078dd92c1a344a6eccdd910c1383e66098ad187a5a9470e4dd9907e303a613c00f241a451c84487dd0fae1abc3d7877f0e9e309c6898cf91efe33ba613c861283e303e6578c3130d2383a22cc0e901f60cccb128c27181e42243eb86af0efe1d3c83a953d08b1303e19984d918ca58940748c2701f642246078cf91ee633ba613c679190e37646e18dc71a8e0da40b38e5c981f42243eb87f70d5e1f3c3bf87970e9e177c9e8972f072e0864613960908b2592c60744d99c023304c568de3187a136470e4c65964a2cf45aa8b8d17362ea417884d9a412059c63241ad8172136418281ac9447348c51181b3207138ce8c1839e9b57451c71090891f6e3a4c6d595ef0fad33de7199106900344b4893880119ed3686337918f06a6150a694cda116a9349e49c8d271ba11b3e7109147211234a47498f7517e2346c62a8cef2c3238cc883868b0a0a1b3a7bad15922723e82782d4890a3a30d24bdc97b0366456274cc017011d38ce4ed80ff19dd352e6a5952e9c2b5c6430e4cd586ae003c2138cd4840f081c1d995b5016a4f7424f4bbf977e13e25b6c67716d90f0e1e1907a9bef1984782477b8786284c8c491232a7a11643c0877b0f5e4ab46cb987310c137462fd8e99258d36b66fb941d1ba1054600783c302a1218665b8e1530d230da2d1d0891b5a344c6578e351862383c2ca886130e9165665782f11861054690685951eea40fc0bd906d02a2168c1c64e2f9c6638d47178de521a519566d48dad1c6632bc7078de502ce0e7432a49159a2638cc6578c31122a2ee26f2cde51c6546366ef95b31bfe463460f5185a30a30c2507c441141e4fca8c6cb9b1d8a32428c4cdad1c6632bc6188e0f17720db46fb51859c6632bc7628bb89d1736045b58d471b0e178474550a19abe4282625c6a70d52312a386cdad195e30c47128e0f1772022c38651778b8e17043099200a10f34dc4b78cc684ef071c13b4e8d85a22a043614a1992e623b445e892f12b6253a504ca191d1a03ecbd68a132182061c5044f0b9e161f7a308c7650b8606143088c8e9e0b1a9c3548663192e31bc8438c7a92bb35b44ae85c6904b20947828826a2cb0e340075161801e0de4b465159a4c64494c5648cf9186233a8abc6792919233e75e88ed1e0a233a792cf252f123c32891d089182a371c6e18dd91ba2321c6ef96090cd70a243a7866a9bbf30546ef8b8d1d8a321a883ccf9283a33ba850d1df2859168ebc7968c842f085cba885a29e23071c5aa8bf11e22338213bc27713b53c4667c8ea101163c426d0cb25220e2ec20c3cda1038e06cc0c350499b4e31dc60592411b39284e5aa8bf119c233e462a8d0106da348213bc9b713ea09dc509503b838e448a7efce411b7630f47008bc91c3a0db46604091812251dc280485f878603ecbd690a110bd38ee33b957d0d5e1f743a787af1b2e5e34c3985071c753d4635486a519792546abe8bc51ea225445d849c1a67240ea49cc6f524e61b021cac395127125ee5098fdf29190ba618382e89277274451189b71382276c49d8a20908302a40558841120a22f44b9897b0c3a412250cca191a25454e4ed8c551a0233bcc378d0aa247448c5aa4b3396fa2f045c68b3317713e868b18fa124c545466608a231a4630f470092411c55450e1149215016602dc3099142a29b08a490a881d016602dc8a1d8ab0d8d44e60d98fde9a5362b4694512b85363e2a892c6af24c61d848208b3d05e22c92891cce11d42061a860cb55167a26dc59293a31751286650c8e24a13f19cca578f86a117112c23b903ba56a1b0a5c9c527172540860b981a3034a1b0a7f1d21504c60c1c015989c9fbf274417889c09f4306cc4db4f5f8bba175c6dd4eb19ebe3df21d5c3ab0c22170274cd3250d7d27be74c8fa11d6204f47ef49df93de277a7d8c66d2dea479a7cac8b32c223f8c7744f8d8856214a779cbc3216d37d65f294e49b93093c12690c09b8b3ecc7d84c2da3ea001a459d7fb016a6122451c10f020e30b244fd0771e6522767cf841f1ba6355c470931707aa02e44b781c12e060ee21f1c6750fee1a4c38987830cba19f41f1489bad1a003a1a1c8fd1e82227c44e889b115222cc44a834311453706bf689c49b5f17fc2e1496792ce36ba6a7c02506ba5bda1d3c753074e00b2675c02d075e490a3cacd6d01061d4c3ca802c995b17ec20f841b258e5efc35f4ca389be42d2640c107021e00b48fa8d4e98fb422c48e4c47851a040c62382aa98db355c2639848988f048c439803502bd31163a98c350ce600ac8f14c358ea600b44b785c122ee171a616c3490a3e00b4339845d2ded2efeb088ee886930d244b7902090873c744214947ae92325c85b485d8cb642f23d3cc2d0d2d19467c682648a5f174c2ed8bbe87c7115c6e28ceb190221746e4431f800219d41f194e70d22196c32c867f0fae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ce604d801b95da2a2cbf88aa11e2e006a3ddca8b0f762c22489cb05148229cc5598aa11672086c0458f4a907b026c3a58c37067a3d44584883d15fd03e61519870819b03e4066891318df319404d8a8b2bee23f4607cae315da2bdc56a8677181d31962cd8c2f8bf65cb432396bb2506037c98e8ca2982334443b54913819a03e40ad8f3301f203343b8c76b02b7166c12840cd81f2001c066815b013623f44898473177234046778bf11a3633e462a8d0b19b2348433c8770981f12a4c204bb995c62bb456a84a90e99244e00380f902b61dae04d836d94822b8c5828ad514b229cc1b68ab28b2b026c199876a82b717ec5da850f1e0e5cbc9e891c92a121934913822925064dc4013813702b5033607c80cd0b2a3cca3a6cae3158a2964c2c8a728b2b107c2fd850f0b2918265718ac5122629ca066c00701f21d340668a190c122904509957d21122e9e5828ac514b229cc10d86791e151826230866d236e350415182f31a4e28140f6860904ce1b023a6c09b0bf6143c066841f0b2b5424326922727b503362fd93d12e5e143c7f190b52efa033207cc0f90e9a42247108ba718562a2c007920d161238842098c0f0b2a578c5dc470d95163884844870d181f19dc0dc9158974f1d3407c8597000e2d4c3358a8b228e388484486af0e9e303a5a9c4610886119c17992d926364d0cbfc8157106635c23a6c0f90e9a1b8a598cb530d2521865bd86928e9b18bc07c920d0e9a32744308b531821218664e86910d261f943f78b3b0e8e1d8443085db174e5d845914861a01a30ba3a6c6750d221f943a68c4b16a61dca3a6c6910fde1d843f586d70fca1d1c3a688610d261a9c3548b3090c341048d081af080e14023a6cb3b0ba61d342eb9761163d1eae31786618d221a4c3f286a70cc21aa464b87ab18f648ac637484988c219b41cc84670b8e5ebc8a147bb95da2b145208a732fe219e42eb8e9089b3026c2879177072e2ab431786910fca1d5c26c8ad315c2467457544d98c5e1a443f287ef0eae1d8464a86930bae28dc51a8a3325a628a211fcb0515fe290453997f1047d03e6151800730e2026c47e956901f21ea461b953d2b724a1207cc0f930e2026cab488fd14263f7c7138c370cf21abc3ef91590e9e1eec43084d91722212226cc1b91c5103e613e9871013623f47138c370cf238f42ce92850a7e0ccc408866d229a319426c90211cb603e46ae8d6300fe3d0a72dc14d0a02101c5828a8b15fe1784a474e3db0e2026c7138e2f986e19e4ab488fd14263f7c35787f70e9e1e0c6cb918d2ad258f47454e2788c237f6336908e9be74cd46fe400785c237cc003907718b53896afe93f29c170ea4a074703a1be3f0c80090bb1db21c0c88f4df3810201fc04e80a703860b8438c4da78aee4cc40b44ca79ebe2df42ea8bc88c632ec46f98ca71c1638a43188da6887b2b8c56a8a59087a29ca615d0891be6382c21d8c2b1c4e329c712868b051252e26efcc170d4e1aa45334cad8bae17545174007800e20c25f6c5fb176a4cd46888cad17c71934951944f07ba012c6b64bb58a1e38ba418c1c705c22f8a3d1d2f907b91c1e5f6974110621e8c36243ab8eda166c89e42b1a76634fa003c2e10556001c0148d3f02ea4ecc1588a230602544ca3842b1800e0b841558d3f005204cc288870718520eaca078c8f26621674b9588312402513c95893570561001e17082ab000e377c5118bb501360b8415581fb25620dec799951306b22d142944a23813630dcab486791445377e00382e10556377c5dad3350266026c111876d0b360dec5da4ddf85c20aac0fc81fb058d001e17082ab000e143c28e81fd007a012c0218ddf22d634426efd20d0b2e08965088222800f089417082ab1bbe4cd40034ddf85c20aac71781fb1bbd38be6888e0f995a5caca8492009bbf503c1708ddf1be316749984de5ae623ba26efc329239214ec8ff81531d99089617082ab044a19b4287851d08ca372e99a8edc844b0b8415582251b9607f46ecc04b08cd372e17082ab03f63504339422585c20aac383802703ba07e409981752e56170c90685970c26089418381ab256d08962d082248593043c1644dc7855619cc0f78eb29a274cec99481a3285132be2c3852c8f2b182c3ca4c319c6a2ee46f28e251a2632bc61881b9275122be7c89061115e182c4584cff8a2a182c98a85750656114267bcf510fee1e0c6488f7f001d288e7a887f70f0633dc7a88f75144533a665e8a5514424e8c70c4c4d99c241244fa49d788824fe478e955b12391c4650689d719fe31343888ce89b87175c3e749c98d4e1aa44e44dad9216192a65bd18307b123ce47985cd1d2d30563fb90a30f1a30544fe8dc31b96485c6e34c878cf2396c5cecb9d13f930de6438c1519de2e346f18b6912691d2e68991850e9638ba5b6d6d71b1d1ebe8a389152bee233c844800f067a1ebc2be8b6c8f5f1ebc68d4217851e085c79b48cfabee451c7a88c87182a33bc5b48f0a8f5f422433b87dd0d5e1ebc3a7905710c1085e10b88ce8b2b16546894945a1121f5c6f887f6927b42243ee86af0f5e1d3c6ec483f928a3dcc49e4777985a150a291d1471c421f743d785231a26346c41f8d228a47451c71087dd0f5e32dc357874f1b5a377c3bb8e3d1c0230f4a0f86890512148a3bbc83f186e2f0471382f104ea) (ReplayFast.packedGroup 6 0x3cba128c007074205440c38cc704a20e9c04d8d2b2a9d0e9e78e810f020e479c5e7425184a2165c9068c19198e026c1d48b7b1cf242da128c27d1e3a041c086825101363d44ab491511a520e9c1d28d430f510e9e07d97ad207625ec13a8e6e84a33c7463e81f930e1061e0a88251030e05540c382510742001c1d383dd1a41108604d8bb887bb143c2fd84d5176a3c1cb9583cd2a1219341149283244e4dc437795be874f3044128418784a20544003810d030e0aa43d48c6e830f03ecbd68d110136284c860957d030e09da128c1510742001c07d8251074e48348a383dd175e38844a243dda28e2dec6fb8c1712890e9e1288151000e03ec1d3810902060f7404d9569128a19e456243ddafca31121d3c25102a2001c07d9757074e34a48a89089190e175c60a43a7800e09445ff91e30136143c33942518742622c00383a102a2041c086930d0b3a3b346ba862d02a63b5c3b54151a0ee0544003843d021a0e9c07d82230b360944a8c98850bf65772128c25101361dea0a8c007087a04341d38223107a001c1d3843d021a0544111859702124c5c1ee86d10ffa13ca1eec007087a042408683a702a230a41bd93170446165c1ee842123aa5a320a8d20d01d25eb45bd83570f56054221ec00705520e9c003843d044b2ffc629876d0b360892072c0e50d9d08969868224887b0e9c003843d0b36135c8079519310a5aec9a085fb2a55135e13e84d68b2b09d487e44d7800e043c21e85a7000e0e9c2cd876d2eae2fe221ec3a70ee2001cbd6810f020e0e841d3827d0b2e48343b584d70ed648342cb8223261a10f419481532392200226bc51d229a1d4c22ccf43108d10f6111920d0b2e171c2e0861328a208a4bd78800874f001c26b8109021a040c21e82a920ee0e9c7cf91e70eed0e9e1d3809b000e135c081843d0552358c83b810d2ad2116494243a7800e10f426b82a902060424bf2939f074e3b442ce8bf5083e17ec1138c430c99148e5628ab32fe2364c52044d7800e10f415487a92b7e135c83b83011445135e2878f07273e09941e6859d0a02629477485fb26b2626a21ec43d20ee1daa21ec0070a1e10f42fb84d52e563f8c85a977d05523c1a21ec007055261c21d0c2a5000d056e4d0843d15d905566328594819b2e945208a7304363fd2003c007019a0aac0aa815b0742148c26b8d208b2b026c3d744d7a66a17ec5f68c5d1be6135c01e813702b2475c41992270c99148e8a381ef0b2e48342ca8baf1c4224f473c85228b2b48342cb85950c132b145848ab315fe2bdc8c38ad48b2b2dec26cc62f1cf21a4a1d0d335074213642cd8c6f08824fcc7c383cd0c9e4b5c941806f244e375a26cce2518210e8699a81ef074213642208f870752182226cc6e3151638848448c0e874338940f78b7b07422bdc33b893c874348340aec62f0fa621820adc155019a0aac0ad815d07423482259c6d10966058a1d0c5fb0a1e2ed420a83ac82bb056c06682ab03f607e40aa800708e605749fc809b14321654231415da912143cb958463045214ec43d415b82aa0334155800702b611cc0ae81ef047e2a2c7058bb882bb026c70584d882b7056c06682ab000e16741d0893102ba125c64e974520fd0e869fc815b819a0aac0f7859d0c12503c49893b30e0d055606682ab000e05541d0874d083e2c640ad8f328e9b001c06682ab02aa0e8469f874d098617dca6193aa8e9b001c06682ab02aa1dc41d0c1ef07421d3463a86088e9b07bc3c380e51c42309a1d0d0772a2648342cb827d0742026cb5c94c514810e865bd920d03de21243d58c2682ab0334155800702aa1e1c3a6841f1f3e2434261923d2e06127c1d081c1096e06641ee853b25ad2436486809b1ea22c145458aff15aa29645208a73158a142434482891d8a19e4a9e9302921b143c707474daa2630447c884c3247a17dc24e809b2d720ca44894155819a0aac0f781550c13026c11fc23f1611055600380cd0f0e0aac287940f02aa31d483f4155819a0aaca078397000e1e1c3a6859d26620ccc1e886090b3a2ab47e18f6302aa05f40df817320691d3606682ab281e143c003878720fd10a63a68a8a819b033483b8c37194610a4695809b2bee3d447269147121a026c7a88ba71515393604d93f30eda38f61998e29960a5e6c57b4429994630dc06690770852283a486cb25167a2d544868bb0817702ec002864c941f283c04d95f718ce2a2c5d38a40941f283c601caf715aa29cc5598ac508661aa4a9b4a0f8c5e283c91a87ed0fde1e943b08e29180629e45418d0914f538a6b8081b9094e393418b4a0f95ce2aa455d95f51a11135669392808853283c62e859b0bf61354b96864701be10a2651cc37000e328c0664c9d892e128c25084d72eed0eb62fd850f2e5e4f4464b83ad1939328e65184731ae334ac690c09b18ce2c145458a410ba22e9a651d07719462bb45458a59148229cc55986a905e21774a46867927f22b12651c09b0bf6143cb9793d1075a4fe464b8c9d814610a4a844c97a4023a741144c37819a41dc61b8b8b971630667108c7a97172e2c906862f0b2e09f460c86a91cea29c452e827514512e2e5bd8b8b18f72bb457b8a8b14e65fc492d4b8ba41a18bc34887e50cea2dec9fc8cb528722e2c5308a6b14c629b48c38a64986f001c066907701f2026c59c84730f75)) (q (ReplayFast.packedGroup 6 0x182cbd186c107fa5efa0aecaf502ba2ac2172ca39145e342451842a18a0a10d4345828906e5097657f8a7315662bdc5208faf160a19dc84e40cda28e033457b41918cf2458a066caff15660644562400784ba001c066967f1a4109761508dd1258e0974131871e819b001c6fd800705420b94a7484db094e1d0c066830704c61c7c04d842885cb0334690825d8542374496385fb04ba098cb9782e38b365cb2066c0071bf6001c15090211bde0b84693857f01362bb453981c7019a40648258e6302ce0b8c1728e1928fa2ea22bfcdd1258e17ec12e8e170c91141ea318652891f026c539437386821d9a150c0070afe0a841b984f301363d4447998ad1a4638d433b948d290638aa1b9c2a1000e0dcc61e8cc11a46520c3094373800e15fc283850d0136182c247972f06e615d2283c2a10afe001c2838d23013617ac2794507854215fc003861109e6026c7a888f31c8262b46608dbb1c6a19dc283948d1c5620146f78d130bbe378c6a28e1c8c2738ac072816502ce1ba470e46118542001c2bf85eb01362c222f5c50d0c16123c9e885eb0ae90a86150857f000e026c28a860b091e15d4be6972f27a217ac1b9c37304c624dc183437386e6182c6d8851525f611d4339921903f636822f5c3730c165d0a2bfc57f161215fc150c2a104fa29045768a5914e65fc454585d705e206e47f78e5f285639c22bfc2a10afe2a245388aeb14ae06e41788aad2fa515fe0038dfb054217ac2eb857f0d5219d43eb87e70c222ab41e24611a302294a304c50f2fca37d46f8457f94da299c2bf86a717b917ae6788a2b144e28a42f58a368543520c003415b95aa5654562400782b6001c15094e90e8618046938ebd2b1a1c7c8f2809b119e333c2bb914701362454afb8f510a5a088a150c15b054234822f0c21b21b113666c4859e8987175c2e98a38874f42dc9d0876119290bce336923d0a85056e17984d902b6001c3a18ebd23ca53a40d586012b1a0c1c05b84c309be0e9c0868ccf27e615dc71e43a785c23a8c1d344c3800e056ca74874303560c1c05b958d0c02130c086812108c1130e0ad800729d2130c81084d905c22e642d1ca7315c62e940b38fdc82b7168c17984d902b621342f045f79e3a14345f28bce8bc324ec5768a5914e62b549208a8a82b7168c17984d92ad2056c7a8836d151611cc60745a385e624e426c8ef52042165613e8a41160a29ccbf88ae30436059c81344f38b3e1bca26cc2f30135135e514916f14dd11c68048acc87fb0ff4bea42f3800e0a84693871e8543001c30586f30b3e4f448f68d3884ef141c2848af084cb320c6558c7319661c5c64640c9819229aa10bc09b1c5d07c65828aff15ee2c2455985070bc21f340074191868231fa0aecac315a61c5c57e41558d522bc457a95b1155503265318a6d14ca032438b8a6081cb06e43a240cd83723a82064c5d9307d01a656d8a6b159a11c45734007800e19c4064806902ba001c26b80c900d20334072809b02aa428414f821681cb19c4072815d874a5bd46738d2081cb026c61886771ea257dc5718c2b0fee1e5c53992d315a9033603480c9000e2c0c799800705222c0c0ba806909ae026cafb827d0b2e48343a58a8b15c619dc52080cd224619ac13a8cf702ce40ba066c0071606135c034809b151648342cb828f045e039407d810d2eae033467440e58ce21182034c0c909ae001c147866f0e2a30a4132920d010a0ea467391430b86451c2ef80690dc642247108a8b0cd61f3c5204069800e0a3c064866f04ca0ea48a18c290746170c309808519ce41cc26b871505220a5c14f80e505e604dc05c806902bd032626b8007019205746d4819103e26084690809b052219c47c388150536043413b41f198220646064815d01363d4426b920d186238ec007415d8192135c003867105221c540ae8f87010a06440f88608832306445bd920d0b2e13620f8c28f18fa4fe20c8c29b1715057606480070e2a135c5bd920d02ba1c3461540c9800e2c0c3b580071606135c147866f0ce21c548a1827d0b2e483406481f11516290415081910b2a19aa150c2a12f5a3d0a0f8c4d7000e1c545bd920d1606377a0c8c4650c220ac476540c989ae001c38a8b7b241a165c13e828f1606450c2d0829102ea19c4b9a829b05320b845a991470f562a2c844866b0b46290413a91c5224a1f3c84a9409215e436c81780c907ca07c402a819089af001c26b829d09e515e69f6892689e70a44147866f0ce214fc2a1835306963d3c8c791f10b3a02040538f9f094618d226bc007053a001c26b84f28843026c2108a1289e7348404d866f0a862f9478e8a1889af1c54c3844d58b3a15121d0d7e517ca3c1a128cb9b011636720a8c16902a1061e0b48c670d25054635486a51f56320a003c18704a20e846b8825109aa001c07d8151030e0e8426b987b156629cc57b93d51589135e04d8d2b141d10f62ed85dd1b350e8626a8251030e054400380fb074218242bc86a914e50e8626a825102a20e8400380fb175e10f226ac251030e054400384d51a420eb669583ac89ab03ec3dd809b0a1e10f41d4904f235e099221ec62f07ba48d4a6387e50d52198c3be845714c50f766568a3f0bba2ac2128c1510742001c086975704a20e9e0e388c5174a3f8213bcd29038e5d5c07d97ad189a09dc78881b30116) (q (ReplayFast.packedGroup 6 0x19d45178a3d145228d42e791308fa734fc48c41f183e226b483b87d2873341dc33683990b8d07c600381df0cda355c5f781eb051a1114c2498b90b8e337441980071aae61240ef866d03d662e42e3846706661d9c4d6920d0b2e09f483b8f4303e228fc51c8a35147619d4bed49ad92a2077a4c0c399262125ee6fe81de92a3001c3368d5717de1674498853e927b2f0c7ff493b8c165cba419d265106524de5e188fd009e10da498c1f9054619b414687293096084248ac9150002006a48ac01b2aca0e9a293c8fd1b5242da21bd0b714310d7e85b859485974bbc61641df800e10dc0ef828d2ab60b2c0fe804b0546149a165c007051a077c1658461086e07ac1af81c71262374ca7487430c020c1440098212dea02e44858ccd0c9a126448a493184fa243240acf410f5d0d7e003828d03be19cc28a82cb08c207ac83b8f332042205413e859502d20d7a493c007051a1e4c1e34815800e41dc146867303be14541658f33086e167a0efc2cb086e001c1468673124e077c69f81fd0a3e00f4021804b126223cc40a4931a2d61c32493c007086e0b2c230884903d614c44798dd3038e2434941827b243a24560688064921b071c46287af208a4134119905091e734ac6324849800e07ac83b8d57309214c46e98f330f0e0b8a298c597241a09f41afd0a921de443c11987ae8597001c1af85310e860c1421b82cb1092071ca899335116b05bc0324531886e001c146867306be14541658461284e07bc2819335116a14c2467c00f020a167c50848b5ae8a3e1c0b780b50765149e146955b03fa00f499a97bb0a4e0524746486196de003a424c007086e0d7c165828d284e118446f8d57266a04c4aad81fd007a149e146867305460b4cc1b855d11350b2e003828d06be509c3398515086e07ac9f084611b5221240e382cb1ba653a43a1860129860c1429380bb10025bd4c108f87059a0054977800f06ee47fc4bb87e1268a3d0443048018f56137c13d80ab13010b2e8a385151b5209f44009745116a3d041658cb50fca218446781690d2d233e5aa81b312a122d604a8093002a4f22430c2cb136e581c4d64849800e1184146867306be145421b81eb20ee355c95d876725ea61243c3884906ae0ef2424d077100120ce15196a6902b4834329435f800e0a34339843708c220541af88490a3e00644194849902a001c1468673086e11841af8017106747fc2cd876d0bd50d7e8fa835f002e147a40ac4371066118441e81c703d620542fd928118ba02ec24c8064907b071c3a6483388c2001c6ab9077086e0a3433998490fa6374c6888787243604c436f978322411b7e2cd86488a6323f436f8833000214c2419d147216e4dec74948159a221f4a400d021100200042ca4801a04234bc2ca47d3a41a34bc84480cc8f9b012c8dd47af946228cc4c2980514811eae050958a878f001c9f082c10d81097647e825d02d20f1a3c9ccfb2cb90f1e6d483c7150628ac53c8a7f116a2a1a21bc007051a19ccacc8513316a001c146867308c2566421b85370a724ac4a2a968d0f2510de21b80070a4207ac3cbc2ad006f071c4628fad208a411c01b904c8f272a44549898d300a2a82294c1c70a520ff23bdd0210ee3071c2ca8529918a05a48414437800e0a3433985132b321184c5a843689b35a7c36044378a1e001c83b88fd2042355c14684d90a6e14e495894552d1a10dc6e988e10602544c44c8529017205a4212901d1fce339221bc27d0e5a10dc88790b72fe113660038d5720ee144428781eb309247ac26c8dd306021d9c3b8877b0f0f45d49ac8ffd0a011dee3278f41108e44323b8c535077a4d1462f4767aaa2001428043bd9e82211c5178a31145a44341de44d9800e41dc810850f0a4207ac156859d0b2a05a486790a921de3f6401bc24d006e027a0aec8fd02ba16520f9d225216d05760b48ef282ab1a241b4879281932dec064815d0d52585c0aa41eb92722064003828d0e2a19b40f581dd24024854059819483d7001c38a84d903e641dc0e381eb0e2e1d3690685970e9723148414717af461254bea41eb9ba634ac62e85fb317207aa0f9c7150cda206438b81f3185e17eca8c8d1083e7206400387150cda450c015802708a2119c38b9631002e0ab4906827d23fe003cb128153221e433c85487fd04923c9c0f98f8089b31c5433688190a7e1d2c83b8441075a167430584d923b11d2e336853f000e0a348a180270eee4f7c68883992faa167238bc59b0c1618e238ac3e722fd1c362ce8707801e5a349a791648de72acc0458a408ddf267c207898e84ef2c1435282768a632c145598af7158a2b5429890528dd318fc07091be8dc72c145628a8b15da1a948ab4523960a1a9429146cf978a2e6c6e68b8c8cd71454305963123e615d2329c5970c2106465208ac5161206445454613994e2acc5628b0915c62bb430986790d4e52d231ac103021200b2317cb05148259bc5624277960a09dc57b85cd2179184e5718ad509522bb21bfc32906fd1846007837b0bd64be411a45eb9812003a2e2cfaf15aa2bfc550836922f50dfe1bf85c48bc32b145208ab31f5e2bdc04583411ee115fe13e8a4115665fc40458f5889b726445648a7a8853077c9ad43fd84fa2c145208a732fe21782150d147211229645398ab3158a2b8c57b82a115fd0a16021828486e7) (ReplayFast.packedGroup 6 0x55406680070036043c083828d0ce6488c28a81de83d70554066883c82ab001c06681c70036041c14681eb02aa159cacc850d0882117422c8203054e350c39480a7006a04c48e5882b104620ec41a895b104d080e00d8107000e0a340f581552b3211744a041ebaf4e1ea4bfe8ed282ab006c0878107000e0a340aa8843210d055600d8107000e0a340aa8673088607ac1538d430c321ca20f5c01b000e0a340aa8673064a150a0aac01b021e041c0f540cd800e09f400d810f020e0a3483b8d57309204c4265930d019a055413285a72bda0414007859f26965a340a98939064a080c27b930509d509960aa8007051a006c0668567261a041c6ab813120ee09f4bd685290cda15e465c8939054a0aa4c0d891d013a013c0e182648af305542cf4529821e204a275c2a504cb3d0c658882282ab001c146801b019a159c83b810f020e5664192845902aa169c9aa41558036041c003828d019a159c83b9599064a1164218930d1aae6124253813102aa56a41538d43013a013c50c81c30cea32c4415883b238220d20aac01b000e041c14680cd0ace41dcacc832508b224e4810857702a9033600d930d000e355c083813120ee09942cb80cd064a110c38340cd819a001a132c26512a25e9a132c01b000e355c1468107026241dc08782650cda0c94221845919ba135415392650e511166bf28d431e0d0996003828d0ce607ae287893723cd077e78e891481ef01fc22c40cd851a0a94bac401b8036077c33681eb000e0a340668dd32e56227c07b94e90e86180441489d3060a082c1e3880116922f3c1d289530b1a07f4a98804307b503de00d80cd000e0a3407b857904ca5154007946500e6108c11a4265800e077c33680cd003603dc275874d27c209942bc81eb2e56227c0e384310fc21db429485ea8e9b374c336828d130115e607b859a8a530ccc0f88f510c5d13ae07b81df0cda07ac066972b0036227c0e384412042166c3b68ce481ef001c0ef866d019a374c146898101ed09965f781a905861b0a07bc1df0cda07ac066972b0036001c44f8579038e374c218828d27c214fc2a1857706660d4ca3280f7058a0b043f086c3094e07c450e89eb13fa003450141f18cea1a5c3f2877d08aa26ac8b789fa81ef19b40f6890d22ea09ec320928b0f561afa066c1df0cda07ac06682652f8614a42cf81eb03be19b400d82652f86033413e85790f82212413280cd03d6077c336801b2f8615e4003827d0f8207ec95881c7051a23f40f880f701e61f844cb8065011e1ff405287ab2bda1d342758c49000227aa3a6d2b10aee14ec4bb872d0e9907c60f581df0cda006c13297c311fa15e43c380cd000e09f43e081fb03f24ac40e3828d185a05d4961878b0aee07c404787fd014225dc5f7872d0fc21d3685b89ea83e303340f84265819a071c3a680cd0036077c336908f04ca2126a40923c84cb077c336801b211e07ec06682651092233c07b81f1011e028c05287ab2bb1233e3c3859d258521260ef866d211e07e4003828d11fe24c2132c007019a071c00d81df051a1104222846702ea0d3ca32859b28aa003c032927502a5033600d81df0cda07ac00390771aae612426582652f864aec4e9884903be006c00390771aae612426581eb0cda0994be192bb13a6233c810828d08ce5194007859f2bda0332467c57910930d7c3c3c021004a11421afd183196e456c2804265a0ee077c13289510fa6212400d4265800e355c00d984909960a34aea81df20ee4084233895106a2166c00791ff019b054c93a84f700c9006e0ef80cd0cda001c146801b04ca53a430081710f0e0d7c0e38829078e544c03248298c0253a41eb857486bf077c83b87d306bd1e1e00380cd04ca1d0c18294e91ba6077c2208801019a099400d84672bfa0d7e30081df078e3a7a132c01b06be099469f88df0f0d20560b489cc8f0f4ac4467426586be0994003801b03d6077c06697c5122a11343c394cd0da2233a3c3c27d10290d7e0ef8441088a05d400d81eb019a5f1408281548037033400d860123ca163469d401b86be1e1c0e381df04fa1f04a89801b11a248f200dc1eb019a5f141af801a8f8307ac486478783be46dc04a8441088a05d40f8835f819a1f04132c1eb019a5f1483b90210b2a07ac06697c520ee07ce0b4893c82ab2f0c47e835e819b05540f9878703be19b40f5883d2e561db46d482651ea20332132c169216e1aa435282648a4f05a4293478788ce53340ef8441088a05d40aa81f0873307b46a041f382aa001c0ef828d0732113c3c3891903f207ec91e81c5105207cc4ac4919800e05540ef866d051a0e645e7844f038e07ac2a194cd121a4a0c45a478782aa077c3368007051a0e645e7897b247a013c4ac92252fca27321ccc1df0cda001c14683991232374c3c38981a8be24c61518728923307ac0ef898102aa006e5e1902500350e660aa81df236e02540ef8445059705d40f8c1c700c905560ef866d000e0a3483b81f111c257541cc81550596166c3b6800f12325d9c604491986ae166c419c235001d1e1e3bb92070a850e660aa8467000e355cc24828d03e2374c0ef866d17de1e1c36f86bd05ae5ebc1084155800e077c3368d5717de24c40ef81f1000e355cc2484a70ece374c0f5839920ee10c43c38f4110662dac5e28bc116fa2ea40aa8b9a9067)))) (q (q (ReplayFast.packedGroup 6 0x84404e802703ce56fc0f28e9d1dda358cb65972b27c210c4485833328ca23f416288f522b61f840f8862e819b00dc00d8007051a539421f81e70f26136201bc037055200dc12e8bff01da07ac00d80cd1ab600ec02497d10b364582066c03704ba03b4003801b03d65f446e983e1051a03346fd89cf051a0a94169812b0222004c024890b07a9037e29a8ca4819b097401b81eb01da13ac00381c72f5a2ffc00d97d11ba60f8407d828d1bf60a9447e82d302560c3c0888013009202e42a2857709960de412a80df12ee2d641f180cc84ab071c462825484cb26a44ce425d84ca001c07681eb003610fc6fd97d1051a53948fd8dd3006e0a9416782ef069209bc13d92cb2b26117c199825c8693001c6e9801b07c20a341a488a30b36008c485864e8693001c146801b087e539422f834923ea008c28f4349821e0a349838c8084cb001c00d80ed1bf623f401b810f020e0a34a7287a923ce0afc912843681db001c00d81eb006e0a343149489258e10442fd979f05de201435f84a704ca03b4171826f228e0f9c02f8c4b0e220e9c2ed90b684cb0a34a72851d123907ae01b82a9003607ac6fd8265236220f2132c1eb006e099400d91b10b3a0c1607495bf045e1dc2132c1eb000e00dc00d828d29ca37ec21f8def020e043c3d485130a224bd4283802d23e25eb4054861d171e22620f5c01b1bf6001c00d8037051a18a40f58265241a165c13e8107021e495404180f685cf0d245aa41eb80361824076416b805a07ac94340378056001c00d828d05ce00dc6fd83051a7e13ac0b5842909e60bbc26a816907a113ceb27908b05ad05ae003801b266a0f846e9816b291217ec4858be289d7001c636801a860b006c00383e11bf605cc01b8305013a070c03f806489ab57dc37143d191fa0f443d690b687a30f4445b43e79d26454c84488bb06930d245d443a7934a3fb45a540378036001c0158dfb006e31b41d389390eda0f9c74995f711fa166c00790ef0a5a2da21f3c59b11fa071c84183d193b242da1d3c02b05ce001c00d8dfb006e0e641f08dd3291217ec48588f88733006c0b583570eda166c8b98527078500de00d800705ce0f846fd81730a4231b40e38399006e17ec78393d107a2019201bc007003631b41568939006d0e66003801b05ce00ac6e98c9718da14843cb4349967a2e34b8d89b685cf001c015801b059a07bc173920d1bf631b41ad42e7859a001c00d834905ce522c5fb4349800e006c166830501565f946b9834886b7373c4a38daa8693001c0e38939059a09f400d8305010a013ca4283a710810c161468d6903d64692166c0070056006c6fd820304cb48346368dcf074e31ea101c01b1bf6423c28791b11272135428785350ef507aec29812b02e60c1416b4155ac8a1922064ce112bfd00ae9f2801b80360aa400380c91ba6006c146802b17fe56fc0aa82110e861804a10830502920b0410f82290e3e077c2ae85630ce611ac986800f23c6004c83b8151194a242c4bb4151a842003c8a394e9094e2ffc07d8fcf1b5225dc20386451bd2217c8e581510ffe265a0efc6011a760b320aac203003600acadf8007051a0554003801b051a243494181ea819b35946348cd91a8e5c6c4f5406b98ee0e7464f402b800e03246e9801b051a041c087802b0f520a941a497bb1d1a2064182814900d60334a7489d710010336003828d021e0d241528dd32eb20844479844108ba008c400935512164d24368886080d7001c14683491f3e00b40f38bcf2e563cca015c01b021e041c00380c9051a00ac3a185672842099410582c1123a47c404e806b06b6003caf68b448057006c003828d0192033484381071ba6099410880230056079422e8eed07320f9c17781de8997190437443e7851a0a9474643999ba6355c470930d309244344304265800e0a3400d8107054a5a9a0efc8fd1b52149c32a86310cee5234545415d873219ca066c10f020e210c68840c980360aa4003801b019a03240ef83e702ba0a3413281d52aca20541fe426597fe1454a29905a82bb001c146801b019a56fc06481df04ca057413e890d0407001c101801a88b3451c2ca81690f4d09965ff945323c619aa0efc2650192033400d80fb04fa5eb440c81de87cf14341b9cca50a85099600380c900360334adf80fb051a09f4bd6815503bf5f140ef4155845248540aa40c980360aa400d80cd2b7e62d4003827d00360334adf80c9045e080c48640c98192001c00d80cd2b7e2ffc14694532286478c339850f0a61080e1468d5703d73eec630415dad5608ac0aac15505ad03b62878ca51e0d032600d80cd2b7e62d400d97ad000e09f406680fb051a032407680e705ae0f9c0ae81df97863d0440a86ce82bb001c00d80c901da0a3407382d707ce03acbd6827d019a143c2cb920d1e861eba064c01b2f5a03340ae8597241a03242bf415d800e006c0668111009209f4adf8bff08b208bc4868d5720ee05bc0ae415581663eea066c01b021e001c14680cd02aa07ac0ef82030cda09941538b5e84cb001c146801b03d6159c06681df13ae0dcc132820308ba19b4c0d96f712390dce0aa84f303d5080e003828d08be556c76141df800e0a3400d81eb0ace055406682030cda11041b9826503be082cc0d82a70e51077e0ef891c84cb1bd41169273254a02cc3ce420383d6) (q (ReplayFast.packedGroup 6 0x6c0038733021a0b640c38819051a00747038103005601749ee855d2f8605ca0f5c00700360b640c38819051a00747038733021a040c015827d0b3e03b400d801d000e1ccc08682d9051a381c081802b030e167cb01820d00ba07fc05c8c2d001e57b45f48234830f001c146801b05b200747038733021a040c01580fb059e0b4c1818cff045a559447e83fd030e197433f9815156d00aeacc850d0eee150c38b9351115e2f6ca40981b17a90076003801b05b200745d190dd2db2079ca5b802b3111076e36892b904f100ae2ce83e8803b00ac00e926503b662ca00ec1f10056001c146801b0e6604341019077003a0e940f5957f0e1a1b446f0401d800e006c015820320ee0b640f88733021a0a3402e93dd28de0824ba2801d0ce508260f8801b000e1ccc146810d0056080c83b82d90206381ca378d6d213e0076218827d01f648342cb8b7b2f5a3d0c104831f003a395ca739815170d08265998b2e84071ccc086820302921b04b2e90e703c9080e16c828d0dca5d64873969e83e300ac003828d00360b6402e81f124ca07e4a2f81fb0dca597405480b702461b1c6a191e73156113433941f1800e006c01587331c0e040c074908e83d702a4104863481d3079c8f380a9042100ae00d802b01d20aa49068597000e0a3416c82d3028e04e4156827d2152443c8678f01018a49fa0d6c08301d903a6003828d00360b64015810910e603a40f781f90b3a00dc5e3823e81d303a400d802b0212001c16c88730b3a3ec429f40e9800e006c16c828d05a600ac0a38109021a0174439816f059e0c0c07481f9240203346ea859d26625a342ca8c6714ee58f43968a2d153e5cec33a87ce81d3001c00d82d904fa0a340158109021a0b3c18188730eee19b48f3977f0b3a03b2015c00700361ccc01580e90b2e483469f81ad0096194a0d6c35d0c2103a6003801b05b20a34399805d10e605bc0fc81fb006e03a460d811b02a3479c946411b80fe534403240e9800e0a3400d82d910e61ccc0fc81fb006e375401580cd0b3a1ccc0fd81f90236479cb7b80e1815602748ea8fc11131033629c8c2c806f5f9461a402b8036001c399828d00562f3cbff853927e500ae003801b0e663764015800700360b641468733059e0c0c02e887302de00dc06480cd0d7e1eac04781c900c90336003801b05b20a3402e82cf06061ccc0158037019221cc0b7861d014a357c0478064819307f401184672bfa4adc2598e32806f006c0038733005607f40f0859705b20a3415882cf0606480402e887302de171c4ae837f001e119c25983cd02a61b84032402b800e006c16c828d0e660ac4439890303f207ec239809d01565f946ea842b0b3a22648ea81528037001c00d8037019a03240f595e9006e001c00d80cd0056206438f80c903d61d0c1608149240a071c30083e1041a0a340ef821f0aba158cb4894e5194a003c986843112ee05448e5882f12150326003801b006e033401586010e860b04106828d1ede0f1c01a81df0aba163468f94e5001e54c45a2402b803637ec01580e9000e09f401b80cd041a006c97084eb038e032401d804103e2004c07081ac83e300ac06480410036001c14680371ede033440c97c500924d5427584268193001c00d8037019a00ac064846b022215a4b7840c9800e09f40668819005600dc105801b051a3dbca72891d0192157407641eb851a1434928846b194a07ec2a1402b803637ec275802b019a07ac8dd8043266a0b2a015c0cd1032001c01581eb006e082c00d8927078e111c225860b02ea09720f5c007019a00dc00d828d2b32111c225817503d607c470441eb878e158474440cd819a006c003803703d653a430082030a1a19b4982804b0086003c95892051ba60a3415181df07d609549a2897684bb559440a859483d7006c01b80cd019237ec12e81eb2aca4cd40ba96b908b1097600d8037019a0324003828d03f614347cb846b010207c603f809d014e05ae0e180648193001c1469251087e4c1408780c8819b05ac066803703e20974003801b29d20a34007930d18a60a941f58b4484bb006c6fd81f102d600dc06681eb09d6167c18241f1800e00dc00d93e103e253a43a1860103be0b0c101855b12f1080eb4884750ae907c6003801b051a37ec810803725c205ac0668c6d03d6273c0f881c7000e0a34666958700c907c647e8dcf020a42dc66a41eb8a2a182cbe64173aaca11620b5c01b1bde00ac1528c5a81ef3d0442340ed809e03da066c01b000e0a3401b92510a1a0dcc01b9421000e006c14692510a1a56649f0908b1d12150c279857728ca0bbc06681c70fc223143dd88b713150336003828d003600dcacc850d0a863a242bb8447089605d4a108f6f100a182c37a981b019a0d4c0b594851c461652066c01b000e0a3401b9599088e20143058e89089605d437a8577284216545e18e22806f006c0038037019a03b40f781db28be4994b2e80a90166374c99d86c709a205cc0f5920d06b507ae1468d69234a04ac94c985281db001c066803728de006c14680ed03d60f846e997d129da084404e81e72b7e5b2cb9583c72bba0e644858ccc83d703b4066803728de006c13e8597241a0b3407d95bf04225a7cb2e80a326761b1c93684d11e86373c1738c9907c503b600380cd006e51bc00d828d04060f846e997d129da) (ReplayFast.packedGroup 6 0x1ccc0868e0729d2374c400889d012a28148ba8343143100ae28a8eef0ac620a2006c00d0eda01b400680cd00565ffc0f7914704ee0244ba480ec819b001c00d801d005600340369335051a0b646e980cd05c60aa401e922702c503b63d890b681230244a7387e501da176c63540ed947245bc57940919a9a2bc2036c007051a007401598212baa00346e9801b05b2017404894ed00da166c1044091800e006c16c828d003a00ac39998212baa00341698147012103362fd8f0518ba170424a86728057003400e800700360a3401593351a7e0334076845118ca10a2076c01b003a003401580cd000e0a3416c8dd32402017408684610cda5cac40084670d7e4d2402595dd03fa008c05c80ed24c22f64aaf40ed88ce012c0fe8023066623f40f78163244e12dc8e195930c9e36a42bb80ec819b34fc99a80071ba60a3416c805d117234442148451019313fc0868013019100ae0068007003a374c146801b05b20174399820305a6051c015880126925754048c06d0b36226a036c007051a006c00680378e660434abf402b821a001c6e9828d05b20174502859b2afe0094383400d800e006c00e8dd305b20a34006945f059e21cc01580370552001c00d828d03f607e40a894d122ea021400e82d900ba05bc03696f72366058c35e988e80db07e4003828d0236088201bc02b000e0a3400e800d03f207ec00d82d91ba6517c43980371baa0b4c02e88010d7e577403680cd05520242070d68d0c7e25da048c16f012247a436880648123058c25b81c907b603744bb8b59204a1712036c1f903f60b6408684611a820274a68929702c500ae00682a9000e0a3400e800d03f207ec00d82d91ba6517c43981c5006e375402e802b140a41dc45c809d0f0e03343398537252e22644228f008057001c00d82d9051a00340fd801d1ba6517c43981f9006e13fc426847308c245d450c88990cda119c29d86490bbe21e47c985ed10c5003600e80070036374c14682d900ba1ccc07d810d020600ac048946f0422080c01181e51d3a3bb41f49821075a10c46b1890b06665ccc00686d100da2f647a0864d0bbe03845e08b9b17622d545b583692a15003600d80070e66043400e8dd304220794218946f01f60b640f58149028a1b0436185df0c82129cb248c5101ee07b468d8cf919b2003467741ed8c661a4434987e50ba21df467641eb8036001c399810d01f600746e982d902c24ae49138f410c9a177c07bc0e117822e6cb898b6a81c303847608b8716b617b45c040e1972e1b645c44091800e1ccc081810d1c0e0b6414680e1075a2f6c04891e703da4a32070c007051a1ddc8f38513229a024603f917501ed00ae00d8007005641dc101402b800e006c16c828d00ba1ccc0868e07003a374c1698145140a22e404884fb010602148ba93510779007600d801d0056001c5d1812704160b6407081eb184a07f20f5c007051a007400d802b17460b6409381eb04163dbc3998e070c6a0274a6891d502c10386003828d003a006c0158ba3024e07ac16c959901c200d470494d104f107ae40284c716c503862868ba304160a347b7967f0e66381c29f86350ac2150c402948126a100ae015800700360b640f9821f006a03848dd81090096057c44d814911e21b02070c02b043e00d440c8007003a082c00d80e102e622bc146959903f62f5449d8431009e521447294d103d60b640b1421f8056087c003828d00360b6400e81f32c620b3c90181ef2aca319c1fe81690d262174238421f800e0a3400d82d900ba21cc0b7801d03e60b3c01580e12b32143491e856f010a1af425041f38b3e15dc003801b003a00ac0708173115e0b64146959903f207ec218923d089e1e5404e948511ca53448ea816303d703ec0f54173821a5ffc2fb93f281c300ac1548235005605cc01a801d000e006c14681f319f615ac30580e10fa605cc00e8007051a006c015803503e633ec16c82350ad6182c0708c47043d0386222844301c237648dd40e19a8607ec23980e0846b00ac0b98035000e007400d8561055207ce16c86c10292057a0b9c173055200aa0b9c00700360b64439802b003a0a340b981f3043e34fc228823500264c1211ac007051a007400d82d910e607cc0158173043e34fc228955b2c62559447e81ef2446088402193550a4605a46e38470843f1434066853c83e705cc015801d03e6008c00981fd0a1a181c29e41f3800e006c16c828d00560ac400e817310e655ec3368519044211920b9c02b003a001c146817303e6008c00987872b3207f20f9c59f003a001c146801b05b20b4c167887302e633fc0158d4303f60334197911723b2061c25983db03e6184a0c3c6bd251105ce003801b05b20a34015801d02e6008c009809d01564c840fe853b08e657b444c91d51f1905ce003801b00560ac4481859e81db38a4299847080570074003801b0e66381c081827d02e6061c1058819005603b43e3402b800e006c16c828d003a381c399810d020600ac2cf41eb907e6054349867f1265061e003801b05b21ccc0818e07051a0b3c0c381eb03e301fc07b41eb851a07fc8fc81ed2515061e93987170e2905ce003828d00360b6400e8e070e660434081802b00ba061c105820d03d605cc0f881ff0c6a30b488b85170c2a02e4104c89b01b220ca0f8c0ab0f0e137c3c986be82e7))) (q (ReplayFast.packedGroup 6 0x796088803b009207920f3c675246a1f943be87730d52198c22b8c8883cb0034170809b1e0e0644aba822323da2d120c8c2e116f60c2461081571ced05ce5bd817282370c24170827d03c900f600c801b007a4324086800d2842064418482e104fa046c0f2d7f1124643ca08dc10d05c20034184811b148a446a0c8d39f2b520d3469b411b801a15dc4d18a8d14b648fc53a403d8032006c086813302ea00f408d417398423284a63411b821a003417085a30136308417097ad02361c7c46d82190aee308465086910fca1fbc3a387610d260c247c489670da640c47ad817b062d046e6508b7b020a1a4a01ec03d00370064006801b023605cc0c841db86ae0f0c84d4191a28e6264c3d87df255a1f5c3bf87730eb20644491830906ae088c1e1909b03b643b40f2907d231a365a0f2c5df0a2a1c7c0f1863883b731046628d251dfa2f320c8c923313206420b9c09b012205442fc871f11b602ec10c85770446057661083091d5a1a443f287472c8653644968b150d250546610815082af24b444788a520b249bc1a086a30d5231e20a8c1050d263ab40a4c6a914e9046e00683090a1a50842a1827d0666533482c8b1502365fc46538e71238a33bcaca8cf8823700342868543299a0c241999059162a3a242bb867518421a443f2877328420f7207cc5851615024604d83091f122dec2fc80bb06ae08f2034d72f27a208a405b8c8e803700649fc801a80bb48d43f287630d265d1c3548b3f2a0e31e200dc00d061232840ba801b124601a4c3d809100ba0db2048c27d2fe239c48e28d011a4a4da467c4069a8425c8c13e97f1299a3d54816817d1f71006e006801b01363084230844300ba2dec04d805d0a2a19d465086930ee615dc40386eb07624df42e385df0432270c5858a8d14b629d449a8a4280bb3bbc8e89574803700346108ca128420afc1ee86928033017400d806900323fdc048800d12460c2415283c32225024600683091fee024415283672225006600d805d00d203e474e815100320124179820681f3017428780f79f163c1a034c10f179e1d4c843405d80d20034184805d1246033202ec00d00360aac02e806901db0c2404880cd8eda166c8ae4091925a3e244528d0f01223ab41a08bfa812324b47c48857111e601c452406980360aac02e800d061201a404d892301223a740a8822f28aa0064a618f8705e65334489409184fa02b4bf897ef220501a600682ab21e2143c7838673066603e474e8f4509360c2482c86c880bb2134170401b81ee0174034801b01f60034184809101da033408488cd2d8103de00d810d00ba01a407b809b141103de086810f0ea619cc192876d0b364c3476340ed89ba0c2404d957d1246383473e894480d3017400d806901220894084876b019b1d4c08d4091801a32849068b7b085e0a82034c00d0612017400d8175021a043c1708069012219cc3a980f7091e1db42cd894a81230434986800d064a2efc111859b1d5501a6086800d1f29017600d80ed007b043c8f38c570a85006e0ba800d007a01a401e805d00361082034c06908ce0c243b6859b1bce4572034c309299a0334650806905724eba036c59b2f5e21ec114405d807a0174006830902ea0afcb919455299a024494195d1019a19342ef8ca118421a4434987e3235601b2048d4cd061205d404880cd92463db2048d4cd061232846108693012227fc791409198421a443f191ab10d237a432685df00db270c240405db0e22ce201ec2ab00ba00f4036876b001a0c2417081750122146c1bf82230eda166c1ab8de7070640f436881571e11024633996b30b8d01b602e803d019a0aac170846108ce19b403681372ff207046d7876a807b017401e809101db006c3b5409188c219b48db853f02ba58a470b876a80bb024406680ed00ba03dc08dc67308a2439c4b78f4481ef03b428e85bb2d8a1b7a02ec2ab05c21184233866d00b903b637a96cd0dbd017603681372ff2070402e85ff04b21b7a066c00d241a2dec066828118421982066cb7b241a165c0068ca108ce1d9c1998eeb0afd0246048801b01933a74117409185560b8401e93b308c25c8c33691b7005a1dac036822700b901b60df88d503525fe202ec1372ff2489c0e093ff017100f6713801b042d00765ae85cb143d006e2878776801b001c00d801d001a00f45d1820b051a3dbc36592052fa2049c16c967f00ba30948dd405d8c021b2c3998e0700da18d201ec01b000e003400e97d1024e2e8c16c967f1ba60a3402e90dd2db251bca76975903ce1ccc223972b139e00f4048842319990246003801b05b20074006967f17465f4486e96d91ba60a3402e94ed024e5d64399802328de079cb958447139e334c01e80fb002e02547fb8da90bc223f40b483e2807b111c74e842303b623d2015ca2b0ba22a1a006c01d001a180400d86cb000e374c14682d900ba00ac69f8091304205cc007953106ee326c0fe8013021200f405c816301ba25da048c01d00360034a7480071ba60a3416c805d10020074006801b0d9600ac69f80071ba6480438f828d05b2017499a809108a24c140098a048123374c14682d900ba0322015c01d001a180400d86cb000e0a343998e07021a040c0159821115e57b464d87c700db02748ba8d4f2d6900ae003801b05b20a3400e800d03be00ac5ed86cb00ba) (q (ReplayFast.packedGroup 6 0x40c16c87330a8656648fa81090c6a5fb4372814500fe020c7a09649112d0426105981b05a6593c09293c0820700aca10868f250a0ccc015810900be0a3400d959d0d2e1f943be84550d1e00340ae40e9ad76193205dc0932cce02ea036d7671bc900ae02f868f001a01b42a1802b0a26144416c87331c0e040c31a80e91b8100ae00d810900be01b4783815b0a861444960810f0fca1f8c8d581731d5a00ac08d86752de6061449f88c5305a135a0c2c67509a65bc40b79415094e205c26b411b8d1e1ebc2e88ac1133a6014568406d80da0ccc02f81090036056c08d873301f61a3c00696b10cea4b043f2877d0ee6116c51885d11581046e00d810900be01b40ad81730d1e00340ad867b2d621a4c347815b25821f943be835306960ccc146818502365b2c267947f23ce0de4b78411b80564b043f2877d0cea046c17a84db017e2b7c56e9467146906163d785d1158248245684173830a3ab20adc68f001a5ac45218b0716021744ab1410f8d1e0034b58867525821f943f191ab0ee6468c0158b652c72172c537406d8666017c34781090036143c9cf859d021e4e7c28783330212017c00d806d02b605cc39980fb0d1e003496087e50fc61df48d5845b14f6298c4ab88170f8a129c2ef84f9082a402a0b9c05f0a1e042400d868f001a4b043f2877d2d2210c422a815d94f6255c26d415b879a18fc9e8410f851a1a3c0068ac71602539c3f2877d017e482457296cb15ad01b602f850f06661a3c00681090036568490389bd1c0e043c756815d00da1ebc2ee84db0fea2a9a087c68f001a2b1c53a89a309021aa45b0410982122504084868f00be5c8c0878107095600342a1934d02b504260b9942102121ea400d83dd1d5905ce084801b25821fbc3b0817300be12ac3d48ead00560174b4a81b304c90616347800d00560574564826482e71a3c9cf859d00be1ea49cf84ab0212006c347800d02e605747564173a5821f943a387c51d2a177c253972f043205cc129816505d62974564898882e74f440a8864d2d76323a0aed2e50bba298417a8a7882b70a348f380e9014e5fb4a794157a2ea06b2084c7a9003604220a8c63f23924f42084c68f001a29d424086a9216d017e34780cd0032026c78383330a1e1ea400d805f25821f943f187470efa46ac33d809b148a270c2ef85c3082a086408d90ad02120baa08dca63017e299a02fc01b0d1e00345468a4314b629d434086a905e21a4c02f823710d904260b38a4e819b5f9404d40198032033207bc5db145d03b663885dd1669033600680cd2e8e0246c3c8090819b259c57c8a5b14ea1a043548c850d25017668296af2465006e2bb939f02d1006600d8019001a033402e406da73e15dc036405d81364e7c2bb805d00db1f1474a85df094e5cbc7838e9d192e01a490380b3088e01b2066c09b273e15dc0068309003259fc170911b00bb24a45e885dd1d59006e006809b273e15dc53a86a914b612041e2401980360174601801b00320a44338800d246e248c184813305c22e947fc405d8036017400c828f0cde0334006866f0a860cccc4c815a819b0034c4c86ad2afa329c2a18f4506660e5c55990d71481017600c866f17ca150a01fc00d1619006e00c803f003603b4338866f00ba003406680f70aee1a8c04d800d184219d433781572922177cc3f81e30b8503de00680190cde00fc00d867100ba3ab4066cac715f22ad46bb8ad680bb026c00683091f120174066409194721774555401b80360064338923680bb2dec04887f0807f006401f800d05220a3c337867101363c1c9cf85770eca0e5c199805d0666026c82c87c51d2a177c253972f00d2325c059806d82de127a02ecc210902017201fc3a10135006e00c828f0cde026c006801b007e06447a2806d012347b4777406d80360b841d5403f8136006c00c803f053e0a3c3378f4505c20034184829102660614a3291ed1dde084c2cd806d0eda1c0a01fc09b0036003400c828f007e31f40b9403f85c20034184866f0ce21d940c28333020a167c8f6911f0e5e3daa00dc019052204cc147866f0ce20034184809b05c23c1c9cf83a121ea037c01f82fc8033003400c8027002a025400d809131320c2449180f70212451cc3d92ef0fae1abc3bf874f0236451c49183090786088c0ed8f6502a21c7c11c8b7120ea3dfc5cd4151ad8a07ac11d8a40823700344918309019904260068019002a0254048801b31320c2449180f70052009ca10949f0a1e08bc04a9455122503de13e97f1194e39c48e28f5516aa022c67040918036006400a8095001a026c07b81090a2a046c38f85f90432078c048815c82372dec0a84109803603dc076c00d01d903de00c809b0036481c783403d85c20aaa00dc019020e3afa00cc00d0032006c01e81e5023604240ff80f703cd07ae1ab83c321fd079e586987b228e248c184989921da177cc3d9615228e1fec25383570786423207bc00d12460c24c4c942101ee09f4bf88ca71ce21abc3a78ee5238a41f208dc00d02660444024811b30f6451c18482e1124638dc8898ff92eda0d045ce411b801a508408d41e5807a006c00c81e5021207fc04d800d01f603dcbd6809b03ce1a8c0f5871f03c608642fc8c210ade05742bb81ed90ca3cfc21e82e483d72dec61094c682bb088c2b7857702b9079e4b38c2103cd) (ReplayFast.packedGroup 6 0x242058c68f000e03dc00f8677194202c40f686810d221f943a382b90ba61dca15cccc31ad65d820f6c0f70d1e001c52d40b18d1e001c54640918d1e001c00f86910fd61b5c3f287470122026c0588515082a177c07b81ed05722a320f6cc3f17e656ec59340f7813602c428a801f0a4207b407b8b3b1d5902c634780070162007cac8809b01222a3452d82cb19424202165c6910fca1d1c15cd10514e902c600f852101621a8c34780072b221a443f191ab0b2e024404d8309185234640f682fb2426177c17582f30a5e0f120f6c01f03d902c6351868f000e007cac885211661007e00f85211909007e15c86250136024400f85150e3e172410c80b1059a086404d85150a8e1a3c00382cb043e1a443f2874705ce467c59f8ca12a850b9e18e9543164d0b2e04d85a10d464b043f287e30fda1fbc8d587a50ec20b2cb0d80f705f620dc909824b062e0fc40c685f3018e1d54aa1889111261be2165c6a32a860b2a166c68f000e0b346818b57043e1a9cc1142cda5823ab43f287ed0bb61d1c3d282cb215a2ca2058c5150bf2107c0ad864c803f0ae434780072b221a443f2801f0d1e001c65095431485007e15c801f05ce1a3c00395910d221f9416687ef0ec21f8c8d585210b36189404d85a101221a8c17d88372426586c96483f1031a177c125826f018e02c4b4582eb05fa21dc2f987550df2550c45542fd8d1e001c18482f3a29e154486142eb9a66084a173c68f000e564434887ed0f4a0b9c1658b26859b1a3c00382eb1455007e290868f0b36024404d841f2a32403cc42801f170a4a0c78d815285731a3c003809b01220ea4aba959105e60ae404d809107521a3caba80072b221a443f191ab14560b3452142f3875255d42ed82f316021a8c34942f38752002c199920f29ae1ff400b80151e8a19b47c342eb8bb63ab454642b9813602441d485210d1e55d42cd9885000e564434887e50efa291c1738b2116262c9c58e82b903722c5c92b9533094e3652173c68f000e176c7568a5a85cb441420a874f0bbe0b92171c51501ed0b3690990b3106d0b2e58e8b11163612b4b8042b9813611049e784a712523a52148c1652eb9087e3408a5a83db4b043f286a32a863ab42e98b22831f110420a93cf0bbe3c3a07bd2c10fca1d1c1859093215903b622097de8123148407682e301da00640f786ab0d1e00340488ead078a3032076c5d9031e00640f785d92e91006600c802b01ee2aaa00cc0ed000200ac07b868f001a00641488ead1bf219fc165869281db00ac34780f7001a0b2c01580f7052200646b394c680330064347800d0bba0a4407b802b169a259c33d80f7000200ac5ca80ed3006087c255873301f607b2158c7e30fde46ac3b086b722160c52148c0f700560ae414882b101350ae615c8291852203dc015801905630004347800d05610066347800d061200ac07b892d003222a415fd17510e10ac67568af8852300ac14882cd051a2ff2148c29105ce00042ee868f001a0afc07b802b05622eec0dc985f01d90b9e14885dd0d1e003415f80f700560ac458f929117750a462ee868f001a03dc01582cd044e0a444328bbb1742505c4d84291851a5b2c28a829085cb203c90942cd8d1e20b400c42cb8d462eda15fc02b01ee1a3c0068d150cf61a8c15f800121c21a4a15fc02b01ee1a3c47d8018850317ec4024235896a08d2113ce050502099c5d140f78d1e00341138ab501ee0afc2558227000229e4530985f0366263a08dc6750eb21d6c08d877281ef1a3c0068227057e0004166868f001a00ac4b382bf00024b043f7876101ee089c84285db165a3f945b942b9805636a207bc227057e03dc347800d00023ab46cc8c790d521a4c9378b611b66367c67e89f681ef03dc113c227057e1a3c00685d900020ae41999411194242da113c2bf0bb20004756822705710afe15f82cb05c7162454742cb857e0b2c3478007059b3ab455a42cb8056024215fc5d9057e063e2c2857b0b12026c53b85a10d1e001c524818f154619d4a3a81b910ce21ac0f2418f95461a0433a947505f6063a15fc5d90d1e3ab40038a5b02920f120f2c6750d4651d417d91c5036206dc0f287f304960fc44b242b98cea149432d865929310ac66d185dd17550a86045839d1ef10a4e28290bc85234daca06895e851f182c402428184ba33ca113c521044d09eebf2840284f30a345a7427780523d1a132c469205509769fe800c83271a8c0c942598d4a354212ac6a90bc908fe33c97ce847b02dcc5142398d1e003211ac43b2ae103e607c8af8845b28e42c28a3e844f0d0419d8708844b0d8c2414223802e084a10fc97112da258a10bcf1d0882504414980e282070ce408141ad835a2dfa104c5d70baa2d0a103ce311585080e1b48f7683ff143c2e385fd2e5d040e33a81030fca1a4432c959a82071df408141f3816e49720f5c20b05ad07a621f834d2dde0d541a689f083cf5ed49fc9411064634da0ead27303aa08bc11686f505da07a405b8c9b05ae11e409041e58cea19eca4841dbab3e0b420d6c5dd0baa2f2a0c8cead029242da0c2c4a7249d05ce7f88e491d020e24742415d837e07042ff415b8c8a5b24621413782c6057c0cd8136823719643b7410f87521054959862107f261f2081cc330ee5017e0e7811880571a3c006805f051a00ac286942104fa))))) (q (q (q (ReplayFast.packedGroup 6 0x49d40e38645118a047c4c2439f82a64c5c022839f1a4e36d4215d2830c8250c4360439f8612232486540e1838e114421b80e1080e2e4c36087e105de10f2166c2a50536017c00e829708564f6c20f951b25da4d5c9a9819f08a219348ad82cd0bf641dc1cf442b85760d5c3b3843712ee41dc22d902100c90aeea11837d2f1e0aea14dc42b003a003c02f842f06ae0a6c166d3db083e546c97693570e564d4c1ec98a50c9a0b341d48622885f0074152842b001e0c2437e93f908c211140ba8179177e49d43644179838e13740bc442b803a003c02f82a508ce5ee414d845f0f4210ac217445f8ea2546c9ed916b033e13046a4442f801e1bf47f889e513da26fc4f389d5134e43dc4e3442b949229dc68b8aa2874b00547a6435b932e0d6c4c5437f86fe2a0a1aac6770cf22af2195d36d27b22bf202fc01d0b321a64170401d85c2528c151805f0a1e10acb12801d273e0cac06f830906aa071c46290651f5a232407f88a486ab0a5c287867306aa0c7408792b32392629416684f886ab0e9445998b904790caea328be5069e3e2c22f405f8546007421582a508ca09f4056962528ca0c241aa842f24ea1c9c02f8811045e3d044948d3080bf10ac00e94652c4a0a94232827d06aa10bc3939275015a0ccc29085770a6a0cac1dd834b1b4219cc218847508e242ac868911100be3e0a238c4710ad911d618481e32ec608547a0935712521f842d689b288e35ac41d1947a865709f4ad0822f1e82290c522832a885f0c2421790ca88cb5894a32834f08bf4fe418484611f2a11140e3842709ba04cc3f088c90a56061222cc0a3264d10ae151842a886f0c2421b4451a8aa25da215c2a5003a0b84783854508ce164c184842b2ece5e3c1aa84379ca610be4648857114a223c1b480ff1fa110ae17085450b2609f41848f07052e150ca2a866d05da0d544bb939900720f0e7a0892886ab02b418484bc803b0a9400e42e9930a262caf1899e853710dc4c64095ae76027a00ec09505c22e4c151801c830b27840728167138d03aeaf189a6803b1a642c98bad1e0e03ac00e807301460284174401d838e1f840c2801d12ee23144c58997080e39a47254185838e1f844c640eb8d3215dc83b846706aa23f4051935700e61f8400e8991131a26144c58993133606144cf409585c21a6429a853b012a0a6c0248f8b01d61ea4088409585c22e4c04a423b8856263204ac6990b26114404a853b28ca15dc2278bad0a4214040d79357314a1cac183823b0d810d5621782e88477177c13e8033013f2a7c53b875d145900ce6318ed51706234c8658249047600cc04f82f194560bc45144173838e1f844ef88c520f1025634c85930a6a51942bb8bad038e02540b987e1131a26144c589931336267c1e18990812b071ca328be506aa0d3c5e780952042116222dd167256d1146228927520ee4084a328bad256e459c22cc7e108af26344c998971335114634c853b28ca164c2bb84270f52071c3f088c5131a26144c589931336267c4c88e6b0785113ec1897550d8110f646289971fa6262a21bca97149229dc52f9241152503964df89e313aa03944e34433930e262c4c480e5132d10be05a84cd07c510ae4e48993132a267c4c789910876235a214c0b925d60674b72442380021f120e9c05503a51086541899914d65c6c56d4419947209d457a4415880213f211acaff160a142411a441187461f5a201c99f130a09d44c543fd958a2a2c5868a7315fe2904b388b0484072a8457f8ad50de6080a1fcd78f06fa514407443e995422acc5628ad5148210cc6aa43e7a02e109a1b9c1b909e90936a05828d06e5074e0e9824d1e290f8e70a86be86df3c9421c838106de408c1b78f291f3508261048cde811b02346a0834d08bd0f8694196bb09cd08d656a8b0d15662b8c11a8b0487b7143c74e949f0a8600a44de42b9852a0ae2195c3dd145a28fc517840d06550e9628783a51e0d0cae51f8a430f9228ea166d611059907a60f4934c8653508c194837b065612721e8cca1159629a456c8e3915dd0f1e722966d1c7e142489443c58dea16ec43a967a842f504410b81e884e7160413943c38bae061633c8dc30fee177c3c68184877b12c41d6c4ed283242421d5d5c126610e9e28a881921490e96ad08d8c8747468c2eb85cb14790e861a5835322f10afe476800d13062414bf682f5057e22f21cecb5517622f345cd8fa516790b2608382c8873317fc3234383829214b44c6891b15250dfe53d833d14ed0dce155933506db5a9c932945f05a202cc0984363a66a0aaa1adc99f13121aa4c2d41498d4605221a4cddb084d0d0e7868fb304763ed217ec3c306ae0bf4213916c865f0a54b76431f89ba383421382fd23150c7605283a3083261f2165c33d05950c3e2f386b48617174c65742cb86d21a2490492210f02129c3db82cb0d7d0c1635185e7293909ce1398636830b1afc219818484e709cc683430389ce407405c42fd9ade38ac5b38d8a85d72db471f42e7af3626ca166d29f30f90b2e2ef98008573112cc28426b8da21e8a116d7ed0aba271210fc0b3016a188a0f6c0b704d63d4a0f2c76d01ef14542e440b187523faa048c49702bd007e3e290b31d29001e347852101361684003801f012216142bd80f91b0a2a2443e887f03ca176c11640918d1e001c07b80b1043e) (q (ReplayFast.packedGroup 6 0xb3616f801c8507172c0b4943e84a71da400741018202007434d41eb88322a0a0cbc67103d505b6831831a82b303549b740db8d224b0433e8d82810b021414191b901b60edc1d880a5016a0e6206dc28301b6193a077cf6120ba05ec81940dba37206640f8808504a6065c24d82cd01b65534286804b23de49a4b6383b307fe1f6206dc0db237252ecb5d83b281cb3ea475d40db859a51b4129819903e2065c14180850c8e4b5c1ff94af0c4614f4980806f25ae513caa5816503f233acbc9816d01de02e415180db05aa056474d892501c90b36141853f295e191a129c2cd0a7e0214129923d093d0b368dc866d0a1e56d424f4253893262e42a08283010a191ca57853d0646012c90c41998506191ca5783ff0a7a323ca02864707fe4b5c32780850a02036c7f3819904a50aee53b981f1545000e88e8ecf222a43cc858911f07da000a141c28305374fa4393956c85070fcc9988c8f0a1e16ac9fc82a9273d08f65458a7305ea2c320f8d2c703e108ee117854324c24dc4326422fa5f201bc32641f183e20c8c198853d0b2600320f8c3b32b6a0ffc36241df9b02363c2f48d8683af3e3c23f414985be00e44d1898901d605244c282df1316261cbb289990cee176ca468255132e26549b9801c807300e4006813505be0074a418dfb03e104d634e800c807300340ef9765041e08bc6fd803903ae1a7201cd021001e04e401c976700e6519409a80d50d82157c1b7422f801a04e410ac01d0d39077e2c881de83af0a5c09c800d2eca083c00e800f27ca520c9708dfb038e1f8446189c1004e00541d281d71f4e156c8fd83e712ed083e34c800c83e326544c481670865061e16d93e080d30f140344185960a2bfc5c8954482f34cfc9a7864682e70e349a7968c827b4c4411e9200827747b4bc7962507a904d605180a1060d04862af9450823f25242a140c58ec25a5452f4003818a092400140eb948a59f2070c421157902ceaf68b0f082902c6755838c803b0a8c00e405f946629f413a8ad2803b0b8434c8297003a0b84152922900be078cb14855d074e19cc05880e12b9602cc03991ff01465372059c27d038e1f8418488c92cf2457c4dc89b50bc626ca058c2e1003a017c2ae8673054a0e9c2b1962903c648a413e858f0aee085403680b108ce02cc070c6c12b1a1afa059c33327f20c245df927501662324b3c82e7136102ce18483c3140102c605890770d82439ca1940b18862559418480b1080e038407588c91ca60e9498b9275002e083c059935702de3c8a075d6b1061228047ce88a481c30c2437e8a0101d502c618484f913a633341ab89770dfa28044c6405f85c2007415280b1038e017c01c807323fe028400a88b480bf163c2bb922901c25adc7518133026a03cc24f8015312247cc230805f262e25da070d22902f2038408f93f908ce16e40908b0f312215d496c86ed2bbd04868fa9229027607b418380a106e2182caee8120827748a436086c30c1657743d58121b0fa05ca08fc00f038e1f8450b89f906b503860e3830901c24fe40908a01023e101c17441218fc2232208fc4dd038e39945009589142e0f42070c1c70fc2285c4c88383133102c615282e1003a163c2bb9229042a01b407080b127f21184336813b2c0657b409089dd0c2e5774950813d023e3af40c3411fac061b0c266916702f20d7c3f0811e827b09f427c8501314a3c848ad90cb1e820bc4513413ba7f20c245df8b0f0aea177c09e88c912521f840d78a45151a1d7458540b185c20a9400e92290aee163c10a806d01c204ec05890772c064adcaf684cd13ba0614203845b0fc207c4b8b82ef05d107c68c1823a830b06148fa88d92fed02c69148309016204f449688a51f120e0a09ec4071f8e400c771813d05d102c618480e109f20614774961106ae47d4bfb80b123da5594865892d07062292070c00f06121bf407093f908ce11845df9275088a05d436440eb81d62752070c63d2f7207c407042159d4661320f8c1f1080e03ac6ac8fc681d703ac4f441f19fe214040d79262830b25dc1eb84f882f302a404e808324520a0c0f840e19fe227546688cd71992332c2e9891a803b007405380a9060e0084099801323fe008c109809d03860a94070413b813a029c0e180a9060e00840998013022203863f08824803b0a8c00e40cfa0d641c41c28eb880bf071c00786fd00be186c18484dd030a5adc8028fc90276419a02fc00f0dfa0c240bc403387260e1c76f401d81c20074986946508cd007601981c701c20074152846727f249d4230844502ea019200ec033038e038414d805f003a0a9423393f92c4a054c10a835108c211146a08133045e52cc69387e109ba0c24067422f8e7258a4326421588ce58949fc81c72ed604cc0ba87e1299a115a067c8c90a5500ce070829b05c2017c00e8033083a107c00280cf06665ebc152869908c24fe42bb86450cda5aa47a28da9045e3d045198a3b072a28e2067c2a508cd00ce02f80e105760a6c4bb98a51dd214040a983330146029406780db0aee085415293f9060e0c0c3268d2728f2177c18088d300663d046458361101228d208fc9851312261c4c789951fb62672070c29b054a038401c8073005e47fca3280a101b2035400a816f06dd0386152829b05c2017c00e82cd038e0a5c1fc80e1074a04cc3f0839f0d32) (ReplayFast.packedGroup 6 0x13346e9910c80df4f6c001c14d000614ec101806f00060534c1d94a300d2024629d85370b1a0034151829d2d62036c5a2978f2b8a4d3a037d4a3001a000ca51806f00d25ac406d80030c9a0534c1d853b05460a74048885281b7036c55040918242511c0fa406f89f2528c006806f00060534c1d858d2d764a0c29b84e726a60a8c14e82a92db2057c173867280df01bc0a6983b22ea4d4c91e82a305520244251406f80060534034853b30760a14b5d932b250609bca5193cd076607c4a958029089a4d9c0b796b1093e25dc25380db06a1000e00184f71fce45d4327400380d2546c27c829b030a000c037924b05de053425b94a3035e01a40279225026e090c08d8316826f013c45e8973125e0a844a7406f8006407498e864880d7252c899806b1979000e0a684f900de1b0c00182792dce06fc034951b030a12dc0cc94a303f207ec1549363026e00047b18fc302fa40d209bc0691c36546c44482c707d101be001827900d2546ca51814d035e026c0a286c50c9201bc8ba81f903f60a74154808d27ce04dc01492072a9a05cc1ed8afe826f350c1f68136828b000ca5180692a3613e40c281bf04f2066480e85df0136387c52c8b0511122e4450a91bf1ff608d40a280d5a7ca0ff2001c14d09f2407497f82792946070c053819b001a07e40fd829d05525bfc9a9864901aa1434aa6848b03ee0b4470f88c9000509e6151814c830b603413c414da94605320aec69b24ce0b320acc185161905361be942100562bfc006815d037e06bc034814d09f24de41ed815908020dba0acd39902b2432a0a6c15d037e5084034841f09ee0d2c8d9814d065b4d3c8e7832c829b01a420f802b2afa057427b837d28422bfc006838b029a0b64241830910a237fc701961f24ed0e2e015815d00d200341be95b707150f6e0ef8d8f19b2231c634438b883e003488d8309044e12ac1f4437d8056003411e436fad361384196c32d0a850d8628483531b3a380cb0f85cf0bd2536a1a9c6830d12380a1a8ca930842363a1a5d3e90e4e14442a142798536435212cc5e90d06173c12c949105ea327a0aed35302b907fe05480ab0c4505760ae864d09ee626c0e1819d03361b14094c41f00565084034957d03fe0b841fe812907e507fe01581ff051a0b420ffc92322350576a10800d01ab01a4862821f038501a6bf2850f00d2107ca8480d5035e07fc80793ff294a1934a3c8593110a177c0ae8351069e0d4c1a58fcb0e5614ec1ec83a90b7a546c97b802b15fe09e4b1f8361007a0a948ed8da5120e1bf488d403d807a5a4423b8f4107fe28021b0ca250d060dba1a8c0d500d2143c2a18203896e45aa0ffc0d500d2143c20f9509244d05461f7855112c903569ed806981aa07ec06a92f102a25294034850f27fe0df40158543008a080a0cfc38b087103560cf91d501aa4734280419f83fe164c2bb819f001a33d2140c5dd0fad067e0a894a503fe067c14084f8833f0d440ff8151294a01a428793ff06fa13dc0cf947912ee139c29d8da5054a4fe41ed435182a252940ff85010503501c2c980690a1e4ffc1be82810a7600ac10142818a1e150c1518b4483ff4e7c0cc940e82b75dcc4fa415182a2143c0ad41518332143c2e393d10c82513c9cf406980d2054497c983b0a01054614094a3085e01a428797e5234a2e14b498309033214ec2bb80eb1ca633d2034c0690a1e150c29f835126e60542034c50f0a860a34b6594e503fe3a7403443518a1e10bca51802b15fe14fc14083610a02056c0d784150c990ac617a867b02d20d4404d869130be3a543f282b1035e129c015877d0b1a547c9128b59086610dc2e88aae886f2de42f48b76886707e40fd85cf0bba06cc4d9808d2db22e24ad98b96885f5b1ca52417ba06a417c0bd8f6287ff2cf45e682f516a90fe6752973887172bfc56a8369154107760ee822b845656144b442918a2a0cda019cbe7006645241c58ee0837b407ca994087a41e0ea419983d908aa021c21882912729032e0de84f501960c6a00fc2f5003d0fce1fc83ff085e1434a10854322560fca217c3f9249a2bfc1ff800d054a6264b9194cd2c4a2b545508a8b0de6268411e83691caa37aa211cb6b1a6a27ac79a8cd888433364a808c68883310641b489eb0366336220cca03036633e220ac5df161a2a2cb098a7287ff49349f097ad0de63d821fcd24d055207e40fd8889058d0fce9fc8187001a3e5418f40f98d2e4f0c07c43eda22e11f21f3c2f50845086e28485e904350f8e17d950285cf11dcbbb421b8ba2086c14482e687ab2bfc49183d487af19f41b043d59a3a447a1e8c92320a90f3e27284dc878b0f3c00243c387ea1fe21dbc6bf264a1b021d8c68b05f6179ca81439fad1e133c26883e28733350c0154395a2f20b3a189c2ef0d861b0425385df09e20c4c31d4393a81207bc5cf43878a1e0ea4223865087071a8ca2b43718a760d5a1b0c68b06c10dbe4e88a252c26276a1b0c6831881036e2bb86750b1a036c5ac92c486b7243c1a1c3431b8903961ad80e486bf41c475c838920f10d6e1ad838b070e3ada1add06f07263ad21a8c1690f890cc601289f309150c8e9cf9331009607e42528f7c860f078cb974303822e3fcc80d873f094e1d6c92984fa86034754703807285e30a8c01542e985b60b32173c2ff0b610406af585910201))) (q (ReplayFast.packedGroup 6 0x25404f8129007a164c51685d7153d04a654c85db1459027e15186a10079025604a85770d3200f204aca7703de00f404a8aa3013e04a49268a4928ea19dca518a98825300f47f881b9152e000c54c922905262a6a04fca77007a027c0d9811ba7fa263204fc09503de2a7c53b8aa3145a027c0b685df0bc6179c3ac8a9d15361cc428a83372331025653b81ef001e28b406a8a9f0236410404f80950eb2177c398972f0432466208dca770366036e12e898c812b00f4129809481ab003ca51803c81930794082403d9542032454b800d154600f496087e501aa000c20b8a9881ab4b043f38a2d0cea3fc4c058a9e807b28b400680c9152e29dc55086751fe2000400388ad153200f48b18a9e819313a4550800d15462a5c53b81b9305a297a05ec001258102ee2c680f6816709f488440918d221f943f587310dae466480395ba80df0d3c6a08a1a803715dc027800102d22ab41918104802309d452b97f1013601bc2ed83dd03d602446d3801b06662ab48d3806b0fca00445704091afe201bc11b827514ae1a0434887e50e8e467c538406f84ea5fc4ba3800d161501ae1d4860e80d3167489d80be80bb09d4546403b9c860b0c0a040299fb23e040bf9082804b45041fc92de800700a42c9800d004a000c02e803b0052164c037803d00d256dc1f4403b80d201bc012803d0052164c2c68329000600ec426806b0176108a035c069004a00f401485930b1a2bfc426841907b500ee0348025007a00a42c9858d15fe0d4c01d836916da37fc2f4884d19f2280cc418c90807700f40148593161a01a401e80290b262c14014858d007a164c57f83530a1215dc2f485530f6e202c3da87bd004a00ec03780692afa352a01dc025088e00a42c6803d0b2619c400180b30cda1134220806f0076527c2a180450092067c0b884fa80770aa4014853b0ce2000c0128447016600f42c984fb0a0205c497c803b247900a6012806f012201ac05e80291f0d02f6012806b26d601bc048849d0252109406a84c106ee00f406480db017a5a3206dc6991541035694b8c00819301bc012806903cd01ae8dc806a817b481c7c3409188824f9a035c06f000601a4ada93e909f900f6012806f00d200f4458809a80bb12fc27d403d80d205a4b5890b700d201bc6dc8b510562017201dc07f1d0e247a018d6bf0a7d0096012800309f50096012859300620572012c00d00d201bc01d8031023600942c68234804b00c4b08806f07c2024c012800300d2192401e81a5043e508415182a90e3100f6b0887791fd100ee347800d00d201bc015803b02d200c400183e10c9e1de4bca81a5054605ea01dc03100d2163411c83e1007a00ec326403d80de01a43478239006258440159297012100ee10f8404806304a4037806900d618fc0a6811b00d618fc89f80310a860ccc034802500de528c015957d098e04dc196811b00d600ec31f84250c8a024c264910d080e386c14b82a501924f9413082672b42084c113803d13ea056c72c87c2806301bc03483b5004a04dc015832d023601ac01d863f084a191404984c908d2000c3368535129200c406482c52e6900c676d8b45225e44d484c80bd006100ee31f842500de024c00197671376473411d8979029e00ec0bb871880d7109403780252946131c0348137098a129c0a285110a260de46f6806b0c925a7406a929726de151206ac51101aa14e415181fb2d1a0e5404d8aa081ab00acabe815880d70514a5184c700d2009409b85131bda08ac264910d084a097c06d931d00d60a9406a4145884a0094a5184c7099244340348137098a14fc29e81dd239e051432480db263a3ef4151806a828b14fc134969d234a0a8c04d83d4826f553428694210b1a01bc09b93e52dc6011a09bc04b0a1a0d649f395a12d220cc2012c06900de0ed40af94a3098e45d401281ff0c9219340a28888804b01fc01280130b1a553409b8359177a026a0afc0ab014e139c090d4a30019046ea51811b0156029c090811b0152008c2ef80692946131c8ba86490b1a08440af802b053a0a8cbf682cf0199057e4b589830bd225ca08dc11b0253000c280411b8bbe046c06d94a30c8a404c941841d084a45a496e812900d6131c03482a3054a508406a406b80de131c03483b52f0e01ac1b2847b129214fc14e867280d715cc57f8ea500d504a620e8121801a139a06dc02b00d21a3cb5d809b2506036c29b800d234a139a06dc06901360484941802b0c8e036c3bc82771ad104862c6850d159e591208dc5df0c9a19242c68593313601bc03484a700060034bc38093024206ac0d484c92f1e051457f81df02360da40a6812919b60a9421c4145829a00aa090c5df0c9a19242c9800d083a01a427381210056026c29b91a48243177c326910d0c92164c006841d09ce626c037858d00d2000c57f81df028a0484133814d02be4754180822282bf164c0068e1b0b1a057c15293e51d3a34b410986791c0a0b143f089f5144a288412c89da82bf00345a2911b0a6a248c14681da829b164c1178090828b16342c989bb01220cb2090c06f0bbe19242c9858d31362bfc09080c98c92164c326910d001a1074273858d00d203240a282c32a220ff20a2c26d1e7a11dc17640c98c9201bc2c9800d00d20c24170826d2cfe0a8c0644121812642e42a886f31eb9046e1b08dfe81b7) (q (ReplayFast.packedGroup 6 0x27e008801b1332027c062c5870079027e008806f003626642e98991007a006c4cc867720ee265435387f70f060cf47bf8b471dce264c4ce828f1335021e00d89990ba61a3c2c2800d01f501be00d89990cee00f4037868f0b1200344d186a325821f9c04380110ba61f5a043c01b133200f403785890d1e00344d192c10fde1d843f191ab0fca1a8c4c58007103e206c312898907ce205cc2f92cf07e206c40db824b2a861cd2037c9a100d31a7402882e8803701a44d0806f0006004401e858b0036264c33f802b001a07bc4c284031346262c0488143133901a600d804785d21a7200dc06f00060044410801b21c637bc01e898f134610342ea804713421a642bb858f13361f244c482ff03d2261a023d34d069a4f94410802b0a72011a00dc99100d2263c03780030022021c4d08679001a100c4d1803d00361a8cb19406980d2021c4d0816900de027c06280fb9d5a268a062c82119a501a60378991010e027c00189a10cf2143c9fb89950d4e1dcc3fb87e50f064f0c4d1828f00d1027e0378003013e0042043c9910cf201bc0018011013e01bc34c858f1336000c0088821010e101c66984f91346129c341830e810f01bc34c858f133615dc0018011060a268c83b8805132a177c353949c80df01bc078806f010e1da431289970dde03ec4c9899b077a268c5d6803d084e0da48be408781f6264c0378101133600f40438991132e09cc062899c82030ba434f40c5882653d406284a70952268c36190a7132903ee043806f01f6268c34c858f013e1a644cb803d08262644312867902020e7c4ca86a71d5e262a080c577132e00f420989910c4a19e42138e85304d03ee4cb806f0ed200f4209899b075a129c2568995088e11f4a06849c81e3528c00840c588260ef204fc5d71309021e037869d05d201bc01e89970d32164c008841321c6263c21385d51d0a3a0cc2d898a80df027c4d093c30fca1a8c04389a10cea00ac0fc81fb130a2084bbd916f131e2674614806e810f021c04f898f130a26842ee9746810f268400689a327861fb43d287e50efa1c3c4c889970cea26144c588c51de245bc9fd8407133a021c4ca409f801a268a046c3690079019e2ed8984803f04e40e3983d00a20ba400f80671d3604cc078836280cf04e40e397572395014647b869c803f0b7408082db049900460088aeb151206e400f899f038e019c02893e52e0e2b0a028ca8900a2295c00f899f013e2c2c00881c715d606e4569801d173257ea033c0fb1512014452b801f133e027c585801115d629c492093a315a637ec570401f803e0312028c01f249a2c2200fc01115d61a3c0068b0b003e2b4c2588051017a1f8c8d58a89102e29c2028c68f001a2c2c00f8ad314ae004457586b91511007e544801f14ae0004347800d1616004457580510372267cba692c8803f1a3c0068b0b00224a4457540119102007c5448a57029a0144584899f0d02001c0338af515c200340158b0b03f207ec51f82fb011a2b0c00883152a0a1d6c25a87e715a6006c348414d829a2c2c12e801f1102334c10a414d803e295c544809f27fa267a0a2d6291c3d050e2d08282828314644014137affa1b9a094c60d1e9104263388108823b0204477411b8d0e2dd206dc5dd079503562eb824080cf21345618a7100ce03169fe8b0880cf19e4544907716161a8c00f8a570d1e001c04d8af50a1e0b940158ab103de28fc0088244803f031483b8b0b01aa267c16e8b09017a1fbc3b087e323561f9c000867500ce2b4c54486a310fe21f4538969507ce205c96781b1036e12e4125873505022ac400f841081ab493402840c5818a2c2c926800c818b2b845448a7102ce0bd43c88ad301aa492407d80db0189035654481b301a9036e07f80d5844e267a062d3e515850146584800d161603140288ac2818b00345858b09018a2c240068b0b01aa46a4960801b15a5035651f802b03f207ec58586a30cea22043f3828115620d3c1548462818b2bd40038001151206ccc2f8a7080a319ec35180ff0d2a4f0c57087e50fda1fbc3be870b0ec25d3c19980c515ea001c19e9543068a000454481b315920c6c0288142818b369c24683a320520f7204fc1b3018a2bac04f8ac314e25e2c3c784ad15c1031625780c515c2035456994cf0eb21df406d89211585036e156811c818b031456980d585f6533c3ad873f302e29c2062d32902ca1d14538409f85f61a1c57581bb1f46506c56984ad15c2111c07f94cf0eb21d7c38787a5030100f601e80d5149100f653b803d152e06e404a8aa31fe21a1c17d80c51522036c549843f013e0aeca67948d094e1d6c32b81d681b700f454b8095154629dc654981e813f00f454b80951546027c15d40c594ee00f454b81b9012a2a8c33c8ef715260aeca3a809f895a027c54a403d807a046c04a8aa314ee031454980d5149222b4181828914bd03160628a91007a04e453b81b3012a2a8c6a99849094e5e2c9268a48818b29dc07f80c515264dcc54a80d514924e8c52f40d5a49a00f2062ca770366025455194c1018a1e1204fca2d0ba217742ed8a9d151e0e1c54c4095813e29dc09480db0272071c06a8137152e06e400780950f522a4407f8b36826f2a7c54b81b91fe22a3c213840f0baa399ca4687730f960c4a094c69d0079027e01e869d10b6334c174803c812b) (ReplayFast.packedGroup 6 0x34bf6807700820b648cd934f01b2471c16d828d02160b24adf801b05de48547a08149000229020a4cf4114822b245154143951642fc586410b85860b6406a408f9e822442020c041034616a2021c48b0a1a07f2020d26d05b20b6c06c800d269e471c16180411d325fb415c802d008600141e2937d25e6023c3248545020a037e8cd801e811f2534799917101a9010600697ed2496023c02080d58fc2006a026d1c7051a003406a804d025659cc16b404d813a4d3c8e3828d001a013401686cd08f259cc0cb404d80ee0a8c02640d3800208f2026c0d301b2013403b40d581a6027406c934f238e01dc146820b0ad2122c151804d854a013203bc00d01aa471c9a780772ce600349a791c700ee5fb406f828d02860b4c085847923f2010c02093e082874d3c8e380d900ee0034bf683f5051a083470983110852336c8e5801a82174d3c8e38077001a5fb414682d307d6496495781a708f24b441e18649038613ec1a440d981b2019a06ac00d01aa019c052837906ee59cc03bc28d05a201dc16740d5851a003449580d5021647cc2ad85632c9e1bec0d3847903da0c32085c1f501d303a41bc40d5a49a24ac146800d0b3a167c28695990ac653fcb27827d2fda43e41cc97f081835f2457f40bd8d46239a04cc00d0611025ec1d9332810b15f456e407dab9228d203dd40d27a101e606e930a80ef11e470940758cf21aba033d297060100260a780750fca002405e81588013056403a87e5029e213c9608577001201e403d8855029e19ec4a185df00ea1d64967826f0c561924465400980f201ec42a814f0cf6250c03a87e50e7a019c2d080090132025cb9292bf02864b0203ac00d109e1d1c42a807900f64fc4446406780ce053c0b4807700ea4e6a03bc07900f600344ba8855029e01dc04d4067829e215404d806700f201ec006897500ef02f43f287470291019e0a7816900ce01d624887be80cf00340a78855013601f403b807b00ea056c2e585b50cb6019c3f2873101aa22fa03ac14f10aa026c006816d10ee01e403d8075018202144b080bd0fca1d1c9f888dc810b053c04d850d28421634567814f02d201f403d823121d6313c92f80848183053c04d800d018101d60a7809b001a01d4060c97f017a1f943a3814c80eb053c04d800d02da21dc03a807900fa01ec0ae85030cb6199433380670fca1d1c3ab81732842163406080310216177c24991ef0b66174491e88a082e7215403d8961140e23720aec00d02da21dc03e807b0b6a16dc2e885df114e03060a7809b00ea1434a10858d2a9a2b3c018856f1f7e11b41d080c103ee4a340ae95ab0c9505b603e807b0a123f542da85d1117d057e2e595ae82bb053c0b4807d00f647f461c90ea82b7053c03e807b12fa02f20a7c855029e06cc40f93fd110d053e03c807703061c4c3af814f1096533c0acc00d1119053e9268886829b01e403d88e927e224020a4d3f111c5050e989854b040904d68cf87d12e4904be00385db000200340c84121801a2bba08fc30907a10096056802482332a2c0dc8aec82032a2c586906915d903860da90e481bf112c14a8e13065d03061d08539250d021e02780868103013c03f80830102252ca628894812b58541328e02807314eca22400f83821692006c039001a04d416d9483001d00e609a82e90019003e00693fd001d007e721801a801f003434e81c7249a006c4628095001e007c1528038803f003434c858f249a1a7400e82a705324ac43f089c108961c6c8f980ce801f006c006869d038e493400e8699001e166400f82a705324ac429b87e11a7a00844e0401f801a071c0078011118a025400f86990b321484926844f0182109c9af9767065a41148239051019e073c08c83d31e750306006869d038e003c008801b118a025434c8599249a007406090e320f2104c55d80ff1f5a04bc06f811e81833c5c83c401f801e0eec206842720f1003e0068625026a0b7c16d81010242083c2c8801d001e113cbe88149038e23140a1801f20f2411482890470492038436894651e7641ac1e080c081c30d7c270838e803f003409a82df041e0b6c00e8149038e23140a1801b0242003c2bb81010c4a5d9c31f86c12fc20edc22c8263003e3ae4822905101c241340318737046624220a4c4c7100a18fc27c4143801a083c09a82db085504ce09989a5037226ba099c1b3251d0406151813481f723146db409f853e55fa043c08100fe410c7c0808702fa3f62043d13d08d2021c808808321de0b141618dc90102596c03f8f81055a0a9c86790a90e420742043c07f1f02020c8778081208644f41568bdf0dfe1c740438fd9013e0b048ae965b049e074415390a8813f02048218bdf0e0a49e404190ef24e2433a043c081208601fc0be8f8080df0e5c25a934680cf0004348401b810e01bc914801b133226840068007134600040338eac80df266c01e898b010e01bc4c8801b1332208404f89a301f6265c66982cb132503ee00d89990afa0cf4bcd82cb133a264cbcf85fb132a1afc21a84a70379027e00d89990afa01bc4c8833d0d46019c7734087803626640088087118a071c4c585d30cee100c13e8e60810f006c4cc80110ba601bc4c880871342027c4d186a301f600f419e869d249a031433b87f70f0614cc12b81ef0cca52ac0a440fb8022021c4d0801b29c5)))) (q (q (ReplayFast.packedGroup 6 0x860108031a49a166a010c01f051a003429d802b0b26000c155986301c20b0c11e9064803f0084a32803105b6007c020859b0b3a000c00d81c71af501de8fa8076810714641938077923a55fa020c031054a007c01882db00425194009828d001a01049a996bd2d7645d4941827d05ae3ef42c6835f0a02013604180e080830104043801f00620b6c01094650026003403b96732336029400d89ef2fe23bbc0ea804c814b0034b39919b2fda00ac00c859f014a547c86392bc810704cc0978a0c80ef0104043828d003e00c416d802128ca0b5c40c85610106193403b8019083e02960e380d48107021c146801f0aba19cc218800d074e5ac440c820b008200c416d802128ca167c015801b111255a41ad80e31f3a2e32020c087051a007c01882db00425194009800d00fe0114395805b24ea0284052967301a20b5c10585610aba1934943928d0b3e433401580e106bd007e043803105b60084a328013051a00340208141018647d404180b105ae206406b80d30e56007a06bc02128ca021c061828d0082004c0a091f50106003405882d7041a53ac0a940d3801a3d0c00d8a4114564b945644083a8ca0124123891d010601fc04e80a722ea070c7a18cbb1045030e0278041010e00c416d80c301a63a2408240d3809201040438021051a5084629810708ba1b32061c03105b60084000801b002601040a0808728ca3a2408288db045602dc0a9927529d6013205bc20d0c0902c6b3980de8083021c01882db00425194009828d016202dc061802b00362bfc152800d1f0a1f840209170818751943b6801b2afe3e1205bc0892a2202da044c66d011102de0069465179e19cc192853f2ce61db406f40b180620a940109465010e02c4146853f0036144c3f082d726ae0842058c02128ca00c416d876d016102be057821081633e1400d4087854600c2016d1f50556012448e846b005a14341d24031851a00c416840598eda44f2018c02128ca0034b39801b2336472a017c2d9001a166c2ce8f7b0056000c84b839c804f00040208afe80431b9416c828d05a6099c00696732c7e019c0b04013851a0034017832100b2009c009802105b21b9416997ed04ce18d4b6d40218026009c017805906420a34006802100620bbcbf69673044200b40228049030e466c90a96bd010e15dc0a4801a810f007c0008077803601361ad8a40806300bc190800d051a009c009804d00ee0de401082d705a2021c2b49623041a384c16d96cb29ca16fc0188f2d01060472018c32106f20034123804502ea00c411483570b8650d447a94eb0c9204140a6404d80420c84146800d270a47b4abc930f238e1e2c05b80b503e6012c022804905ae061c9768c390c8e13f48d983d900320c7a010c32106660a340068021002a01349c2962523da55e498791c7016e029405a81f305ae0b442b48c391d92384c16d928d139610c4650835d06b2091c13d96b904b605346d68347000255a4a3d8de2809b0a34006804d00ef02dc0f9837511810136190965100420a341bc850d1bba0e92009c027005e0a34009804d2cea02c423c9690809b0a340264013804e00bc1468013009b049c091878b0096381a009c02f0642004c9c2962523da471c05880a50a1a61f4bb54013805e009c095812d009a611c933832106f21454286828d0cda4d94061835d288a0d5c03b8013008a028c24b97851d1e0f6448587e9020a023a061c50d0cda57e405cc1570b7101de1ae8917008a125c0b5404d8cda0c84146800d015602941fd83f506ea47c4110924d1a3261f462c801907f9009e0178321002e008c013804d0a32479ca068379269e5ebc052987c809b009c02c828d009a01dc05884790ce502c69c280b5026101de146800d05b2049c9c2962503e61c8a02cc28d001a519403380592ce62552026c04d0272008c190828d00ee02c497683791bba0dda058c3212b420a34006872b0ce64d5cbf4963f032d01de6bf804d809a00340f986e500350136190837906ee082c5d1801a805f00bc1469116808316043b68003002100be03b8041009a07d401782c305820ab405880a1016a06740338377018611a4152800d01a65af41b540b180ee0104026802f05860a3405880b928d211fa05cc0b100ee0104026800d005e5fb416d844b0172167c6a192848173010405c802e81a700241248ea7071e1f84bce87db1df23bec1f28f02817300349bc40b1805e0034b4b8376805f01dc16c828d01720ddc1bd802f016a02c42b1855b032902e6020807705b60b6402680b9010e02ac1ba859b0b3a09dc00192ed071e350c01580e08173019c0528087810e0de2026c2db05b20e3495881cd00ce035c9868d7908ce193cc1e850100320bf2020c28d238e4d3c020810b010e013410682d708f25a442b2851505da09b2043c28d23e6158c23c82d6809b042c020804d269e471c1fa828d01a610b404380b90c9204b42b582d681a701dc8e3934f009a00341fa80d900820b6c146808726e602e407a812d09920b5c8f0856b103250d42e180d28217010403b83f5269e471c026828d29d609f478f928326ba083432288db05ae11ec24b984d28ba042a069d0e901a60532085c0d905b60b6400681cb0216053660396652cb632fa085c00101c241ac1c88eb880830034b5e8077009a0b6406c919b00820a9c0854041809a) (q (ReplayFast.packedGroup 6 0x7e2ab85550d66606200cc2ad000e2a0c15680070032003457c4019855a026c00c85770d1e2cac3b682ad01ed006602682fb055a001c04d86810cea1a443e28e950fca1f8c3f787e70e761d8418a824b094e0fc42ef82fb0d461684a67818d018e00642f9862717ae00d455588eb15b500663aa879b0032007c02a82b2809b0bec3478547009e09bc02c804d0f8a177c36f4059809e0ab400381ea809f0bec34086d5009b151c10e404b818e0634009404983c65f22022c2f524c5010688a803d06e2444c1c0838522324be4767403b8002026a016c00101ee00b201cc5df257900de53d8b4108a900d635387728063000c57f800d161a296417d8119148200c4571830914e6086c582850f05ca5a1c37990f11ed237a4798403182320034586874915d900b60068035151a00d4018802d0a1e21ec0aa85df0002003401e8037150900d6018802d0a1e21ec0aa85df000200d4006803d235a294c01bc58301d61f1201ac001001a00c40018aef14b606e40758f18806300b4287887b02aa177ca51800d00622c34a51800300022964576811905f6484c407880d0ec21e9418c826f073500c6a518a8a805b00b422994a30002003404d83fc805b000404d97c72946000c0188ac529460004006809b15fe0f5cb71813702f255f41848923005a00d43d983c6806b39fc736854d1cf500c6000800d038e0b840184033801a03aa018c0e1023d00be0008838805b152417940298a1a0c1c2b740278002001a012c1ad0bba175c6de400980120542011c0090de100860048270803f002437b401980121be2009c0090e69002e585805d1485000601e801f00160b64036800b054a008c00080132d1a007c00582db05b200342338025129a0064001801b30f6451c01040258546002a011c00100265a344bb801f00160b6c1518fd6803f002c151800b05b60b640e3801f0002004c067906b20e203641c09078803f0384015804c801700040098b45001a019c0058035051a025c368967300520b52005c28d001a4f840058067261a051cb3982d0801700040098b4480030a34000800b006e002c000828d0096007c0869316803f000400f800b005a012c0fe8c132bfa09fc0f0800105ba008c16c801f001600c40928127002600340b18da508c21cac06e83cd2c9e4abc0e485c725a2326c013841f005e0092016c12505b200340338147006a028c1868c132c9e1182005c01f00020b6400586d1029600a624b80ee8017590400f800105b200a409181270026002c39984ab00565c349268da5057e49d46ae9715005d00a616c8123051a0034286959923ea1a7c00587330056042415f86348017003429d80291a85000600580010026007ca32802d058a53ec29d802b0a1a0a34acc858d05b609f4bf8803303526134c488ed4806700cc5f78477309203848284033b0c6066c5f78477309900b6286828d2b3247d4079802d055614ec6a1849700fe0274053804f038605ea016c45d194900a6bf691750101002e000801f00260a34006800b005200b49f0804901ce55fc22e8673045a1b32016c01f0002002c14682db0b3e00b42ac8033015602d404196bb0c9a106cbb5835727ca04c2019c0130002002c16d859f051a47d401685590a2a519401983b30e4e19349a993db009a0d7a019c0130002002c01482db0b3e0a348fa802d0a2a19b42bb803306ba5fdc022864505da023a019c089005b0a340008013003e0b148fa800b05b6167ca328c930aea18fc01697f729ca04c454084f9033623141af402d80160b6c2cf8013003e0b1400085750c8217e4301828d0ce647d4014857730660ee422086f5011d00a6151804b051a00e49918c9b03f9002e0008013051a0504005913d009e00b403b8dca804308f40a1400b8002004c00f82c50ae6177c2b8800b016e499ca32800d02a6190c1518157103a49d405c8357083e242c7a0812d0e01002e000926700260504a32801f051a0034082913d058a15c42b985152df6054c30f80a900ee19b4006827d2bf2207400d803300b63d0c9724001800200842cc9267000200842cc832b28ca007c1998013001a00a4020801b0022002c019c2c3006601e401d400b89864b9411e80f90fde1d8402c800b0a9e2a1202cc1eb15f22a0c9678a6a80830004010988a80630a3416287cd055500a60008021054a622a010c00128ca008400f926700520b0c0098031001a14e4287802b015a5fbc11e8d9080630004010940100530a3401482ab03f214e4025800128ca004c0108925003e499c00691f50ce603cc316836d015e009c7ab802480530004a3280130042249400f926701ce18b4013913c804349342ce400180020084018853b0b26000c01581c701c20a9482e40218002519400f8013001a499c010876d28ca0034009801f00420a340a98029083e5e04bd780768053071c3a5402181ce0124001811102a611741a795d1026211f41fb965f09c6027410b4001a8ca007c009802124ce0104001805903f214e49338003038e0a3403280e10002324c110807f005101960fc85390096000c0e3828d192607148414059838e0a3400682ab00560b0c24b80e101ca49d411e8f22808300849339465003e004c3b6804100b20d5c032841f02a50196c31804d2105016600f80410042004c9f281a128ca054c03c927500c90106010926700b1) (ReplayFast.packedGroup 6 0x1e6400080d3006e11a4b5182550975016e14480bd2d8609540b280f9005d00c601880070bb60102018c05b000200c401785d10081016e02d8010806302ec018400b894e12b4005405b8c4a003408380c90bae026c2e5802f000201e4abb805b04324afc0404005800a39ca087c6a51ca243c4017410b81e655d2028c00d00a2000406183092cfe5b02081c1bb0089023e0479163012102de08180b68213179c06d408380f2022c05640818106175c0404107812e175c0474103810e555453e41018112022c04b40fd805e173407dc0d901bd02fe0118460810b02fc04284a9010d00c6a5180308013008c00440f981e6009a01ec385007903de1c4803c80c7018c01e40f5890e139a013c4a1004d03ce1d4802681df111c01340ed8bc64dfa073c2df003500c6018803a81cb0034042948d0121038e18490f2800f001c57b405b800e016a01fc007007d00c60038030812b001c04a40e1800e046206fc00702010376003825081b7001c57f40d9800e08f206bc00705d5035600386f281a7001c1f440d1800e329a067c0071c41033600395f68197001cc4c40c9800e5fc2063c00730f5030e00389228183001cadb40bf800e556205cc0071c0102de0038c1e816b001c62a40b1800e342a057c0071a4502b60038c0a8157001c67040a9800e2fc2053c007161902960038882813b001c5d8409b800e2d5204bc007179902460038d24811f001c7234089800e36fa043c0071c0502160038e2c8107001c59e4081800e330203ec00717c101e60038b2480df001c61e406b800e29ca02fc007156501260038b9a8087001c56a4041800e290201dc007151500de0038a58806b001c562402f800e2c12016c57d007900ae0038bc9178a178c5e64025879a4fba011c441004d0066076802680175a0c0134009893a009a003c0010016001c01581f903f600ec066868f007a002400c853b004602ec0018b85004a18fc8e6972f005a0b840e380fa805b11cc22c8228804b07ec0fc8463007a0a9c086930d10a5008e003800b0012006401d868f0b3a00440118025162200345ab82e31651009600680790d221f943f3850f0cea175c54686a317ae00d453c818f004d008e003803b0016002400c8011001a00ac29d81ef004602449a68c20804700ec00580190d1e16740068a2714860b8c514401980160024003803b0a1e0334998802d1afa2f94006802b019a07ec0fc80250d221f9c0f78675002200640118a8d145629e435182808047004401286910fc61cec8d587e50e8e07bc2d0808101223aa409a8a288033291c0488a26801700ec003803d0aee162c01680108013002c0048007005600ec347802300321672011c50f001a501409e4019800e00ec0248083005607e40fd80cd007a14ec00c8023239a2d12011c0070076033401581fb03f2012400c853b0012002c13e80370106003401e8853307647549358a0b008100666c4855f1d61002e00480370076001c00680bb005e1fbc3b08085006e001c01d80bb0006002401581fb0a1e033400c8671231e1d941d78023004d00260418087001a001c01580cd007607ec0fc9073004a1a443f287570efa020c13e805f0012081c87e40098d1e001c01d80cd010600ac0fd9073006e00340fc80250d221f943be875700be1684768859d2172010c6c480550d221fbc3b08309114a44549da8315018e002c71882492ba6062c004405f8d1e00ec01581fb20e609f40fc850f001a00f4044804300d6009c02f80be806f020c003802b019a00ec006868f00f21a443f2877d0eae01f4043827d03f641cc53d81f90a1e003401e8089008601ac01b802700bf0ccc29e8d8904d63074a07800b00de017a044c50f021e16741d58026810f001c01d802b007a1a3c05d802d1ef62e141358b4480fb003403c803d000e29ec34887e50ec60224001807d010e29e2044c03d0412040c53c4087a5821f9c3518675050228aa042c00700065d1c04285dd144e610c51b40859496610c554408385e2001a040c0110122290a012d59100863082011c03d001a001c35390b72b221a443f787610fda1e943f2877d005607bc03f80bf202a0cfc19a8a4302422c044458a5b01fa3cac1b980cb03720bdc17c8409245e008c11b828b0a1608040ec4019800e003401e8019010200942c68003005e1f943f687630f4a01f455a85dd057a2eca040c00d007a01fc0818ab480ff0034563407d99c629ec5ab8d0d0672102c06d4019800e00ac0fd803b26a24cc2003c007003101e633d868117e5006600c8a5080ef031c009406d8aee0322024c1450091019e33b85db0fa9019602b855480bb0cec01e401d8002007202dc5df0bce030202cc40d007900a619e803c804f009c57180691572016416f803d001a2b94351802906160044a8e80850a5a176c51a402980522b6a02cc069000200f4014800d15ca2b6c53f8ab9149e006c0d9833d01fe0efca67404f8002003418480eb223501361848e70805301340138001001a2b945718011149e29fc03e83b10d0e0f8ca918add0bbe2b7c2c78028809b009ca518ae2804f000400380270032308a013c0270c4a0132013c027007600440068ae50cf600f4000858b009e308c5f5802b03de024458d404f807a162c0068ae50cf6006401581ef14fe024451a404d800200345728011000629fc56c9291149d))) (q (ReplayFast.packedGroup 6 0x21bc1448039056a3b8c15b8063022a04fc0e980130db900662bb82fb0bde179c2f886830d4619dc2828019007e014c089803d007200ec02084a70eb21c94157801f0042089400e403f8a0a15dc17d8683007e00e415b82891451010617d87b90f6e1d844058315062e012c41b403f80aa015cbee40198a0a17bc2f385f10cd215dc17d868300320adc3a080390f6e015403240198862014c089803d094e11fc00c403b862e00ec18a403daf16541401dc18900ed00e636d873f101e1d6c91c831700960c5201bd1551dc603dc8a54003a946000a01ad229000500ce2c78002803b0074027402f861200ba018c09906ae00be0759144804f00ac563800101d6013c04c82a5004d00ae0348002804f008400d802381fe3f1a010d3fd0005002e005800308d2011a00cc0470005002e005801780022932005c00b002b000c073869c8017002c55e800b002a000c53d81b300fe0bec9228769157d005600180f11579002e0018a7b0cee002c55d800d009e0b6c16f801b158e29340d986a305f61a64a3a80670aee174c008801500060044552922900322afa00aca7b27b6546c0d784a72f162c5a005c07f156e00043518a7b037219dc0059475008a2f4a005c52114f6176c2248865162e002cbc5400fa28a452c01e8ee2801300040194007809e000c16f91ff002a01cc050816f0146005c00e805126c2073403892b10da20004006830904523c8c46488a5125203fc1a140058d32000e00680a7004200240868007000a000c0068051001e021405f400f801a036400380050006003401080510002025491c880f101a1d843d280e1000e0014001831709de02c2004c007000a000c0008830800b003401080070002032413e800508e60b8406c80e2800b010402f80d5000a00fc068827d0192003400080af00de0bec1c18e711c9e49ac0494005801e0344004827d0192001c02c800507260912002c0051c9d003e13e80c9001a003c003400984fa0324006800700420d3c004800f8d4604040874009801e001c010834f01a20ccc06480090021003e13e80c9001a000406c804c801300340008009015602241c180ac8013016406a87c2800f0024007800d01960364011800f001a001c33b80e50bb2022200cc5d9006100260108019001a014400080d90612009c015801d222a47b4004806b00fa029a015c027001a003c01080010612031c028809501b200ec0038677246e23540c984f90ce24c6c0438b0f10a1009e006800f00420004184805101b20064013844302e24c3c81b9115003a04343b38fc502fa3d9a013c0010042014487d9237003600747518f5b1ff2009c06e400f801a00840288001001e00ac0428007006a176c0174035812e026c04e981f00f100be006802100a20254007802b010a1a9c00c80070cee1dcc05b878908dd00ae0038677001a003c07e800d00420364007801900a200d401b923b0eda04ec2cd914e801f008400680070cee0144007801d0056029c020803b0bb6016a015c0c9020a167cbd5400f8042001c086923708ce0ccc015802f001e01d2015c021021a44dc000800d00a20c740368377005602442cd8c0480570064064859f0165003e20f951b001e274cc3e4019810200fc00c802380561a8c06380070cee008402887dd0eea008c53e80ab0d0a4da404587fb094e017400483970791008e063800700ce008402881b30036010c003867700424da4011923680571a8c06380070cee0084028809b0092498c342948d035e1fecb6f809c803300340038081007200ac00c802f0182020c00880c501d9020e00680070cee023a00cc02b019e001c33b803f00420144351801914fa458c05c40198d0a4da400c87fa8057033c00680070cee00840288049012e1a149b487fb0f66129c01a802a8073020400680070cee00840288083011a0334052809b0092025c8e28685291a09bc3d9803901390296040808d019a001c006867701be029c02d803a811b0034041802100a2029405480db011a010a054c0070bb6003433b802100a255d4048839701e60214aa18fcd100e197421d9239010d029601080510092025c052808d0d0a1e7c06d91ab2aea024491c808501e5029601080510136012404b808d1ac2036c04e8091883e008402885f92aea14540949509257a03cc941922701ea13f2041c02100a21a8c35380c10216035a040c00d01b101f60108051316e010a03ac1052f3500de0948051004603cc1e7803581e60022018c05d1dcd009e08b80828043008400880350062009c33c800d012202d400080c3010202a2013c00d0cf2009c2d0803101963e64357873d100e1d3c00080cb0186458c053806b006e3bfc3438134804f00340178027012200d433c80310bc602d4be58074804f00d40178679004e178c0534027814e057c4039213004e000403e402780621a94357874f02be201c17a85af0f661aec1cb865f094e5b4c0b28167004d0206343808102121eca040c6870d521f7c3d992ad0bbe178c8568291005d008600680a7008202040019147004200ec018805b801a032c00180072a861f7c40392ad0002030c03580372c3a016a040c035001a00c433c80fa80eb00040544021801a029c35180350cf200c401d804100be1dcc40380750ec2029406a806b01b20114bde8fe501be06c40018007068208fc86b83df0042) (q (ReplayFast.packedGroup 4 0x1b6c2538a7d056e03bc089847e802f175c5154013801a00ac00b8027002219e43518001148e289c5229162801f00d4010800f000e1ac45788013003a01440058029150a0a1c0184013800e00d457880210cee1a8c00d8a6d150a28ec57485db0205003e0078007006a294a007c01104fa1ac41848a4701d6289c13a9100800f179c00c85e90026000452a800500260004003801f0042151c2cc80610d6200740288099149a29440758029006e003c0188025074a19b4b13401f8a8e00142ef85e70bd2004c000802314aa1664a0685c10cde007a011c00300f630ea003c0010d62001c04c80eb1dc5007e789911701d1004e2f380130022000c010801d00a229ec15680990d62006c522837f005e027c0114013804217a400986a3003a014401d802d0bb600f400f803914c500f60168021003a0144560803980523b9a00fc2890076141400f80030bbe008400e805106aa0bec00382ad0132006c3418547170a00e408982b720361cf4253848901de11f201dc2fb000e0ab404c8021003a177c2f4801f0036000c2a38a6b15e62e1401c97630be900e617d803904de193424191670d1900e6a8292bf094e086493d8484803f179c00840138026001200cc0030021004e2f485ef0bce17c4341801905f60ab4010801100360264003800314d6) (ReplayFast.packedGroup 3 0x20014010801b001600d40048003001a2a1400980272e9e1a0c00395c68003000401a8004800300340008011002e00140018015004e294c536800f0d0e620a00bc005001a0084000802701d61a0c00389c3101e1d8418b81af27b62312008c005000600340008011005600c2009c02b06fd00460158366801700ac53d4005805600340098027002e0bec3518011000a008400d800b036619e492292630b9600640198a6d02362bea00cc4c30021005e0068013002200ac53d8021003619e401386870d46216452e8289002e1abc3fd82551236)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39306 : (runProg 6 (evenMask 217) (s39306,get4 s39306 0) p39306).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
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
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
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
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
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
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 30] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6573 := (m.poolC false [30, 34] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h20 h28 h44 h46 h64 h84 h90 h94 h100 h108 h123
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1539 90) 94) 126)
  have u86 := (R u126 (R u94 (R u90 Z1544 90) 94) 126)
  have good : Claims4 f s39306 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3879,(R Z7255 u28 28),(R u1 Z5 1)⟩,⟨Z932,Z4869,Z932,Z932⟩,⟨(R u71 Z2021 71),(R Z5450 u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2856,Z5814,Z2856,Z2856⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4180 u20 20) u84 84),(R (R Z7483 u44 44) u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1232 u86 86) u96 96),(R (R (R Z5120 u20 20) u84 84) u96 96),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨(R (R Z2239 u108 108) u123 123),(R Z5546 u93 93),(R (R Z2239 u108 108) u123 123),(R (R Z2239 u108 108) u123 123)⟩,⟨(R u57 Z3022 57),(R (R Z6639 u44 44) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z464 u26 26),(R Z4459 u96 96),(R (R Z7701 u44 44) u108 108),(R Z464 u26 26)⟩,⟨Z1579,(R (R Z5186 u20 20) u84 84),Z1579,Z1579⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),(R Z5630 u96 96),(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩,⟨Z3425,(R (R Z6879 u44 44) u108 108),Z3425,Z3425⟩⟩,⟨⟨(R (R (R u14 Z675 14) u30 30) u46 46),Z4728,(R (R Z7827 u44 44) u108 108),(R (R (R u14 Z675 14) u30 30) u46 46)⟩,⟨Z1819,(R Z5268 u86 86),Z1819,Z1819⟩,⟨Z2672,(R Z5700 u100 100),Z2672,Z2672⟩,⟨Z3712,(R (R Z7032 u44 44) u108 108),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3980 u20 20) u84 84),Z7301,(R u65 Z28 65)⟩,⟨Z1044,Z4899,Z1044,Z1044⟩,⟨Z2071,Z5480,Z2071,Z2071⟩,⟨Z2876,Z5837,Z2876,Z2876⟩⟩,⟨⟨(R u71 Z320 71),(R Z4223 u86 86),(R (R Z7542 u44 44) u108 108),(R u71 Z320 71)⟩,⟨(R u90 Z1322 90),(R (R (R Z5136 u20 20) u84 84) u100 100),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5565 u93 93),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨(R (R (R Z3123 u108 108) u122 122) u128 128),Z6751,(R (R (R Z3123 u108 108) u122 122) u128 128),(R (R (R Z3123 u108 108) u122 122) u128 128)⟩⟩,⟨⟨Z519,(R Z4512 u100 100),(R Z7741 u28 28),Z519⟩,⟨(R u65 Z1689 65),(R Z5217 u86 86),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2560,(R Z5648 u96 96),Z2560,Z2560⟩,⟨Z3501,(R Z6922 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4766 u20 20) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1899,(R Z5286 u86 86),Z1899,Z1899⟩,⟨Z2719,Z5730,Z2719,Z2719⟩,⟨Z3759,Z7071,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4044,(R (R Z7379 u44 44) u108 108),(R u65 Z66 65)⟩,⟨(R Z1100 u30 30),(R (R (R Z5071 u20 20) u84 84) u86 86),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u121 Z2115 121),Z5508,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2911,Z5869,Z2911,Z2911⟩⟩,⟨⟨(R u7 Z337 7),(R Z4252 u86 86),(R (R Z7601 u44 44) u108 108),(R u7 Z337 7)⟩,⟨Z1372,(R (R Z5153 u20 20) u84 84),Z1372,Z1372⟩,⟨Z2429,(R Z5584 u93 93),Z2429,Z2429⟩,⟨(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z6796 u28 28),(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩,⟨⟨Z557,Z4610,(R Z7768 u28 28),Z557⟩,⟨Z1729,(R (R (R Z5235 u86 86) u96 96) u100 100),Z1729,Z1729⟩,⟨(R Z2610 u122 122),(R Z5667 u100 100),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3577,(R (R Z6955 u44 44) u108 108),Z3577,Z3577⟩⟩,⟨⟨Z802,Z4811,Z802,Z802⟩,⟨Z1937,(R Z5305 u86 86),Z1937,Z1937⟩,⟨(R (R Z2766 u118 118) u125 125),Z5756,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3806,(R (R (R Z7133 u28 28) u44 44) u108 108),Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4154 u20 20) u84 84),Z7454,Z141⟩,⟨(R u71 Z1167 71),(R (R (R Z5104 u20 20) u84 84) u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R Z5526 u93 93) u100 100),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨(R u57 Z2942 57),Z6307,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z386,(R Z4404 u93 93),Z7652,Z386⟩,⟨(R (R Z1445 u84 84) u96 96),(R (R Z5169 u20 20) u84 84),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2450,(R Z5606 u96 96),Z2450,Z2450⟩,⟨Z3352,Z6851,Z3352,Z3352⟩⟩,⟨⟨(R Z597 u108 108),Z4691,Z7796,(R Z597 u108 108)⟩,⟨(R Z1764 u100 100),(R (R Z5251 u86 86) u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2646,(R Z5683 u100 100),Z2646,Z2646⟩,⟨Z3619,(R (R (R Z6997 u28 28) u44 44) u108 108),Z3619,Z3619⟩⟩,⟨⟨(R u65 Z847 65),(R Z4841 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1984 7),(R Z5429 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2826,Z5785,Z2826,Z2826⟩,⟨Z3854,(R Z7192 u28 28),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3883,(R (R Z7274 u44 44) u108 108),(R u1 Z13 1)⟩,⟨Z954,Z4881,Z954,Z954⟩,⟨Z2035,Z5459,Z2035,Z2035⟩,⟨Z2860,Z5820,Z2860,Z2860⟩⟩,⟨⟨Z263,(R (R Z4184 u20 20) u84 84),Z7503,Z263⟩,⟨(R u57 Z1248 57),(R (R (R Z5124 u20 20) u84 84) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2308,(R Z5550 u93 93),Z2308,Z2308⟩,⟨(R u57 Z3032 57),Z6715,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u90 Z480 90),(R Z4472 u100 100),Z7716,(R u90 Z480 90)⟩,⟨(R (R Z1601 u93 93) u96 96),(R (R Z5190 u20 20) u84 84),(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,⟨(R u57 Z2518 57),(R Z5635 u96 96),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3434,Z6892,Z3434,Z3434⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4754 u20 20) u84 84) u93 93),(R (R Z7838 u44 44) u108 108),(R u7 Z710 7)⟩,⟨Z1825,(R Z5273 u86 86),Z1825,Z1825⟩,⟨Z2680,(R Z5704 u100 100),Z2680,Z2680⟩,⟨Z3718,(R Z7043 u28 28),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4006,Z7334,(R u65 Z32 65)⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R (R (R Z5059 u20 20) u84 84) u86 86) u93 93),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R Z2078 u100 100),Z5487,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z2884,Z5848,Z2884,Z2884⟩⟩,⟨⟨(R u71 Z325 71),(R Z4232 u86 86),(R (R Z7562 u44 44) u108 108),(R u71 Z325 71)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R (R Z5141 u20 20) u84 84),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨Z2402,(R Z5572 u93 93),Z2402,Z2402⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6761,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z531,Z4540,(R Z7749 u28 28),Z531⟩,⟨(R u65 Z1698 65),(R (R (R Z5222 u86 86) u93 93) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2572,(R Z5655 u100 100),Z2572,Z2572⟩,⟨Z3519,Z6927,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z749 71),(R Z4773 u86 86),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1905,(R Z5290 u86 86),Z1905,Z1905⟩,⟨Z2726,Z5739,Z2726,Z2726⟩,⟨Z3775,Z7075,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4130 u20 20) u84 84),Z7423,(R u65 Z70 65)⟩,⟨(R u7 Z1135 7),(R (R (R Z5090 u20 20) u84 84) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2123 121),(R (R Z5512 u93 93) u96 96),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z2926 u118 118) u128 128),(R (R Z6015 u44 44) u108 108),(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z343 7),Z4344,(R (R Z7614 u44 44) u108 108),(R u7 Z343 7)⟩,⟨Z1379,(R (R Z5157 u20 20) u84 84),Z1379,Z1379⟩,⟨Z2434,(R (R Z5588 u96 96) u100 100),Z2434,Z2434⟩,⟨Z3317,Z6818,Z3317,Z3317⟩⟩,⟨⟨Z575,Z4634,Z7777,Z575⟩,⟨Z1743,(R (R Z5239 u86 86) u96 96),Z1743,Z1743⟩,⟨Z2619,(R Z5671 u100 100),Z2619,Z2619⟩,⟨Z3593,Z6973,Z3593,Z3593⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R Z4818 u93 93),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R Z1949 u46 46),(R Z5310 u86 86),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z2771 u125 125),Z5769,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3826,Z7142,Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z178,(R (R Z4162 u20 20) u84 84),Z7459,Z178⟩,⟨(R u71 Z1174 71),(R (R (R Z5108 u20 20) u84 84) u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2189,(R (R Z5530 u93 93) u100 100),Z2189,Z2189⟩,⟨(R u57 Z2947 57),(R (R Z6333 u44 44) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4411 u93 93),(R (R Z7669 u44 44) u108 108),(R u65 Z418 65)⟩,⟨(R Z1470 u30 30),(R (R Z5173 u20 20) u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2454,(R Z5611 u96 96),Z2454,Z2454⟩,⟨Z3373,Z6855,Z3373,Z3373⟩⟩,⟨⟨Z615,Z4702,(R (R Z7804 u44 44) u108 108),Z615⟩,⟨Z1773,(R (R Z5255 u86 86) u100 100),Z1773,Z1773⟩,⟨Z2655,(R Z5687 u100 100),Z2655,Z2655⟩,⟨Z3645,Z7004,Z3645,Z3645⟩⟩,⟨⟨(R u65 Z854 65),(R Z4846 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1992 7),(R Z5434 u96 96),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2836,Z5790,Z2836,Z2836⟩,⟨Z3861,Z7204,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3895,(R (R Z7288 u44 44) u108 108),(R u65 Z19 65)⟩,⟨(R Z966 u84 84),Z4886,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2046,Z5468,Z2046,Z2046⟩,⟨Z2865,Z5828,Z2865,Z2865⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4197 u86 86) u93 93),Z7513,(R Z295 u78 78)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R (R Z5128 u20 20) u84 84) u100 100),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2319 u46 46),(R Z5557 u93 93),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R (R Z3092 u44 44) u64 64),Z6720,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4484 u100 100),(R (R Z7729 u44 44) u108 108),(R Z488 u78 78)⟩,⟨(R Z1605 u93 93),(R (R Z5209 u86 86) u96 96),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u121 Z2541 121),(R Z5640 u96 96),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3454,Z6902,Z3454,Z3454⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4758 u20 20) u84 84),Z7848,(R u7 Z719 7)⟩,⟨Z1834,(R Z5277 u86 86),Z1834,Z1834⟩,⟨Z2697,Z5711,Z2697,Z2697⟩,⟨Z3735,Z7056,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4014,(R Z7353 u28 28),(R u1 Z38 1)⟩,⟨(R Z1075 u93 93),(R (R (R Z5063 u20 20) u84 84) u86 86),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2083,Z5497,Z2083,Z2083⟩,⟨Z2891,Z5857,Z2891,Z2891⟩⟩,⟨⟨(R u71 Z329 71),(R Z4239 u86 86),(R Z7588 u28 28),(R u71 Z329 71)⟩,⟨Z1358,(R (R Z5145 u20 20) u84 84),Z1358,Z1358⟩,⟨Z2407,(R Z5576 u93 93),Z2407,Z2407⟩,⟨Z3211,Z6782,Z3211,Z3211⟩⟩,⟨⟨Z541,Z4552,(R (R (R Z7755 u28 28) u44 44) u108 108),Z541⟩,⟨(R u65 Z1704 65),(R (R Z5227 u86 86) u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2585,(R Z5659 u100 100),Z2585,Z2585⟩,⟨Z3528,Z6937,Z3528,Z3528⟩⟩,⟨⟨(R u14 Z761 14),(R Z4778 u86 86),(R u14 Z761 14),(R u14 Z761 14)⟩,⟨Z1919,(R Z5296 u86 86),Z1919,Z1919⟩,⟨Z2741,Z5744,Z2741,Z2741⟩,⟨Z3782,Z7083,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4136 u20 20) u84 84) u93 93),(R (R Z7440 u44 44) u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z5096 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2131,(R (R Z5517 u93 93) u96 96),Z2131,Z2131⟩,⟨(R u57 Z2933 57),Z6059,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4372 u93 93) u96 96),(R (R Z7629 u44 44) u108 108),(R u71 Z363 71)⟩,⟨(R Z1390 u123 123),(R (R Z5161 u20 20) u84 84),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2439,(R (R Z5592 u96 96) u100 100),Z2439,Z2439⟩,⟨Z3326,(R Z6840 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z583,Z4652,Z7781,Z583⟩,⟨Z1756,(R (R Z5243 u86 86) u96 96),Z1756,Z1756⟩,⟨Z2632,(R Z5675 u100 100),Z2632,Z2632⟩,⟨Z3610,Z6980,Z3610,Z3610⟩⟩,⟨⟨(R u1 Z817 1),(R Z4824 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1957,(R Z5420 u93 93),Z1957,Z1957⟩,⟨(R u62 Z2781 62),Z5777,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3830,(R (R Z7154 u44 44) u108 108),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R (R Z4166 u20 20) u84 84),(R (R Z7470 u44 44) u108 108),(R (R Z191 u84 84) u100 100)⟩,⟨Z1184,(R (R (R Z5112 u20 20) u84 84) u93 93),Z1184,Z1184⟩,⟨(R Z2212 u44 44),(R Z5536 u93 93),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u121 Z2963 121),Z6497,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4428 u96 96),(R (R Z7684 u44 44) u108 108),(R u65 Z427 65)⟩,⟨Z1554,(R (R Z5178 u20 20) u84 84),Z1554,Z1554⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z5616 u96 96),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3384,Z6861,Z3384,Z3384⟩⟩,⟨⟨(R Z647 u78 78),Z4712,(R (R Z7812 u44 44) u108 108),(R Z647 u78 78)⟩,⟨Z1791,(R Z5260 u86 86),Z1791,Z1791⟩,⟨(R Z2663 u123 123),(R Z5692 u100 100),(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3658,Z7010,Z3658,Z3658⟩⟩,⟨⟨Z871,Z4853,Z871,Z871⟩,⟨(R u7 Z1997 7),(R Z5441 u96 96),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2843,Z5794,Z2843,Z2843⟩,⟨Z3866,Z7227,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3963,(R Z7297 u28 28),(R u65 Z23 65)⟩,⟨Z1023,Z4892,Z1023,Z1023⟩,⟨Z2058,Z5475,Z2058,Z2058⟩,⟨Z2872,Z5833,Z2872,Z2872⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4208 u86 86) u100 100),(R Z7530 u28 28),(R u7 Z310 7)⟩,⟨(R u90 Z1316 90),(R (R (R Z5132 u20 20) u84 84) u100 100),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2336,(R Z5561 u93 93),Z2336,Z2336⟩,⟨(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128),Z6737,(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128),(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z512,(R Z4501 u100 100),(R Z7736 u28 28),Z512⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5213 u86 86),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u121 Z2548 121),(R Z5644 u96 96),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3489,(R (R Z6913 u44 44) u108 108),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4762 u20 20) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1873,(R Z5282 u86 86),Z1873,Z1873⟩,⟨(R (R Z2715 u84 84) u100 100),Z5716,(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩,⟨Z3754,Z7061,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4028,(R (R Z7366 u44 44) u108 108),(R u65 Z62 65)⟩,⟨Z1082,(R (R (R Z5067 u20 20) u84 84) u86 86),Z1082,Z1082⟩,⟨(R u57 Z2093 57),Z5502,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z2900 u64 64),Z5863,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4243 u86 86),(R (R (R Z7593 u28 28) u44 44) u108 108),(R u71 Z333 71)⟩,⟨(R Z1365 u28 28),(R (R Z5149 u20 20) u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2418,(R Z5580 u93 93),Z2418,Z2418⟩,⟨(R Z3234 u64 64),(R (R Z6789 u44 44) u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z546,Z4578,(R Z7761 u28 28),Z546⟩,⟨Z1723,(R (R Z5231 u86 86) u93 93),Z1723,Z1723⟩,⟨Z2596,(R Z5663 u100 100),Z2596,Z2596⟩,⟨Z3547,Z6941,Z3547,Z3547⟩⟩,⟨⟨(R u14 Z774 14),(R Z4783 u86 86),(R u14 Z774 14),(R u14 Z774 14)⟩,⟨Z1923,(R Z5301 u86 86),Z1923,Z1923⟩,⟨Z2757,Z5749,Z2757,Z2757⟩,⟨Z3792,Z7119,Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4142 u20 20) u84 84) u100 100),(R Z7446 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1158 71),(R (R Z5100 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2161 u46 46),(R (R Z5522 u93 93) u100 100),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2938 57),Z6097,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4392 u93 93),(R (R Z7639 u44 44) u108 108),(R u71 Z367 71)⟩,⟨(R u90 Z1423 90),(R (R Z5165 u20 20) u84 84),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2444,(R (R Z5596 u96 96) u100 100),Z2444,Z2444⟩,⟨Z3337,(R Z6846 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z593,Z4668,Z7789,Z593⟩,⟨(R Z1760 u100 100),(R (R Z5247 u86 86) u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2640,(R Z5679 u100 100),Z2640,Z2640⟩,⟨Z3615,Z6990,Z3615,Z3615⟩⟩,⟨⟨Z833,(R Z4834 u96 96),Z833,Z833⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5424 u93 93),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u62 Z2789 62),Z5781,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3835,(R (R Z7168 u44 44) u108 108),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4172 u20 20) u84 84),(R (R Z7479 u44 44) u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1205 u20 20),(R (R (R Z5116 u20 20) u84 84) u96 96),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2230,(R Z5541 u93 93),Z2230,Z2230⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6563 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z436,(R Z4444 u96 96),(R Z7692 u28 28),Z436⟩,⟨Z1559,(R (R Z5182 u20 20) u84 84),Z1559,Z1559⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),(R Z5623 u96 96),(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩,⟨Z3390,(R (R Z6870 u44 44) u108 108),Z3390,Z3390⟩⟩,⟨⟨(R u14 Z653 14),Z4722,Z7817,(R u14 Z653 14)⟩,⟨(R Z1814 u100 100),(R Z5264 u86 86),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2667,(R Z5696 u100 100),Z2667,Z2667⟩,⟨Z3689,Z7025,Z3689,Z3689⟩⟩,⟨⟨(R u90 Z899 90),Z4862,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u71 Z2013 71),(R Z5446 u100 100),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2852,Z5806,Z2852,Z2852⟩,⟨Z3875,(R Z7248 u28 28),Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3880,(R (R Z7261 u44 44) u108 108),(R u1 Z6 1)⟩,⟨(R Z938 u20 20),Z4874,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u71 Z2022 71),(R Z5451 u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2857,Z5816,Z2857,Z2857⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4181 u20 20) u84 84),(R (R Z7484 u44 44) u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R (R Z5121 u20 20) u84 84) u96 96),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R (R Z2240 u108 108) u123 123),(R Z5547 u93 93),(R (R Z2240 u108 108) u123 123),(R (R Z2240 u108 108) u123 123)⟩,⟨(R u57 Z3029 57),(R (R Z6673 u44 44) u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u90 Z469 90),(R Z4460 u96 96),Z7704,(R u90 Z469 90)⟩,⟨Z1597,(R (R Z5187 u20 20) u84 84),Z1597,Z1597⟩,⟨Z2507,(R Z5631 u96 96),Z2507,Z2507⟩,⟨Z3427,(R (R Z6880 u44 44) u108 108),Z3427,Z3427⟩⟩,⟨⟨(R (R (R u14 Z676 14) u30 30) u46 46),Z4732,(R (R Z7828 u44 44) u108 108),(R (R (R u14 Z676 14) u30 30) u46 46)⟩,⟨Z1821,(R Z5270 u86 86),Z1821,Z1821⟩,⟨Z2674,(R Z5701 u100 100),Z2674,Z2674⟩,⟨Z3713,(R (R Z7033 u44 44) u108 108),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3984 u86 86),Z7302,(R u65 Z29 65)⟩,⟨Z1046,Z4901,Z1046,Z1046⟩,⟨Z2072,Z5482,Z2072,Z2072⟩,⟨Z2877,Z5840,Z2877,Z2877⟩⟩,⟨⟨(R u71 Z321 71),(R Z4224 u86 86),(R (R Z7548 u44 44) u108 108),(R u71 Z321 71)⟩,⟨(R u94 (R u90 Z1325 90) 94),(R (R (R Z5137 u20 20) u84 84) u100 100),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5566 u93 93),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6753,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z522,Z4524,(R Z7743 u28 28),Z522⟩,⟨(R u65 Z1692 65),(R Z5219 u86 86),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2561,(R Z5650 u96 96),Z2561,Z2561⟩,⟨Z3503,Z6923,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4767 u20 20) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1900,(R Z5287 u86 86),Z1900,Z1900⟩,⟨Z2720,Z5732,Z2720,Z2720⟩,⟨Z3760,(R Z7072 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4046,(R (R Z7393 u44 44) u108 108),(R u65 Z67 65)⟩,⟨(R Z1101 u30 30),(R (R (R Z5072 u20 20) u84 84) u86 86),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 Z2117 121),(R (R (R Z5509 u93 93) u96 96) u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2914,Z5870,Z2914,Z2914⟩⟩,⟨⟨(R u7 Z339 7),(R Z4316 u93 93),Z7603,(R u7 Z339 7)⟩,⟨Z1373,(R (R Z5154 u20 20) u84 84),Z1373,Z1373⟩,⟨Z2430,(R Z5585 u93 93),Z2430,Z2430⟩,⟨(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R Z6802 u44 44) u108 108),(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4614,Z7769,(R (R Z572 u28 28) u44 44)⟩,⟨Z1731,(R (R Z5236 u86 86) u96 96),Z1731,Z1731⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z5668 u100 100),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3579,Z6957,Z3579,Z3579⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z4812,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1943,(R Z5307 u86 86),Z1943,Z1943⟩,⟨(R (R Z2767 u118 118) u125 125),Z5759,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z3823,(R Z7135 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4156 u20 20) u84 84),Z7456,Z159⟩,⟨(R u71 Z1169 71),(R (R (R Z5105 u20 20) u84 84) u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2186 u108 108) u122 122),(R (R Z5527 u93 93) u100 100),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u57 Z2943 57),(R Z6309 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4407 u93 93),Z7654,(R u1 Z389 1)⟩,⟨Z1461,(R (R Z5170 u20 20) u84 84),Z1461,Z1461⟩,⟨Z2451,(R Z5607 u96 96),Z2451,Z2451⟩,⟨Z3353,(R (R Z6852 u44 44) u108 108),Z3353,Z3353⟩⟩,⟨⟨(R Z598 u108 108),Z4692,Z7798,(R Z598 u108 108)⟩,⟨Z1765,(R (R Z5252 u86 86) u100 100),Z1765,Z1765⟩,⟨Z2649,(R Z5684 u100 100),Z2649,Z2649⟩,⟨Z3620,(R Z6999 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z849 65),(R Z4842 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1986 7),(R (R Z5431 u96 96) u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2827,Z5786,Z2827,Z2827⟩,⟨Z3858,(R (R Z7198 u44 44) u108 108),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3884,Z7276,(R u1 Z15 1)⟩,⟨Z958,Z4882,Z958,Z958⟩,⟨Z2041,Z5462,Z2041,Z2041⟩,⟨Z2862,Z5821,Z2862,Z2862⟩⟩,⟨⟨(R u14 Z267 14),(R (R Z4185 u20 20) u84 84),Z7505,(R u14 Z267 14)⟩,⟨(R u57 Z1250 57),(R (R (R Z5125 u20 20) u84 84) u96 96),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2310,(R Z5551 u93 93),Z2310,Z2310⟩,⟨(R u57 Z3033 57),Z6716,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z481,(R Z4473 u100 100),(R (R Z7723 u44 44) u108 108),Z481⟩,⟨(R (R Z1602 u93 93) u96 96),(R (R Z5191 u20 20) u84 84),(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,⟨(R u57 Z2522 57),(R Z5636 u96 96),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3437,Z6894,Z3437,Z3437⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4755 u20 20) u84 84) u96 96),(R (R Z7843 u44 44) u108 108),(R u7 Z713 7)⟩,⟨Z1828,(R Z5274 u86 86),Z1828,Z1828⟩,⟨Z2683,(R Z5705 u100 100),Z2683,Z2683⟩,⟨Z3719,(R (R Z7049 u44 44) u108 108),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4008,Z7341,(R u65 Z33 65)⟩,⟨(R Z1072 u86 86),(R (R (R (R Z5060 u20 20) u84 84) u86 86) u96 96),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2079 u100 100),Z5492,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z2885,Z5850,Z2885,Z2885⟩⟩,⟨⟨(R u71 Z326 71),(R Z4233 u86 86),(R (R Z7563 u44 44) u108 108),(R u71 Z326 71)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R Z5142 u20 20) u84 84),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2403,(R Z5573 u93 93),Z2403,Z2403⟩,⟨(R u62 Z3181 62),Z6762,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z535,Z4542,(R (R (R Z7750 u28 28) u44 44) u108 108),Z535⟩,⟨(R u65 Z1700 65),(R (R (R Z5223 u86 86) u93 93) u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2579,(R Z5656 u100 100),Z2579,Z2579⟩,⟨Z3521,(R (R Z6928 u44 44) u108 108),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z751 71),(R Z4774 u86 86),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1909,(R Z5292 u86 86),Z1909,Z1909⟩,⟨Z2729,Z5740,Z2729,Z2729⟩,⟨Z3776,Z7077,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4131 u20 20) u84 84),(R Z7424 u28 28),(R u65 Z71 65)⟩,⟨(R u7 Z1139 7),(R (R Z5091 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2125 121),(R (R Z5513 u93 93) u96 96),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2927 u118 118),Z6041,(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨(R u7 Z344 7),Z4359,(R (R Z7623 u44 44) u108 108),(R u7 Z344 7)⟩,⟨Z1381,(R (R Z5158 u20 20) u84 84),Z1381,Z1381⟩,⟨Z2435,(R (R Z5589 u96 96) u100 100),Z2435,Z2435⟩,⟨Z3318,(R Z6829 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z577,Z4636,(R (R Z7778 u44 44) u108 108),Z577⟩,⟨Z1744,(R (R Z5240 u86 86) u96 96),Z1744,Z1744⟩,⟨Z2620,(R Z5672 u100 100),Z2620,Z2620⟩,⟨Z3594,Z6975,Z3594,Z3594⟩⟩,⟨⟨(R Z809 u96 96),(R Z4820 u93 93),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R Z1950 u46 46),(R Z5311 u86 86),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u62 Z2774 62),Z5772,(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3827,Z7143,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4163 u20 20) u84 84),(R (R Z7464 u44 44) u108 108),(R Z188 u84 84)⟩,⟨(R u71 Z1175 71),(R (R (R Z5109 u20 20) u84 84) u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2207,(R (R Z5531 u93 93) u100 100),Z2207,Z2207⟩,⟨(R u57 Z2948 57),(R (R Z6335 u44 44) u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4412 u93 93),Z7676,(R u65 Z421 65)⟩,⟨(R Z1471 u30 30),(R (R Z5175 u20 20) u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2463,(R Z5612 u96 96),Z2463,Z2463⟩,⟨Z3375,Z6856,Z3375,Z3375⟩⟩,⟨⟨Z618,Z4704,Z7806,Z618⟩,⟨Z1787,(R (R Z5256 u86 86) u100 100),Z1787,Z1787⟩,⟨Z2658,(R Z5688 u100 100),Z2658,Z2658⟩,⟨Z3647,(R (R Z7005 u44 44) u108 108),Z3647,Z3647⟩⟩,⟨⟨(R u65 Z856 65),(R Z4847 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1993 7),(R Z5435 u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2839,Z5791,Z2839,Z2839⟩,⟨Z3862,Z7208,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3903 u20 20) u84 84),(R (R Z7289 u44 44) u108 108),(R u65 Z20 65)⟩,⟨(R Z967 u84 84),Z4887,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2047,Z5470,Z2047,Z2047⟩,⟨Z2866,Z5829,Z2866,Z2866⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (R Z4199 u86 86) u93 93),(R (R Z7518 u44 44) u108 108),(R (R Z297 u78 78) u86 86)⟩,⟨(R u121 Z1276 121),(R (R (R Z5129 u20 20) u84 84) u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2320 u46 46),(R Z5558 u93 93),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z6727 u44 44) u108 108),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z493,(R Z4488 u100 100),(R Z7733 u28 28),Z493⟩,⟨Z1614,(R (R Z5210 u86 86) u100 100),Z1614,Z1614⟩,⟨(R u121 Z2542 121),(R Z5641 u96 96),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3456,Z6903,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4759 u20 20) u84 84),(R (R Z7849 u44 44) u108 108),(R u7 Z722 7)⟩,⟨Z1837,(R Z5278 u86 86),Z1837,Z1837⟩,⟨Z2703,Z5713,Z2703,Z2703⟩,⟨Z3737,(R Z7058 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4018,(R (R (R Z7358 u28 28) u44 44) u108 108),(R u1 Z41 1)⟩,⟨Z1077,(R (R (R Z5064 u20 20) u84 84) u86 86),Z1077,Z1077⟩,⟨(R u57 Z2086 57),Z5498,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2894,Z5858,Z2894,Z2894⟩⟩,⟨⟨(R u71 Z330 71),(R Z4240 u86 86),(R Z7590 u28 28),(R u71 Z330 71)⟩,⟨(R Z1362 u28 28),(R (R Z5146 u20 20) u84 84),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2412,(R Z5577 u93 93),Z2412,Z2412⟩,⟨Z3231,(R Z6783 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z543,Z4556,(R Z7757 u28 28),Z543⟩,⟨Z1712,(R (R Z5228 u86 86) u93 93),Z1712,Z1712⟩,⟨Z2586,(R Z5660 u100 100),Z2586,Z2586⟩,⟨Z3531,Z6938,Z3531,Z3531⟩⟩,⟨⟨(R u14 Z770 14),(R Z4780 u86 86),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨Z1920,(R Z5297 u86 86),Z1920,Z1920⟩,⟨Z2743,Z5746,Z2743,Z2743⟩,⟨Z3784,Z7084,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4138 u20 20) u84 84) u96 96),Z7443,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z5097 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2136,(R (R Z5518 u93 93) u96 96),Z2136,Z2136⟩,⟨(R u57 Z2935 57),Z6067,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4376 u93 93) u100 100),(R Z7633 u28 28),(R u71 Z364 71)⟩,⟨(R Z1391 u123 123),(R (R Z5162 u20 20) u84 84),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2440,(R (R Z5593 u96 96) u100 100),Z2440,Z2440⟩,⟨Z3328,(R Z6841 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z584,Z4656,(R (R Z7783 u44 44) u108 108),Z584⟩,⟨Z1757,(R (R Z5244 u86 86) u96 96),Z1757,Z1757⟩,⟨Z2634,(R Z5676 u100 100),Z2634,Z2634⟩,⟨Z3611,(R Z6982 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u1 Z823 1),(R Z4825 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1963,(R Z5421 u93 93),Z1963,Z1963⟩,⟨(R u62 Z2783 62),Z5778,(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨Z3831,Z7157,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R (R Z4168 u20 20) u84 84),Z7471,(R (R Z192 u84 84) u100 100)⟩,⟨Z1196,(R (R (R Z5113 u20 20) u84 84) u93 93),Z1196,Z1196⟩,⟨(R Z2213 u44 44),(R Z5538 u93 93),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z6513,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4434 u96 96),(R Z7688 u28 28),(R u65 Z428 65)⟩,⟨Z1555,(R (R Z5179 u20 20) u84 84),Z1555,Z1555⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z5617 u96 96),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3385,Z6864,Z3385,Z3385⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4716,(R (R Z7813 u44 44) u108 108),(R (R Z649 u78 78) u93 93)⟩,⟨Z1805,(R Z5261 u86 86),Z1805,Z1805⟩,⟨(R Z2664 u123 123),(R Z5693 u100 100),(R Z2664 u123 123),(R Z2664 u123 123)⟩,⟨Z3672,(R (R Z7012 u44 44) u108 108),Z3672,Z3672⟩⟩,⟨⟨(R (R Z885 u20 20) u26 26),Z4856,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R u71 Z2007 71),(R Z5442 u96 96),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2848,Z5800,Z2848,Z2848⟩,⟨Z3868,Z7232,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3977 u20 20) u84 84),Z7298,(R u65 Z25 65)⟩,⟨Z1032,Z4893,Z1032,Z1032⟩,⟨Z2059,Z5476,Z2059,Z2059⟩,⟨Z2873,Z5834,Z2873,Z2873⟩⟩,⟨⟨(R u7 Z317 7),(R Z4212 u86 86),Z7531,(R u7 Z317 7)⟩,⟨(R u90 Z1317 90),(R (R (R Z5133 u20 20) u84 84) u100 100),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2339,(R Z5562 u93 93),Z2339,Z2339⟩,⟨(R (R (R Z3119 u122 122) u123 123) u128 128),(R Z6738 u28 28),(R (R (R Z3119 u122 122) u123 123) u128 128),(R (R (R Z3119 u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z514,(R Z4503 u100 100),(R (R (R Z7737 u28 28) u44 44) u108 108),Z514⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5214 u86 86),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2550 121),(R Z5645 u96 96),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3491,Z6917,Z3491,Z3491⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4763 u20 20) u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1874,(R Z5283 u86 86),Z1874,Z1874⟩,⟨(R (R Z2716 u84 84) u100 100),Z5719,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3756,Z7063,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4036,Z7367,(R u65 Z63 65)⟩,⟨Z1088,(R (R (R Z5068 u20 20) u84 84) u86 86),Z1088,Z1088⟩,⟨(R u57 Z2095 57),Z5503,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2902 u64 64),Z5864,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z334,(R Z4244 u86 86),(R Z7595 u28 28),Z334⟩,⟨(R Z1366 u28 28),(R (R Z5150 u20 20) u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2423,(R Z5581 u93 93),Z2423,Z2423⟩,⟨(R Z3235 u64 64),Z6791,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z547,Z4580,(R (R (R Z7763 u28 28) u44 44) u108 108),Z547⟩,⟨Z1724,(R (R Z5232 u86 86) u93 93),Z1724,Z1724⟩,⟨Z2602,(R Z5664 u100 100),Z2602,Z2602⟩,⟨Z3572,(R (R Z6942 u44 44) u108 108),Z3572,Z3572⟩⟩,⟨⟨Z777,(R Z4799 u93 93),Z777,Z777⟩,⟨Z1924,(R Z5302 u86 86),Z1924,Z1924⟩,⟨Z2758,Z5750,Z2758,Z2758⟩,⟨Z3801,Z7121,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4144 u20 20) u84 84) u100 100),(R Z7448 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1161 71),(R (R Z5101 u20 20) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2162 u44 44) u46 46),(R (R Z5523 u93 93) u100 100),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u57 Z2939 57),(R (R Z6217 u44 44) u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4396 u93 93),Z7641,(R u71 Z368 71)⟩,⟨(R u90 Z1424 90),(R (R Z5166 u20 20) u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2446,(R (R Z5597 u96 96) u100 100),Z2446,Z2446⟩,⟨Z3339,(R Z6847 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R Z594 u108 108),Z4676,(R (R Z7791 u44 44) u108 108),(R Z594 u108 108)⟩,⟨(R Z1761 u100 100),(R (R Z5248 u86 86) u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2642,(R Z5680 u100 100),Z2642,Z2642⟩,⟨Z3616,(R Z6992 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u65 Z840 65),(R Z4836 u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5425 u93 93),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u62 Z2790 62),Z5782,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3837,Z7173,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4176 u20 20) u84 84),Z7480,(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z5117 u20 20) u84 84) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨Z2233,(R Z5543 u93 93),Z2233,Z2233⟩,⟨(R u57 Z3019 57),Z6573,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z440,(R Z4448 u96 96),(R (R (R Z7693 u28 28) u44 44) u108 108),Z440⟩,⟨Z1560,(R (R Z5183 u20 20) u84 84),Z1560,Z1560⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),(R Z5624 u96 96),(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,⟨Z3413,(R (R Z6874 u44 44) u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u14 Z654 14),Z4724,(R (R Z7819 u44 44) u108 108),(R u14 Z654 14)⟩,⟨(R Z1815 u100 100),(R Z5265 u86 86),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2668,(R Z5697 u100 100),Z2668,Z2668⟩,⟨Z3707,(R (R Z7027 u44 44) u108 108),Z3707,Z3707⟩⟩,⟨⟨(R u90 Z910 90),Z4864,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u71 Z2016 71),(R Z5447 u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2853,Z5808,Z2853,Z2853⟩,⟨Z3876,(R Z7251 u28 28),Z3876,Z3876⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3881,Z7262,(R u1 Z7 1)⟩,⟨(R Z940 u20 20),Z4875,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u71 Z2023 71),(R Z5452 u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2858,Z5818,Z2858,Z2858⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4182 u20 20) u84 84),(R (R Z7485 u44 44) u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z5122 u20 20) u84 84) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,⟨(R Z2241 u123 123),(R Z5548 u93 93),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R u57 Z3030 57),(R (R Z6675 u44 44) u108 108),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z470,(R Z4464 u96 96),(R (R Z7708 u44 44) u108 108),Z470⟩,⟨Z1598,(R (R Z5188 u20 20) u84 84),Z1598,Z1598⟩,⟨(R u57 Z2509 57),(R Z5632 u96 96),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3428,Z6889,Z3428,Z3428⟩⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R Z4751 u20 20) u84 84) u86 86),Z7835,(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨Z1822,(R Z5271 u86 86),Z1822,Z1822⟩,⟨Z2677,(R Z5702 u100 100),Z2677,Z2677⟩,⟨Z3715,Z7037,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3992,(R (R Z7303 u44 44) u108 108),(R u65 Z30 65)⟩,⟨Z1049,Z4903,Z1049,Z1049⟩,⟨Z2076,Z5484,Z2076,Z2076⟩,⟨Z2878,Z5841,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z322 71),(R Z4228 u86 86),(R (R Z7557 u44 44) u108 108),(R u71 Z322 71)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R (R Z5138 u20 20) u84 84),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R Z2347 u125 125),(R Z5568 u93 93),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6754 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z525,Z4528,(R (R (R Z7744 u28 28) u44 44) u108 108),Z525⟩,⟨(R u65 Z1694 65),(R Z5220 u86 86),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2563,(R Z5652 u96 96),Z2563,Z2563⟩,⟨Z3505,Z6924,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4771 u86 86) u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1902,(R Z5288 u86 86),Z1902,Z1902⟩,⟨Z2722,Z5734,Z2722,Z2722⟩,⟨Z3762,Z7073,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4122 u20 20) u84 84) u86 86),(R (R Z7407 u44 44) u108 108),(R u65 Z68 65)⟩,⟨(R Z1102 u30 30),(R (R (R Z5088 u20 20) u84 84) u93 93),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 Z2119 121),(R (R Z5510 u93 93) u96 96),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2923,Z5871,Z2923,Z2923⟩⟩,⟨⟨(R u7 Z340 7),Z4328,(R (R Z7608 u44 44) u108 108),(R u7 Z340 7)⟩,⟨Z1375,(R (R Z5155 u20 20) u84 84),Z1375,Z1375⟩,⟨Z2432,(R Z5586 u93 93),Z2432,Z2432⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z6808 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z573,Z4616,(R (R Z7772 u44 44) u108 108),Z573⟩,⟨Z1732,(R (R Z5237 u86 86) u96 96),Z1732,Z1732⟩,⟨(R (R Z2612 u118 118) u122 122),(R Z5669 u100 100),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,⟨Z3589,Z6971,Z3589,Z3589⟩⟩,⟨⟨(R Z806 u78 78),(R (R Z4813 u93 93) u96 96),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R Z1945 u46 46),(R Z5308 u86 86),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R (R Z2769 u118 118) u125 125),Z5763,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨Z3824,Z7138,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4160 u20 20) u84 84),(R (R Z7457 u44 44) u108 108),(R Z162 u20 20)⟩,⟨(R u71 Z1171 71),(R (R (R Z5106 u20 20) u84 84) u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2187 u110 110) u122 122),(R (R Z5528 u93 93) u100 100),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u57 Z2945 57),Z6313,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4408 u93 93),(R (R Z7656 u44 44) u108 108),(R u1 Z398 1)⟩,⟨Z1464,(R (R Z5171 u20 20) u84 84),Z1464,Z1464⟩,⟨Z2452,(R Z5608 u96 96),Z2452,Z2452⟩,⟨Z3357,Z6853,Z3357,Z3357⟩⟩,⟨⟨Z599,Z4698,(R (R Z7799 u44 44) u108 108),Z599⟩,⟨Z1767,(R (R Z5253 u86 86) u100 100),Z1767,Z1767⟩,⟨Z2651,(R Z5685 u100 100),Z2651,Z2651⟩,⟨Z3632,Z7001,Z3632,Z3632⟩⟩,⟨⟨(R u65 Z851 65),(R Z4843 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1987 7),(R Z5432 u96 96),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2828,Z5787,Z2828,Z2828⟩,⟨Z3859,Z7200,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3885,(R (R Z7283 u44 44) u108 108),(R u1 Z17 1)⟩,⟨Z961,Z4883,Z961,Z961⟩,⟨Z2042,Z5463,Z2042,Z2042⟩,⟨Z2863,Z5825,Z2863,Z2863⟩⟩,⟨⟨Z270,(R (R Z4187 u20 20) u84 84),(R (R Z7508 u44 44) u108 108),Z270⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R (R Z5126 u20 20) u84 84) u96 96),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2316 u46 46),(R Z5555 u93 93),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u57 Z3034 57),Z6717,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u90 Z482 90),(R Z4475 u100 100),(R (R Z7727 u44 44) u108 108),(R u90 Z482 90)⟩,⟨(R (R Z1603 u93 93) u96 96),(R (R Z5192 u20 20) u84 84),(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨(R u121 Z2535 121),(R Z5637 u96 96),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3451,(R (R Z6897 u44 44) u108 108),Z3451,Z3451⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4756 u20 20) u84 84) u100 100),(R (R Z7844 u44 44) u108 108),(R u7 Z714 7)⟩,⟨Z1830,(R Z5275 u86 86),Z1830,Z1830⟩,⟨Z2693,(R Z5706 u100 100),Z2693,Z2693⟩,⟨Z3722,Z7051,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4010,Z7344,(R u65 Z34 65)⟩,⟨(R (R Z1073 u86 86) u93 93),(R (R (R (R Z5061 u20 20) u84 84) u86 86) u100 100),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R Z2081 u100 100),Z5494,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2888,Z5852,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z327 71),(R Z4236 u86 86),Z7572,(R u71 Z327 71)⟩,⟨Z1341,(R (R Z5143 u20 20) u84 84),Z1341,Z1341⟩,⟨Z2404,(R Z5574 u93 93),Z2404,Z2404⟩,⟨(R u62 Z3188 62),Z6764,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨Z538,Z4544,(R Z7752 u28 28),Z538⟩,⟨(R u65 Z1701 65),(R (R Z5224 u86 86) u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2581,(R Z5657 u100 100),Z2581,Z2581⟩,⟨Z3524,Z6934,Z3524,Z3524⟩⟩,⟨⟨Z754,(R Z4775 u86 86),Z754,Z754⟩,⟨Z1911,(R Z5294 u86 86),Z1911,Z1911⟩,⟨Z2735,Z5741,Z2735,Z2735⟩,⟨Z3778,(R (R Z7078 u44 44) u108 108),Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4132 u20 20) u84 84),(R (R Z7430 u44 44) u108 108),Z87⟩,⟨(R u7 Z1141 7),(R (R Z5092 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2126 121),(R (R Z5515 u93 93) u96 96),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z2928 u118 118) u128 128),Z6043,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z361 71),Z4360,(R (R Z7627 u44 44) u108 108),(R u71 Z361 71)⟩,⟨Z1384,(R (R Z5159 u20 20) u84 84),Z1384,Z1384⟩,⟨Z2437,(R (R Z5590 u96 96) u100 100),Z2437,Z2437⟩,⟨Z3319,(R (R Z6835 u44 44) u108 108),Z3319,Z3319⟩⟩,⟨⟨Z578,Z4638,Z7779,Z578⟩,⟨Z1746,(R (R Z5241 u86 86) u96 96),Z1746,Z1746⟩,⟨Z2623,(R Z5673 u100 100),Z2623,Z2623⟩,⟨Z3595,Z6976,Z3595,Z3595⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z4822 u93 93),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1951,(R Z5312 u86 86),Z1951,Z1951⟩,⟨(R u62 Z2777 62),Z5775,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3828,Z7145,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z4164 u20 20) u84 84),Z7466,(R Z189 u100 100)⟩,⟨Z1177,(R (R (R Z5110 u20 20) u84 84) u93 93),Z1177,Z1177⟩,⟨Z2209,(R Z5532 u93 93),Z2209,Z2209⟩,⟨(R u121 Z2961 121),Z6413,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4416 u93 93),Z7680,(R u65 Z422 65)⟩,⟨(R Z1472 u30 30),(R (R Z5176 u20 20) u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z5613 u96 96),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3378,Z6858,Z3378,Z3378⟩⟩,⟨⟨Z638,Z4708,(R (R Z7808 u44 44) u108 108),Z638⟩,⟨Z1788,(R Z5258 u86 86),Z1788,Z1788⟩,⟨(R Z2660 u123 123),(R Z5690 u100 100),(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3649,Z7006,Z3649,Z3649⟩⟩,⟨⟨Z859,(R Z4848 u100 100),Z859,Z859⟩,⟨(R u7 Z1995 7),(R Z5437 u96 96),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2840,Z5792,Z2840,Z2840⟩,⟨Z3863,(R (R Z7211 u44 44) u108 108),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3939,Z7294,(R u65 Z21 65)⟩,⟨(R Z968 u84 84),Z4888,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2048,Z5471,Z2048,Z2048⟩,⟨Z2868,Z5830,Z2868,Z2868⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z4200 u86 86) u93 93),Z7520,(R (R Z298 u78 78) u86 86)⟩,⟨(R u121 Z1277 121),(R (R (R Z5130 u20 20) u84 84) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2332,(R Z5559 u93 93),Z2332,Z2332⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6732,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z499,(R Z4496 u100 100),(R Z7734 u28 28),Z499⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5211 u86 86),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2544 121),(R Z5642 u96 96),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3458,Z6905,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4760 u20 20) u84 84),(R (R Z7851 u44 44) u108 108),(R u7 Z723 7)⟩,⟨(R Z1839 u44 44),(R Z5279 u86 86),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R Z2713 u100 100),Z5714,(R Z2713 u100 100),(R Z2713 u100 100)⟩,⟨Z3738,Z7059,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4020,(R Z7360 u28 28),(R u1 Z42 1)⟩,⟨Z1079,(R (R (R Z5065 u20 20) u84 84) u86 86),Z1079,Z1079⟩,⟨(R u57 Z2089 57),Z5500,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2897,Z5860,Z2897,Z2897⟩⟩,⟨⟨(R u71 Z331 71),(R Z4241 u86 86),(R Z7591 u28 28),(R u71 Z331 71)⟩,⟨(R Z1363 u28 28),(R (R Z5147 u20 20) u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2413,(R Z5578 u93 93),Z2413,Z2413⟩,⟨(R Z3232 u64 64),Z6786,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z544,Z4568,(R Z7758 u28 28),Z544⟩,⟨Z1714,(R (R Z5229 u86 86) u93 93),Z1714,Z1714⟩,⟨Z2589,(R Z5661 u100 100),Z2589,Z2589⟩,⟨Z3545,Z6939,Z3545,Z3545⟩⟩,⟨⟨(R u14 Z771 14),(R Z4781 u86 86),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1921,(R Z5299 u86 86),Z1921,Z1921⟩,⟨Z2744,Z5747,Z2744,Z2744⟩,⟨Z3786,Z7107,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4139 u20 20) u84 84) u96 96),(R Z7444 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5098 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2157 u44 44) u46 46),(R (R Z5519 u93 93) u96 96),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u57 Z2936 57),Z6073,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4380 u93 93),Z7634,(R u71 Z365 71)⟩,⟨(R Z1392 u123 123),(R (R Z5163 u20 20) u84 84),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2441,(R (R Z5594 u96 96) u100 100),Z2441,Z2441⟩,⟨Z3333,(R Z6843 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z586,Z4660,(R (R Z7787 u44 44) u108 108),Z586⟩,⟨Z1758,(R (R Z5245 u86 86) u96 96),Z1758,Z1758⟩,⟨Z2637,(R Z5677 u100 100),Z2637,Z2637⟩,⟨Z3613,Z6983,Z3613,Z3613⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4826 u96 96) u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5422 u93 93),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u62 Z2786 62),Z5779,(R u62 Z2786 62),(R u62 Z2786 62)⟩,⟨Z3832,(R (R Z7163 u44 44) u108 108),Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4170 u20 20) u84 84),Z7472,Z194⟩,⟨Z1197,(R (R (R Z5114 u20 20) u84 84) u93 93),Z1197,Z1197⟩,⟨Z2226,(R Z5539 u93 93),Z2226,Z2226⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6527,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4438 u96 96),(R Z7689 u28 28),(R u65 Z430 65)⟩,⟨Z1557,(R (R Z5180 u20 20) u84 84),Z1557,Z1557⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z5620 u96 96),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3386,(R (R Z6865 u44 44) u108 108),Z3386,Z3386⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z4719,(R (R Z7814 u44 44) u108 108),(R (R Z650 u78 78) u93 93)⟩,⟨Z1808,(R Z5262 u86 86),Z1808,Z1808⟩,⟨(R Z2665 u123 123),(R Z5694 u100 100),(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3675,Z7014,Z3675,Z3675⟩⟩,⟨⟨(R Z887 u20 20),Z4857,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u71 Z2010 71),(R Z5443 u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2850,Z5802,Z2850,Z2850⟩,⟨Z3873,Z7236,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3978 u20 20) u84 84),Z7299,(R u65 Z26 65)⟩,⟨Z1038,Z4896,Z1038,Z1038⟩,⟨Z2064,Z5477,Z2064,Z2064⟩,⟨Z2874,Z5835,Z2874,Z2874⟩⟩,⟨⟨(R u71 Z318 71),(R Z4216 u86 86),Z7532,(R u71 Z318 71)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R (R (R Z5134 u20 20) u84 84) u100 100),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5563 u93 93),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128),(R (R Z6744 u44 44) u108 108),(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128),(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z515,(R Z4504 u100 100),(R Z7738 u28 28),Z515⟩,⟨(R u1 Z1663 1),(R Z5215 u86 86),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2551 121),(R Z5646 u96 96),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3498,Z6919,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4764 u20 20) u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1879,(R Z5284 u86 86),Z1879,Z1879⟩,⟨(R (R Z2717 u84 84) u100 100),Z5723,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,⟨Z3757,(R (R Z7064 u44 44) u108 108),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4038,Z7368,(R u65 Z64 65)⟩,⟨Z1095,(R (R (R Z5069 u20 20) u84 84) u86 86),Z1095,Z1095⟩,⟨(R u57 Z2100 57),Z5506,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z2904 u64 64),Z5866,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4248 u86 86),(R Z7596 u28 28),(R u7 Z335 7)⟩,⟨Z1369,(R (R Z5151 u20 20) u84 84),Z1369,Z1369⟩,⟨Z2426,(R Z5582 u93 93),Z2426,Z2426⟩,⟨Z3257,Z6794,Z3257,Z3257⟩⟩,⟨⟨Z548,Z4584,(R (R (R Z7764 u28 28) u44 44) u108 108),Z548⟩,⟨Z1726,(R (R Z5233 u86 86) u93 93),Z1726,Z1726⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z5665 u100 100),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3574,Z6945,Z3574,Z3574⟩⟩,⟨⟨Z778,(R Z4800 u96 96),Z778,Z778⟩,⟨Z1928,(R Z5303 u86 86),Z1928,Z1928⟩,⟨Z2761,Z5751,Z2761,Z2761⟩,⟨Z3803,(R Z7128 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4148 u20 20) u84 84),(R (R (R Z7449 u28 28) u44 44) u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1163 71),(R (R (R (R Z5102 u20 20) u84 84) u93 93) u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2171,(R (R Z5524 u93 93) u100 100),Z2171,Z2171⟩,⟨(R u57 Z2940 57),Z6265,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4399 u93 93),(R (R (R Z7648 u28 28) u44 44) u108 108),(R u71 Z369 71)⟩,⟨Z1430,(R (R Z5167 u20 20) u84 84),Z1430,Z1430⟩,⟨Z2448,(R Z5604 u96 96),Z2448,Z2448⟩,⟨Z3341,Z6848,Z3341,Z3341⟩⟩,⟨⟨(R Z595 u108 108),Z4680,(R (R Z7792 u44 44) u108 108),(R Z595 u108 108)⟩,⟨(R Z1762 u100 100),(R (R Z5249 u86 86) u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2643,(R Z5681 u100 100),Z2643,Z2643⟩,⟨Z3617,(R Z6994 u28 28),Z3617,Z3617⟩⟩,⟨⟨(R u65 Z843 65),(R Z4837 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5426 u93 93),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u62 Z2792 62),Z5783,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3840,(R Z7178 u28 28),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4177 u20 20) u84 84),Z7481,(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z5118 u20 20) u84 84) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,⟨(R (R Z2236 u108 108) u123 123),(R Z5544 u93 93),(R (R Z2236 u108 108) u123 123),(R (R Z2236 u108 108) u123 123)⟩,⟨(R u57 Z3020 57),Z6589,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u14 Z447 14),(R Z4452 u96 96),(R Z7695 u28 28),(R u14 Z447 14)⟩,⟨Z1562,(R (R Z5184 u20 20) u84 84),Z1562,Z1562⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z5625 u96 96),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3422,Z6876,Z3422,Z3422⟩⟩,⟨⟨(R u14 Z657 14),Z4726,(R (R Z7823 u44 44) u108 108),(R u14 Z657 14)⟩,⟨(R Z1816 u100 100),(R Z5266 u86 86),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2669,(R Z5698 u100 100),Z2669,Z2669⟩,⟨Z3708,Z7029,Z3708,Z3708⟩⟩,⟨⟨(R (R Z913 u84 84) u86 86),Z4866,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u71 Z2018 71),(R Z5448 u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2854,Z5811,Z2854,Z2854⟩,⟨Z3877,(R Z7252 u28 28),Z3877,Z3877⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3882,(R (R Z7268 u44 44) u108 108),(R u1 Z12 1)⟩,⟨(R Z942 u20 20),Z4876,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2030,(R Z5453 u100 100),Z2030,Z2030⟩,⟨Z2859,Z5819,Z2859,Z2859⟩⟩,⟨⟨Z247,(R (R Z4183 u20 20) u84 84),(R Z7502 u28 28),Z247⟩,⟨Z1235,(R (R (R Z5123 u20 20) u84 84) u96 96),Z1235,Z1235⟩,⟨Z2295,(R Z5549 u93 93),Z2295,Z2295⟩,⟨(R u57 Z3031 57),Z6713,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4468 u96 96),(R (R Z7714 u44 44) u108 108),(R u90 Z476 90)⟩,⟨(R (R Z1600 u93 93) u96 96),(R (R Z5189 u20 20) u84 84),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R u57 Z2512 57),(R Z5634 u96 96),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3430,(R Z6891 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R (R (R u14 Z678 14) u30 30) u46 46),(R (R Z4753 u20 20) u84 84),(R (R Z7837 u44 44) u108 108),(R (R (R u14 Z678 14) u30 30) u46 46)⟩,⟨Z1824,(R Z5272 u86 86),Z1824,Z1824⟩,⟨Z2678,(R Z5703 u100 100),Z2678,Z2678⟩,⟨Z3716,Z7042,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3996 u93 93),Z7332,(R u65 Z31 65)⟩,⟨Z1062,(R (R (R Z5058 u20 20) u84 84) u86 86),Z1062,Z1062⟩,⟨(R Z2077 u100 100),Z5486,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z2882,Z5845,Z2882,Z2882⟩⟩,⟨⟨(R u71 Z324 71),(R Z4231 u86 86),(R (R Z7561 u44 44) u108 108),(R u71 Z324 71)⟩,⟨(R u90 Z1328 90),(R (R Z5139 u20 20) u84 84),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2401,(R Z5570 u93 93),Z2401,Z2401⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z6760 u44 44) u108 108),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z529,Z4532,(R Z7746 u28 28),Z529⟩,⟨(R u65 Z1695 65),(R Z5221 u86 86),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2566,(R Z5653 u100 100),Z2566,Z2566⟩,⟨Z3506,Z6925,Z3506,Z3506⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4772 u86 86) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1903,(R Z5289 u86 86),Z1903,Z1903⟩,⟨Z2723,Z5736,Z2723,Z2723⟩,⟨Z3763,Z7074,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4124 u20 20) u84 84) u86 86),(R (R Z7419 u44 44) u108 108),(R u65 Z69 65)⟩,⟨(R u7 Z1132 7),(R (R (R Z5089 u20 20) u84 84) u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2121 121),(R (R Z5511 u93 93) u96 96),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z2925 u118 118) u128 128),Z5872,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z342 7),Z4340,Z7610,(R u7 Z342 7)⟩,⟨Z1378,(R (R Z5156 u20 20) u84 84),Z1378,Z1378⟩,⟨Z2433,(R (R Z5587 u96 96) u100 100),Z2433,Z2433⟩,⟨(R (R Z3263 u123 123) u125 125),(R (R Z6814 u44 44) u108 108),(R (R Z3263 u123 123) u125 125),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨Z574,Z4628,Z7774,Z574⟩,⟨Z1735,(R (R Z5238 u86 86) u96 96),Z1735,Z1735⟩,⟨Z2613,(R Z5670 u100 100),Z2613,Z2613⟩,⟨Z3591,(R Z6972 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R (R Z4814 u93 93) u100 100),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R Z1948 u46 46),(R Z5309 u86 86),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R Z2770 u118 118) u125 125),Z5766,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z3825,(R (R Z7141 u44 44) u108 108),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4161 u20 20) u84 84),Z7458,(R Z164 u20 20)⟩,⟨(R u71 Z1172 71),(R (R (R Z5107 u20 20) u84 84) u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R Z5529 u93 93) u100 100),(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,⟨(R u57 Z2946 57),Z6329,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4410 u93 93),Z7665,(R u65 Z415 65)⟩,⟨(R Z1469 u30 30),(R (R Z5172 u20 20) u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2453,(R Z5609 u96 96),Z2453,Z2453⟩,⟨Z3372,Z6854,Z3372,Z3372⟩⟩,⟨⟨(R u14 Z609 14),Z4700,Z7801,(R u14 Z609 14)⟩,⟨Z1770,(R (R Z5254 u86 86) u100 100),Z1770,Z1770⟩,⟨Z2652,(R Z5686 u100 100),Z2652,Z2652⟩,⟨Z3642,Z7002,Z3642,Z3642⟩⟩,⟨⟨(R u65 Z853 65),(R Z4844 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1990 7),(R Z5433 u96 96),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2830,Z5788,Z2830,Z2830⟩,⟨Z3860,Z7203,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3886,(R (R Z7287 u44 44) u108 108),(R u1 Z18 1)⟩,⟨(R Z964 u84 84),Z4885,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2044,Z5465,Z2044,Z2044⟩,⟨Z2864,Z5826,Z2864,Z2864⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z4188 u20 20) u84 84),Z7510,(R (R Z294 u78 78) u86 86)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R (R Z5127 u20 20) u84 84) u100 100),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2318 u46 46),(R Z5556 u93 93),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3071,Z6719,Z3071,Z3071⟩⟩,⟨⟨(R u90 Z486 90),(R Z4476 u100 100),(R (R Z7728 u44 44) u108 108),(R u90 Z486 90)⟩,⟨(R Z1604 u96 96),(R (R Z5208 u86 86) u93 93),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u121 Z2538 121),(R Z5639 u96 96),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3452,Z6901,Z3452,Z3452⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4757 u20 20) u84 84),(R (R Z7845 u44 44) u108 108),(R u7 Z716 7)⟩,⟨Z1831,(R Z5276 u86 86),Z1831,Z1831⟩,⟨Z2694,(R Z5707 u100 100),Z2694,Z2694⟩,⟨Z3733,Z7055,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4012,Z7351,(R u1 Z37 1)⟩,⟨(R (R Z1074 u86 86) u93 93),(R (R (R Z5062 u20 20) u84 84) u86 86),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R Z2082 u100 100),Z5496,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z2890,Z5855,Z2890,Z2890⟩⟩,⟨⟨(R u71 Z328 71),(R Z4237 u86 86),Z7586,(R u71 Z328 71)⟩,⟨Z1355,(R (R Z5144 u20 20) u84 84),Z1355,Z1355⟩,⟨Z2405,(R Z5575 u93 93),Z2405,Z2405⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R Z6775 u44 44) u108 108),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨Z540,Z4548,(R Z7753 u28 28),Z540⟩,⟨(R u65 Z1703 65),(R (R Z5225 u86 86) u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2582,(R Z5658 u100 100),Z2582,Z2582⟩,⟨Z3527,(R Z6936 u28 28),Z3527,Z3527⟩⟩,⟨⟨Z758,(R Z4777 u86 86),Z758,Z758⟩,⟨Z1914,(R Z5295 u86 86),Z1914,Z1914⟩,⟨Z2740,Z5742,Z2740,Z2740⟩,⟨Z3780,Z7080,Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z4135 u20 20) u84 84) u93 93),Z7438,Z88⟩,⟨(R u7 Z1143 7),(R (R Z5094 u20 20) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2128 121),(R (R Z5516 u93 93) u96 96),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z2930 u118 118) u128 128),Z6057,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z362 71),Z4364,(R (R Z7628 u44 44) u108 108),(R u71 Z362 71)⟩,⟨(R Z1389 u123 123),(R (R Z5160 u20 20) u84 84),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2438,(R (R Z5591 u96 96) u100 100),Z2438,Z2438⟩,⟨Z3321,(R Z6839 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z580,Z4644,Z7780,Z580⟩,⟨Z1755,(R (R Z5242 u86 86) u96 96),Z1755,Z1755⟩,⟨Z2630,(R Z5674 u100 100),Z2630,Z2630⟩,⟨Z3596,(R (R Z6978 u44 44) u108 108),Z3596,Z3596⟩⟩,⟨⟨(R u1 Z814 1),(R Z4823 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1954,(R (R Z5419 u93 93) u100 100),Z1954,Z1954⟩,⟨(R u62 Z2780 62),Z5776,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3829,(R (R Z7148 u44 44) u108 108),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4165 u20 20) u84 84),Z7469,(R (R Z190 u84 84) u100 100)⟩,⟨Z1182,(R (R (R Z5111 u20 20) u84 84) u93 93),Z1182,Z1182⟩,⟨(R Z2210 u44 44),(R Z5534 u93 93),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u121 Z2962 121),(R Z6493 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4420 u93 93),(R (R Z7683 u44 44) u108 108),(R u65 Z424 65)⟩,⟨Z1553,(R (R Z5177 u20 20) u84 84),Z1553,Z1553⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z5615 u96 96),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3382,(R (R Z6859 u44 44) u108 108),Z3382,Z3382⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4710,Z7810,(R (R Z646 u78 78) u93 93)⟩,⟨Z1790,(R Z5259 u86 86),Z1790,Z1790⟩,⟨(R Z2661 u123 123),(R Z5691 u100 100),(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3651,Z7007,Z3651,Z3651⟩⟩,⟨⟨Z864,Z4852,Z864,Z864⟩,⟨(R u7 Z1996 7),(R Z5438 u96 96),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2842,Z5793,Z2842,Z2842⟩,⟨Z3864,(R (R Z7223 u44 44) u108 108),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3955,Z7295,(R u65 Z22 65)⟩,⟨Z969,Z4891,Z969,Z969⟩,⟨Z2053,Z5472,Z2053,Z2053⟩,⟨Z2869,Z5832,Z2869,Z2869⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4204 u86 86) u96 96),(R (R (R Z7527 u28 28) u44 44) u108 108),(R u7 Z309 7)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R (R (R Z5131 u20 20) u84 84) u100 100),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨Z2334,(R Z5560 u93 93),Z2334,Z2334⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z6733,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z503,(R Z4500 u100 100),(R Z7735 u28 28),Z503⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5212 u86 86),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),(R Z5643 u96 96),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3479,Z6906,Z3479,Z3479⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4761 u20 20) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1871,(R Z5281 u86 86),Z1871,Z1871⟩,⟨(R Z2714 u84 84),Z5715,(R Z2714 u84 84),(R Z2714 u84 84)⟩,⟨Z3739,Z7060,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4022,Z7363,(R u1 Z43 1)⟩,⟨Z1080,(R (R (R Z5066 u20 20) u84 84) u86 86),Z1080,Z1080⟩,⟨(R u57 Z2091 57),Z5501,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z2899 u64 64),Z5862,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4242 u86 86),(R Z7592 u28 28),(R u71 Z332 71)⟩,⟨(R Z1364 u28 28),(R (R Z5148 u20 20) u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2415,(R Z5579 u93 93),Z2415,Z2415⟩,⟨(R Z3233 u64 64),Z6788,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z545,Z4572,(R (R (R Z7759 u28 28) u44 44) u108 108),Z545⟩,⟨Z1718,(R (R Z5230 u86 86) u93 93),Z1718,Z1718⟩,⟨Z2590,(R Z5662 u100 100),Z2590,Z2590⟩,⟨Z3546,Z6940,Z3546,Z3546⟩⟩,⟨⟨(R u14 Z772 14),(R Z4782 u86 86),(R u14 Z772 14),(R u14 Z772 14)⟩,⟨Z1922,(R Z5300 u86 86),Z1922,Z1922⟩,⟨Z2745,Z5748,Z2745,Z2745⟩,⟨Z3789,Z7111,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4140 u20 20) u84 84) u96 96),(R Z7445 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1149 7),(R (R Z5099 u20 20) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2159 u44 44) u46 46),(R (R Z5521 u93 93) u100 100),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u57 Z2937 57),Z6095,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4390 u93 93),Z7637,(R u71 Z366 71)⟩,⟨(R Z1393 u123 123),(R (R Z5164 u20 20) u84 84),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2443,(R (R Z5595 u96 96) u100 100),Z2443,Z2443⟩,⟨Z3335,(R (R (R Z6844 u28 28) u44 44) u108 108),Z3335,Z3335⟩⟩,⟨⟨Z589,Z4664,Z7788,Z589⟩,⟨(R Z1759 u100 100),(R (R Z5246 u86 86) u96 96),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2638,(R Z5678 u100 100),Z2638,Z2638⟩,⟨Z3614,(R (R Z6988 u44 44) u108 108),Z3614,Z3614⟩⟩,⟨⟨(R u1 Z827 1),(R Z4832 u96 96),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1973 u118 118),(R Z5423 u93 93),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u62 Z2787 62),Z5780,(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z3833,(R (R Z7167 u44 44) u108 108),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4171 u20 20) u84 84),Z7473,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1202,(R (R (R (R Z5115 u20 20) u84 84) u96 96) u100 100),Z1202,Z1202⟩,⟨Z2228,(R Z5540 u93 93),Z2228,Z2228⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6535 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4440 u96 96),(R Z7690 u28 28),(R u65 Z431 65)⟩,⟨Z1558,(R (R Z5181 u20 20) u84 84),Z1558,Z1558⟩,⟨Z2489,(R Z5621 u96 96),Z2489,Z2489⟩,⟨Z3388,Z6867,Z3388,Z3388⟩⟩,⟨⟨(R Z651 u93 93),Z4720,Z7815,(R Z651 u93 93)⟩,⟨(R Z1813 u100 100),(R Z5263 u86 86),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2666,(R Z5695 u100 100),Z2666,Z2666⟩,⟨Z3677,(R (R Z7018 u44 44) u108 108),Z3677,Z3677⟩⟩,⟨⟨(R (R Z888 u20 20) u26 26),Z4858,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u71 Z2012 71),(R Z5445 u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2851,Z5805,Z2851,Z2851⟩,⟨Z3874,(R (R Z7244 u44 44) u108 108),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3979 u20 20) u84 84),Z7300,(R u65 Z27 65)⟩,⟨Z1041,Z4898,Z1041,Z1041⟩,⟨Z2070,Z5479,Z2070,Z2070⟩,⟨Z2875,Z5836,Z2875,Z2875⟩⟩,⟨⟨(R u71 Z319 71),(R Z4220 u86 86),(R (R Z7535 u44 44) u108 108),(R u71 Z319 71)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R (R (R Z5135 u20 20) u84 84) u100 100),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5564 u93 93),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨(R (R (R Z3121 u108 108) u122 122) u123 123),Z6746,(R (R (R Z3121 u108 108) u122 122) u123 123),(R (R (R Z3121 u108 108) u122 122) u123 123)⟩⟩,⟨⟨Z518,(R Z4508 u100 100),(R Z7739 u28 28),Z518⟩,⟨(R u1 Z1672 1),(R Z5216 u86 86),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2556,(R Z5647 u96 96),Z2556,Z2556⟩,⟨Z3500,Z6920,Z3500,Z3500⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4765 u20 20) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1898,(R Z5285 u86 86),Z1898,Z1898⟩,⟨(R (R Z2718 u84 84) u100 100),Z5724,(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩,⟨Z3758,Z7070,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4042,Z7375,(R u65 Z65 65)⟩,⟨(R Z1098 u30 30),(R (R (R Z5070 u20 20) u84 84) u86 86),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 Z2112 121),Z5507,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2910,Z5868,Z2910,Z2910⟩⟩,⟨⟨(R u7 Z336 7),(R Z4251 u86 86),Z7598,(R u7 Z336 7)⟩,⟨Z1370,(R (R Z5152 u20 20) u84 84),Z1370,Z1370⟩,⟨Z2428,(R Z5583 u93 93),Z2428,Z2428⟩,⟨(R (R (R Z3258 u123 123) u125 125) u128 128),Z6795,(R (R (R Z3258 u123 123) u125 125) u128 128),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩⟩,⟨⟨Z551,Z4594,(R (R (R Z7765 u28 28) u44 44) u108 108),Z551⟩,⟨Z1727,(R (R Z5234 u86 86) u93 93),Z1727,Z1727⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z5666 u100 100),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3575,Z6950,Z3575,Z3575⟩⟩,⟨⟨Z791,(R Z4801 u100 100),Z791,Z791⟩,⟨Z1934,(R Z5304 u86 86),Z1934,Z1934⟩,⟨Z2764,Z5752,Z2764,Z2764⟩,⟨Z3805,(R Z7132 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4150 u20 20) u84 84),(R Z7451 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1165 71),(R (R (R (R Z5103 u20 20) u84 84) u93 93) u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R Z5525 u93 93) u100 100),(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,⟨(R u57 Z2941 57),Z6305,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4400 u93 93),(R Z7650 u28 28),(R u71 Z370 71)⟩,⟨(R u90 Z1436 90),(R (R Z5168 u20 20) u84 84),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2449,(R Z5605 u96 96),Z2449,Z2449⟩,⟨Z3351,Z6849,Z3351,Z3351⟩⟩,⟨⟨(R Z596 u108 108),Z4684,(R (R Z7793 u44 44) u108 108),(R Z596 u108 108)⟩,⟨Z1763,(R (R Z5250 u86 86) u100 100),Z1763,Z1763⟩,⟨Z2645,(R Z5682 u100 100),Z2645,Z2645⟩,⟨Z3618,(R Z6996 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R u65 Z845 65),(R Z4838 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1981 7),(R Z5428 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2825,Z5784,Z2825,Z2825⟩,⟨Z3841,Z7191,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4179 u20 20) u84 84),Z7482,(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1231 u84 84) u86 86),(R (R (R Z5119 u20 20) u84 84) u96 96),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨(R (R Z2238 u108 108) u123 123),(R Z5545 u93 93),(R (R Z2238 u108 108) u123 123),(R (R Z2238 u108 108) u123 123)⟩,⟨(R u57 Z3021 57),Z6593,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u14 Z453 14),(R Z4456 u96 96),Z7697,(R u14 Z453 14)⟩,⟨Z1566,(R (R Z5185 u20 20) u84 84),Z1566,Z1566⟩,⟨(R (R Z2505 u108 108) u128 128),(R Z5626 u96 96),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3424,(R (R Z6878 u44 44) u108 108),Z3424,Z3424⟩⟩,⟨⟨(R u14 Z663 14),Z4727,Z7825,(R u14 Z663 14)⟩,⟨Z1817,(R Z5267 u86 86),Z1817,Z1817⟩,⟨Z2671,(R Z5699 u100 100),Z2671,Z2671⟩,⟨Z3710,(R (R Z7031 u44 44) u108 108),Z3710,Z3710⟩⟩,⟨⟨Z928,Z4868,Z928,Z928⟩,⟨(R u71 Z2019 71),(R Z5449 u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2855,Z5812,Z2855,Z2855⟩,⟨Z3878,(R (R (R Z7253 u28 28) u44 44) u108 108),Z3878,Z3878⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39306 ok39306)
