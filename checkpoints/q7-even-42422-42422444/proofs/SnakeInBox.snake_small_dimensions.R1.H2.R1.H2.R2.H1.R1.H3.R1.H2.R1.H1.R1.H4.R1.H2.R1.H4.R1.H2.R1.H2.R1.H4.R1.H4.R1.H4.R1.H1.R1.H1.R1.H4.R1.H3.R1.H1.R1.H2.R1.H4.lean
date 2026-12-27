import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s35585 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3383707) (lf 57349) (lf 57349)) (node (lf 14966579355) (lf 7822338316140471222316) (lf 14966579355) (lf 14966579355)) (node (lf 13356277955) (lf 117655798153302) (lf 13356277955) (lf 13356277955)) (node (lf 1153045214564942032) (lf 101165002588180) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 10268844169) (lf 100064618856502) (lf 10268844169) (lf 10268844169)) (node (lf 819750800901554310) (lf 7896125296833490157620) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535388921925) (lf 1103489670912180246) (lf 44535388921925) (lf 44535388921925)) (node (lf 1859795) (lf 7453367399271520305184) (lf 1859795) (lf 1859795))) (node (node (lf 1543675923) (lf 7517028363) (lf 1543675923) (lf 1543675923)) (node (lf 11879702699) (lf 954863183272247350) (lf 11879702699) (lf 11879702699)) (node (lf 14430150867) (lf 134703463465030) (lf 14430150867) (lf 14430150867)) (node (lf 3326223) (lf 909834889216999492) (lf 3326223) (lf 3326223))) (node (node (lf 48929945346057) (lf 8265105198911463276568) (lf 48929945346057) (lf 48929945346057)) (node (lf 135802505322647) (lf 1008926169741606976) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610379350219) (lf 101164197281800) (lf 122610379350219) (lf 122610379350219)) (lf 3342663))) (node (node (node (lf 1597573) (lf 1008889888475185176) (lf 1597573) (lf 1597573)) (node (lf 123705863954585) (lf 981879283478380588) (lf 123705863954585) (lf 123705863954585)) (node (lf 13758931139) (lf 8456700006) (lf 13758931139) (lf 13758931139)) (node (lf 195719848296484) (lf 7453232285785140805654) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 13758472325) (lf 119855827861568) (lf 13758472325) (lf 13758472325)) (node (lf 1450121) (lf 8265105214304626065460) (lf 1450121) (lf 1450121)) (node (lf 130305886822541) (lf 1103486373048336416) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986667575) (lf 7453340379872779288612) (lf 7986667575) (lf 7986667575))) (node (node (lf 29138736029701) (lf 774702707247513624) (lf 29138736029701) (lf 29138736029701)) (node (lf 11215908654132681342992) (lf 102262098100282) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1531270608053633044) (lf 1103503967650562116) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3277083) (lf 909831584239665214) (lf 3277083) (lf 3277083))) (node (node (lf 720660063086346376) (lf 83571340247064) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 105015911276715) (lf 8456552512) (lf 105015911276715) (lf 105015911276715)) (node (lf 1843421) (lf 6051198665889813790732) (lf 1843421) (lf 1843421)) (lf 3178841))) (node (node (node (lf 2483200005) (lf 837768495797583924) (lf 2483200005) (lf 2483200005)) (node (lf 11476983971) (lf 819754092523339828) (lf 11476983971) (lf 11476983971)) (node (lf 12027736550504854511622) (lf 134699301928968) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 130857051963562) (lf 7674755344256643710998) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1433745) (lf 963886877550231636) (lf 1433745) (lf 1433745)) (node (lf 1417261) (lf 98963563511860) (lf 1417261) (lf 1417261)) (node (lf 14027448523) (lf 134701180977188) (lf 14027448523) (lf 14027448523)) (node (lf 1720444884563640382) (lf 855775194571587622) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14295408773) (lf 819738701776470040) (lf 14295408773) (lf 14295408773)) (node (lf 12282388643) (lf 102261427306554) (lf 12282388643) (lf 12282388643)) (node (lf 122609976631447) (lf 6051162634893771505672) (lf 122609976631447) (lf 122609976631447)) (lf 3326247)) (node (node (lf 120409073901723) (lf 810742498980167724) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738356244535) (lf 8265105231896812109908) (lf 35738356244535) (lf 35738356244535)) (node (lf 105785658228184424664121374) (lf 720652912099065868) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3408225))) (node (node (node (lf 188423) (lf 98965107114036) (lf 188423) (lf 188423)) (node (lf 99517413499043) (lf 837768493448773684) (lf 99517413499043) (lf 99517413499043)) (node (lf 114362498449544) (lf 1103464382010146836) (lf 114362498449544) (lf 114362498449544)) (node (lf 202317723713584) (lf 7674755346455666966554) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 5435957257) (lf 117656804851798) (lf 5435957257) (lf 5435957257)) (node (lf 792728653582860428) (lf 837769593765707830) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12396716465226540220432) (lf 1103489672254357546) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 3211529) (lf 855785096081817648) (lf 3211529) (lf 3211529))) (node (node (lf 100615985504407) (lf 83569729339416) (lf 100615985504407) (lf 100615985504407)) (node (lf 34638307680295) (lf 112157702848576) (lf 34638307680295) (lf 34638307680295)) (node (lf 53332287348761) (lf 7453178234893030866952) (lf 53332287348761) (lf 53332287348761)) (lf 3211583)) (node (node (lf 2214846491) (lf 8264979109117012951084) (lf 2214846491) (lf 2214846491)) (node (lf 105015844192430) (lf 116556689096788) (lf 105015844192430) (lf 105015844192430)) (node (lf 1843297) (lf 7453376395475658784780) (lf 1843297) (lf 1843297)) (lf 3457393)))) (node (node (node (node (lf 548869) (lf 3506559) (lf 548869) (lf 548869)) (node (lf 1318945) (lf 918828890037256236) (lf 1318945) (lf 1318945)) (node (lf 13624729795) (lf 119855223963738) (lf 13624729795) (lf 13624729795)) (node (lf 1153045214430625952) (lf 7674755343157132083220) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 221195) (lf 963872583899070522) (lf 221195) (lf 221195)) (node (lf 1450151) (lf 918833287546896436) (lf 1450151) (lf 1450151)) (node (lf 1495239061920104516) (lf 1103473178505953306) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2007253) (lf 7674755349754201849888) (lf 2007253) (lf 2007253))) (node (node (lf 10403094675) (lf 9060679792) (lf 10403094675) (lf 10403094675)) (node (lf 11745452199) (lf 963870383869182006) (lf 11745452199) (lf 11745452199)) (node (lf 14698602707) (lf 134705074077790) (lf 14698602707) (lf 14698602707)) (node (lf 3277077) (lf 108863999901766) (lf 3277077) (lf 3277077))) (node (node (lf 48930482233353) (lf 963853891194765336) (lf 48930482233353) (lf 48930482233353)) (node (lf 9076626847213796245654) (lf 119854821228608) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 120410684874907) (lf 7453376393276635529224) (lf 120410684874907) (lf 120410684874907)) (lf 3391821))) (node (node (node (lf 1335443) (lf 83571944325144) (lf 1335443) (lf 1335443)) (node (lf 123705863905425) (lf 981879285223211052) (lf 123705863905425) (lf 123705863905425)) (node (lf 13758931077) (lf 1103466580228128776) (lf 13758931077) (lf 13758931077)) (node (lf 13208400242012121219110) (lf 7453277321781414592534) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 139275) (lf 123151745286155) (lf 139275) (lf 139275)) (node (lf 10994466657705893576714) (lf 8265123228703135580212) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8707854109071898083468) (lf 1103496268653133856) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 25233924214) (lf 7453250308979743342630) (lf 25233924214) (lf 25233924214))) (node (node (lf 83418980840614172431630340) (lf 7822230218754297856024) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11216124835161333661712) (lf 8043699252721969889338) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1098999269653364884) (lf 134703462678598) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3211553) (lf 999907975236354118) (lf 3211553) (lf 3211553))) (node (node (lf 1269787) (lf 83571340410904) (lf 1269787) (lf 1269787)) (node (lf 104466155454634) (lf 8043735291414593568844) (lf 104466155454634) (lf 104466155454634)) (node (lf 1826911) (lf 828743704692031500) (lf 1826911) (lf 1826911)) (lf 3359067))) (node (node (node (lf 10000343173) (lf 918833285130780683) (lf 10000343173) (lf 10000343173)) (node (lf 15235113123) (lf 8264961099116549947444) (lf 15235113123) (lf 15235113123)) (node (lf 14430101703) (lf 1103469879031496716) (lf 14430101703) (lf 14430101703)) (node (lf 1957999) (lf 999881586957287446) (lf 1957999) (lf 1957999))) (node (node (lf 1695879) (lf 116555078336523) (lf 1695879) (lf 1695879)) (node (lf 3020251173) (lf 98964100399156) (lf 3020251173) (lf 3020251173)) (node (lf 13893198023) (lf 1103478676869480486) (lf 13893198023) (lf 13893198023)) (node (lf 3187075) (lf 8781559997477323096102) (lf 3187075) (lf 3187075))) (node (node (lf 30238650343447) (lf 819738703521300504) (lf 30238650343447) (lf 30238650343447)) (node (lf 6863008549520194945170) (lf 102262098411578) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135804653068439) (lf 630578720528236552) (lf 135804653068439) (lf 135804653068439)) (lf 3260715)) (node (node (lf 10403094669) (lf 7527091331768779194412) (lf 10403094669) (lf 10403094669)) (node (lf 69823350956079) (lf 963886876543598676) (lf 69823350956079) (lf 69823350956079)) (node (lf 123710025195727) (lf 7453232280287582666764) (lf 123710025195727) (lf 123710025195727)) (lf 3375461))) (node (node (node (lf 1237127) (lf 837769595309211702) (lf 1237127) (lf 1237127)) (node (lf 99517413499013) (lf 837768495193604148) (lf 99517413499013) (lf 99517413499013)) (node (lf 12175202411205714526218) (lf 1103478675661520916) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 974899) (lf 738678305724858400) (lf 974899) (lf 974899))) (node (node (lf 9731940489) (lf 119855828107354) (lf 9731940489) (lf 9731940489)) (node (lf 1062946280693858444) (lf 963870381587300406) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15101206735) (lf 1103503965905731626) (lf 15101206735) (lf 15101206735)) (node (lf 3326217) (lf 855780692129726512) (lf 3326217) (lf 3326217))) (node (node (lf 118209782210711) (lf 918817893713018904) (lf 118209782210711) (lf 118209782210711)) (node (lf 11437512780695877238806) (lf 981901273039798336) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526426865689) (lf 720650713075810312) (lf 66526426865689) (lf 66526426865689)) (lf 3522881)) (node (node (lf 2080595991) (lf 837764096744439852) (lf 2080595991) (lf 2080595991)) (node (lf 860289795624386718) (lf 981902373356781654) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 53332287299617) (lf 675621313871790100) (lf 53332287299617) (lf 53332287299617)) (lf 3252619)))) (node (node (node (node (lf 548875) (lf 810731504870522904) (lf 548875) (lf 548875)) (node (lf 53330676293657) (lf 954857685714108460) (lf 53330676293657) (lf 53330676293657)) (node (lf 15235375299) (lf 123153356193888) (lf 15235375299) (lf 15235375299)) (node (lf 6913024035) (lf 999880487445659668) (lf 6913024035) (lf 6913024035))) (node (node (lf 9887652990688889487364) (lf 102261426962443) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12416589989) (lf 8043735278220454035508) (lf 12416589989) (lf 12416589989)) (node (lf 114912724082885) (lf 1103489671180615706) (lf 114912724082885) (lf 114912724082885)) (node (lf 8121147495) (lf 828753601907441700) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013723795) (lf 774702703086764056) (lf 12013723795) (lf 12013723795)) (node (lf 16040452263) (lf 100064014827574) (lf 16040452263) (lf 16040452263)) (node (lf 14698569875) (lf 1103492972131467326) (lf 14698569875) (lf 14698569875)) (node (lf 3227927) (lf 1071967774337515594) (lf 3227927) (lf 3227927))) (node (node (lf 101715094462613) (lf 1008889886126374936) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107974297) (lf 123153356161088) (lf 101717107974297) (lf 101717107974297)) (node (lf 990912328639266970) (lf 909801897425715208) (lf 990912328639266970) (lf 990912328639266970)) (lf 3244369))) (node (node (node (lf 1089541) (lf 94562295316491) (lf 1089541) (lf 1089541)) (node (lf 2885984291) (lf 94565517000748) (lf 2885984291) (lf 2885984291)) (node (lf 1630279) (lf 1103475376321282056) (lf 1630279) (lf 1630279)) (node (lf 16040878283) (lf 101165136805910) (lf 16040878283) (lf 16040878283))) (node (node (lf 253963) (lf 7516717067) (lf 253963) (lf 253963)) (node (lf 11745468587) (lf 981883682867068980) (lf 11745468587) (lf 11745468587)) (node (lf 6376005711) (lf 1103475378200330276) (lf 6376005711) (lf 6376005711)) (node (lf 2105581) (lf 882806693175001126) (lf 2105581) (lf 2105581))) (node (node (lf 12147925139) (lf 810731502655930392) (lf 12147925139) (lf 12147925139)) (node (lf 1466419) (lf 918836587021303866) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 134703731114058) (lf 1761367) (lf 1761367)) (lf 3195173)) (node (node (lf 10404369013426299748362) (lf 7527082324569524437036) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 855786745484361882) (lf 963882477154910284) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 69825498701911) (lf 7453151215494289850380) (lf 69825498701911) (lf 69825498701911)) (lf 3490139))) (node (node (node (lf 11074117765) (lf 963869282075574283) (lf 11074117765) (lf 11074117765)) (node (lf 55528894341157) (lf 819754096281436212) (lf 55528894341157) (lf 55528894341157)) (node (lf 13356277897) (lf 1103478675124649996) (lf 13356277897) (lf 13356277897)) (node (lf 69826572574799) (lf 828753601236353050) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 927837191354318982) (lf 116556286296075) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 26941055082509) (lf 98964503199796) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714439) (lf 1103490771497566246) (lf 16040714439) (lf 16040714439)) (node (lf 3260675) (lf 909828291207708714) (lf 3260675) (lf 3260675))) (node (node (lf 47832447049751) (lf 837753100420202520) (lf 47832447049751) (lf 47832447049751)) (node (lf 1387137825643986964) (lf 102263038017594) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1108007568553951382) (lf 5682272789415183171592) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3244337)) (node (node (lf 14832377997) (lf 8264961094718503436332) (lf 14832377997) (lf 14832377997)) (node (lf 69823216672815) (lf 1008922872280514644) (lf 69823216672815) (lf 69823216672815)) (node (lf 122610245099727) (lf 7674638245168773726220) (lf 122610245099727) (lf 122610245099727)) (lf 3506533))) (node (node (node (lf 9739988966106397196292) (lf 918834384642424843) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 56628540203047) (lf 981883680853590068) (lf 56628540203047) (lf 56628540203047)) (node (lf 13758980291) (lf 134700107235348) (lf 13758980291) (lf 13758980291)) (node (lf 1666396739890462770) (lf 747685504979615776) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10805715081) (lf 123152148201483) (lf 10805715081) (lf 10805715081)) (node (lf 4228259887) (lf 100062403756086) (lf 4228259887) (lf 4228259887)) (node (lf 15101206673) (lf 1103490772168654896) (lf 15101206673) (lf 15101206673)) (node (lf 3260685) (lf 909823887658270768) (lf 3260685) (lf 3260685))) (node (node (lf 7896026205551489900678) (lf 7896161310237346398232) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 105015777091735) (lf 116555749425216) (lf 105015777091735) (lf 105015777091735)) (node (lf 12691900403601495457816) (lf 828753600028393480) (lf 12691900403601495457816) (lf 12691900403601495457816)) (lf 3227973)) (node (node (lf 6375596055) (lf 963864884029161516) (lf 6375596055) (lf 6375596055)) (node (lf 1441187619047604256) (lf 1008923972329013334) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 12986944728738332016672) (lf 720657310145576980) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3449251)))) (node (node (node (node (lf 77978150488493595035746308) (lf 83571943931928) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10625756967207516225552) (lf 954857687458938924) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 55531042086981) (lf 123153356292192) (lf 55531042086981) (lf 55531042086981)) (node (lf 195719848542276) (lf 720658409657204758) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 9887797121270128132100) (lf 116557292929088) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1515685) (lf 954862084565925940) (lf 1515685) (lf 1515685)) (node (lf 130305886871693) (lf 1103472079396962336) (lf 130305886871693) (lf 130305886871693)) (node (lf 8523800663) (lf 7453277329477995986980) (lf 8523800663) (lf 8523800663))) (node (node (lf 7748434236364146507923) (lf 774702705502683160) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62126769446959) (lf 981886979388473402) (lf 62126769446959) (lf 62126769446959)) (node (lf 46734814781461) (lf 1103512763341062206) (lf 46734814781461) (lf 46734814781461)) (node (lf 3408153) (lf 882809986475393086) (lf 3408153) (lf 3408153))) (node (node (lf 88520954912905) (lf 1008889887871205400) (lf 88520954912905) (lf 88520954912905)) (node (lf 1531963) (lf 8053882944) (lf 1531963) (lf 1531963)) (node (lf 14832853197) (lf 999873890375893000) (lf 14832853197) (lf 14832853197)) (lf 3424597))) (node (node (node (lf 4630585349) (lf 94564845453323) (lf 4630585349) (lf 4630585349)) (node (lf 11208532131) (lf 94566456541228) (lf 11208532131) (lf 11208532131)) (node (lf 56630687948871) (lf 1103489669972656136) (lf 56630687948871) (lf 56630687948871)) (node (lf 130857723248842) (lf 7453367393773962166294) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 647215) (lf 8456241163) (lf 647215) (lf 647215)) (node (lf 102816082649251) (lf 1008905280094470196) (lf 102816082649251) (lf 102816082649251)) (node (lf 7449731147) (lf 1103489671851704356) (lf 7449731147) (lf 7449731147)) (node (lf 1941725) (lf 101166210547750) (lf 1941725) (lf 1941725))) (node (node (lf 12147957909) (lf 6863008534118911098904) (lf 12147957909) (lf 12147957909)) (node (lf 12550840499) (lf 954865383100809274) (lf 12550840499) (lf 12550840499)) (node (lf 47834326425623) (lf 134705073340504) (lf 47834326425623) (lf 47834326425623)) (lf 3211559)) (node (node (lf 14698143899) (lf 8264952087519248678956) (lf 14698143899) (lf 14698143899)) (node (lf 532533) (lf 981896877409255500) (lf 532533) (lf 532533)) (node (lf 69825364451415) (lf 8781316788803793485836) (lf 69825364451415) (lf 69825364451415)) (lf 3277151))) (node (node (node (lf 13221798021) (lf 98965107015732) (lf 13221798021) (lf 13221798021)) (node (lf 10773348927598900822020) (lf 7822257255745224917044) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1712325) (lf 1103490769752735756) (lf 1712325) (lf 1712325)) (node (lf 13503584176538181550126) (lf 855785094605422618) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 3288473613) (lf 117656804687958) (lf 3288473613) (lf 3288473613)) (node (lf 95119232770189) (lf 7896044233139708969014) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843434573) (lf 1103503965637296166) (lf 62127843434573) (lf 62127843434573)) (node (lf 3482023) (lf 7674755355251759988778) (lf 3482023) (lf 3482023))) (node (node (lf 84023517546408279848181766) (lf 963853888912883736) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1098979476296319124) (lf 981896874993221696) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 53332287348821) (lf 7453160220494521352200) (lf 53332287348821) (lf 53332287348821)) (lf 3391797)) (node (node (lf 120957017735308) (lf 837764092986343468) (lf 120957017735308) (lf 120957017735308)) (node (lf 96114251522628260181950494) (lf 116555749556308) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1008928926708973726) (lf 936849886958714892) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3285391))) (node (node (node (lf 1188963496839159814) (lf 1008906381149601846) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 88859811120685952352403462) (lf 98963563216948) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14698537163) (lf 1103473178237517846) (lf 14698537163) (lf 14698537163)) (node (lf 2007219) (lf 891813892027105312) (lf 2007219) (lf 2007219))) (node (node (lf 14027071633) (lf 6845923339) (lf 14027071633) (lf 14027071633)) (node (lf 7449468971) (lf 7822338321638029361206) (lf 7449468971) (lf 7449468971)) (node (lf 6107603027) (lf 1103503966308384816) (lf 6107603027) (lf 6107603027)) (node (lf 3211535) (lf 909831590682116158) (lf 3211535) (lf 3211535))) (node (node (lf 13745439023113) (lf 954846691403137048) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015642841255) (lf 1008923970718318656) (lf 105015642841255) (lf 105015642841255)) (node (lf 1558297154224275530) (lf 7453250292487068925960) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3211591)) (node (node (lf 12819112095) (lf 94564845617196) (lf 12819112095) (lf 12819112095)) (node (lf 5570601027) (lf 117655798054998) (lf 5570601027) (lf 5570601027)) (node (lf 123710025113761) (lf 7453250299084138692628) (lf 123710025113761) (lf 123710025113761)) (lf 3187075))))) (node (node (node (node (node (lf 90117) (lf 3408255) (lf 90117) (lf 90117)) (node (lf 12819095703) (lf 8043699245025388494892) (lf 12819095703) (lf 12819095703)) (node (lf 13624713411) (lf 117656200872022) (lf 13624713411) (lf 13624713411)) (node (lf 1013431976714698912) (lf 7453340371076686266388) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 1187977) (lf 102263641604154) (lf 1187977) (lf 1187977)) (node (lf 12416508069) (lf 8043699249423435006004) (lf 12416508069) (lf 12416508069)) (node (lf 44535388921869) (lf 134700241453078) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859763) (lf 882793493800976416) (lf 1859763) (lf 1859763))) (node (node (lf 1812111379) (lf 9060679782) (lf 1812111379) (lf 1812111379)) (node (lf 11879702695) (lf 954863183406465078) (lf 11879702695) (lf 11879702695)) (node (lf 14698586323) (lf 134703731900490) (lf 14698586323) (lf 14698586323)) (node (lf 3178773) (lf 107764488273988) (lf 3178773) (lf 3178773))) (node (node (lf 18143619751945) (lf 963853889852588056) (lf 18143619751945) (lf 18143619751945)) (node (lf 7010591510958326464662) (lf 119853479051328) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245066955) (lf 7453340364479616499720) (lf 122610245066955) (lf 122610245066955)) (lf 3162443))) (node (node (node (lf 1204359) (lf 83571944226840) (lf 1204359) (lf 1204359)) (node (lf 10805780625) (lf 981879283612598316) (lf 10805780625) (lf 10805780625)) (node (lf 14295802051) (lf 1103458883646619656) (lf 14295802051) (lf 14295802051)) (node (lf 65428391780423) (lf 747680007421476886) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 112711552835717) (lf 119852807749643) (lf 112711552835717) (lf 112711552835717)) (node (lf 1515657) (lf 963869283820683316) (lf 1515657) (lf 1515657)) (node (lf 8707854109071898132676) (lf 1103489671583268896) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16577650871) (lf 855774095059959844) (lf 16577650871) (lf 16577650871))) (node (node (lf 46732801155093) (lf 6715425574329711493144) (lf 46732801155093) (lf 46732801155093)) (node (lf 11216124826914795126800) (lf 102262634971194) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1531272257522401300) (lf 1103512763743715396) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3293467) (lf 8191264200311683235902) (lf 3293467) (lf 3293467))) (node (node (lf 828746454143238280) (lf 83570937610264) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105015911276699) (lf 8053981248) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832804045) (lf 6124985642184786214924) (lf 14832804045) (lf 14832804045)) (lf 3227993))) (node (node (node (lf 4630683653) (lf 837768490630152203) (lf 4630683653) (lf 4630683653)) (node (lf 12013854883) (lf 7822239241346715402292) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821735768159698950) (lf 1103503963624030216) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1941709) (lf 909809594007109654) (lf 1941709) (lf 1941709))) (node (node (lf 1695889) (lf 1008922873824018516) (lf 1695889) (lf 1695889)) (node (lf 26941055131685) (lf 98964100382772) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448519) (lf 1103503965503078436) (lf 14027448519) (lf 14027448519)) (node (lf 1720444884563509310) (lf 7674755353052736733222) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14295670933) (lf 819738701910687768) (lf 14295670933) (lf 14295670933)) (node (lf 12282388627) (lf 102262098395194) (lf 12282388627) (lf 12282388627)) (node (lf 118211661586583) (lf 6272523563778688778248) (lf 118211661586583) (lf 118211661586583)) (lf 3162411)) (node (node (lf 981886983952621714) (lf 810742499382820908) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 69823350956091) (lf 963886875201421396) (lf 69823350956091) (lf 69823350956091)) (node (lf 105785658228184424395685918) (lf 7453223273088327909388) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3440993))) (node (node (node (lf 319495) (lf 98965107179572) (lf 319495) (lf 319495)) (node (lf 12148121765) (lf 837768493582991412) (lf 12148121765) (lf 12148121765)) (node (lf 1663051) (lf 1103469879568367636) (lf 1663051) (lf 1663051)) (node (lf 202317723467824) (lf 909811793030365210) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 3288604689) (lf 117656804900950) (lf 3288604689) (lf 3288604689)) (node (lf 1062946280693907620) (lf 837769594302578742) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12396716473473078771728) (lf 1103490771766001706) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 3227913) (lf 909828291610361904) (lf 3227913) (lf 3227913))) (node (node (lf 118208171548823) (lf 83570400428056) (lf 118208171548823) (lf 118208171548823)) (node (lf 34638307581975) (lf 112158239719488) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882073) (lf 828750301493461000) (lf 66526426882073) (lf 66526426882073)) (lf 3277119)) (node (node (lf 2214846487) (lf 837764095402262572) (lf 2214846487) (lf 2214846487)) (node (lf 105015844192414) (lf 116556286525524) (lf 105015844192414) (lf 105015844192414)) (node (lf 53332690018385) (lf 909804096448970764) (lf 53332690018385) (lf 53332690018385)) (lf 3482023)))) (node (node (node (node (lf 155655) (lf 83571943604235) (lf 155655) (lf 155655)) (node (lf 35736342749209) (lf 918828890439909420) (lf 35736342749209) (lf 35736342749209)) (node (lf 14161600707) (lf 119855223980122) (lf 14161600707) (lf 14161600707)) (node (lf 1859683) (lf 909808494495481876) (lf 1859683) (lf 1859683))) (node (node (lf 352267) (lf 1008908580172857402) (lf 352267) (lf 352267)) (node (lf 12416508041) (lf 918833288083767348) (lf 12416508041) (lf 12416508041)) (node (lf 1495239061920104460) (lf 1103478676064174106) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2007221) (lf 909815091565248544) (lf 2007221) (lf 2007221))) (node (node (lf 12013707411) (lf 9060728944) (lf 12013707411) (lf 12013707411)) (node (lf 12819226795) (lf 963870384271835190) (lf 12819226795) (lf 12819226795)) (node (lf 14430134467) (lf 134706147819630) (lf 14430134467) (lf 14430134467)) (node (lf 3326229) (lf 936859785516154954) (lf 3326229) (lf 3326229))) (node (node (lf 10330573015638421454868) (lf 963853891597418520) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 9076653869361651826838) (lf 119855223881792) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 999920078253867210) (lf 891787498916200456) (lf 999920078253867210) (lf 999920078253867210)) (lf 3457357))) (node (node (node (lf 1597587) (lf 83571944390680) (lf 1597587) (lf 1597587)) (node (lf 1008894837821472912) (lf 1008900881242652716) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 14295801989) (lf 1103469878763061256) (lf 14295801989) (lf 14295801989)) (node (lf 13208400238163494748198) (lf 855785094336987158) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 253969) (lf 9060532288) (lf 253969) (lf 253969)) (node (lf 10994520702001000833034) (lf 981883681524891700) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 1695823) (lf 134700912541728) (lf 1695823) (lf 1695823)) (node (lf 206716307161176) (lf 828759099599880230) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10182981059645083369476) (lf 7896017195049270280216) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 11879702701) (lf 918836585410691130) (lf 11879702701) (lf 11879702701)) (node (lf 1098995421161226388) (lf 1103503967784779846) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3244321) (lf 1071965570348023878) (lf 3244321) (lf 3244321))) (node (node (lf 10404224882845061103626) (lf 6715425585324827770924) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 104466155454618) (lf 954875278034370636) (lf 104466155454618) (lf 104466155454618)) (node (lf 53332690034775) (lf 7010429357724455305228) (lf 53332690034775) (lf 53332690034775)) (lf 3391835))) (node (node (node (lf 11074084997) (lf 954862086109429812) (lf 11074084997) (lf 11074084997)) (node (lf 8338730055520019054755) (lf 819754094939258932) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 963883583311200390) (lf 1103472078054785036) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 69826572574823) (lf 1071939182068957206) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1433759) (lf 116557293158484) (lf 1433759) (lf 1433759)) (node (lf 24741897609229) (lf 98964503052340) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972619) (lf 134702523793446) (lf 14966972619) (lf 14966972619)) (node (lf 3195139) (lf 999890383050309670) (lf 3195139) (lf 3195139))) (node (node (lf 47832447000599) (lf 837753097870065688) (lf 47832447000599) (lf 47832447000599)) (node (lf 1482805) (lf 102262635282490) (lf 1482805) (lf 1482805)) (node (lf 135804116066455) (lf 828743704423596040) (lf 135804116066455) (lf 135804116066455)) (lf 3309867)) (node (node (lf 14832328853) (lf 7822239236948668891180) (lf 14832328853) (lf 14832328853)) (node (lf 34638576148527) (lf 963886876946251860) (lf 34638576148527) (lf 34638576148527)) (node (lf 123710025195679) (lf 7453250294686092181516) (lf 123710025195679) (lf 123710025195679)) (lf 3391845))) (node (node (node (lf 1368199) (lf 100064618348598) (lf 1368199) (lf 1368199)) (node (lf 810742502000967812) (lf 918833285130879028) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12175256455500754599946) (lf 134702523645972) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 811091) (lf 828753601639006240) (lf 811091) (lf 811091))) (node (node (lf 10805715085) (lf 119855828156506) (lf 10805715085) (lf 10805715085)) (node (lf 1433647) (lf 981884780365217846) (lf 1433647) (lf 1433647)) (node (lf 15101206733) (lf 134702523875376) (lf 15101206733) (lf 15101206733)) (node (lf 3178765) (lf 7453367408067613327408) (lf 3178765) (lf 3178765))) (node (node (lf 6715326495144419672198) (lf 918817894384107544) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107957927) (lf 1008922871206674496) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769369) (lf 6272631650169745866760) (lf 66526963769369) (lf 66526963769369)) (lf 3547567)) (node (node (lf 4228112411) (lf 837764097147093036) (lf 4228112411) (lf 4228112411)) (node (lf 4362592305) (lf 981902374564741206) (lf 4362592305) (lf 4362592305)) (node (lf 1585320401457315920) (lf 8191029990041315360788) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3375481)))) (node (node (node (node (lf 286739) (lf 819738704125280280) (lf 286739) (lf 286739)) (node (lf 53330676293649) (lf 954857685848326188) (lf 53330676293649) (lf 53330676293649)) (node (lf 8338874188302428700867) (lf 123153758847072) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859779) (lf 7453178242589612261398) (lf 1859779) (lf 1859779))) (node (node (lf 9887797105876965343236) (lf 102263642062906) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11879620745) (lf 8265096207105371308084) (lf 11879620745) (lf 11879620745)) (node (lf 114912724082829) (lf 1103492969715548186) (lf 114912724082829) (lf 114912724082829)) (node (lf 8121147479) (lf 7453232293481722200100) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161207443) (lf 7822194189957278826520) (lf 14161207443) (lf 14161207443)) (node (lf 16040583343) (lf 918836583665762362) (lf 16040583343) (lf 16040583343)) (node (lf 8043744303020015894674) (lf 1103496270666399806) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3277079) (lf 114361558040656) (lf 3277079) (lf 3277079))) (node (node (lf 88520954929289) (lf 1008889886260592664) (lf 88520954929289) (lf 88520954929289)) (node (lf 12416639129) (lf 123153758814272) (lf 12416639129) (lf 12416639129)) (node (lf 999919527894007962) (lf 8191264170624869285896) (lf 999919527894007962) (lf 999919527894007962)) (lf 3260753))) (node (node (node (lf 872488965) (lf 963864887317676076) (lf 872488965) (lf 872488965)) (node (lf 2886000675) (lf 94566053871660) (lf 2886000675) (lf 2886000675)) (node (lf 47834057990211) (lf 1103478674856214536) (lf 47834057990211) (lf 47834057990211)) (node (lf 16040878251) (lf 999900282413105174) (lf 16040878251) (lf 16040878251))) (node (node (lf 385035) (lf 9060679744) (lf 385035) (lf 385035)) (node (lf 102815948431523) (lf 981883683269722164) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449747535) (lf 1103478676735262756) (lf 7449747535) (lf 7449747535)) (node (lf 2105565) (lf 891813892429758502) (lf 2105565) (lf 2105565))) (node (node (lf 14295408787) (lf 810731503327019032) (lf 14295408787) (lf 14295408787)) (node (lf 3691421747) (lf 7896161328929044070458) (lf 3691421747) (lf 3691421747)) (node (lf 52232775721031) (lf 1103503968053215306) (lf 52232775721031) (lf 52232775721031)) (lf 3227941)) (node (node (lf 85232590957989897410068490) (lf 7822230229749414133804) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 532539) (lf 981896875664425036) (lf 532539) (lf 532539)) (node (lf 53332690001951) (lf 7674512144379207122956) (lf 53332690001951) (lf 53332690001951)) (lf 3162463))) (node (node (node (lf 13221601413) (lf 981883683873701940) (lf 13221601413) (lf 13221601413)) (node (lf 10773132750418740527108) (lf 819754096684089396) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1712327) (lf 134702523580428) (lf 1712327) (lf 1712327)) (node (lf 69826572574767) (lf 7453232287984164061210) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1187857) (lf 116557293273172) (lf 1187857) (lf 1187857)) (node (lf 3288702989) (lf 837769590544482358) (lf 3288702989) (lf 3288702989)) (node (lf 16040845519) (lf 1103492970520854566) (lf 16040845519) (lf 16040845519)) (node (lf 3293443) (lf 101166478983210) (lf 3293443) (lf 3293443))) (node (node (lf 84022336846697872777953286) (lf 837753101628162072) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 99517816152213) (lf 102263038083130) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108003719927611542) (lf 5903633718300100444168) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3260721)) (node (node (lf 14832279693) (lf 819749697026965548) (lf 14832279693) (lf 14832279693)) (node (lf 69823216672799) (lf 1008922872817385556) (lf 69823216672799) (lf 69823216672799)) (node (lf 122610245099679) (lf 792710506137124876) (lf 122610245099679) (lf 122610245099679)) (lf 3359079))) (node (node (node (lf 9739988966106397196292) (lf 954863185621057590) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10846928735012479320070) (lf 1008905279020466228) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14698520779) (lf 1103512760522489876) (lf 14698520779) (lf 14698520779)) (node (lf 2023669) (lf 7453250305681208459296) (lf 2023669) (lf 2023669))) (node (node (lf 11879456905) (lf 123154362925152) (lf 11879456905) (lf 11879456905)) (node (lf 7449485359) (lf 100063074844726) (lf 7449485359) (lf 7449485359)) (node (lf 1008921229322190992) (lf 1103492971191943216) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3293453) (lf 8191264192615101841456) (lf 3293453) (lf 3293453))) (node (node (lf 7896026205551422750854) (lf 8265096191712208519192) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101717107859607) (lf 116556286296128) (lf 101717107859607) (lf 101717107859607)) (node (lf 12691900407449987498008) (lf 7453232278088559411208) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 3260741)) (node (node (lf 6375858207) (lf 981879282807078956) (lf 6375858207) (lf 6375858207)) (node (lf 1597507) (lf 1008923972731666518) (lf 1597507) (lf 1597507)) (node (lf 1585320401054597152) (lf 7453223277486374420500) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3473785)))) (node (node (node (node (lf 1106053) (lf 954846692946640920) (lf 1106053) (lf 1106053)) (node (lf 87046201075363972919787536) (lf 8043744281021662281772) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 11953868503918561476612) (lf 123153759010912) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 195719848542244) (lf 7453223278585886048278) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 11611021453) (lf 116553870213131) (lf 11611021453) (lf 11611021453)) (node (lf 1351817) (lf 954862085102796852) (lf 1351817) (lf 1351817)) (node (lf 114912724033677) (lf 1103473178908606496) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523800631) (lf 792723700276658212) (lf 8523800631) (lf 8523800631))) (node (node (lf 1220629) (lf 774702705636900888) (lf 1220629) (lf 1220629)) (node (lf 62126769446957) (lf 1008908577555349562) (lf 62126769446957) (lf 62126769446957)) (node (lf 48933972254741) (lf 1103490773510832196) (lf 48933972254741) (lf 48933972254741)) (node (lf 3162395) (lf 7453376422963449479230) (lf 3162395) (lf 3162395))) (node (node (lf 101715631349909) (lf 83569729634328) (lf 101715631349909) (lf 101715631349909)) (node (lf 4228341787) (lf 8456536128) (lf 4228341787) (lf 4228341787)) (node (lf 1810651) (lf 5534689831825006821388) (lf 1810651) (lf 1810651)) (lf 3490133))) (node (node (node (lf 1409392645) (lf 94567060668460) (lf 1409392645) (lf 1409392645)) (node (lf 11476967587) (lf 94566053969964) (lf 11476967587) (lf 11476967587)) (node (lf 12027664488512300269574) (lf 1103490769484300296) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 130857723248810) (lf 7453376400973216923670) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 81605370723245044590002182) (lf 112157031759883) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12550791339) (lf 1008905280631341108) (lf 12550791339) (lf 12550791339)) (node (lf 6375989319) (lf 1103490771363348516) (lf 6375989319) (lf 6375989319)) (node (lf 140753864851676) (lf 999900283486847014) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 14295441557) (lf 819738699360550936) (lf 14295441557) (lf 14295441557)) (node (lf 12148170915) (lf 954865383637680186) (lf 12148170915) (lf 12148170915)) (node (lf 52232641372183) (lf 134706147213400) (lf 52232641372183) (lf 52232641372183)) (lf 3227943)) (node (node (lf 12550627475) (lf 810742497637990444) (lf 12550627475) (lf 12550627475)) (node (lf 532525) (lf 1008918473562914892) (lf 532525) (lf 532525)) (node (lf 69825364451407) (lf 7453160222693544607756) (lf 69825364451407) (lf 69825364451407)) (lf 3318163))) (node (node (node (lf 7231862348606289805445) (lf 98962757812235) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10773348927599370608644) (lf 7896044232040197341236) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 14027366537) (lf 134699570364428) (lf 14027366537) (lf 14027366537)) (node (lf 16040706222) (lf 909828290133966874) (lf 16040706222) (lf 16040706222))) (node (node (lf 5435957261) (lf 117656804704342) (lf 5435957261) (lf 5435957261)) (node (lf 97318390243469) (lf 8264979114614571089974) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192783) (lf 1103512761730449446) (lf 62128917192783) (lf 62128917192783)) (node (lf 3514795) (lf 909820589123387434) (lf 3514795) (lf 3514795))) (node (node (lf 84023517546408279781031942) (lf 981868287690801176) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1098977826827436180) (lf 1008918473160097856) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 66526426882133) (lf 675614716802023432) (lf 66526426882133) (lf 66526426882133)) (lf 3473717)) (node (node (lf 120956615032972) (lf 7527109346167288709164) (lf 120956615032972) (lf 120956615032972)) (node (lf 105015911309487) (lf 116556286427220) (lf 105015911309487) (lf 105015911309487)) (node (lf 1008928926708908190) (lf 101164465717260) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3309935))) (node (node (node (lf 10268778629) (lf 100064618659894) (lf 10268778629) (lf 10268778629)) (node (lf 11745419427) (lf 98964100087860) (lf 11745419427) (lf 11745419427)) (node (lf 14698504387) (lf 1103478675795738646) (lf 14698504387) (lf 14698504387)) (node (lf 2023651) (lf 909828290536620064) (lf 2023651) (lf 2023651))) (node (node (lf 14027202705) (lf 9060614244) (lf 14027202705) (lf 14027202705)) (node (lf 4228243495) (lf 8043699250522946633782) (lf 4228243495) (lf 4228243495)) (node (lf 5704933443) (lf 1103512762401538096) (lf 5704933443) (lf 5704933443)) (node (lf 3244303) (lf 936853188446388286) (lf 3244303) (lf 3244303))) (node (node (lf 48929945346069) (lf 954846691940007960) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015642841239) (lf 117654455763008) (lf 105015642841239) (lf 105015642841239)) (node (lf 1558297154224275482) (lf 7453277314084833198088) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3227975)) (node (node (lf 14966595743) (lf 94565516705836) (lf 14966595743) (lf 14966595743)) (node (lf 5033746499) (lf 117656200708182) (lf 5033746499) (lf 5033746499)) (node (lf 141302345490593) (lf 7453277320681902964756) (lf 141302345490593) (lf 141302345490593)) (lf 3219847))))) (node (node (node (node (node (lf 155653) (lf 3441023) (lf 155653) (lf 155653)) (node (lf 14966579351) (lf 8265060173910305767468) (lf 14966579351) (lf 14966579351)) (node (lf 14161584323) (lf 1008926170010091610) (lf 14161584323) (lf 14161584323)) (node (lf 1153045214564941984) (lf 7453376399873705295892) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 1253513) (lf 102258876825611) (lf 1253513) (lf 1253513)) (node (lf 1368229) (lf 918833286741590068) (lf 1368229) (lf 1368229)) (node (lf 42336231399437) (lf 1103503964563554326) (lf 42336231399437) (lf 42336231399437)) (node (lf 1728691) (lf 7453376406470775062560) (lf 1728691) (lf 1728691))) (node (node (lf 1812127763) (lf 8053899275) (lf 1812127763) (lf 1812127763)) (node (lf 12819243183) (lf 954863184614424630) (lf 12819243183) (lf 12819243183)) (node (lf 14295916739) (lf 134704134553680) (lf 14295916739) (lf 14295916739)) (node (lf 3195157) (lf 1071964475802632260) (lf 3195157) (lf 3195157))) (node (node (lf 48930482233365) (lf 963853889986805784) (lf 48930482233365) (lf 48930482233365)) (node (lf 9076653869361651925158) (lf 119853613269056) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245066907) (lf 855758701897170952) (lf 122610245066907) (lf 122610245066907)) (lf 3195211))) (node (node (node (lf 1335431) (lf 83571944243224) (lf 1335431) (lf 1335431)) (node (lf 15100813465) (lf 981879284283686956) (lf 15100813465) (lf 15100813465)) (node (lf 117111747289283) (lf 1103463281693196296) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029808136231) (lf 828755799991205910) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 13758734477) (lf 123151745286151) (lf 13758734477) (lf 13758734477)) (node (lf 828759099600830600) (lf 963869284357554228) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8707854109071898132620) (lf 1103490771094913056) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577642678) (lf 909817290588504100) (lf 16577642678) (lf 16577642678))) (node (node (lf 10182836929063844724740) (lf 6862999526919656341528) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 91882494649641645491191824) (lf 102263037624378) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 117112149942421) (lf 1103492972668338246) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326235) (lf 936853182003937342) (lf 3326235) (lf 3326235))) (node (node (lf 828750302635278472) (lf 83571340263448) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 105015911211163) (lf 8456634432) (lf 105015911211163) (lf 105015911211163)) (node (lf 1810645) (lf 6272559594774731063308) (lf 1810645) (lf 1810645)) (lf 3277145))) (node (node (node (lf 4630814725) (lf 98965106720820) (lf 4630814725) (lf 4630814725)) (node (lf 15235080355) (lf 7896026217641687826484) (lf 15235080355) (lf 15235080355)) (node (lf 13893165251) (lf 1103512759717183496) (lf 13893165251) (lf 13893165251)) (node (lf 1941677) (lf 8191264178321450680342) (lf 1941677) (lf 1941677))) (node (node (lf 1302663) (lf 116557293060180) (lf 1302663) (lf 1302663)) (node (lf 3288703019) (lf 98964503035956) (lf 3288703019) (lf 3288703019)) (node (lf 14966989007) (lf 1103512761596231716) (lf 14966989007) (lf 14966989007)) (node (lf 2105568) (lf 909818390100131878) (lf 2105568) (lf 2105568))) (node (node (lf 7822230218758660702340) (lf 819738702581776408) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12550824099) (lf 102262635266106) (lf 12550824099) (lf 12550824099)) (node (lf 135804653068487) (lf 6493884492663606050824) (lf 135804653068487) (lf 135804653068487)) (lf 3195179)) (node (node (lf 10805797013) (lf 6863008545114027376684) (lf 10805797013) (lf 10805797013)) (node (lf 35738356211743) (lf 963886875335639124) (lf 35738356211743) (lf 35738356211743)) (node (lf 105785658223678075989245982) (lf 738667310608580620) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3490145))) (node (node (node (lf 581639) (lf 98964099989515) (lf 581639) (lf 581639)) (node (lf 11611185285) (lf 837768494254080052) (lf 11611185285) (lf 11611185285)) (node (lf 50033081294923) (lf 1103472078591655956) (lf 50033081294923) (lf 50033081294923)) (node (lf 974947) (lf 8191264180520473935898) (lf 974947) (lf 974947))) (node (node (lf 5436088337) (lf 117656200593419) (lf 5436088337) (lf 5436088337)) (node (lf 1062946280693907596) (lf 837769594705231926) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14027448525) (lf 1103496269324222506) (lf 14027448525) (lf 14027448525)) (node (lf 3260681) (lf 101166881636400) (lf 3260681) (lf 3260681))) (node (node (lf 118209782161559) (lf 83570937298968) (lf 118209782161559) (lf 118209782161559)) (node (lf 11437512784544503578662) (lf 112158642372672) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769429) (lf 7453205256490795139080) (lf 66526963769429) (lf 66526963769429)) (lf 3309887)) (node (node (lf 4228128799) (lf 837764095536480300) (lf 4228128799) (lf 4228128799)) (node (lf 105015844126878) (lf 116556689244244) (lf 105015844126878) (lf 105015844126878)) (node (lf 53332690018337) (lf 828744804740546580) (lf 53332690018337) (lf 53332690018337)) (lf 3359091)))) (node (node (node (node (lf 155659) (lf 9060532235) (lf 155659) (lf 155659)) (node (lf 53330676293663) (lf 7896161321232462676012) (lf 53330676293663) (lf 53330676293663)) (node (lf 15235342531) (lf 119855224127578) (lf 15235342531) (lf 15235342531)) (node (lf 6913040483) (lf 8191264177221939052564) (lf 6913040483) (lf 6913040483))) (node (node (lf 614411) (lf 102261292744715) (lf 614411) (lf 614411)) (node (lf 1515687) (lf 918833288486420532) (lf 1515687) (lf 1515687)) (node (lf 1495237412451287052) (lf 134702523695130) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2023543) (lf 8191264183819008819232) (lf 2023543) (lf 2023543))) (node (node (lf 14161191059) (lf 9060728952) (lf 14161191059) (lf 14161191059)) (node (lf 16040452267) (lf 100064014663734) (lf 16040452267) (lf 16040452267)) (node (lf 14430134419) (lf 1103489673596534846) (lf 14430134419) (lf 14430134419)) (node (lf 3162391) (lf 111063023157322) (lf 3162391) (lf 3162391))) (node (node (lf 88520954929301) (lf 8265123213309972791320) (lf 88520954929301) (lf 88520954929301)) (node (lf 9076653868811560468630) (lf 123152013983808) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 999920078253867162) (lf 8191246156226359771144) (lf 999920078253867162) (lf 999920078253867162)) (lf 3178833))) (node (node (node (lf 1597603) (lf 83571944439832) (lf 1597603) (lf 1597603)) (node (lf 1335331) (lf 1008900881376870444) (lf 1335331) (lf 1335331)) (node (lf 117111747289221) (lf 1103472077786349576) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040960203) (lf 891813891356016662) (lf 16040960203) (lf 16040960203))) (node (node (lf 385041) (lf 6845628427) (lf 385041) (lf 385041)) (node (lf 10994520702000933650442) (lf 981883681659109428) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5436465227) (lf 1103503965234642976) (lf 5436465227) (lf 5436465227)) (node (lf 25233924184) (lf 7453277330577507614758) (lf 25233924184) (lf 25233924184))) (node (node (lf 10182981059645284720644) (lf 8264952076524132401176) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 11879686289) (lf 918836586081779770) (lf 11879686289) (lf 11879686289)) (node (lf 9003002017000365523092) (lf 1103512763877933126) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3277089) (lf 8781650089261079969866) (lf 3277089) (lf 3277089))) (node (node (lf 10404368998033136959498) (lf 6862999537914772619308) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 104466155389082) (lf 954875278705459276) (lf 104466155389082) (lf 104466155389082)) (node (lf 53332690034767) (lf 7231790286609372577804) (lf 53332690034767) (lf 53332690034767)) (lf 3440987))) (node (node (node (lf 13221568645) (lf 954862082686615563) (lf 13221568645) (lf 13221568645)) (node (lf 1351717) (lf 819754095073476660) (lf 1351717) (lf 1351717)) (node (lf 14027382981) (lf 1103473177566429196) (lf 14027382981) (lf 14027382981)) (node (lf 62129856897103) (lf 7453205266386399789082) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1695903) (lf 116556286296071) (lf 1695903) (lf 1695903)) (node (lf 3020251149) (lf 98964100481076) (lf 3020251149) (lf 3020251149)) (node (lf 16040714443) (lf 1103486373450989606) (lf 16040714443) (lf 16040714443)) (node (lf 3227907) (lf 7453277332776530870314) (lf 3227907) (lf 3227907))) (node (node (lf 30238650327059) (lf 7822257240352062128152) (lf 30238650327059) (lf 30238650327059)) (node (lf 29140480991253) (lf 102263037935674) (lf 29140480991253) (lf 29140480991253)) (node (lf 1108007568553951430) (lf 7453151213295266594824) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3178801)) (node (node (lf 10805747853) (lf 7896026213243641315372) (lf 10805747853) (lf 10805747853)) (node (lf 34638576148511) (lf 1008922871475208276) (lf 34638576148511) (lf 34638576148511)) (node (lf 123710025162959) (lf 765688908372852748) (lf 123710025162959) (lf 123710025162959)) (lf 3424613))) (node (node (node (lf 1630343) (lf 100059853537291) (lf 1630343) (lf 1630343)) (node (lf 1368103) (lf 954862082686713908) (lf 1368103) (lf 1368103)) (node (lf 13893214411) (lf 1103486372243030036) (lf 13893214411) (lf 13893214411)) (node (lf 811059) (lf 7453232291282698944544) (lf 811059) (lf 811059))) (node (node (lf 11879456909) (lf 123154362826848) (lf 11879456909) (lf 11879456909)) (node (lf 3288719403) (lf 1008906378532094006) (lf 3288719403) (lf 3288719403)) (node (lf 14027432081) (lf 1103486374122078256) (lf 14027432081) (lf 14027432081)) (node (lf 3195149) (lf 7453376415266868084784) (lf 3195149) (lf 3195149))) (node (node (lf 7895918115861830975622) (lf 918817894920978456) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101717107957911) (lf 116554944118848) (lf 101717107957911) (lf 101717107957911)) (node (lf 12691900407449987498068) (lf 6493992579054663139336) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 3178821)) (node (node (lf 6375596059) (lf 918828887084367916) (lf 6375596059) (lf 6375596059)) (node (lf 35738356162593) (lf 1008923970986836054) (lf 35738356162593) (lf 35738356162593)) (node (lf 1585320401457315872) (lf 7453178241490100633620) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3408249)))) (node (node (node (node (lf 548883) (lf 837753102634795032) (lf 548883) (lf 548883)) (node (lf 10625612834976808763408) (lf 954857686519414828) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 1613893) (lf 123153356210272) (lf 1613893) (lf 1613893)) (node (lf 1859747) (lf 828750302432985110) (lf 1859747) (lf 1859747))) (node (node (lf 81000834017446539126980612) (lf 102263642112058) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1450149) (lf 954862083760619572) (lf 1450149) (lf 1450149)) (node (lf 121509793849541) (lf 134700509888538) (lf 121509793849541) (lf 121509793849541)) (node (lf 8121147447) (lf 7453250307880231714852) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013756563) (lf 7895981166252251250712) (lf 12013756563) (lf 12013756563)) (node (lf 1450033) (lf 954865381221597242) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 134702925807678) (lf 1744981) (lf 1744981)) (node (lf 3293463) (lf 122058139484248) (lf 3293463) (lf 3293463))) (node (node (lf 101715631349911) (lf 1008889886931681304) (lf 101715631349911) (lf 101715631349911)) (node (lf 12416622745) (lf 6845923392) (lf 12416622745) (lf 12416622745)) (node (lf 15101305051) (lf 8781559980984648679432) (lf 15101305051) (lf 15101305051)) (lf 3342673))) (node (node (node (lf 1409359877) (lf 1008900883591462956) (lf 1409359877) (lf 1409359877)) (node (lf 3422871587) (lf 94566456524844) (lf 3422871587) (lf 3422871587)) (node (lf 56630151012419) (lf 134702523547656) (lf 56630151012419) (lf 56630151012419)) (node (lf 16040681643) (lf 7305766419586253045782) (lf 16040681643) (lf 16040681643))) (node (node (lf 385055) (lf 8053587979) (lf 385055) (lf 385055)) (node (lf 11611234467) (lf 1008905279289163828) (lf 11611234467) (lf 11611234467)) (node (lf 5302214727) (lf 134702523777060) (lf 5302214727) (lf 5302214727)) (node (lf 2007277) (lf 909828290939273254) (lf 2007277) (lf 2007277))) (node (node (lf 117110136283283) (lf 810731503863889944) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959873587) (lf 8265096210403906191418) (lf 3959873587) (lf 3959873587)) (node (lf 52232775720983) (lf 134704133767248) (lf 52232775720983) (lf 52232775720983)) (lf 3309861)) (node (node (lf 10671579283) (lf 7896017206044386557996) (lf 10671579283) (lf 10671579283)) (node (lf 483381) (lf 981896875798642764) (lf 483381) (lf 483381)) (node (lf 69825498701903) (lf 666609716570521612) (lf 69825498701903) (lf 69825498701903)) (lf 3211615))) (node (node (node (lf 11074183301) (lf 981883680853491723) (lf 11074183301) (lf 11074183301)) (node (lf 10773348927599370608674) (lf 837768491032854580) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 14027382921) (lf 1103486371706159116) (lf 14027382921) (lf 14027382921)) (node (lf 69826438291535) (lf 7453250302382673575962) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1140957193) (lf 981902375571374166) (lf 1140957193) (lf 1140957193)) (node (lf 97318390292645) (lf 7527109351664846848054) (lf 97318390292645) (lf 97318390292645)) (node (lf 1712209) (lf 1103496269055787046) (lf 1712209) (lf 1712209)) (node (lf 3318163) (lf 7453340383171314171946) (lf 3318163) (lf 3318163))) (node (node (lf 84023517438318590189256710) (lf 837753102030815256) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101716973625493) (lf 954875276826345536) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108007568553853078) (lf 828744803935240200) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3309873)) (node (node (lf 87971266199692) (lf 819749698234925100) (lf 87971266199692) (lf 87971266199692)) (node (lf 96111964126363120197550110) (lf 1008922873220038740) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1008928926708973774) (lf 855785093665898508) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3408231))) (node (node (node (lf 1188959098322862084) (lf 963870384875814966) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 10847144907794593103878) (lf 98962757910580) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 120410416439491) (lf 1103469879702585366) (lf 120410416439491) (lf 120410416439491)) (node (lf 2007267) (lf 7453277327278972731424) (lf 2007267) (lf 2007267))) (node (node (lf 14026940553) (lf 123154362990688) (lf 14026940553) (lf 14026940553)) (node (lf 3154468903) (lf 100063611715638) (lf 3154468903) (lf 3154468903)) (node (lf 1728595) (lf 1103496269726875696) (lf 1728595) (lf 1728595)) (node (lf 3326221) (lf 8781560002974881234992) (lf 3326221) (lf 3326221))) (node (node (lf 1253401) (lf 954846690597830680) (lf 1253401) (lf 1253401)) (node (lf 135802102669479) (lf 116556688949312) (lf 135802102669479) (lf 135802102669479)) (node (lf 1794139) (lf 747672310840082440) (lf 1794139) (lf 1794139)) (lf 3342661)) (node (node (lf 10805829787) (lf 1008900880973955116) (lf 10805829787) (lf 10805829787)) (node (lf 4765294659) (lf 117654590095446) (lf 4765294659) (lf 4765294659)) (node (lf 123710025212113) (lf 828753600833699860) (lf 123710025212113) (lf 123710025212113)) (lf 3506553)))) (node (node (node (node (lf 1204357) (lf 963853892201398296) (lf 1204357) (lf 1204357)) (node (lf 10805829785) (lf 8265105209906579554348) (lf 10805829785) (lf 10805829785)) (node (lf 11953940561512599404548) (lf 8053981284) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1603336999258325028) (lf 738672808166719510) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 13758505101) (lf 117656804573248) (lf 13758505101) (lf 13758505101)) (node (lf 12416589961) (lf 954862085505450036) (lf 12416589961) (lf 12416589961)) (node (lf 121510062301325) (lf 1103478676466827296) (lf 121510062301325) (lf 121510062301325)) (node (lf 7986798679) (lf 909828290805055524) (lf 7986798679) (lf 7986798679))) (node (node (lf 29138736029715) (lf 774702706307989528) (lf 29138736029715) (lf 29138736029715)) (node (lf 62125695672337) (lf 102261292793914) (lf 62125695672337) (lf 62125695672337)) (node (lf 1531272257522516036) (lf 1103492972534120516) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3195163) (lf 891817185730150462) (lf 3195163) (lf 3195163))) (node (node (lf 101715631349897) (lf 83570400722968) (lf 101715631349897) (lf 101715631349897)) (node (lf 3959775259) (lf 7517028416) (lf 3959775259) (lf 3959775259)) (node (lf 15101305045) (lf 5682263784414951669772) (lf 15101305045) (lf 15101305045)) (lf 3359063))) (node (node (node (lf 2483134469) (lf 94567060717612) (lf 2483134469) (lf 2483134469)) (node (lf 12013838499) (lf 94566456688684) (lf 12013838499) (lf 12013838499)) (node (lf 12027736546106338197510) (lf 1103492968507588616) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 130857723052202) (lf 891795195497594902) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1187975) (lf 112159246647372) (lf 1187975) (lf 1187975)) (node (lf 12550758563) (lf 1008905281033994292) (lf 12550758563) (lf 12550758563)) (node (lf 7449731143) (lf 1103492970386636836) (lf 7449731143) (lf 7449731143)) (node (lf 69826438225983) (lf 1071957877524906022) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 99516071190661) (lf 7822239225953552613400) (lf 99516071190661) (lf 99516071190661)) (node (lf 12148170899) (lf 954865384040333370) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151126) (lf 1103512765488545886) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3260711)) (node (node (lf 14698111123) (lf 810742497772208172) (lf 14698111123) (lf 14698111123)) (node (lf 434221) (lf 112158240014412) (lf 434221) (lf 434221)) (node (lf 105785658228184424664186958) (lf 7453178237092054122508) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3342687))) (node (node (node (lf 1105927) (lf 98965107032116) (lf 1105927) (lf 1105927)) (node (lf 11611185315) (lf 8043618184630142189620) (lf 11611185315) (lf 11611185315)) (node (lf 1613961) (lf 1103503963892465676) (lf 1613961) (lf 1613961)) (node (lf 62129856716849) (lf 101165405241370) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2214731785) (lf 117654589980683) (lf 2214731785) (lf 2214731785)) (node (lf 130304007577741) (lf 837769592960401462) (lf 130304007577741) (lf 130304007577741)) (node (lf 62128917192781) (lf 1103478677137915946) (lf 62128917192781) (lf 62128917192781)) (node (lf 3383707) (lf 8191264189316566958122) (lf 3383707) (lf 3383707))) (node (node (lf 100615582834835) (lf 1008889885857677336) (lf 100615582834835) (lf 100615582834835)) (node (lf 1098979476296204436) (lf 112156897542208) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 48934106603545) (lf 8191029983444245594120) (lf 48934106603545) (lf 48934106603545)) (lf 3359031)) (node (node (lf 120957017686156) (lf 7822257251347178405932) (lf 120957017686156) (lf 120957017686156)) (node (lf 105015911309471) (lf 116556689080404) (lf 105015911309471) (lf 105015911309471)) (node (lf 1008928926440472734) (lf 7453340366678639755276) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3375473))) (node (node (node (lf 1122437) (lf 100064618741814) (lf 1122437) (lf 1122437)) (node (lf 12282290339) (lf 98964502741044) (lf 12282290339) (lf 12282290339)) (node (lf 981897982156300482) (lf 134702523662358) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 2023635) (lf 101165807894560) (lf 2023635) (lf 2023635))) (node (node (lf 7674638256168252833928) (lf 9060679780) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7449468967) (lf 918834386387435574) (lf 7449468967) (lf 7449468967)) (node (lf 5704933395) (lf 134702926594110) (lf 5704933395) (lf 5704933395)) (node (lf 3260687) (lf 104465953390654) (lf 3260687) (lf 3260687))) (node (node (lf 18143619768329) (lf 954846692342661144) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015642742935) (lf 117655797940288) (lf 105015642742935) (lf 105015642742935)) (node (lf 1558297154224209946) (lf 855785093397463048) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3260743)) (node (node (lf 10671579287) (lf 94566053576748) (lf 10671579287) (lf 10671579287)) (node (lf 5570617411) (lf 117655798071382) (lf 5570617411) (lf 5570617411)) (node (lf 123709890896033) (lf 855785094202769428) (lf 123709890896033) (lf 123709890896033)) (lf 3416479))))) (node (node (node (node (node (lf 286725) (lf 3473791) (lf 286725) (lf 286725)) (node (lf 14966841503) (lf 918828888829296684) (lf 14966841503) (lf 14966841503)) (node (lf 15235326147) (lf 1008926171352268890) (lf 15235326147) (lf 15235326147)) (node (lf 1153045214564843680) (lf 8191246162823429537812) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 106507) (lf 918836583665713163) (lf 106507) (lf 106507)) (node (lf 12416589991) (lf 918833286875807796) (lf 12416589991) (lf 12416589991)) (node (lf 44535388872717) (lf 1103472078994309146) (lf 44535388872717) (lf 44535388872717)) (node (lf 1108019663920054450) (lf 891800693055733792) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10134659219) (lf 8456552459) (lf 10134659219) (lf 10134659219)) (node (lf 16040468655) (lf 954863185017077814) (lf 16040468655) (lf 16040468655)) (node (lf 14295916691) (lf 16443179096) (lf 14295916691) (lf 14295916691)) (node (lf 3227925) (lf 909835988728627270) (lf 3227925) (lf 3227925))) (node (node (lf 48929945329673) (lf 963853890657894424) (lf 48929945329673) (lf 48929945329673)) (node (lf 9076653869361651925142) (lf 119854284357696) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245001371) (lf 7453367386077380771848) (lf 122610245001371) (lf 122610245001371)) (lf 3342667))) (node (node (node (lf 1597575) (lf 83569729011723) (lf 1597575) (lf 1597575)) (node (lf 15100813457) (lf 981879284820557868) (lf 15100813457) (lf 15100813457)) (node (lf 14295867589) (lf 1103464381204840456) (lf 14295867589) (lf 14295867589)) (node (lf 13208400242012121219142) (lf 7453250300183650320406) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 918828891648401540) (lf 123154362794048) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 90067113590792198824411146) (lf 963869284760207412) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8707854107422429315212) (lf 1103492970118201376) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 206716307161176) (lf 828755801064947750) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10182981044251920580612) (lf 810731500105793560) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11216124835161333678096) (lf 7822338323837052616762) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1098999269653364932) (lf 1103496271203270726) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3178785) (lf 1071961172301512766) (lf 3178785) (lf 3178785))) (node (node (lf 828750302635262088) (lf 83570937692184) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 102816351084699) (lf 8456699968) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810637) (lf 6493920523659648335884) (lf 1810637) (lf 1810637)) (lf 3342681))) (node (node (node (lf 9463472261) (lf 98960341893131) (lf 9463472261) (lf 9463472261)) (node (lf 12013887651) (lf 8043600170231632674868) (lf 12013887651) (lf 12013887651)) (node (lf 14430036163) (lf 1103463281961631756) (lf 14430036163) (lf 14430036163)) (node (lf 15906480301) (lf 8781559988681230073878) (lf 15906480301) (lf 15906480301))) (node (node (lf 1433735) (lf 116557293076564) (lf 1433735) (lf 1433735)) (node (lf 26941055131661) (lf 98963563528244) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040730831) (lf 1103475378334548006) (lf 16040730831) (lf 16040730831)) (node (lf 3162371) (lf 8191264187117543702566) (lf 3162371) (lf 3162371))) (node (node (lf 1237015) (lf 819738703118647320) (lf 1237015) (lf 1237015)) (node (lf 12550824083) (lf 102263037919290) (lf 12550824083) (lf 12550824083)) (node (lf 122609976533143) (lf 7453115184498247565320) (lf 122609976533143) (lf 122609976533143)) (lf 3244331)) (node (node (lf 10805797005) (lf 819749694476828716) (lf 10805797005) (lf 10805797005)) (node (lf 69823350956087) (lf 963886876006727764) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025195735) (lf 828753600296828940) (lf 123710025195735) (lf 123710025195735)) (lf 3514795))) (node (node (node (lf 1122439) (lf 98965107228724) (lf 1122439) (lf 1122439)) (node (lf 12148056197) (lf 837768494790950964) (lf 12148056197) (lf 12148056197)) (node (lf 99739700883462732043010058) (lf 1103473178103300116) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974931) (lf 7453223284083444187168) (lf 974931) (lf 974931))) (node (node (lf 5436219409) (lf 119853613269003) (lf 5436219409) (lf 5436219409)) (node (lf 1062944631225090188) (lf 954863182198341686) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 123709085573325) (lf 134701583630378) (lf 123709085573325) (lf 123709085573325)) (node (lf 3293449) (lf 7453340386469849055280) (lf 3293449) (lf 3293449))) (node (node (lf 118209782145171) (lf 83571339952152) (lf 118209782145171) (lf 118209782145171)) (node (lf 11437512784544503578646) (lf 963886874261880896) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332287332377) (lf 7674566185375712411656) (lf 53332287332377) (lf 53332287332377)) (lf 3350935)) (node (node (lf 6375612447) (lf 837764096207568940) (lf 6375612447) (lf 6375612447)) (node (lf 105015575691422) (lf 981902373222563926) (lf 105015575691422) (lf 105015575691422)) (node (lf 53332689952801) (lf 7453160227091591118868) (lf 53332689952801) (lf 53332689952801)) (lf 3391859)))) (node (node (node (node (lf 286731) (lf 9060679691) (lf 286731) (lf 286731)) (node (lf 35736342700049) (lf 8265096202707324796972) (lf 35736342700049) (lf 35736342700049)) (node (lf 14161633475) (lf 123152819322976) (lf 14161633475) (lf 14161633475)) (node (lf 6913024067) (lf 8781559987581718446100) (lf 6913024067) (lf 6913024067))) (node (node (lf 1155085) (lf 102263641915450) (lf 1155085) (lf 1155085)) (node (lf 1368201) (lf 7896161325630509187124) (lf 1368201) (lf 1368201)) (node (lf 1495239061920055308) (lf 1103486372645683226) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 8523817079) (lf 999887084515426336) (lf 8523817079) (lf 8523817079))) (node (node (lf 10403111059) (lf 6641602569237720039448) (lf 10403111059) (lf 10403111059)) (node (lf 12819226791) (lf 100064014680118) (lf 12819226791) (lf 12819226791)) (node (lf 14698569923) (lf 1103490773108179006) (lf 14698569923) (lf 14698569923)) (node (lf 3211543) (lf 999910180299456586) (lf 3211543) (lf 3211543))) (node (node (lf 84122774184073) (lf 981868290106933272) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416639157) (lf 123152148201536) (lf 12416639157) (lf 12416639157)) (node (lf 999920078253801626) (lf 7674755336560062316552) (lf 999920078253801626) (lf 999920078253801626)) (lf 3211601))) (node (node (node (lf 873787397950718084) (lf 810742494416699403) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 2617548835) (lf 1008900882584829996) (lf 2617548835) (lf 2617548835)) (node (lf 954875284410613892) (lf 1103473177297993736) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16040960171) (lf 909828289865531414) (lf 16040960171) (lf 16040960171))) (node (node (lf 647185) (lf 9060614208) (lf 647185) (lf 647185)) (node (lf 102816082665643) (lf 981883682330198068) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436465223) (lf 1103473179177041956) (lf 5436465223) (lf 5436465223)) (node (lf 2105589) (lf 855785095410728998) (lf 2105589) (lf 2105589))) (node (node (lf 10268876947) (lf 810731502521712664) (lf 10268876947) (lf 10268876947)) (node (lf 97318457409680) (lf 918836586618650682) (lf 97318457409680) (lf 97318457409680)) (node (lf 1098999269653250196) (lf 1103496271471706186) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3326241)) (node (node (lf 10404369013426501148682) (lf 810742495222071340) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 102816283967642) (lf 954875279644983372) (lf 102816283967642) (lf 102816283967642)) (node (lf 69825498701915) (lf 7305577262904345001996) (lf 69825498701915) (lf 69825498701915)) (lf 3473755))) (node (node (node (lf 10000375941) (lf 963869285364187188) (lf 10000375941) (lf 10000375941)) (node (lf 55528894275619) (lf 819754095744565300) (lf 55528894275619) (lf 55528894275619)) (node (lf 1630405) (lf 1103475376589717516) (lf 1630405) (lf 1630405)) (node (lf 62129856897071) (lf 7453223280784909303834) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1695919) (lf 116557293224020) (lf 1695919) (lf 1695919)) (node (lf 3288703013) (lf 98964503134260) (lf 3288703013) (lf 3288703013)) (node (lf 14966972615) (lf 1103489671985922086) (lf 14966972615) (lf 14966972615)) (node (lf 3252619) (lf 792726998811541546) (lf 3252619) (lf 3252619))) (node (node (lf 47832446984211) (lf 7896044216647034552344) (lf 47832446984211) (lf 47832446984211)) (node (lf 3557072917) (lf 102262635364410) (lf 3557072917) (lf 3557072917)) (node (lf 999917328870719638) (lf 666607517547266056) (lf 999917328870719638) (lf 999917328870719638)) (lf 3211569)) (node (node (lf 14832378005) (lf 8043600165833586163756) (lf 14832378005) (lf 14832378005)) (node (lf 69823216705591) (lf 1008922871609426004) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025162911) (lf 7453277316283856453644) (lf 123710025162911) (lf 123710025162911)) (lf 3457381))) (node (node (node (lf 1122313) (lf 918834384642424839) (lf 1122313) (lf 1122313)) (node (lf 56628540137507) (lf 963869282075672628) (lf 56628540137507) (lf 56628540137507)) (node (lf 120410282221763) (lf 1103496267847827476) (lf 120410282221763) (lf 120410282221763)) (node (lf 679987) (lf 7674593220167616217120) (lf 679987) (lf 679987))) (node (node (lf 14026940557) (lf 123154362843232) (lf 14026940557) (lf 14026940557)) (node (lf 3288719399) (lf 100062269538358) (lf 3288719399) (lf 3288719399)) (node (lf 123709085556881) (lf 1103489672657010736) (lf 123709085556881) (lf 123709085556881)) (node (lf 3244301) (lf 7674755358550294872112) (lf 3244301) (lf 3244301))) (node (node (lf 7896026202252887867526) (lf 918817895323631640) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015777091751) (lf 116555078336576) (lf 105015777091751) (lf 105015777091751)) (node (lf 12691792317210438565912) (lf 7453223270889304653832) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3195205)) (node (node (lf 4228112407) (lf 954857684640202796) (lf 4228112407) (lf 4228112407)) (node (lf 4362477601) (lf 1008923971792142422) (lf 4362477601) (lf 4362477601)) (node (lf 1585320401457250336) (lf 7453205263087864905748) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3424633)))) (node (node (node (node (lf 548899) (lf 83567178874887) (lf 548899) (lf 548899)) (node (lf 10625756950164884619280) (lf 954857687056285740) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 55531042021443) (lf 123153758863456) (lf 55531042021443) (lf 55531042021443)) (node (lf 55531981545509) (lf 7453205264187376533526) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 9887797121270329483274) (lf 116553870213127) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 12416491657) (lf 954862083894837300) (lf 12416491657) (lf 12416491657)) (node (lf 112713566560397) (lf 1103503964831989786) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523800679) (lf 765702102512386084) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161240211) (lf 8264916047727113371672) (lf 14161240211) (lf 14161240211)) (node (lf 35737416622125) (lf 963872580610555962) (lf 35737416622125) (lf 35737416622125)) (node (lf 48933972369429) (lf 1103503967247908926) (lf 48933972369429) (lf 48933972369429)) (node (lf 3326231) (lf 130854232637528) (lf 3326231) (lf 3326231))) (node (node (lf 101715094462601) (lf 1008889887468552216) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717040857240) (lf 7517012032) (lf 101717040857240) (lf 101717040857240)) (node (lf 14832853205) (lf 936823495189987336) (lf 14832853205) (lf 14832853205)) (lf 3391829))) (node (node (node (lf 2483101701) (lf 94567060521004) (lf 2483101701) (lf 2483101701)) (node (lf 6644097059) (lf 94566053888044) (lf 6644097059) (lf 6644097059)) (node (lf 56630687883331) (lf 1103486371437723656) (lf 56630687883331) (lf 56630687883331)) (node (lf 15235375275) (lf 7453340372176197894166) (lf 15235375275) (lf 15235375275))) (node (node (lf 647199) (lf 9060728896) (lf 647199) (lf 647199)) (node (lf 12550774955) (lf 1008905279423381556) (lf 12550774955) (lf 12550774955)) (node (lf 6375989323) (lf 1103486373316771876) (lf 6375989323) (lf 6375989323)) (node (lf 2007261) (lf 936849888703545382) (lf 2007261) (lf 2007261))) (node (node (lf 10268876933) (lf 810731504266543128) (lf 10268876933) (lf 10268876933)) (node (lf 12282405043) (lf 954865382429720634) (lf 12282405043) (lf 12282405043)) (node (lf 48934106488855) (lf 1103503968455868496) (lf 48934106488855) (lf 48934106488855)) (lf 3162407)) (node (node (lf 12550660251) (lf 8043591158634331406380) (lf 12550660251) (lf 12550660251)) (node (lf 483373) (lf 981896876469731404) (lf 483373) (lf 483373)) (node (lf 52232909938767) (lf 8191020978444014092300) (lf 52232909938767) (lf 52232909938767)) (lf 3244383))) (node (node (node (lf 13221666949) (lf 1008905281637974068) (lf 13221666949) (lf 13221666949)) (node (lf 10773348923200854310916) (lf 7527109350565335220276) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1630345) (lf 1103489670241091596) (lf 1630345) (lf 1630345)) (node (lf 69826438291503) (lf 7453277323980437848090) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 2214731789) (lf 1008923973335646294) (lf 2214731789) (lf 2214731789)) (node (lf 97318390292621) (lf 7822257256844736544822) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750412365) (lf 134701315194918) (lf 53331750412365) (lf 53331750412365)) (node (lf 3350935) (lf 7453376411968333201450) (lf 3350935) (lf 3350935))) (node (node (lf 84023517546404981246148614) (lf 954846689523925016) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1098979476296319140) (lf 963882476215304256) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9076798001593970114710) (lf 7010438362724686807048) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3326257)) (node (node (lf 120957017735316) (lf 819749698637578284) (lf 120957017735316) (lf 120957017735316)) (node (lf 96114251527134608856825886) (lf 116555078467668) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 8265145767599913156766) (lf 909828289194442764) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3457383))) (node (node (node (lf 1188963496369373188) (lf 981884783385329718) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 10847144912193109417990) (lf 98962892128308) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 13893198019) (lf 1103472078725873686) (lf 13893198019) (lf 13893198019)) (node (lf 2007251) (lf 855785095008075808) (lf 2007251) (lf 2007251))) (node (node (lf 11879587985) (lf 123154363039840) (lf 11879587985) (lf 11879587985)) (node (lf 4228243499) (lf 100064014368822) (lf 4228243499) (lf 4228243499)) (node (lf 5839167571) (lf 134701986283568) (lf 5839167571) (lf 5839167571)) (node (lf 3162383) (lf 891817192172601406) (lf 3162383) (lf 3162383))) (node (node (lf 18143619768341) (lf 954846690732048408) (lf 18143619768341) (lf 18143619768341)) (node (lf 135802102669463) (lf 981902372551442496) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232909840411) (lf 6494019600652427411464) (lf 52232909840411) (lf 52232909840411)) (lf 3162439)) (node (node (lf 10805829783) (lf 94564711399468) (lf 10805829783) (lf 10805829783)) (node (lf 5033730115) (lf 117655261184086) (lf 5033730115) (lf 5033730115)) (node (lf 141302345490641) (lf 7453232284685629177876) (lf 141302345490641) (lf 141302345490641)) (lf 3539321)))) (node (node (node (node (lf 1335429) (lf 981868290710913048) (lf 1335429) (lf 1335429)) (node (lf 15100813471) (lf 963864886311043116) (lf 15100813471) (lf 15100813471)) (node (lf 11953940565910645915652) (lf 8053981286) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1603336999258325028) (lf 828753600967917590) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 11610988677) (lf 117653516058635) (lf 11610988677) (lf 11610988677)) (node (lf 1515697) (lf 8043744285419708792884) (lf 1515697) (lf 1515697)) (node (lf 130306155323533) (lf 134702523744288) (lf 130306155323533) (lf 130306155323533)) (node (lf 7986798647) (lf 101166076330020) (lf 7986798647) (lf 7986798647))) (node (node (lf 46730922074131) (lf 774702706844860440) (lf 46730922074131) (lf 46730922074131)) (node (lf 62126769446929) (lf 102261427011642) (lf 62126769446929) (lf 62126769446929)) (node (lf 1531272257522515988) (lf 134703328460868) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3244315) (lf 7674755366246876266558) (lf 3244315) (lf 3244315))) (node (node (lf 6789122479188201341064) (lf 83570937593880) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 34638576050203) (lf 8053899328) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305037) (lf 5903624713299868942348) (lf 15101305037) (lf 15101305037)) (lf 3424599))) (node (node (node (lf 4630618117) (lf 819754097288069172) (lf 4630618117) (lf 4630618117)) (node (lf 15235063971) (lf 6863008549512073887796) (lf 15235063971) (lf 15235063971)) (node (lf 12027736550504384708614) (lf 1103496267042521096) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 129757540335786) (lf 8781541974282720559126) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 1302673) (lf 112159246712908) (lf 1302673) (lf 1302673)) (node (lf 837765199746654370) (lf 98962892423220) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 7449862223) (lf 1103496268921569316) (lf 7449862223) (lf 7449862223)) (node (lf 1720444884563640414) (lf 7453340380972290916390) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 12147925125) (lf 7896026202248525037592) (lf 12147925125) (lf 12147925125)) (node (lf 12550856883) (lf 963872583295090746) (lf 12550856883) (lf 12550856883)) (node (lf 122609976631495) (lf 5460866824533992112136) (lf 122609976631495) (lf 122609976631495)) (lf 3309863)) (node (node (lf 14698373275) (lf 810742498443296812) (lf 14698373275) (lf 14698373275)) (node (lf 1564735) (lf 112158642733132) (lf 1564735) (lf 1564735)) (node (lf 105784551419033653416149022) (lf 7453205258689818394636) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3375457))) (node (node (node (lf 73735) (lf 98962892029963) (lf 73735) (lf 73735)) (node (lf 12148056227) (lf 8264979113515059462196) (lf 12148056227) (lf 12148056227)) (node (lf 1712265) (lf 1103512759985618956) (lf 1712265) (lf 1712265)) (node (lf 202317723713616) (lf 7453340374375221149722) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 3288473609) (lf 117656804786262) (lf 3288473609) (lf 3288473609)) (node (lf 130303739076749) (lf 837769593094619190) (lf 130303739076749) (lf 130303739076749)) (node (lf 12396644407632502292496) (lf 134702523826218) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3178761) (lf 8781559999676346351658) (lf 3178761) (lf 3178761))) (node (node (lf 118207768879251) (lf 83569595121688) (lf 118207768879251) (lf 118207768879251)) (node (lf 1499191) (lf 112157031759936) (lf 1499191) (lf 1499191)) (node (lf 66526963769431) (lf 5903651732698609958920) (lf 66526963769431) (lf 66526963769431)) (lf 3408183)) (node (node (lf 1302559) (lf 7896044227642150830124) (lf 1302559) (lf 1302559)) (node (lf 860289795624386718) (lf 116556286443604) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1004422578034032798) (lf 855760900920426508) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3441009))) (node (node (node (lf 10268844169) (lf 100064618807350) (lf 10268844169) (lf 10268844169)) (node (lf 12282355879) (lf 7822338320538517733428) (lf 12282355879) (lf 12282355879)) (node (lf 1679437) (lf 1103486372377247766) (lf 1679437) (lf 1679437)) (node (lf 2023603) (lf 7453340377673756033056) (lf 2023603) (lf 2023603))) (node (node (lf 1204243) (lf 9060728932) (lf 1204243) (lf 1204243)) (node (lf 7449600047) (lf 7896161326730020814902) (lf 7449600047) (lf 7449600047)) (node (lf 6107619411) (lf 134703329247300) (lf 6107619411) (lf 6107619411)) (node (lf 3293455) (lf 1071961177267748926) (lf 3293455) (lf 3293455))) (node (node (lf 48930482233367) (lf 8043744270026546003992) (lf 48930482233367) (lf 48930482233367)) (node (lf 135802505322663) (lf 117656200593472) (lf 135802505322663) (lf 135802505322663)) (node (lf 1558295504352788506) (lf 909828288926007304) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3293511)) (node (node (lf 12819095707) (lf 94566456229932) (lf 12819095707) (lf 12819095707)) (node (lf 6644359235) (lf 117656200724566) (lf 6644359235) (lf 6644359235)) (node (lf 141302345375905) (lf 909828289731313684) (lf 141302345375905) (lf 141302345375905)) (lf 3359103))))))
set_option maxRecDepth 524288 in
private def p35585 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x197427050c987da0852863c3631f49431619680d0a187022c80650c18eee1b7a85fc195071942f67e68778a1770e4c1c250b9811206ba85bd047043542d61fd846a9fbf3f7c05d50b385ea3e92858c189042d42be3bc87858ff61e12856c30101a142ae04482fb1fc3017c05d86f70ff21b7c03a80071f4d171635e85c48ef702ec7f081548df702ec37b86fb0ff21fa436f877b00e6002421d507f81761bdc37d87f90fd21b7c3bd907f087542a6035830301a1404e03c90130435428e0f580892145429e12983b9064142961b18fb6a1470414850c3632019427e27680d0a13b0d7c1f4509b814a12a284cc0330129425e03a9095a0221d1a7f8c4ad00be3fc2849c0bb0dee1fe43c684e09f573eac05d509180be002403947018e0202ea840c05f2101423e0bc8072a11b017c0be8154a11703fc0d550898782085282ac5e720a9421e8088790a10b0ab400981aaa1071bdc05d508181761bdc3fc86df00e93e9e7d38274a0cb419405d507f801201d23f3c7fd0fce19c283ec3cf163141be02f906ea0f740443a850799f3e01e283bc17d20eb0374839c05f00f141c62758608a0df00dc038506d82fa03741778fb6a0d7017c01c8072a0d30fb41934feb8bce138a7dbc05f1fd61eec39f82730026001c7db4feb80be1b9c38a8fea9fbf3f7c13b50678b56085a832c6fd0ec71f643b14fbf81763efc10d5063820a07a4045839f06c606ac82690619fc61c7a7e1c01901763f0c365505f8f761d2a82cc1eb011241623b8c7e90ee1417611d82e4a0b7041c80e47818ece1e0282cc3d503561d943dd87229fb73f6c05d50578df202ea7e2c39f01763f140d54f5181763d4426f50558176138c7a8cf510ded414e8098214a0a3017c06a809100e6413e80886eea09b04140a9504b89fe16ac2bd50498b56304a153c08b054d411e7f1872aa08b1f643a450438f2a1d9c37a5041855240fe048874b0f761bca81ec7bb0da540ee27c85691f351b6e36d879a9eeb3dd42f650398d1e1aa281bc8030f571ff43d547ef8fe21fba81ac6ff01751e5e3fe87969edb1d0c7b68320a06708cc800d0011f4940c60ff83e4a05f1a642d886c2a05b07fc1f4502b807201d2814c49b014d1ffe40087ff1f25409e38287fb0dc1409626380d0a047134c2ed50218dc601d280fc37107d14076034820306e205aa80dc0bb1f861d1280cc7f90e85405e0be8070a02b1fa439d50138e5640463f486e2a013018c804500f8bc20862806c06101763f840ad500b8e8a3f9c1915009806a01c2376c7fb0dd9401e79d87c8a00b186c7d6c6711f5a1f22801c08b00c608cc7f9900185523ffe39c8ffd8ff61d127efcfdf0e753fee0318ff29fb71bdc3fc86ea8daf014c05346d58f0202ec36b87008d931cdc39f86c90daa1b7c3bf8fda9ff31bec05d4fdb9fb601d27fbc7e90ef53fd639f87bb0efd3fce11982749fe30fec21e4fef87f614ec2214fed820a3f727f5c071000a054a7f4c09106421bb47f3c7fb0e9d3f9626080d09fbb3f7405d4fe38fd21c427f0c7111fbf1fa437d4fdd8dfa3d8c0a947558daa1d527edc00908791c363fc870c9fb3018401b80dd02fa3f5e0388f9f81763e7c36f4fd58fb21c827e9c30b07c93ece7d987369fa307a40a94fcf8ff21cda7e6c7fb0e393f2e05f80c107c91dde3fc87769f9306b47e3c0bb1f8b1c747e1c7fb0df13f0639382169f573eac37f4fbf9f3e1c9a7dec1f907c93eee083816a8d9f1cac36786e300f13ee638987d90e793ede0a980711f6b1c347d9c7f90dbd3ec63948faf8ff61c127d6c8010fc93eae1398fa98daa1cfa7d3c73f01761b5437f4fa5846609ca7d1c10f03853e8619080bb0e9a3e7e3fc86f68fc302fc06083e88db31b643f04f9d8d1e1b743604f3f899e177a1f1c68f1e7d0f861f180cb07c1091634484270b46149a121c243048a1a1a7cdc51f1f331e6c35586db8db61fd236ec6dd0ffd3e5e0b283889f2b02742544f938d1e1b0a7c8c7ed0eb31ff43ac4f8f8d163e3a36ec6dd0fd61aaa7c7c33706b1278e4f183b313ed3e3634786aa9f173d740174f898f32147a7c3c69b0d851d76400875c9f0b04ec0eb4f838d1214042d2813b0a513e060a583668f331fc43cc47a98f5220043f5479d90021e727bfc6a10ac2052c29e4f7d86160afa7bdc41b00321db43fc86c69ef3190c2cc847309451f763ff88010fb93dde2f58f758fde1fc43e143658d360f1c1b24f7389ee14727b8c5470a7e04622aac4090aa93dbe39b8f6d8ff21d327b5c0bf0186176a7b4c4cf040a151c2eb4f678012001400084af0a6e10ec0aa8f658efa3d8e3ec87129ec30ce41ab4f5f819200ba7aec23d047e1a1a7adc4d301a138462cf84a49c0f13147ac4deb9c2237ac29b8e069eb307ec2eb47b38ff21eca7abc59f09513d5607b832e9ea7137c3bb8f518ff21e322ffc3070cb51556264847c8a9f155433e854e8bfb17fc2fe86ba8beb17dc2fa86ba9e9f11342a745d988063d3a2eac5d9019a17527a7c4911e9b130423e4f4b8d2a15ac3554f498b4e1aea7a3c241057d3d16354861b1e871fb43e5c7fd0f953d0627484f101a13cfe35486c11e7b1fac79dc8010ffd3ce634985630d552fbe79c8bd10ab62fba79cc55f0aca2f1a79bc6950d553cd65b883bb14293cce2828507005d3cc6120830905013cbe2d584ff0af1) (ReplayFast.packedGroup 6 0xab43a387450e961fa43fd87bb0dc61cec37c87610e46443c842810702d6081488f80df01763fcc88e83ed1d1a438425d8e891d0a11348158e80a23b033406581eb05e20f5c32a865b223a3cb288fc20503d60bc46b28d9301c60fb405d83d7223b16ec0d7510f85e208cc08186fea10b0bc40458233073e0ab43a287fb0e9e1be43a387e90e7607ac03180691a9a37bc06f80bb1fe641a4255864d1c1e196c065910f02d51c7604582f100d235cc7298e6d01be07ac1cf83ed222a37dc083816b040a3b1c88e87fb0e3a1d14842511d80be1be4394876101760f5c2da821b2237062476251158306400410a511381160bc439f8433222608cc88a8175032a063488c87e90e8e0ab41cf8e5aa2331b8c6bf8dff222f037c8045115846607dc178806902d603fc08386ff1bda396c6b0803501be08cc04582f1212e0aa416182991c9d425e0319096a2271cfc2198d731ca6444c0ca8eb4a22707dc034816b020e37dc01a80ff20430e7c0f580df00be022c81081aaa21f03fc17886fe8e7f1cfc887511180d207dc0c9816aa1170224845510f85463b8a826d0ff02d51cfe219873f209a431a886c5e51db5441e16080a70b4e075a863c2a31da14136863904ca20b0aa43a287fb0e9e436a881c0d922030b1c87e50ff81fe1bfa87ec08b073e0ab43a587bb0de61bfc0028090a1b70bc486d504da09a08cc045806305e207ac1cf82ad0e8a1d2c3fd87bb0df21ca439186ff035e03fc08182a305e201a46ff8e7b031e038c1f6821902d602ec10285ad1e1d436e07183ed0641433e16382c31b85431e034819303ee05ac07f823305e21bfc826c2a31cb51bfe04581eb073e1bfa39fc2f11d52394c0f5839f0e7e39b47f3c3ed01c60e7c1788fe71d6940fe2f38ec6a003022c39687290fb21fec3a4871d21093f9e04582971d2608c41618f6d05593e967f387448e7f01a40fb819302d600a400e80ff0222041c3284721a07e0aaa328c08b19a606ac39087d90e920ab4155823105823a4c14b835904d510ce32884330e251cde16182971d411c4e1518ef8886710cc72b8ead1d9a38a404481eb073e041417d82330dff3e94156443385e21c4c86390011caa389c6e5808903d604141b1843309b33a5414b8ed088670364031822f05a200f4139873f0e6e1eec3fc86ff0da61bcc38a874d0176006404a815b064610cc26c8ed708aa3b62800d04d06c608cc045806305e2433c6de82c72001433e1b182330116018c178839f2209431e1788ea91ca638846e4808b03d60e7c08282c720cb0aac7d2d0db0e951c4e71b8fa51caa389c38990651ce605fc76d5065839a37e40bd8eda8e270d8c72387130fb21cf41788ed100c60a5c8678e949f4b0bc48328e1306c608cc04580631f4a1cec3f4874705520b0c847ce4f052e396a832c2330116018c178839f055a1d1c3f4873b218e41361518e2e9c8f07ac0318363209938de71b8e529c0f17e47034e379c4204140f58ea9073e022c17881ab0e421f643a482ad04623a4c14b8eb48ca3194475f8ee71cbe3b546c18e371c8e037c0318079206704140f4901781121b7c3fc871b073a06aa807c0df00f1391e0c08f208e23022487f46518e2219447568ea91ae6394c710808b073e07ac08281ab01be017c1cf808b05e21c7c39087e90fb21b8c3a482ad000e391c80b8e6c9c8f017c0e6908f1bed38e671c900d02b616ec38a876507b138e62dc85b720ca0f62328c71100c60bec81983631c2638a46ac8e27011207ac06f839f04660ab43a387450e961fa43fd87bb0dc61be4394874f0ec21c8c05d84ab217215d471c8e4521fa385c1f6906907ae1944723865b0196403a87ec1eb1c7702240e681ab0206379a71cc0df0176438425d8e411c7611348158e38a0670bec8198d611cae384c06f81ef20da3edc726817921eb07346f6503385f6018c044910703d60bec87e8ecc8e23440438890331d5a3aa46b98e531c423724178808b073e017c06f8033058e0aac3a387e90dc63b140c08072a0670d8c87a8e128e2344048199101011207ac8818ead1d5235cc7108dc905e20e7c02f82c705561d1c3f48711209a442e0c08ec4a20707ac044806305f6440c6bd8ecd1c52373c1cf8233020a035401982ad0e8e1d143f487fb0d9a1c4439d86f90032056c13c80bb086b0fcc21a853109564426776844b80da112a881c2fb00c602248819107873e08cc882c2ad0e8e1fa439d8fa4a2070bec0f590fda1fa389a880cebf1dce397c76a8d831bba018c17780890466037c01982c7212e0aa2819ce531cae36f472a806305f6021c1639032a1ff06cc82282aca1fb35e406f8fb721f7060476d5021a0421c7a87cc5db0bba14242c850f78c8a0b92822d0450e4143d6044806305f60d8c7148d591c4e36ec06f839f046600cc84b82aca0431fa481047658f761d92879ceb506c638ba878c5b114351e1e3b38786a1df1fe438d50ed810e0364168803d012140f600c903d0e7d43ae015842ea1d3080486a50e780d607dc1b9816aa1cb07dc06850e3805a10ba80dd01b0559403e80785da84eb018c13a50e181ce12c405d46fd8dfa02ea86fc78d09bd437608181aaa0c7018c83150db8f761c8c0d550d980c60d8c7ef50d781f6130c06850d581f6434e26280d0a1a33f6c04a50cf845e09ca866c0f301a11c263ec8708a197)) (q (ReplayFast.packedGroup 6 0xbbc03c835f04661cfc39c8ffd055a0aa41618713073e423a328ce531d7e3aa4756839f05ee19446e482c701b20aac3a390111d6a1d846b98fa7806601d23b0cdc901b23aa41638e53052e3a4c1188f608ca3394c75f81eb1d520bdc1cf8ead00f20d7c3288d731f4e39b41f683d50ec23ff4156801320b13e9e7d38fd1839a37da7d3c0351ca6040c8104e37a02201d2328ce531d7e07ac75482f7073e3ab403c8e371fce011c73681cd1bee040c37f822d0ca20db475a4f6d80be403a71cc1f31c711cee02f873a8e470bb43914f6185ee43f2798c0871fd13c8e04390d09e3f018c7d34f1b80c63f7a778c0e721951b2603286c89927078c7ec480185ee1bfa3fec0e109bd1fee2588fea8ff30bc483447f1811a42d22e2c4bf0b891fa617d90a28fcb12dc7f747e3810e41423edc06d21ad1f660f1908c8faf078c83647d3810e42623e7c2f5200501d602f807480ef017c03b407380be01ca0d5c089035509ce0318272812b021c04a4099810e0262154c08b055106b604481ac836702240d9443f80ca10fa21ec06508790246043809088d30234234443b80ca10ea221c06508851106032844084f3018c13c427780c609da0adc06102b50556030815482af01840ab415980c205620a9c06102a5119e04684668127021c0494097810e025a3e6c4dd09110ab604582ac88d7023423542ab81160aaa0d8c08903611f1e0ca90e68f3f1fc43cf47c58fe21f323c4c7fd0f111b363f486cc8f471fa43d147338fd21cca383c7e90e0d1e0e3fc90828d8f1fe4363476b8ff21e0a3b4c76b0ed11ef63e387c48f631f1c3d8479b8f8e1e6a3ddc7e30fad1e2e3f1878a8f731f8c3e74671900219c23d3c8010fa51d9e3b387bc8f4b1d9c3d347958ece1e523bac7670ee91dbe3dd87da8e6b1eec39a474b8fb21ee23a2c7d90f491cb63ec872c8d971fec36547318ff61dba369c7fb0e6119c63f2867080331b4c00c46d18da20062366c6cd00311b2e36580188d8f1b1c00c407181ba017c0384743873e07ac17b83d48e7f018c8594737820a01847e846f783c21bda1adc68b06b50a0603582808a531a24294416b80d205aa0b8c06902e105ce034817282df01a40b7416d80d205b2297c6890a5d14ae344852a8a4f1a24293452d8d1214b21acc68b06b10d76345835c86af1a2c1ab46e38322416a219c68b1ec10e6e0358f3081770c4c8124079886601e475f8ee7073639fc72f81e10176360c37c8e030dc6064477c47239eda0aa2371c10700c601a40b582051e461b8c382c1891e411b8e071900f0dc61fa439582170bca3c8237cc1e107de3fca05dc0bb032e3be205dc39b0e0a380c73f80bb030a3c8205dce7f1daa3b9c3918e5f01c60784119808905de018c15487450ff61be4394874f0176085c19184db08be3c7a382c0691dce39fc0718e5f03c23b54119808905de018c083816b040a3c8c38286f90ff61d1415487238e6e3be2382c0bb21c212ec78f84551e350e6e1cd81951df10e6e7328e031cbe1c4c6c180351dce037c08181f71daa08cc04482ef00d205ac014801d1e42061c80486df0dc21fe43fd87430e0a0aa409282c105860d2c1358ea0835f061c7904079886601a439f80790736395c6bd8ead1d9a373c04481eb00be0bec1cf823301aa0ab43a2874b0ff61eec37c87290e4602ec8458ee30e4239d437b81af1bf606440b5820519263bca390c06903ee06540b5439b85e20e6c3908e531b7a39547268087058e08cc882472183d61c840318ef11af2372c73980df00660fb438d8071a0a601c2778c06301120bc41cf8233055a1d1c3f486e31de2037c37f800500e244046df81891bc53bc617891031a8d1c8604482f11d5235cc6e4839f01be00cc163872087373bc472a8ea91af239946fc839b1f77061c76d439b81be07ac044810307353bc673282f101163bc46f68e531ac236f401a823301be0b1c84b82a89de3022c73281f705e201a40f5839f1de208cc15687470fd23eec0b58175032a44627ddc2f1046643fa778c08b1b9237dc163810320c939960fb8069031a3eea03cc73f086601e472b8d7b1d5a3b3404481eb073e017c17d8233055a1d143a587fb0f761be439487231dc61b3c73a80dd01761bdc6fd81910dee37ec08380dd011201a40b582051de606bc649c5ad042e062477846f781124372367c06903ee065482640798e7e10cc03c8e551d5235e40f580630dee39cc1f68ff31bf21b3c0c88ed08e7717a4809471d8c2600ba367c10700d205ac367871b83123b6a367c2051dba0fb406f86cf221a086a367c0df0d9d1bde37b81951da11bde75481f700d205ac0838df901fe3b6c0c380df03d602241cdd0090dbe1fe438d839b035501e639f843322261bdc38e80791ac239348158ded0322396a03cc23300c605d404582f1073e443c15687470fd21b8c39d81911cf635fc06e80788e77018c0ba900f1a991c761788d731ca639b406f81eb073e0fb488a8df703223ad237bc0690e3a018c119873b1ac239348158ded020e05ac0b78e5b040a399405f8107009e0fb40f280df01160bc40e9911f0ff61d1415482c10586029c7278355028a324c05d86f70ff21c9c88e4c938a02324c2588e610936149a88fc729223b0854842c1891cc540ae1f681e51fe7037c0c1905320111cee119806301160bc403481eb073e) (ReplayFast.packedGroup 6 0x1b9c83950e181be0bb41619096a1bb08cc1768f6d219f1b7c7e7901904e60ab41af905987320f82780c68b072d067611982ed033a0b0c6f98ee78206445c01a8d6f8dbe1b8480c8faf1fe60ab20cec0df04660bb484b82a91be61d1c808911680333f7c1768079003206746df8d65058e036486e419d833a03646a382a31bad0676119806305da022c0ce8d47058e1f3c154900b0e8e3ff482f90150de609cc87e835f1cca35640f49057095619346ca849f8626196a0cec2a305360bb48678dd720d23a7200cc49f00f200640ce81cd1a9a35fc0ba8d6f1ab219461b886509adf05ec6c8419d9fbe0a6c0ce438b9bfe38bc0bd8f0c833b0a8c22b845d033a0b0c74e419d8466018c176808b05521d1c0e68dff1d3a3c1c78081030082438200cc01901b20e2c6df8d47033a0a5c6eb473387ea10f20cec0d905c2433c6eb819d12220c7c48e438b80320e2c24fcd65054639ea1c5c0e701a63f7c03c81f9071630f46c7873300a23b9c16080a7093e35bc6bf81f9032a3564865835f205618f2773c0791fbe0e2c39980e71b1e02ac069823305da0aa43a38fe31afe30f40fc81cd1a9a040c6b781951ab236440aa85310a6a14dc6c98d89098a381c225859b1dcd35be82c85fd04551cce119806305da35bc16187cf05521d1c80a827306be1ccc880c1cd1a991cce1768d6f05860aa43a387331fc6039c6c780ab0116040c0208d7f0d9a094c1f9834b072e06546ac81550a6210dc6c484c3089543fe24f80a68717039c151845f1e1500667ef82ed00f20e2c00c8dbf1aca0b1c86ed06921b9370e1018d87820e05aa00cc23300c60bb40458dc31a8e0b1c3e782a90e8e417c7f190150de609cc1af90fd1cca35640f4810502aa40d429884390956362422583f30802006401f8d86a1fb351c20b8d4c9b87370c14d819904660bb417090cf0f9e0aa43a3901504e61a7c1518dd71232247c83490178c1a3d126e1cdc3052e375c163823305da405a6e1c0f10466433c80590e7033a370a873c1f9216b08ac2d081da9b8708cc6e182ed0636405e154905f0de642d26e1c08b202e1c8c1638dc2a16b37fc6eb8417807602421c5cfdf00f2105c02781cd1aca03a485a80a721ba08cc17682c305521d1c32190150c7e09cc341835f071542d685a860f8c8a0b8a20bcfdf0c1e105c6b2500b85da402c1544417882e37ba870c3f50d99105e0818416a1bb42d47334417a16a105c73350b5852e39ea20bc23305da0b0c3e784170551183e7ef80790c1e35fc6a682c52169435e32186baa16b040c0fc823300c60bb404587cf05521d1c7fe905f202a1d3c139832306be42d40ca8d5903d240d4326902b1b2942d611982ed05521d1c80a827306be3ff43a783230f9e30f407581f90456105c6b790590bfa40ac6c7865d1b29105e11982ed0e8e4054139869f0e661c1c82f80630116105a307d0b505860a8c30750d1805204441ac826aa1971cfc7dc8736a16b3f7c119806305da022c3e782a90e8e417c3838733202a09cc34f82a31bfe040c20b860f85363a7220bc0410032094c12b81270c1e0d3420b861909f63eb2801c39907bd3f7e7ef8e6d00f2400c6b990b51d69431e8088072a16b038c8468df70dc638840be9032a1671b7c8395033a06641ca814c0ef2051428e15490998e8e40448395097846200dc847c2a9212a01ca846c1e1030600d4845c3ef00e1405e04582c304621c8a7efd0171fbd41b61af83711c4205e439b4ec5830e3b127efceb51b9241b474982971fbe35ca841cfb500e53f7e01980d9058e3f7a836c0d9058e0bb4834c03d0462414e154905f0de6024280bd01700f2414c75a5065880e1014343505b83da1e0a82cc05105be190c053505386be0dc40e68e211bee0a8c6b980df02f200d4828c0731f6a1cda80bd0171d69413632e84b309c140ae18983e6a02f400c6b980df00f23f448158195202e3882815d0171c421946328901ca02f00d408181e902f2405c039502181be0bb401b82c30462404e1548e370e8d400e1518eb49dcf143c2c8465182220e2e1d783e080f301e4328838b1cae3b34773823305ee3cc61cf870586be3f6226cc2ef01b200f41688f30871701e4328838b0e0a372c76a835f09b2400c6bc500f9f3e445a804cfef02d9400e1f5803301b20bbc1698f3089b3136406c82ef007a08bc16882730e721bb40484fdf812238dc377438b8ca208cc177870500f20d7c1c58dbd058e0aa43a390150e7d0e2e11982ef07160ab4154839f058e3772382c65100f20d7c3828fde8e2705f439b47058e26194403c87051caa3b546bc81eb200639cc38d835f1daa0fb4177900904e6001c03850099daa0fb406f873d0e5a0852801c1cd1bf23eec01a81031daa07ac88b86df0dc243bc7d781ab1fe70ed40924feb84e63ea437380748e0b1944389807906be3fac7f98d831cfe1cfc7d486e70e093fd60ba90728e0b1c147b64ff384660bbc1af873f0e721cf47fe872d055a0e7c6b08e4d01be0fb40f2911c9fdf1a8c1c24feb86be3fac6c180df0e7e3ea437381cd1fd2380a7f5c35f04660bbc39f87391f523ff437382ad073e35840e680df1bda3fa601a80749fcf040c40047138ca201e41af87131fbf3b9c72b8ecd05ee0e7c1198fd9855a0e2e3a3901504e50e0e1c1867f07151c4e38990c68ec33fd421e47138ca2))) (q (q (ReplayFast.packedGroup 6 0x1bb436f870d03f2022403181e9020a41440aa878306be1d7c76c80f91bc237e40cd822b0bf23b6c29a8edc9bc304941de80908ebf12cc8158ede886b394c7ef8ea8833b01e4151819d1d5a395c7668d7b1d1a39d47768de11dde03bc77680dd03c2022417a823300c60efc77580730dbe1b848778fcf20321e0c7d7873f1ff60ab425583350d3e10d4714836700d2080c371875f01a237ec3d583130206049c77a86c7035a13ec25f8578886b022408284349dd703bc17a8233006200e4775849b2206029a21ac2f50466018c03986df0e1a3f3c3c186c702aa10d47fd4eed830605f46fd86e31c51378606e81e11dda38a410186e31bc237ea7f4c5e9042d378601a80dd03c2022417a80730dbe378406090949ddb04140448fe900723bac85982f500c61c343c18155095612bc29885b71dd93fa617a823300c601cc36f870d0f061b1c0aa84ab095e0fcc29891089d1b395c7668651039a38a46fd8179006a3a32779cfb904f13b9e0aa8ed79ec61b42746c08903d204140fc82f50466018c03b86df0e1a3f3c84a86c702aa3fec06783f30a6210dc8844de181c20bd403180730dbe42543c180c71de506761518079033a3aa472a8d7905de022406f8de11bf21b8c71381e9020a07347398e8d05323a52746c17d00c608bc837803719261b7c37086cb09561c347e783f302aa09d4298843708963b5a730c0c1017e0f9a6f0ce551bc242347394de19bc23b6401a8e550206037c04482ef00c607e43288e2703d205e4828911706be1b7c38690ef0f060554298902b1dbe12fc76e8e8b1c0d378606f8e5501120bbc0318e611ce607840c191170dbe43bc3c186f71bc20e647e54e6181be395404482ef00c603ac6f086511c4e07a40bc900e8ca306543284de1a26212bc0368ed69adf1d1c1f08fe306be1cda0ced133054601e46b7819d219d12760be849c833b39846b7913300f237840ce86e31c8612761628ee6833b44e40ce8051041203bc86e82c1014e12740eb4d6f9ade44da730ce6101d644cc15180791d1a441c6b08fe91bda1b8c709817d2145441e73080eb1d1a44cc03c8de1220e1b8c8518e43831205f47215013a02601d2883d1392147034c05f80c12145404e84a86de9d1b00647264e61a02605d489982a300f235bc0718e8d1ac239847f48ded0dc6384c73181e321c317a483990338dca1cb410b4e8da02635bc0ba913300f23784746804f00a20672746c1751d1a1b8c8194ee781c63b9a746c0e3041205d411991071d1935be0ba913304660bb415180191ac239340cd81951bda384c01a8d6ea02744cc1518079226e404c867cd611fd237b43718e1302fa433a7f4c23305da060c88b86df20323fa2809d137226601e46f080e3046644ec371903302fa404c14c8e1aa0270bb41618037202540ce14c90e101c640ca89dd1390532067282cc35f20b140ce8198e1aa19f038c839823305da433a89cc1831c1706247055137a26608cc17682a300f200646b08e4d039a37b432880351c2605e46b7c1011ade445a823c5e50a6a085c8238154a2673f7c7294fc181ca3f02779c4b12266081c77951358a76056a899c4ab096603441898ef4a26312c489882071db944c625584b301a20c4c76f512f805209aa896c51b024d41060c28f0c9f8317a43c18fc09bc301e47ef80191bc21b8c1518d59208244ae0bf8d90a08301e47ef80191bc21b8c1518d59020a078411982ed2082416682c9044a247081c81550e782aa41840d6504186be0dc48658d589bc308cc1768de11fd30b141544de184660bb43a38749202a3f54139835f0546353482c86f68b6f100422540199fbe08cc176801901be16dc6f090411b7d37862db80191fbe01e46f080c101be08cc17691231fd241046eb4fe99fd207e406f82ed0dc6425437590e722530b1c893c03301213fa60fc80df05da425436f91271fd236c2893c6df01be3e9a891c1f901be428e17690b3212b08cc7e7901904e60ab41af90029bc316dc00c8fdf00f242546f0508f858e00cc8475095846642548518dd70dc6439e6dd8de38302378a851c233212a037c6eb86e31b7607a408290cb06be41cc36f90ef20b206aa773c2331d1b0bb48514de18b6e00647ef8ee702ea3a340ba80df0466018c176808b032a43741638db11b76378c0818035222e07a436f87830e1a1b1c255815507e614c429b844b1bc1437611982ed05521d1c8088f6c9dcf16dc773509581be0bb4820c08b058e00cc8204ee7a1ce01e2746c23305da375c6ff82c7222e425415445b7a1ba16dc73d4e8b8aea06b22dbd0dd00f200642db8e811bde1b8c744ce1703023a2a740c1871d1516de86e80191fbe01e47738e7b21c2399c02880df00c60bb404586e31c2e3a2c89182c11d0202fc2db4e818dc6385c08281e900c6022c0539127040e3a3429a81551ec61b9437e8073096200e4744849b1d01449e031808b0b6d4496298844a8b6f04140f490730dbe1c34877878302aa06b425585b6a24708cc85145b78b6e14c42ba85df1d1941160d59045055944661cc81aa9dcf437400c8fdf04660bb47738deea1bb00647ef807921ba44640e691219bfe061c786511f9eba09aa88ec0751f661cfa88cc175039a4456328910fa21e444e0bc81871c85443e6f3910d8302382a882c03700e9440e16090a2a09b037c82650fd9f52) (ReplayFast.packedGroup 6 0x36266c48eb49b7f1e0421d4d89803202a40ce8d731d8a37dc0e68dc91b7e3afc3718d889b7f0bdc3af8edc9b13442c71047cf81160bdc7e2470581160bdc1cf901a85933ff415640a9803202a414f8ed081530064054829f1cb502a6164908901aa03740568e53003202a46df87051b1237746eb86e30f9e36ea6c4c233073e0ab43a38fe3202a391c8348dba8e0b36c408187051bba07e41828eac8e0b08cc40040a98592422406e80ab015a394c0548705039a39ec11986e320b2385a382c0a90592422406e8e53046602b40e68e7f073e0ab43a390111002001403b4437a1e63be2054c2c92112394c00c870501ba02a405580ad1be637bc73d803502060c1411990450732362470b90cb06be0f7c0668edf0466018c3868fcf0d8e05547fd83f30a6210dc2258e849be702b46f98dff060a07e40568eada12a1b7c7564df3860a07e484a86df052237cc756c03500ed37ce6f9803700ed1c161649089015a394c00c829f1bfe00d47568ef88d9f08cc1cf87050d9d3ab6119839f1d5a0ab2846c5010a4d416608290592195422e16e90fea1130064150829f1afd41b61508d7ea0d31cfc1af8e64a0c70a747f3cd831fce3532829c4f90af10b261648ed1053e00627d9c22f20de384e7d98272873b0cdc1ab42cd853a3b42164ce5300320b34164839d1c260e7472d80ed0522393c18282f51b2a425a828c4cf089540fe2588782873b08cc17a9099073a0ab272fc069040603421e6c5f904550b2616682c90032394c1e68e139b7a0bd4119909905520b2c72782911cb50f3672f8e1303ca39341e686df00e600d487a43cd85ea08cc7e790190e7e0f341564e139cbe384c7268e5b05ea08cc81f86df0dca3f3c80c872d0e7e4224156503fa0de0a447274e139cb6397c17a8233214a384c0ca81cd1bda00d403986df1f9e406439f82ad07820f3c4b3500f8066121c805c0732003413c0494fdf8dd23eee3ca84e29f4f3f9c6f94ec9840a05aa164c0191ca60b3476482c91df135be183832e85933b241648d6e9eb7190c31f42c985ea0b2484b4ec985ea08cc1cf9099055935be1488ea0859b394c00c82cd0b5a0bd41198d6f017e03cc07b8d6503c23b24788cd591afe1b8c6c48d4d0732040c8224ec983c20c1417a8233020a41141cc83e49adf0bd411982a11ade35646bf8e9d8dc636246a68399055a1d247ea86f70ca235926b7c10503d20c1417a8233208a0e646b782a91b2b0b041974d8984060c1480f47cf83f20c1417a823303d20414822839907be0d7c86542cd9ca60bd4119808b00c6006416680f301da03dc07d8d611b0635946a38ec91b1e0e7c8009045055a3bb410b80051ffa1bac82b84d701250b3600c82cd0b5b358414e8e5a859b394c11980190b5a1f3c6c182cd1ec11f3e17a875f05260a7474e45ad9ca60bd4119808b00c600643e78ec91e1a360c6b2839f20c640041568d59042e1d247fe80690bc23f5482b90b9095615d42d68d93040a3da40688d89060e12f46ca4f0d854200623e7ce5304661f3c6c18d471002040c88047cf9ca60bd41198f0d1bba0e7c4009063055a03fc6dd8747222240543e74f0d80320a7472981cd1deb3be41198801020637fa777c65b1b293b6e03490e49d9307ac0f08e7e9ca73aa40ce8d731ca6372406a803300e61b843768ec7859a0242761c0d5006601ca749c2f91ff1394e00c80ed033a35cc7298ea91db639b406e8eef1d7e0c1476180371d260b6c1974ec381ba078402f808900e61b7c37290110e1a43bc39682171d86388408287d90e2606ac0d685ab06be0e64763820707bd3b0e034820301a212ac7fc82f91d9202ec24e903f1d853bbe77686df00e6001400388009ddb0e7c17b90ef20323b6400982ac9db73b6c75a4eeb83f23b8e1828e989db706746b98019039a37dc01a8edb1dbf1b7c03b4edd85223a4a76dce5302063aa438690ef1db23afc18281f90ca241b471083df03d2446276cc39f03d606aa766c35f07cd3ab63a3901100ed3a661f283e7067e0eba0cec19d1d6939d6182820721a9395e103849c9cab14041224e298bd2137a6fcc3f50875067614e8019833a00647714dcf820e05ca05dc20300d202ea3e7c35f0e7d1be637687288033067400c8ed08c9b134c24f449d86263d6a21ac091024a1c1c3774019833a006472d407983123c3200cc019086a067403c81e101c60b14119808b05de018c154900b0f9e3ff482b84ab0c9a127c788419d833a127437c8eac9af743bc0d6475f859641a237ccecd04660bd46e782a31af61be416582991d311be601980d520a512760ce8079086a0bbc3af80e3093a39546de8233058e0aa43a390110df237b43718e1305463584019817d00e51be6071803b1c51127673a849d1b961be40c1817d1bf21b8c71346f980660784845449d85de08cc24e80331cad127637c8db10dc612746dd4e759cea0a8c6bc4e8d890e024a73ace75000a08cc0f082ef073a411273ac23305de395c1518d469caf038c714c2c720a51d7e21a82ef033a1d7c72a8dbd04660b1c06c82a90e8e40447148fa71ac138a614b90691c9d1d7e21a819d00f200646e58e73054635e43af90fb1c4e1b8c6fdcfbb1bf1378636f80748ebf0a8c6bc803301b20bbc03986e11f5e1d7c7138371032a1b8c3908df901fe04941a583968ebf00cc03986e11f5e)) (q (ReplayFast.packedGroup 6 0x363c28185011bda239c46e87ab0b5e157c70dc7c10bd5370635181650aa1363e2be89070d1e16940a1813b10be209c2b586ab0fea1ef41da85eb112216a42d788e70f8706fc2c6457d8f8623242be855f0ad623747c188268afb1f0c46480870afa239c6c785a90bce165c281858d039207146e04d8f8f862324483868f0d561fd43de85ed0276386c413457d920e1a3c044808d0b5e363c2be4e218b4a149a70dc2111159382e4738e038b5e15f26f6c089011a13d42818dec8f87241c34785651c0636243e14e038236159470788e71c16380a707c089011a35fc706c4f91f121eb2705c5e70aca241c3478e0b11221a9c3f58f3b0d860f0c4564e0b8b36179c1048565120e1a3c0df81d9009e2036355811b120e1a3c40687ed0fd61e5c79d851f0d8613d41df85910756042c1a2847b005d380e2b28e030bd93816398878e9c07241c2d888dd0b5e239c28485a90b3616340df8d83112137fe3e087c30f2e1fbc28f86670d5537ee20a86189bef05042964df38aca147c28e811b082a37be0ee84a9041213542f94ded8afe239a6f3c227043e03426f1c14306b5377609d85289baf022404685950b3a239c6bf88c89ba30adc31d4dcb856e0ea26dec85f077222b26cac08d010e36526ddc3bb1159365626e848a9b27412c6c7c7ad1b131fbc3554d83876622b26bfc4f90afd35e618583a5205935ce031877f1fee3ea47fc800f04e9359604684b90f05358607580d09ab316642c84d4d8dda1de26a3c0e101aa037c6e84801887a1d7e86080748e87133c0fa853f0b0a089c2eb471b83f603e4869471180c214ec3f28f6502b51c1601c86ff81be01d237cc5a103b91b3e86080728cab043c88846518ba214242c546078c8e129a301c6070d66180a2ddc0910df2085a2d6c3ed03ca01c21c5c39302e50b360f7836302a5083e06f82f50466423a0d7c5090b2a171c2c540a9834e05aa03cc0db007e121c04a4019803202a403c8ea9059a35e40d7871b1ce506be76882cd1af206bc10780d5039a372a107c1af059a35e40e68dcb0066083c71386e31cca3b541af82fb05223a541178fea841f0b3487d8d78835f0b346fd8d78833b022403182fb03d63eaa03cc0a90032067403c820f01ba03540d7829f1cf506be0d7838b039a375a1ecc1f704550e2e89081af835e36f40e685bb1bd906be17a8233035e07346f18dbb0dc639947988ddc835f443c17a86510d9e06ba107c0190b5a0e2c03c819d015200641ec820f1e1a35fa107c0ab05ea08cc0ba829d1aca083c32a8d590dc6041c6c1839f055a1d243b1874307ae0d7c0b580cb019a08146c986bd1ddd195614e912a87b30bd41198e6d053a38e21c5c01920da067417a8233003235841c583d91cca1b8c14e835f0dfe360a1ecc019033a0bd4119838b07b20a7474e438b8716067400c845f1ab23bac08282331002360a1c5c07900320e2c0728d72871701e4054801907161c1432a8e7a8e0b1c140e68f0b01b6375a382c29d1b1e036c0e68d4687170e2c382871102f60a746c84711853a3562382c29d1a99195614e8d6487b308cc8314079815242241ec8079210a393203cc3d9211202a432a80790e0a1d7a03cc0190152067484483d90e220624790871103120e7c11982f5055a1d1c808807905224414752471185ea08cc73f839f055a39ec38887468e3b185438e475f9c863a22388d0110522441473347058dc601e603c8e7a8dff0e7c7ec46558caa060c74046559c1637ba1ecd089033a0bd4054801907b216ec6f68e5b039a0a446de875f1c9d16ee0c38e6287b3006477580190152067484486ff1b120a7c1ec81df03ee07ec77c82f50466018c045839f21e63c3c3888e2e87b303dc1198175045607342fc8de71c5e39941af8ef907b2375c1838d951ec10f6617a823300c60e7c0f58705055a1d1c3a490151faa1d8c13c90b907b216ec32a8f2c9bcf04140c08e0e9b130064054819d21121bfc7758d891be6077c0fb81fb1bce3be26f9c1751df208cc03181eb0e0a200407f81051e16388471784b102da151c7874de785ea08cc031839f0e0a0ab43a390151d0a39026c4c2f5039a37cc17a8233073e200415681050e8e40548348dbb0ebe0a4470d46ff8dfe36240fb8ee31dea1bfe37f8175222a08cc0318dff03be07dc0fd911305ea08cc031808b1c06379c6fb8e0c8e2304143884dff9bfe03dc0ba822b0fb617e471d8e031c1a38140f584bb0e0937fe07b817501960c1c11585f91bfe38ee08181871c1f20047904dff9c06383c70681eb097e1c1237fceeb0dfd36266c48e2e8dff1bfc77a4d8982f237fa37fc6ff03f20c1417a86511c76379c01a90128dff0bd411986ff1b1237ce1488df29b130a446c44e3b82f2443237fc0f705ea08cc03186ff035e0bd41198063073e07ac38282ad09561d1c3a490151faa3a1471d81f703f6390672084b11c8938ee06880691c753a161b1873e8dff0c1c37f81af835e380a37fc1eb0e0a1bfc0818e090966383a736cd6503c235340bb8f111fcd394e16487389c7337fc8208e7a9c433be47858f07095e1c1270bc305065d37de1cf810506c61c4671c87109ac30a746b04df39bba1d7c7504d8990023e9c081875f1b6135ce6c7829d1e150676054819d1ae6362488d8e6c9b93103420586869b1306746b980a91b1203546e48ec51fa1) (q (ReplayFast.packedGroup 6 0x464e29d8154a323398c32e83bb0645463e0f79160a307078c06e9182a31b022c11986caa317035c04951898d460e3242fc5a510bd461e09387070e3d46161b187d6a30705f4819d03300e546061688094a2ff1fcc356517d86be3c6a8bdc22f04e5223e1d9888ea2f3192c31351778c960f1c7e251758d0a19fc2ab51738d261aaa8b8c6db0a3945be44e83b9109d45b606f82ef0f061dec36f800500e545ae1198f1e9ff70bd47fd51698ffe40e28b3c6d30e9d4596819906e846b08dc11a8670a2c719c43f5516185f642928afc68f0d7d45762398638a137191c84d515b877221828a1c22f228545667ba86aca2af0f0c7c9515587f6119a809c1e92025200600b80071001454e39886e0a2a3183430c507b8dbe1ddc21d4d4d9a9a024a738d06f0dbe09c43c14d99a0f60c8a6bac06b00d2019c6ba8e2302fa39c26c6c5010aa53576036806900ce36646ae85371b19453e6c0817f1aa9453613c8fb902b5452e1dc883ea2930ed440a514780d601a419b8388a28b1b943be9091a12210ea8a1c2ef1e3d1b263648274a28308bc89fc2fd04e944f67108144a27710f405c8274a273137c71bce370f2144de24b9133880611f2898c577036544b60f4810502b544ae03081f120694486285841188221a1a88dc18d02d9445e2c38554a22b0bd413c51138c621a1a888c6011dd63d02887c1d90df2443608481c2a21701a406851098fda1f2c30c51078d221a9a881c50122031a8c343466d8cda0d427c8c6a30aa10e461c88f8e8cd319a43dc861b0cca19b43548f9106a119a63ad87f306a219a4354461f83f23afa28cc66b0a32187a87fc6b903b2075c02780a6a1f711cc25350f58d461532252c6b30d6211b42524135867a04d41ad50f38b5e15e2875c647014a0b92872c01d21d51f7e3e287dea1bb098c1ae50cf8f3a14f2865c085034942e63cd851ca147169c25250998c921b026ffcdff0bd9425e2ce885ea11f0f3c1f1508989f2147a7c0c6a11f01421627b855d0a3d41b62818590a0d31ae40ec50638f361fd479b50598b5e15ea822c03300e6413c3e950419f6a054a124c24704921a1a81bc4b507f6110c857846aa05b03ec279502780c608bc363501b89720fec3128442a02704143bd5005811a12dc3c14feb85f607cc7fc4fe7845e094a09ec13d06b93f7e0c081589fb3178c2e14fd181da0b5c0534fc58d2e1b027d5c0f71cf53e9e07b8fa583f6034216ac30105aa08ec15f4f8994720eec5d04a35946a0eec5cd4f79973e0eec51b47ff8ffe1faa7b0ca3d07762e9a788cf1117113cc650b83bb16e53bae0348eea8f8714243e14f2d890612046d64f0b872e3c2c0fc83e105320d6c0e28827075d3c461dd8a269e1f1984786c6d90fe53c2e19c83e09e0f1b3c21d4ef99b6a06046cd4ef5a06e15ea777c6410c8611f2775c06d0a9d3b8e07c80eb1b653b7e019848301253b7631284409dab15dc2334ed180aa05120d5c1e9020a06aa762c04322593afe18580d09d5b190c31d4ea98dca01ca752c0351d4303840394e9d8a3615ba742c51b1d0a01ca74ac3a307c13a2608081051b393a1681381269d033f7c0394e7f8d961b8273dc1f901a11dee030877a9ce701640174e6d85da0c847d282a69ccf0bb411882c30551398e32e83269cb707f408781729c9f0e947be42dd85ba393607680a69c8b169c05281dc9c87191435d4e0b89a617fa534c3b914d137b6306861a9baf13dc2ac851e9b7b18a43d387c88f3313dc3cc4dbb8c1a40123ccc559205e147c3cc88049b2b07143024d8382720d62483c26306ad241609c839506b123c61dc8b1e91cf169429448dd8b3a149a464c5090b19122e24589049177140c122482786160f9a406c5030a4d1f3607784f28f5f0294174478b81de029a245cd830916209c46487cd11f2239c4838089011a168c2ce88bb11e2157c70188dd0f5e14043c5880c9b07122c41388c9011a021c2978529082a109c6f688bb0f5e1e2c24649018b5e17b247cc5970a0614a241cc473035d209e3e685650ad223c46c188268f9b241c3e687ed1f19203604680870a56105424647cd8f56241c044808d0f9a375c478859b1c151f3648087ab0f12122c046880d11e220e44648ded0a5a10543e68427117520e647c87890916241c34785651b2a1a9c6dd88bb0fea20e432187bd1c7610546de4e3b8f2e1f2c30c866b0a39203647c878909160234043880d117638ec4648e418832123271dc7ab1c7520363d5848b101a232471dcded0a5120363d58089011a35fc47384731c7610544064e3b811a1eac0448d7f11ce06bc46e855b09ee1e5c28e4e0f8a0614b26f7c33906b536f60528dee9b1f166405281bf03b50e1e35183869b07122c1128085034e0e546de48ad810a069a448c333078e0d9a42fc5010a5120362758f78891736f424588e70236050c09c88c9104e15a4707448b9b1e122c4788595120e1a3c6c18891115a0ee442f81bf028604e409f858d1192209c2d485691019389e34586ba9c370adc1d74d8f8236241c34784f50a06142446488dd0afb156c7cd448b9b1e23242b2811b1bfe046c2be8d8f1192159470d8e0f11ce023404385eb0b52389c3f68789091622ec71cc59908e6162a717c59b0f85389e4838d8f119215947c64e1b9c1e239c48384f50a12147c46e87970b62386a6c7c57d120e) (ReplayFast.packedGroup 6 0x470a96fcfaf0ef14b7650483bb16c54b6e50c83bb16e94b6602981da9eff13fc2d58f7e904f0ebc41383aaa5af0c6c33052d58b521f0a969d29f1e1a441a968c7f30f7618a2967c33306cd3e6634a8f9923413dde7bb86aaa4e7075c0ed80eb014d46260b29188a0b313e482c526da4e649b2966cb7307722a6a93dd25d24f629b2965c6950d222c0a964cbd50ad625f27a7ce651e9d2b2e3488acaa58f132c2ee52c58baa3c52961d2ab07510ae6012824b05720342960c68f0d2a1a44587526ba4d626c295fc6950d2629124d5c3bb13554af64da83bb14dd4aee95c8ab30b562a9a95cc5b10b5e2a7a95bc9bf077629e295ac56b0abe24aa952d2a507564ace0fc81d6a563169429752afa5560eaa956c0c30bad4aae1a28347005d4aa635592a78d2a1a4c57452a583ae076c075822aa547049c7d882169c4314047104fed80c23fb2950c5a5252d3c3e7879038a53f192c32f529d877a0ee44fa529b835215fa92ac4ff24a94a6627c8df28f3f1eb43cf8f7ea52f04ec297529587722e3a949c3b917292f9e2d78be6a5230f1c817528f8b5e478a946c5b90b5e2fc2945c5a3014210b425452578b4a495a944c3bd13f14a1e19f910297db16e45f652858d060ea2941cf750d554a0619f83db0751485690a8f92a4ff13fc506527d87ce0ea293dc3bb136542e685c87d09f2b169c7ca5259a4b21a9a93cca77077626f2939c3b924e549b693689c0937326e4539527787722e7a93ac4191c7549ce1de89fc93730eec4dc49b794e20eec4db49c393860ee41de89fe9387270c1dd8a7ca4e30ee45c8526f87722e325c9c3b9172549b61dd8a7a8a47148c3e8526b877629aa934c5b10d7d499e3d387eaa4cb0944931c60d0d223d1234fc3330d3e19c24fbc3bd13ed26ee1dd89baa4c31a4435451d78b36475a208c40f0821497e2ad856517d949761dc83bd13dd304630c8f431f19148e3cd85228a33146428e4bf9982215645fc525b88323dca92cc7ed0f563cba92bcf330a4e14a42018133005d49562dc8578a4a703341f347a98f5215fa5f3c5b117cd49462d1842d1bed493e3478d88a49b0c2c8185207876a481a925c02b0042051252ec3b314b949261d98a62a48f0ecc5395245a3fe48061da9200a4870ee41da8b1aa4830ed458c523f87722dc291ec3b9170d48ee0d481d8a4730ee45cd523787722e6291ac33306a148ce1dc8b6ca463048c81d522f87722dca5c5c3b917152e261dc8b88a45b06a46bf522b8d360f1c3605229843a03426f9c5a70fda1fd43cb87bd1be5489e29092258f361f42911d2170fdf1fbc402522182ca153a90fc64b1f394876337851ea4371fb435452198fda1ab290ac3bf03520eaa706ce0d2429485e34b864b0d7d485627c90f2a42700bc1a392118a1a1a1a907cb83173616e45bd520d9c761fb2905c5af22d1482607390928afb13dc2be520787722c8a902c5650a45480e8df81a4a4030ee458a51ff94b247f61d98a6c8fff1ffc35551fb8f361fd47c6457d8d2615f23f7c7ef207147e634791f7869e3d127e2c64b1f8947d60fa80d0a3e71fb435351f1810a06828f6c55f12e132b68f685e30bd232b28f7c5650ab22a928f6ccab0bce34e289cc0e12271443e2d0910e8b77035c2dd40a9840a02a2823c1e7208d1f3e0f587cea1c30384870473b81c21cea868c10721a11c8e04587228dab12ec36a51798d2e45e28a2c0e12289398e0738e629fd7018c7f550b181ba42c27ecc4b11fb11c460f887109de312cc77851a98c8a46a28f5c0f707b1460601e9180a31b018c8c6513183da44c287dc59921f5440e34491029fcf00dc7f34edd897a3b72746c0db1d193eae1828faaa01f036c80747fb81ca1fea3fcc0e30ff147a625c846aa3cf12d43f845c583e617123f2c0650fc947662cd91d8a39f165c8e751b3895a46ca8d7c201235d465e84b9196a31700ec8c5509b8b4e426a88dc1f7223547961888280a3c70f1c7c347c38b361f0a845c0ef21151f4e06a87d2a3c304e41c84f4786123d1a8efc05104d5477631286c8a3b719ac2bf51d9837e163a8ebc1bf0b1a1a141d751d589a60c3406851d387720ed444251d187720ef441851cf837e46d28e6c2af01a1472e19f83848df71bec00180111e0d3bbe777863aa39305f48b051c78d0a0e228e2c183006a16b28e1c339075547061fa843ea37f05c46e781a690030b0c86d46c990021b228dec2070bb544561199114a3770ed41d9892698431674294469d8d3a1a4c34c8c2092d726744b5841912f11f8e01987e29e7f14fc79f449d80ce03a424e51b98bd2138a8dbc22f05f609ca8dac5030b191b7634786dca3670fdc2408466a3630ebc1f4501f83fe0e94185901ea35f132c2c385daa03b043c80e513d8c86184c2388638a24300842019121066e44f28d6c20307cd46ae11c8280a3530adc1714dbd8c1a37b43258dbc9c0b121c01f80db095e0fd47028df90ef23fdc39887910836159c26f4e05890e00fc06d855d0ac2106c70284dea34f15742b0856317a51b5604480650a6607b436a8df8a2131a4430691090d5146968d288c30abe23028d2c5650ab6235a8b1c60d22c61aa289fc625227d468e2d381dca34313e428e46dd8dba1afa8cfc73904e546762ba85d6a337078c071877aa3330d7c6bc519780d201b42a780c9018a23e42ed519583e2))))) (q (q (q (ReplayFast.packedGroup 6 0x1f2c6f688ec918700dc8138de0841723d40368069041638f42b1882100d201b49e18e2c84174f1c9e193c7277e23d4349806900ce20842b18d5b279235a470c8d4f01ba4f041c78355114e21e470e8f39041608bc01b87eb00ea3cec3ce81430dbe230c7e787b309ee40ec89f853d245612ec2e053c9818a02f411553c791ea01a49e388210ac638c29e3c8f50a6201a49e291a51c614f1603480670276068a9dfc06b00d2387c9df93c3872a4f0645383b910ad4efe034806b11ea20842b18e2291170f8c1df83c311164ef619f8dcaa777374415b92849ba319146e853b98a624694467855911e936f634b8dbca28b12bc8a24e6385e6398a9a1c1772771181e0528606a657166c9954ddd8b4a377224ec2070939460606c9180a1f7190c87d441781ae105a464c595119144862cd9342901b165c406511b820e446a207c40f224139c60318e70a18f05ec8634fdd80c23f7284ac2f52129459606e91648ec318943b0913ea773078c9c64f0782fa45147b187d9002a001478350138112404a025c04b1f154ede19e8358a76b03e481253b3860e3e9a9d8c08502ca068a700ce011b0205e47184f878b5e3e1a9d7c167071148469b99210a75b19f433f8118a5c74aac017812f0376143497153ab81d2029a328c59b0ca14ea613e824aa74f3f3437053a589f2148249cc3c3127119469a685910ca2080406853a383ea070a946c1dd03b204247684c0780ae05125f5d28d17d6301a9c0d381174d4e860fc81d4a73f00bc0dd92aea5c7057c08c4ee5838603140174bff8d464b8a34ec69d17fd26b61d989ac9193171c4644ed3827623e2767c13700b53a6e7698ee5058e376a74bc5db235e374e10383aa9b9b06ec09881da9b8b37147678dd305963a6a6e2cdc505860b446e64dc59b8a0b1c74b539d878e0f0c4e25101a6e644029cdc4c50bb94e6609c822aa68706f49a151018a1244029cbc301060e18ea9cac301057d4e4e0fe816ca7230ecc4f54e8d807e3a329c7c33906b137c60fe810f02d537a6201802e9a9f35a46f88d4f02fa37a29c6c10102a935a66b48d5b030638626b4c17702f235a29c5c40f08f94e261c48385040605b20b4c16907114e1e9638590a70b071c0e481a6a70714ec809538196a60f045885371866e4402804d009070506e60dc858c964b0edc1dd8b2495c72b8c9b8537f8a064d329bec38926f7044c34352118d4648429bcc131005d4dde19d833d005d4dce1a09372a69301ac0639348a053014c8145375840a06929b9c343005d45b6031916ca1c30624870537196460f3c57a4beb8b622faa9b7c1bd0b214db659283b514f904d609a835b067600ba9b5c54903414da60a1835c91d723dc47585ab11c54d9e469855911c54cce99c9332a6cb1694799802f026614a29b1c5a90fdd3e5e3518f96a1470294851536182720d7287ad0f50d464d7e342838495b30f0c1e38ad8a6bb159456b535b844a180a9accefd1dca0fb473e498d878225524bfc97f131a16e44c0498f931e16ac4c546fb80ca1bea9abcb15079e2b9a571c3c707862b8a9aac10b021a1a1a34dc68f0d354d4e06180cd04554d460fd85dca453088c914534f84020762303c5a70c0d4d362cd858aa6970f0c7e2534980d203149a3c3e507054d1604d81d8a21f379c068809b221d4d0e288858c8aaf173c0b4855697ff1a445ff4acb8d5240e4565534189fe15fa3f7c7ef22bd4cfe80c8726a6674ccc5b95339a672156c99c856912b1009e00d802700ce01b42178460a19705941c990caa67b0eec1de8a78a677158c4bc533996ce158c4ab533788c6384299acbe3134e1574600533396fa15744b25331878e0f8a48ad3310ab615a448a5331941a158c4894a1f942e287c2ae891ea65f154c764854ca65b396c0eb532b837e1642994c2d10fc54c9e10f81c5104d4c961128608a6474b043535321829638c24d8c3b913614bee18283e6a56f4adc97d531f89f213dc5bb531d882a442298dc3b915394c6651d825115991a6e34c869b16113bd63c2878e8d7f1a642dc84ff1dea1afa93fc4f924fd4c5e27c84ff179113be27784e701a14c562af8bc2a627050c42f528f9e764a3a5f9c55b17e54c462dc9214a61f0ee44f8530d89f248563f687eb0f563cec90a857aa617157c95e47ff8d1e1ffa984c1a91b2545fe8bf861aa49f40bc9278804a60f157c2b28a0ca19f433c3f54b89837e4c1c3e14ab197122ac2983c5d3104d364e2af8d92a60b097c133802e942328445b6530394660eec5cc5301a086137a8bfc7b922fd4bfe2b4855b130145c620c9170945728ac1dd8b8ca5731bf43a585bea53b1e5c84251a38142468a4dcd29d137144be02a912ea1e343c41de92b8a5fb09341ad52b787724ada4dac3b913694bee97d8a78a1e316bc878497f8b5e16c44bf52fb877a27ea508c3bb14214be621392a0a5ef11242a7509f8996175a510cb8307762882836c4e5213d144e016851293ef16940df906c937727dc1dc89ba93ef27dc53a52f593da0ef453552f38b5617b23cfc4ff0b561e7c82552f19b92112a912d2250c414bbe0eb81d925db013c0a24d938d26364a975c0f904564ba606684f2a5cf142c2238412a5cb0ce4482483b877620ea971c50b0d0d4b861dd8a12a45b118c6bf4f9388c648b26c4c5af0d1e15946c487ad100a41647c981a9077e) (ReplayFast.packedGroup 6 0x6240be8e30a68f04140aa5309820a06b2941c249057d493e2658587226547ee2659132a39f078c0be8070a36b00cc8c151a58e5a086a8b7c2fb0f0545261fd84b5087944d60898172a1a708140b84e6d84620b0c7364349805a00ac1a49064a16f078c85b8152a19f05dc6d450939d660d8c77b504b8eea1bd2805c0f107b13fa60728fe8a00f07dc0eb4fed821e4e4a794c04902893c7e264840908953c560088ef3802e3c7a32cc4bf0cb13b5e030806306d135662398d589d97041c0b74d9981be366403a4e8f9ee61b6c8b94e85895a1382724c55f249d391e27b855b23f6147a716c1431f1d287e265847c922f287c48b85651225386650b8a2f0ace247a50fc56b0ad2283a3efc915143d1ed62df81ad1f9a1ed232fc65f0fbe18626f5c64b1bda1f7c3304dd79e66149a6aec7bb100d356e23d858a9a9f14342a948f79f8a401c6f648f581ce12c47d048f380b237a23e6c4930f9923b62bb8e5091d71f2c3cb8621069e148246bc1d10d751d5e073832309c21e543ab48d5806a040c06e81ad274e01ca469c1f10a6a4e3245fc4bb1bf1229e25785371bf1228607a8067040e434a445c30901a1220e25a83fb0875216608181e103592116242900a908317940f390b0903f00d4742480f83d205523e0c1f122691efe1fa87998a36106a2b0c597236914f675c83631df914e61608090846b01b40348e190a763a1a02ec53d019203142ee820b00da01ac034879900ba1a3c2b08f8d0fd63cec8b785b1205e35747948ecb1c9237ac47a82fb0a72235c08081ef02f2054c11a8ef28ac30174105855f22dd017610587990a7a032406285dd00d2019c02e88e10b6215842ac8d5d1056233c43181a104121efc95085ef0f821e2420a8427117e123c1de87e28f7f1564467806d00ce13542308427111622fa02ec7990a7a032406285dd11c2082c036806b00d2019c02e85b10d3235747948ecb1c9237ac40780350a7205e4080882b0342082440f88cf11f223a42f687c10f7e1eac79d82351e5e412c81783fb1dae391a40fc5390d3216c42f687c10f7e1e5c79d82351ee640bc1fa8ed705991e6629e806900ce1e640d08209121a238c105806d00ce157c8b987ed0fea1e5c3de85ed114e23e443588d28f33238c10580c5017a01a4033882d0ac208ac6a7453d8a7a219c4718799103e04ec416890d11c6032406285dd041601a41da9173112a1fd48e787bd114e35744758e48903f082c2af890c8f3314f4471811b04164d9c4698dd70f361fd44719173121914f608d80c9018a1774105806b00d2008c00d853d028a05d48b785b11aba4ee47658e491e2a066c74780dd03c645842d887ff0f32233a29ec84104162114453853d109e238440f934700d601a440f83bf071a0cfc476481f8ffe15ac47b453d908a229c06480c50bba14f406480c50bba357410580bd00d204ec41585611c9205f41158e8e8a7b1a64105855f00d63b2c0348e4900da3ca429c88d51aba04ec42c817d01ba078c40f855f0d321ffc17d853c90b3082c2af86992505211610580c9018a177428185970b1a21644228d5d1106218c2af80691c9237740e288f31021220e6ae85030b2e163410580691142220c6ee81c51c9220ac479c17d1d1d22866ae855f0a06165c2c68ddd00d2392471781c51d1e05f48a448458a06211242cc503019203142ee820b0b62211642783b511e521061058841108a15ac2b2867d1142216444c8f8310312286105856b0abe46946ee881c90b3082c42088450ad615941dc885d1096204442c92a091270ecc449488384164ee42b08ddd105522061dc886290a712cc109909290832104422c863077222ca420c853108216a433e8881108a0ed47178882910316a4105806d00d222842d5854f1139214e1dc885290d73dcc6f085f290d301b4034854f10e9214e42088670b52082c03680690b62153c427484184161a3406480c50d561fac79d88690a62177442088ab116e485c45748418772210229ec6ab0fea1ef43f5879d0fda1eac27f8d931e5e17ac29e8089095a3fb2420c67f0cfa219c3ff83c3077e210471783ab2612214a434c67f0192031403680691ab645bc434886b116e153c3ff85db079e2e2444148699ab603148b7868d0d561fac79d867f019201b40348e2d219e22042a783c30bb62e2443450cf81920314036806923c60f0444a854f1712176a716c7ff1c59356e06480c50d46433c2ee8d5aa68f22741e38874a19f1a8c4714f0d916e38b61dc88669c3b118c31c4d5b80da01ac7658f2911ae236a47bc13b103923d603580691d960d8c72448f39c5e2222477d10911b123b61da888891d705f42f648d78c4a1b7246ac7ff06c6433c8b948a7841623ac2d885af11a9222e26e890890b31054884885890f3159494148358b5e4c32105d3c10416235c41a887911ea23bc47986910d52229c3f58f3b22ee23da41ac6a31069215e78686a88417082c4774835871e451a410c06b00d21a0c33d83888417082c43c88f50d261aa43f687cb11e623b46f6824d106a208442b4835818e03140358069071e10cc9a3482191ea1aa43f687cb1bda094441a88a711ea23dc325888a8417082c0a588212786356c47a869300d6019c152831511ea01b403386a90fe61b6447988ed2212198c6f0c4151ad313542304d5b91ea1a4c12686a90fda)) (q (ReplayFast.packedGroup 6 0x9bc54b411d823a1a241a6856b245d0d360948689069904761fc811d0d122f3c3448bcd0c1a2f4c34891f687f31a249f188c0869b0ee44ab411d82521a2408e897112ea25ec4bc897712fa09be3068d2720710476344811d178a1a245e18bc902430d3c931411d8d1204745ee8be127de2f9493183bd049a286435a832b05620b8a08ec17b0d120fe408e868f20721fac3ae8121160622445b74121a0721fac79d868902422f64580917716d9048630691f8823b048408e868911a22f6c5f1856d17be2c1446687a1069a1b1c127826f1b790d3630686970c960d3430c87c90f4e1a7c1fe862687f31a242ab922e869b183434b83f507f245e43ea87cb0fce0d346f645578d6e19cc35786890cee40e43f58f3b0aae2f5c5ec92170b5228562a684530c01155e34483bd0aae0ee45b74557a0721fcc3dd868f0cea1a2435a860d1a4e28542ab84310892189c324863b0562379c9f645578cea19cc35a86770a9a155c2d485cd0b8e1fbc324863b1ba20ac48874d278fd63cec3f987bb0ce619dc8bc9217192310c42d4854c8c3b183434886a922c61fb41a687cb0c391efe7d686188ec31adc357911101a1094e3458935221224c20abc2ef04e904b614c8c348253046c0428129034e0a640968035008230b2096c08502ea04a408d81a1034e0e4c129828d05320a7c09687bf02ae118434480531a5e10bc9d887610bd2349c61f8c911a43430403b4761810a05d4094811b0342069c1c98253051a0a6414f812d0f7e1adc35786090d161d84656d27115751d863458761166b49bc55a47618d16442494a41578d6e1abc304844f1a9a055c6518cb91a421d840f391648f7f1adc35786090236068403486890d6a1a2c20a851b08c235343b08bc115264f9422483bd076a283c59a82e3013647323b0ccad1a6e32a2096c0ef08a611643b0804302591d8661c8ca3199e33bc68d80dd05de47748e28d2301763432096c51b0ec230ec65d80770dc23ebc1a7812c8ec3146c07783f50ec211fc249841b0f7e1db403b8777110630f23b0d3dd00ee30ac6178c2d186608bc3b080e3188a02ec2638c3709e607941f685e1042a15bc3d2872ea7bb1b7c37287770e8a37e42b784ab22a717842794d1d8eee1db23dfc6df0dc21ddc39887bf1a36220c68e47bf8a361efc20d83f71a49359e3df915300ed34be9d8847f092e34bc6198c3f187a30ec6b385e9095e3d4c4414d2f806a01dc36f87771a5e220c69385e9095a44e2697cd251a5e17a42579138a763014c3448ca5185600d403b86df0eee220c6488367194d353635b86770a8e3da472d8f1f0b2134de2f285e91a6d0d9e24b842e84a704a408d93de825302140ba811b0ce619dc11293dd27f604a42a981951a0230d401a80770dbe1ddc4418d0306ce132c3e6825308c1338606d8883090635321b3c6b706cd324644183f3080610ec2578d2e99030a0415242538dbe1ddc441811b04a6340c39ec6b70d12100c899842f0b0e4b62129c6b704a6125c1b3d1af03b5094e3bb88831a0504a69fd811b27ba4ec404281750a8e068c094851b02ae00d403b86df0e1a40642278299053e320465c8cef0202203c3a98c911a1a35e47338ce082af113c61c41298e7a00d439e811b27ba4ec40ba86890d1601dc37086e51f5e1b4c3a2857125961aa43f687cb02ae2a5c5368129152a37b41dd801304a5055e042811b27ba4fec2a381a30d124ec40ba873d00ee1b943a2857125961aa43f5875d0dc23ebc36f870d27fe04040ab875306cd4ffe14c834f18ed1d4e0f7938c86cf0ccc1b38101024d1cf6042811b27ba4fec2a381a3276205d4613844f08a60a3414c829f020230e461f8c2f185a30cc39e87091d891cf6073822f05de1a24345873d0ea609cc1b18c372246311432e8bd91532094419153fba7ba02140ba86730cee15342a8819527f630d46848453006a01dc68286e50bc61d142b753fb8a36113c67f53dd8d121a2c9fd93dca7fb03dc17453fb844a4fec345856523de0ee45be53fb8d162a841dc8b78a7f3038483553f7890644e29fac5cf0c094fce339867703f607dc2a853f1a7c64fbe35b86af27da379c10f91118b9a44429f6d3e30d6e1abc30286090b9e3d029f5cbcf0ad625da9f4c5650ad2264a4cac5650ad22652949d293157d4a5694a8ab6a7cf1d541dc8326a46f48dc56153b187264ec29f2c6730cee058c2a881fb03414f8e339867700d24f860368552a7bf1adc0ee53dd951e0ee45b353db8ad2260a9ecc6b70d5e13c41148608931f010c3df497f92fe263c4cc53d79c7647ca159c2b3075d4846908802ea767134c9d951d988e647626e9c2011ba54f56284938a9acf037c07180e71acd354e0f481e11aa5459e190916704a54f4e2f38218a7a3017c06f82ed0df900960168025003e4b0a9e7c6a302ca154a8afc5af22bd4a8e08081e32545375e2d28dd6a757011c9d553cd80a21e2a7ccc5651f314f2e84b859d00ae149a8c8c00901c201d437387552321429e39c90150da61d4485353c9809e1e2a9e3c38f07394ed618693b4a7871adc0eb53c191ee26a25fecbfd134615745ef535f8cfa4d7a578cba1163e0f3c57851dd897a47729a1c53726854efe06a8074a77307940728700a74f168c2974761897a1d829c9c4bd045e1d861fa8760a6cf08cc25e876090af215c331514fa29e) (q (ReplayFast.packedGroup 6 0x36a213cc1ef00c20d8c8a68ff9201a40540098278a29b0034007914c9edf197407382eb061e0c2c6d18da527fe36847fd8f6f281144b61758303060a368c6d5823306c609e47dc912ca4131974904543383c607946cd837d1b554dee088937aa86319346dc526f988e12b425784b11b6236bc6db926f1e3d50be0b58d9aa85b14c46cf8db5034217a42a38db70962079c2e1542b85da0b0c80182a6a82714c429d9412a82f505c69f542980520c3ca018280a84f151c6db505589624152a12cd3f1b6a0624839499b840e18d44cd85dea84736a41418da0852f0a5c6d050cd80ce4332a10cdb7281e36dc3bb838b02ea034c21d8011001236a4039837306e240446d18feb1b55507e0f282f10f0543f604582f71ff10e2e1c590fd273b06546d4438b83264e741c58db2a73b059425784ad1b5e3c7c6d850fd82ca12ac62381a706ee0db41c58db3095e50121c5c16502ba058487e80f5071543f60b2816100d205d41af84ab188e4e7469f81a706e60ddc1b68da3280a02bc05c84ab097a36e4068830d1b4a08cc87e8272a83b36a41b98da29ce74194739541b80d6311c83780731b4200c411c8039005e41946d654199b520dcc6cd4655840a05b20cec22f05de12bc03280e709a613346db8db1011a06746cf81e70bce1e0c3c684af09be1174796419d811a12bc032819d0efe3fdc7d48ff904e607c40f6835f1b3619546ce54179b4e039c01b80750dbe1ddc8488db909a613346db8db1281e220aa0ac0372819504e0b98d9a914312ec4508db6a8234e04312877f1f5245020cec3fb096a220c21e819d1b7218941478da2833b14c4a08910b1b3607dc0ce510b8a6e36d20cec0f103263fb40b8910b1b3a0d7c1838313061a0c4422f8da71b5636946d18db301ce08cc0ce541189a636dca07c5331b6950360708074a817369c14e8da8a8130b0c191540786e636a2a02d2f11b5d500e1b78da8a2d7022c8b554019b4a35e46ce53ffa7da4f8a9fdc625097a3fdc80a843d27df005c89f53ed81ce4f9617e91dc914312bc4508db2a7c734fc14bc2971b514f7e80e8da8a14b366c77c90a4a7bb19346d581eb1b3a089c8d753678d9e36a2848cda705e6039c8ee8da321220a0c6d450919b4e0bcc32e80e71b4200dc03a83278dce1d5419183bb064d407e1468da89a4f0c4c69346cf8d9e367c3908195021e36740f58f0b1b551b3e0ef81e103ce07946ce8db71b5637c472d8175032e14c42a38d3f1b5e1b3c7fb901121211b3e80f8da50e8e1b3c6d1830f05060a1c6d08da707be08c41618399054d1b3e72d8547203e36946d78df1032e34fc29881750d9e448c6dc46cfa6ce3b7400486cea77344fc6d753b1854636a29cec1971b514e0631283f5097a110a9b6c2db20514186896906103554d7604d81dc94d34db41d98a68a67315a42b58bcc93fb27f41d989e8971b2e342b28b6ca52b27641db83bb14a926f61dc89bc95e32bc45a683c1161d2c365868b9b07822d1a938d27115de0f3c58e5271878e0f0c56e4adf95e20f1c1e18ade93af4e744eb83c113d549be29f854504852f5e5eb8bd3131a159c2b48c1a931b24e44c68966927324e44a4522f9cfa358c0c08e1495c72b8c9c04bd795c648bc1e18bd7078e4d72917d3570aca2bb41e78b1a8c57183431545d38ba606e28fcccbf1972121c62551f798660fb461b51cd876627728dcc9ef13ea15944fe4e19922e38628b2c5a70951458e0b181a28373166c0dc49d987720ef41da89d8a223169c251510fa376252c1dc89249c13443c70484851b65443e24384811b61438e1cf82ac9c6f038471b8d6aa17b05f40ac506783c614dc0ac5045895e46e2821c059085d3eb606a90449d0b014c34483669d0312046b58d778f1e35b63c2846886cf100c1b34d6b89023a1200fc689003e438a6a6c1e91ec63f54396815520ce06b26a2c0e11d01350e08e8c249a83410c2704d37802a10ea697c3af03fe0ea249cc9391275349e34186332361324612691a897af0f0c1e38ada97a72c1c59e83c116e9160659f8b0b07822dfa24ac4950b0247ea5e7c13b24e50e2e0d3838b03412c0e27b855b0a3d2c061c78f8e958724541dd9338942b191c7a448d191a228546a082c31a89285616382cb1ad9266e2ee89718b2a16424b6c781277124be1e38d7c8fcb1f9485e913091a3350c6b582d11aed233613193609123098c17147d58d6e1abc30447a7932e13744b6469f8d3e2a6a363cf431bd91a7e20c8a8a8c3b11242a9456d81c2037c67a45178996134c31c42538eee1e82094c45f0c11047635b86730d5e19dc094811d0a36094c091856d0aca187428b8983142a264228bc61d023a04a428d8253024615b42b2851713161adc33986af0cee153422986010242264a28bc11d0252146c28b825302461b1c2b6461d823a04a428d8253024615b42d4869f0246145c28d861d13361b1e34788eb2435187630e922313391a7e08e81290a36094c091856d134204844d2456d933e26244d1860d134e18643e48f3b0ada16a490b89a88adb267c30686190f921e9c33986770a9a10c48bc89a88aaf01dc1fcd0c111050d361dc896484df039c19042538ce61a2c33b8253154a2b0c5668ac915a2183434b864b0c321f2479d87a7242e324431342538d1615a4129892e823b1a24345811d151e2a6c54a8a9d1532) (ReplayFast.packedGroup 6 0x4fbc255843c88d7043c6ce80890c6612ac9ef8da300c61c043c38659032e36ac6d88db90956022431980630e021e1c7fc90111fee11ac2bb8db7099e36bc31283fb087911ae255846b07f60fdc6d78dad08a234fc89290728cb312ac26884d3099a36bc6db874b1b61065e9ef8da300c6043c6ce80890c6607ac0cb85c50cb212ac26884d3099a1c046d78db71b621e1c3a5c5770fe1196632d81968b8b008c05980d30fd203442638db2832f043c6ce93df1b46008c0598db9032e034c3f480d11b66130c26284c11b5e36dc6d88577281e406ca2585c4832f36e40878d9d03d64f7c6d18063011218cca0586fd1ff21d2c7fb81970a6219646d786251de6110a32cc531021e36740f580230166151c6db8db50d7a17147ec85750aee36cc6d8906d0aa9065e0878d9d011218cc0f593df1b46018ca0587010f0e40d43b781971b6e19643128daf1e3e114c6d8844f1b6615dc8d98dac8cb31af43198658832f502c01590511b5e36a49ef8da30c4a018c0878d9d011218cc0f58ff920223fdc8be90d302ea065c8c98d3ea2fb4f7c6d18625021e3674044863303d645f2a05c111021e12fc25e84b91b6e36bc6d88f711e3d4f7ea038029050118ce01482eb0c660a0431994431b4e0bc4a2851c9874a36727e9d1311b6118ce6d182f51b4a0bec6d58fd3074a00ac011801d2556472417e8db9005202cc623863327be36dc4cd850d2426152408c499b933614442ef53df9b460bd46d282fd1b7218d46d882fb1b563f4c1d28d9d07320bbc6d380b305d647248668d3f00463eac6cf80b901fe15dc898871f0e4a40443c3846b001235dc6da4fd39b4602cc17d8dab05ea3f4c6d251c99b460bec6d582eb01660f9417e8db9099a36c42688daf07f6134c6db82f51b4a0bec6d580b901fe0e641d28d9d0aee44c4392878708d544960ba8db51df206246d48d9f1e170dc478550e3816a07cc36783711b553f862f184b10fd21e543b384df08fe155422785751b5a3f842df50d99a7e178c25887e9089e36b48358fe10dbe1ba43d987950b7e1ff42ba847f0aa942de2278dac9fc301b42f187e903e207b40f381f31b3636746cf8dab21b241ac37487951fc213247d590b71b4d43660ba93dea16f132401c85e30962351432e849f1b7142ae02f85e309621fa43c1878d0ffa3f8423f8409099215542ba9125257141560f390548fb712cc25e8db30fb636ba841c17d03c60014038502589660bfc7fc4fe18fd213546d88e09095a137a744c307204935de06e8d4d831201ca138c2f9055107d67d491148167438c6d987e9016612c46db81f5239234fa0facdb5203e368c8718db3016612c46db82071b5608146cd836303f6367c1008e890fd217a40bf9083216d02ce8718db30fd207d46cf80b31b56080c0ff82071b363a246db8d77208e36d2059d0e31b661fa41388d4d1a7e02cc0fa8d9f203e368c03181df05f61bf43968fe11b3608146db85e72106513c10d508387da502a7f0d01f1b46438c6d987e90166077c17d90d89aef05fc6da40b3a1c636cc3f4901f1b4602240598d9d03fa07fc1008d9b1b5636dca2082789a9b07d46cf90e31b661fa480f8da31a9a0224001800d1b3a07f40ff8d9b1b5605f484182cc9a9b07d46cf90e31b661fa4138901f1b46077c8e48fe11b6e0bec6d5820303fe51846cd8d9d1d1241cc6a686e483eb438c6d987e904e2407c6d181df276207d40fc8d3f1b3a42ac6d547e981c25132138c7e91b5e09c4407c4571a7d1c4e6bb84de84e3203c80f8da305f609c46d5946128c61c4a407cdb52892203c001945ca8b7022c04694591b49464e039800908791fa68718db3095e1fa46cd81fd1b3a02240ef901f1b46018c0fb8d9f01ca080c6d582fb1ff23fdc1028db7019a032c6da85331dba433e32d8db88fd31fa46da50678546433a3f4d0e31b6612bc80f8da30a6e419c6cf93b103ea07e469f8d9d1b5603843f45067a1c636cc0ef817f20ce3f8c3958fe8a0cf05fc80f8da320ce464ca2d545386c646da871d44d21c636ac0fc820303fe081ca308d9f1b363a246db80dd08b2114c6d68daf0072420c8ca50e3a86a5124a298d9b03ee367c06e82051b6e077c1f690e3043617946da50e3a8a6366c0fb8d9f01ba07f46ce8089040a36dc80f8da305f6018c0ef87290e4e3ff43c1945f21c636e2a29d449203e368c1b182fb28ce514c6cf80dd230a3ecca3254678e2a3ea480f8da306c6077c8b091b701be51966d082951b4d518e7da9072a8c307e41018d9f02fa366a407d01f1b4647246db90730dbe40443868feb1b56080c0ff8d9b1b3a14d4744880ea8bb512480f8da300c6077c7eb80891b3a07f40ff945ca393407c6d181df040a081c0fd8d9b239236aaa2fc0af0172407c6d181df097e36dc102820728bb42946d5545b86c636aaa2cc6351b6147268e48d9ea1c702bc05c901f1b46077c25b8db1214a07f46ce86351b4a08cc87154579df234faa2ac0df2899464e0ef820303fe081c6cd8e89232636daa29c1f703ea366c39b8d9c8e2707e410181ff1b3e1c4c6cd5451a80636aaa27d449289b4ec469f544b8e961df2a24cdb51df206240fb8d9ea88f0a346d154458a761102389c7131b39510e1438da8a88314d46da543f81c24202a1ec20302e550ee256943987ee11a2a1bc2891b4d50d66d3914d853e)))) (q (q (ReplayFast.packedGroup 6 0x44c6cd80ff06020c146d28dab06c619643e04701836606ec6ce45c5876236bc2218db90c4a044c6cd81f10a7618cc14b444387d2369c0898d9b03e20ec46d7853b0366367431980ff01660c1c2e2945b201a0d7c1b18dab03760f7a1f4d44d28aa044c6cd81f1076236bc29d8633052e18946dc945b0226366c31981f1076236bc29d82c981fe3be43bd42979ae63c5422141b383660a5c6dc901f1b46044c6cd81e901120ec46d7863301fe008c05983070b8a0b2406890cd01ee03ec69f8d9f1b6605f425793831fba36dc1af8f7085930a5c6dc81131b3607a404483b11b5e018431984ab099a134c3808db11b6e1e0416441b3852e36e40898d9b03d202241d88daf00c218cc6d394550fca1c043c081b3099a134c6d88db705930fec29d843a8367369c0898d9b203e368c16483631b560d7c0d981a90056007401180b30fae044c6cd8c47016606a49d682971b72369c0d982c906be407c6d183631b5622846db945503d218cc04480610fca415c7e680ff01660fa431a83991fa52286011802b003a00a469383e92556484c4cd83ae8fcb044c6cd901f1b460b241b18dab06be369c0d982971b7206a41d88daf0056007401180b3096a36c431a87d787d24aac8d842c99b4e06cc80f8da3076236bc0898d9b004602cc1648dab0fca12ac25788a101a23b8c69f87d71b3d1f966d394551f8d0b260d99455203e368c7e383b11b5e044c6cd8023016612ac25780d11b6603d47718d3f230a367a0d9d455052e36e480f8da3022606a49d68d9b03d20ec46d7863301fe02cc0678313061a36ac6d28363073e0b247e381b3097615d46db8d4f0bbd0a5e80f8da30226366c0f483b11b5e18cc31284bd052e1f946d394551e360d8c7dc8daa8fcb0a5c1d88daf203e368c31281131b360c046d2910b22590a5e1d88daf203e368c31281131b3603fc01180b321520a5c06987e90e2203446d98363098a13046d58db71b62400c3f24297876236bc25e901f1b4618940898d9b03d202240308633206a1c047d487811e3642ac6d38297227e34fc00b80070886052c7eb50ab8226366c80f8da31b520ec46d784bd03d218cc0448061206a3ea431282912282368278dc3b11b5e12f40898d9b03d218cc044901f1b46189478d50a9876236bc25e901f1b4618940898d9b03d20224319835f1e361c461d88daf0226366c07f80230166034c3f480d11b6613142608db70e2236c2835d455286d3f1e1d88daf0226366c04481e901fe18cc885900c9f730c141858da71b4a51548b54f7186c639b68918daa93af044c6cd8023016639d407d8dab21520d8c6d143b18e96275c0898d9b004613543f483b11b6e115c69f8ef91cda02dc0f181ef03d2367c6d58d9d1f56369c2278dad20d61ba43ca8ef309c211fc88b8e089de71974a184ea980721fa471b84e11b6211fc88b4e6d8056275c225811308ae34fc77c87e90a62366c07f880fa8c605521d8c7e90226366c0f884b1101e00ac4eb844b0a62044c6cd863301fe39b40aa83b10ef539b60898ef89ca70e946d24be98c660e6c6d2808b2101275e0898d9b0c6603fc25584cf0992130c6db8db11b6607c404687e913ae1ce43bd49d78226366c26794411b6d1fc6a2a90728edf1dbc03a47878dfe1dbe00382728e734ec4a2b46599f7244521d8cf6300063aa2170d4431b450b2638f90150466065e1b182728227044c0cb8db90622368c164830d1b4a0c1c6d383131b561cfc6d4835f021e36741cf945502220ec414c8da105c20b0c4eb8e6c8593044c0cb8db90622368c0878d9d062636ac1868da5073e08cc3198e52832f0b2439c81130cb2369c1818da30602369411993b9022619646d383031b46018c0cb810f1b3a022431982c92816415c3f4874b88a636ca164c10f1b3a044c32c8da7060a36ac1808da5073e0c0c6d182330c660b2232cc6591b464ec469f805f021e3674089830f1b560c246d2945501fe502c3e74659a8aa065c0878d9d011219646db84bf0e9634fc14b84571b5d0a5ea2a862522860a5a3a5c19700c6043c6ce80890c663fe47fb90351f5202cc3a58daf0c4a44fc78d8017000e0d7c2218fd70a6205d40b8474b832e043c6ce80890c66420401c90b68cb3502ca2a819700c6043c6ce80890c663fe408980cf00561d2c9fd8dae832f044c06780c1021e3674319802b004602ac0f681eb1b6e36ac72b93b1061e36e469f8da30e9647746d74113821e367401581130cb236bc0cb81ed1b6e1d2e2a3844a832f19646d781971b62043c6ce8089022218cc78f8f71089e114c22b8db51b6e36b46d990ab1a7d196632c8db9004602cc08980d127be368c31980d30b274ec48ee8d3e832f19646dc84b9004602cc08980d101a6065c6d593df1b46018c0878d9d0112044431980ff0b2636bc3a581671ee20fa46db839903da3f1c898474b8b2636bc089802b0895164e32c8db927be368c31285928cb3044c32d4593804602cc08980d101a64f7c6d18633096a4ec43648d3e88d70dc46d4411388d64f7c6d1810f1b3a044c3f485c51b6636e426184c5098236bc6db85931b6218942bb93b11a7e037c06e8da71b3e36d42998be902be13a48f5446b8956065c6d5863308d636a41b886ce88d712ac9ef8da300c6043c6ce80890c6640d47fc87011f523fdc3c386591b7211ac2648daf0c4a) (ReplayFast.packedGroup 6 0x4ec469f943505de515402f81130166164c3c18ff920fe1b7c80a853120e609cc0ba83630cb305b46cd4593895e4ec469f9435203e368c1779455022602cc0f78d9b0b2609cc3a08fcf0dbe1bfc839800902ea05b42988dbe8b2707bc6cd9435203e368c177945506be4d9a234cda921c607c46cd444b89aa38241fb940d0dbe1dac23443b18e6a1b9a1bad4271b350dce1798ff8861312bc399419d9b5e368c1848da1033a36e49f6944c86130bbc03287e90956044c05993ff1b7213342698db11b6e02341fd8309206a1e0c7fc8fa90dbe3fdc21d941306be1dbc9f14309822602cc0f88d9b2762503c69f88830efe1e047d486e920e61dbc0ba8592833b0c540ce94168607510c6da84cf00d6017c0598da706e6112c2a38d9b1df21fc4808830906060342184c7e9061e0c241888dab1b4a36e40f7808b20490dce2008dad007210246d887e9076201d21b5c65928660d7c6d394550226500c6d583ed1b520dcc1ba836b1b36506c84190408cb305f4a0c436f815236da181c659022602cc6d38da902b205d477c837302d505661418da10dce1d5436f901902260dbc6d581591b360dcc3e3830303ca367a0acc6df20320dbc6d582831b421b9c3aa870d0186311c0f7830306be0dd41b581590a6214dca02430381a603041818281073649bc6d28ee31002367a1b7c0c105063684059836f05020e6c116942b1b491966a118637806e18ce06980748b8b0bbca2a81130166404480a90730f0e05d477c859386be05aa185cdad00723bcc71b8db1029b1ba43ca86df0e1a0bbca2a80b31e3e113c2988dad1fc236dc2a38d9b088636ac779814d06163b347ef430b816e07a47548d9c829b00e436f8fcf0dc20bbca2a805f06160c4c6d28db901161cfc2598783232205348c644439b3607bc85243b18dbe1dac256844f1b5a3cb4a1c42c59b52511c8a68da71b520ec46cf94550166018c17782a3053234fc6d08037045e36d40c48fb320de0d7c36f86e720321d5416283e91b561934a158db71b4a09e4a2c43e9831216b2162c313061a36ac6d282c521b506ce0f281b2876303e4a2a84c707d2164c6d286df2032110c1d88da28b274ec469f8075007211646d64443822602cc7e7873f06be1c846cd83631b560c4c84a43e9a76234fc07c84c701660c349da8edb00da366c6d78db51df214dc83990c1110651621d8c0b300d6222c1428da51cce3682181c05f073646ac6d28da101160bdc01b8fd68593393c143c64505d109e60f3900483eb17940d9c3ed0435045e07d8e888173367c69f817d015e02dc05c811700d6368c0d98dab22460d7c7db41b3815e02dc03591611b45045e0598117060e435208bc1171b4d056e39590111aed045e6cf8d3f022e12ac32d411786220c4c6d191851b55044e01583b11b5e06cc6ce8113095612ec25a84af1b6e36c46d9858708fa13ac8d74113836636740898d9b0c6603fc01180b3022e36dc221815b03ea36e4a2d84d301a209e46d98ee321d203d46cf8da71a7e05f48cd427982b6045c6db81f51b72516c1438443076236bc0898d9b0c6603fc13c8d9f03c63c1c3bd90671a7d09e60ad81f51b72516c08b8db7050e110c1648da3076236bc0898d9b00c218cc01193b1276634fc6d3907f04f21dfc3c08fa90dd21e1c0a4907284f30ec46d7802303ea36e408b8db7276234fc0898d9b0c660184221815b050e516c83f80b309a6034444193dd1b6107d60ad81171b6e0ec46d782c91b460a1c319859282b7110c1648da3076236bc0898d9b0c660c0c0ad83e91b72189413c8dab060a0c2c6d38da51ede3fec6d987410f02406c9c08db10bb236b20adc0cf08860b246d181171b6e0ec46d781131b3603fc05587e928aa36cc6d389d7060e0c040ad8db91b4a1c5431281f487d3110c1648da30226366c31980ff06260c346d58da503de0d8c861430388860b246d181171b6e06cc6ce81131b3618cc07f85871b62023418183e91b720c4c6d581ef21410fa60d98d9d022e36dc2c38db10aea110c1648da3076236bc31290368607033c22181171b6e044c6cd80ff01561fa4a2a8db31b4e275c0ad870f0f0a06cc6ce83b11b5e15d42c391e71b610b260898d9b076236bc88593b11a7e0fa41818da728aa044c6cd830f1b5607bc1848da5011618cc16443e9822e36dc0898d9b0c6603fc014828708860fa46dc945b05020d7c80681ef285236aa1f4c3e9051e34fc1d88daf28864242221c3b11b5e044c8858d9a87d3045c6db8287076236bc0898d9b004602cc6d9871b098a367c06881e301ea34fc0be910b076236bc31986fa850f008c05980d30fd203442628db2822f0a1c08b835f00520fa46d1828b861e0a0208bc3e91b460a1c18781131b3607c41d88daf0a7606cc6ce8117022a18cc07f8029188e41ac806808b011a36946d882810c6e0dfc343428787d2368c8358dab050e0ec46d780ff0226366c14587c11fc60fa46d181f10a7606cc6ce811500c218cc014900d21fa3694184945b050236e41c386bd11c90a1e14583b11b5e03fc0898d9b0f821c5c3c083e91b4607c429d8633050e369c21d945500224032145c3e91b46044c6cd81f106be510c6d38da928aa0a2c1418d3f1b4200dc5f443e987d2369c1d88daf088636e431286590226366c05987010b8a1c441af836307be36aa32cc3b11b5e)) (q (ReplayFast.packedGroup 6 0x369c14880171b3602ec06093b11a7e02cc170829703d207c40f18d9d1b6e367c77183750dbe1ba47e7879506da36bc9f68db922460d7c1f2873f1ca50db605d80171b36078c6cf8ee303e236dc0f48d9d0522030c05e93b11a7e044c623874306da36b47798ea886db0164200802f1eba15142db4297852e02ea170c0171b3602ec06993b11a7e022c04480b11b4a36748cc8fb685ab0a4400b8d9b0176034c9d88d3f01ee367c0f18fb706be0b14045808928010b1600b8d9b017603dc6cf81e3052f034c9d88d3f00be41e211cc239017603041404291802e36ac05d80d3276234fc80f84431b45086e80f8da2833b18cc05d4159847239ca0a6c739002f02ec9d88d3f002e03dc6cf814d031236d20a6c0bb0186030410d8da3029a0bf4867414d8436368c0a68fcf02b20d7c39f8da50176005c14b819d0d460b1407b8d9f01a64ec469f805f1f6609cc6d0800f05221e0c8e581e123910b1605d801701f636cc0ce84af0962509c6d742978436368c0a68fcf02b20d7c39f8da50176005c16a8da1236e3f2c6d542838bce170a10dd40702b3005c17080b3022605ac0a687b30176005c07b8d9f01f636cc0ce853101a603049d88d3f02b236bc2a38db5034e36dc0f38fd905220f9c39d8da11b560f241e38fb282b305343bb80bb002e03dc6cf80fb1b66067429880d3276234fc08984af1dba220c6dc8db10c6a369417a86fb03ce1b3c1b7414d8dbe02ec00b80f71b3e034c9d89424802f067400b8daf0a8e36dc6da93b11a7e369c0ac8da30176034c2e2872b0f22086c6d984b10bc6137c2278f2d1b5a36c40a687048437067400b8daf0a8e36dc6da8da7276234fc05d80d301f2367c0c481e70bca086c6d483ed1b560dc473040179b4e05646d182ef033a14c414186df0eee3f3c14b82c504ea005c21f4297833a14c414186df0eee369c0ac8da305de4ec405d8fcf022636cc07e84af0876005c139835f0e4236a2141d3b11a7e02ec069811301660a0c7fa816a85074ec469f8da702b2368c0ce85310176034c05e8113188e0d7c35182831b6e150431b807520e6368401c86591eba39cc6d6428385de4ec469f80bb09760a0c0f38d9f1dc650343c380091b7e1d02141c0bb01a64ec469f805f052e0b141418db282b3044c0598159280e05aa141d07f000650320acc1751b4e02ec06993b11a7e36a41418db51b420564837419d822602cc0b9941d06da06746d78113016605cc0b681750176034c06193b11a7e0ddc16280fd045241cc36f85dd28410dde1b68da705de4ec469f819d1b5e044c059817302da0e2c05d80d30d910db608980b302e60db42358daa86db02ec08980b302e605b40ba835f01a64ec469f836d1b460bec7d982951b410db608980b3280e05ca0cec113016605cc0b680bb01864ec4623819d1dc60db20cec113016605cc0b680bb01864ec4623819d1b4e03dc1b6c1a706ee0db4978430b8abe15945b3419da762135408980b302da02ec18a939d01f902eea1a9455033a36bc05d87110616133c2348db686174ec469f830b1df206746d79435203e368c388830b1b3607bc6d580b300da07c46db8e571b72164c6d9865d1d7e3694177945506ea1b9c3aa94091b520a646d0430b8616164c6d980bb033a36bca1a901f1b460bbc9d88d3f022602cc0b9816d06be05d41ba86df1f9e09cc0038f1f0b6e36c42258dac86eb4ec469f87f128690c2e1ba8dab0e22164c6d9819d1b5e4ec469f9435203e368ca2a87151b3607c46db8db51df241cc227830a8e2b0dd46d585310b2636cc05d819d1b5e407c6d1943528aa4ec469f85471b6a36dc89285e321b217146d8879109be113c79643758e2206746d781ef03e60dd2388c5931b6602ec0ce8daf00da50d480f8da305de4ec469f9455022602cc3888da50e2a36b401c870521021b7c373808d001e3f3c3d987551b623c7c13984c906be3afc0688dab061a0d8c6dc8da91b36398c0b58721078e50b238ac19d089e36ba388c0bb286a407c6d182ef276234fca2a805f01163fe49d88d3f286a407c2e28da28e0b00e4a06470183c6367a32cc113016605d40b5836d1b51164e0ce81f588a636ba05dc19d1b5e1d2c0fa8db7286a407c6d182ef28aa4ec469f80bb088636ac0ce8daf00da12cc72b8db883eb50d480f8da305de51549d88d3f0176110c6d5819d1b5e01b405984b1097e12dc6d98db91b620c4c7f240bb833a36bc03693b11a7e50d480f8da3022602cc05d816b02da0d7c2a38db7096212fc25b8db31b7236c47f2830d1b4a1cfc7e786df0e0a11346d640bb816e06746d793b11a7e50d480f8da328aa044c0598175071605cc2a38db51b6e12c425f8db31b7202ec2e28dab0e5636a40ca81f51b3d05261af8113016605d40a4942e858b1894162419d833a36cca1a901f1b460bbc9d88d3f28aa4774162c2c51b7106762189435203e368c17793b11a7e515405993ed033a12bc6dc85931b4a0c3406880691b361964380808d28b11c0602f87831ff2420483f86df202a001c839814b04e519660f787011b55164e80f8da3276234fca1a93ed1b7210c40ce85931b560c4c32c87011cbe366a380c1f10c9a36da32cd01f1b4608cc04584af276234fca1a82ef28aa017c08980b30f063fe483f86df202a14c4839827302ea052c32c4593a03e368c119808b095e) (q (ReplayFast.packedGroup 6 0x28ec51e88f7146d24fe309847b0c8124f649e8aff128e156c49f4aff8aba15a4584493d927a2bfc2b18b049dab12cc9044c1b97ca159c60d4ecd87c24aac4134ea987764cca21ac10308693a5e7b28bc89d1300d406e818300e539ee04582ed1ff110f678b8e9f1e263c2421e8eb89a4337e401c8d209ce3369485788829cdb19fc34293e09cbf1a142828507260a378a291c4190a460f92729c2b50c2a4ea2361c6970b5e1b0a1c3c16507260e1a71bc3f50cd938269b9802f0c2a440a700c4cd08f90466341868102ce04626f9c0890aee12dc95c4de584ba09940174dc18a0223726dfcc190ace2f8a6dcc3b3168536de17d82f71d4d36d619590c4961b49c45864d959192171c6ca4db3822250f26d8c4831f592c461e7902e96171a543478b0a8d431a6c3508b10981b2fac6064be983c22fa238bc1e10e2d36be01c815a832f0bec0cb4dad897651126d5c1e3217936a607290448d331a64934462b8d2218aa6d3c08b27a10f360fd83cc9b4b12d48aa4da3890250ea6d0c4af1bf1367e16092949b3b03ec6b748cd872a23326cdc033277d35ce0c9900a8f9b13043e648d382f6234a45fc533117d357628093ca9aab07f47d1440f8d46103a025c06700950ae61a282b89a9f132c74b4d4b86864df239dc1890e7534fe00e90d09a4f1a2c9b8469d8d1e1a72623c59f20e10dce2c3837297e301547c54be981ae085a5e4c1e9268d2f062cf86090d62128a181c0690476041c02a802f1efa080c1d08d87060605b221ec22f227e3f3c36f87410f02189425e83091e0610f4004940d08ba36024f4c1ff1d7d27760bf904693af19f48e349b388be117484d499ba5fa18822f5c4190aca4f5a2bcc5eb0af213542319110932f4834356498d8cd637ca4c5c31509aa198a4a5c3c1129526267ba917292e710ac29547af8c8e1eba4a5c3351f0124e632583e291cb4a3417448d58ac64c82450c22f05a2036401e90a68ca340240b545d38ca211e42e980d09117074c713481f979615a44c547f18c7e18e43f4c30d0cb50b8632582e08fcb168c29347db8c023d3c30247d781ee08aa3e3c64b1f8a3574314424b857a092a3e0c5a91b811e867358e1f02fa35c21cfcea7073e3aba3cfc60d07c91e1e3218f488ef71dec2b289ef0ef615942f08e1924ba0ecc4d992e513b91dee3bd89c10bc246e470c83b325ca27a23bdc5e1077246e23b7c03f0836412c049474b8c16199484c863a8e87157c8b94739895e3c1a39ac1e3042d1cce0c28fe88e43061476247178306235238ac3551da11c462b787a10f461ddc395843b016e02bc10b425389761794299843b04a615ba0adc15b10811c060c28fe91f623b12367c103103d1b2625b8ed48cdb5034257907a8cbf076402781d68cb3015402881da8c6f1d7c44146338b9a180c261854e8b972b6457445c5926e294c55e8aa70f3e2aca2e1c63f05ce133489b45b797d6306a2c9c5cb037111ae321915c88d300b415f830d2279067630a819c8897191415b82e688871f2c3ac866d0c350e2e09f838a887f4ddc1ad43e5883218621e4c263278d0e2e1348dee86eb469c1ba85690ad62f021bfd3e927d50de62658fa486eb469c1ba8bf086ef13ac7ab4375a34e159c5e4436b86d6265c4bd855913110dce100909e86df08040e1436d9c020db46f281871aa90db60c0817b1a950dae1b592ff12e50dae2b291ec8607184c5ff42e18c1a197a16ad14f245d0b2621393a6858b13fc9884297820a439a148c67b0cfe0adc0fa8f93075d09d62ad925a8483050c4dc4239a65a067a10dce2f2656374c96341f58c8a0adc31f419d88e63d6a0acc4250a55054e32390a2829b12c40f9878282930c4c73d411381c60dca05dc939131a0f1c1e7894a81731acc0ee40b383fe4e82058c0e5207d005e32d84cd0c7d003e10d8da9001e0bbc14f8da6801f005c05d80d3276234fc007811301623b8c25884b3017236dc6dc8da3088639b2058c00f276202cc05d80fd016207d2059c113001e02dc00b8d9b0176034c06093b11a7e02cc07d80f70fb636cc6cf8db9096202e40be8db71b46448c8b08daa8227003c1af81131b4602dc00b8d9b0176034c9d88d3f1df23eda089c0bb276234fc05c8db31dc603ec1b58d9e817302c46d793b11a7e12c41818db68163005c6cd80bb276212bc25e84bb1b663b8c6dc80b91b6d003e0a680171b360524380814906ea1b7c3bb9019002e366c0f48d9d0522003c6d180b1058a369c0a9837906fe06746d781131b42399c6d282410591044e05d8ee3002e366c05e8113188e05646d688a71b69067605d8ee3002e366c0f88db727620c0c69f4153817605241ba86df2032005c6cd81e91b3a0a440078da301620b146d380c1016635e46d29423046250aa0a4c291001e368c05880171b3602ec06993b11a7e017c7eb8005006e3f746d0835f047102c600b8d9b0176034c06093b11a7e02cc04580890162000c0068da51b3a01cc1d286df0e1a42740a9400fa76234fc05982971b4208bc05d80d301820a440ce86df1f9e09cc1af800f20320b546d3942b1b4a09d400b8d9b05c235e473881e91b39003e14b8da1045e067436f8fcf04e60a4405d80d3276234fc02f8149001e1e0a0cec2971b424ec469f803703390a5e00b93b11a7e3be414b400f811602240078da51b3a4664139429785aa) (ReplayFast.packedGroup 6 0x488c32583830b523bac46c40239032006c93087eb1e7601ac0338023071e21f4915890a80cf456c40c40239032006c930806b07e21fd43de8023018a02f40368067263a01a4230829909aa22f4275820b045615ac10885f11aea39a47438e83046a5042034c01b071e49843f687cb0c1a11fc1f280688abb050c9584069819202f4036806708c221f427988cb1b82237c2b1814b00d10fc6011882880d7206493087f30db21fb43e5860d00da019c6f68619049a10541f883150636118426a929f0ab901a6036806b00d222ac711455d903220f41d991a911290fc634883f08047006c1c98022870701b403487ef113214cc29a8e3e833f0eec40c4023804620641c18695033e1aa43f58f3b0772218442e917710cd0fc603680672212378442b43839032006c1ca888084273ed45e4419f872a006a0c5c56520c6481202ec55b1d1d008e011806700d208940d0805d1031008e011881900d2019c0d0805d877204e441f40238416006c104819b004621d443491970b5221cc43f88790d2221ea011c01b03360824105887f00da019c3a1855f0fda1fd43cb87bd25e621dc47c886b10e5006e40c801b0046017440d818b077238f4408418b80360174415841510464424412405da78a20640118f7d0272062a011c81900461b6c431801b105604e49c7889280471b6c00d881900d601a4011881100ba0efc1c18813078e20b202ec19f00ba20720cfceeb0b5245a4416405d8be615f2011c05d0046082a02ec6db0036067c02e82090aba01a40358383077e20844eb88111a4e2074724882c80bb15942f080c5017a01741158e7c80bb067c2f085b523c201720cfc8190db6067c10983f10b6a213c09c938f106516d62b2806d00d2153c7be85a9023637fa1f8c213033e15942f088190036031405e806d00d601a4033880b0456204c70a8e791cd6358c34a8f3706c621e43fb84bb03e21da48b683f08427067c2b288190db6006c1048213041a157440888131e6e1fb43f587971e761d742da85f382364e3c1d988148b6b006c4098819018e031403680670a3e19bc41683e723c648ac2da83c706ca35f417e86fb1ded157603480670349067e2b286db0036031c062806900ce45cc27b87ed0f2e147c08d855d0412067c4088813271e38c41ef88b68abb15948b987ed0f2e3dcc20a87f50f7a01b40338d690be5009e0f38216804701a403382250349006e03480670046006c0ba80270aba14540a2836c8db70ee440c455d804e20644408027103201a4033818b05aa031c062806b00d215741af83e70db614f629e8e308db7031c062855d06be0f9c034806706da071440c806d00d6158c36d8d8d0cfe209c79581811afa0d8c6b846db80d2019c471892f078e0604715455d9032009c8a580c5017a05d4034806704560db40e2802700d60e0c4eb882126920efc46e8399250e10542ae856311de236a2aec06d00d23c247188e5d20c214ec3ff8f0c83170ee4425402780d2019c16a8e4b02ea031405e806d00d2019c1158fb10236071401388cf0316238473688c91dd60d5c47483cd049a13e423084150a42489447e418b9c96009c4678fb1023601ac034818b029621fc1c183bf120624342ae879b210915764048fc51211062e2ae820903164a7438c4027804e1b6c1af80c51f62071440c80c707ce470c795814b10670ecc4444027818a02f40ba822b0b42392c34580268db7031405e817504561684725868b0db6009e77583cd0bf61aec32180268db705d47d881c50236392c40c86db228e0cdc1ce868d269220cc2b48563118120ce35587ed0f2e0eec4628b031c3620ca462c24d118e498c46246db9f0221d4439893d0db61aaa7d8c06900ce0db2795c069076638ac1e388949c9701a4033814306d91b6e36d8b029c7b050c295868506b122de45b806d00d6424c1b18e358a6e3ae245bc069116e38ac29b8efc916f01b403580691167424c71a48af8c1a4b4240cc819116d22ae3128e3c913b11ac3408e38913301b40348e4a903322bc40c820b113222742d888b30abe3ec240cc8af1032226444e4819903222bc06480c700da01a47d988ab0c96196c725cf2b0a76392a7d9c819115e22cc7d8c68f0d561fac79d92171155206645788991032227244cceeb0b5222cc91188aa903301a403388b30ab6158c44c8819044a04ec0d04fa58d0a3c6c7d1c2bd075d3e4e02b92d89f170adc70d83ad0d060cfc103902b1ba10e9e34383a725053e06349869510e93df603380690345304e31c863f061a4a0a50ec68926aa14945f84a0fa60e28742ad8a0e8fa7120c3e94aa9a576304c5544f758d5e1adc30045838b06132c9c54f718752070a13cc5e704f13dbe25e844096171a4c5854f659e6614b25ffcbff24210dae1ba836a9e9f146c1294f3d89fe2da220fc51b0086107a796c6871e371444287802e886b00ec21a4f178c8e0dda78ac1e31fd1357e259865d09c5324630481fb0c0130060fa84cd1ba108a618a8c9080ff01fc11480fc97df2fbc60c8c010ab22f8a17ac23305ea0aa26a8cd531abe078c6a84f078c8a185415a863a901f06044074f03856e43da77cc55b26753bce044905a9dc702247e44edd8a6a2f2213cc4ad01ca09e486f4c13957a16e45504bed97da304a584cf371e7a48aa57fc04d085d0a2e1be828a946f14242a849479466)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f0e5e18abc9cf319fc6eb844710b929161dc8a4493570ee44d5417781ca05da011c1711cb63b2c05f81f7004539d60b88e5b1d96401a739c927077a2442422c0d5108917ae2b285ea9abf039c6af46a18d261a82736c0d522510a0e25882829b6b03946da4b3381ca2cca39cc0dd0e7135a62928d689cd30c147aa43cd81f20f326d9c37b1b65056628281589cbf019483f48a185de22822e1c5c30c7539762568e80881f00ac2074e5785e63b52422c03f10891ed60f687b49c9b00d486345d38a12174a714c0390c6d1b3e0c386ce97fb038ca0f40b183ce02c2141c1e7050523fe47f8bfc9b6b12bc7144b3383ce4f4a39ec4cb0e7928361de89c6922728344e588d51225253e6da83bb239925364a6855b0ad2253a4a6c94d0ac62cca697cd2f24f9392e02b842e9b1b36344f64e498852028402d4bd397a64d5c1e383b315ad358e133805706b92fde304836a97b33cf45b34b439ac64a2493c4a31a5c22dba4cec833075119664ce8b9717b22fdc79c83bb07661fb45188b430f2e098c32c90848fef10543fb4b9d87662e7271fc25f10c138de16d8e4c978f05bc76585071841261e77c8bc70ad2261a550c5650ab62a82711caa30ac624ca02ec41900b938560d381070349366671581811af9262e4c58932826b16940a180670856108c131813497db0bbc6cc41ff83fe40aa43cc861084621e25f3cbe717d9383e0db82bb01a1382655492c497e7492453b48f1876a23c2529c67f0a9926164c2856517e5163e34a8a5283830704704858f0d0a374a704c1c10b212bc66e9882695bf2b7c5784b1f82be47c24f2c9e5163d2f3692f8bcc9133050c44c88e69bff2f742b489a09bef2f842b489a49bd32dbc2b4896092eb4ce44ba4de7876e2c6a6f2c1431c7a0d64215842310b937866cf826704be27fa6ebc685067a4cba6cfc35706ba04fc42e49ff846a21741ac49af964a4e444ff49ad93b2367c4d689ae9b6b27bc1db8b149b1b0edc5894aef877248d45774c05840217724fdc68f0d81279e4fd83b30776279a4fdc9fb076e2c8257bd1a1155d294e57b83b914a5278e4f183bb18092fc6083865497a321a40ee49958d622fc24bcc99517a215ac4bc4d758d561fb43cb8759243a0d426b4c10d180d2f2e06080cf09e52f1611a8b009787297c1e18a72930b2f542af8bca86170c2c5bc855b16d5243648693db178523fe47f8bc50ac625da47fc5690ab6261247dc8ff11f5358e1dc9278963f27e41db8b1e96830ecc5a04c05876e2c724c8c613117925d64c8856512e927961d983bb13c92d365d083b316992fb65f68c049ac3014c0ee4d5b8b161adc3434bcda62a2f326a5c3db07ba03424f0c3bb13c12ffe2ee82010b212fc635c8608952b1a3c2d78f7694c329844948563151d29862ad85691255207e40f8a1d8ab6158c4be49f7876a2c5a4f4c20701a1275e2dc915693170ee44b14989885637da4afd23f153124be49783b907662992497cb21076a29e2486c5630ab625d2485d233152924261dc895e9207050443048ff87720ecc53048fd8266232a47dcb1d076a29d236ecd4b271116c62d8855f0db905de0bb92a291f3171c51b48f3814a169c0ec47f78b4e1fda04ccd9b209e0262477c037230523a67938f191d823a8c9c98f1c8ccf157c33348e3902a14a2033c52d00ce141c282826904c200ba470c1f702e10e0e1c181da91bf050c9c748db9316426a46cc1a7034608740b94239853608e2467c1ff2565006e00d8a1c9197006c7b248c780364752462c01b23e9230600d8f1a917b006c5ff48b780363822455c01b17e1226600d8e5e912b006c6f24893803636d2447c01b1d99174e00d85d29113006c4f4443f803610fa1bcc01b06f1220600d8fe490ff006c739487d803623ca08bc01b022d052600d81488ec3006c3b0487b8036484a43cc01b1bad21de00d92c290eb006c9d9487380364e7a435c01b25c521a600d922890cf006c6f4486380364402430c01b26c9217600d937689df006c2774135803604d2427c01b26e5212e00d906c907f006c982483d80364aaa41dc01b255d20de00d92568c3f006c30f4833803642b2416c01b1f4d20ae00d8ebe9053006c7d5482580363582411c01b1bcd1c6e00d871a9043006c72b481d803639d240dc01b21d1034600d80d09033006c7a0402f803600ba40ac01b1e65204e2cb8dd08ccf16ac4c446658cd60f922f5c4190bd6199433390b90c31204693a91f2901715a43cd47f7814a181c0ed846325351efe32380a505cd144e01485128f3749d490c462f8c5e1aea3b4c60d0f7d1c7615b928503e91c6600d81bf13ee11ec95746db8db60e946ac46fb89a643e236dc64308e6193431e45f18b3617c232cc11b1bdd17c600d81bf0be238bc09f8fa48be7006c78d8d5b005d17c66f78339037e476432c8e1b24e516d62cb86868b3308b473f459780361c722bec59921ad0fc600d825f260a184c7964383a74607721adc4250fc908d600d813f26f1082e083816c83ab4dec0b6419f807238da064c3f50835019e033835a818f050c0eb40c58c8a18ea05ec5971c1d01b67e786df0dfd01ae257843a80d315d423e40678d0a14b2011c0a703a9006e0cf881900360a7c0118299106e46a444740238046206441d802300360a6414f88192352224a011c02311f6032406388ff0cb6) (ReplayFast.packedGroup 6 0x10361f1881e881724f457142398b4204e49b0822504710b866f080211cf106be0d785c71bc210242a64273837e166c287847b0b21098630986410c7235e4834425b888e153a09ec9210776259a067c0cf24a5003e0078433050a0a6c14a83391bc204f489e938f1b06237c345825b06d61a948328dc908c22f2c1308e6125d20f9a130cd970756071416a893a84b7003c219833911be360c9c78de10c2604f489e829b050a0a546cb824d0d16111c2858ecd0d0e1a3412d864108260aec2a784151ba63dac11583e705aa24ec4a485b704e61e9c4d482e1133d096e19c8ecd088e365c6a7854e84ab28448448a2083972dc45b9921f16dd04f6007938f06721a2c362802307560ea40e5862e8047127c1899252801f378409e913d001e1034336813d088e1114010802b005a18e432086b90c8a0afc06080cb014e22642ee85f2800f0954003825a801f04f4309840b0c7219143208f47005a4e5435c82bf01820084053802b0196226428784131bca033c2f985dd0a6210542d4857517960f8422e82a5049a003c130802303ba08244f186210fa2279c4f089db0f7a13742f740238272361c9978d990d1a09cc48e400f849a0fcc01080230272003a44cc1c307064e640ec488b97460ecc5a7440b88061b1423b840b04c643743228e2703a60ba4150902d08c118de3cb8b0d17a649d48448b5916520f0c5dc440b8806102c31b8c0d26c11da699187ed13c6253c93a89da8c6f04f420584031c7a00841f08c0d08c20d5c1478e7906d6222c474440b88ee11ec309802b005a1f345e584f3182a02fc07c8f38827b04f4336840b1bc21004234440b9bc204f401691e508161034010802b0cda134434581cf0bfe1fc422384570d7219143528637054a029c6e48353070519b62048de0827b04f4336876908d3181c6f0861308d22faa3bfc6c521ad1da62108de08cdb04f42388de08c6f166c9a6859109a630122e5cb3f07662dfa0e7c0c10186196a09ec1cf027a172c6c186851bba2334341867f26c2093419e8139052a0a6c46c81a70a62458c2a6822309a6408c6f080a709e615d42098415001e09846f384f7928e279c4f189e511ee2c92130cde715c5003e1f08d490ed2351c0078f1d0c6e3c820e7c4f7120e1a0c34285cb039e11742098260839f1b1444c89070d0a0cf433f932f06d6437476582c107c2244c22c86451c4e073c0e982d5017636c22b3c6850d06104c6f044f78b9613dc03e845d05360d5c34286830676104c4ff44f79132172c489841521ca358c217840508b20fcc27b824d052a0a14011836b17ae4cbc3468273144e28f42b388f713c509ce60f837e804709341f087691e3a3c847928d851dd23b0417782730a62008c29e8d99128109ce070808d096a220c72f866d0efe077c0038fa9128614f41394769961a2b8c3108f43264513de44c83e106ae0cc433f8dd706d63bf45868ae317a6160456f8b0b09ee1da2489c461098e2b622e5c5cb26c2378420184cd15b23032445cb0d15c62f4c9608d8c8b97172c86e82630c6a1b14322888b05cd172e6f0868b122610446f586a48b03172c2c04deb9bc2244c1ab84cd0cb6032c23d89432046153a489c635099a19fc6eb891315b32f2c32d49139bc2008401184031c7a118c606846106ba020c150811b08f6244a2e5c5cb079e2b6458b4ddf863637aa5a5cb4b07662e7a6d8cddf1e4a3c846d88d849bef102422287f0827b099c09e49a7888e153248ec9a713464f044cf49199236247448c88f71241370e75487de927b4ccc49e83c7103d36666cc8efc9b172c34571926315bd34fe27586431ead307e80b897492930dfc4d149459cee05fc71549439a7e05aa4a0c9451286250447b894892cb07dc6c5495392ca0ecc4a9485d867221742348c1e9b7f256c2d7895c92774d6429e893a9b3f032c05f832e9b2f37c46e183aa99030cbc6404c1f8d062fac42e4c1ba092302260ac2bf1e35303614d846097d711c47ad4be38ad226625efcdff24c637da320c6130c812ef69c3858c8acf268c5ef8567182928f660d89a8944f36fc4d34a1b977a307460f852317c516de4bc89a68b572fac2db8c0d0b56300a489c36b014e37145138b0b12263e6c27b927f1435289e51e8a2f144e383450b42698c863c6a130cd9f04c209a44ff4d919cca154a6c5ce65276e05aa6a4cd491b2e36446c584831ce13ce60e190689e6f016c21f4f33a2661fc2462c2bb11893cb675c81811c3d3766a1f908101aa3762795cd4720e53c6e00b863a9e333c342ff80170c263d7a786c5970c753be616c83ae9def035c7df43b19d22371c1658ea684b30ec412c400f806a00cc0074eeb845e22840ab4add81f213ca291c60d0a4523e6351816511f12b6e93386a892af255c2b5856916d52b5e56b8adb15ba17ac56a48eb8f961e5c30c866b0a41199633288ea9d1f1f2c71d8e8f0c353b5684491a10fef046c3fb4e8f882a3a3a6f3c94f0aca27866f383b313c13b3619c8b889d7f0ed45894e8190e63a040174aa195422a3c2af8a9297b34c7c5ec4ea384c210fa747c24d11b5379e6f389f4921f0eec1dc890e92af255c2b2895c925b24a42b2892c9d0f0ee45494e8396e220445b04e818376233c4474e7fa136219c0a948db91b61eba506c9ab141a2902512cf35211228926c6c81113b736341d983bb13b5)) (q (ReplayFast.packedGroup 6 0xf8c3248f070c1a098c59c83e5165a44f48a887af014a08d420a829d1e6d0cd65798b2112c62dc45cb86a9211e0f3c19a85690c1a1fac32491690ce23a0c2d484f9113a2e1a0e5cb9d169102ee96082c1039640e432587f307c61eec36c80bb161a2f4c330856924c6183488482f125a6011431480e707d608bc8b341cb95be4b0435487ed0fe61b640e58b4107662cdc4a885691022265c1ae8b2a839737a45ca8b6f039638ec1aec41511b50d4e05980fd05c302cc17089ae839737a40e5881116bd0b8696086a90fda1fcc3f587cb0f761b6479d89e713c627942098dec825316a4324889c81670ce4059855d1bc6108c2158e3e81670fc409480b31ec20fc409480b326063cc41708def049a3de434b8ded0f923c4479d84f91b760d4c1dd89d522ee28ea1a9caf5174623dc1b08dbc85c3003c1f8812901664c0c19c868b02360d5409f81310b2e0db411a813d1e2213e47bc860d25ba106491383e4827b0b843c34129867206fc57885f081670fc409e8def049a02cc51a92631f1102ce1f8813d0d16003c6f7825f04ce0d4c059824d25820e5419c835d0d5204a42d0927303521fb43e58def049a0ce41ca840b1336498c518841916be0eec503440b8fe61b643f687ab0f2e0ce45088a21058a4c3427c857f0b52096c5618bb117ea19648d08481253d04a6205926306fe28c440881291b122eea205ca111442362451540b39bde099c12f8339107e21cc0dd8e61104e029c059413d87e20ce400783950d16046c1aa813f0262165c1b68235081a4b04208840b0c5e10dc09e44119342302481d8bdc88174b0435487ed0f2e1b143c3840b082210de35487ed0f96111430692db20760f945dc441192de25f42f58998881b4b041ae840d0c5e1aa43f58f3b0fe61b643dd87ed0f96104421b844524c618342098f3520760f945db44458d521fb451888eb207610645da44378d521fac79d87f30db21eec21b92632212104c4b5443792360eec4b044118d5228445108e4720764c344c185a904b5103696086a90fd63cec3f986d90f761fb43cb86c50f0e102c2068411086e104c931443792f23a0c1dd8a2488271834911864b22f24a7c7e281f30cc218a403282fb059e0fac41888f488231aa43f6837f146240ec93a8bb4881b1034884896b0fd63cec3f986d92446192c7e28dbf07d61982206c99312ee17ac4b4440b92ea09521f8c33904c60adc8d4832b1a5d0db612582bd04f634ba1aecdf1104e080c1d5404f80ae013c69f435996a60ecc5d343538b4e1e1c74082e18c5e1b12130cae30176158c2c04239930e4cd20d7c4d30bbd03f62f789fc80474e5c1974019a6ea480a007c01906721a2c6f0800f01fa1a9483284111b9210cc9c7932704ce241c317802307560ea40db82bb10323032011ce610046029c1304129976a498c5d940fd803210cc46f800f06724e3c6c18d97264e241c6f084470a9e18cc6e988270392374c2d4829b049a0b5407e82bb07520efc182891d123245a45ef8e9a81fb2064068829501f900660948359003237840988d830d4a050c1ab811b04ce0934483868b20ca10441f88469035e0b8427b4019803237820d7cae3258208e200cc12906b2050c098811b06ae099c12f8d83120e003c2d0868b0a16184c343868d035e111c317823906ba3034201800f0252241c1ab8d8306b204c41ae853104ce09341f085a1052a0a6c14280190c721ac43ed86091d9207340e28d9912820db421b40198a6216840e780a706a6153c6cc85cf118e25040e1801906db396445988830efa1e047b186e917923cac6ab435d8b421a2c9e683530a9e173c2fc8f390be90d4e6f8896503b108e65718bd3017615a422241af8b8e17ca094c00f035e08e4094833d06a609340d7816f07c237946c58dfd06ba103448e817b1c550d761a9824d05360a141b6853d12810b86205876882531a0c6f08021067a0cec00785a10252191417085f308f617243f842e18d06378409486451bee003c317936906ba046c19e81af02de0f84170845d05420a3c2b3889105d218d40e6841315c623a44a2895288270f84960840b088a23a2170c6831bc204a4007862f26d20d7408d833d035e05bc1f082e115c636644a942e18c8a05bc01083e10bc24b04205844505c2192431c8f0d08ee0e6c15882a510460b5c209440b88161032170d2c1264611147ce87ed0fd6172c3cb875d16062c1c59e8b75129625f2094c35d0d06378419d867f0d0a003c2d0868b0b6e11ec4b88c13038a1ac409482e1127e3d1c9ca82a485c3073c17045b7801e3784317936906ba046c0d783e10c6e16dc571866d08ba115c14787d111d119b69b4800f1bc218bc0d7835d023616dc33687d18bde1f7a336c00f035e4da41ae811b1bc218bc31b85b715c60cf40b783e11436366479389a30c9626a22dbd2c10b6e1da4206c8ff130e207c325840c8c6f003c6f0862f06ba046c9b4833d035e05bc010833b07c219240e780a71ade0b8422e8457051e159c31a86371b8619b23d3c3bb0fbd19b629e8dc513a918de96085b7081a1da22dbc93d0b6d0b866b78c8106220a920d7cde1004219fc342800f0b4206bc31b936105c118de1a98263067a0e0c42e9273014e02fc0e1462f8842190c23884eb222117be1db83bb164516de57184458d4e18dc3f644139afa39dc71591b51ba9) (q (ReplayFast.packedGroup 6 0x38c2445c2b9014a02642d382250fa239140ec81090ed3165c27586432136054c73f84730ed110f64118893056243aa15cc099087a087c00782b9072e341c275862f0c86169c35d89ad0fba209c41e8873814210a48b247dd89d618bc32181c703760ddc252842910d510f600782b9072e0264275862f0bc211fc301843d0b9a173c4d686ad009f013c8d146ad907a21ac0dd8826887b3c4c73e80e521a641447188f0903c612bc26f87930e5a085c10c914f05360a3c150843d0c9a4d622e4c6431c2218e47ad809d118d0ae604c822509d64d6c3e882b90af3190c23985c90fe21a042cb81bd1ab10ae604c8225188e1ab43f687cb0fa21abc275935b010a18bc32185a70af2173c2e687dd005e165c09a886b0386076424b82b9181a08f42a28f3f0b6921ae2cb87db093e1a9215cc09909d64d6c11287d1001e18bc04286ad0fda1f2c2bc87dd0b2e00bc2e685cf013a034413d82b913591f760978b1e8af3190c2d3905108c2105430c860b026a11b424b934f0bbd04d609a86388ad711c40174099801e0262125cf5d005d02662bc80a5013211cc87d845902a502662bc809904960d6c2d38427048a0b243d381410f7e0ad440a424b8496255c1dc856a8db723c45f94099849615e41cb85a70db6109c303847101321e9e12e826511fa225236dc6ad049615e405283970c86169c04c824d04ca4a349a987a70db6498c8bf91ff131a2ada3d3c2b71e0617bc414887681330294160847f13663a7c6ed8d81007a02622bcc5790eff1a242d3877e8af321ac12587a70d5a1fd43de87ed0f56190c4dc8a0d24f61a5471d84150fba26dc27c85790b5e270a3eec3bd11160ee46ba812312211b6e05283b9076a480492192991631092e12587dd014a21cc97c86da90e73c0c14a844a8db721cc2b29243248e1b6a439d20123fa1b6a3eed2f9049626e42b2927a84971b141258a15014a0b040ba80850fb9092e125886b935a1bee3e486810df5092e3628643135a3d2433c8085113221cc6838299051a092c43581371c9122664dc89c3256e2d0c878922291231f441e787da91171ab43f6879707720ef41a7908913e5146620c8519240917ce2cd91210be521ce23884210c264b9a1b0c361259121762768f94879f06ec1e7483f8c8611b42639110906305048d148078212301a3eecc410fc6316a3edd13d1d5a0af401747d1826e468a3e4c47326551e9e70c83bd0ad724b42b4856b15251bee2d3847308d647640df81c10df51d2e08392ee870719142ae838305b218fc31d84cd27151c6612683bf0e96186a352c6a510e502f62d281bf0e3205047c980bc8dc71b8c80e81d68d8f1b1c883476984ba099a36dca5f0aca2962094cf9d02521ffa353c2b71a5d1a9615e88768823457c20890f28b0311cc0fa871d0d021602350c50308d638e432493628d3b118c879468d8dc201da336c3450495072e6e081cb2205148620c85208ccb046c47546598d0a237231bc915077a2982125c615049517c629886a08bdf184c5f5435b8a0a0d6a2e5c00f223d170e0f68df28b6f039482a459587ee39722c0c6db23b1159e0ef85d68abb07d4600847c89ef1f2c27b443f8d2a2c1a098c02b026210fa29ec645056e3c6a291cf8722be0efc32493ba8a3f2a1c20c8a9689ef1064332447788321882234c96d087501fe278807e888b027c7674437826e3582219c5c908f24dfa209c3b314d510463248e1c881b169400e81410705102e00789ac879f04bc0eb43c9857a21821cac4590c010e3e57b8a9886db0adc2e143618aca2f8a1aec6bb03ba089436243538d721ac46ca43358b2a1632133c2b50b85097e05f92ac827f1cfc7ff82f480cf050c033842b08463a8c017413d80a238da07ec8190c1102ee5fc8bda816713ac7a6400f81660e3c007868b027a3782007c0bb01fa10cc133825f06723784345800f132202ec07e88df027e0ce4483938f0236241419a87a706a503f605d800f079203f21acc77b145d0d5e20a88dc86a73cc47bc83bb1412148c519433597324ccc5cf8b630a462dca07ec13f01f90b8621580bc853b18ec31e861308f904fe09f83c90165098e19c8def04ab386c0e4844a8397182c6fd413f816602ec716813f01660cdc05d868b039610cc126825f04ce0954131881f121a4ccc3ef89871bbe23fa11acb7f0ab62dd20e5c13f01660cdc05d868b04aa08d40e5825f04ce098e45e86131bc108d640f894d26661f7c4c388ff2696192c11a4255a3c202ca09fc0b3017638b409f41cba78e02ca09fc0b3066e02ec1ab825f049a2c0409f811b02621a2c0e58bc50b2e09cc45e869d0d4e1fb43cb82550f96186c6f6866b0f2e147c51841cb81660cdc05d8357049a48643e589e31bda279209ac4d30fe102ee1c780b3816602ec0e5813501f908d63ee92d6839702ec09a82e0817702cc1a9826301762d2c1ac8ae311163f1440188070f961b640e583b30f962d1459d860d22a20f9420a88db165d072e5b98b990c1a45441f2841511b62d8a05dc35304c6003c0598395258202ec5a681cb16a20ecc5d241cb8d521fcc36c87ed03960ecc4aa8b3d168e15a48848811082a236c59841cb8f962e6c5ba89670c1a15a41f28e8f16c902ee960835304c602cc0078395069602ec1ca81cb066a0a7435487ed1b721f2c11a429d87860f1c57042358766) (ReplayFast.packedGroup 6 0x35c4079892d9d560bcc176887f90fe3af2489c92d1d5603dc489492d91fa1e4448ed0111b35244e73589130dca1cb448dc8411d71244e48d8e6a8607006c75b84b112261e443c790110dda0c0c75580ed01ee03cc6e38e6b1ae2246e01989199aee3ae2181c01b1d6e0bc41768eaf0606371c7468eb11b3624562288d7086073a9c00d8eb7199603a40758d711cd63db4a0a8e8902ea1e847488df505b20c0a489c01b1d6e034c26f848101e9241e75d80831b8e03a407680eb1d5623f46b88e6b00363adc069823f120b017c3c8878d202202c4001807291fb006c75b85859abe073c75e45138a6a3ae2041c01b1d6e3aec25880831cd603c46b880332272121c07ac44f1d6103be6b8803300363adc25893f68107021c00d8eb71d7612c40778083016103be00d8eb701a61b7c3c684df090e3ac475c84511ae200cc6a6408380be020c6b8406180c2387a00dc0ef01ea371c6b8851300363b0a07dc26b1d4d006e37086ed00363af407a8d7101de371c07d8eab0b0a39b443f48f79f5a23d6163887f8c6a3a9a2c2ceb50b0a20d62298eb28b0b3ae436f877700363af407a8d7100be03bc6e3808701f239ac07d8eab096a220c5fe85331d5e193475d451381ea35c407c8e6b047f062475c401b9d7203ec75582f301ea35c402f80ef1b8e00cc04380f91cd6034c6bb86df00363aec25f81e70f05006e06980fb01ea03bc6e380f91cd6006c7588d71006635dc11f86e10dda3aac2898e511cda02443678ea7058237d402a826a8a271b8437686df00363ac407d8eab05e603d46b8805f01de371c019808701f239ac069851317fa1e0c75781e31c3e024c2428eb50b0e355473683a51d4d144e25e84b91d663ad42769116847f1b84376823f1d55006e07d8eab05e603d46b8805f01de371c019808701f239ac0698ccb089a3acc25e8eb91aee1b7c370877717fa1e0c3768eaf03ce07840f18ebb1ca2387c00d823fa1da3a4200dc10f01ea03e400d81a701523fb4351837b106a21fa00dc10f003614c42a4854108760fcc455401b821e03d407c80bf237e36cc1c0887f20ca08fc7ae801b0b0a144a235c20b1be90a1e7358d710f42060c6c38df482a7029487d851108e6191c2358f070c7a1a0434186750cf60ac46ac815310fe0a1a477c1bf056e23ba460c67508d5206e460936f005d14460de85111ab1162e4278fee82a7169c0a9881b0b1523be7c591d691d3118c0fa862f0b9104c61c583390376373477c813091c749dc4714387867e0e1a359c6b30d62026c9fe935c9097191c42588731cfd238e0078ac884cf425c6ae826682cf14040b38f908fef13e48b987ed0f2e1eac58187f71ee5237e2c38a1e919b13144f448af8d2222bc930408b81163a4a45ec7291f9a1cac7f18105179206b429885750ba922ce6fc84411e0a18947584863826a162a1b0c36114791a1e0b6886302d504563438f5d022a21f244ec065011a12d47fc489985de45ea448c10711174194455486b8406082a33ec67d17ce2fea135c23b001e09aa3e4c55f24b1172670d868303e907062cd864308e61f248ec81c10cee1a042fa85c8906b15042a48f5c90631ff477a91b285bf4f3416f85f48613121c7a9830888231fb43f587ab1e76104240ac0d91cf51ff625684810ff9201e2a38e5a8fbb1c343bb853b097634dc8ca47d1807201cc9fc80dd1cdd19f65f38c1a8cb70ac417342d5820e0b5213ec4c70cb501f6344807d11c609f4294842d8cfa10b23e3c029003a09aa3b4ceb309763aea1a1c6a3068518de31b920714cd1a5e34b87c68dbb131c3f845f3a72e3c6223dc64508f604d42f946ad867e372c70d83db0c5e14f231bc3b3076a29ea317c6130376165c44a809f08950d0e1a193ae8bbf15e443c437786820dda2e7c5a502823e4c29545cd88da44422bcc14112e510a621480a121f50b860a082e0885b1a0434286dc82cf059c45b435b86b6218421681410a5d11c65d183b9159910f655d91ef153510365df841917c90f3e0b0822103490e0e2c885d686ef097472942b98c8638e4239813484cf04cc45b4261906a26da064cd1d0191091632285a502764a847698ddd0856108c3408507102a0e0c13341a1813e1032051c0a308523c5a02dc09f04ca01f4215814100b5032e2d09324809f190c945804f0d4902662d38890809f190c21284712221008e04c8643004620c40118099009e13ac007909b02a611b4065821f0879032e05285a71c8a201c0ec404f8132008c11287d11c8a04bc3b44023804613ac04c40238c86013c00781a1072e0ae404c847f1caa109c45d824505922f1c1bb885d22221a0434281c9039a11b401186030bbe032c0ef82071ba6098477d8e591c563b8404480611cae196c77f404f813213ac02781a1001e02642d3864310e6087c31783cf0c0226b441e87dd104d013e04c804f0c0618bc0d0800f079f026415c86370b9e173435689ac834302642758099044a1f4431785a726b615e404281a10b2e003c321813508da21ac4d641a1825e0f3c0d08d5503ad0ae604c86430572222c418c68906b620c42fe909b02a64a2c239886104ba1854133483186b63914418813310c2225415a87be91170ae4052800f01321784321888b072e341c50a8899043e17f4252843c913302942d38e4503b24a3473e81091e5237c474f8d8111de)))) (q (q (ReplayFast.packedGroup 6 0x387c5e48e51074640c2026c00306f63982004c53100061a0c33f868500363adc06180c119963abc0048dc7009a39ac078882d1ae23aac1788eb900fe07ac0f78e511c3e151c75982d31d861b7c3bb806b11060fcc75a88df022a11fc27142d3830e07146fa407f9ae200cc04380d321010136757826b1ae2013475c826b1ae203cc75583ed05e207940048dc7010e14c4001801b1d6e02fc2f4807f02ea06140bf8df51c3e151c6c38eb3109e01941f9846880ff021c77b88a500fe205a135c1e50012371c00d8eb700663ae42f481b39aee0046372872d2161002600d8eb701d203b40758d711d5639ac1f681e50e763ae2001c01b1d6e034c0088eb9001235c41358dc701da03ac7558e6b0bd20624001830303660b4c6bb8eaf0dca0fb40f291a48607332c25984af095a3af47598eb50a7e151488942d384d6371c75c80091ae203ac735818900363adc2f480ed1d5600440d98d450cba193475e41b3800614c41698eb104d6371c0758e6b001235c4008801b1d6e332c0028035006e37d474881b31d661ce470f85490a8222420d9c0030a6209ac6e380eb1cd600246b88eb90022034c2a38e1f03c6203a001ceb9001235c41358dc701d639ac0c4801b1d6e17a40768eab00be034c1818eb3095e06cc75e82f30cba357c6a2878d000600d43c18df503c2072472841b384d6371c75c80091ae203ac735818920ea006c75b826b1b8e3ae40048d7101d639ac0c485e901da3aac06986e50e5a1b240d98eae8d93030c24f430385a63ac4008840120a10b4e75c80091ae209ac6e380eb1cd6062400d8eb70bd203b475587d10dd21e5447e426b801235c475c801100363adc05f826b1d620b4c0ba8f2d030e38146fa8eb30a8e082a169c26b1d620b4c061801101820c0c735882d1d5600246b8801b1d6e3b0c7d686df0dd20b1c3b587951d4e413475e86351b463ad2135c2d30186004406083031cd620b475580091ae21b247d682c105a20b1c7488ea700b209aa389c4ad1d691b2616980c3002203041818e6b105a00246b88eb900363adc05f8ccb02ea3cb40c38df50416041c2a4854120ca22ac27142d38186004406083031cd620b475580091ae2006c75b847f0906121c75a8eb1080647ec36482d30fc51b260048d711d72332c0ba8f2d030e37d402b86c9020e165a364c0bf00ae041c3434303801235c40198eb90022006c75b85e91aee062437086e50dda1cb45f48e510d923ac4318847f09060c0a364c0091ae23ae40198d770dc21bb42c2c01b1d1a3ada004c00908ae3aca004c0e91b8e021c0788e6b01e63aac75c801100363adc0698ccb0b0a3ac4026800908fe120c75a84030b0647ec46f85751ca207843648859035a37d407f81050b6a387c2a4818f0ca91b2625780650bd21c947ea90ef0f2a1bf43938da906320862004c01b1d6e12bc0788e6b01d2371c75c80bf1b6a1e443c78ff70dda462c6fa8653001210ec29885371c3e063c105465381d2371c318c0d3012516160788e6b01d2371c00d8eb701a6121c01f8db50f1e1bb404944e39d563a442c2904f23010c267288303a49e3ad2089c0eb1cd603b475580e91ae2006c75b8eb3095e0194069803900e61b7c37490110ed61e54089865d1d7a193475781e521fa368c2358ea68227006c75b87771b4214c40758e6b01da3aac257806501a635ac2718eb50bc20dcc728808903c2044c73d887e8023006c75b8ebb00220a0e2f18eb880233aec1818eb30022371c1418e6b01e2073c0778eb4839f03c46b88033039e006c75b84b1227203dc75580f11ae2021c032801b1d6e12c406980c3017e332c23f84870c6a18c47588ea7080644cc17683090e8e3ff482f901120ae44ac761858503da387c0ba80591ca2043c3434309858e0bb403282a91cce08b4748887d123a20540f681f11ca2043c70f4283810e019400d8eb70962034c0f3830901623fe43c6828309be35c4243853b88ba3ac2184c1cf00363adc25883091ae203cc75582f105da3abc75386530f221e3c7fb87850c6a3ad41fd848311061b24233853b1ca215d470f83a51aa9194e00d8eb701a6137c241846b8c6a3ad2184c1cf00363adc25880d300660a0c377879109be120c75a86351d8e3a9a141c033202224620e7c01b1d6e12c406981cf1d6a0fec2418712839f3af40e78eab01e635c407b8e6b00ca006c75b80bf12260c243fd87910f1a404449687b31d86195c14181750f42060c298846a8613073c75580f71cd6079c0798d7100363adc25880d30186193c32983091d6224b43c887b709be170423f8575226524b605f8ff720223dbc6d68ec30a62387c0ba818308d5244e6b880331cd6021c00d8eb701621b7c48c41cf810e019400d8eb70962034c06180bf19960bcc32e8d5f0b6e1e443c7878d1cd640443768783029a3bcc078858503e23abc7288d7101de387c0198ec31d6a043c049817508fe121c0b58fed1d620e049ea8f5d10f900461818eb300ca3aec00d8eb701da03ac7558e6b00223ad404681cf1d7a0bcc32e85b6920f14cc75c490585b209aa2c2cd71282a3a42008c01100363adc07685851d5500460758e6b01d235c4032801b1d6e12c406987910f1a3fdc49680b1120a3bcc00881750f42394421d85311fd90c0e75d890706063ad44898dc7125b03b449649139d76241c1818eb51226) (ReplayFast.packedGroup 6 0xf437040619b8e115c75c8e051d65012e25984b11d7a21d475d403d8dda3a32008c01108d1006e243876e802300446fa81851d71004611f8d7108ba041c0ba823f1ae2003c79485a51c4221ac0b7935f0a4d002604382bf0c6a0b0475e809105fe3f6a001c00f028900060008dc701da3aac0748d7100123aec0308e6b03ce006c75b84b101a60044395872d2022369c753800320de01cc74880311209000e00180011b8e03a46b880ed1d56006c75b80091d7612c40308e6b03ce00443968da71d4e091c05f80c102ea0a1c19f809b057d00460008dc7002203b475580e900123aec0308e6b03ce006c75b85e70006034c05f8b33042e0fb40ba8eaf06f60a1a000c0091d760184735801b1d6e179c25880d3010e012c26f878f0f1a1e4c376872d1666024c000803d006602c47488d7105263aac18b80968097006c75b84871d62012c00d8eb7018611fc24191331d6901860048ebb0006030c05f80c1104a03dc6e38eab00c237d4041871f00f20b0416380811d4e39440f68247057e040c88c407981061bbc05f80c1018620946e380f11ae200cc025801b1d6e034c03c87d3012a3ac475a847f2265020e0308df5017e030406188251b8e03c46b890111d8601fe0c38eb880c3002475d81c51ca207b40018061047a02fc06080c3104a371c04380f11ae200cc07b8eab00363adc0048ebb0962366c6ec86e105e20bcc17686ed1d5e3af475383a1057e18d416087d31d69018605f80c1018620946e3808701e235c401980f71d56006c75b80091d7612c47488d9b1bb20b4437082f305da1bb475e8ea70fa611aa025c57500363adc0048ebb0506012c73580f100c2371c0048ebb00fe02d404180ef1d66073c75a407f80363adc0048ebb096201846e3804b1cd603c46b880f71d56027400185bf0a62042c70f8db31d5e0bc403f409d923a1eda025c01b1d6e002475d84b10006034c05f85e703ce0274757804b1c3e042c2df87670e5e085c0bf8eb8821700242898eba81e7121c9808e8c813b002475d801b1d6e01846e3809d16660fb475580f3123635c204ec0091d76079c00d8eb70bce021c25880d30e4e1cbc3d987950b82137c35e84831d7a3ad431a8db701061e0c037c0651d65018600d8eb700123aec258800301a602fc07480ed01d635c47558e6b00be179c008804b1d5e0fb41788b330e4e053430188a8809704440f38db306f614c40b585bf02ea1d9c39782168023006c75b80091d7603ac73585e701d2034c70f87a10e6a1cac808804c8013004475880030012067c735810b00363adc069804b01e603a47558dc7090e3a3437886f50e5a1e547788ebd0c9a3abc1f682190bd23ae2025c04b1ca2004475880030012067c735810b00363adc0698d7105a61f4401c900f0dbe1b940388dc721de1cb407682171d5617841f6825f1d5e15d46d981ad020a387a025c0111d62000c004819f1cd6042c341867f0d0a006c75b80d30182332c0258d7105a6017c3e8900f2022371c07681130136027475583a7222e3a9c75a84ad1cf5012e0088eb1000600240cf8e6b02161a0c33f801b1d6e034c05f8ccb01e603a47558dc7007e121c74680810de21bcc37a872d0eaa1e547788ebd0c9a3abc1f682f104320854192817509b607540308f2280233ae403780111ae203a46e380030012067c735810b00363adc7f4872f0f2a09ac025840108063acc75a84831b6909ae00d8eb700de067c73580030012042c7f487290dda17a40088d7101d2371c0798eab01a616ec049853f0906100c75a410b83ca078c7578db31c3d012e0748dc7000619fc3428ccb007a00ec7488df50216012a037c19f1cd6002400186830cfe02fc665817502fe075470f4011833e39ac00d8eb700de0b4c1358e1f03c6004475c46318a6e1ce21d1c7171ca109ae00180091b663abc0cf826b1cd50b4e0cf800900061a0c33f80bf199605d40ea87a0833f002400186830cfe02fc66580f11ae2067c1698eb1018603044168eab017e20946e380f11ae2006c75b83a309063ad420187e30a7f000c06082c105a20b1c7488ea7047a016441e82be87473b0c37086ed006618c2169c0c3018202fc4128dc701e235c400d8eb7201e02fc0788d710012000c341867f1996067e0ba81d51e5904561698eb88103000c341867f0d0a030466582c1058e0202004c01b1d6e14c40048eb1033e0e8c6b893f90dbe1b943bb870d0e5a368475985471d72387c08a8bc91d5e39443a981ef1bea14fc2c2c1c51cd514fe2f490b08747067c0048eb100363adc06980e901e20e8c6e38e6b1d66151c75c8e1f0bd2161437884e38e5a1cd20cfc19f01e239ac1d18eb30a8e11a675c817f1c3d0e8e0048eb101d2371c01f801b1d6e121c2988da10ef21bb4329419f8a620024758801b1d6e35c41d1819f1d650e8e2a38f2c8013006c75b8009060712bc2278eb281030e9c75340118bd20044026d0751ae1002675c8009000602046b8804d03123cb40c38e6b06f639946fa4081800619fc342808108a2154a040c0030cfe1a141bd81110a8e0204997404d801214c4001801b1d6e35c40268e6b0606387c1bd85471d6645143968fe903c239441d187e08607013473581151ec61b9483a4115809a39ac29880031b562f241af8e951ca101362988003018602fc06088251b8e3b0c36f870d009a)) (q (ReplayFast.packedGroup 6 0x41c0c68e65223605143518337073a150444540b3800a3aec0778eb9016614c429b8eb3099e4d42059c0ef02223acc08581e9016504460028ebb03f6034c7588eb70012000422884cf1ae2038406882eb202602ca085ceb91d6e00247b381050dbe042c7508d708217001475d80ef03f6000408940ef800a3aec0088e6b01de01240888e1e820b1ddc386843b002a0552077cd711d6e39ac0028ebb01a63ac407980ef1b8d03ce072800900663b0c37086e50dda1cb40498edf17d211fc18440ef9ae203b675c8eb7039239440f090e0800b3ae475b8011000a387c0248d7101de03b473540ef8002001470f818d07b103b60f390e0800b3adc75c800903e214d40768d7101de1c3407981551cd600140ad40ed9d7214d40a38eb70bc616a40698eb100121144759854f01da26040cc8e6a81df002407740f380121c3476e80b281df038485940d39d723adc008810b1d76034c73580ef1c3e01246d78d7081df039425885e301de394408289dc81df07240798dc681a702cc0858ebb1d723adc0698e1f0a6a002476e80ef1ec63acc086c6e527f2115c6b840d380220124069410b8002042c73581fb021a044e0cc822a821b042c7358eb701a7034c6b8410b882a3ae475b80110bd2043470f80491ae211847b485470aea20c40854049820e01240c78002821b04346b88111810a078c75c8eb7002200240078f2902123fa445e8e50821b3adc75c85e901ca00249fc84e30dc903be74b8da081db03942f387dd0e4e1cd2069c009039a403c6e340c9801245143188f631cd62f24059c1c51ca1004675c80111d6e145406980ed1d6220340778eb308c203a406480b31b8d03a629b80e9031e387a077c00908ae35c49fc86e90f2a03bc3fe810b9e3e3ad2059c0ed101a3ac40698eb900223adc28a800901663acc22b8d7127f21b943a2856f01df17a42f18e6b1d76133c7ac40b381da3ac475c80111d6e14540048da101661df2076c0d31d72004475b85150012109c292842308ba113c6b88eb301da371c0e68e6b1bba17a4074898081db002476186e50dd21cb43ca80ed0a6614dc75d8e1f223639ac2f48be91b6a394424188df1d6903b60048ec30dca1d1436f870d00fa15bc75a85e90bc639ac75d911b11be025c70f40d39d72004475b85150012332c29885011caa03b47598ddd028204cc710845d084635c48a28f630e8a15bc2f485e31cd63aec0e681fb038a371c728807d17923ad470f80d30b2e1a1a064cda1007e121c06440ed889e3882074c5330a6e3aec5f88e1e81a711f450f80cd116e361c2a740b38e8a07342b785e91cd5004609d845900223ad4069880d0165034e75883f70a2a0024298908d03a6371c01f848508361db43ba87770dd2220c7618eb3017f11546b840b3801217544bf8eba802300442608459101a11f40168021106d02760e68dc6812f2f24728407f8a6e01f61fc8ec2802304ec0088e6b084e332c75887e5101a1404086842d02de387c01e8eb908fe145401c8d770dbe1b843868731083600543ec85350baa3aea008ce552236387c0048eb91176381c0e28ebb1ca214d45e4800f0e1e24ac7e683b5035500260088e6b00fe35c475c81871bea071404b8eab002239ac03f8d711e5a07dc0048eb7017e13a4000809d10563a9c17685f91d76178475c81871bea446c2988e6500fa371c06a805f02ea332c72888c90b863ad420780b2813b002475b80111cd602fc2fc8ebb09d6178404b8eab00fe35c47968eb9030e37d488d85311cca01f46e380d500be3abc9af90f505e2027205fc00102ea0044735807f1ae20f647964097802239ac03f8d711e5a07dc0048eb70002025c27584e9106620a40048eb7002239ac2fc8ebb0bc201fc6b88f2d1d72061c6fa911b0a62399403e8dc701aa017c757935f21ea36dc04ec115066a155472885c31d69025e0088e6b00fe35c4796817523d501fe004845f1d6d01f60088e6b039a37d40048eb71d72061c01ec45f1ae1002600480111cd607346fa807f0012004473581cd1bea00f470f817b1d7100f600480111cd607346fa81c71ca2040c044803d1d663ae403e85310103019422e829b1d623a441fa80430a3636843bc87311f5e1b2c20f824f025501f675c800902ea00447358d7303ee071c72881d1039a00f47598ccb02e201f4999845d05423ac47558239063e0c646e186d51d7617ec721406183a21aec2508afe807b115c00480111cd601fc0e68df48013002401e8eb11e5a11746b84009801205d40088e6b03ee3fb488d8001216900260088e6b03ee00f475881750102361c6fa80091d72061c48a40099b8e004473581f702ea02046c38df500760184025853101b63acc032800919c23ad2004c0111cd607dc0ba8d871bea00ec6f88e5102d603fc015801d0052025c75781eb0f9e3a9c180883b0011025e0678828812b0c1c2668eda810300f475880811bea117403fc07f1ae1020e6b880330a62100c2008eb519c23aca040c03d1d62015c1a18061002239ac0ba8ccb010200b420284071a4e21e4603408180ae0d0c35181f7005e162c182800f038a35a41248e9880c300f4758845d00c101e606d8d410125018601e8eb1001e371c06d80111cd605d46658d71054a00cca0680590dc21bb475c8f2d030e37d488d8e651ad21a8c29c85ca807b371c0308d710e0a) (q (ReplayFast.packedGroup 6 0x51c7558833060a0e7a0a3c0031bea040c0f0871f035a15d4000888102763af400480e3042e3ae42f085d91d62000c6fa8103098200240898ec50bca1c0c75d87770bae3da42988eb3097a37e209dc009060e0c4c75581111d5d04ae0018df503c21ccc75b80dd0d9e3ac42ec85750e2d044e0f080031bea040c70f81131ae2037472686cf0e3e3ac40d681158aea1762089c0031c3e37d4081800908b63ac476287030e1a4d0c026411181c64322086c0031bea040c25d80090a661ed42ba85d91d62042e45f92df1d8903ce2bb81ac81db002410281fb1c3e1cd473540e9a7f2421c3fe40bf811a12b42408f50810707dc75c80031bea0024112816d01fe3b14384810c809b11547594005807235da001ceb9000600146e380ed0012013475880831d6e073473581c91ca207842f080e5042e1cac80893f91ae21cbc3ca8ff70e4e180c07980bf1d66368429880e8817f02fc2aa84df09023ad2079c009009a3ac40418eb7000a371c0e68e6b039239440f080030bc2039410b872b20224fe46b887291f9a15d440693090092387a05fc4b3095a3af405f8eb481db00240268eb101063adc0028dc7039a39ac0e48e5103c2000c2f080e5042e1cac80893f91ae21cbc3ca872708fe180c5e084df09663af405fc49d0c6a3abc7768ea68107013475880051b8e073473581c91ca2078400185e10012117c6b8803901ba40ca026c0051b8e073473581c91ca20784001804d089a020c057c45b1ae1020e2f0800901ba085c395872d2022020c8378e90810740a424d8ccb26da0b6416f8eab1d4e1da46d3404d800a371c0e68e6b039239440f080030bc2002475b80e5042e1cac808804d1d6e020c75984af000a371c0e68e6b039239440f080030bc2002407282170e561e8c75c8603015e387c024818f040a145410585310add020e48a80051b8e07340768e6a80fb11fc24b871309bd001600185e1000a3ac405f8d7100fa39ac0418eb7004f03540048ec301e61b9475d872d004d020e0418e5100fa39ac05f8d7100063ae406a85e10012000476186e10dca1bb439682171082079475d8eaf098a222440e80d39d4e39b4755408380fa023c00185a1247501f605f8d71006600147588057000600240e2821f1ca2034c70f8e65223614c4464807d1d6e020c077847f09063ad48fd81671c9501f606a805f0bc200242fc85d91d763ad403e85c31d660bac261882281a700240f480d30bf23aec75c8edd0e1e3f3498485750aee176475a40d39ae2035402f80871d6e042c18180d2821735c400486df1d85034e0f480090e1a43bc3c1873703560bac1e5835f07320f7c75740bf800a14ea057c1e30e6a14dc0828726807b116c758401188b63ada002c00501b6035401e8eb6800b3ae420a80030b42332c0028e1f002202bc6b88049031e37045e3842d0a4d02be728803f0006178400480ef201e2114761847f1d6e3ad437284c10e5a2fa473585f91cca446c35193d51192025e2aa854c8023001470f8107082a000c2f080090002332c0fe81c51cd6004475983f5012e121c2428eb71d6a22040578d711b5e3b0c75d86df0dca17d42c387770e5a070c10b82bb0c5a02dc94088b30a62373a057c049031e37047f64097807e0024077876f1ae214540244011838a39ac0028e1f007e000c2f080091996004423f80930de21cb410b81e703ca3aec7578547099e201c6d9838125e100460e28e6b007e000c2f080090022024c37586f10ed61cb410b80b703ce3aec88b94391d69004624384851d6e025c75a4005807e000c2f08009000a14dc29a8eb31d7600440e28e6b0e6a1ca4376809308fe121488b8eb480233944001803f0bc2002400880930dd61bc4877872d03561cd47358225013b003c8dd4011807e00242438eb708aa17e46b88e6b0fc60eec8e74005800600fc00480110efa1bc40028e8d01263acc75b847f090a3ad42aa8575012e39440f48296812f445c0e28ebb1cd636bc05f4011800617840048f630e5a2f2439a85851ca100161fa803f0bc2002445388bf0876220c75b8ebb016e12f475a85f91d7a39ac2dd82c11b3a23d475540038012004400180051d620274069847f0926371c01f80ef1ae211540248eb91d66387c29b809701261bbc3758fe30fba2f2475d91af1ca1025e001800901a611fc04e84931b8e0014758803f01de35c422a8eb31d7200440248e1f0a6e02bc06b8df91cd61df40e28f63012d03be76180d52001034e001809d0982000427940c9954210f204eceb9002202740248d71000a3ac475a83f7000600242298eb3096a03246e38ec3090a01f436f85310a661dac75d8467098a08148ce40c99d6a000c2298eb3096a00147588001002202740248d710072017c04681cd039239ac72880dd1aee36bc0f086df1d761e0c262820501670bac068409d9d6a000c70f845308be3ae47598d710a6e00147588039001221146e381cd039239ac72882131aed001622c800380223adc75c80d31d62015c05985e91cd60014083818d0005001670f8eb71d72034c75880051d6614dc22e80c91ae1012e26980d0800b3adc0698eb101663ae42f48e6b0096001475d84cf022214c49a8404b801212cc25784ad09ae012c75e8eb31d6a3aac2288d7111ee0272059c0051d76034c7588eb70022332c077810b1c3e0c0c059410b80ae) (ReplayFast.packedGroup 6 0x40c004810b0a75006e0108ebb001a394401d8dc71d72118c000801b1d6e130424984531d66454c08640218076371c01080a5000637d475c803b1b8e008424b8eb10a364e9c01e894e8043132c0018df5001a3944081803b1b8e3ae40048001012a3ac402880a7275600846b88ec50d9e11f438180ab0aea35ea028c0031bea02547588043099600347288103011200ec6e3800900020b040598021008e014423e8d711d2215d402f87171cd60de417582b11d4e08c4154874720221b349fc83f5106a3ada059c0951d6200f40018df5001a3944081803b1b8e3ae40048ec50e06034c73581d10165034e0018df51d720034728810300123b1438381e10e023adc0698205022502ce32285830996394400180011996075c721837903f617ec1588ea71dda3abc410863b1e1a0a745de811907c10256265800d0076371c00180011996055436b849503ae390c0fd85fb0bb900f6006803b1b8e3ae40018df5000202cc01e851b012902ce006803b1b8e000c6fa80010086025675884971f161b5a01ec0031bea003472881030012461c01e4059907a0eba01ec03d0aea0e640018df5001a394408181b0807b0e64265800d1ca200ec6e38eb9000637d40048001226e3ac4021851b00b239ac01e837880b3040c8c386f6807b000c6fa8eb90076371c26591371d62146c021938f07320034728810300120bac15d8ea7024e1c0c80c8095055608b411882c123be3a42006c03d1d6e3ae401d8dc7001a3aec2658587226e3ac40018df50a36010c02c8e1f038e39ac2f48176812b0bac1cc82bb055a3a9a02cc00d1d7608042c384cb0076371c0018001021e35540e3805901524e1419f8d4b2011016601d8dc7001a3aec0e38e6b0b0e355408784cb226e3ac4100800101a200f475b8eb9008e016423f8499012a0aec35288211e1902560018df50a36010c1f9840908363acc037c7710f2236d202cc03b1b8e011c75c803d1d6e003475d81c71cd617a42c38d55021e132c89b8eb1000637d428d820100124eac50f911707e63acc40987110a6206ba006c03d1d6e00ec6e38eb908c6000c6fa80090bc6006c0e38e6b03ce035c07282170e561c9c3978fe30f461e544698e1f03fa043c0068eb1092e1fec04a84c900de016204ac00101f60342006c0e50bc600240f382170e5e1e5439587a30e0e1c9c23180031bea000439087fb0016003402c80b30161006e6b880e1003500f604a85891996000401d8dc7007a06e40008881012a332c000803b1b8e00f475d84931d72118c0e391211cd6079c06b80fb1ae2037400d40fb85d6011c9d5802f05820ac41168f071d4e0aa499f813a81af17940018df500120fcc20184091d623acc28d85330e21025666580010076371c01e8ebb0926130475c80031bea002489b855508fa071c7588eb307e63d3c735403d8926161c10088df0056008430981c3014e19146e885f5204500ee001808f007639ac04a8ebb007a394437c91ae807b00ec73580951d76000c6fa80151d72040c0f08113040a034c3838721007a3ac439485d91f9a3a2a069c72b028d00ee75c80031bea002406b8d7101aa3b0c01d8e510d9e034c00a81151d6100ee06b8d7100123ae407d8eb31d861b943a286e10e621b7c3bb846300763aec0018df50b0e00542ec8e071d6214c428d83f51bf247042b8841f097a22ba07dc46301ae00ec75d8d71081205ba06bc45f00290256231803b1d72002406b81e70bca005410b845b0e563ac47fb88bf009900ee6b880d500373ae475a80031bea35c401a805f0012006c75b85e3096201cc6a286df0dca1ddc3a2805900763ac428d88bf0ade3acc2988f1e80b31ecc3bb84b10bc63ad400484c9099a3acc75e85331ede188c325806b0ae6193c35485bd07fa3bcc3d4403b9d72006c75b85e31ae212c400480031bea00d403986e90f2a137c23f91330aea35c475c8eb7000637d4004803500e61b7c3d987770bc612c46a2844f1d6614cc03584410b7e16f41ff81f30d2d009e0018df503ee07f41d18e6a80373ae40018df51ae200d400480730dbe1ddc22c8eb1117e20d200ac0271d5605ec6b8801b002a016400487e305820b1c07d402782f605fc1608d710036005402c80031bea04940818e510202387c00580ff1d6e036c01d8009000203bc761847f0906404475a840310ce237c11d8ebb1d4e12c40138e6b012a39a475e8eaf03e6022a00ac08f00023a4400a82c107620b447558301065d00560ad80031bea04940818e510202387c00a801b1d6e036c01d80910dde3fdc22880851d663fb4298806a82b7056c0bfcd7100121f8a0adc15b1ae2000c6fa81250202387c0818e5103fa005475b80db0076023c0048001076220cc03986df0dc21ddc3768edf1d6a13242658eb31d76241c0354125800637d401d800902f635c40928ec282f7117400d4125824a1f8a00dceb71d6200240018df51d723a34377870701b6146c7628015003505be0018df50076002476180ef08fe155446f857501a639420b3c4af090e01e20adcd711d2200249948eaa82ab000c42f805306cd009e2f3802681a7000c6fa81030dbe1b8487786ed035a00040f681eb1d763abc265861f1052034a092c6e11f5e0ef4092412b80063a246fa403d800637d408180091d7204ac762803d1ae1051e00088810982000c6fa871f0dee))))) (q (q (q (ReplayFast.packedGroup 6 0x71c72881031d6e02340408eb88003009c6b88531001639ac0088eb31d7214cc75d8001003a1954112800b1cd600440fb80512736371c75b805300423ac2000c531004e3acc75c85331d76011c0058e6b002207dc0068001226a396c026859b0b21013675c85331d7614c42ea4001801639ac00881f7000214c40138eb31d7214cc75d8047045635c40018df5006a003475a83fb00ca0234004815d009a01446e381c71ca2040c9cd8eb708c2038420280730b3200ba028c00b1cd600440fb8050809b3acc75c85331d7614c40058e6b002207dc0268dc700a34e6c00a404d801639ac7598eb90a663aec298800d038e07442c885d4808f002c735801103ee000c66582250b4217e42fd817102da0054230842d0056371c29488d7094210ba013c531001639ac00881f71d66000c665819302e205b42168f8f005635cc6108eb90a663aec2fd83cd004e00540308dc6804f3ae4008800b1cd607dc0b680ff001a3ad475983fb00ca02340018df500123ac40218ec50a361c24606897b12521b44748824f121900467598e1f1c6a00440068eb51d66220c0068eb507f612d46b687788043003475a800927f21b7c009c76b1b45004670f800d1d6a3acc0088eb1090a371c0018df50202003475a84b5001639ac00481c71ca23ae40f485371d8a041438140119c3e004475b8eb30026371c057800d1d6a002403f8eb88027387c0088eb708fe003475a8eb3096a002c73580031bea002466581c71ca207a40098eab08b635c401a80df1d7214dc03981050dbd004e029908b0bfa4bac22d81a2802311fc0018df50202003475a8eb307f601940058e6b011a002400084830902371c75886d7038e39440f4801101ce3aac16b82db1d723a9c74885371ece08c4773401183d2000c6fa81011d66002c735800d1d6a00443878fe31f9a22740d682eb0aee3aec0fd882509a63af417982f91d560b5c753401183d2000c6fa8eb3001238d49c6400b8016004c75b85e701ca003475a84b7000637d40088eb100860fdc24084df0f221dc43cc8eb880230084759801300163adc2f381e7000637d42288eb9002235c2010c01300163adc0f3800d1d6a00241fd8eb90a6601ac3be872d1fd1004e75c800d1d6a02340098eb1001612dc0f3802100a235c40018df50a360fdc004845504a63aca010c00b008e00846b884550099008602382eb00160084013804d920e3aca013c0031bea00042618eb911a6387c068800d1d6a07f44768026808f02b40238d71000637d40098eb10086002c00480730dca1d1475c85e51d39011e0068eb500263ac41fb800b000637d400484551d663d3c75c40219ec61b9409540139d72002c0f380031bea17940578011806a06ca005c00d1d6a002c25a84ad1d663adc008844d1d61004675d800d1d6a002c25c8ebd1d72000c6fa80111ae200d46bb86e50e5a1b8439880b70956000428d83f70836119438b8e51040204ec0684011801a3ad400584b51d6612b4045400b80223af40108eaf03ca3ae475d800d1d6a02340018df50002002c6b8803501ba35dc00986e10dca0bc46db86ed0e5a3aac463809501da08046e385e91ca20b5c75b86cf20523ac2005c0211d5e01bc00580ab05e2011a005ceb9001a3ad40018df500160194759804d1d6e1144758851b0902020a026c065009902ae0108eaf03ca003475a808d0f061c9c0048111008d02560f280031bea002400a841702220b046ce8eaa8027017c009401180423abc17f81e51d72003475a808d000637d40088d7100be00d406e80139f3e35da008c0131d62008475782ff1d7211447598065002207940068eb5011a00247e0401380423abc17f81e51d72003475a808d000637d428d80511ae2004c00580651d66020c240808b88aa3ada041c00d1d6a0fdc0018df50086002420d87730e12049a009c00d1d6a023475c80211d5e079417f80511ae2004c037c0e3008f0a847554013801a3ad404681e505fe01446b883f7000637d428d804300123fe482b8d650e0e1dc47fe8727083611fc2428dc7008e4eac16081111d8a3aac0098fd104e23a9a028c05f01ba3e7c00240219d723aec104800d1d6a000c0008207004213144158ea700a23ac41fb806f1ae2069c02f80dd000a1b7c808876b10423af404591e903c2078c2ba8e511c3e35540878d4b1d9101f60818e5080df117c0104051804202bc06e80031bea00d475d820700020084262882b1d4e3ae46bb86e10dda01446e380911cda0ec414a8eaa80a31b847d786df2032000c6fa8035040e0004262882b1d4e00248148821119a0b0475e82eb04e20aac0098ff280433ae475d800d1d6a000c6fa800900023adc00a80e50bd2371c4108ebd004235c401a80e91aee351475886df0dd2197402990190f2a3aac03e80a71fa204f41608ea71d2208c413840219d723adc0728ebb001a3ad40018df500423acc22e8eb1090201bc240898e804300044108ebd040e003475a84cf01a20c14755865d0b2a008201ec7f917fa1d3201dc3b3239d006e5ff85d4801b006c01e800d00431144758400d807a1024264800d1ca2008475d81ed000637d4081803b1b8e3ae400484150a363b1495887030e161c3487787a511a606b470f857508fa124c75b85e30e0215bc73585310b72020c5ea403d80423aec75c8eb30036000c6fa800d1ca2) (ReplayFast.packedGroup 6 0x59e0b7816d004201f40b38a131472274c2b28419078e3e643ff8a2325aa27920b7c16d00fa04549898e21082a44244de416d80fa05b408a8e21082a44244fc416d804201f40b7800313de003c53683b502d905ee007924482df008420c91090bd62e3a010c02300fa05bc5b28b5b13da04545aa85651f1a00840bbcb13076a003c53540218c8a23bc5ac85af00421a0c986416f804601f40b78115262626c20b7c16f004601f40bb817b02e30ecc1dc817082f7008c0bb817b15f20f1c8b485af175223bc1d98b2682f7008c2b28f8d0fda1fac3fa87ab1e761ef40bd8afd10de21c40bf8afb0b5e457c82c8a9512021b0c911865703d6214a0bfc8ef07662b520bdc5651f1a1fac79d8023078e3e1c1dc83b302f623bc595921f165905ee54183f1165105de50589c914020f1c2b287ff0b5216bc50185091c5e276a0b8ca8d07e22cc20b7c02300fa28145dd926307720ecc126808104c601ba0b6d2cb16e22c545b784dd24c608a442b4167804601f45028a2d2212105420c8e21000501f603e82c1001e270a02cc2e104e606fc1e4805880fb0eec03e83b7077a05760078a5480fb05740b3816d005a01f20b6c16702ba05b40a08133107a0f243528597116e34bc0678b8906263bba0b6c15d10be059e007815d0582059c2d283bd155245a41df816d02de0eac342833f0b9e008c5e780e882df0b040ae83bd0102059c0d492bd1b2626da0b6c2c102ba0ef4040930b1c12059e2818273037e086c2e7883c82bb057400783bb077a02041608a7d14da40e40ad89ad012e0cfc130415d8582008c1de800f02b726e493d85eb24d50556935879f24f5051e2d38643222212a4050856a827b31bc634865d18e5046682e82e8822b003c710842b0846105472a81150a02239c099802f027a0ee41d98147023223ea0a3c147023218da0a3d109025623bc531413d801e388420a81470c6e23ec09e910914ed051e08a8e210856108c72a8861023320f45c48118827b18dc47d910911e104ee0079236825700b408cc6450c2a0ad408c4129805e20f41594125a486020208ac115068201f208cc63b1c0218fa08ac85f220618543098902822731ac35d404b83f6012a088c69b0be2300a087c3e50cd61482086c06322dd042e1de8a0e8213003c04a4105801e03ee1dc808081eb003c54b40ef837617bc2cb864310ee07fc31d40ed869e004a074c00f072d03963e584190cca266a070c00f221d035e22187ec81a71a5496740b7806603ba059c1e5022102be06d8ede815b1a4c3e440ab8c8a196a051c5a506b5019e2d28066812f070437d409580222b32045c64506d9020e01f816680db00dc036889881032adc5398abd15762b2c3f58f3b0106292491591e30c9216a404089b90c8a0adc9dd8dd1156a033c34080231c5e0a72041cab915762b2c3f58f3b157a3f144dc83bf277a2f0a040c3b300dd01fe35383e080fb14042ef40739a962672037c00f14be0ee458d40618c963c3a029c91f1382048c50b4051801e2ac2027d31918390056007834d0027004c49b8935124e005481c87eb1e7624c47e28932809b1aec33c83a8808f0abc425401d8ba21f0a008c04d1572011c53c8ac100222a8c00e8a990ab645cc3f6879724b62a240e08a65159e0f0c094404d808e2b040088aa3003a2a642ad91730fda1e5c92d8a890bc21bec497404794f22b040088aa3003a2a642ad91730fda1e5c92d8a89155e0eec3fb89be80232b1c9308ac100222ae4563860d0d22007454c87ed0fe61fac3e587bb07ca2a240118acf009a15a449988f914f22abc27c867107760cc44df80a3008e10c4223862b0c4e09b432491891e0e0efc01791690a1a1f02026cac100222ae400e8a99158e18343f687cb07ca2a242cf84eb0f561e5c3f5869110722abc1c784f9082a19c419886430946118c6bf81a914f20ecc1dd8a651c3626fa023c01d153248849e785a90d0a2b3c81c9169261a0f0c532401195822b1c93087ed0f561e5c00e8a990bd62a242b285e114f21b141dd89bf002210541c78509057219d42be4011803a2a642b28011014a43ec557402189f2104200ecac1003a2a8c710841522122b1a00eca79003a2ae42af91730fea1ef401089330422199c2f68aaf0b52140c717892e8043008412292b6803b2b1c023859d1582442420a801c808f2b045678047155e140c026860d158d01361ab8c10808f00842ba8acf15823e34023892f0fda1f2c19f81cb058a2a8a023cacf149e29e495b892f1612191415b8649053a033c9dd402782123b92010cacf0efe2b0401180211b821094133402180422abc81c87eb1e7629e455189d70b7213ac5329169077e013a010c5030a221a849288596803b4a5c6e08e22802b0efc1e383c312464ef44924013921e249a008c4f91da900363488adb0c51002e9ea80968013027c172400396d6003c7434001800203d40018df5002235c401a80090d1a000c6fa8eb90a3600240088d71001a3ad41fb8035001639ac3988faf083612146e381c700fa3b12008c00108a23ae40088eb7001a3ad40018df51d62010c1fb84810a36106c009876c80231154000c01108be35c40018df5006a00040068eb51d6600242ab401180023acc0068eb5000637d40048eb711061e0437480111d4a35c2008c00d1d6a0004759800b1cd6000c6fa80151b8e)) (q (ReplayFast.packedGroup 6 0x30ec3128c4484630ac49cb90f6845b166c32380a508de1084253409b8136027c9de833f1a96386c60081bb0b2d08a606c82d10641086e1468d0684330d147d14217801e23ea10ac7ab0af613e493d4213801e07460e883b91d7d084600789b684174af41de930e83d3168472141e7877202520f0c625000107560ec910d03b9062e5b78b710316192c5ba418b96e62dd40d0835f16e2225c0e783e30fe60efc36c817b07320cfc0c58dcb13dd062e91181f300c24a7c178831d0962062c1ea41d38c9618341af81cf001a488c030926307c61fcc44c87bb0db240548bc929f095e039c0d341a196da2dcc5ba8b6f16e22b9c34a86a90fd63cec3f986d9112e4a7c90b8fc500c212c407381f307a2003c0b6926514d902ce0f282f101661cb40d041d18826295a0e7c6a90d2240e45d083b9039d01ee2d0807b086e11120e7c00f1595062e3b2818a83472cf42b480e0821b068c8cf4087810e043201ec0870079072e0438f7a8163021c05841c3810e397a0a6c0870299070604390248373021c2db41b3810e3f0a0d8c087210106be04388c2835b021c81341a7810e3faa0d1c0870d95068604386fc833f021c82b418f810e1e0a0c6c0871ff1062e0439034830b021c3664177810e324a0b6c0871f4102f605e8d0682cf23042be415d8a1211242e8854c829700cc5f64105a47a2aba074cb8b001e2aca069c0d305960b4466e40d399620b1c65940bd823a31aa046c35f01d1022638a8355225d021e05e80870fda1aa4348848a810f003c0b38087011a04141dc81770f560222046c1850209021e0bb808d11de052c3c4815d010e034a0a5c16d02ed02363d5851502950226044808d022a23bc428934110a905fe321846d107e18e20b6c58102d905de082817f001e05da0c2c3b9109905fe1dd810482ef0ee4417414b820a0ee40a54087811a021c720414b811202344268d7f10a9041608291d102ee22c40bf87eb1e7622e40a593bd077e3f14245417f82fe02f20bbc10523a20d2c05e886d0d2a022404686a90fda1eac0bb88ef114635fc2bf889b09fe045444f417fa07222e205ec0bd077222d20bbc885076a211a0b7c1bd0b2e00b423d416d801e059e8e988470766210a0aec88d076a216a0adc33f1c35052e44283b5020b003c42340f5813e029447781bb056e46a409585970be5034e42483b5110d02f6007886480df0adc322871d0b9207fc31e40678d02141c2818505025615740d0802e80830084020806f0616019c011807d25521fb405e80d313da01744f740d38f56008c069817711de03d45ac40d38f5601740698b1511de03d45b440d3876a003c53640bd80de019c020802316b60174001406f80ce0104011807d00de157c2b189f5048a2572037c04100424aa43f5875d0fda1eac033802300fa04144fa8aed048a03a44ae8de50296020406983b5077e01bc38e80bd056e118c5c0816d09fe4a6a082c7eb0f3a1694033804100fa041402c815b138e27cc6c986671efe06a41048f851221056e02c87ed0f561fac03380410046091407a8aeb02b6256a07acd9301ea3cba0adc023048a03a46f280210b4a39d415b805907321e743ae806700824a9c03e816d02963dfc7128a710666034c1b483bf05ee0bd438e93bb0e920dcc32487631c6616c42d983d6820b019c0208023020a057420587eb1e7609140748de514822c4453441058b4a019c010804100460ed44ec810515a5019e010804100fa27c40338b7711de03ee58b83b5018f003c5374067804201040118b570aea019c1858b6717b245c49544067804201045bc802315d201f44f8824501d225646f28f4b14de1fac1da8f3b162e148c5bf40418042008c03e804100ce031c4e6824501d2379452240c780ce008c020815b00b2031c12280e91bca03ec011824501d237940b383b9148d059e33383b90422004a063c5a500fa273c4e88d930cce06a410480c71355019e0b38067001e26e2033c16f02b606ec0b3804100ce03ea0b7c1670082056c0b7817f0b4a008c120927282ff0adc0b641678082056c02c80210046059c0bf8245056e03a40b68de503521d0c3f58f3b25220ee42e2417f82ce1d0c3f58f3b252201040ad805900fa05fc0d48d93145105fe0b682bd10f205be2d281410af210ac34292a1254905b61d7816d0d0a15e20b6c3af068a21e20b3c02100fa059c00789b482cf01040ad80210046091447780e91bca059c1dc92b482cf1a5435583b90fd62a7c9478aa682b70104010802300fa056c1d989df048a03a46f283b914b5056e1d98041004601f40ad89c5048a03a46f283b9147d056e03787430fd63cec0208021004601f494889eb0b4a041612280e901c239d446a40ad8766003c1dc8a568083008400783b30772008c040815b0082295c54088ef1506364c05680f58352118c2e4404187724afc35487eb1e7617ac5478a4325222a72010c02102da05bc020807d2212106407a8a1907662cf41f8931a81eb000c93087eb1e76008c03e83b9076603d44e58a4307e22b5a07ac3b9078e3e1c007927b152223bc922404182de05b40108167008210641dc80f4808301045f08c17161e3e64605800f11de29a2020c10500820ee40078a4c8083122c96083b901ea15940c58f8d16121fb43f587cb0f2e1d7428c851d008219bc27e84fb06ca3b5c8a0822f2079) (q (ReplayFast.packedGroup 6 0x35633a8673000a139435a87f10f9a124433b82b908fe026400c84530a9a03540b482690c760bac188816119ee33e408585aa82c319dc339854d0d1205846168cc11962312c1ba820f195d05860b9918102c21bbc7fb801a82e7308c8108c4e82d300647a387e919b633ec6628d1918be0bec0b040d5808a19d435a86490c763d1c06a814f05e6038a0a7cc39187630b49c98c2e81c7021c03a86df20221ddc00d80e31a56334425f81a681c7017c25e93e5031e07cc66c40d5803233bc6788cb327263322043c01901be0354628407f9a5a34ec69188bf1a79006e6868d0f1a2a22fc68b400581321164022845300fe00140b4808709d6037406f80750dbe1b84808876b0dda05cc06f847f098a460400d82f107d2328c6528c490926329c7148da5113a14c42ba85668037131435b86771a1a343c62a84931a2238a4298801a81bb11fc2298099187230ac61b8c3b185a038c17881e502c201941fa8c23092630f425a8d6d033d021e04c804508a600140b4801901ba021c0a78c39185630dc61d8c2d23ee01941fa8c35051a30bc11781890ea240540c291b728a603fc1af8c2703223b220c4c2f121b608a416093c91845053e0a78173996e0fa464c414f81be01d436f8fcf029e328464f828d193601b4a29835f18ea0644780414f81be01d436f870d08a619e40c483e91a1a343c1fa8cfd051a333403693e505de06bc1af8d1901fe3c040c88c7f02ee053c5e484b5191e34442c382010c6a3dc20b4ccc1188234546948cab01be0bc40f2807503621b9c25e84b50eaa34ec69888010c6a339a06ec0dd188234548e28caa81bb0064022868902d2037461c8c2b0a3647dc0c541698d1232e465b8c990a360fb40c540dd81be047429881691946329429b83f5193e31d4146820501ba326a0b4c1870d1205cc28d816903160fb468741738b5a34320b4c11d0a6e037c298868907ea146c0c583ed18fe33f4102828d199a037603681af06be03fc0b94087808a31b46318c2507d231c2002c01908a602646778cf1186633dc64e8ced19660fd406e800503ca1b7c3bb8fcf19d60a34664822f236e514c89d808706be31ec21c8f01023a0644634407f88a6026422c804500321c6c2fc8bcb08fe01fc6778cf1186633dc0b48c69039a08fc6284169830e359a03fc45301321164022807f197607f465b407f81321164022807f01be01d437086ed0e3617e45e5847f08a646040b4819918b105a638d85f9179611fc04c8459008a01fc06f80750dc21bb48c0816880ff114c04c8459008a30dc0fe8c3a808b01fc61c8045185907f638d85f9179611fc22c809903fa30b465c8cc101be01d437086ed0e62263c63280930483073462541fd8e3617e45e5847f05d611640b0816982d206662fc81978f9a045a0b4c47f0132006434486b50d160ba462b8c2318b60fd406f80750dc21cc420e816926320d6418d816b84a229ea0b4c25300820e4c6294161a3021bcc3aa83eb0451045e33a86b50dba18e207ec61f0c7502ee1dc818a81330a6404c845919fd026661a8099050a0004229801919d6037c68593e51a01026600c828508a619cc33c8ceb186a000468080df00720bbc1fa86ff0dbe1b846838777117e3424326838519fa026431a8cdf223a46341b180ff18fa08140b5817302ea14c405e8e650b5a327a04ccd07186a00e400c8ceb01be1adc33b8d03096a38a40d8853103be14dc63e91bf1cb61644703407f807200dc65c4077979a02ea00cc261052a0a240b48085053e01dc03f801900fe1adc33b81a501fa08140fe820302c21634123809881fb1a2403f868b24060d7c64f8001186a32d468380dd0482032405a82fd1a16045c68283b90e75006635b86af0c0a00641e780fc832719cc33c90bf070901de0b4817500fe19cc33c8689053e02141448295186a000465a822f006e01dc36f8fcf032633f485d819718fa446c72d8d07017a0eac5e9855b15c5064e07b8675060a20a47de8c011c2d06060c98457033231f46808d070a6e02f20b4c16900fe0c5434482a1053e30d46838181047223fc00a8061103d060635b86af0d6a06040c38c7d2236044a0b4c29f05420a5461a8cb5006e30d464f807f0d6e1abc35a868b04e6044c135816918fa09c40094273993e01fc35b868b0236060c0eb80131fda31f4138c3b9239d09ae35b86890d163fb43a5426781621b7a131c6750d6a145a12cc6750ce619e433b84791ab5042e344868b02160322127c041137509268c78c6c813319e467e8d091ba60262123c5ab008219f20b4c24f18f902665718041161901fe33c829f05120a8412c8261048e01fc0b48f97186a00543eb8c9f0312341a03fc2610cf2092404c807f1b3e0f9a124c6730cee17fc70584490a99026612c829f01322b8c67e40998d6a19d431c829f0512098412386730cf219dc5c483ab1b96353c0dd81b71eaa0cbc2a8865101860264005424784c6092412342638d6e1abc9f993f484b30a541508289053e09849f8867904b23e5c12f8d0684b31a240208cb5000230d401b822f1a0e2e3499c807707720962130c6750d6a4e5a12fc68912ea0dfc4bc836103a60102129c68912ea01f448b424f986a05f464f4249865a0cac3b042478d6e1abc7aa80fc848308bc7099104847f03548008074847b012405e41698ce619e40b4423b985e) (ReplayFast.packedGroup 6 0x30ac13c8c430c9a30dc8fb81e516be2d745b18a6b24ca05b203bc22f00c61a24345834f14fe2a14009869f150e146c08f810d03662a341e9921e80d730b40028c3f002e30e461e84810d6a1adc251801b001a30bc00c868b039a0ba461182d113621362027c38d1e01007e00d8005187e19746228635186204b461682c3003200341528c2f0466133400b80e7003e31042308f1f0a6204743918c25033630ac24f91f6803f006c0028c3f0cba311431a8c31025a30b41618019001a0a946178f0106be04fa00bc12d000a006c0068c2f05de018c61f80e70d12113c6208c3b095e007c11d8017009e01dc298806b04720c6c99940779d0a30f462086890d1604744418c251fee301c0e481cd031a041c6a8406b80321adc35786890d6a14c429b853317ee1f7c6138c4301d607dc46382e2809f310400c800d185a30bc00d80050d6e19cc35786890d6a19dc1748c2305a2228470c87df11321824298835f1b22350a00bc00d0032113c00f823b185e30ec0028c3f095e31041528c2d00360bbc03180e70d6e1a2435a80171d0a18d4266840311a20ba46118c3111422264027874f0f1e067c190877b078a137c61b847f0626392c5e8404f9ffa0bd200bc393000a30fc2578c410036003461782ef00c6039c61e83fb009e04740358c251fee066c0c880170319013e62086b70d5e19dc29885370a66309c62181951cb6081426986090705007e006844f187630bc616822f0036055c775874118461e0403f401b800a006467a8c330ada006c372872d0d6e1abc35a868b009e007c6758077002a004c0498cf704be18240e682e9077239ca049c019053233aa03bc0190322066c67b8c7b1e2a327200fc005003233d4619800d199215b402780770032314400d86e10dda404435b868903b61f8c80780b7015e0b04677847f19e6100c00f873d208633e406984b1034e393c6764077803231a40028cf518660034664856d012601dc002801919ea30cc2b6804f0d5e032c3458cad003233ac01a801b0dc23ebc06c8c7b0202049c67b80dd8ab2047206cc019032a33dc2f48c9c80ef037400286af0d12032c02080d9023a14c403b40dd80320e4c6754093809e005400c8c69006a006c3708faf0dbe404402f809318f6040409380d501b3006467b40d58ab60472049c01918d2024c7f68531023a33da049c01919d631a48778c8b2786040c07581f71e1633b417d81eb029a3b640e08cf919ba231c67d404f80361b843768019009e31a40c38cf6809f05d400c86890d16492c0278c5100663a340498cef08fe392a027c1750d121a2c00c92ed039a041c64e817d18f5006e00c86890d161c1467791051b3601d48398cb318a200d40ba8c6919d6022492580a51c95005e61381e318550036002800d051a3412006c28d050a0064002801b0ada00341cd8ceb196a408466f400d84da006413f8ceb196a013c16791050dce1d5437086d30dbe1ddc00c8ceb0d16035401b801919d619d435a865d1a16005c3f4863509a2340c6808ff1001a22bc3088256809f32d488286e70eaa1b7c3b58777003233ac13f86b70cea1abc35a8f1b009e036432e8d0b0fd218d426884d304b2340c6808d091b46220c67f8531072a16aa06cc68b01ab025404cc3b90651013e34582c101320c6c02740998d1605ac5cc407f9d0a452461e4065998a32dc3268cc2809b00640698c5118960b0c62740058cea1ad4032804d000a026403f8cc108b2114c68f80d50436335a06ac037003233dc37f86df0eee34a41fa901101be017c339867705de01b49c981ad06be34ec07f864d1a72153425d943d031a37e40a88c82810f4084663407f88a6001404c80190cea1a2435a868b093e01fc043836b00ee032406a82a5072601041de835905d21f3431c40d5861e0a3406a81a501f207e406840d584060a2c1be80291b9e2362043c07f000a127c33986770a9a00148de86b70d5e045c0b387cd235e2b740ec407f800a127c33a86b509e201fc103882b0c7501fe27880050d6e19d435786b501fa1812026c04d0cea1ad4032c4c1098e18e2026c45308b20264002849f188a053c00dc28d18690016002804d0d5e19cc04c80190d6e19dc22983950a9a18140228065003601fc6618cf91a560bc404381df03de07ac40c8c85192e396c7f6827f0325021e00c8cf901be01d480881b1113a12f46998d3d0c6a4084674407f803207cc03f8cef1a36347c06f82f1097614cc0e1401b803233b400d80df0ebd01fe00c81f300fe33dc69480df05e212ec0d8407f83e6017c00c807f00ea1b7c3bb88bf19e232ec178810b200a34b469286352042338a03fc01901be021c67881cd0a6604746344065803230cc61c8c37188230ec62182f10a66019425d88bf03e604747fb818d184a03640e68c22809b19cc00286890cee01345e5827d08b2114c2a6807f187230dc6208c43188a01dc35e8985081901fe04c8459008a114c5e5827d022e1f3404380750dbe1ddc00d807f05fe038c085828d1a11013604c80190d6a01340cb82e8809b11fc35780050132006435b86790d6a139406a804d07561fa4276845908a601140b08c33118a03720b0c6770ce6153400c868902c233bc6788cf719f233ec25e853306ea34820b0c0df00ea1b7c37087770dda006c03f82f10216330c8c0819718b9042e0f984bf0361)))) (q (q (ReplayFast.packedGroup 6 0x1b8436980010726007c00d800d0d1600c401c8035193649b4019c2ef19320b04019826e806b1f5401a8039803219d435a868b008226ec47d82e3056214f201ac65d023600642b6817520e61b943a293c3238a00d46bc8ccd196e346417786351a2212b40bb8c7f1cb6345429885e90ae500d600c86b50d1600d2018c019002e00142b6801302ea41cc36f901900020e4c018801a806b0b8c936403387723f9a018ccbf1cce3394654811b278647146bc8d128027000400f8005002e006c006868b006600e414c8013195232fc0c180ec802700642b6803500ea1b9c3aa8013193600c464c40138cba060c00a81cf0fda1f2c00989a1238a0f8a009c689002a1a2c0098019077a436c1f1897d134a24843cf87af12dd00e600082990066000400f8019000a005c2b6801b001a1a243458039193601146578c6700ea1b7c37090ef0dda43b462692ed0392041c6448c79007606aa01cc2ef0072197400c86b70ce619e434486b50d1600c464c8cc518ca00fc7808cb7071a07941f681070e764bb40a28c0711ca21cc8fc803d16ba1b1c5b1403f9932017c35b86e30c9a31dc661826720ed00e601c8cd48067006c002800d006633540008017053200e60188cbe8067006c00f865d0002001400b800d053200fc0198cdb00623312019c0190ada01d437086ed0dbe43bc0198caf007243b40214039995e43b462680eb038e32240818087061a18d40258cd319b207b40794033803215b403a86df00be0bbc0198031189603ac7e781c7190e00e4658830d0c6a012c65e8cc303da401201cc08d0e7d00ce03a86e10dda00c40478091015e013431a8cbc806302340364001803e006400280170ada006c00686730cf21a2434582a500723414000865d05de342c01886df0dc21c34376803300aa34243268385009e3b440e687c718a60b04893404f8d6e1abc35a811300c6013c470405589620152031c0010ce619e463e8389020205e41668cfd03f240aa019c0310dce1d5436f8005001a006c00b801f00320a9401c8d050cba342c00082ef0ada017c33986790d121a2c0198c9f064202c41608d090f8e19347688cfd070a02a48c28c7c80630014006801b002e007c00c82a5007215b435b86af0d121ad43458d9b00ea41cc6298031006a044c0a281cd05a9015602f8ef3031e32340f881c518fa3fb4027c531017900e600c856d02ea41cc3738755049a00642b680390d1600041778321058200f41de8a7b24c629d201ec68b168500e636f8fcf203205d4126805f0d160c6c18c80331a0a000432e8d0b007a00e4471827702ae0ee434a82371e8a2afa01ed3d904423dd432688c719fa337c119873f07820a9a01cc65d06361a24345803924c6242c59a83b907d615947ce8ac480731a2c9368cad07721f8c26e8c53014a2a2a019c31906361b9c3aa86df1a0a327c32e80b121b6342c684864d19f9007e00c8005002e15b400d800d003e0a941268001007a1a2c04a83b90d1602543448054803f006c002800d002e007c019868b012a1a2401c8f0106be01b402780559746062c5cb8963039e048c06b404f8d16079a01ec2ef02ea41cc3738755007a0c8a01cc68b012a006400280170ada006c006801f00660bbc0ba907327ce1b9a019c0190ada335464d804f007200cc0228ccf189a05d4742907319ae334c37485e9095a3eea027c0750dce1ba43aa87950ff21fec6668cd9009e0e4c8918cdb05e612cc6af8e63041a06c2027c68b1e020dc463c817d13150116344868b006200d401c8033006e319c6678c4d195e05140e4808911e64392021cc4d039a319a00fc68b012a006400280170ada006c00f803d007e01d43738755013100fe01a8033006e0904632401f8532007a01ec68b2679007e00c8005002e15b400d800d054a0004177801f02ea0c9c839401f8d16025435b86af0d6a007c0898035077a2fb200fc6890d1601540a287c7039a0b040a58c52802f005c0218c25003e001461f86af0d12032c61a819b0726310461585e917de303c0108c18802f010c612801f002e30e400d800d185e0bbc0318005187e039c344868b249600fc621803d188a12cc022847f0902121c61e8c23143e237c97681cd0aea30a407f81071aa63b8a01ec005187e0034617806300360bbc00b8c39003e010c6128689007e310c61a86730cf200f462082390a8e1934027403d800a30fc0068c2f00c6006c17780171872007c0218c25007e310c61d84af010619346118c37039a00f46154045986a010c612801f0036003461782ef000a30fc07386890eae1384160879101124054616889906be3c0201fc4b1037230ac0e68c23090e00fc03c4043802e30e40028c410a36010c6208c3f0d12310c7ba85e30005010e00b80050cea1ad46208461023a14c478f8134803f005c61c801b001a30bc1778063000a30fc073865d188a007c61e84ad090201140ba8043185609e4621864d016630da021c017187201ac6128043008a001461f801f187a12041fb800d185e018c61a8299032a30b46208c27045e146c08081ca80d701140028017003e30f400d8c3f1872003461782ef00c6039c61a819b032231046158c270bd2078c05f4045800a30fc00b8c39003e30f424083f7095a1ad435b84a300361974622800d185e0bbc03180e700321a2c61a8299008a30b403b8c2500d6) (ReplayFast.packedGroup 6 0x1e5c3e583bd0772068401c810f235227b2003cf8300924b04003824d000622b408d800f0d521fb43f587591e7600849498aef012a292c562917714e900863e5800f088618846f6851e800f000c0248085034a058c0078055054a0c5497d8021000e4adc4e180611685008602480850006069402a82a5115a04dc70a8597006e003c01f802111f500fe7c1813702c6021400780030b42017c9cb881908c24d6c2178549007d017e1a982dd03a90156024839b1f064b0400188ad026e00dc04281a502c63854007859700aa00b414080c10622190449f8f0d018a100c00c86b10d7243fc23081a9179618142d4821524350156144800f085e00bc230827b103200ee0108052806f000c0248453010a06942a386030042150c2a584470892058c70a803700aa00ec0174055801e0a9444989ba806f150c01b40498006432a01cc8fb248a043c0e84003801e0894001800b8b4e1b14024400380060894010800b0d0600764dd88fb11de00c2005c003044a008410e801d137623ec47781f50062176c33f800a803b000c11280211376300447d40039f06088c8f0800300aa15949228f830316478401c833f039e0594351861d25ee057427a85a90032485498d400380be018c1128f83000647840408165003a006427c80650b524bda032c33f039e48545c94063844a478411180390249017e8f082250249015611191e1041245642d481650d464bdc51b80190b5e00e45344053937646a447d405189fe1a6435f880303521eac34e85c8808b18bc0fa40339f16172470d85550d0a294a00dc0a5056e112c78186ad0bde0994195883d0d4d00565be801512b2006c00b800f14de0ef412289f080372df45bd800f14de062c5bf83bd207227c43f687eb0f9613dc79d8b570066008a00ac17500a22dec00d818b266603ec0e787ed24ea2d5c3cb80450d62025c00c91a1082a217400a401b80362dea028cb7b02ea4a9c0118b570036062c99988108037031c5be801b00fa01044f886ad01f5006e00d8b7c806700cc4fb401b877a27c402880670036008a028c5a5077a27c461085271312046c0998669076a165c1268b1711de022a000c00103d1013e0008e42809b00041ae404b800216d2024c00121ad011600087868087000443d403f80020d2201ec001142900ee0008242802f168c213852f014600b421385a3002e0ad43d387be802f005c0a189ac802f00ec01e84270b46005c29681590d02141c01f88cb0d4a08640ff87da807f168c213864310ba4a8405091a303b606dc115403d8146050400b82bd01de086201dc427059213ac69f8133028e072410c40178b46109c00b837700b6181c46581330ad5005e01d84e509da005c205403b801e168c21386432136128c236885d002e26b201ccd4b070d00de000815f0a96092a01ad039087e1aa2019c645056e4ef404d871905cd00c615b8645075234bc06783130539005600a8016803f026c225401b86ee028a00cc00f020a014400c80e900360ef400f89f3006200cc49c8b8480672bac1df800720f900c600d83bd003e27cc3569240803f0ee400dc05101d240e43f58f3b001e29c400d8a4722ee2ab200dc211001e29c43568a5c80330934028801b0772006200dc24d001e2aac0289263155900665c192631709005e19f8d4b0752383c1d5401589ca1732009c64b11c500360078ac4800f0adc32283ad000b03d4225400180021a2400680490002021400380050ce61a2433b82a308ae0a3c6858d010aa6004a006c001010a001c0028689001a14c41518457051e342c680801383c223fa006c001054602f2003c0010546341a002c00505460002002c005000219cc344868b0cee115c683800706d614c42a980bd020e3ca2003c085000100160028d05003233ac32480010d6e1abc34486b50d16115c22e8d010c123244683860119fe03c40c088c70b52337c00380151c0a314c0e6829b022632d417182c300a5001e0008d070ce61a2433b87ef103e287411e8552800b117c000c0190ce61a243458677000a006c00b805f0ada007c000801302ea41cc36f8007032a00c418c8035001a154401c8d35190634e425881f1031d0036002800d002e004c00080070336065400f8035072605d401b803280730ee40644037803215b40ba90730dbe1c340ba86b70cea1ad433b81fb04c617742ed853110c604748d78c831792325201ac013000a1abc0654033803215b4633813d18c2448c12440318002004c003819b000a1abc344818b006231bc69a80dd01aa032c5c84031800a00040098007002e00642b6817520e61b9c3aa801b001a06540cd83930d5e1a2c065803100660bbc13782c1049e49b2019c299195d00c633986890d1619dc167832105d60bbc4348c6719ae18741a780c8800f005c00c80050ada004c0ba90730dce1d540008393003600343ea8031000e00d401b82cf064202d417780711935001e002801b000e0fbc65440078032003401c800500261f5400083930036007c00b856d02ea41cc37086d300be1b7c01d800700821b9c3aa868b24da0fbc0198c9a800f0c6c1dc800680770c6464c8cbf07da1974058806480730a6400040358d1600d45cc8a7b15ea48d43ad87b91bda238a01ac68903161a2c0208b9b171a29d43478d748063000414c800500261f5400b80190ada05d483986e70eaa)) (q (ReplayFast.packedGroup 6 0x1e00185a10016003c0ec81db044a3e2c00380371da2112a007c0030b42027c7c5800700320084094400b8b420ce48e1838b02620ebc09482af004200c400c8027040e208c9a280d08007002c00d80028017003c0058e1b067200f2005c00b003a003c15b85c91c360eb4009868306720cfc6008dd1002201a41899123005e10248d6805122ea0052007c03f005e003c025801d0f6220242d7803d242e0102025c1a9003a380c2318044807f003c00840098012204a00ec01d001e0ee4008402f877200ba00ac3b9002900ce01685de8033163400c40318b220062013c4750031008e0df80188043143c00c401b8b360062008c03f012a0044474801a8023009c0088803002648ac3568022803723bc00c87ab002249540188115004235fc0d4801b006500d600780348093003c01f404787720072000c0010275004e00080128087000408840418002238a01fc0010c6d00f6000847080770004966403980024c5a01ac00124d900c60008aa4805f00045c84027800229ea011c00114a100860008a9a803f0004582401d80022e9a00bc00117c900460008ad0801b0e949264007a2420062000c001001a001c02d80170c8a019c46e8c21084604cc43c8895004d003600080070b4a000e362804e8003000c006800112120044006800124710046003800f00020034347801111de0064918890a800700341dc83b5000e003c0008b1d173623bc356801b003a1a0c6e886490006483c3f740118002085a006c001001e23ec0078001001a004453a89bb0d5a292c1e38939157d001e00789bb0003000400f802300ce001a00fc021000e008c00f8001008215e43228879004f04ac15a84330b26224c1714021800e00041bb85de803f001c12e826510f200060108001003e001c011802716ca40e43f687ab005e23bc03780190aaa00c4231829120a616e434285a90a9a2d5a017c001007d009e000801f000e008c0b880210002007c003802320721fb43d5802707e223bc037801908c6414c6bf85b903520ee40198a80804f000401180ac8043000400f802303422be45d68baf2662192c5d54001803e001c011800107e223bc01886831ba2192401081a1006a1fcc3f586d91e76257c1dc8661153a0fac4fd4021803e001c00088ef003213e420c806f08c60fc4160880b00421fb43c487ab09ee23ac24684890afe036c21a400180021064884800f0db50006000801f07660682000c01f000206841dc800f14b1000600f80070082202c0708027000240e4354869515c9000609c8001044a02e404f808f0b42075c20c87ed0f120394247833b067a135401c836f26b5009e20c91090db5007e00381cf0fda1f2c3cb8027005e00ec087827508ee202c08d834f049a007c07080490722296a01dc027007600f401fc023042500f60038645039e1fb43d5833f277a0adc70d83bf03520f8c324863d08c635fc47780188077001c0178027039e1fb43d5802316620cfc70d81a911de01149168018805f00bc1d9802700462d943cd880b046a01244b3402f804e00bc02e880b07660054024809c805f008c1d98b6103a62d7a013c17b067e001c0e787ed0f561f2c70d801f11de06a4022824d0032118c8ed861a8047008c00380270b4e0294323804c804f001c01d81cf0fda008c08d812f026e110c12687bf007a1b14052864709d6384473f86351e0d008e01d8023039e1fb40038027067e00bc08d8443049a0952017c33f002e169c05281cf0fda1eac3238e4503b6363c0d481b7003200bc07b80bb00e608ac6bf84e7266d00be0db81bb014a191c8758119008d009e00b803b039e1fb407080270886048c05d4027839e1fb4003801700760ed43e5803f0d1e03843f986d9049a1efc15a802724620064214802e804f009c59c402f845a0ad4288802e807f00ec0e787ed000e0ed407080170b4e1e5c59e81a30246422400c8429045a11cc40d82b5033900ee01180070d5a0424003802306ee073c3f986d90fda1f2c013c007007a02942d386c5007609343d788db01560c5433086630c9213540a9913d094a208c0ee81d900ae009a01dc0a50b4e191c30d86210c161054118909b11b6129c0bf882309de09942b581b503b100de2b08018800f003c4e1868f0d5200fc3f680230f9600ec01b803b24f613dc003403f93864adc0e98b428077003c4d6803b00b2006201dc9c320721fb43e5803b082a45445a1403b807626b402089b9039e0cfc90585af0fda0b141df92150f96082c1d584f50cd61a8c0dd8619009610540a0852a807726b46e0820b0cb20b1201cc1bd02de00ba010c6a92072163a003d26b07724bd2001c00f0092000c0038299053e3e0c01c803b00f6073c3f687cb137600dc5a18121004100e600382991f0601240e787ed0f960a7c042800f000600e433d803f0236064402980410c66010c2e3854500420154000803680ab1ac42fb8f3308c1010e2a784530c0500fe0248007053200e414f8085001e000c8f8936b007616840eb86030c0a00fc3c580b88073001c14c8049053e0a34042800f000600e48f8815f0b2e00ec2d081d7007e01546aa866d00861be428584470f16029c2a68461132a030c89b813480ab171c37c878b0c0500fe8d4804f0d66183c6aa82b10ba500e67c181cf0fda1e5c3e580490236014c0108039235200de0aa8b428043) (q (ReplayFast.packedGroup 3 0x1a142ef40019b96000c19f8023035200043d68805008a4eec23186491afe005c0c5922b003d00063e28003000200141268ded0081001632280048007000c15b83ac80073e2c00580030b9e001c0198128800f00a42ef400382b6000c0078227000e209c067868307420524062400f8006001c00783db1032180a007c0030b42075c08d865f000e002c1df8827111e19fc1a389a7001d001e00583bf000e000c2d080cd043e0f7410188cf11e6004403485c88023096c015802d0236000c2d0865f0bbe003e0218007000200e470d83f110260cc40088649008e1b0440187590f2e1f9c1a88617274a00ea005c6851c35) (ReplayFast.packedGroup 1 0x6a012400181b70376000400686ad0c8a4bec81580088003000415b83a9004a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35585 : (runProg 6 (evenMask 217) (s35585,get4 s35585 0) p35585).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1.H4 := by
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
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
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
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
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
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
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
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
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h64 h69 h78 h84 h96 h100 h108 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u100 (R u84 Z2702 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2708 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2711 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2712 84) 100) 116)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s35585 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3881,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z746 71),Z5258,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1689 65),(R (R Z5814 u120 120) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2501 u108 108),(R (R Z7133 u28 28) u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨(R u100 Z185 100),(R Z4366 u127 127),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R Z969 u115 115),Z5364,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1925,Z6202,Z1925,Z1925⟩,⟨(R u121 Z2961 121),Z7462,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4699 u115 115) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1158 71),(R Z5467 u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2112 121),(R Z6542 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3390,(R Z7742 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z555,Z4869,Z555,Z555⟩,⟨Z1386,(R Z5625 u96 96),Z1386,Z1386⟩,⟨Z2323,(R (R Z6844 u28 28) u108 108),Z2323,Z2323⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4022,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z791,(R Z5286 u114 114),Z791,Z791⟩,⟨(R u100 Z1739 100),(R (R (R Z5868 u115 115) u124 124) u127 127),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7221,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4438 u96 96),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5383,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1969,Z6314,Z1969,Z1969⟩,⟨(R u57 Z3034 57),Z7533,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z454,(R Z4783 u127 127),Z454,Z454⟩,⟨(R Z1203 u20 20),(R (R Z5518 u96 96) u120 120),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6618,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3446,(R Z7783 u108 108),Z3446,Z3446⟩⟩,⟨⟨(R Z594 u108 108),(R (R Z4893 u114 114) u127 127),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1484,(R (R (R Z5646 u96 96) u115 115) u127 127),Z1484,Z1484⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6887,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4258,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z849 65),(R Z5314 u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1790 u36 36),(R Z6014 u108 108),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7278,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z321 71),Z4554,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1076,(R (R Z5405 u114 114) u120 120),Z1076,Z1076⟩,⟨(R u71 Z2007 71),(R Z6386 u108 108),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7601 u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z484 78),(R Z4807 u114 114),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u121 Z1276 121),(R (R Z5572 u114 114) u115 115),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2228,Z6717,Z2228,Z2228⟩,Z3506⟩,⟨⟨Z641,(R Z5206 u124 124),Z641,Z641⟩,⟨Z1554,Z5754,Z1554,Z1554⟩,⟨Z2425,(R Z6942 u108 108),Z2425,Z2425⟩,Z3759⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4302 u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z895,(R Z5334 u114 114),Z895,Z895⟩,⟨(R (R u100 Z1866 100) u108 108),Z6102,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7383,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4614 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1123 u94 94),(R Z5428 u120 120),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2053 u36 36),Z6462,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z3352,(R Z7688 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z525,(R (R Z4833 u96 96) u115 115),Z525,Z525⟩,⟨Z1352,(R (R Z5605 u96 96) u120 120),Z1352,Z1352⟩,⟨Z2249,Z6773,Z2249,Z2249⟩,Z3608⟩,⟨⟨(R u7 Z707 7),Z5228,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1601 u96 96) u127 127),(R (R Z5782 u115 115) u127 127),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2454,Z7016,Z2454,Z2454⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3885,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z758,(R Z5266 u124 124),Z758,Z758⟩,⟨(R u65 Z1698 65),(R (R Z5827 u114 114) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2506 u108 108),Z7158,(R Z2506 u108 108),(R Z2506 u108 108)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4386,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5370 u120 120),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6242,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7474,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4722 u120 120) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1167 71),(R Z5479 u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2121 121),(R Z6558 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3417,(R (R Z7750 u28 28) u108 108),Z3417,Z3417⟩⟩,⟨⟨Z564,(R Z4874 u124 124),Z564,Z564⟩,⟨Z1391,(R (R Z5630 u96 96) u124 124),Z1391,Z1391⟩,⟨Z2339,Z6863,Z2339,Z2339⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4038 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z802,(R Z5291 u127 127),Z802,Z802⟩,⟨(R u100 Z1751 100),Z5966,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2635 u52 52),Z7242,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4443 u96 96),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1046 u53 53),Z5390,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1976,Z6330,Z1976,Z1976⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7572,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z464,Z4789,Z464,Z464⟩,⟨(R Z1208 u20 20),Z5534,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R Z2185 u108 108),(R Z6638 u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3470,(R Z7827 u108 108),Z3470,Z3470⟩⟩,⟨⟨Z599,(R (R Z4903 u124 124) u127 127),Z599,Z599⟩,⟨(R (R Z1495 u94 94) u125 125),Z5709,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2401,(R Z6891 u28 28),Z2401,Z2401⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4271,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z856 65),Z5320,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1796 100),Z6042,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2825,(R Z7287 u108 108),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z329 71),(R Z4571 u115 115),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u30 Z1081 30),(R (R Z5410 u115 115) u124 124),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u71 Z2016 71),Z6406,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3318,Z7622,Z3318,Z3318⟩⟩,⟨⟨Z499,(R Z4812 u127 127),Z499,Z499⟩,⟨Z1282,(R (R Z5578 u115 115) u120 120),Z1282,Z1282⟩,⟨Z2234,(R Z6727 u108 108),Z2234,Z2234⟩,Z3522⟩,⟨⟨(R u78 Z683 78),Z5211,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1562,(R Z5759 u124 124),Z1562,Z1562⟩,⟨Z2429,Z6965,Z2429,Z2429⟩,Z3775⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4314,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z907,(R Z5339 u127 127),Z907,Z907⟩,⟨(R Z1894 u53 53),Z6126,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u57 Z2941 57),(R Z7407 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4642 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1128 u94 94),(R Z5434 u96 96),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u100 Z2061 100),Z6482,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z3359,(R Z7701 u108 108),Z3359,Z3359⟩⟩,⟨⟨Z538,(R Z4854 u115 115),Z538,Z538⟩,⟨(R Z1365 u28 28),(R Z5609 u96 96),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2258,(R Z6789 u108 108),Z2258,Z2258⟩,Z3619⟩,⟨⟨(R u7 Z716 7),(R Z5233 u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1605 u127 127),(R Z5791 u115 115),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2472,(R Z7049 u108 108),Z2472,Z2472⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3986,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z777,(R Z5271 u114 114),Z777,Z777⟩,⟨(R u65 Z1704 65),(R (R Z5841 u114 114) u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2522 57),(R Z7167 u108 108),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4403 u115 115),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u84 Z1007 84),Z5374,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1951,Z6262,Z1951,Z1951⟩,⟨(R u57 Z3020 57),(R Z7491 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4771 u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1174 71),(R (R Z5508 u124 124) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2128 121),Z6578,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3425,(R Z7758 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z575,(R Z4883 u114 114),Z575,Z575⟩,⟨Z1423,(R (R Z5636 u96 96) u124 124),Z1423,Z1423⟩,⟨(R Z2346 u125 125),(R Z6870 u108 108),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3691⟩⟩,⟨⟨⟨Z35,(R Z4203 u96 96),Z35,Z35⟩,⟨(R u1 Z817 1),(R (R Z5300 u114 114) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1765,Z5982,Z1765,Z1765⟩,⟨(R u117 Z2757 117),(R (R Z7253 u28 28) u108 108),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4459 u96 96) u120 120),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u117 Z1053 117),(R Z5395 u124 124),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1986 7),Z6354,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3201 126),(R Z7589 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4794 u115 115),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1235,(R Z5541 u127 127),Z1235,Z1235⟩,⟨Z2189,(R Z6658 u108 108),Z2189,Z2189⟩,Z3489⟩,⟨⟨(R Z624 u14 14),Z5197,(R Z624 u14 14),(R Z624 u14 14)⟩,⟨(R Z1499 u125 125),(R Z5719 u114 114),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2407,Z6895,Z2407,Z2407⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4279,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z882,(R Z5325 u124 124),Z882,Z882⟩,⟨(R u100 Z1848 100),Z6058,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2833,(R Z7322 u28 28),Z2833,Z2833⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4583 u124 124),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1088,(R (R Z5417 u124 124) u127 127),Z1088,Z1088⟩,⟨(R u71 Z2022 71),Z6422,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3323,(R Z7646 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z512,(R Z4821 u115 115),Z512,Z512⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5585 u120 120) u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2238 u108 108),Z6748,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3547⟩,⟨⟨(R u78 Z693 78),Z5215,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1571,(R Z5771 u120 120),Z1571,Z1571⟩,⟨Z2438,Z6987,Z2438,Z2438⟩,Z3782⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4327,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z935,(R Z5344 u96 96),Z935,Z935⟩,⟨(R u117 Z1903 117),(R Z6154 u108 108),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7419 u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4655 u115 115),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1137 7),(R (R Z5438 u96 96) u115 115),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u100 Z2074 100),Z6506,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z3376,(R Z7719 u108 108),Z3376,Z3376⟩⟩,⟨⟨Z544,Z4859,Z544,Z544⟩,⟨Z1373,(R (R Z5614 u96 96) u120 120),Z1373,Z1373⟩,⟨(R Z2266 u36 36),(R Z6808 u28 28),(R Z2266 u36 36),(R Z2266 u36 36)⟩,Z3635⟩,⟨⟨(R u7 Z723 7),(R Z5238 u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5800 u124 124),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2479 u64 64),(R Z7078 u108 108),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3998 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z782 u14 14),(R Z5276 u127 127),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1729,(R (R Z5850 u120 120) u124 124),Z1729,Z1729⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7198 u108 108),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R Z272 u14 14),(R Z4430 u96 96),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5379 u120 120),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1960,Z6294,Z1960,Z1960⟩,⟨(R u57 Z3030 57),Z7516,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z436,(R Z4778 u114 114),Z436,Z436⟩,⟨Z1191,(R Z5513 u96 96),Z1191,Z1191⟩,⟨Z2145,Z6598,Z2145,Z2145⟩,⟨Z3433,(R Z7772 u108 108),Z3433,Z3433⟩⟩,⟨⟨Z583,(R Z4888 u127 127),Z583,Z583⟩,⟨Z1447,(R (R (R Z5641 u96 96) u114 114) u124 124),Z1447,Z1447⟩,⟨(R u126 Z2382 126),(R Z6878 u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4235 u115 115),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z840 65),(R (R Z5306 u115 115) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1782,Z5998,Z1782,Z1782⟩,⟨(R (R u117 Z2766 117) u125 125),Z7266,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4467 u96 96) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1060,(R Z5400 u120 120),Z1060,Z1060⟩,⟨(R u7 Z1993 7),Z6370,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3207 126),(R (R Z7593 u28 28) u108 108),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u78 Z478 78),Z4799,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u121 Z1268 121),(R Z5548 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2204,(R Z6690 u108 108),Z2204,Z2204⟩,Z3500⟩,⟨⟨(R u78 Z629 78),Z5201,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5731 u127 127),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2413,Z6900,Z2413,Z2413⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4290 u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z888 u20 20),Z5330,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u116 (R u100 Z1856 100) 116),Z6074,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R Z2851 u53 53),(R Z7353 u28 28),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4598 u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1108,Z5422,Z1108,Z1108⟩,⟨Z2033,Z6438,Z2033,Z2033⟩,⟨Z3335,Z7673,Z3335,Z3335⟩⟩,⟨⟨Z518,(R Z4829 u96 96),Z518,Z518⟩,⟨(R Z1337 u94 94),(R Z5600 u96 96),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2243,Z6758,Z2243,Z2243⟩,Z3564⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z5222 u96 96),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1579,(R (R Z5776 u114 114) u120 120),Z1579,Z1579⟩,⟨(R Z2450 u127 127),(R Z6996 u28 28),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3823⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4342,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z943,(R (R Z5349 u96 96) u120 120),Z943,Z943⟩,⟨(R u117 Z1911 117),Z6182,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z2953 121),(R Z7446 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4675 u114 114) u115 115),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1145 7),Z5454,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2089 57),Z6522,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3384,(R Z7735 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z548,(R Z4865 u120 120),Z548,Z548⟩,⟨Z1378,(R Z5618 u96 96),Z1378,Z1378⟩,⟨(R (R Z2316 u46 46) u61 61),Z6823,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3644⟩,⟨⟨(R u71 Z739 71),(R (R Z5242 u96 96) u115 115),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1668 1),(R (R Z5805 u114 114) u124 124),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2489,Z7112,Z2489,Z2489⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3882,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z748 71),Z5260,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1692 65),(R (R Z5816 u124 124) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2502 u108 108),Z7139,(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),(R Z4370 u96 96),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u84 Z998 84),Z5365,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1928,(R Z6218 u108 108),Z1928,Z1928⟩,⟨(R u121 Z2962 121),(R Z7464 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4702 u115 115) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1161 71),(R Z5468 u115 115),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2115 121),(R Z6546 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3412,(R (R Z7744 u28 28) u108 108),Z3412,Z3412⟩⟩,⟨⟨Z557,(R Z4870 u114 114),Z557,Z557⟩,⟨Z1388,(R (R Z5626 u96 96) u114 114),Z1388,Z1388⟩,⟨Z2332,Z6850,Z2332,Z2332⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4026 u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u78 Z795 78),(R Z5287 u115 115),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R u100 Z1740 100),Z5954,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2630,(R Z7223 u108 108),Z2630,Z2630⟩⟩,⟨⟨Z292,(R Z4439 u96 96),Z292,Z292⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5387 u120 120),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1971,Z6318,Z1971,Z1971⟩,⟨(R u121 Z3060 121),(R Z7535 u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z456,Z4784,Z456,Z456⟩,⟨(R Z1205 u20 20),(R (R Z5519 u96 96) u124 124),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6626,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3447,Z7784,Z3447,Z3447⟩⟩,⟨⟨(R Z596 u108 108),(R (R Z4896 u115 115) u124 124),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1485,(R (R (R Z5650 u96 96) u120 120) u124 124),Z1485,Z1485⟩,⟨(R u126 Z2391 126),Z6888,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3727⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4259,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z851 65),Z5317,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1791,Z6018,Z1791,Z1791⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7279 u108 108),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4562,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1077,(R (R Z5406 u114 114) u124 124),Z1077,Z1077⟩,⟨(R u71 Z2010 71),Z6390,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7618,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z485 78),(R Z4808 u115 115),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u121 Z1277 121),(R (R Z5574 u114 114) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2230,Z6719,Z2230,Z2230⟩,Z3517⟩,⟨⟨(R Z651 u69 69),(R Z5207 u127 127),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1557,(R Z5755 u114 114),Z1557,Z1557⟩,⟨Z2426,Z6953,Z2426,Z2426⟩,Z3760⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4306 u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z901 84),(R Z5335 u115 115),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1871,Z6110,Z1871,Z1871⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7384 u108 108),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4618 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1124 u94 94),(R Z5429 u124 124),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2055 u36 36),Z6466,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z3353,(R Z7691 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z526,(R (R Z4835 u96 96) u120 120),Z526,Z526⟩,⟨Z1358,(R (R Z5606 u96 96) u124 124),Z1358,Z1358⟩,⟨Z2252,(R Z6783 u28 28),Z2252,Z2252⟩,Z3610⟩,⟨⟨(R u7 Z710 7),(R Z5229 u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1602 u96 96) u127 127),(R (R Z5786 u120 120) u124 124),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2459,(R Z7023 u108 108),Z2459,Z2459⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3895,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z764,(R Z5267 u127 127),Z764,Z764⟩,⟨(R u65 Z1700 65),(R (R Z5831 u115 115) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2507,(R Z7159 u108 108),Z2507,Z2507⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4394,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1004 84),(R Z5371 u124 124),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6250,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7475 u108 108),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4726 u120 120) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1169 71),(R Z5480 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2123 121),(R Z6566 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3420,(R Z7754 u28 28),Z3420,Z3420⟩⟩,⟨⟨(R Z569 u28 28),(R Z4875 u127 127),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1392,(R (R Z5631 u96 96) u127 127),Z1392,Z1392⟩,⟨(R Z2342 u125 125),(R Z6865 u108 108),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4042 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z809 u96 96),(R Z5292 u114 114),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u100 Z1753 100),Z5970,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2637 u52 52),(R Z7248 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4450 u96 96) u115 115),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1047 u53 53),(R Z5391 u114 114),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1977,(R Z6334 u108 108),Z1977,Z1977⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7578 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z465 u14 14),Z4790,(R Z465 u14 14),(R Z465 u14 14)⟩,⟨(R u84 Z1209 84),(R Z5537 u115 115),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2186 u108 108),Z6642,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3471,(R Z7829 u108 108),Z3471,Z3471⟩⟩,⟨⟨(R Z620 u14 14),Z5193,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5712 u115 115),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2402,Z6892,Z2402,Z2402⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4274,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z859,(R Z5321 u114 114),Z859,Z859⟩,⟨(R Z1817 u115 115),Z6046,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨Z2830,(R Z7289 u108 108),Z2830,Z2830⟩⟩,⟨⟨(R u71 Z330 71),(R Z4578 u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1082,(R (R Z5411 u115 115) u127 127),Z1082,Z1082⟩,⟨(R u71 Z2018 71),(R Z6410 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3319,(R Z7627 u108 108),Z3319,Z3319⟩⟩,⟨⟨Z503,(R Z4813 u96 96),Z503,Z503⟩,⟨Z1288,(R (R Z5579 u115 115) u124 124),Z1288,Z1288⟩,⟨Z2235,(R Z6738 u28 28),Z2235,Z2235⟩,Z3524⟩,⟨⟨(R u78 Z685 78),Z5212,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1564,(R Z5760 u127 127),Z1564,Z1564⟩,⟨Z2431,Z6976,Z2431,Z2431⟩,Z3776⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4318 u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z915 u114 114),(R Z5341 u96 96),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R Z1897 u53 53),(R Z6130 u28 28),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u57 Z2945 57),(R Z7413 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4646 u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1129,(R Z5435 u96 96),Z1129,Z1129⟩,⟨(R u100 Z2067 100),(R Z6494 u28 28),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z3372,Z7706,Z3372,Z3372⟩⟩,⟨⟨Z540,(R Z4856 u120 120),Z540,Z540⟩,⟨Z1369,(R Z5610 u96 96),Z1369,Z1369⟩,⟨Z2261,Z6794,Z2261,Z2261⟩,Z3620⟩,⟨⟨(R u7 Z719 7),(R Z5234 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u30 Z1608 30),(R Z5794 u124 124),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7050,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3990,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z778,(R Z5272 u115 115),Z778,Z778⟩,⟨Z1706,(R (R Z5842 u114 114) u127 127),Z1706,Z1706⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7182,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4414 u124 124),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u84 Z1008 84),Z5375,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1954,Z6270,Z1954,Z1954⟩,⟨(R u57 Z3021 57),Z7495,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4774,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1175 71),(R Z5510 u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2131,Z6582,Z2131,Z2131⟩,⟨Z3427,(R (R Z7759 u28 28) u108 108),Z3427,Z3427⟩⟩,⟨⟨Z577,(R Z4884 u115 115),Z577,Z577⟩,⟨(R u84 Z1428 84),(R (R Z5637 u96 96) u127 127),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2347 u125 125),Z6871,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3692⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4218,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z823 1),(R (R Z5301 u114 114) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1776,Z5986,Z1776,Z1776⟩,⟨(R u117 Z2758 117),(R Z7254 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4462 u96 96) u124 124),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1054,(R Z5396 u127 127),Z1054,Z1054⟩,⟨(R u7 Z1987 7),Z6358,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3202 126),(R Z7590 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u78 Z473 78),(R Z4796 u120 120),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u57 Z1239 57),Z5542,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2194,Z6662,Z2194,Z2194⟩,Z3491⟩,⟨⟨Z625,Z5198,Z625,Z625⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5726 u114 114),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2408,Z6896,Z2408,Z2408⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4282,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z885 u20 20),(R Z5326 u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u116 (R u100 Z1850 100) 116),(R Z6062 u28 28),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨Z2834,Z7326,Z2834,Z2834⟩⟩,⟨⟨Z334,(R Z4586 u127 127),Z334,Z334⟩,⟨(R u30 Z1090 30),(R Z5418 u96 96),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u71 Z2023 71),Z6426,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3325,(R (R Z7648 u28 28) u108 108),Z3325,Z3325⟩⟩,⟨⟨Z514,(R Z4824 u124 124),Z514,Z514⟩,⟨Z1322,(R (R Z5586 u124 124) u127 127),Z1322,Z1322⟩,⟨(R Z2239 u108 108),Z6749,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3548⟩,⟨⟨(R u78 Z696 78),(R Z5217 u115 115),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1572,(R Z5772 u124 124),Z1572,Z1572⟩,⟨Z2440,(R Z6988 u108 108),Z2440,Z2440⟩,Z3784⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4330,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z938 u20 20),(R Z5345 u96 96),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u117 Z1905 117),Z6166,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z2949 121),Z7428,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4662 u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1139 7),(R (R Z5440 u96 96) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2080 u120 120),Z6510,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3378,Z7720,Z3378,Z3378⟩⟩,⟨⟨Z545,Z4861,Z545,Z545⟩,⟨Z1375,(R (R Z5615 u96 96) u124 124),Z1375,Z1375⟩,⟨(R Z2267 u36 36),Z6812,(R Z2267 u36 36),(R Z2267 u36 36)⟩,Z3637⟩,⟨⟨(R u7 Z725 7),(R Z5239 u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1659,(R Z5801 u127 127),Z1659,Z1659⟩,⟨(R (R Z2480 u46 46) u64 64),Z7089,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4010,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z783,Z5277,Z783,Z783⟩,⟨(R Z1734 u36 36),(R (R Z5852 u124 124) u127 127),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7209,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u78 Z287 78),(R Z4431 u96 96),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5380 u124 124),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1963,Z6298,Z1963,Z1963⟩,⟨(R u57 Z3031 57),(R Z7518 u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z440,(R Z4779 u115 115),Z440,Z440⟩,⟨Z1197,(R Z5514 u96 96),Z1197,Z1197⟩,⟨Z2151,Z6602,Z2151,Z2151⟩,⟨Z3441,Z7776,Z3441,Z3441⟩⟩,⟨⟨Z584,(R (R Z4889 u114 114) u115 115),Z584,Z584⟩,⟨(R u30 Z1450 30),(R (R (R Z5642 u96 96) u114 114) u127 127),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6884,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4246 u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z843 65),(R (R Z5310 u120 120) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1787 u36 36),Z6002,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R u117 Z2767 117) u125 125),Z7272,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4535 u115 115),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u117 Z1064 117),(R Z5401 u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u7 Z1995 7),Z6374,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R (R Z3210 u94 94) u125 125) 126),(R Z7594 u28 28),(R u126 (R (R Z3210 u94 94) u125 125) 126),(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩⟩,⟨⟨(R u78 Z479 78),(R Z4800 u96 96),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u121 Z1270 121),(R Z5549 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2207,(R Z6698 u108 108),Z2207,Z2207⟩,Z3501⟩,⟨⟨(R u78 Z631 78),(R Z5202 u114 114),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5733 u115 115),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2415,Z6911,Z2415,Z2415⟩,Z3756⟩⟩,⟨⟨⟨Z87,(R Z4291 u114 114),Z87,Z87⟩,⟨(R Z890 u20 20),Z5331,(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R u100 Z1857 100),(R Z6086 u108 108),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R (R (R Z2876 u115 115) u120 120) u127 127),(R Z7356 u28 28),(R (R (R Z2876 u115 115) u120 120) u127 127),(R (R (R Z2876 u115 115) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4602 u115 115),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1114,Z5424,Z1114,Z1114⟩,⟨Z2038,Z6446,Z2038,Z2038⟩,⟨Z3337,(R Z7674 u108 108),Z3337,Z3337⟩⟩,⟨⟨Z519,(R Z4830 u96 96),Z519,Z519⟩,⟨(R Z1339 u94 94),(R Z5601 u96 96),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2245,(R Z6760 u108 108),Z2245,Z2245⟩,Z3568⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z5224,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1590,(R (R Z5777 u114 114) u124 124),Z1590,Z1590⟩,⟨(R Z2451 u127 127),(R (R Z6997 u28 28) u108 108),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3824⟩⟩,⟨⟨⟨(R u100 Z182 100),(R Z4350 u115 115),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u84 Z944 84),(R (R Z5350 u96 96) u124 124),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u117 Z1914 117),Z6190,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2955 121),(R Z7447 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4682 u114 114) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1146 7),Z5456,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2091 57),Z6530,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3385,(R Z7736 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z550,(R Z4866 u124 124),Z550,Z550⟩,⟨Z1379,(R (R Z5619 u96 96) u114 114),Z1379,Z1379⟩,⟨(R (R Z2318 u46 46) u61 61),Z6833,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3645⟩,⟨⟨(R u71 Z740 71),(R (R Z5244 u96 96) u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1672 1),(R (R Z5806 u114 114) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2490,Z7122,Z2490,Z2490⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3883,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z749 71),Z5261,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1694 65),(R Z5817 u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2503 u108 108),Z7152,(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),(R Z4371 u96 96),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5367 u114 114),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1931,Z6222,Z1931,Z1931⟩,⟨(R u121 Z2963 121),Z7468,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4703 u115 115) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1163 71),(R Z5471 u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2117 121),(R Z6550 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3413,(R Z7747 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z559,(R Z4871 u115 115),Z559,Z559⟩,⟨Z1389,(R (R Z5627 u96 96) u115 115),Z1389,Z1389⟩,⟨Z2334,(R Z6852 u108 108),Z2334,Z2334⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4030 u115 115),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u78 Z797 78),(R Z5289 u120 120),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1743,Z5958,Z1743,Z1743⟩,⟨Z2632,(R Z7228 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u78 Z293 78),(R Z4441 u96 96),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u84 Z1017 84),(R Z5388 u124 124),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1974,Z6322,Z1974,Z1974⟩,⟨(R (R (R Z3069 u115 115) u124 124) u127 127),(R Z7553 u108 108),(R (R (R Z3069 u115 115) u124 124) u127 127),(R (R (R Z3069 u115 115) u124 124) u127 127)⟩⟩,⟨⟨(R Z461 u14 14),Z4785,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1206,(R (R Z5520 u96 96) u127 127),Z1206,Z1206⟩,⟨Z2171,Z6630,Z2171,Z2171⟩,⟨Z3449,(R Z7787 u108 108),Z3449,Z3449⟩⟩,⟨⟨(R Z597 u108 108),(R (R Z4897 u115 115) u127 127),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1487,(R (R (R Z5651 u96 96) u120 120) u127 127),Z1487,Z1487⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6889,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4262 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z853 65),Z5318,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1792 100),Z6026,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7280,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4566 u114 114),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u30 Z1078 30),(R (R Z5407 u114 114) u127 127),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u71 Z2012 71),Z6398,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127),(R Z7619 u108 108),(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127),(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z490,(R Z4810 u120 120),Z490,Z490⟩,⟨(R u121 Z1279 121),(R (R Z5575 u114 114) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2232,Z6720,Z2232,Z2232⟩,Z3519⟩,⟨⟨(R u78 Z679 78),Z5208,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1559,(R Z5756 u115 115),Z1559,Z1559⟩,⟨Z2427,(R Z6955 u108 108),Z2427,Z2427⟩,Z3762⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4307 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z902 84),(R Z5337 u120 120),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1873,Z6114,Z1873,Z1873⟩,⟨(R u57 Z2939 57),Z7385,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4619 u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1126 u94 94),(R Z5430 u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u100 Z2057 100),Z6474,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z3355,(R (R Z7693 u28 28) u108 108),Z3355,Z3355⟩⟩,⟨⟨Z529,(R (R Z4836 u96 96) u124 124),Z529,Z529⟩,⟨(R Z1363 u28 28),(R (R Z5607 u96 96) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2254,Z6787,Z2254,Z2254⟩,Z3611⟩,⟨⟨(R u7 Z713 7),(R Z5230 u115 115),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R Z5788 u124 124) u127 127),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2461,(R Z7043 u28 28),Z2461,Z2461⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3955 u115 115),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z768,Z5268,Z768,Z768⟩,⟨(R u65 Z1701 65),(R (R Z5837 u124 124) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2509 57),Z7160,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4399 u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5372 u127 127),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6254 u28 28),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3018,Z7476,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4730 u124 124) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1171 71),(R (R Z5498 u114 114) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2125 121),Z6570,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3422,(R (R Z7755 u28 28) u108 108),Z3422,Z3422⟩⟩,⟨⟨Z573,Z4876,Z573,Z573⟩,⟨Z1393,(R (R Z5632 u96 96) u114 114),Z1393,Z1393⟩,⟨(R Z2344 u125 125),Z6866,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4046 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z811,(R Z5293 u115 115),Z811,Z811⟩,⟨Z1756,Z5974,Z1756,Z1756⟩,⟨(R u117 Z2748 117),(R Z7250 u28 28),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4451 u96 96) u115 115),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1049 u53 53),(R Z5392 u115 115),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1981 7),Z6338,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7582,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z466 u14 14),Z4792,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u84 Z1220 84),(R Z5539 u120 120),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2187,Z6650,Z2187,Z2187⟩,⟨Z3472,Z7841,Z3472,Z3472⟩⟩,⟨⟨(R Z621 u14 14),Z5194,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5714 u120 120),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2403,Z6893,Z2403,Z2403⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4275,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z864,(R Z5322 u115 115),Z864,Z864⟩,⟨(R u100 Z1845 100),Z6050,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2831,Z7301,Z2831,Z2831⟩⟩,⟨⟨(R u71 Z331 71),(R Z4581 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u30 Z1084 30),(R (R Z5415 u120 120) u124 124),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u71 Z2019 71),Z6414,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3321,Z7637,Z3321,Z3321⟩⟩,⟨⟨Z505,Z4816,Z505,Z505⟩,⟨Z1296,(R (R Z5580 u115 115) u127 127),Z1296,Z1296⟩,⟨(R Z2236 u108 108),Z6742,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3545⟩,⟨⟨(R u78 Z689 78),Z5213,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1565,(R Z5768 u114 114),Z1565,Z1565⟩,⟨Z2432,(R Z6978 u108 108),Z2432,Z2432⟩,Z3778⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4319 u96 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z917,(R Z5342 u96 96),Z917,Z917⟩,⟨(R u117 Z1900 117),Z6134,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 Z2946 57),Z7417,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4650 u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1132 7),(R Z5436 u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u100 Z2069 100),Z6498,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z3373,Z7712,Z3373,Z3373⟩⟩,⟨⟨Z541,(R Z4857 u124 124),Z541,Z541⟩,⟨Z1370,(R (R Z5611 u96 96) u114 114),Z1370,Z1370⟩,⟨(R Z2263 u36 36),Z6795,(R Z2263 u36 36),(R Z2263 u36 36)⟩,Z3632⟩,⟨⟨(R u7 Z720 7),(R Z5236 u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1614,(R Z5796 u114 114),Z1614,Z1614⟩,⟨(R (R Z2477 u46 46) u64 64),Z7062,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3994,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z779 u14 14),(R Z5274 u120 120),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1712,(R (R Z5845 u115 115) u124 124),Z1712,Z1712⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7192 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z270,(R Z4418 u127 127),Z270,Z270⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5376 u114 114),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1955,(R Z6278 u108 108),Z1955,Z1955⟩,⟨(R u57 Z3022 57),Z7506,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4775,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1182,(R Z5511 u96 96),Z1182,Z1182⟩,⟨Z2136,(R Z6586 u108 108),Z2136,Z2136⟩,⟨Z3428,(R (R Z7763 u28 28) u108 108),Z3428,Z3428⟩⟩,⟨⟨Z578,(R Z4886 u120 120),Z578,Z578⟩,⟨(R u84 Z1434 84),(R (R (R Z5638 u96 96) u114 114) u115 115),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u126 Z2377 126),Z6873,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4226,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z825 1),(R (R Z5302 u114 114) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1777,(R Z5990 u28 28),Z1777,Z1777⟩,⟨(R u117 Z2761 117),Z7258,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4463 u96 96) u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u117 Z1056 117),(R Z5397 u114 114),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1990 7),(R Z6362 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3204 126),(R Z7591 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z476,(R Z4797 u124 124),Z476,Z476⟩,⟨(R u57 Z1248 57),Z5544,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2196,(R Z6674 u108 108),Z2196,Z2196⟩,Z3495⟩,⟨⟨(R u78 Z626 78),Z5199,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5727 u115 115),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2409,(R Z6897 u108 108),Z2409,Z2409⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4283,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z886 u20 20),(R Z5327 u96 96),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u100 Z1851 100),Z6066,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2842,Z7337,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z335 7),Z4590,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1103,Z5420,Z1103,Z1103⟩,⟨Z2030,Z6430,Z2030,Z2030⟩,⟨Z3326,Z7654,Z3326,Z3326⟩⟩,⟨⟨Z515,(R Z4825 u127 127),Z515,Z515⟩,⟨Z1328,(R Z5598 u96 96),Z1328,Z1328⟩,⟨(R Z2240 u108 108),(R Z6754 u28 28),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3550⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z5220 u124 124),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1574,(R Z5773 u127 127),Z1574,Z1574⟩,⟨(R Z2448 u127 127),(R Z6992 u28 28),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3786⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4334,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z940 u20 20),(R (R Z5346 u96 96) u114 114),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1908,Z6174,Z1908,Z1908⟩,⟨(R u121 Z2951 121),Z7438,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4666 u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1141 7),(R (R Z5441 u96 96) u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2083,Z6514,Z2083,Z2083⟩,⟨Z3380,Z7722,Z3380,Z3380⟩⟩,⟨⟨Z546,(R Z4862 u114 114),Z546,Z546⟩,⟨Z1376,(R (R Z5616 u96 96) u127 127),Z1376,Z1376⟩,⟨Z2295,(R Z6814 u108 108),Z2295,Z2295⟩,Z3641⟩,⟨⟨(R u71 Z733 71),(R Z5240 u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1663 1),(R (R Z5802 u114 114) u115 115),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2482,(R Z7097 u28 28),Z2482,Z2482⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4014,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u78 Z785 78),Z5278,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R Z1735 u36 36),(R (R (R Z5860 u114 114) u120 120) u124 124),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z7211 u108 108),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u78 Z288 78),(R Z4434 u96 96),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u84 Z1013 84),(R Z5381 u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1965,Z6306,Z1965,Z1965⟩,⟨(R u57 Z3032 57),(R Z7525 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z443,(R Z4781 u120 120),Z443,Z443⟩,⟨Z1198,(R (R Z5515 u96 96) u114 114),Z1198,Z1198⟩,⟨(R (R Z2157 u46 46) u58 58),Z6606,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3443,(R Z7778 u108 108),Z3443,Z3443⟩⟩,⟨⟨Z589,(R (R Z4891 u114 114) u120 120),Z589,Z589⟩,⟨(R u30 Z1455 30),(R (R (R Z5644 u96 96) u115 115) u120 120),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u126 Z2386 126),Z6885,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4250 u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z845 65),(R (R Z5312 u124 124) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1788 u36 36),Z6006,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7274 u108 108),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4542 u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u117 Z1067 117),(R Z5402 u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1996 7),Z6378,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3231,(R Z7596 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z480,Z4803,Z480,Z480⟩,⟨(R u121 Z1271 121),(R Z5550 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2212,Z6706,Z2212,Z2212⟩,Z3503⟩,⟨⟨(R u78 Z632 78),(R Z5203 u115 115),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5750 u120 120) u124 124),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2422,Z6926,Z2422,Z2422⟩,Z3757⟩⟩,⟨⟨⟨Z88,(R Z4294 u115 115),Z88,Z88⟩,⟨(R u84 Z891 84),Z5332,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u116 (R u100 Z1860 100) 116),Z6090,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨Z2888,(R (R Z7358 u28 28) u108 108),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z339 7),(R Z4603 u115 115),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1118,(R Z5425 u114 114),Z1118,Z1118⟩,⟨Z2044,Z6450,Z2044,Z2044⟩,⟨Z3341,Z7675,Z3341,Z3341⟩⟩,⟨⟨Z522,(R Z4831 u96 96),Z522,Z522⟩,⟨(R Z1340 u94 94),(R (R Z5602 u96 96) u114 114),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2246,Z6761,Z2246,Z2246⟩,Z3572⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z5225,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1591,(R (R Z5778 u114 114) u127 127),Z1591,Z1591⟩,⟨(R Z2452 u127 127),Z7003,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3826⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R Z4358 u120 120),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z945 84),(R (R Z5351 u96 96) u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1919 u69 69),(R Z6194 u28 28),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u121 Z2956 121),(R (R Z7449 u28 28) u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z386,(R (R Z4686 u114 114) u124 124),Z386,Z386⟩,⟨(R u7 Z1148 7),(R Z5459 u115 115),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2093 57),(R Z6534 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3386,(R (R Z7737 u28 28) u108 108),Z3386,Z3386⟩⟩,⟨⟨Z551,(R Z4867 u127 127),Z551,Z551⟩,⟨Z1384,(R (R Z5623 u96 96) u124 124),Z1384,Z1384⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6839 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3647⟩,⟨⟨(R u71 Z742 71),(R (R Z5245 u96 96) u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1674 1),(R (R Z5809 u115 115) u124 124),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2495,(R Z7128 u28 28),Z2495,Z2495⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3884,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z751 71),(R Z5263 u115 115),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1695 65),(R Z5821 u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2505 u108 108),Z7155,(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4379,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1001 84),(R Z5368 u115 115),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1937,Z6238,Z1937,Z1937⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7470 u108 108),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4707 u115 115) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1165 71),(R Z5472 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2119 121),(R (R Z6554 u28 28) u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3415,(R Z7748 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z561,(R Z4873 u120 120),Z561,Z561⟩,⟨Z1390,(R (R Z5629 u96 96) u120 120),Z1390,Z1390⟩,⟨Z2336,Z6857,Z2336,Z2336⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4031 u115 115),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u78 Z799 78),(R Z5290 u124 124),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u100 Z1749 100),Z5962,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2634 u52 52),Z7232,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R Z296 u69 69),(R Z4442 u96 96),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1044,(R Z5389 u127 127),Z1044,Z1044⟩,⟨Z1975,Z6326,Z1975,Z1975⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7568 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4786 u96 96),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1207 u20 20),Z5532,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2183 u108 108),Z6634,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3469,(R Z7793 u108 108),Z3469,Z3469⟩⟩,⟨⟨(R Z598 u108 108),(R (R Z4901 u120 120) u124 124),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1490,(R (R (R Z5652 u96 96) u124 124) u127 127),Z1490,Z1490⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6890,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4263 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z854 65),Z5319,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1793 100),Z6030,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u126 Z2818 126),Z7282,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4570 u115 115),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1079,(R (R Z5409 u115 115) u120 120),Z1079,Z1079⟩,⟨(R u71 Z2013 71),Z6402,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3317,Z7620,Z3317,Z3317⟩⟩,⟨⟨Z493,(R Z4811 u124 124),Z493,Z493⟩,⟨(R u121 Z1280 121),(R (R Z5576 u114 114) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2233,Z6725,Z2233,Z2233⟩,Z3521⟩,⟨⟨(R u78 Z680 78),(R Z5209 u96 96),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1560,(R Z5758 u120 120),Z1560,Z1560⟩,⟨Z2428,(R Z6961 u28 28),Z2428,Z2428⟩,Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4310 u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z904 84),(R Z5338 u124 124),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1893,Z6118,Z1893,Z1893⟩,⟨(R u57 Z2940 57),Z7405,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4631 u115 115),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1127 u94 94),(R Z5433 u96 96),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2058,(R Z6478 u108 108),Z2058,Z2058⟩,⟨Z3357,Z7699,Z3357,Z3357⟩⟩,⟨⟨Z535,(R (R Z4837 u96 96) u127 127),Z535,Z535⟩,⟨(R Z1364 u28 28),(R Z5608 u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2255,Z6788,Z2255,Z2255⟩,Z3613⟩,⟨⟨(R u7 Z714 7),(R Z5232 u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5790 u114 114),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2463,Z7047,Z2463,Z2463⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3967 u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z775,Z5270,Z775,Z775⟩,⟨(R u65 Z1703 65),(R (R Z5840 u114 114) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2521 57),Z7162,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z247,(R Z4402 u115 115),Z247,Z247⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5373,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6258,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z3019 57),(R Z7483 u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4768,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1172 71),(R (R Z5502 u115 115) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2126 121),Z6574,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3424,(R Z7756 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z574,(R Z4882 u127 127),Z574,Z574⟩,⟨(R u84 Z1422 84),(R (R Z5633 u96 96) u115 115),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2345 u125 125),Z6869,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3690⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4191,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u1 Z814 1),(R Z5296 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1763 u114 114),Z5978,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u117 Z2749 117),(R Z7251 u28 28),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4458 u96 96) u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1051,(R Z5394 u120 120),Z1051,Z1051⟩,⟨(R u7 Z1984 7),Z6350,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3200 126),(R Z7588 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u78 Z467 78),(R Z4793 u114 114),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5540 u124 124),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R Z2188 u108 108),Z6654,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3475⟩,⟨⟨(R Z623 u14 14),(R Z5195 u96 96),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5716 u127 127),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2404,Z6894,Z2404,Z2404⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4278,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z873,(R Z5324 u120 120),Z873,Z873⟩,⟨(R u116 (R u100 Z1847 100) 116),Z6054,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨Z2832,Z7314,Z2832,Z2832⟩⟩,⟨⟨(R u71 Z332 71),(R Z4582 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u30 Z1087 30),(R (R Z5416 u120 120) u127 127),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u71 Z2021 71),Z6418,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3322,(R Z7639 u108 108),Z3322,Z3322⟩⟩,⟨⟨Z509,Z4817,Z509,Z509⟩,⟨(R u30 Z1305 30),(R (R Z5584 u120 120) u124 124),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R Z2237 u108 108),(R Z6744 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3546⟩,⟨⟨(R u78 Z691 78),Z5214,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1566,(R Z5769 u115 115),Z1566,Z1566⟩,⟨Z2434,Z6986,Z2434,Z2434⟩,Z3780⟩⟩,⟨⟨⟨Z141,Z4325,Z141,Z141⟩,⟨Z932,(R Z5343 u96 96),Z932,Z932⟩,⟨Z1902,Z6150,Z1902,Z1902⟩,⟨(R u57 Z2947 57),Z7418,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4654 u115 115),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1135 7),(R (R Z5437 u96 96) u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2071,Z6502,Z2071,Z2071⟩,⟨Z3375,Z7718,Z3375,Z3375⟩⟩,⟨⟨Z543,(R Z4858 u127 127),Z543,Z543⟩,⟨Z1372,(R (R Z5612 u96 96) u115 115),Z1372,Z1372⟩,⟨(R Z2264 u36 36),Z6800,(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3633⟩,⟨⟨(R u7 Z722 7),(R Z5237 u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u30 Z1620 30),(R Z5799 u120 120),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7076,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3997 u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z780 u14 14),(R Z5275 u124 124),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1720,(R (R Z5846 u115 115) u127 127),Z1720,Z1720⟩,⟨Z2570,Z7196,Z2570,Z2570⟩⟩,⟨⟨(R Z271 u14 14),(R Z4429 u96 96),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u84 Z1010 84),(R Z5377 u115 115),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1957,Z6282,Z1957,Z1957⟩,⟨(R u57 Z3029 57),(R Z7508 u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4777,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1184,(R Z5512 u96 96),Z1184,Z1184⟩,⟨Z2140,Z6590,Z2140,Z2140⟩,⟨Z3430,(R (R Z7765 u28 28) u108 108),Z3430,Z3430⟩⟩,⟨⟨Z580,(R Z4887 u124 124),Z580,Z580⟩,⟨(R (R Z1443 u96 96) u124 124),(R (R (R Z5640 u96 96) u114 114) u120 120),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R u126 Z2380 126),(R Z6874 u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4234 u115 115),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z827 1),(R (R Z5305 u115 115) u124 124),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1779,Z5994,Z1779,Z1779⟩,⟨(R u117 Z2764 117),Z7259,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4466 u96 96) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u117 Z1058 117),(R Z5398 u115 115),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u7 Z1992 7),Z6366,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3205 126),(R Z7592 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u78 Z477 78),(R Z4798 u127 127),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u121 Z1265 121),(R Z5546 u115 115),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2198,Z6678,Z2198,Z2198⟩,Z3498⟩,⟨⟨(R u78 Z628 78),Z5200,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5729 u120 120),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2412,Z6898,Z2412,Z2412⟩,Z3753⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4286,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z887 u20 20),Z5329,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z6070,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨Z2843,Z7347,Z2843,Z2843⟩⟩,⟨⟨(R u7 Z336 7),Z4594,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1105,Z5421,Z1105,Z1105⟩,⟨Z2032,(R Z6434 u108 108),Z2032,Z2032⟩,⟨Z3328,Z7667,Z3328,Z3328⟩⟩,⟨⟨Z517,(R Z4828 u96 96),Z517,Z517⟩,⟨(R Z1336 u94 94),(R Z5599 u96 96),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2241,Z6755,Z2241,Z2241⟩,Z3551⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z5221 u127 127),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1577,(R (R Z5774 u114 114) u115 115),Z1577,Z1577⟩,⟨Z2449,(R Z6995 u28 28),Z2449,Z2449⟩,Z3789⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4338,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z942 u20 20),(R (R Z5347 u96 96) u115 115),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u117 Z1909 117),Z6178,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2952 121),(R Z7444 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4670 u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1143 7),(R (R Z5442 u96 96) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2086 57),(R Z6518 u108 108),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3382,(R Z7734 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z547,(R Z4863 u115 115),Z547,Z547⟩,⟨Z1377,(R Z5617 u96 96),Z1377,Z1377⟩,⟨Z2310,Z6818,Z2310,Z2310⟩,Z3642⟩,⟨⟨(R u71 Z736 71),(R (R Z5241 u96 96) u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1666 1),(R (R Z5804 u114 114) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2488,Z7101,Z2488,Z2488⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4018,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u78 Z788 78),(R Z5283 u124 124),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R Z1736 u36 36),(R (R (R Z5866 u115 115) u120 120) u124 124),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7217 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4435 u96 96),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5382,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1966,(R Z6310 u28 28),Z1966,Z1966⟩,⟨(R u57 Z3033 57),(R (R Z7527 u28 28) u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z444,(R Z4782 u124 124),Z444,Z444⟩,⟨Z1202,(R (R Z5516 u96 96) u115 115),Z1202,Z1202⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6614 u108 108),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3445,Z7782,Z3445,Z3445⟩⟩,⟨⟨Z593,(R (R Z4892 u114 114) u124 124),Z593,Z593⟩,⟨Z1461,(R (R (R Z5645 u96 96) u115 115) u124 124),Z1461,Z1461⟩,⟨(R u126 Z2388 126),Z6886,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4254,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z847 65),Z5313,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1789 u36 36),Z6010,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R u117 Z2770 117) u125 125),Z7277,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4546 u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1070 u69 69),(R (R Z5403 u114 114) u115 115),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u7 Z1997 7),Z6382,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7599,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z483 78),Z4804,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R u121 Z1274 121),(R Z5558 u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2226,Z6713,Z2226,Z2226⟩,Z3505⟩,⟨⟨(R u78 Z635 78),(R Z5205 u120 120),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1553,(R (R Z5752 u124 124) u127 127),Z1553,Z1553⟩,⟨Z2423,Z6940,Z2423,Z2423⟩,Z3758⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4295 u115 115),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z892 84),Z5333,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u116 (R u100 Z1863 100) 116),Z6098,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7364,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4610 u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1121,(R Z5426 u115 115),Z1121,Z1121⟩,⟨(R Z2052 u36 36),(R Z6454 u28 28),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z3351,Z7677,Z3351,Z3351⟩⟩,⟨⟨Z523,(R (R Z4832 u96 96) u114 114),Z523,Z523⟩,⟨Z1341,(R (R Z5603 u96 96) u115 115),Z1341,Z1341⟩,⟨Z2248,Z6764,Z2248,Z2248⟩,Z3574⟩,⟨⟨Z705,Z5226,Z705,Z705⟩,⟨(R Z1600 u96 96),(R (R Z5781 u115 115) u124 124),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R Z2453 u127 127),(R Z7005 u108 108),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3828⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4362 u124 124),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z948 84),Z5363,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1924,Z6198,Z1924,Z1924⟩,⟨(R u121 Z2957 121),Z7455,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z387,(R (R Z4690 u114 114) u127 127),Z387,Z387⟩,⟨(R u7 Z1149 7),Z5464,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2095 57),(R Z6538 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3388,(R Z7740 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z553,Z4868,Z553,Z553⟩,⟨Z1385,(R (R Z5624 u96 96) u127 127),Z1385,Z1385⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6842 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3649⟩,⟨⟨(R u71 Z745 71),(R (R Z5246 u96 96) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1675 1),(R (R Z5810 u115 115) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2500,(R Z7131 u28 28),Z2500,Z2500⟩,Z3880⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35585 ok35585)
